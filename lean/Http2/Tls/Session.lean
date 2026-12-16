module

public import Std.Async.TCP
public import Std.Async.Timer
public import Std.Sync.Mutex
public import Std.Sync.Channel
public import Http2.WriterBudget
public import Http2.CancellationToken
public import HaclStar.Random
public import Tls.Client
public import Tls.Server

public section

namespace Http2
namespace Tls

/-!
Socket-driving wrappers over the sans-I/O TLS engines. A `ClientSession` /
`ServerSession` owns a `TCP.Socket.Client` plus the TLS state behind a mutex, and
exposes `send` (application data) and `feedInbound` (raw transport bytes ->
decrypted application data).

TLS records must reach the wire in sequence-number order. Sealing (which advances
the write sequence) happens under the session lock; the resulting record bytes are
enqueued to a single per-session writer task that awaits the socket write
with no lock held. Because seal-and-enqueue is atomic under the lock and the writer
is a single FIFO consumer, wire order equals sequence order — without ever holding
the lock across a blocking socket write (which would deadlock decrypt against
encrypt on a busy connection).
-/

open _root_.Tls
open Std
open Std.Net
open Std.Async

/-- Fresh per-handshake RSA-PSS salt and blinding. The other signing keys
use deterministic signatures and need no additional randomness. -/
def signingEntropy (key : Signing.Key) : IO Signing.Entropy := do
  match key with
  | .rsa material => return {
      nonce := some (← HaclStar.Random.bytes 64)
      blind := some (← HaclStar.Random.sampleRSABlinding material.n) }
  | _ => return {}

private def clientErr {α} (result : Except Client.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"TLS client: {error}")

private def serverErr {α} (result : Except Server.Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError s!"TLS server: {error}")

/-- A peer alert suppresses even replies generated earlier in the same read.
For a local failure the peer needs those replies to reach the alert's epoch. -/
private inductive FailureReply where
  | suppress
  | flush (committed alert : ByteArray)

private def clientReply (failure : Client.Failure) : FailureReply :=
  match failure.error with
  | .peerAlert _ _ | .peerClosedDuringHandshake => .suppress
  | error =>
    let alert := Client.sealFatalAlert failure.state (error.fatalAlertDescription?.getD 80)
    .flush failure.wireBytes ((alert.toOption.map (·.wireBytes)).getD .empty)

private def serverReply (failure : Server.Failure) : FailureReply :=
  match failure.error with
  | .peerAlert _ _ | .peerClosedDuringHandshake => .suppress
  | error =>
    let alert := if error.fatalAlertDescription?.isSome then
        Server.sealFailureAlert failure.state error
      else Server.sealFatalAlert failure.state 80
    .flush failure.wireBytes ((alert.toOption.map (·.wireBytes)).getD .empty)

/-- Stop at the first send failure. A transport error while reporting a TLS
failure must not obscure the original verification or protocol error. -/
private def flushFailure (send : ByteArray → Async Unit) (committed alert : ByteArray) : Async Unit := do
  try
    unless committed.isEmpty do send committed
    unless alert.isEmpty do send alert
  catch _ => pure ()

/-- Adapt an exact `AsyncTask` handle to `Selectable.one`. If another selector
wins, the completion mapper retains only the inert waiter race. -/
private def asyncTaskSelector (task : AsyncTask α) : Selector α := {
  tryFn := do
    if ← IO.hasFinished task then
      some <$> Async.ofAsyncTask task
    else
      pure none
  registerFn := fun waiter => do
    discard <| IO.mapTask (t := task) (sync := true) fun result =>
      waiter.race (pure ()) fun promise => promise.resolve result
  unregisterFn := pure ()
}

/-- Each wait spends only the remaining part of the original monotonic budget.
The timer is unregistered along with the losing selectors. -/
private def selectUntil (cases : Array (Selectable α)) (deadlineMs : Option Nat)
    (expired : α) : Async α := do
  let some deadline := deadlineMs | return ← Selectable.one cases
  let remaining := deadline - (← IO.monoMsNow)
  if remaining == 0 then return expired
  let timer ← Selector.sleep (Std.Time.Millisecond.Offset.ofNat remaining)
  Selectable.one (cases.push (.case timer fun _ => pure expired))

private def waitTaskWithin (task : AsyncTask α) (timeoutMs : Nat) : Async Bool := do
  if ← IO.hasFinished task then return true
  try
    selectUntil #[.case (asyncTaskSelector task) fun _ => pure true]
      (some ((← IO.monoMsNow) + timeoutMs)) false
  catch _ => IO.hasFinished task

private def retireFinishedTask (task : AsyncTask α) : Async Unit := do
  if ← IO.hasFinished task then
    try discard <| Async.ofAsyncTask task catch _ => pure ()

/-- Check both before submission and before handing an established connection
to its next owner. A ready socket can win selection concurrently with stop. -/
def checkHandshake (stopToken : Option Std.CancellationToken) (deadlineMs : Option Nat)
    (phase : String) : IO Unit := do
  if let some token := stopToken then
    if ← token.isCancelled then throw (IO.userError s!"{phase} cancelled")
  if let some deadline := deadlineMs then
    if (← IO.monoMsNow) ≥ deadline then throw (IO.userError s!"{phase} timed out")

private inductive HandshakeEvent where
  | done
  | stop
  | timeout

/-- Bound a connect or handshake send, retaining the exact task until completion
or cancellation. A submitted native operation may outlive its Lean task. -/
def runHandshakeIO (action : Async Unit) (stopToken : Option Std.CancellationToken)
    (deadlineMs : Option Nat) (phase : String) : Async Unit := do
  checkHandshake stopToken deadlineMs phase
  if stopToken.isNone && deadlineMs.isNone then return ← action
  let task ← Async.toIO action
  let mut cases := #[Selectable.case (asyncTaskSelector task) fun _ => pure HandshakeEvent.done]
  if let some token := stopToken then
    cases := cases.push (.case token.selector fun _ => pure .stop)
  match ← selectUntil cases deadlineMs .timeout with
  | .done => checkHandshake stopToken deadlineMs phase
  | event =>
    IO.cancel task
    let remaining := (deadlineMs.map (· - (← IO.monoMsNow))).getD 200
    discard <| waitTaskWithin task (min remaining 200)
    retireFinishedTask task
    if let .stop := event then throw (IO.userError s!"{phase} cancelled")
    throw (IO.userError s!"{phase} timed out")

/-! ## Handshake drivers (run once, synchronously, at connection setup). -/

private inductive ReadEvent where
  | received (chunk? : Option ByteArray)
  | stop
  | timeout
  | writerFailed

private def nextReadEvent (socket : TCP.Socket.Client) (readSize : UInt64)
    (stopToken : Option Std.CancellationToken) (deadlineMs : Option Nat)
    (failureToken : Option Std.CancellationToken := none) : Async ReadEvent := do
  if stopToken.isNone && deadlineMs.isNone && failureToken.isNone then
    return .received (← socket.recv? readSize)
  let mut cases := #[Selectable.case (socket.recvSelector readSize) fun chunk? =>
    pure (ReadEvent.received chunk?)]
  if let some token := stopToken then
    if ← token.isCancelled then return .stop
    cases := cases.push (.case token.selector fun _ => pure .stop)
  if let some token := failureToken then
    if ← token.isCancelled then return .writerFailed
    cases := cases.push (.case token.selector fun _ => pure .writerFailed)
  selectUntil cases deadlineMs .timeout

private def readHandshake (socket : TCP.Socket.Client) (readSize : UInt64)
    (stopToken : Option Std.CancellationToken) (deadlineMs : Option Nat)
    (phase : String) : Async (Option ByteArray) := do
  match ← nextReadEvent socket readSize stopToken deadlineMs with
  | .stop | .writerFailed => throw (IO.userError s!"{phase} cancelled")
  | .timeout => throw (IO.userError s!"{phase} timed out")
  | .received chunk =>
    checkHandshake stopToken deadlineMs phase
    pure chunk

/-- Drive a client handshake to completion over `socket`. Sends ClientHello, then
feeds server flights and writes each reply until the connection is established.
Runs in `Async` so its socket waits suspend cooperatively — a blocking handshake
would park a worker, and in a same-process client+server (a loopback test) the few
pool workers can all be parked at once, deadlocking the peer's handshake.

Returns the established state together with any application plaintext that was
coalesced behind the peer's final handshake flight in the same transport chunk
(TLS 1.3 permits the server to seal application data — e.g. an eager HTTP/2
SETTINGS — directly after its Finished).  Dropping those bytes desynchronizes the
application stream, so the caller must hand them to whatever consumes the
session before its first read. -/
private partial def clientHandshakeLoop (socket : TCP.Socket.Client) (readSize : UInt64)
    (state : Client.State) (stopToken : Option Std.CancellationToken)
    (deadlineMs : Option Nat) (leftover : ByteArray) : Async (Client.State × ByteArray) := do
  let phase := "TLS client handshake"
  if state.connected then
    checkHandshake stopToken deadlineMs phase
    pure (state, leftover)
  else
    let some chunk ← readHandshake socket readSize stopToken deadlineMs phase
      | clientErr (.error .unexpectedEOF)
    let send := fun bytes => runHandshakeIO (socket.send bytes) stopToken deadlineMs phase
    let output ← match Client.feedWithFailure state chunk with
      | .ok output => pure output
      | .error failure =>
        if let .flush committed alert := clientReply failure then
          flushFailure send committed alert
        clientErr (.error failure.error)
    unless output.wireBytes.isEmpty do
      send output.wireBytes
    clientHandshakeLoop socket readSize output.state stopToken deadlineMs
      (leftover.append output.plaintext)

def clientHandshake (socket : TCP.Socket.Client) (config : Client.Config)
    (readSize : UInt64 := 16384) (stopToken : Option Std.CancellationToken := none)
    (deadlineMs : Option Nat := none) : Async (Client.State × ByteArray) := do
  checkHandshake stopToken deadlineMs "TLS client handshake"
  let hello ← clientErr (Client.start config)
  runHandshakeIO (socket.send hello.wireBytes) stopToken deadlineMs "TLS client handshake"
  clientHandshakeLoop socket readSize hello.state stopToken deadlineMs ByteArray.empty

/-- Drive a server handshake to completion over `socket` (cooperatively — see
`clientHandshakeLoop`). Waits for ClientHello, emits the server flight, then
consumes the client Finished. An optional server lifecycle token makes a silent
pre-handshake peer observable and cancellable during shutdown.

Returns the established state together with any application plaintext the client
coalesced behind its Finished flight in the same transport chunk (a fast client
writes Finished and its first application bytes — e.g. the HTTP/2 preface —
back to back, and the kernel routinely delivers them as one read).  Dropping
those bytes desynchronizes the application stream, so the caller must hand them
to whatever consumes the session before its first read. -/
private partial def serverHandshakeLoop (socket : TCP.Socket.Client) (readSize : UInt64)
    (state : Server.State) (stopToken : Option Std.CancellationToken)
    (deadlineMs : Option Nat) (leftover : ByteArray) : Async (Server.State × ByteArray) := do
  let phase := "TLS server handshake"
  if state.connected then
    checkHandshake stopToken deadlineMs phase
    pure (state, leftover)
  else
    let some chunk ← readHandshake socket readSize stopToken deadlineMs phase
      | serverErr (.error .unexpectedEOF)
    let send := fun bytes => runHandshakeIO (socket.send bytes) stopToken deadlineMs phase
    let output ← match Server.feedWithFailure state chunk with
      | .ok output => pure output
      | .error failure =>
        if let .flush committed alert := serverReply failure then
          flushFailure send committed alert
        serverErr (.error failure.error)
    unless output.wireBytes.isEmpty do
      send output.wireBytes
    serverHandshakeLoop socket readSize output.state stopToken deadlineMs
      (leftover.append output.plaintext)

def serverHandshake (socket : TCP.Socket.Client) (config : Server.Config)
    (readSize : UInt64 := 16384) (stopToken : Option Std.CancellationToken := none)
    (deadlineMs : Option Nat := none) : Async (Server.State × ByteArray) :=
  serverHandshakeLoop socket readSize (Server.start config) stopToken deadlineMs ByteArray.empty

/-! ## Sessions. -/

private def writeTimeout : IO.Error := IO.userError "TLS record write timed out"

private def recordWriterStoppedError : IO.Error :=
  IO.userError "TLS record writer was stopped"

private def checkWriteDeadline (deadlineMs : Option Nat) : IO Unit := do
  if let some deadline := deadlineMs then
    if (← IO.monoMsNow) ≥ deadline then throw writeTimeout

private structure WriteDeadline where
  atMs : Nat
  terminate : BaseIO Unit

private structure RecordAckWaiter where
  sequence : Nat
  promise : IO.Promise (Except IO.Error Unit)

private structure RecordAckState where
  enqueued : Nat := 0
  /-- Last batch granted permission to start, including an in-flight send. -/
  submitted : Nat := 0
  completed : Nat := 0
  /-- The exact task returned by the transport, including after suspension. -/
  activeSend? : Option (AsyncTask Unit) := none
  /-- The first writer error. An owner abort alone only fails the ACKs. -/
  writerFailure : Option IO.Error := none
  waiters : Array RecordAckWaiter := #[]
  /-- Track each timed write from admission until its sender observes the ACK.
  Socket completion can precede even the registration of the waiter. -/
  deadlines : Array (Nat × WriteDeadline) := #[]
  /-- A local fatal alert may drain behind the one already submitted batch.
  An owner abort still wakes application waiters without retracting the alert. -/
  drainingAlert : Bool := false
  ackFailure : Option IO.Error := none
  /-- A terminal batch can only be admitted when it is next to submit. -/
  alertOffset? : Option Nat := none
  /-- One fixed-size close_notify, submitted only after the FIFO is drained.
  Its slot is separate from the application byte and item budget. -/
  closeNotify? : Option ByteArray := none

/-- Select the public error and the pending ACKs' outcome in one transition.
Only an already committed local alert may keep the transport running. -/
private def RecordAckState.fail (state : RecordAckState) (error? : Option IO.Error)
    (preserveAlert : Bool := false) : BaseIO RecordAckState := do
  -- Abort can beat writerLoop to the ACK lock. A failed send also rules
  -- out draining an alert, even if an earlier abort already woke senders.
  if state.writerFailure.isNone && (error?.isNone || state.drainingAlert) then
    if let some task := state.activeSend? then
      if ← IO.hasFinished task then
        if let .error err := task.get then
          return { state with writerFailure := some err, ackFailure := some err, drainingAlert := false }
  let state := { state with drainingAlert := preserveAlert && state.drainingAlert }
  if state.ackFailure.isSome then return state
  return { state with writerFailure := error?, ackFailure := some (error?.getD recordWriterStoppedError) }

/-- A failed application ACK fences transport submission once alert draining ends. -/
private def RecordAckState.failure (state : RecordAckState) : Option IO.Error :=
  if state.drainingAlert then none else state.ackFailure

private def RecordAckState.expiredWrite? (state : RecordAckState) (through : Nat) :
    BaseIO (Option WriteDeadline) := do
  if state.deadlines.isEmpty then return none
  let now ← IO.monoMsNow
  return (state.deadlines.find? fun (seq, deadline) => seq ≤ through && deadline.atMs ≤ now).map Prod.snd

private structure WriterControl where
  failureToken : Std.CancellationToken
  acknowledgements : Std.Mutex RecordAckState
  budget : Http2.WriterBudget

private def WriterControl.failure? (control : WriterControl) : BaseIO (Option IO.Error) :=
  control.acknowledgements.atomically do pure (← get).writerFailure

private structure RecordWriter extends WriterControl where
  task : AsyncTask Unit

structure ClientSession where
  socket : TCP.Socket.Client
  state : Std.Mutex Client.State
  /-- Sealed record bytes awaiting the socket, drained in FIFO order by the writer
  task so the state lock is never held across a blocking socket write. -/
  outbound : Std.CloseableChannel ByteArray
  /-- Exact writer handle, awaited by `close` after the outbound queue drains;
  cancelled if its bounded drain deadline expires. -/
  private writer : RecordWriter

structure ServerSession where
  socket : TCP.Socket.Client
  state : Std.Mutex Server.State
  outbound : Std.CloseableChannel ByteArray
  /-- Exact writer handle, awaited by `drainWriter` so everything already sealed
  reaches the socket before retirement, subject to the bounded drain deadline. -/
  private writer : RecordWriter

/-- Fence the FIFO at both submission and completion. An expired ACK must
stop later batches even when its sender hasn't installed a timer yet. -/
private def withNextRecord {α : Type} (acks : Std.Mutex RecordAckState) (stopped : α)
    (action : RecordAckState → Nat → Std.AtomicT RecordAckState IO α) : IO α := do
  let (result, expired?) ← acks.atomically do
    let state ← get
    if state.failure.isSome then return (stopped, none)
    let next := state.completed + 1
    if state.ackFailure.isNone then
      if let some deadline ← state.expiredWrite? next then
        set (← state.fail (some writeTimeout))
        return (stopped, some deadline)
    return (← action state next, none)
  if let some deadline := expired? then
    -- Enqueue takes the session lock first. Never take it under the ACK lock.
    deadline.terminate
    throw writeTimeout
  return result

/-- Keep waiters visible across synchronous callbacks. Every publisher uses
the same completed prefix and the first ACK failure for the remaining writes.
Only retire the waiters covered by this snapshot. -/
private def publishRecordAcks (acks : Std.Mutex RecordAckState) : BaseIO Unit := do
  let snapshot ← acks.atomically get
  if snapshot.waiters.isEmpty then return
  for waiter in snapshot.waiters do
    if waiter.sequence ≤ snapshot.completed then
      waiter.promise.resolve (.ok ())
    else if let some error := snapshot.ackFailure then
      waiter.promise.resolve (.error error)
  acks.atomically do
    let state ← get
    let waiters := if snapshot.ackFailure.isSome then #[]
      else state.waiters.filter (·.sequence > snapshot.completed)
    set { state with waiters }

private def completeRecordWrite (acknowledgements : Std.Mutex RecordAckState) : IO Unit := do
  withNextRecord acknowledgements () fun state completed => do
    if state.ackFailure.isSome then
      -- A local alert may finish after its owner's application ACKs failed.
      set { state with activeSend? := none }
    else
      set { state with completed, activeSend? := none }
  publishRecordAcks acknowledgements

/-- Return true when the transport must be stopped as well. An owner can
fence acknowledgements while leaving a local alert for bounded retirement. -/
private def failRecordWrites (acknowledgements : Std.Mutex RecordAckState)
    (error? : Option IO.Error) (preserveAlert : Bool := false) : IO Bool := do
  let stop ← acknowledgements.atomically do
    let state ← (← get).fail error? preserveAlert
    -- Completed batches can still have callers about to collect their ACKs.
    -- Stopping on the first timeout must not let a later one report success.
    let deadlines := state.deadlines.filter (·.1 ≤ state.completed)
    if state.drainingAlert then
      set { state with deadlines }
      return false
    if let some task := state.activeSend? then IO.cancel task
    set { state with deadlines, activeSend? := none, closeNotify? := none }
    return true
  publishRecordAcks acknowledgements
  return stop

private def discardRecordQueue (outbound : Std.CloseableChannel ByteArray)
    (budget : Http2.WriterBudget) : BaseIO Unit := do
  for _ in [:budget.limits.maxItems] do
    let some bytes ← outbound.tryRecv | break
    budget.release bytes.size

/-- Publish the first writer error before waking either senders or readers.
Owner cancellation alone does not overwrite the transport's diagnosis. -/
private def WriterControl.stop (control : WriterControl)
    (outbound : Std.CloseableChannel ByteArray) (error? : Option IO.Error := none)
    (preserveAlert : Bool := false) : IO Bool := do
  let stop ← failRecordWrites control.acknowledgements error? preserveAlert
  if stop then
    control.budget.close
    discard <| outbound.close.toBaseIO
    discardRecordQueue outbound control.budget
  discard <| Http2.CancellationToken.cancel control.failureToken .shutdown
  return stop

private def abortRecordWriter (writer : RecordWriter)
    (outbound : Std.CloseableChannel ByteArray) (error? : Option IO.Error := none)
    (preserveAlert : Bool := false) : IO Unit := do
  if ← writer.stop outbound error? preserveAlert then IO.cancel writer.task

/-- Claim the batch under the ACK lock, then start I/O unlocked. Like
`socket.send`, `write` must initiate I/O without blocking and return its
`AsyncTask` for registration. If abort wins the race, cancel it on return. -/
private def submitRecord (control : WriterControl) (write : ByteArray → Async Unit)
    (bytes : ByteArray) : IO (Option (AsyncTask Unit × Option ByteArray)) := do
  let acks := control.acknowledgements
  let some offset? ← withNextRecord acks none fun state next => do
    -- Both parts of a terminal batch share one sequence and acknowledgement.
    set { state with submitted := next, alertOffset? := none }
    return some state.alertOffset?
    | return none
  let (first, alert?) := match offset? with
    | some offset => (bytes.extract 0 offset, some (bytes.extract offset bytes.size))
    | none => (bytes, none)
  let task ← Async.toIO (write first)
  let registered ← acks.atomically do
    let state ← get
    if state.failure.isSome then
      IO.cancel task
      return false
    set { state with activeSend? := some task }
    return true
  unless registered do return none
  return some (task, alert?)

/-- Drain the FIFO cooperatively. A terminal alert in the same budget
reservation as a committed reply has its own write, conditional on success. -/
private partial def writerLoop (write : ByteArray → Async Unit)
    (outbound : Std.CloseableChannel ByteArray) (control : WriterControl) : Async Unit := do
  let queued ← await (← outbound.recv)
  let some bytes ← if queued.isSome then pure queued else
    control.acknowledgements.atomically do
      let state ← get
      set { state with closeNotify? := none }
      return state.closeNotify?
    | return
  try
    try
      let some (task, alert?) ← submitRecord control write bytes | return
      Async.ofAsyncTask task
      if let some alert := alert? then
        let some (sent, _) ← submitRecord control write alert | return
        Async.ofAsyncTask sent
    finally
      if queued.isSome then control.budget.release bytes.size
    completeRecordWrite control.acknowledgements
  catch error =>
    discard <| control.stop outbound (some error)
    return
  if queued.isSome then writerLoop write outbound control

private def startWriterWith (write : ByteArray → Async Unit)
    (outbound : Std.CloseableChannel ByteArray)
    (limits : Http2.WriterLimits) : IO RecordWriter := do
  let control : WriterControl := {
    failureToken := ← Std.CancellationToken.new
    acknowledgements := ← Std.Mutex.new {}
    budget := ← Http2.WriterBudget.create limits }
  let task ← Async.toIO (writerLoop write outbound control)
  pure { control with task }

private def startWriter (socket : TCP.Socket.Client)
    (outbound : Std.CloseableChannel ByteArray) (limits : Http2.WriterLimits) : IO RecordWriter :=
  startWriterWith socket.send outbound limits

private def enqueueRecord (writer : RecordWriter) (outbound : Std.CloseableChannel ByteArray)
    (bytes : ByteArray) (alertOffset? : Option Nat := none)
    (deadline? : Option WriteDeadline := none) (closeNotify : Bool := false) : IO Nat := do
  unless closeNotify do
    unless ← writer.budget.reserve bytes.size do
      let error := IO.userError "TLS writer queue capacity exceeded or writer closed"
      abortRecordWriter writer outbound (some error)
      throw error
  let sequence? : Except IO.Error Nat ← writer.acknowledgements.atomically do
    let state ← get
    match state.failure with
    | some error => pure (.error error)
    | none =>
        let sequence := state.enqueued + 1
        -- Register timed writes before making the bytes visible to the FIFO.
        -- The sender may be descheduled before it starts awaiting its ACK.
        let deadlines := match deadline? with
          | some deadline => state.deadlines.push (sequence, deadline)
          | none => state.deadlines
        let closeNotify? := if closeNotify then some bytes else none
        let next := { state with enqueued := sequence, alertOffset?, deadlines, closeNotify? }
        -- Sealing may have crossed this or an earlier batch's deadline.
        -- Check under the same lock that grants the next sequence.
        if (← next.expiredWrite? sequence).isSome then
          set (← state.fail (some writeTimeout))
          return .error writeTimeout
        set next
        pure (.ok sequence)
  let sequence ← match sequence? with
    | .ok sequence => pure sequence
    | .error error =>
      unless closeNotify do writer.budget.release bytes.size
      abortRecordWriter writer outbound (some error)
      throw error
  if closeNotify then
    -- Sealing and admission share the session lock. Closing wakes an idle
    -- writer and lets a busy writer consume every previously sealed batch.
    writer.budget.close
    if let .ok () ← outbound.close.toBaseIO then return sequence
  else
    if let .ok () ← (Std.CloseableChannel.Sync.send outbound bytes).toBaseIO then return sequence
    writer.budget.release bytes.size
  let error := (← writer.failure?).getD (IO.userError "TLS record writer is closed")
  abortRecordWriter writer outbound (some error)
  throw error

/-- The caller has already committed the TLS state that sealed these bytes.
An admission failure makes that state unusable, even after a key change. -/
private def enqueueOrTerminate {σ : Type} (writer : RecordWriter)
    (outbound : Std.CloseableChannel ByteArray) (bytes : ByteArray)
    (terminate : σ → σ) (closeNotify : Bool := false) : Std.AtomicT σ IO Nat := do
  try
    enqueueRecord writer outbound bytes (closeNotify := closeNotify)
  catch error =>
    modify terminate
    throw error

private def awaitRecordWrite (writer : RecordWriter) (sequence : Nat)
    (deadlineMs : Option Nat := none) : Async Unit := do
  let (promise?, checkDeadlines) ← writer.acknowledgements.atomically do
    let state ← get
    checkWriteDeadline deadlineMs
    if (← state.expiredWrite? sequence).isSome then throw writeTimeout
    let checkDeadlines := deadlineMs.isSome || !state.deadlines.isEmpty
    -- A subsequent failure cannot revoke this batch's socket completion.
    if sequence ≤ state.completed then return (none, checkDeadlines)
    if let some error := state.ackFailure then throw error
    let promise ← IO.Promise.new
    set { state with waiters := state.waiters.push { sequence, promise } }
    pure (some promise, checkDeadlines)
  if let some promise := promise? then
    if deadlineMs.isNone then
      Async.ofPromise (pure promise)
    else
      let task := AsyncTask.ofPromise promise
      let done ← selectUntil #[.case (asyncTaskSelector task) fun _ => pure true] deadlineMs false
      unless done do throw writeTimeout
  if checkDeadlines then
    -- Even a ready ACK can race an earlier sender's deadline. Retire this
    -- deadline atomically with the final check, including fast completions.
    writer.acknowledgements.atomically do
      let state ← get
      if (← state.expiredWrite? sequence).isSome then throw writeTimeout
      checkWriteDeadline deadlineMs
      if deadlineMs.isSome then
        set { state with deadlines := state.deadlines.filter (·.1 != sequence) }

/-- Reject oversized batches before sealing any record. Predict rotation with
the engine's own sequence predicate, including a possible mid-write update.
The writer independently charges the exact resulting ciphertext. -/
private def checkApplicationSize (writer : RecordWriter) (size : Nat)
    (keys? : Option Record.TrafficKeys) : IO Unit := do
  let records := (size + Record.maxPlaintextLength - 1) / Record.maxPlaintextLength
  let overhead := Record.headerLength + 1 + Record.aeadTagLength
  let limit := writer.budget.limits.maxBytes
  let tooLarge := IO.userError "TLS application write exceeds writer byte bound"
  let mut total := size + records * overhead
  if total > limit then throw tooLarge
  let some keys := keys? | return
  -- A KeyUpdate is an unpadded record with a four-byte handshake header
  -- and a one-byte body. Skip the dry run when even one per record fits.
  let updateSize := overhead + 5
  if total + records * updateSize ≤ limit then return
  let mut seq := keys.seq
  for _ in [:records] do
    if ({ keys with seq }).shouldRekey then
      total := total + updateSize
      if total > limit then throw tooLarge
      seq := 0
    seq := seq + 1

/-- One admission and one acknowledgement per application write. Rotation
can fall between any two records, even within a single caller's buffer. -/
private def enqueueApplication {σ : Type} (mutex : Std.Mutex σ)
    (writer : RecordWriter) (outbound : Std.CloseableChannel ByteArray)
    (bytes : ByteArray) (deadlineMs : Option Nat) (terminate : σ → σ)
    (localClosed : σ → Bool) (writeKeys? : σ → Option Record.TrafficKeys)
    (rotate : σ → IO (σ × ByteArray))
    (protect : σ → ByteArray → IO (σ × ByteArray)) : IO Nat := do
  mutex.atomically do
    -- A previously admitted write can expire before its sender installs a
    -- timer. Its deadline still governs the drain after close_notify.
    let expired ← writer.acknowledgements.atomically do
      let state ← get
      return (← state.expiredWrite? state.enqueued).isSome
    if expired then
      modify terminate
      abortRecordWriter writer outbound (some writeTimeout)
      throw writeTimeout
    let alreadyClosed := localClosed (← get)
    try
      checkWriteDeadline deadlineMs
      let mut state ← get
      checkApplicationSize writer bytes.size (writeKeys? state)
      let mut wire := ByteArray.empty
      for offset in [0:bytes.size:Record.maxPlaintextLength] do
        if (writeKeys? state).any (·.shouldRekey) then
          let (next, update) ← rotate state
          wire := wire ++ update
          state := next
        let chunk := bytes.extract offset (offset + Record.maxPlaintextLength)
        let (next, record) ← protect state chunk
        wire := wire ++ record
        state := next
      checkWriteDeadline deadlineMs
      set state
      let deadline? := deadlineMs.map fun atMs =>
        { atMs, terminate := mutex.atomically (modify terminate) : WriteDeadline }
      enqueueRecord writer outbound wire (deadline? := deadline?)
    catch error =>
      -- A late sender must not revoke a graceful close already draining.
      if alreadyClosed then throw error
      -- Even a synchronous failure before sealing is fatal to the application
      -- stream. Publish it through the same selector as a failed socket send.
      modify terminate
      abortRecordWriter writer outbound (some error) (preserveAlert := true)
      throw error

private def terminateSession {σ : Type} (mutex : Std.Mutex σ) (terminate : σ → σ)
    (writer : RecordWriter) (outbound : Std.CloseableChannel ByteArray)
    (writeError? : Option IO.Error := none) : IO Unit :=
  mutex.atomically do
    modify terminate
    abortRecordWriter writer outbound writeError? (preserveAlert := true)

private def awaitApplicationWrite {σ : Type} (mutex : Std.Mutex σ) (terminate : σ → σ)
    (writer : RecordWriter) (outbound : Std.CloseableChannel ByteArray)
    (sequence : Nat) (deadlineMs : Option Nat) : Async Unit := do
  try
    awaitRecordWrite writer sequence deadlineMs
  catch error =>
    terminateSession mutex terminate writer outbound (some error)
    throw error

private def finishFailure (writer : RecordWriter) (outbound : Std.CloseableChannel ByteArray)
    (reply : Unit → FailureReply) : IO Unit := do
  -- Fence submission in the same critical section as the backlog check.
  -- Discarding any sealed batch leaves a sequence gap, so in that case
  -- neither seal an alert nor send the failing read's committed prefix.
  let abort ← writer.acknowledgements.atomically do
    let state ← get
    if state.failure.isSome then return true
    if state.enqueued == state.submitted then
      set { state with drainingAlert := true }
      return false
    set (← state.fail none)
    return true
  if abort then return ← abortRecordWriter writer outbound
  match reply () with
  | .suppress => abortRecordWriter writer outbound
  | .flush committed alert =>
    -- One reservation also works with maxItems = 1. Never evict a committed
    -- prefix by trying to reserve a second item for its alert.
    let split := if committed.isEmpty || alert.isEmpty then none else some committed.size
    unless committed.isEmpty && alert.isEmpty do
      try discard <| enqueueRecord writer outbound (committed ++ alert) split
      catch _ => pure ()  -- Preserve the TLS error if the writer is unavailable.
    writer.budget.close
    discard <| outbound.close.toBaseIO

private def drainRecordWriter (writer : RecordWriter)
    (outbound : Std.CloseableChannel ByteArray) : Async Unit := do
  writer.budget.close
  discard <| outbound.close.toBaseIO
  unless ← waitTaskWithin writer.task 200 do
    abortRecordWriter writer outbound
  retireFinishedTask writer.task

private def joinRecordWriter (writer : RecordWriter)
    (outbound : Std.CloseableChannel ByteArray) : Async Unit := do
  if ← writer.acknowledgements.atomically do pure (← get).drainingAlert then
    drainRecordWriter writer outbound
  else
    writer.budget.close
    discard <| outbound.close.toBaseIO
    try Async.ofAsyncTask writer.task catch _ => pure ()

private def shutdownSocket (socket : TCP.Socket.Client) : Async Unit := do
  let task ← Async.toIO socket.shutdown
  unless ← waitTaskWithin task 200 do IO.cancel task
  retireFinishedTask task

/-- Like `recvSelector.tryFn`, but give libuv one zero-timeout poll to report
readiness. Checking immediately after registration can miss queued TCP bytes.
Only the readiness watch is cancelled, never a receive that could consume data. -/
private def pollRead (socket : TCP.Socket.Client) (readSize : UInt64) :
    Async (Option ReadEvent) := do
  let ready ← socket.native.waitReadable
  try
    Async.sleep 0
    unless ← ready.isResolved do return none
    unless ← Async.ofPromise (pure ready) do return some (.received none)
  finally
    socket.native.cancelRecv
  return some (.received (← socket.recv? readSize))

/-- A control record can schedule a reciprocal KeyUpdate without producing
plaintext. Its writer failure must wake the next socket wait, even if the
peer sends nothing else. -/
private partial def recvApplication (socket : TCP.Socket.Client) (writer : RecordWriter)
    (peerClosed : IO Bool) (receiveEOF terminate : IO Unit) (feed : ByteArray → IO (Option ByteArray))
    (readSize : UInt64) (stopToken : Option Std.CancellationToken) (deadlineMs : Option Nat)
    (shouldWait : IO Bool := pure true) : Async (Option ByteArray) := do
  if let some error ← writer.failure? then throw error
  let event? ← if ← peerClosed then
      pure (some (ReadEvent.received none))
    else if ← shouldWait then
      some <$> nextReadEvent socket readSize stopToken deadlineMs (some writer.failureToken)
    else do
      checkHandshake stopToken deadlineMs "HTTP/1 TLS handoff"
      pollRead socket readSize
  let some event := event? | do
    -- The reciprocal KeyUpdate may have failed during the empty poll.
    if let some error ← writer.failure? then throw error
    return some .empty
  match event with
  | .stop => pure none
  | .timeout => throw (IO.userError "TLS read timed out")
  | .writerFailed => throw ((← writer.failure?).getD recordWriterStoppedError)
  | .received chunk? =>
    let result ← match chunk? with
      | none => receiveEOF; pure none
      | some raw => feed raw
    if let some error ← writer.failure? then throw error
    if result.any (·.isEmpty) then
      return ← recvApplication socket writer peerClosed receiveEOF terminate feed
        readSize stopToken deadlineMs shouldWait
    -- Both plaintext and authenticated EOF can race the deadline. Neither
    -- can be put back into the stream once consumed.
    if let some deadline := deadlineMs then
      if (← IO.monoMsNow) ≥ deadline then
        terminate
        throw (IO.userError "TLS read timed out")
    return result

namespace TestSupport

structure WriterProbe where
  enqueue : ByteArray → IO (Async Unit)
  stop : IO Unit
  join : Async Unit
  stats : BaseIO Http2.WriterStats

/-- Run the production TLS queue and acknowledgements against a test transport.
Like `socket.send`, `write` must start I/O without blocking and return its
`AsyncTask` so the writer can register it for cancellation. -/
def startWriter (write : ByteArray → Async Unit) (limits : Http2.WriterLimits) : IO WriterProbe := do
  let outbound ← Std.CloseableChannel.new
  let writer ← startWriterWith write outbound limits
  return {
    enqueue := fun bytes => do
      let sequence ← enqueueRecord writer outbound bytes
      pure (awaitRecordWrite writer sequence)
    stop := abortRecordWriter writer outbound
    join := drainRecordWriter writer outbound
    stats := writer.budget.snapshot }

end TestSupport

namespace ClientSession

/-- Establish a TLS client session over an already-connected socket.

Also returns any application plaintext the server coalesced behind its final
handshake flight (TLS 1.3 lets a server seal application data right after its
Finished).  The caller must feed those bytes to the session's consumer before
its first read; discarding them loses the head of the application stream. -/
def establishWithLeftover (socket : TCP.Socket.Client) (config : Client.Config)
    (readSize : UInt64 := 16384) (stopToken : Option Std.CancellationToken := none)
    (writerLimits : Http2.WriterLimits := {}) (deadlineMs : Option Nat := none) :
    Async (ClientSession × ByteArray) := do
  writerLimits.validate
  let (state, leftover) ← clientHandshake socket config readSize stopToken deadlineMs
  let outbound ← Std.CloseableChannel.new
  let stateMutex ← Std.Mutex.new state
  let writer ← startWriter socket outbound writerLimits
  try checkHandshake stopToken deadlineMs "TLS client handshake"
  catch error =>
    abortRecordWriter writer outbound
    drainRecordWriter writer outbound
    throw error
  pure ({
    socket := socket
    state := stateMutex
    outbound := outbound
    writer := writer
  }, leftover)

/-- Deprecated session-only entry point. This wrapper discards application
plaintext coalesced with the peer's Finished flight, so its contract is valid
only when the peer cannot send such data. Callers that accept 0.5-RTT data must
use `establishWithLeftover`. -/
@[deprecated establishWithLeftover +typeChanged (since := "2026-08-05")]
def establish (socket : TCP.Socket.Client) (config : Client.Config)
    (readSize : UInt64 := 16384) (stopToken : Option Std.CancellationToken := none)
    (deadlineMs : Option Nat := none) : Async ClientSession := do
  let (session, _) ← establishWithLeftover socket config readSize stopToken (deadlineMs := deadlineMs)
  pure session

/-- The ALPN protocol the peer selected, if any. -/
def alpnSelected (session : ClientSession) : IO (Option String) :=
  session.state.atomically do pure (← get).alpnSelected

/-- The peer's certificate chain (leaf first), as strict-parsed during the
handshake. Used for explicit chain-only verification. -/
def peerCertificates (session : ClientSession) : IO (Array TLS13.X509.Certificate) :=
  session.state.atomically do pure (← get).peerCertificates

/-- The peer path authenticated by the engine after verifying Finished.
Absent when the handshake did not authenticate a certificate chain. -/
def verifiedPeerChain? (session : ClientSession) : IO (Option TLS13.X509.Chain.VerifiedChain) :=
  session.state.atomically do pure (← get).verifiedPeerChain?

/-- Check before reading again when the last plaintext and close_notify
may have arrived together. -/
def peerClosed (session : ClientSession) : IO Bool :=
  session.state.atomically do pure (← get).peerClosed

/-- Validate transport EOF. A truncated session cannot be resumed or written. -/
def receiveEOF (session : ClientSession) : IO Unit :=
  session.state.atomically do
    let state ← get
    match Client.receiveEOF state with
    | .ok () => pure ()
    | .error error =>
      unless state.fatalClosed do
        set state.terminate
        abortRecordWriter session.writer session.outbound
      clientErr (.error error)

/-- Resolves when a send fails or the writer is stopped. -/
def writerFailureSelector (session : ClientSession) : Std.Async.Selector Unit :=
  session.writer.failureToken.selector

/-- The first synchronous or asynchronous writer failure, if any. -/
def writerFailure? (session : ClientSession) : IO (Option IO.Error) :=
  session.writer.failure?

def writerStats (session : ClientSession) : BaseIO Http2.WriterStats :=
  session.writer.budget.snapshot

private def enqueue (session : ClientSession) (bytes : ByteArray)
    (deadlineMs : Option Nat := none) : IO Nat :=
  enqueueApplication session.state session.writer session.outbound bytes deadlineMs
    Client.State.terminate (·.localClosed) (·.writeKeys?)
    (fun state => do
      let out ← clientErr (Client.requestKeyUpdate state false)
      pure (out.state, out.wireBytes))
    (fun state chunk => do
      let out ← clientErr (Client.sealApplication state chunk)
      pure (out.state, out.wireBytes))

/-- Seal and enqueue all records in sequence order under the session lock. -/
def send (session : ClientSession) (bytes : ByteArray) : IO Unit := do
  unless bytes.isEmpty do discard <| session.enqueue bytes

/-- Wait for the entire batch, including any KeyUpdate, until an optional
absolute `IO.monoMsNow` deadline. Timeout terminates the connection. -/
def sendAcknowledged (session : ClientSession) (bytes : ByteArray)
    (deadlineMs : Option Nat := none) : Async Unit := do
  unless bytes.isEmpty do
    awaitApplicationWrite session.state Client.State.terminate session.writer session.outbound
      (← session.enqueue bytes deadlineMs) deadlineMs

private def rejectUnsolicited (session : ClientSession) (state : Client.State)
    (committed : ByteArray) : Std.AtomicT Client.State IO Unit := do
  set state.terminate
  finishFailure session.writer session.outbound fun () =>
    let alert := Client.sealFatalAlert state 10
    .flush committed ((alert.toOption.map (·.wireBytes)).getD .empty)
  throw (IO.userError "unsolicited TLS application data before HTTP/1 request")

private def feed (session : ClientSession) (beforeRequest : Bool) (chunk : ByteArray) :
    IO (Option ByteArray) :=
  session.state.atomically do
    let state ← get
    match Client.feedWithFailure state chunk with
    | .error failure =>
      unless state.fatalClosed do
        set failure.state.terminate
        finishFailure session.writer session.outbound (fun () => clientReply failure)
      clientErr (.error failure.error)
    | .ok output =>
      -- Commit a reciprocal KeyUpdate and the alert together. A separately
      -- queued response could otherwise look like a gap in the write epoch.
      if beforeRequest && !output.plaintext.isEmpty then
        rejectUnsolicited session output.state output.wireBytes
      set output.state
      unless output.wireBytes.isEmpty do
        discard <| enqueueOrTerminate session.writer session.outbound output.wireBytes Client.State.terminate
      if output.state.peerClosed && output.plaintext.isEmpty then
        pure none
      else
        pure (some output.plaintext)

/-- Process transport bytes and enqueue any reply. Return the last plaintext
before reporting authenticated EOF, even if both arrived in the same chunk. -/
def feedInbound (session : ClientSession) (chunk : ByteArray) : IO (Option ByteArray) :=
  feed session false chunk

/-- Skip control records under one optional absolute `IO.monoMsNow` deadline.
Return none on authenticated close or explicit cancellation. A timeout or
record-writer failure raises an error. -/
def recvApp (session : ClientSession) (readSize : UInt64 := 16384)
    (stopToken : Option Std.CancellationToken := none)
    (deadlineMs : Option Nat := none) : Async (Option ByteArray) :=
  recvApplication session.socket session.writer session.peerClosed session.receiveEOF
    (terminateSession session.state Client.State.terminate session.writer session.outbound)
    session.feedInbound readSize stopToken deadlineMs

/-- Strict HTTP/1 handoff. Poll for readable records at each boundary and
finish partial records under the original deadline. A ticket
or other control record is legal, but a response before the first request
is a fatal unexpected_message. HTTP/2 must instead retain eager SETTINGS.
The caller owns the sole reader and supplies an absolute monotonic deadline. -/
def ensureNoUnsolicitedApplicationData (session : ClientSession)
    (leftover : ByteArray) (deadlineMs : Nat)
    (stopToken : Option Std.CancellationToken := none) : Async Unit := do
  unless leftover.isEmpty do
    liftM (m := IO) <| session.state.atomically do rejectUnsolicited session (← get) .empty
  let result ← recvApplication session.socket session.writer session.peerClosed session.receiveEOF
    (terminateSession session.state Client.State.terminate session.writer session.outbound)
    (feed session true) 16384 stopToken (some deadlineMs)
    (session.state.atomically do pure (!(← get).decoder.buffered.isEmpty))
  checkHandshake stopToken (some deadlineMs) "HTTP/1 TLS handoff"
  if let some error ← session.writerFailure? then throw error
  if result.isNone then throw (IO.userError "TLS peer closed before HTTP/1 request")

/-- Stop admission and send close_notify after already sealed writes. -/
def closeNotify (session : ClientSession) : IO Unit := do
  session.state.atomically do
    let state ← get
    match Client.closeNotify state with
    | .ok output =>
        set output.state
        unless output.wireBytes.isEmpty do
          discard <| enqueueOrTerminate session.writer session.outbound output.wireBytes
            Client.State.terminate (closeNotify := true)
    | .error _ => pure ()

/-- Wake senders and stop ordinary writes immediately. A local fatal alert
retains its bounded drain opportunity in `close` or `retireOwned`. -/
def abort (session : ClientSession) : IO Unit :=
  abortRecordWriter session.writer session.outbound (preserveAlert := true)

/-- Gracefully close the session without parking a worker: enqueue close_notify,
bound and retire the exact record-writer task, then bound the exact socket
shutdown task.  `Async.race` is intentionally not used: its losing task would
continue unowned.  The native socket API cannot cancel an in-flight TCP write,
so that OS operation can outlive the Lean retirement bound. Repeated calls are
safe. -/
def close (session : ClientSession) : Async Unit := do
  try session.closeNotify catch _ => pure ()
  drainRecordWriter session.writer session.outbound
  shutdownSocket session.socket

/-- Retire under an external lifecycle owner. Bound the local fatal alert
drain, otherwise join the exact writer directly. The owner calls `abort`
before cancelling its retained retirement task at its own deadline. -/
def retireOwned (session : ClientSession) : Async Unit := do
  try session.closeNotify catch _ => pure ()
  joinRecordWriter session.writer session.outbound
  try session.socket.shutdown catch _ => pure ()

end ClientSession

namespace ServerSession

/-- Establish a TLS server session over an accepted socket (runs the handshake).

Also returns any application plaintext the client coalesced behind its Finished
flight (a fast client's first application bytes — e.g. the HTTP/2 preface —
routinely arrive in the same transport chunk).  The caller must feed those bytes
to the session's consumer before its first read; discarding them loses the head
of the application stream. -/
def establishWithLeftover (socket : TCP.Socket.Client) (config : Server.Config)
    (readSize : UInt64 := 16384) (stopToken : Option Std.CancellationToken := none)
    (writerLimits : Http2.WriterLimits := {}) (deadlineMs : Option Nat := none) :
    Async (ServerSession × ByteArray) := do
  writerLimits.validate
  let (state, leftover) ← serverHandshake socket config readSize stopToken deadlineMs
  let outbound ← Std.CloseableChannel.new
  let stateMutex ← Std.Mutex.new state
  let writer ← startWriter socket outbound writerLimits
  try checkHandshake stopToken deadlineMs "TLS server handshake"
  catch error =>
    abortRecordWriter writer outbound
    drainRecordWriter writer outbound
    throw error
  pure ({ socket := socket, state := stateMutex, outbound := outbound, writer := writer },
    leftover)

/-- Deprecated session-only entry point. This wrapper discards application
plaintext coalesced with the client's Finished flight. Servers whose clients
may coalesce an application record must use `establishWithLeftover`. -/
@[deprecated establishWithLeftover +typeChanged (since := "2026-08-05")]
def establish (socket : TCP.Socket.Client) (config : Server.Config)
    (readSize : UInt64 := 16384) (stopToken : Option Std.CancellationToken := none)
    (deadlineMs : Option Nat := none) : Async ServerSession := do
  let (session, _) ← establishWithLeftover socket config readSize stopToken (deadlineMs := deadlineMs)
  pure session

/-- The ALPN protocol negotiated with the client, if any (e.g. "h2"). -/
def alpnSelected (session : ServerSession) : IO (Option String) :=
  session.state.atomically do pure (← get).alpnSelected

/-- The SNI host the client requested, if any. -/
def peerServerName (session : ServerSession) : IO (Option String) :=
  session.state.atomically do pure (← get).peerServerName

/-- The peer path authenticated by the engine after verifying Finished.
Absent when the handshake did not authenticate a certificate chain. -/
def verifiedPeerChain? (session : ServerSession) : IO (Option TLS13.X509.Chain.VerifiedChain) :=
  session.state.atomically do pure (← get).verifiedPeerChain?

/-- Check before reading again when the last plaintext and close_notify
may have arrived together. -/
def peerClosed (session : ServerSession) : IO Bool :=
  session.state.atomically do pure (← get).peerClosed

/-- Validate transport EOF. A truncated session cannot be resumed or written. -/
def receiveEOF (session : ServerSession) : IO Unit :=
  session.state.atomically do
    let state ← get
    match Server.receiveEOF state with
    | .ok () => pure ()
    | .error error =>
      unless state.fatalClosed do
        set state.terminate
        abortRecordWriter session.writer session.outbound
      serverErr (.error error)

/-- Resolves when a send fails or the writer is stopped. -/
def writerFailureSelector (session : ServerSession) : Std.Async.Selector Unit :=
  session.writer.failureToken.selector

/-- The first synchronous or asynchronous writer failure, if any. -/
def writerFailure? (session : ServerSession) : IO (Option IO.Error) :=
  session.writer.failure?

def writerStats (session : ServerSession) : BaseIO Http2.WriterStats :=
  session.writer.budget.snapshot

private def enqueue (session : ServerSession) (bytes : ByteArray)
    (deadlineMs : Option Nat := none) : IO Nat :=
  enqueueApplication session.state session.writer session.outbound bytes deadlineMs
    Server.State.terminate (·.localClosed) (·.writeKeys?)
    (fun state => do
      let out ← serverErr (Server.requestKeyUpdate state false)
      pure (out.state, out.wireBytes))
    (fun state chunk => do
      let out ← serverErr (Server.sealApplication state chunk)
      pure (out.state, out.wireBytes))

/-- Seal and enqueue all records in sequence order under the session lock. -/
def send (session : ServerSession) (bytes : ByteArray) : IO Unit := do
  unless bytes.isEmpty do discard <| session.enqueue bytes

/-- Wait for the entire batch, including any KeyUpdate, until an optional
absolute `IO.monoMsNow` deadline. Timeout terminates the connection. -/
def sendAcknowledged (session : ServerSession) (bytes : ByteArray)
    (deadlineMs : Option Nat := none) : Async Unit := do
  unless bytes.isEmpty do
    awaitApplicationWrite session.state Server.State.terminate session.writer session.outbound
      (← session.enqueue bytes deadlineMs) deadlineMs

/-- Process transport bytes and enqueue any reply. Return the last plaintext
before reporting authenticated EOF, even if both arrived in the same chunk. -/
def feedInbound (session : ServerSession) (chunk : ByteArray) : IO (Option ByteArray) :=
  session.state.atomically do
    let state ← get
    match Server.feedWithFailure state chunk with
    | .error failure =>
      unless state.fatalClosed do
        set failure.state.terminate
        finishFailure session.writer session.outbound (fun () => serverReply failure)
      serverErr (.error failure.error)
    | .ok output =>
      set output.state
      unless output.wireBytes.isEmpty do
        discard <| enqueueOrTerminate session.writer session.outbound output.wireBytes Server.State.terminate
      if output.state.peerClosed && output.plaintext.isEmpty then
        pure none
      else
        pure (some output.plaintext)

/-- Skip control records under one optional absolute `IO.monoMsNow` deadline.
Return none on authenticated close or explicit cancellation. A timeout or
record-writer failure raises an error. -/
def recvApp (session : ServerSession) (readSize : UInt64 := 16384)
    (stopToken : Option Std.CancellationToken := none)
    (deadlineMs : Option Nat := none) : Async (Option ByteArray) :=
  recvApplication session.socket session.writer session.peerClosed session.receiveEOF
    (terminateSession session.state Server.State.terminate session.writer session.outbound)
    session.feedInbound readSize stopToken deadlineMs

/-- Stop admission and send close_notify after already sealed writes. -/
def closeNotify (session : ServerSession) : IO Unit := do
  session.state.atomically do
    let state ← get
    match Server.closeNotify state with
    | .ok output =>
        set output.state
        unless output.wireBytes.isEmpty do
          discard <| enqueueOrTerminate session.writer session.outbound output.wireBytes
            Server.State.terminate (closeNotify := true)
    | .error _ => pure ()

/-- Wake senders and stop ordinary writes immediately. A local fatal alert
retains its bounded drain opportunity in `close` or `retireOwned`. -/
def abort (session : ServerSession) : IO Unit :=
  abortRecordWriter session.writer session.outbound (preserveAlert := true)

/-- Close the record queue and cooperatively await its exact writer. The normal
path preserves wire order through the last sealed record (GOAWAY/close_notify);
after 200 ms a stalled writer is cancelled so a non-reading peer cannot make
server teardown unbounded. No worker is parked in either path and no losing
timer task is left running. -/
def drainWriter (session : ServerSession) : Async Unit := do
  drainRecordWriter session.writer session.outbound

/-- Gracefully retire a server session, including close_notify, its exact
record writer, and bounded write-side socket shutdown. -/
def close (session : ServerSession) : Async Unit := do
  try session.closeNotify catch _ => pure ()
  session.drainWriter
  shutdownSocket session.socket

/-- Retire under an external lifecycle owner without spawning internal timeout
children. See `ClientSession.retireOwned` for the ownership contract. -/
def retireOwned (session : ServerSession) : Async Unit := do
  try session.closeNotify catch _ => pure ()
  joinRecordWriter session.writer session.outbound
  try session.socket.shutdown catch _ => pure ()

end ServerSession

end Tls
end Http2
