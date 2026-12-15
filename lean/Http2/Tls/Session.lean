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

private def handshakeSendRetireTimeoutMs : Nat := 200

/-- Cancel the exact Lean send task and give it a bounded opportunity to
observe completion. A libuv send already in flight can outlive that bound, but
no TLS state-machine or cleanup continuation remains attached to it. -/
private def cancelAndRetireHandshakeSend (task : AsyncTask Unit) : Async Unit := do
  IO.cancel task
  let mut finished ← IO.hasFinished task
  for _ in [0:handshakeSendRetireTimeoutMs] do
    if finished then break
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 1)
    finished ← IO.hasFinished task
  if finished then
    try Async.ofAsyncTask task catch _ => pure ()

private inductive HandshakeSendEvent where
  | sent
  | stop

/-- Race each handshake write against the sticky stop token. The owner retires
the exact task on cancellation even when the peer never reads the flight. -/
private def sendHandshakeBytes (socket : TCP.Socket.Client) (bytes : ByteArray)
    (stopToken : Option Std.CancellationToken) (side : String) : Async Unit := do
  match stopToken with
  | none => socket.send bytes
  | some token =>
      let task ← Async.toIO (socket.send bytes)
      let event ← Selectable.one #[
        Selectable.case (asyncTaskSelector task) fun _ => pure HandshakeSendEvent.sent,
        Selectable.case token.selector fun _ => pure HandshakeSendEvent.stop
      ]
      match event with
      | .sent => pure ()
      | .stop =>
          cancelAndRetireHandshakeSend task
          throw (IO.userError s!"TLS {side} handshake send cancelled")

/-! ## Handshake drivers (run once, synchronously, at connection setup). -/

private inductive ReadEvent where
  | received (chunk? : Option ByteArray)
  | stop

private def nextReadEvent (socket : TCP.Socket.Client) (readSize : UInt64)
    (stopToken : Option Std.CancellationToken) : Async ReadEvent :=
  match stopToken with
  | none => ReadEvent.received <$> socket.recv? readSize
  | some token =>
      Selectable.one #[
        Selectable.case (socket.recvSelector readSize) fun chunk? =>
          pure (ReadEvent.received chunk?),
        Selectable.case token.selector fun _ => pure ReadEvent.stop
      ]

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
    (leftover : ByteArray) : Async (Client.State × ByteArray) := do
  if state.connected then
    pure (state, leftover)
  else
    let chunk ← match ← nextReadEvent socket readSize stopToken with
      | .stop => throw (IO.userError "TLS client handshake cancelled")
      | .received none =>
          clientErr (.error .unexpectedEOF)
      | .received (some chunk) => pure chunk
    let output ← match Client.feedWithFailure state chunk with
      | .ok output => pure output
      | .error failure =>
        if let .flush committed alert := clientReply failure then
          flushFailure (fun bytes => sendHandshakeBytes socket bytes stopToken "client") committed alert
        clientErr (.error failure.error)
    unless output.wireBytes.isEmpty do
      sendHandshakeBytes socket output.wireBytes stopToken "client"
    clientHandshakeLoop socket readSize output.state stopToken
      (leftover.append output.plaintext)

def clientHandshake (socket : TCP.Socket.Client) (config : Client.Config)
    (readSize : UInt64 := 16384) (stopToken : Option Std.CancellationToken := none) :
    Async (Client.State × ByteArray) := do
  let hello ← clientErr (Client.start config)
  sendHandshakeBytes socket hello.wireBytes stopToken "client"
  clientHandshakeLoop socket readSize hello.state stopToken ByteArray.empty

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
    (leftover : ByteArray) : Async (Server.State × ByteArray) := do
  if state.connected then
    pure (state, leftover)
  else
    let chunk ← match ← nextReadEvent socket readSize stopToken with
      | .stop => throw (IO.userError "TLS server handshake cancelled")
      | .received none =>
          serverErr (.error .unexpectedEOF)
      | .received (some chunk) => pure chunk
    let output ← match Server.feedWithFailure state chunk with
      | .ok output => pure output
      | .error failure =>
        if let .flush committed alert := serverReply failure then
          flushFailure (fun bytes => sendHandshakeBytes socket bytes stopToken "server") committed alert
        serverErr (.error failure.error)
    unless output.wireBytes.isEmpty do
      sendHandshakeBytes socket output.wireBytes stopToken "server"
    serverHandshakeLoop socket readSize output.state stopToken
      (leftover.append output.plaintext)

def serverHandshake (socket : TCP.Socket.Client) (config : Server.Config)
    (readSize : UInt64 := 16384) (stopToken : Option Std.CancellationToken := none) :
    Async (Server.State × ByteArray) :=
  serverHandshakeLoop socket readSize (Server.start config) stopToken ByteArray.empty

/-! ## Sessions. -/

private structure RecordAckWaiter where
  sequence : Nat
  promise : IO.Promise (Except IO.Error Unit)

private structure RecordAckState where
  enqueued : Nat := 0
  /-- Last batch granted permission to start, including an in-flight send. -/
  submitted : Nat := 0
  completed : Nat := 0
  activeSend? : Option (AsyncTask Unit) := none
  failure : Option IO.Error := none
  waiters : Array RecordAckWaiter := #[]
  /-- A terminal batch can only be admitted when it is next to submit. -/
  alertOffset? : Option Nat := none

private structure RecordWriter where
  task : AsyncTask Unit
  failure : IO.Ref (Option IO.Error)
  failureToken : Std.CancellationToken
  acknowledgements : Std.Mutex RecordAckState
  budget : Http2.WriterBudget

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

private def completeRecordWrite (acknowledgements : Std.Mutex RecordAckState) : IO Unit := do
  let ready ← acknowledgements.atomically do
    let state ← get
    if state.failure.isSome then return #[]
    let completed := state.completed + 1
    let mut ready := #[]
    let mut pending := #[]
    for waiter in state.waiters do
      if waiter.sequence ≤ completed then
        ready := ready.push waiter.promise
      else
        pending := pending.push waiter
    set { state with completed, activeSend? := none, waiters := pending }
    pure ready
  for promise in ready do
    promise.resolve (.ok ())

private def failRecordWrites (acknowledgements : Std.Mutex RecordAckState)
    (error : IO.Error) : IO Unit := do
  let (waiters, activeSend?) ← acknowledgements.atomically do
    let state ← get
    set { state with failure := some error, waiters := #[], activeSend? := none }
    pure (state.waiters, state.activeSend?)
  if let some task := activeSend? then IO.cancel task
  for waiter in waiters do
    waiter.promise.resolve (.error error)

private def discardRecordQueue (outbound : Std.CloseableChannel ByteArray)
    (budget : Http2.WriterBudget) : BaseIO Unit := do
  for _ in [:budget.limits.maxItems] do
    let some bytes ← outbound.tryRecv | break
    budget.release bytes.size

/-- Claim the batch under the lock, then start the transport outside it.
An abort either takes the registered task or wins the race to registration.
In both cases the writer still owns the charge until the send completes. -/
private def submitRecord (acks : Std.Mutex RecordAckState) (write : ByteArray → Async Unit)
    (bytes : ByteArray) : IO (Option (AsyncTask Unit × Option ByteArray)) := do
  let permission ← acks.atomically do
    let state ← get
    if state.failure.isSome then return none
    -- Both parts of a terminal batch share one sequence and acknowledgement.
    set { state with submitted := state.completed + 1, alertOffset? := none }
    return some state.alertOffset?
  let some offset? := permission | return none
  let (first, alert?) := match offset? with
    | some offset => (bytes.extract 0 offset, some (bytes.extract offset bytes.size))
    | none => (bytes, none)
  let task ← Async.toIO (write first)
  let registered ← acks.atomically do
    let state ← get
    if state.failure.isSome then return false
    set { state with activeSend? := some task }
    return true
  unless registered do IO.cancel task
  return some (task, alert?)

/-- Drain the FIFO cooperatively. A terminal alert in the same budget
reservation as a committed reply has its own write, conditional on success. -/
private partial def writerLoop (write : ByteArray → Async Unit)
    (outbound : Std.CloseableChannel ByteArray) (failure : IO.Ref (Option IO.Error))
    (failureToken : Std.CancellationToken)
    (acknowledgements : Std.Mutex RecordAckState) (budget : Http2.WriterBudget) : Async Unit := do
  match ← await (← outbound.recv) with
  | none => pure ()
  | some bytes =>
      let some (task, alert?) ← submitRecord acknowledgements write bytes
        | budget.release bytes.size
      let outcome ← try
          Async.ofAsyncTask task
          if let some alert := alert? then
            if let some (sent, _) ← submitRecord acknowledgements write alert then
              Async.ofAsyncTask sent
          pure (Except.ok ())
        catch error => pure (Except.error error)
      budget.release bytes.size
      match outcome with
      | .ok () =>
          completeRecordWrite acknowledgements
          writerLoop write outbound failure failureToken acknowledgements budget
      | .error err =>
        budget.close
        failure.set (some err)
        failRecordWrites acknowledgements err
        discard <| outbound.close.toBaseIO
        discardRecordQueue outbound budget
        discard <| Http2.CancellationToken.cancel failureToken
          (reason := Std.CancellationReason.shutdown)

private def startWriterWith (write : ByteArray → Async Unit)
    (outbound : Std.CloseableChannel ByteArray)
    (limits : Http2.WriterLimits) : IO RecordWriter := do
  let failure ← IO.mkRef (none : Option IO.Error)
  let failureToken ← Std.CancellationToken.new
  let acknowledgements ← Std.Mutex.new {}
  let budget ← Http2.WriterBudget.create limits
  let task ← Async.toIO
    (writerLoop write outbound failure failureToken acknowledgements budget)
  pure {
    task := task,
    failure := failure,
    failureToken := failureToken,
    acknowledgements := acknowledgements
    budget
  }

private def startWriter (socket : TCP.Socket.Client)
    (outbound : Std.CloseableChannel ByteArray) (limits : Http2.WriterLimits) : IO RecordWriter :=
  startWriterWith socket.send outbound limits

private def enqueueRecord (writer : RecordWriter) (outbound : Std.CloseableChannel ByteArray)
    (bytes : ByteArray) (alertOffset? : Option Nat := none) : IO Nat := do
  unless ← writer.budget.reserve bytes.size do
    let error := IO.userError "TLS writer queue capacity exceeded or writer closed"
    writer.budget.close
    writer.failure.set (some error)
    failRecordWrites writer.acknowledgements error
    discard <| outbound.close.toBaseIO
    discardRecordQueue outbound writer.budget
    discard <| Http2.CancellationToken.cancel writer.failureToken
      (reason := Std.CancellationReason.shutdown)
    throw error
  let sequence? : Except IO.Error Nat ← writer.acknowledgements.atomically do
    let state ← get
    match state.failure with
    | some error => pure (.error error)
    | none =>
        let sequence := state.enqueued + 1
        set { state with enqueued := sequence, alertOffset? }
        pure (.ok sequence)
  let sequence ← match sequence? with
    | .ok sequence => pure sequence
    | .error error =>
      writer.budget.release bytes.size
      throw error
  let sent ← (Std.CloseableChannel.Sync.send outbound bytes).toBaseIO
  match sent with
  | .ok () => pure sequence
  | .error _ =>
    writer.budget.release bytes.size
    let error := (← writer.failure.get).getD
      (IO.userError "TLS record writer is closed")
    failRecordWrites writer.acknowledgements error
    throw error

/-- The caller has already committed the TLS state that sealed these bytes.
An admission failure makes that state unusable, even after a key change. -/
private def enqueueOrTerminate {σ : Type} (writer : RecordWriter)
    (outbound : Std.CloseableChannel ByteArray) (bytes : ByteArray)
    (terminate : σ → σ) : Std.AtomicT σ IO Nat := do
  try
    enqueueRecord writer outbound bytes
  catch error =>
    modify terminate
    throw error

private def awaitRecordWrite (writer : RecordWriter) (sequence : Nat) : Async Unit := do
  let promise : IO.Promise (Except IO.Error Unit) ← IO.Promise.new
  let registered? : Except IO.Error Bool ← writer.acknowledgements.atomically do
    let state ← get
    match state.failure with
    | some error => pure (.error error)
    | none =>
        if sequence ≤ state.completed then
          pure (.ok false)
        else
          set { state with waiters := state.waiters.push { sequence := sequence, promise := promise } }
          pure (.ok true)
  match registered? with
  | .error error => throw error
  | .ok false => pure ()
  | .ok true =>
      match ← Async.ofTask promise.result? with
      | some (.ok ()) => pure ()
      | some (.error error) => throw error
      | none => throw (IO.userError "TLS record write acknowledgement was dropped")

private def recordWriterStoppedError : IO.Error :=
  IO.userError "TLS record writer was stopped"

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
    (bytes : ByteArray) (terminate : σ → σ) (writeKeys? : σ → Option Record.TrafficKeys)
    (rotate : σ → IO (σ × ByteArray))
    (protect : σ → ByteArray → IO (σ × ByteArray)) : IO Nat := do
  mutex.atomically do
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
    set state
    enqueueOrTerminate writer outbound wire terminate

/-- Stop admission, wake every acknowledged sender, and request cancellation of
the exact writer task.  This is deliberately synchronous so a transport abort
does not need to launch an unowned cleanup task.  A native TCP write already in
flight has no cancellation primitive in the pinned socket API and can outlive
the Lean task's cancellation request. -/
private def abortRecordWriter (writer : RecordWriter)
    (outbound : Std.CloseableChannel ByteArray) : IO Unit := do
  writer.budget.close
  failRecordWrites writer.acknowledgements recordWriterStoppedError
  discard <| outbound.close.toBaseIO
  discardRecordQueue outbound writer.budget
  discard <| Http2.CancellationToken.cancel writer.failureToken
    (reason := Std.CancellationReason.shutdown)
  IO.cancel writer.task

private def finishFailure (writer : RecordWriter) (outbound : Std.CloseableChannel ByteArray)
    (reply : Unit → FailureReply) : IO Unit := do
  -- Fence submission in the same critical section as the backlog check.
  -- Discarding any sealed batch leaves a sequence gap, so in that case
  -- neither seal an alert nor send the failing read's committed prefix.
  let abort ← writer.acknowledgements.atomically do
    let state ← get
    if state.failure.isSome then return true
    if state.enqueued == state.submitted then return false
    set { state with failure := some recordWriterStoppedError }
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

private def waitTaskWithin (task : AsyncTask α) (timeoutMs : Nat) : Async Bool := do
  let mut finished ← IO.hasFinished task
  for _ in [0:timeoutMs] do
    if finished then break
    Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 1)
    finished ← IO.hasFinished task
  pure finished

private def retireFinishedTask (task : AsyncTask α) : Async Unit := do
  if ← IO.hasFinished task then
    try discard <| Async.ofAsyncTask task catch _ => pure ()

private def drainRecordWriter (writer : RecordWriter)
    (outbound : Std.CloseableChannel ByteArray) : Async Unit := do
  writer.budget.close
  discard <| outbound.close.toBaseIO
  unless ← waitTaskWithin writer.task 200 do
    abortRecordWriter writer outbound
  retireFinishedTask writer.task

private def joinRecordWriter (writer : RecordWriter)
    (outbound : Std.CloseableChannel ByteArray) : Async Unit := do
  writer.budget.close
  discard <| outbound.close.toBaseIO
  try Async.ofAsyncTask writer.task catch _ => pure ()

private def shutdownSocket (socket : TCP.Socket.Client) : Async Unit := do
  let task ← Async.toIO socket.shutdown
  unless ← waitTaskWithin task 200 do IO.cancel task
  retireFinishedTask task

namespace TestSupport

structure WriterProbe where
  enqueue : ByteArray → IO (Async Unit)
  stop : IO Unit
  join : Async Unit
  stats : BaseIO Http2.WriterStats

/-- Runs the production TLS record queue and exact sequence acknowledgements
against a deterministic transport; no substitute reservation-only model. -/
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
    (writerLimits : Http2.WriterLimits := {}) :
    Async (ClientSession × ByteArray) := do
  writerLimits.validate
  let (state, leftover) ← clientHandshake socket config readSize stopToken
  let outbound ← Std.CloseableChannel.new
  let stateMutex ← Std.Mutex.new state
  let writer ← startWriter socket outbound writerLimits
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
    (readSize : UInt64 := 16384) (stopToken : Option Std.CancellationToken := none) :
    Async ClientSession := do
  let (session, _) ← establishWithLeftover socket config readSize stopToken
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

/-- Resolves exactly when the client record writer's socket send fails. -/
def writerFailureSelector (session : ClientSession) : Std.Async.Selector Unit :=
  session.writer.failureToken.selector

/-- The socket error that stopped the client record writer, if any. -/
def writerFailure? (session : ClientSession) : IO (Option IO.Error) :=
  session.writer.failure.get

def writerStats (session : ClientSession) : BaseIO Http2.WriterStats :=
  session.writer.budget.snapshot

private def enqueue (session : ClientSession) (bytes : ByteArray) : IO Nat :=
  enqueueApplication session.state session.writer session.outbound bytes
    Client.State.terminate (·.writeKeys?)
    (fun state => do
      let out ← clientErr (Client.requestKeyUpdate state false)
      pure (out.state, out.wireBytes))
    (fun state chunk => do
      let out ← clientErr (Client.sealApplication state chunk)
      pure (out.state, out.wireBytes))

/-- Seal and enqueue all records in sequence order under the session lock. -/
def send (session : ClientSession) (bytes : ByteArray) : IO Unit := do
  unless bytes.isEmpty do discard <| session.enqueue bytes

/-- Wait for the socket write of the entire batch, including any KeyUpdate. -/
def sendAcknowledged (session : ClientSession) (bytes : ByteArray) : Async Unit := do
  unless bytes.isEmpty do
    let sequence ← session.enqueue bytes
    awaitRecordWrite session.writer sequence

/-- Process transport bytes and enqueue any reply. Return the last plaintext
before reporting authenticated EOF, even if both arrived in the same chunk. -/
def feedInbound (session : ClientSession) (chunk : ByteArray) : IO (Option ByteArray) :=
  session.state.atomically do
    let state ← get
    match Client.feedWithFailure state chunk with
    | .error failure =>
      unless state.fatalClosed do
        set failure.state.terminate
        finishFailure session.writer session.outbound (fun () => clientReply failure)
      clientErr (.error failure.error)
    | .ok output =>
      set output.state
      unless output.wireBytes.isEmpty do
        discard <| enqueueOrTerminate session.writer session.outbound output.wireBytes Client.State.terminate
      if output.state.peerClosed && output.plaintext.isEmpty then
        pure none
      else
        pure (some output.plaintext)

/-- Enqueue a close_notify (best effort). -/
def closeNotify (session : ClientSession) : IO Unit := do
  session.state.atomically do
    let state ← get
    match Client.closeNotify state with
    | .ok output =>
        set output.state
        unless output.wireBytes.isEmpty do
          discard <| enqueueOrTerminate session.writer session.outbound output.wireBytes Client.State.terminate
    | .error _ => pure ()

/-- Promptly stop the session writer and wake any callers waiting for exact
record acknowledgement.  Resource retirement remains the responsibility of
`close`, which owns the corresponding writer join and socket shutdown. -/
def abort (session : ClientSession) : IO Unit :=
  abortRecordWriter session.writer session.outbound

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

/-- Retire under an external lifecycle owner. Unlike `close`, this operation
does not create internal timeout children: it directly joins the exact record
writer and then directly awaits write-side shutdown. The owner must call
`abort` to wake an obstructed acknowledged writer before cancelling its retained
retirement task at its own deadline. -/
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
    (writerLimits : Http2.WriterLimits := {}) :
    Async (ServerSession × ByteArray) := do
  writerLimits.validate
  let (state, leftover) ← serverHandshake socket config readSize stopToken
  let outbound ← Std.CloseableChannel.new
  let stateMutex ← Std.Mutex.new state
  let writer ← startWriter socket outbound writerLimits
  pure ({ socket := socket, state := stateMutex, outbound := outbound, writer := writer },
    leftover)

/-- Deprecated session-only entry point. This wrapper discards application
plaintext coalesced with the client's Finished flight. Servers whose clients
may coalesce an application record must use `establishWithLeftover`. -/
@[deprecated establishWithLeftover +typeChanged (since := "2026-08-05")]
def establish (socket : TCP.Socket.Client) (config : Server.Config)
    (readSize : UInt64 := 16384) (stopToken : Option Std.CancellationToken := none) :
    Async ServerSession := do
  let (session, _) ← establishWithLeftover socket config readSize stopToken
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

/-- Resolves exactly when the record writer's socket send fails. -/
def writerFailureSelector (session : ServerSession) : Std.Async.Selector Unit :=
  session.writer.failureToken.selector

/-- The socket error that stopped the record writer, if any. -/
def writerFailure? (session : ServerSession) : IO (Option IO.Error) :=
  session.writer.failure.get

def writerStats (session : ServerSession) : BaseIO Http2.WriterStats :=
  session.writer.budget.snapshot

private def enqueue (session : ServerSession) (bytes : ByteArray) : IO Nat :=
  enqueueApplication session.state session.writer session.outbound bytes
    Server.State.terminate (·.writeKeys?)
    (fun state => do
      let out ← serverErr (Server.requestKeyUpdate state false)
      pure (out.state, out.wireBytes))
    (fun state chunk => do
      let out ← serverErr (Server.sealApplication state chunk)
      pure (out.state, out.wireBytes))

/-- Seal and enqueue all records in sequence order under the session lock. -/
def send (session : ServerSession) (bytes : ByteArray) : IO Unit := do
  unless bytes.isEmpty do discard <| session.enqueue bytes

/-- Wait for the socket write of the entire batch, including any KeyUpdate. -/
def sendAcknowledged (session : ServerSession) (bytes : ByteArray) : Async Unit := do
  unless bytes.isEmpty do
    let sequence ← session.enqueue bytes
    awaitRecordWrite session.writer sequence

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

/-- Receive one non-empty application chunk on demand, skipping control
records. Return none on authenticated close or explicit cancellation only. -/
partial def recvApp (session : ServerSession) (readSize : UInt64 := 16384)
    (stopToken : Option Std.CancellationToken := none) : Async (Option ByteArray) := do
  if ← session.peerClosed then
    session.receiveEOF
    return none
  match ← nextReadEvent session.socket readSize stopToken with
  | .stop => pure none
  | .received none =>
      session.receiveEOF
      pure none
  | .received (some raw) =>
      match ← session.feedInbound raw with
      | none => pure none
      | some plaintext =>
          if plaintext.isEmpty then recvApp session readSize stopToken else pure (some plaintext)

def closeNotify (session : ServerSession) : IO Unit := do
  session.state.atomically do
    let state ← get
    match Server.closeNotify state with
    | .ok output =>
        set output.state
        unless output.wireBytes.isEmpty do
          discard <| enqueueOrTerminate session.writer session.outbound output.wireBytes Server.State.terminate
    | .error _ => pure ()

/-- Promptly stop the session writer and wake acknowledged senders. -/
def abort (session : ServerSession) : IO Unit :=
  abortRecordWriter session.writer session.outbound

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
