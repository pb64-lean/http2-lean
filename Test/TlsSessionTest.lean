module

import Std.Sync.Barrier
import all Http2.Tls.Session
import all Http2.WriterBudget

open Std.Async Tls Http2.Tls

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def expectError (action : IO α) (message : String) : IO Unit := do
  let error ← try
      discard action
      pure "unexpected success"
    catch error => pure (toString error)
  check (error == message) s!"expected {message}, got {error}"

private def keys (seed : UInt8) (seq : UInt64) : IO Record.TrafficKeys := do
  let keys ← IO.ofExcept (Record.deriveTrafficKeys ⟨Array.replicate 32 seed⟩ .aes128GcmSha256)
  return { keys with seq }

/-- Place both peers at the same application epochs without encrypting millions
of setup records. The real session writers use deterministic transports. -/
private def sessions (writeClient writeServer : ByteArray → Async Unit)
    (seq : UInt64 := 0) (limits : Http2.WriterLimits := {}) :
    IO (ClientSession × ServerSession) := do
  let c ← keys 1 seq
  let s ← keys 2 seq
  let clientQueue ← Std.CloseableChannel.new
  let serverQueue ← Std.CloseableChannel.new
  let client : ClientSession := {
    socket := ← TCP.Socket.Client.mk
    state := ← Std.Mutex.new { (default : Client.State) with
      phase := .connected, suite := c.suite, writeKeys? := some c, readKeys? := some s }
    outbound := clientQueue
    writer := ← startWriterWith writeClient clientQueue limits }
  let server : ServerSession := {
    socket := ← TCP.Socket.Client.mk
    state := ← Std.Mutex.new { (default : Server.State) with
      phase := .connected, suite := s.suite, writeKeys? := some s, readKeys? := some c }
    outbound := serverQueue
    writer := ← startWriterWith writeServer serverQueue limits }
  return (client, server)

private def soft : UInt64 := (Record.maxRecordsPerKey .aes128GcmSha256 - 1024).toUInt64

private def testRekey (acknowledged : Bool) : IO Unit := do
  check (!(← keys 1 (soft - 1)).shouldRekey && (← keys 1 soft).shouldRekey)
    "test does not straddle the AES-GCM rotation boundary"
  let payload := ByteArray.mk (Array.replicate (Record.maxPlaintextLength + 3) 37)
  -- Two unpadded application records plus the protected five-byte KeyUpdate.
  let size := payload.size + 2 * 22 + 27
  let fromClient ← IO.mkRef (Array.empty : Array ByteArray)
  let fromServer ← IO.mkRef (Array.empty : Array ByteArray)
  let (client, server) ← sessions (fun b => fromClient.modify (·.push b))
    (fun b => fromServer.modify (·.push b)) (soft - 1) { maxBytes := size, maxItems := 1 }
  if acknowledged then
    (client.sendAcknowledged payload).block
    (server.sendAcknowledged payload).block
  else
    client.send payload
    server.send payload
  (joinRecordWriter client.writer client.outbound).block
  (joinRecordWriter server.writer server.outbound).block
  let cs ← fromClient.get
  let ss ← fromServer.get
  check (cs.size == 1 && ss.size == 1 && cs[0]!.size == size && ss[0]!.size == size)
    "rekey and application records did not use a single exact-size admission"
  check ((← client.writerStats).peakBytes == size && (← server.writerStats).peakBytes == size)
    "writer did not account for the encrypted KeyUpdate"
  check ((← server.feedInbound cs[0]!) == some payload && (← client.feedInbound ss[0]!) == some payload)
    "rekeyed application data was reordered or lost"
  let c ← client.state.atomically get
  let s ← server.state.atomically get
  check (c.sendingKeyUpdates == 1 && s.sendingKeyUpdates == 1 &&
    c.writeKeys?.any (·.seq == 1) && s.writeKeys?.any (·.seq == 1) &&
    c.writeKeys? == s.readKeys? && s.writeKeys? == c.readKeys?)
    "peers did not rotate exactly between the two application records"

/-- The preflight limit includes a mid-batch KeyUpdate. No record is sealed,
but the caller's failed write must wake readers and prevent a retry. -/
private def testOversized : IO Unit := do
  let payload := ByteArray.mk (Array.replicate (Record.maxPlaintextLength + 3) 37)
  let limit := payload.size + 2 * 22 + 27 - 1
  let (client, server) ← sessions (fun _ => pure ()) (fun _ => pure ())
    (soft - 1) { maxBytes := limit }
  let error := "TLS application write exceeds writer byte bound"
  expectError (client.send payload) error
  expectError (server.sendAcknowledged payload).block error
  for failure in [← client.writerFailure?, ← server.writerFailure?] do
    check (failure.map toString == some error) "synchronous write failure was not published"
  for selector in [client.writerFailureSelector, server.writerFailureSelector] do
    check (← selector.tryFn.block).isSome "synchronous write failure did not wake readers"
  let c ← client.state.atomically get
  let s ← server.state.atomically get
  check (c.fatalClosed && s.fatalClosed && c.sendingKeyUpdates == 0 && s.sendingKeyUpdates == 0 &&
    c.writeKeys?.isNone && s.writeKeys?.isNone) "oversized write was not terminal before rekey"
  for stats in [← client.writerStats, ← server.writerStats] do
    check (stats.closed && stats.peakItems == 0) "oversized write reached the queue"
  expectError server.recvApp.block error
  client.close.block
  server.close.block

private def testCompletedBeforeFailure : IO Unit := do
  let probe ← TestSupport.startWriter (fun bytes => do
    if bytes == "second".toUTF8 then throw (IO.userError "second write failed")) {}
  let first ← probe.enqueue "first".toUTF8
  let second ← probe.enqueue "second".toUTF8
  expectError second.block "second write failed"
  -- Delay even registering the first waiter until the later failure is sticky.
  first.block
  probe.join.block

/-- Re-enter abort while the first listener runs. The second waiter on the
same batch must already have its original outcome when abort returns. -/
private def testConcurrentRecordAcks (completed : Bool) : IO Unit := do
  let first ← IO.Promise.new
  let second ← IO.Promise.new
  let queued ← IO.Promise.new
  let acks ← Std.Mutex.new ({
    enqueued := 2, submitted := 1
    waiters := #[⟨1, first⟩, ⟨1, second⟩, ⟨2, queued⟩] } : RecordAckState)
  let listener : AsyncTask Unit ← IO.mapTask (fun _ => do
    discard <| failRecordWrites acks recordWriterStoppedError
    check ((← second.isResolved) && (← queued.isResolved)) "abort left unresolved TLS ACKs")
    first.result? (sync := true)
  if completed then completeRecordWrite acks
  else discard <| failRecordWrites acks (IO.userError "transport failed")
  listener.block
  let some (.error error) := queued.result?.get
    | throw (IO.userError "queued TLS batch was not failed")
  let expected := if completed then toString recordWriterStoppedError else "transport failed"
  check (toString error == expected) "abort replaced the queued TLS failure"
  match second.result?.get with
  | some (.ok ()) => check completed "failed TLS batch acknowledged as written"
  | some (.error error) =>
    check (!completed && toString error == "transport failed") "abort replaced a TLS ACK"
  | none => throw (IO.userError "dropped TLS ACK")
  check (← acks.atomically get).waiters.isEmpty "reentrant TLS ACK publication retained waiters"

/-- Wait for the writer to register the suspended transport. A split batch
may still hold the completed task for its first part. -/
private def registeredSend (writer : RecordWriter) : IO (AsyncTask Unit) := do
  for _ in [:1000] do
    if let some task := (← writer.acknowledgements.atomically get).activeSend? then
      unless ← IO.hasFinished task do return task
    IO.sleep 1
  throw (IO.userError "missing active TLS send")

/-- Hold A in the transport and B in the FIFO, filling both limits exactly.
Closing must preserve both acknowledgements and the next TLS sequence. -/
private def testCloseWithFullQueue : IO Unit := do
  let release : IO.Promise Unit ← IO.Promise.new
  let fromClient ← IO.mkRef (Array.empty : Array ByteArray)
  let fromServer ← IO.mkRef (Array.empty : Array ByteArray)
  let write (wire : IO.Ref (Array ByteArray)) (bytes : ByteArray) : Async Unit := do
    Async.ofPurePromise (pure release)
    wire.modify (·.push bytes)
  let limit := 2 * (1 + 22) -- Two one-byte payloads with TLS record overhead.
  let (client, server) ← sessions (write fromClient) (write fromServer)
    (limits := { maxItems := 2, maxBytes := limit })
  try
    let ca ← Async.toIO (client.sendAcknowledged "A".toUTF8)
    let sa ← Async.toIO (server.sendAcknowledged "A".toUTF8)
    discard <| registeredSend client.writer
    discard <| registeredSend server.writer
    let cb ← Async.toIO (client.sendAcknowledged "B".toUTF8)
    let sb ← Async.toIO (server.sendAcknowledged "B".toUTF8)
    client.closeNotify
    server.closeNotify
    for stats in [← client.writerStats, ← server.writerStats] do
      check (stats.closed && stats.items == 2 && stats.bytes == limit && stats.rejected == 0)
        "close_notify evicted or rejected a full TLS queue"
    expectError (client.send "C".toUTF8) s!"TLS client: {Client.Error.connectionClosed}"
    expectError (server.send "C".toUTF8) s!"TLS server: {Server.Error.connectionClosed}"
    release.resolve ()
    client.close.block
    let retirement ← Async.toIO server.retireOwned
    for task in [ca, cb, sa, sb, retirement] do
      check (← (waitTaskWithin task 2000).block) "graceful TLS drain stranded a sender or writer"
      task.block
    for stats in [← client.writerStats, ← server.writerStats] do
      check (stats.items == 0 && stats.bytes == 0 && stats.peakItems == 2 && stats.peakBytes == limit)
        "graceful TLS drain failed to settle the writer budget"
    let verify (wire : Array ByteArray) (feed : ByteArray → IO (Option ByteArray))
        (peerClosed : IO Bool) : IO Unit := do
      let #[a, b, close] := wire | throw (IO.userError "expected A, B and one TLS close_notify")
      check ((← feed a) == some "A".toUTF8 && (← feed b) == some "B".toUTF8)
        "graceful TLS drain lost or reordered application data"
      check (!(← peerClosed) && (← feed close).isNone && (← peerClosed))
        "peer did not authenticate close_notify after both writes"
    verify (← fromClient.get) server.feedInbound server.peerClosed
    verify (← fromServer.get) client.feedInbound client.peerClosed
  finally
    release.resolve ()
    client.close.block
    server.close.block

private def checkAbort (server : ServerSession) (pending : RecordAckState) (count : Nat := 2) :
    IO Unit := do
  check (pending.waiters.size == count) "missing pending TLS writes"
  for waiter in pending.waiters do
    check (← waiter.promise.isResolved) "abort returned with a pending TLS ACK"
  check (← server.writer.failureToken.isCancelled) "abort did not wake TLS readers"
  check (← server.writer.acknowledgements.atomically get).waiters.isEmpty "abort retained TLS waiters"

private inductive AbortTiming where
  | onCompletion
  | beforePublication
  | afterPublication
  | drainingAlert
  | splitAlert
  deriving BEq

/-- Fail a registered send before or after writerLoop publishes its error.
Exercise both an application send ahead of a local alert and the alert itself. -/
private def testAbortOnWriterFailure (timing : AbortTiming) : IO Unit := do
  let failSend : IO.Promise (Except IO.Error Unit) ← IO.Promise.new
  let error := "transport failed"
  let fail := failSend.resolve (.error (IO.userError error))
  let (client, server) ← sessions (fun _ => pure ()) (fun bytes => do
    if timing == .splitAlert then
      if bytes == "reply".toUTF8 then return
      check (bytes == "alert".toUTF8) "expected a separate TLS alert send"
    Async.ofPromise (pure failSend))
  try
    let queueAlert := finishFailure server.writer server.outbound fun () =>
      .flush "reply".toUTF8 "alert".toUTF8
    let first ← if timing == .splitAlert then do
        queueAlert
        Async.toIO (awaitRecordWrite server.writer 1)
      else
        Async.toIO (server.sendAcknowledged "first".toUTF8)
    let task ← registeredSend server.writer
    let deadline := (← IO.monoMsNow) + 5000
    let queued ← match timing with
      | .drainingAlert => do
        queueAlert
        Async.toIO (awaitRecordWrite server.writer 2)
      | .splitAlert =>
        -- Both parts of the split batch share one ACK sequence.
        Async.toIO (awaitRecordWrite server.writer 1)
      | _ => Async.toIO (server.sendAcknowledged "queued".toUTF8 (some deadline))
    let acks := server.writer.acknowledgements
    let pending ← acks.atomically get
    let #[inFlight, _] := pending.waiters | throw (IO.userError "missing pending TLS writes")
    let draining := timing == .drainingAlert || timing == .splitAlert
    check (pending.drainingAlert == draining) "unexpected TLS alert drain state"
    unless draining do check (pending.deadlines.size == 1) "missing queued TLS deadline"
    let abort : IO Unit := do
      server.abort
      checkAbort server pending
      let state ← acks.atomically get
      check (!state.drainingAlert && state.ackFailure.map toString == some error &&
        (← server.writerFailure?).map toString == some error) "abort lost the TLS transport error"
    if timing == .afterPublication then
      let aborter : AsyncTask Unit ← IO.mapTask (fun _ => do
        check ((← server.writerFailure?).map toString == some error) "unpublished TLS writer failure"
        abort) inFlight.promise.result? (sync := true)
      fail
      aborter.block
    else
      let abortBeforeStop (result : Except IO.Error Unit) : IO Unit := do
        check (result matches .error _) "transport unexpectedly succeeded"
        check (← server.writerFailure?).isNone "writer published before abort"
        abort
      let aborter : AsyncTask Unit ← if timing == .beforePublication then
          IO.asTask (prio := .dedicated) do abortBeforeStop (← IO.wait task)
        else
          IO.mapTask abortBeforeStop task (sync := true)
      -- Hold writerLoop at budget release until abort publishes the ACKs.
      -- Release the lock before waiting for abort to close the budget.
      server.writer.budget.state.atomically do
        fail
        while !(← inFlight.promise.isResolved) do
          check ((← IO.monoMsNow) < deadline) "abort did not settle the ACK"
          IO.sleep 1
      aborter.block
    for sender in [first, queued] do expectError sender.block error
    server.drainWriter.block
    check ((← server.writerFailure?).map toString == some error &&
      (← server.writerFailureSelector.tryFn.block).isSome) "inconsistent TLS failure publication"
    let state ← acks.atomically get
    let stats ← server.writerStats
    check (state.waiters.isEmpty && state.deadlines.isEmpty && state.activeSend?.isNone &&
      stats.items == 0 && stats.bytes == 0) "failed TLS writer retained pending writes"
  finally
    fail
    server.close.block
    client.close.block

private def testWriteDeadline : IO Unit := do
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let stall := fun (_ : ByteArray) => do
    entered.resolve ()
    discard <| Async.ofTask release.result?
  let (client, server) ← sessions stall stall
  let error := "TLS record write timed out"
  expectError (client.sendAcknowledged "expired".toUTF8 (some 0)).block error
  check (!(← IO.hasFinished entered.result?)) "expired write reached the transport"
  let first ← Async.toIO (server.sendAcknowledged "blocked".toUTF8)
  discard <| IO.wait entered.result?
  let deadline := (← IO.monoMsNow) + 50
  expectError (server.sendAcknowledged "queued".toUTF8 (some deadline)).block error
  expectError (Async.ofAsyncTask first).block error
  check ((← server.writerFailure?).map toString == some error &&
    (← server.writerStats).closed && (← server.peerClosed)) "write timeout did not retire the session"
  release.resolve ()
  server.close.block
  client.close.block

private def waitUntil (deadline : Nat) : IO Unit := do
  while (← IO.monoMsNow) < deadline do
    IO.sleep (deadline - (← IO.monoMsNow)).toUInt32

/-- Hold the first sender between enqueue and waiting for its ACK. A second
write may already be queued when the deadline passes, or arrive afterwards
while the first transport is still stalled. Neither may reach the wire. -/
private def testLateWriteCompletion (alreadyQueued : Bool) : IO Unit := do
  let entered ← IO.Promise.new
  let release : IO.Promise Unit ← IO.Promise.new
  let writes ← IO.mkRef 0
  let (client, server) ← sessions (fun _ => do
    writes.modify (· + 1)
    entered.resolve ()
    discard <| Async.ofTask release.result?) (fun _ => pure ())
  try
    let deadline := (← IO.monoMsNow) + 100
    let sequence ← client.enqueue "late".toUTF8 (some deadline)
    let waitForExpiry : IO Unit := do
      discard <| IO.wait entered.result?
      waitUntil deadline
    let second ← if alreadyQueued then do
        let queued ← client.enqueue "queued".toUTF8
        waitForExpiry
        release.resolve ()
        -- Observe the writer directly, without an application waiter to terminate the session.
        Async.toIO (awaitRecordWrite client.writer queued)
      else do
        waitForExpiry
        Async.toIO (client.sendAcknowledged "second".toUTF8)
    check (← (waitTaskWithin second 2000).block) "second write waited past the first deadline"
    let error := "TLS record write timed out"
    expectError (Async.ofAsyncTask second).block error
    if alreadyQueued then
      check (← (waitTaskWithin client.writer.task 2000).block) "late writer did not stop"
    check ((← writes.get) == 1 && (← client.writerFailure?).map toString == some error &&
      (← client.writerStats).closed && (← client.state.atomically get).fatalClosed)
      "late completion left the TLS session usable"
    expectError (awaitApplicationWrite client.state Client.State.terminate client.writer
      client.outbound sequence (some deadline)).block error
  finally
    release.resolve ()
    client.close.block
    server.close.block

/-- Delay the timed sender's ACK wait through close_notify. A later send
must still abort the stalled transport and wake untimed ACK waiters. -/
private def testWriteDeadlineDuringClose : IO Unit := do
  let release : IO.Promise Unit ← IO.Promise.new
  let (client, server) ← sessions (fun _ => do
    Async.ofPurePromise (pure release)
    check (← IO.checkCanceled) "expired TLS transport was not cancelled") (fun _ => pure ())
  try
    let deadline := (← IO.monoMsNow) + 100
    let first ← client.enqueue "stalled".toUTF8 (some deadline)
    let transport ← registeredSend client.writer
    let pending ← Async.toIO (awaitRecordWrite client.writer first)
    let queued ← Async.toIO (client.sendAcknowledged "queued".toUTF8)
    client.closeNotify
    check (← client.state.atomically get).localClosed "TLS close_notify did not begin"
    waitUntil deadline
    let error := "TLS record write timed out"
    expectError (client.send "late".toUTF8) error
    for ack in [pending, queued] do
      check (← (waitTaskWithin ack 2000).block) "expired TLS drain stranded an ACK"
      expectError ack.block error
    check ((← client.state.atomically get).fatalClosed && (← client.writerFailure?).map toString == some error)
      "expired TLS drain did not publish a fatal timeout"
    release.resolve ()
    for task in [transport, client.writer.task] do
      check (← (waitTaskWithin task 2000).block) "expired TLS drain stranded the writer"
      task.block
  finally
    release.resolve ()
    client.close.block
    server.close.block

/-- The first caller has not started waiting for its ACK. Its deadline
passes inside the second write's seal, after the initial deadline check. -/
private def testExpiryDuringSeal : IO Unit := do
  let release : IO.Promise Unit ← IO.Promise.new
  let (client, server) ← sessions (fun _ => do discard <| Async.ofTask release.result?)
    (fun _ => pure ())
  try
    let deadline := (← IO.monoMsNow) + 100
    let first ← client.enqueue "first".toUTF8 (some deadline)
    let sealed ← IO.mkRef false
    let second := enqueueApplication client.state client.writer client.outbound
      "second".toUTF8 none Client.State.terminate (·.localClosed) (·.writeKeys?)
      (fun _ => throw (IO.userError "unexpected key rotation"))
      (fun state chunk => do
        let output ← IO.ofExcept (Client.sealApplication state chunk)
        sealed.set true
        waitUntil deadline
        return (output.state, output.wireBytes))
    let error := "TLS record write timed out"
    expectError second error
    check ((← sealed.get) && (← client.writer.acknowledgements.atomically get).enqueued == first)
      "the second write must reach sealing but fail admission"
    check ((← client.state.atomically get).fatalClosed && (← client.writerStats).closed)
      "expiry during sealing left the session usable"
    expectError (awaitRecordWrite client.writer first).block error
  finally
    release.resolve ()
    client.close.block
    server.close.block

private inductive AckScenario where
  | onTime
  | late
  | bothLateInOrder
  | bothLateReversed
  deriving BEq

/-- A fast socket can complete before the sender starts its ACK wait.
Only observing that ACK in time should clear the caller's deadline. -/
private def testDelayedAck (scenario : AckScenario) : IO Unit := do
  let writes ← IO.mkRef (0 : Nat)
  let (client, server) ← sessions (fun _ => writes.modify (· + 1)) (fun _ => pure ())
  try
    let deadline := (← IO.monoMsNow) + 100
    let first ← client.enqueue "first".toUTF8 (some deadline)
    let ack := awaitApplicationWrite client.state Client.State.terminate client.writer client.outbound
    let alreadySent := scenario == .bothLateInOrder || scenario == .bothLateReversed
    let second ← if alreadySent then do
        let sequence ← client.enqueue "second".toUTF8
        pure (ack sequence none)
      else pure (client.sendAcknowledged "second".toUTF8)
    let expected : Nat := if alreadySent then 2 else 1
    let completed : IO Bool := client.writer.acknowledgements.atomically do
      pure ((← get).completed == expected)
    while !(← completed) && (← IO.monoMsNow) < deadline do IO.sleep 1
    check (← completed) "transport did not complete before the deadline"
    let firstAck := (ack first (some deadline)).block
    if scenario == .onTime then firstAck
    waitUntil deadline
    if scenario == .onTime then
      second.block
      check ((← writes.get) == 2) "a settled write retained its deadline"
    else
      if scenario == .bothLateInOrder then expectError firstAck "TLS record write timed out"
      expectError second.block "TLS record write timed out"
      unless scenario == .bothLateInOrder do expectError firstAck "TLS record write timed out"
      check ((← writes.get) == expected) "second write passed an expired ACK"
  finally
    client.close.block
    server.close.block

private def socketPair : IO (TCP.Socket.Client × TCP.Socket.Client) := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (.v4 { addr := .ofParts 127 0 0 1, port := 0 })
  listener.listen 1
  let socket ← TCP.Socket.Client.mk
  let accept ← Async.toIO listener.accept
  (socket.connect (← listener.getSockName)).block
  return (socket, ← (Async.ofAsyncTask accept).block)

/-- A silent peer requests a KeyUpdate. Fail the response after recvApp has
consumed the request and is waiting for the next record. -/
private def testReadAndWriterFailure : IO Unit := do
  let (socket, peer) ← socketPair
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let (client, server) ← sessions socket.send (fun _ => do
    entered.resolve ()
    discard <| Async.ofTask release.result?
    throw (IO.userError "KeyUpdate response failed"))
  let client := { client with socket }
  let server := { server with socket := peer }
  try
    let deadline := (← IO.monoMsNow) + 50
    expectError (client.recvApp (deadlineMs := some deadline)).block "TLS read timed out"
    let stop ← Std.CancellationToken.new
    discard <| Http2.CancellationToken.cancel stop
    check (← (server.recvApp (stopToken := some stop)).block).isNone "ignored read cancellation"
    let update ← IO.ofExcept (Client.requestKeyUpdate (← client.state.atomically get) true)
    client.state.atomically (set update.state)
    let read ← Async.toIO (server.recvApp (deadlineMs := some ((← IO.monoMsNow) + 3000)))
    (socket.send update.wireBytes).block
    discard <| IO.wait entered.result?
    -- Require a registered waiter so a pre-read failure check alone cannot pass.
    let registered := server.writer.failureToken.state.atomically do
      pure (!(← get).consumers.isEmpty)
    for _ in [:1000] do
      if ← registered then break
      IO.sleep 1
    check (← registered) "recvApp did not subscribe to writer failure"
    release.resolve ()
    expectError (Async.ofAsyncTask read).block "KeyUpdate response failed"
  finally
    release.resolve ()
    server.close.block
    client.close.block

private def testHandshakeCancellation : IO Unit := do
  let stop ← Std.CancellationToken.new
  discard <| Http2.CancellationToken.cancel stop
  let started ← IO.mkRef false
  let send : Async Unit := started.set true
  expectError (runHandshakeIO send (some stop) none "test flight").block "test flight cancelled"
  expectError (runHandshakeIO send none (some 0) "test flight").block "test flight timed out"
  check (!(← started.get)) "submitted a cancelled handshake flight"
  let gate : IO.Promise Unit ← IO.Promise.new
  let stalled : Async Unit := do discard <| Async.ofTask gate.result?
  expectError (runHandshakeIO stalled none (some ((← IO.monoMsNow) + 50)) "test flight").block
    "test flight timed out"
  gate.resolve ()
  let (client, server) ← sessions (fun _ => pure ()) (fun _ => pure ())
  expectError (serverHandshakeLoop server.socket 16384 (← server.state.atomically get)
    (some stop) none .empty).block "TLS server handshake cancelled"
  expectError (clientHandshakeLoop client.socket 16384 (← client.state.atomically get)
    none (some 0) .empty).block "TLS client handshake timed out"
  server.close.block
  client.close.block

private inductive AdmissionPath where
  | send
  | sendAcknowledged
  | feedInbound
  deriving Repr

/-- Stall the only writer slot just before rotation. The next batch, including
its KeyUpdate, must fail admission after sealing and retire both traffic keys. -/
private def testFailedAdmission (path : AdmissionPath) : IO Unit := do
  let fromClient ← IO.Promise.new
  let fromServer ← IO.Promise.new
  let release ← IO.Promise.new
  let stall := fun (entered : IO.Promise ByteArray) (bytes : ByteArray) => do
    entered.resolve bytes
    discard <| Async.ofTask release.result?
  let (client, server) ← sessions (stall fromClient) (stall fromServer) (soft - 1) { maxItems := 1 }
  let payload := "in flight".toUTF8
  client.send payload
  server.send payload
  let some cs ← IO.wait fromClient.result? | throw (IO.userError "client transport never started")
  let some ss ← IO.wait fromServer.result? | throw (IO.userError "server transport never started")
  check ((← server.feedInbound cs) == some payload && (← client.feedInbound ss) == some payload)
    "failed to synchronize peers before KeyUpdate"
  let c ← client.state.atomically get
  let s ← server.state.atomically get
  check (c.writeKeys?.any (·.shouldRekey) && s.writeKeys?.any (·.shouldRekey) &&
    c.sendingKeyUpdates == 0 && s.sendingKeyUpdates == 0 &&
    (← client.writerStats).items == 1 && (← server.writerStats).items == 1)
    "expected full queues at the KeyUpdate boundary"
  let error := "TLS writer queue capacity exceeded or writer closed"
  match path with
  | .send =>
    expectError (client.send payload) error
    expectError (server.send payload) error
  | .sendAcknowledged =>
    expectError (client.sendAcknowledged payload).block error
    expectError (server.sendAcknowledged payload).block error
  | .feedInbound =>
    let cu ← IO.ofExcept (Client.requestKeyUpdate c true)
    let su ← IO.ofExcept (Server.requestKeyUpdate s true)
    expectError (client.feedInbound su.wireBytes) error
    expectError (server.feedInbound cu.wireBytes) error
  let c ← client.state.atomically get
  let s ← server.state.atomically get
  check (c.sendingKeyUpdates == 1 && c.fatalClosed && c.writeKeys?.isNone && c.readKeys?.isNone)
    s!"client did not terminate after rejected KeyUpdate via {repr path}"
  check (s.sendingKeyUpdates == 1 && s.fatalClosed && s.writeKeys?.isNone && s.readKeys?.isNone)
    s!"server did not terminate after rejected KeyUpdate via {repr path}"
  for stats in [← client.writerStats, ← server.writerStats] do
    check (stats.closed && stats.rejected == 1) "writer did not reject exactly one sealed batch"
  release.resolve ()
  (joinRecordWriter client.writer client.outbound).block
  (joinRecordWriter server.writer server.outbound).block

private def corrupt (record : ByteArray) : ByteArray :=
  record.set! 5 (record[5]! ^^^ 1)

private inductive FatalCase where
  | peerWithQueued
  | localWithQueued
  | localInFlightOnly
  deriving BEq

/-- Only a local failure with no unsent application data can flush the
KeyUpdate reply and alert. A discarded record would leave a sequence gap. -/
private def testFatalWithInFlight (scenario : FatalCase) : IO Unit := do
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let writes ← IO.mkRef (Array.empty : Array ByteArray)
  let (client, server) ← sessions (fun _ => pure ()) (fun bytes => do
    writes.modify (·.push bytes)
    entered.resolve ()
    discard <| Async.ofTask release.result?)
  let update ← IO.ofExcept (Client.requestKeyUpdate (← client.state.atomically get) true)
  let pending ← Async.toIO (server.sendAcknowledged "in flight".toUTF8)
  discard <| IO.wait entered.result?
  let queued := scenario != .localInFlightOnly
  if queued then server.send "queued".toUTF8
  check ((← server.writerStats).items == (if queued then 2 else 1)) "server writer did not stall"
  if scenario == .peerWithQueued then
    let alert ← IO.ofExcept (Client.sealFatalAlert update.state 80)
    expectError (server.feedInbound (update.wireBytes ++ alert.wireBytes))
      s!"TLS server: {Server.Error.peerAlert 2 80}"
  else
    let record ← IO.ofExcept (Client.sealApplication update.state "damaged".toUTF8)
    expectError (server.feedInbound (update.wireBytes ++ corrupt record.wireBytes))
      s!"TLS server: {Server.Error.recordLayer .authenticationFailed}"
  let state ← server.state.atomically get
  check (state.fatalClosed && state.writeKeys?.isNone && state.readKeys?.isNone)
    "fatal error left live server traffic keys"
  let stats ← server.writerStats
  check (stats.closed && stats.rejected == 0) "fatal error left the writer open or overflowed it"
  if queued then
    check (stats.items ≤ 1) "fatal error retained queued bytes"
    check (!(← IO.wait pending).isOk) "in-flight acknowledgement survived an abort"
  release.resolve ()
  (joinRecordWriter server.writer server.outbound).block
  let wire ← writes.get
  check (wire.size == (if queued then 1 else 3)) "unexpected transport writes after a fatal error"
  let first ← IO.ofExcept (Client.feed update.state wire[0]!)
  check (first.plaintext == "in flight".toUTF8) "unexpected application data reached the transport"
  unless queued do
    check (← IO.wait pending).isOk "writer aborted an already submitted record"
    let reply ← IO.ofExcept (Client.feed first.state wire[1]!)
    check (!reply.state.peerKeyUpdatePending) "in-flight write suppressed the reciprocal KeyUpdate"
    match Client.feedWithFailure reply.state wire[2]! with
    | .error { error := .peerAlert 2 20, .. } => pure ()
    | _ => throw (IO.userError "client could not decrypt bad_record_mac after KeyUpdate")
  expectError (server.send "later".toUTF8) s!"TLS server: {Server.Error.connectionClosed}"
  (joinRecordWriter client.writer client.outbound).block

/-- Match the downstream abort/retire sequence over TCP. The first send has
already been submitted when the fatal alert is sealed. A stalled transport
must instead lose its pending alert at the drain bound. -/
private def testFatalTeardown (owned stall : Bool) : IO Unit := do
  let (socket, peer) ← socketPair
  let release ← IO.Promise.new
  let (client, server) ← sessions socket.send (fun bytes => do
    discard <| Async.ofTask release.result?
    if ← IO.checkCanceled then return
    peer.send bytes)
  let client := { client with socket }
  let server := { server with socket := peer }
  try
    let payload := "in flight".toUTF8
    let pending ← Async.toIO (server.sendAcknowledged payload)
    discard <| registeredSend server.writer
    let record ← IO.ofExcept (Client.sealApplication (← client.state.atomically get) "bad".toUTF8)
    expectError (server.feedInbound (corrupt record.wireBytes))
      s!"TLS server: {Server.Error.recordLayer .authenticationFailed}"
    let before ← server.writer.acknowledgements.atomically get
    server.abort
    checkAbort server before 1
    check (!(← IO.wait pending).isOk) "abort left an in-flight sender waiting"
    let retirement ← Async.toIO (if owned then server.retireOwned else server.close)
    if stall then
      check (← (waitTaskWithin retirement 1500).block) "fatal alert drain was unbounded"
      check ((← server.writerStats).items ≤ 1) "forced abort retained a queued alert"
    else
      release.resolve ()
      (Async.ofAsyncTask retirement).block
      let deadline := some ((← IO.monoMsNow) + 2000)
      -- Read exactly the first record so a coalesced fatal cannot mask it.
      let first ← (client.recvApp (payload.size + 22).toUInt64 (deadlineMs := deadline)).block
      check (first == some payload) "teardown dropped the submitted record"
      expectError (client.recvApp (deadlineMs := deadline)).block
        s!"TLS client: {Client.Error.peerAlert 2 20}"
  finally
    release.resolve ()
    server.close.block
    client.close.block

/-- An invalid record after a KeyUpdate requires a response encrypted under
the original write keys, then an alert encrypted under the new keys. -/
private def testLocalFatal (failFirst : Bool) : IO Unit := do
  let writes ← IO.mkRef (Array.empty : Array ByteArray)
  let (client, server) ← sessions (fun bytes => do
    writes.modify (·.push bytes)
    if failFirst then throw (IO.userError "first write failed"))
    (fun _ => pure ()) (limits := { maxItems := 1 })
  let update ← IO.ofExcept (Server.requestKeyUpdate (← server.state.atomically get) true)
  let record ← IO.ofExcept (Server.sealApplication update.state "damaged".toUTF8)
  let damaged := corrupt record.wireBytes
  expectError (client.feedInbound (update.wireBytes ++ damaged))
    s!"TLS client: {Client.Error.recordLayer .authenticationFailed}"
  (joinRecordWriter client.writer client.outbound).block
  let state ← client.state.atomically get
  check (state.fatalClosed && state.writeKeys?.isNone && state.readKeys?.isNone)
    "local failure left live client traffic keys"
  let wire ← writes.get
  check (wire.size == (if failFirst then 1 else 2)) "incorrect number of fatal-path writes"
  let reply ← IO.ofExcept (Server.feed update.state wire[0]!)
  check (!reply.state.peerKeyUpdatePending) "missing reciprocal KeyUpdate before alert"
  unless failFirst do
    match Server.feedWithFailure reply.state wire[1]! with
    | .error { error := .peerAlert 2 20, .. } => pure ()
    | _ => throw (IO.userError "peer could not decrypt bad_record_mac after KeyUpdate")
  expectError (client.send "later".toUTF8) s!"TLS client: {Client.Error.connectionClosed}"
  server.drainWriter.block

/-- Deliberately hold write open before it returns a task. Abort must wake
both senders and readers without waiting for the transport to return. -/
private def testAbortDuringSubmission (fail : Bool) : IO Unit := do
  let entered ← IO.Promise.new
  let release : IO.Promise Unit ← IO.Promise.new
  let resume : IO.Promise Unit ← IO.Promise.new
  let delayed ← IO.mkRef (none : Option (AsyncTask Unit))
  let starts ← IO.mkRef 0
  let write : ByteArray → Async Unit := fun _ => do
    starts.modify (· + 1)
    entered.resolve ()
    discard <| liftM (IO.wait release.result?)
    if fail then throw (IO.userError "late transport error")
    -- Check the returned task's cancellation, not the writer's own flag.
    let task : AsyncTask Unit ← Async.toIO do
      Async.ofPurePromise (pure resume)
      check (← IO.checkCanceled) "unregistered TLS send was not cancelled"
    delayed.set (some task)
    Async.ofAsyncTask task
  let (client, server) ← sessions (fun _ => pure ()) write
  try
    let first ← Async.toIO (server.sendAcknowledged "first".toUTF8)
    discard <| IO.wait entered.result?
    let queued ← Async.toIO (server.sendAcknowledged "queued".toUTF8)
    let pending ← server.writer.acknowledgements.atomically get
    check pending.activeSend?.isNone "blocked transport already registered"
    let aborter : AsyncTask Unit ← IO.asTask (prio := .dedicated) do
      server.abort
      checkAbort server pending
    check (← (waitTaskWithin aborter 200).block) "abort waited for the blocked transport"
    aborter.block
    release.resolve ()
    for sender in [first, queued] do expectError sender.block (toString recordWriterStoppedError)
    server.writer.task.block
    unless fail do
      let some task ← delayed.get | throw (IO.userError "missing delayed TLS send")
      resume.resolve ()
      task.block
    check (← server.writerFailure?).isNone "late send changed the abort outcome"
    let later ← submitRecord server.writer.toWriterControl write "later".toUTF8
    check (later.isNone && (← starts.get) == 1) "writer started a send after abort"
  finally
    release.resolve ()
    resume.resolve ()
    server.close.block
    client.close.block

/-- The first abort to return must have cancelled the suspended transport,
even when another abort is still running. -/
private def testAbortSuspendedSend (overlap : Bool) : IO Unit := do
  let release : IO.Promise Unit ← IO.Promise.new
  let observed ← IO.mkRef false
  let written ← IO.mkRef 0
  let (client, server) ← sessions (fun _ => pure ()) (fun bytes => do
    Async.ofPurePromise (pure release)
    let cancelled ← IO.checkCanceled
    observed.set cancelled
    unless cancelled do written.modify (· + bytes.size))
  try
    let first ← Async.toIO (server.sendAcknowledged "in flight".toUTF8)
    let queued ← Async.toIO (server.sendAcknowledged "queued".toUTF8)
    let transport ← registeredSend server.writer
    check ((← IO.getTaskState transport) == .waiting) "TLS send did not suspend"
    let pending ← server.writer.acknowledgements.atomically get
    if overlap then
      let start ← Std.Barrier.new 2
      let abort : IO Unit := do
        discard <| start.wait
        server.abort
        release.resolve ()
        checkAbort server pending
      let other : AsyncTask Unit ← IO.asTask (prio := .dedicated) abort
      abort
      other.block
    else
      server.abort
      checkAbort server pending
      release.resolve ()
    transport.block
    server.writer.task.block
    check ((← observed.get) && (← written.get) == 0) "TLS send wrote after abort"
    for sender in [first, queued] do expectError sender.block (toString recordWriterStoppedError)
  finally
    release.resolve ()
    server.close.block
    client.close.block

/-- Make the failure observable after the socket wins selection but before
the feed callback returns a real authenticated close_notify. -/
private def testCloseNotifyRace (writerFailed : Bool) : IO Unit := do
  let (socket, peer) ← socketPair
  let (client, server) ← sessions socket.send peer.send
  let client := { client with socket }
  let server := { server with socket := peer }
  try
    client.closeNotify
    (joinRecordWriter client.writer client.outbound).block
    let decoded ← IO.mkRef false
    let deadline := (← IO.monoMsNow) + (if writerFailed then 2000 else 200)
    let error := if writerFailed then "write failed during close_notify" else "TLS read timed out"
    let feed (raw : ByteArray) : IO (Option ByteArray) := do
      let result ← server.feedInbound raw
      if result.isNone then
        decoded.set true
        if writerFailed then
          abortRecordWriter server.writer server.outbound (some (IO.userError error))
        else
          waitUntil deadline
      return result
    expectError (recvApplication peer server.writer server.peerClosed server.receiveEOF
      (terminateSession server.state Server.State.terminate server.writer server.outbound)
      feed 16384 none (some deadline)).block error
    check (← decoded.get) "read failed before authenticating close_notify"
  finally
    server.close.block
    client.close.block

/-- Fail the reciprocal KeyUpdate after the initial writer check, as the
HTTP/1 handoff chooses to poll a silent peer at a record boundary. -/
private def testEmptyBootstrapPoll : IO Unit := do
  let (socket, peer) ← socketPair
  let release : IO.Promise Unit ← IO.Promise.new
  let error := "KeyUpdate response failed during HTTP/1 handoff"
  let (client, server) ← sessions (fun _ => do
    discard <| Async.ofTask release.result?
    throw (IO.userError error)) peer.send
  let client := { client with socket }
  let server := { server with socket := peer }
  try
    let update ← IO.ofExcept (Server.requestKeyUpdate (← server.state.atomically get) true)
    let result ← ClientSession.feed client true update.wireBytes
    check (result == some .empty && (← client.writerStats).items == 1)
      "bootstrap did not queue a reciprocal KeyUpdate"
    let shouldWait : IO Bool := do
      release.resolve ()
      check (← (waitTaskWithin client.writer.task 2000).block) "KeyUpdate writer did not finish"
      return false
    expectError (recvApplication socket client.writer client.peerClosed client.receiveEOF
      (terminateSession client.state Client.State.terminate client.writer client.outbound)
      (ClientSession.feed client true) 16384 none (some ((← IO.monoMsNow) + 5000)) shouldWait).block error
  finally
    release.resolve ()
    client.close.block
    server.close.block

/-- The peer's close_notify was already authenticated. Race the cached
EOF validation with a writer failure or expiry of the read deadline. -/
private def testCachedCloseNotify (writerFailed : Bool) : IO Unit := do
  let (client, server) ← sessions (fun _ => pure ()) (fun _ => pure ())
  try
    let close ← IO.ofExcept (Client.closeNotify (← client.state.atomically get))
    check (← server.feedInbound close.wireBytes).isNone "did not authenticate close_notify"
    let validated ← IO.mkRef false
    let deadline := (← IO.monoMsNow) + (if writerFailed then 2000 else 100)
    let error := if writerFailed then "write failed while validating cached EOF" else "TLS read timed out"
    let receiveEOF : IO Unit := do
      server.receiveEOF
      validated.set true
      if writerFailed then
        abortRecordWriter server.writer server.outbound (some (IO.userError error))
      else
        waitUntil deadline
    expectError (recvApplication server.socket server.writer server.peerClosed receiveEOF
      (terminateSession server.state Server.State.terminate server.writer server.outbound)
      server.feedInbound 16384 none (some deadline)).block error
    check (← validated.get) "read failed before validating cached EOF"
    unless writerFailed do
      check (← server.state.atomically get).fatalClosed "expired cached EOF left the session usable"
  finally
    server.close.block
    client.close.block

private def testDirectionalClose : IO Unit := do
  let (client, server) ← sessions (fun _ => pure ()) (fun _ => pure ())
  let last ← IO.ofExcept (Client.sealApplication (← client.state.atomically get) "last".toUTF8)
  let close ← IO.ofExcept (Client.closeNotify last.state)
  check ((← server.feedInbound (last.wireBytes ++ close.wireBytes)) == some "last".toUTF8)
    "coalesced close_notify lost final plaintext"
  check (← server.recvApp.block).isNone "recvApp read again after close_notify"
  server.receiveEOF
  (server.sendAcknowledged "still writable".toUTF8).block
  server.drainWriter.block
  expectError client.receiveEOF s!"TLS client: {Client.Error.unexpectedEOF}"
  check (← client.state.atomically do pure (← get).fatalClosed) "bare EOF was not terminal"
  (joinRecordWriter client.writer client.outbound).block

public def main : IO Unit := do
  testRekey true
  testRekey false
  testOversized
  testCompletedBeforeFailure
  testCloseWithFullQueue
  testConcurrentRecordAcks true
  testConcurrentRecordAcks false
  for timing in [AbortTiming.onCompletion, .beforePublication, .afterPublication,
      .drainingAlert, .splitAlert] do
    testAbortOnWriterFailure timing
  testWriteDeadline
  testLateWriteCompletion false
  testLateWriteCompletion true
  testWriteDeadlineDuringClose
  testExpiryDuringSeal
  for scenario in [AckScenario.onTime, .late, .bothLateInOrder, .bothLateReversed] do
    testDelayedAck scenario
  testReadAndWriterFailure
  testHandshakeCancellation
  for path in [AdmissionPath.send, .sendAcknowledged, .feedInbound] do
    testFailedAdmission path
  testFatalWithInFlight .peerWithQueued
  testFatalWithInFlight .localWithQueued
  testFatalWithInFlight .localInFlightOnly
  testFatalTeardown false false
  testFatalTeardown true false
  testFatalTeardown true true
  testLocalFatal false
  testLocalFatal true
  testAbortDuringSubmission true
  testAbortDuringSubmission false
  testAbortSuspendedSend false
  testAbortSuspendedSend true
  testCloseNotifyRace true
  testCloseNotifyRace false
  testEmptyBootstrapPoll
  testCachedCloseNotify true
  testCachedCloseNotify false
  testDirectionalClose
  IO.println "HTTP/2 TLS session tests passed"
