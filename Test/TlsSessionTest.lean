module

import all Http2.Tls.Session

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
  -- An over-budget batch must not commit even the first record's sequence.
  expectError (client.send (payload.push 0)) "TLS application write exceeds writer byte bound"
  expectError (server.sendAcknowledged (payload.push 0)).block "TLS application write exceeds writer byte bound"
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

/-- Attempt to take the lock from a different thread during the synchronous
part of transport startup. Abort on either side of send registration. -/
private def testAbortDuringSubmission (beforeRegistration : Bool) : IO Unit := do
  let acks ← Std.Mutex.new ({ enqueued := 1 } : RecordAckState)
  let release : IO.Promise Unit ← IO.Promise.new
  let write : ByteArray → Async Unit := fun _ => do
    let probe ← IO.asTask (prio := .dedicated) do
      check (← acks.tryAtomically (pure ())).isSome "transport started under the ACK lock"
      if beforeRegistration then failRecordWrites acks recordWriterStoppedError
    Async.ofExcept (← liftM (IO.wait probe))
    let task ← IO.asTask (prio := .dedicated) do
      discard <| IO.wait release.result?
      check (← IO.checkCanceled) "abort did not cancel the exact send task"
    Async.ofAsyncTask task
  let some (task, _) ← submitRecord acks write "batch".toUTF8
    | throw (IO.userError "writer suppressed an authorized submission")
  unless beforeRegistration do failRecordWrites acks recordWriterStoppedError
  release.resolve ()
  IO.ofExcept (← IO.wait task)
  check (← submitRecord acks write "later".toUTF8).isNone "writer accepted a send after abort"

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
  for path in [AdmissionPath.send, .sendAcknowledged, .feedInbound] do
    testFailedAdmission path
  testFatalWithInFlight .peerWithQueued
  testFatalWithInFlight .localWithQueued
  testFatalWithInFlight .localInFlightOnly
  testLocalFatal false
  testLocalFatal true
  testAbortDuringSubmission true
  testAbortDuringSubmission false
  testDirectionalClose
  IO.println "HTTP/2 TLS session tests passed"
