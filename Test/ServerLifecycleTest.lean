module

import all Http2.Server
import all Http2.WriterBudget

open Std.Async

namespace Http2.ServerLifecycleTest

def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

def expectEq [BEq alpha] (actual expected : alpha) (message : String) : IO Unit :=
  expect (actual == expected) message

def requireOk (result : Except Error alpha) : IO alpha :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError error.message)

def connect (address : Std.Net.SocketAddress) : IO Std.Async.TCP.Socket.Client := do
  let client <- Std.Async.TCP.Socket.Client.mk
  Async.block (client.connect address)
  pure client

partial def receiveFrame (client : Std.Async.TCP.Socket.Client)
    (decoder : Frame.DecodeState := {}) : IO Frame := do
  let some bytes <- Async.block (client.recv? 16384)
    | throw (IO.userError "server closed before sending an HTTP/2 frame")
  let decoded <- requireOk (Frame.decodeChunk decoder bytes)
  match decoded.frames[0]? with
  | some frame => pure frame
  | none => receiveFrame client { decoded with frames := #[] }

partial def receiveFrameType (client : Std.Async.TCP.Socket.Client) (frameType : FrameType)
    (decoder : Frame.DecodeState := {}) : IO Frame := do
  let some bytes <- Async.block (client.recv? 16384)
    | throw (IO.userError "server closed before sending the expected HTTP/2 frame")
  let decoded <- requireOk (Frame.decodeChunk decoder bytes)
  match decoded.frames.find? (·.header.frameType == frameType) with
  | some frame => pure frame
  | none => receiveFrameType client frameType { decoded with frames := #[] }

def clientPrefaceAndSettings : IO ByteArray := do
  let settings <- requireOk (Http2.Settings.frame #[])
  pure (connectionPreface.append (← requireOk (Frame.encode settings)))

partial def waitForClosedRecord (server : Server.Server) (remainingMs : Nat := 3000) :
    IO Server.ClosedConnection := do
  if let some record := (← Server.closedConnectionRecords server).back? then
    pure record
  else if remainingMs == 0 then
    throw (IO.userError "server did not publish a closed-connection record")
  else
    IO.sleep 1
    waitForClosedRecord server (remainingMs - 1)

def retireClient (client : Std.Async.TCP.Socket.Client) : IO Unit := do
  try Async.block client.shutdown catch _ => pure ()

def testSettingsAndInvalidPreface : IO Unit := do
  let handler : ExtendedConnect.Handler := fun _ => pure (.reject { status := 403 })
  let server <- Server.serveExtendedConnect handler {
    address := Server.loopback 0
    maxConcurrentStreams := some 7
    maxHeaderListSize := some 4096
  }
  let client <- connect server.localAddress
  try
    let first <- receiveFrame client
    expectEq first.header.frameType FrameType.settings
      "server preface did not begin with SETTINGS"
    let values <- requireOk (Http2.Settings.decode first)
    expect (values.contains { id := SettingId.enableConnectProtocol, value := 1 })
      "server did not advertise SETTINGS_ENABLE_CONNECT_PROTOCOL"
    expect (values.contains { id := .maxConcurrentStreams, value := 7 })
      "server did not advertise its concurrent-stream limit"
    expect (values.contains { id := .maxHeaderListSize, value := 4096 })
      "server did not advertise its header-list limit"

    Async.block (client.send "X".toUTF8)
    let record <- waitForClosedRecord server
    match record.cause with
    | Server.CloseCause.protocolError error =>
        expectEq error.code ErrorCode.protocolError
          "invalid preface used the wrong HTTP/2 error code"
    | _ => throw (IO.userError "invalid preface was not recorded as a protocol error")
  finally
    retireClient client
    Server.shutdown server
    Server.wait server (some 3000)
  expect (← Server.isClosed server) "server retained work after invalid-preface shutdown"

def testDefaultResourceSettings : IO Unit := do
  let defaults : Server.Config := {}
  expectEq defaults.maxConcurrentStreams (some 100)
    "managed server default omitted its concurrent-stream bound"
  expectEq defaults.maxHeaderListSize (some 65536)
    "managed server default omitted its decoded-header bound"
  let server <- Server.serveApplications {} { address := Server.loopback 0 }
  let client <- connect server.localAddress
  try
    let first <- receiveFrame client
    let values <- requireOk (Http2.Settings.decode first)
    expect (values.contains { id := .maxConcurrentStreams, value := 100 })
      "server did not advertise its default concurrent-stream bound"
    expect (values.contains { id := .maxHeaderListSize, value := 65536 })
      "server did not advertise its default decoded-header bound"
  finally
    retireClient client
    Server.shutdown server
    Server.wait server (some 3000)

def testOversizedHeaderRejectedBeforePayload : IO Unit := do
  let server <- Server.serveApplications {} { address := Server.loopback 0 }
  let client <- connect server.localAddress
  try
    let first <- receiveFrame client
    expectEq first.header.frameType FrameType.settings
      "server preface did not begin with SETTINGS"
    let settings <- requireOk (Http2.Settings.frame #[])
    let settingsWire <- requireOk (Frame.encode settings)
    let oversized <- requireOk <| Frame.encodeHeader {
      length := defaultMaxFramePayloadLength + 1
      frameType := .data
      streamId := 1
    }
    Async.block (client.send <|
      connectionPreface.append settingsWire |>.append oversized)
    let record <- waitForClosedRecord server
    match record.cause with
    | Server.CloseCause.protocolError error =>
        expectEq error.code ErrorCode.frameSizeError
          "header-only oversized frame used the wrong managed-server error"
    | _ => throw (IO.userError
        "header-only oversized frame did not terminate the managed connection")
  finally
    retireClient client
    Server.shutdown server
    Server.wait server (some 3000)

def testMalformedRequestIsStreamScoped : IO Unit := do
  let server <- Server.serveApplications {} { address := Server.loopback 0 }
  let client <- connect server.localAddress
  try
    let first <- receiveFrame client
    expectEq first.header.frameType FrameType.settings
      "server preface did not begin with SETTINGS"
    let settings <- requireOk (Http2.Settings.frame #[])
    let invalid : Headers := #[
      { name := ":method", value := "GET" },
      { name := ":scheme", value := "http" },
      { name := ":path", value := "/" },
      { name := "X-Uppercase", value := "invalid" }
    ]
    let (block, _) <- requireOk (Hpack.encodeHeaderBlock {} invalid)
    let headers : Frame := {
      header := {
        length := block.size
        frameType := .headers
        flags := FrameFlag.combine #[FrameFlag.endStream, FrameFlag.endHeaders]
        streamId := 1
      }
      payload := block
    }
    let requestFrames <- requireOk (Frame.encodeBatch #[settings, headers])
    Async.block (client.send (connectionPreface.append requestFrames))
    let reset <- receiveFrameType client .rstStream
    expectEq reset.header.streamId 1 "malformed request reset the wrong stream"
    expectEq (← requireOk (RstStream.decode reset)) ErrorCode.protocolError
      "malformed request used the wrong stream error"
    expect (← Server.checkAccepting server)
      "stream-scoped request error stopped the accept owner"
  finally
    retireClient client
    Server.shutdown server
    Server.wait server (some 3000)
  expect (← Server.isClosed server) "server retained work after stream-error shutdown"

/-- Run a real managed CONNECT and capture everything admitted to the server
FIFO. Wait for handler retirement before inspecting the final protocol state. -/
private def exerciseConnect (handler : ExtendedConnect.Handler) (settings : Array Setting)
    (extra : Array Frame)
    (check : Server.ConnectionContext → Server.Applications → IO Unit)
    (write : ByteArray → Async Unit := fun _ => pure ()) (limits : WriterLimits := {}) :
    IO (Connection.State × Array Frame) := do
  let applications : Server.Applications := { extendedConnect := some handler }
  let state ← Std.Mutex.new (Server.newManagedState {} applications)
  let stopToken ← Std.CancellationToken.new
  let output ← IO.mkRef ByteArray.empty
  let wire ← Server.startWire (fun bytes => do write bytes; output.modify (· ++ bytes))
    limits stopToken (fun _ => pure ())
  let context : Server.ConnectionContext := { state, wire, stopToken }
  try
    let fields ← requireOk <| ExtendedConnect.encodeRequest {
      protocol := "websocket", scheme := "http", authority := "localhost", path := "/"
    }
    let (block, _) ← requireOk (Hpack.encodeHeaderBlock {} fields)
    let request : Frame := {
      header := { length := block.size, frameType := .headers,
                  flags := FrameFlag.endHeaders, streamId := 1 }
      payload := block
    }
    let init ← requireOk <| Settings.frame settings
    let ack ← requireOk <| Settings.frame #[] true
    let frames ← requireOk (Frame.encodeBatch (#[init, ack, request] ++ extra))
    requireOk (← Server.processPlaintext context applications (connectionPreface ++ frames))
    check context applications
    for _ in [:3000] do
      if ← state.atomically do pure (← get).tunnels.isEmpty then break
      IO.sleep 1
    expect (← state.atomically do pure (← get).tunnels.isEmpty)
      "CONNECT handler did not retire"
  finally
    Async.block (Server.drainWire wire)
  let frames ← requireOk (Frame.decodeAll (← output.get))
  pure ((← state.atomically get).protocol, frames)

private def expectRejectionReset (handler : ExtendedConnect.Handler) (limit : Nat) : IO Unit := do
  let (state, frames) ← exerciseConnect handler #[{ id := .maxHeaderListSize, value := limit }]
    #[] (fun _ _ => pure ())
  let #[reset] := frames.filter (·.header.streamId == 1)
    | throw (IO.userError "unsendable rejection did not produce exactly one stream frame")
  expectEq reset.header.frameType FrameType.rstStream "unsendable rejection omitted RST_STREAM"
  expectEq (← requireOk (RstStream.decode reset)) ErrorCode.internalError
    "unsendable rejection returned the wrong stream error"
  expect ((Connection.stream? state 1).any (fun s => s.phase == .closed && s.locallyReset))
    "rejected CONNECT still occupies a stream after handler retirement"

private def testUnsendableRejection : IO Unit := do
  let fields := Headers.singleton "x-reason" "denied"
  let response ← requireOk <| ExtendedConnect.encodeResponse { status := 403, headers := fields }
  expectEq response.listSize 88 "fixture must exceed the peer's 64-byte header limit"
  expectRejectionReset (fun _ => pure (.reject { status := 403, headers := fields })) 64
  -- Neither the acceptance nor its fallback 500 fits.
  expectRejectionReset (fun _ => pure (.accept { run := fun _ => pure () })) 32

private def awaitTunnelTask (task : AsyncTask α) : IO α := do
  unless ← Server.waitTaskFinishedWithinIO task 3000 do
    IO.cancel task
    throw (IO.userError "server tunnel operation did not complete")
  task.block

private def awaitTunnelResult (operation : Async (Except Error α)) : IO α := do
  requireOk (← awaitTunnelTask (← Async.toIO operation))

private def testBufferedDataAfterPruning : IO Unit := do
  let payload := "buffer until the stream is pruned".toUTF8
  let data : Frame := {
    header := { frameType := .data, streamId := 1, length := payload.size,
                flags := FrameFlag.endStream }
    payload
  }
  let accepted ← IO.mkRef (none : Option ExtendedConnect.Tunnel)
  let release ← IO.Promise.new
  let handler : ExtendedConnect.Handler := fun _ => pure (.accept {
    run := fun tunnel => do
      accepted.set (some tunnel)
      discard <| Async.ofTask release.result?
  })
  let (state, frames) ← exerciseConnect handler #[] #[data] fun context applications => do
    try
      for _ in [:3000] do
        if (← accepted.get).isSome then break
        IO.sleep 1
      let some tunnel ← accepted.get | throw (IO.userError "server did not accept CONNECT")
      -- The peer's END_STREAM was processed before either closeSend call.
      awaitTunnelResult tunnel.closeSend
      awaitTunnelResult tunnel.closeSend
      awaitTunnelResult tunnel.wait
      let fields := Headers.empty |>.insert ":method" "GET" |>.insert ":scheme" "http"
        |>.insert ":authority" "localhost" |>.insert ":path" "/"
      let (_, _, #[getRequest]) ← requireOk <|
        Connection.openStream (Connection.initial .client) fields true
        | throw (IO.userError "expected one GET frame")
      for i in [:257] do
        let request := { getRequest with
          header := { getRequest.header with streamId := 3 + 2 * i } }
        let bytes ← requireOk (Frame.encode request)
        requireOk (← Server.processPlaintext context applications bytes)
      let protocol := (← context.state.atomically get).protocol
      expect (Connection.stream? protocol 1).isNone "CONNECT stream was not pruned"
      expectEq (← awaitTunnelResult tunnel.recv?) (some payload)
        "pruning discarded buffered server DATA"
      expectEq (← awaitTunnelResult tunnel.recv?) none "missing server tunnel EOF"
    finally
      release.resolve ()
  expect (state.streams.all (·.phase == .closed)) "server left a stream open"
  expectEq (frames.filter (·.header.frameType == .headers)).size 258
    "server did not respond to each request"
  let #[ending] := frames.filter (·.header.frameType == .data)
    | throw (IO.userError "repeated closeSend must emit exactly one DATA frame")
  expect (ending.header.streamId == 1 && ending.payload.isEmpty &&
    FrameFlag.has ending.header.flags FrameFlag.endStream) "missing server END_STREAM"
  let #[credit] := frames.filter (·.header.frameType == .windowUpdate)
    | throw (IO.userError "only connection credit should be returned for closed-stream DATA")
  expectEq credit.header.streamId 0 "pruned tunnel emitted a stream WINDOW_UPDATE"
  expectEq (← requireOk (WindowUpdate.decode credit)) payload.size "incorrect connection credit"

private def oneByteData (endStream : Bool) : Frame := {
  header := { frameType := .data, streamId := 1, length := 1,
              flags := if endStream then FrameFlag.endStream else 0 }
  payload := "x".toUTF8
}

private def peerCancel := Error.stream 1 .cancel "peer reset the HTTP/2 stream"

private def expectStreamFailure (result : Except Error α) (expected : Error) : IO Unit := do
  let .error error := result | throw (IO.userError "failed tunnel reported success")
  expectEq error expected s!"expected {expected.message}, got {error.message}"

/-- Start receiving and immediately half-close. Only join the receive after
the handler has retired, so it cannot keep the tunnel alive for dispatch. -/
private def testOpeningData (endStream : Bool) : IO Unit := do
  let result ← IO.mkRef none
  let handler : ExtendedConnect.Handler := fun _ => pure (.accept {
    run := fun tunnel => do
      let receiver ← Async.toIO tunnel.recv?
      let closed ← tunnel.closeSend
      result.set (some (tunnel, receiver, closed))
  })
  discard <| exerciseConnect handler #[] #[oneByteData endStream] (fun _ _ => pure ())
  let some (tunnel, receiver, closed) ← result.get
    | throw (IO.userError "opening DATA handler did not finish closeSend")
  requireOk closed
  expectEq (← requireOk (← awaitTunnelTask receiver)) (some "x".toUTF8)
    "handler retirement lost DATA from the CONNECT read"
  if endStream then
    expectEq (← awaitTunnelResult tunnel.recv?) none "handler retirement lost CONNECT EOF"
    awaitTunnelResult tunnel.wait
  else
    expectStreamFailure (← awaitTunnelTask (← Async.toIO tunnel.recv?))
      (Error.stream 1 .cancel "tunnel application completed")

private def testOpeningFailure (last : Frame) : IO Unit := do
  let entered ← IO.mkRef false
  let handler : ExtendedConnect.Handler := fun _ => do
    entered.set true
    pure (.reject { status := 403 })
  discard <| exerciseConnect handler #[] #[oneByteData false, last] (fun _ _ => pure ())
  expect (!(← entered.get)) "handler ran for a CONNECT that failed in its opening read"

private def checkCommittedData (context : Server.ConnectionContext)
    (accepted : IO.Ref (Option ExtendedConnect.Tunnel)) (expected : Error)
    (commit : Server.TunnelOwner → IO Unit) : IO Unit := do
  for _ in [:3000] do
    if (← accepted.get).isSome then break
    IO.sleep 1
  let some tunnel ← accepted.get | throw (IO.userError "server did not accept CONNECT")
  let #[stream] ← context.state.atomically do pure (← get).tunnels
    | throw (IO.userError "expected one active tunnel")
  let waiter ← Async.toIO tunnel.wait
  let receiver ← Async.toIO tunnel.recv?
  expect (!(← IO.hasFinished waiter) && !(← IO.hasFinished receiver))
    "tunnel completed before DATA and the stream error"
  commit stream.owner
  expectEq (← requireOk (← awaitTunnelTask receiver)) (some "x".toUTF8)
    "lost committed DATA preceding a stream error"
  expectStreamFailure (← awaitTunnelTask (← Async.toIO tunnel.recv?)) expected
  expectStreamFailure (← awaitTunnelTask waiter) expected
  expectStreamFailure (← awaitTunnelTask (← Async.toIO tunnel.wait)) expected

/-- Let the handler return immediately after closeSend, and finish retirement
before dispatching any remaining events from the same read. -/
private def testFailureBeforeCloseSend (last : Frame) (expected : Error) : IO Unit := do
  let bytes ← requireOk (Frame.encodeBatch #[oneByteData false, last])
  let accepted ← IO.mkRef (none : Option ExtendedConnect.Tunnel)
  let close ← IO.Promise.new
  let closed ← IO.mkRef (none : Option (Except Error Unit))
  let handler : ExtendedConnect.Handler := fun _ => pure (.accept {
    run := fun tunnel => do
      accepted.set (some tunnel)
      discard <| Async.ofTask close.result?
      closed.set (some (← tunnel.closeSend))
  })
  discard <| exerciseConnect handler #[] #[] fun context applications => do
    try
      checkCommittedData context accepted expected fun owner => do
        let some task ← owner.task.get | throw (IO.userError "missing CONNECT handler")
        let committed ← requireOk (← Server.commitPlaintext context bytes)
        close.resolve ()
        awaitTunnelTask task
        let some result ← closed.get | throw (IO.userError "handler did not call closeSend")
        expectStreamFailure result expected
        expect (← Server.dispatchEvents context applications committed).isNone
          "committed stream failure caused a connection error"
    finally
      close.resolve ()

/-- Deliver the peer's END_STREAM while the server's END_STREAM is in the
transport. A failed write must reach both the waiter and every closeSend. -/
private def testFailedEndStreamWrite : IO Unit := do
  let ending ← requireOk <| Frame.encode {
    header := { frameType := .data, streamId := 1, length := 0, flags := FrameFlag.endStream }
    payload := .empty
  }
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let failure := "END_STREAM write failed"
  let write : ByteArray → Async Unit := fun bytes => do
    if bytes == ending then
      entered.resolve ()
      discard <| Async.ofTask release.result?
      throw (IO.userError failure)
  let results : IO.Promise (Array (Except Error Unit)) ← IO.Promise.new
  let handler : ExtendedConnect.Handler := fun _ => pure (.accept {
    run := fun tunnel => do
      let waiter ← Async.toIO tunnel.wait
      let first ← tunnel.closeSend
      let again ← tunnel.closeSend
      results.resolve #[← Async.ofAsyncTask waiter, first, again]
  })
  discard <| exerciseConnect handler #[] #[] (write := write) fun context applications => do
    try
      for _ in [:3000] do
        if ← entered.isResolved then break
        IO.sleep 1
      expect (← entered.isResolved) "server did not start writing END_STREAM"
      requireOk (← Server.processPlaintext context applications ending)
      let #[tunnel] ← context.state.atomically do pure (← get).tunnels
        | throw (IO.userError "missing tunnel during END_STREAM write")
      expect (tunnel.recvClosed && !(← tunnel.owner.terminalSignal.isResolved))
        "peer END_STREAM completed the tunnel before the local write finished"
    finally
      release.resolve ()
  expect (← results.isResolved) "tunnel handler did not report its results"
  for result in results.result!.get do
    let .error error := result | throw (IO.userError "failed END_STREAM reported success")
    expectEq error.message failure "tunnel lost the END_STREAM write failure"

private def waitForSettingsAck (wire : Server.Wire) : IO Unit := do
  for _ in [:3000] do
    if (← wire.budget.snapshot).items == 0 then break
    IO.sleep 1
  expectEq (← wire.budget.snapshot).items 0 "SETTINGS acknowledgement stalled"

/-- Hold the acceptance HEADERS in the only writer slot. -/
private def exerciseOccupiedWriter (run : ExtendedConnect.Tunnel → Async Unit)
    (check : Server.ConnectionContext → Server.Applications → IO Unit) : IO Unit := do
  let accept ← IO.Promise.new
  let entered ← IO.Promise.new
  let release ← IO.Promise.new
  let write : ByteArray → Async Unit := fun bytes => do
    if let .ok #[frame] := Frame.decodeAll bytes then
      if frame.header.frameType == .headers then
        entered.resolve ()
        discard <| Async.ofTask release.result?
  let handler : ExtendedConnect.Handler := fun _ => do
    discard <| Async.ofTask accept.result?
    pure (.accept { run := fun tunnel => do
      discard <| Async.ofTask entered.result?
      run tunnel })
  discard <| exerciseConnect handler #[] #[] (write := write) (limits := { maxItems := 1 })
    fun context applications => do
      try
        -- Let the SETTINGS acknowledgement leave the FIFO before accepting.
        waitForSettingsAck context.wire
        accept.resolve ()
        check context applications
      finally
        release.resolve ()

/-- The END_STREAM admission error must outlive the handler that attempted
the half-close. -/
private def testFailedEndStreamAdmission : IO Unit := do
  let results ← IO.mkRef (none : Option (ExtendedConnect.Tunnel × Except Error Unit × Except Error Unit))
  let run := fun (tunnel : ExtendedConnect.Tunnel) => do
    let waiter ← Async.toIO tunnel.wait
    let first ← tunnel.closeSend
    results.set (some (tunnel, first, ← Async.ofAsyncTask waiter))
  exerciseOccupiedWriter run fun context _ => do
    for _ in [:3000] do
      if (← results.get).isSome then break
      IO.sleep 1
    expect (← results.get).isSome "END_STREAM admission failure stranded the pending waiter"
    expectEq (← context.wire.budget.snapshot).rejected 1 "expected one rejected END_STREAM"
  let some (tunnel, first, waited) ← results.get | throw (IO.userError "missing tunnel results")
  let later ← Async.toIO do pure (← tunnel.wait, ← tunnel.closeSend)
  expect (← Server.waitTaskFinishedWithinIO later 3000) "retired tunnel lost its terminal signal"
  let (future, again) ← later.block
  for result in [first, waited, future, again] do
    let .error error := result | throw (IO.userError "rejected END_STREAM reported success")
    expectEq error (Error.localInput "HTTP/2 writer queue capacity exceeded")
      "tunnel lost the END_STREAM admission error"

/-- A rejected automatic connection WINDOW_UPDATE still leaves DATA and
RST_STREAM committed to the tunnel, even when shutdown follows immediately. -/
private def testFailedCreditAdmission : IO Unit := do
  let reset ← requireOk (RstStream.frame 1 .cancel)
  let bytes ← requireOk (Frame.encodeBatch #[oneByteData false, reset])
  let accepted ← IO.mkRef (none : Option ExtendedConnect.Tunnel)
  let release ← IO.Promise.new
  let run : ExtendedConnect.Tunnel → Async Unit := fun tunnel => do
    accepted.set (some tunnel)
    discard <| Async.ofTask release.result?
  exerciseOccupiedWriter run fun context applications => do
    try
      checkCommittedData context accepted peerCancel fun owner => do
        expectEq (← context.wire.budget.snapshot).items 1 "writer slot was not occupied"
        let .error failure ← Server.processPlaintext context applications bytes
          | throw (IO.userError "automatic WINDOW_UPDATE admission succeeded")
        expectEq failure (Error.connection .internalError "HTTP/2 writer queue capacity exceeded")
          "wrong connection error on WINDOW_UPDATE admission failure"
        expectEq (← context.wire.budget.snapshot).rejected 1 "expected one rejected WINDOW_UPDATE"
        Server.failTunnelOwner owner failure true
    finally
      release.resolve ()

/-- The keepalive PING occupies the only writer slot. Failure to enqueue an
automatic WINDOW_UPDATE, the 501 response or its reset must not skip the ACK. -/
private def testDispatchAfterWriteFailure (limit : Nat) (withData : Bool) : IO Unit := do
  let ping ← requireOk (Ping.frame Server.keepalivePayload)
  let pingBytes ← requireOk (Frame.encode ping)
  let release ← IO.Promise.new
  let write : ByteArray → Async Unit := fun bytes => do
    if bytes == pingBytes then discard <| Async.ofTask release.result?
  let state ← Std.Mutex.new (Server.newManagedState {} {})
  let stopToken ← Std.CancellationToken.new
  let wire ← Server.startWire write { maxItems := 1 } stopToken (fun _ => pure ())
  let context : Server.ConnectionContext := { state, wire, stopToken }
  try
    let settings ← requireOk <| Settings.frame #[{ id := .maxHeaderListSize, value := limit }]
    let hello ← requireOk (Frame.encode settings)
    requireOk (← Server.processPlaintext context {} (connectionPreface ++ hello))
    waitForSettingsAck wire
    expect (← Server.emitKeepalivePing context) "keepalive PING was not admitted"
    expectEq (← wire.budget.snapshot).items 1 "keepalive PING did not occupy the writer"
    expectEq (← state.atomically get).pendingPing (some Server.keepalivePayload)
      "keepalive PING was not pending"
    let fields := Headers.empty |>.insert ":method" "POST" |>.insert ":scheme" "http"
      |>.insert ":authority" "localhost" |>.insert ":path" "/"
    let (_, _, headers) ← requireOk <|
      Connection.openStream (Connection.initial .client) fields (!withData)
    let data := if withData then #[oneByteData true] else #[]
    let ack ← requireOk (Ping.frame Server.keepalivePayload true)
    let bytes ← requireOk (Frame.encodeBatch (headers ++ data ++ #[ack]))
    let .error failure ← Server.processPlaintext context {} bytes
      | throw (IO.userError "POST succeeded with a full writer")
    expectEq failure (Error.connection .internalError "HTTP/2 writer queue capacity exceeded")
      "deferred POST dispatch lost the original admission error"
    expect (← state.atomically get).pendingPing.isNone "POST failure prevented PING ACK dispatch"
  finally
    release.resolve ()
    Async.block (Server.drainWire wire)

def testKeepaliveTimeout : IO Unit := do
  let server <- Server.serveApplications {} {
    address := Server.loopback 0
    keepaliveIntervalMs := some 10
    keepaliveTimeoutMs := 10
  }
  let client <- connect server.localAddress
  try
    let first <- receiveFrame client
    expectEq first.header.frameType FrameType.settings
      "keepalive server preface did not begin with SETTINGS"
    Async.block (client.send (← clientPrefaceAndSettings))
    let record <- waitForClosedRecord server
    match record.cause with
    | Server.CloseCause.keepaliveTimeout => pure ()
    | _ => throw (IO.userError "unacknowledged PING did not cause a keepalive timeout")
  finally
    retireClient client
    Server.shutdown server
    Server.wait server (some 3000)
  expect (← Server.isClosed server) "keepalive server retained work after shutdown"

private partial def drainPeer (socket : TCP.Socket.Client) : Async Unit := do
  if (← socket.recv? 65536).isSome then drainPeer socket

/-- Queue a second write behind the stalled DATA. Sample both promises
synchronously when cancelOwnedTunnels signals the owner, before the bounded
join can start. A dropped signal must not count as an observation. -/
private def observeAcksBeforeJoin (server : Server.Server) : IO (Task Bool) := do
  let #[connection] ← Server.activeSnapshot server
    | throw (IO.userError "expected one stalled connection")
  let some wire ← connection.wire.get | throw (IO.userError "missing connection writer")
  let #[⟨_, writeAck, _⟩] ← wire.completions.state.atomically do pure (← get).pending
    | throw (IO.userError "expected one pending tunnel write")
  let #[tunnel] ← connection.state.atomically do pure (← get).tunnels
    | throw (IO.userError "expected one active tunnel")
  let ping ← requireOk (Ping.frame "shutdown".toUTF8)
  let bytes ← requireOk (Frame.encode ping)
  let queuedAck ← requireOk (← wire.enqueueAcknowledged bytes)
  expect (!(← writeAck.isResolved) && !(← queuedAck.isResolved))
    "fixture did not stall both writes"
  BaseIO.mapTask (fun signal => do
    return signal.isSome && (← writeAck.isResolved) && (← queuedAck.isResolved))
    tunnel.owner.terminalSignal.result? (sync := true)

/-- A single DATA frame exceeds the TCP send buffer. Keep the peer unread
until forced teardown has settled the tunnel's ACK and retired the connection.
The handler also waits on a separate gate to exercise the bounded join. -/
def testStalledTunnelWrite : IO Unit := do
  let payload := ByteArray.mk (Array.replicate maxFramePayloadLength 42)
  let sendGate ← IO.Promise.new
  let release ← IO.Promise.new
  let result : IO.Promise (Except Error Unit) ← IO.Promise.new
  let handler : ExtendedConnect.Handler := fun _ => pure (.accept {
    run := fun tunnel => do
      discard <| Async.ofTask sendGate.result?
      result.resolve (← tunnel.send payload)
      discard <| Async.ofTask release.result?
  })
  let server ← Server.serveExtendedConnect handler {
    address := Server.loopback 0
    writerLimits := { maxBytes := 32 * 1024 * 1024 }
  }
  let client ← connect server.localAddress
  try
    discard <| receiveFrameType client .settings
    let settings ← requireOk <| Settings.frame #[
      { id := .maxFrameSize, value := payload.size },
      { id := .initialWindowSize, value := payload.size }
    ]
    let credit ← requireOk <| WindowUpdate.frame 0 payload.size
    let headers ← requireOk <| ExtendedConnect.encodeRequest {
      protocol := "websocket", scheme := "http", authority := "localhost", path := "/"
    }
    let (block, _) ← requireOk (Hpack.encodeHeaderBlock {} headers)
    let request : Frame := {
      header := { length := block.size, frameType := .headers,
                  flags := FrameFlag.endHeaders, streamId := 1 }
      payload := block
    }
    let ack ← requireOk (Settings.frame #[] true)
    let frames ← requireOk (Frame.encodeBatch #[settings, ack, credit, request])
    Async.block (client.send (connectionPreface ++ frames))
    discard <| receiveFrameType client .headers
    sendGate.resolve ()
    let some _ ← Async.block (client.recv? 1) | throw (IO.userError "missing tunnel DATA")
    let acksSettled ← observeAcksBeforeJoin server
    Server.shutdown server
    Server.wait server (some 0)
    expect (← Server.isClosed server) "stalled writer retained the connection"
    expect ((← IO.hasFinished acksSettled) && acksSettled.get)
      "in-flight and queued write acknowledgements must settle before the owner join"
    expect (← IO.hasFinished result.result?) "server stranded the tunnel write acknowledgement"
    let some (.error error) := result.result?.get
      | throw (IO.userError "stalled tunnel write was acknowledged as successful")
    expectEq error.message "server shutdown" "tunnel write lost its shutdown cause"
  finally
    sendGate.resolve ()
    release.resolve ()
    Server.shutdown server
    -- Release any pending native send before discarding the socket.
    let drain ← Async.toIO (drainPeer client)
    try
      Server.wait server (some 0)
      for _ in [:3000] do
        if ← IO.hasFinished drain then break
        IO.sleep 1
      unless ← IO.hasFinished drain do
        IO.cancel drain
        throw (IO.userError "stalled tunnel peer did not reach EOF")
      Async.block (Async.ofAsyncTask drain)
    finally
      retireClient client

/-- Pause the failing transport inside the first ACK's synchronous listener.
Forced shutdown must settle the rest before signalling the tunnel owner, even
while the original publisher is still in resolve. -/
private def testConcurrentWriterFailure : IO Unit := do
  let server ← Server.bind { address := Server.loopback 0 }
  let connection ← Server.makeConnection server {} (← TCP.Socket.Client.mk)
  let owner ← Server.newTunnelOwner
  connection.state.atomically do
    modify fun state => { state with tunnels := #[{ streamId := 1, owner, phase := .active }] }
  let failSend ← IO.Promise.new
  let wire ← Server.startWire (fun _ => do
    discard <| Async.ofTask failSend.result?
    throw (IO.userError "transport failed")) {} connection.stopToken (fun _ => pure ())
  connection.wire.set (some wire)
  Server.registerActive server connection
  let first ← requireOk (← wire.enqueueAcknowledged "first".toUTF8)
  let queued ← requireOk (← wire.enqueueAcknowledged "queued".toUTF8)
  let handler ← Async.toIO do discard <| Server.awaitWrite queued
  owner.task.set (some handler)
  let sampled : AsyncTask Bool ← IO.mapTask (fun signal => do
    return signal.isSome && (← first.isResolved) && (← queued.isResolved))
    owner.terminalSignal.result? (sync := true)
  let entered ← IO.Promise.new
  let listener : AsyncTask Unit ← IO.mapTask (fun _ => do
    entered.resolve ()
    expect (← Server.waitTaskFinishedWithinIO sampled 3000)
      "shutdown blocked on a synchronous ACK listener") first.result? (sync := true)
  failSend.resolve ()
  discard <| IO.wait entered.result?
  expect ((← first.isResolved) && !(← queued.isResolved)) "transport failure did not pause"
  Server.forceStopConnections server
  let finished ← Async.toIO (Server.finishConnection server connection none)
  finished.block
  listener.block
  expect (← sampled.block) "shutdown signalled the owner before all ACKs were resolved"
  expect (← IO.hasFinished handler) "owner was still waiting for its ACK after the join"
  for ack in [first, queued] do
    let some (.error error) := ack.result?.get
      | throw (IO.userError "transport failure did not fail the write")
    expectEq (toString error) "transport failed" "shutdown overwrote the transport error"

def testShutdownStatus : IO Unit := do
  let server <- Server.serveApplications {} { address := Server.loopback 0 }
  expect (← Server.checkAccepting server) "new server was not accepting"
  expect (!(← Server.isShutdown server)) "new server was already shut down"
  expect (!(← Server.isClosed server)) "live server reported closed"
  Server.shutdown server
  Server.wait server (some 3000)
  expect (← Server.isShutdown server) "shutdown status was not sticky"
  expect (← Server.isClosed server) "server was not closed after wait"
  expect (!(← Server.checkAccepting server)) "closed server still reported accepting"
  expectEq (← Server.activeConnectionCount server) 0
    "closed server retained an active connection"

def run : IO Unit := do
  testSettingsAndInvalidPreface
  testDefaultResourceSettings
  testOversizedHeaderRejectedBeforePayload
  testMalformedRequestIsStreamScoped
  testUnsendableRejection
  testBufferedDataAfterPruning
  testOpeningData false
  testOpeningData true
  testOpeningFailure (← requireOk (RstStream.frame 1 .cancel))
  testOpeningFailure (← requireOk (WindowUpdate.frame 1 2147483647))
  testFailureBeforeCloseSend (← requireOk (RstStream.frame 1 .cancel)) peerCancel
  testFailureBeforeCloseSend (← requireOk (WindowUpdate.frame 1 2147483647))
    (Error.stream 1 .flowControlError "stream send window overflowed")
  testFailedEndStreamWrite
  testFailedEndStreamAdmission
  testFailedCreditAdmission
  testDispatchAfterWriteFailure 32 true
  testDispatchAfterWriteFailure 32 false
  testDispatchAfterWriteFailure 4096 false
  testKeepaliveTimeout
  testStalledTunnelWrite
  testConcurrentWriterFailure
  testShutdownStatus
  IO.println "HTTP/2 server lifecycle tests passed"

end Http2.ServerLifecycleTest

public def main : IO Unit :=
  Http2.ServerLifecycleTest.run
