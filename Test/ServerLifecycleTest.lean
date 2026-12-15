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
  testKeepaliveTimeout
  testStalledTunnelWrite
  testConcurrentWriterFailure
  testShutdownStatus
  IO.println "HTTP/2 server lifecycle tests passed"

end Http2.ServerLifecycleTest

public def main : IO Unit :=
  Http2.ServerLifecycleTest.run
