module

import all Http2.Client
import all Http2.WriterBudget
import Http2.Server

open Std.Async

namespace Http2.ClientExtendedConnectTest

def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

def expectEq [BEq α] (actual expected : α) (message : String) : IO Unit :=
  expect (actual == expected) message

def requireOk (result : Except Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError error.message)

def expectError (result : Except Error α) (message : String) : IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError message)

def expectErrorCode (result : Except Error α) (code : ErrorCode)
    (message : String) : IO Unit :=
  match result with
  | .error error => expectEq error.code code message
  | .ok _ => throw (IO.userError message)

def portOf (address : Std.Net.SocketAddress) : UInt16 :=
  match address with
  | .v4 address => address.port
  | .v6 address => address.port

partial def echo (tunnel : ExtendedConnect.Tunnel) : Async Unit := do
  match ← tunnel.recv? with
  | .error _ => pure ()
  | .ok none => discard <| tunnel.closeSend
  | .ok (some bytes) =>
      match ← tunnel.send bytes with
      | .error _ => pure ()
      | .ok () => echo tunnel

partial def drain (tunnel : ExtendedConnect.Tunnel) : Async Unit := do
  match ← tunnel.recv? with
  | .error _ | .ok none => pure ()
  | .ok (some _) => drain tunnel

partial def receiveExactly (tunnel : ExtendedConnect.Tunnel) (size : Nat)
    (accumulator : ByteArray := ByteArray.empty) : Async (Except Error ByteArray) := do
  if accumulator.size >= size then
    pure (.ok accumulator)
  else
    match ← tunnel.recv? with
    | .error error => pure (.error error)
    | .ok none => pure (.error (Error.connection .internalError
        "extended CONNECT tunnel ended before the expected bytes arrived"))
    | .ok (some bytes) => receiveExactly tunnel size (accumulator.append bytes)

def repeatByte (count : Nat) (value : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate count value)

def awaitPromiseWithin (promise : IO.Promise Unit) (milliseconds : Nat) : IO Bool :=
  Async.block <| Async.race
    (do pure (← Async.ofTask promise.result?).isSome)
    (do
      Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat milliseconds)
      pure false)

partial def awaitNoManagedTunnels (server : Server.Server) (remainingMs : Nat := 2000) :
    IO Bool := do
  if (← Server.TestSupport.managedTunnelCount server) == 0 then
    pure true
  else if remainingMs == 0 then
    pure false
  else
    IO.sleep 1
    awaitNoManagedTunnels server (remainingMs - 1)

partial def awaitBackgroundRetirement (connection : Client.Connection)
    (remainingMs : Nat := 2000) : IO Bool := do
  if ← Client.backgroundTasksFinished connection then
    pure true
  else if remainingMs == 0 then
    pure false
  else
    IO.sleep 1
    awaitBackgroundRetirement connection (remainingMs - 1)

def request (path : String := "/echo") : ExtendedConnect.Request := {
  protocol := "websocket"
  scheme := "http"
  authority := "localhost"
  path
  headers := Headers.singleton "origin" "https://example.test"
}

def handler : ExtendedConnect.Handler := fun incoming => do
  if incoming.path == "/reject" then
    pure (.reject {
      status := 403
      headers := Headers.singleton "x-rejected" "true"
    })
  else if incoming.path == "/half-close" then
    pure (.accept {
      run := fun tunnel => do
        discard <| tunnel.closeSend
        drain tunnel
    })
  else if incoming.path == "/reset-after-data" then
    pure (.accept {
      run := fun tunnel => do
        discard <| tunnel.send "before reset".toUTF8
        tunnel.cancel
    })
  else
    pure (.accept {
      headers := Headers.singleton "x-tunnel" "ready"
      run := echo
    })

def openTunnel (connection : Client.Connection) (path : String := "/echo") :
    IO (ExtendedConnect.Response × ExtendedConnect.Tunnel) := do
  match ← Async.block (connection.openExtendedConnect (request path)) with
  | .error error => throw (IO.userError error.message)
  | .ok (.rejected response) =>
      throw (IO.userError s!"extended CONNECT was rejected with {response.status}")
  | .ok (.accepted response tunnel) => pure (response, tunnel)

def testCapabilityDisabled : IO Unit := do
  let server ← Server.serveApplications {} { address := Server.loopback 0 }
  try
    let connection ← Client.connect {
      address := Server.loopback (portOf server.localAddress)
      authority := "localhost"
    }
    try
      expectEq (← requireOk (← Async.block connection.peerExtendedConnectEnabled)) false
        "client reported extended CONNECT without the server setting"
      expectError (← Async.block (connection.openExtendedConnect request))
        "client opened extended CONNECT without peer capability"
    finally
      Async.block (Client.close connection)
      expect (← Client.backgroundTasksFinished connection)
        "client background tasks remained after close"
  finally
    Server.shutdown server
    Server.wait server (some 3000)

def testPeerClosureRetiresClient : IO Unit := do
  let server ← Server.serveApplications {} { address := Server.loopback 0 }
  let connection ← Client.connect {
    address := Server.loopback (portOf server.localAddress)
    authority := "localhost"
  }
  Server.shutdown server
  Server.wait server (some 3000)
  expect (← awaitBackgroundRetirement connection)
    "peer closure left the HTTP/2 client writer or reader running"
  -- A later explicit close observes the same completed retirement election.
  Async.block (Client.close connection)

def testRuntime : IO Unit := do
  let openingEntered ← IO.Promise.new
  let openingRelease ← IO.Promise.new
  let openingExited ← IO.Promise.new
  let runtimeHandler : ExtendedConnect.Handler := fun incoming => do
    if incoming.path == "/pending" then
      openingEntered.resolve ()
      try
        discard <| Async.ofTask openingRelease.result?
        handler incoming
      finally
        openingExited.resolve ()
    else
      handler incoming
  let server ← Server.serveExtendedConnect runtimeHandler {
    address := Server.loopback 0
    maxConcurrentStreams := some 8
  }
  try
    let connection ← Client.connect {
      address := Server.loopback (portOf server.localAddress)
      authority := "localhost"
    }
    try
      expectEq (← requireOk (← Async.block connection.peerExtendedConnectEnabled)) true
        "client did not observe SETTINGS_ENABLE_CONNECT_PROTOCOL"

      let cancellation ← Std.CancellationToken.new
      let pending ← Async.toIO <|
        connection.openExtendedConnect (request "/pending") (some cancellation)
      expect (← awaitPromiseWithin openingEntered 2000)
        "pending extended CONNECT handler did not start"
      discard <| Http2.CancellationToken.cancel cancellation
      expectError (← Async.block (Async.ofAsyncTask pending))
        "cancelled extended CONNECT opening succeeded"
      expectEq (← Client.TestSupport.activeTunnelCount connection) 0
        "cancelled opening retained an untransferred tunnel"
      openingRelease.resolve ()
      expect (← awaitPromiseWithin openingExited 2000)
        "cancelled extended CONNECT handler did not retire"

      let (response, tunnel) ← openTunnel connection
      expectEq response.status 200 "accepted tunnel response status differed"
      expectEq (response.headers.get? "x-tunnel") (some "ready")
        "accepted tunnel response headers differed"

      let payload := repeatByte 70000 0x5a
      let receiveTask ← Async.toIO (receiveExactly tunnel payload.size)
      discard <| requireOk (← Async.block (tunnel.send payload))
      expectEq (← requireOk (← Async.block (Async.ofAsyncTask receiveTask))) payload
        "tunnel payload changed across HTTP/2 frames or flow-control windows"
      discard <| requireOk (← Async.block tunnel.closeSend)
      expectEq (← requireOk (← Async.block tunnel.recv?)) none
        "peer END_STREAM was not surfaced as end-of-input"
      discard <| requireOk (← Async.block tunnel.wait)

      let (_, halfClosed) ← openTunnel connection "/half-close"
      expectEq (← requireOk (← Async.block halfClosed.recv?)) none
        "server half-close was not surfaced as end-of-input"
      let terminalWait ← Async.toIO halfClosed.wait
      discard <| requireOk (← Async.block halfClosed.closeSend)
      discard <| requireOk (← Async.block (Async.ofAsyncTask terminalWait))

      let (_, resetAfterData) ← openTunnel connection "/reset-after-data"
      let resetWait ← Async.toIO resetAfterData.wait
      expectEq (← requireOk (← Async.block resetAfterData.recv?))
        (some "before reset".toUTF8)
        "concurrent tunnel wait discarded DATA preceding RST_STREAM"
      expectErrorCode (← Async.block resetAfterData.recv?) .cancel
        "tunnel receive lost the peer RST_STREAM code"
      expectErrorCode (← Async.block (Async.ofAsyncTask resetWait)) .cancel
        "tunnel wait lost the peer RST_STREAM code"

      match ← Async.block (connection.openExtendedConnect (request "/reject")) with
      | .ok (.rejected rejection) =>
          expectEq rejection.status 403 "rejection response status differed"
          expectEq (rejection.headers.get? "x-rejected") (some "true")
            "rejection response headers differed"
      | .ok (.accepted _ tunnel) =>
          Async.block tunnel.cancel
          throw (IO.userError "rejected extended CONNECT request was accepted")
      | .error error => throw (IO.userError error.message)

      let (_, cancelled) ← openTunnel connection
      Async.block cancelled.cancel
      expectError (← Async.block cancelled.wait)
        "cancelled tunnel completed successfully"
      expectEq (← Client.TestSupport.activeTunnelCount connection) 0
        "terminal tunnels remained owned by the client"
      expect (← awaitNoManagedTunnels server)
        "terminal tunnels remained owned by the server connection"
    finally
      Async.block (Client.close connection)
      expect (← Client.backgroundTasksFinished connection)
        "client background tasks remained after close"
  finally
    Server.shutdown server
    Server.wait server (some 3000)

private def readBytes (peer : TCP.Socket.Client) (size : Nat) : Async ByteArray := do
  let mut bytes := ByteArray.empty
  while bytes.size < size do
    let some chunk ← peer.recv? (size - bytes.size).toUInt64
      | throw (IO.userError "client closed before the expected frame")
    bytes := bytes ++ chunk
  return bytes

private def readFrame (peer : TCP.Socket.Client) (kind : FrameType) (id : Nat) : IO Frame :=
  Async.block <| Async.race (do
    let header ← requireOk <| Frame.decodeHeader (← readBytes peer frameHeaderSize)
    expect (header.frameType == kind && header.streamId == id)
      s!"expected {repr kind} on stream {id}, got {repr header}"
    return { header, payload := ← readBytes peer header.length })
    (do
      Std.Async.sleep (Std.Time.Millisecond.Offset.ofNat 3000)
      throw (IO.userError s!"timed out waiting for {repr kind} on stream {id}"))

private def fieldsFrame (id : Nat) (fields : Headers) (endStream := false) : IO Frame := do
  let (payload, _) ← requireOk <| Hpack.encodeHeaderBlock {} fields
  let flags := if endStream then FrameFlag.combine #[FrameFlag.endHeaders, FrameFlag.endStream]
    else FrameFlag.endHeaders
  return { header := { streamId := id, frameType := .headers, flags, length := payload.size }, payload }

private def awaitWaiters (connection : Client.Connection) (count : Nat) : IO Unit := do
  for _ in [:3000] do
    let waiting ← connection.wakeup.state.atomically do pure (← get).consumers.toArray.size
    if waiting == count then return
    IO.sleep 1
  throw (IO.userError s!"expected {count} sleeping client waiters")

/-- Hold admission during SETTINGS processing. New capabilities must remain
invisible until ACK admission, even to a caller that did not wait for a wakeup. -/
private def enableConnect (connection : Client.Connection) : IO Unit := do
  let settings ← requireOk <| Settings.frame #[
    { id := .enableConnectProtocol, value := 1 }, { id := .maxConcurrentStreams, value := 1 }]
  let ack ← requireOk <| Settings.frame #[] true
  let bytes ← requireOk <| Frame.encodeBatch #[settings, ack]
  let reader : AsyncTask Bool ← connection.writerBudget.state.atomically do
    let task ← IO.asTask (prio := .dedicated) (Client.processInboundChunk connection bytes)
    for _ in [:3000] do
      let available ← connection.state.tryAtomically do pure (← get).protocol.receivedSettings
      if available.isNone then return task
      expect (available == some false) "published CONNECT capability before queuing SETTINGS ACK"
      IO.sleep 1
    throw (IO.userError "reader never reached SETTINGS ACK admission")
  expect (← reader.block) "reader failed on initial peer SETTINGS"

private def withWirePeer (test : Client.Connection → TCP.Socket.Client → IO Unit)
    (writerLimits : WriterLimits := {}) : IO Unit := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (Server.loopback 0)
  listener.listen 1
  let accepted ← Async.toIO listener.accept
  let connection ← Client.connect { address := ← listener.getSockName, writerLimits }
  let peer ← accepted.block
  try
    expectEq (← (readBytes peer connectionPreface.size).block) connectionPreface "wrong client preface"
    let initial ← readFrame peer .settings 0
    expect (!Settings.isAck initial) "client skipped its initial SETTINGS"
    test connection peer
  finally
    (Client.close connection).block
    try peer.shutdown.block catch _ => pure ()

private def testAckAdmissionFailure : IO Unit :=
  withWirePeer fun connection _ => do
    let opening ← Async.toIO (connection.openExtendedConnect request)
    awaitWaiters connection 1
    connection.writerBudget.close
    let settings ← requireOk (Settings.frame #[{ id := .enableConnectProtocol, value := 1 }])
    let wire ← requireOk (Frame.encode settings)
    expect (!(← Client.processInboundChunk connection wire)) "reader ignored failed ACK admission"
    expectErrorCode (← connection.peerExtendedConnectEnabled.block) .internalError
      "CONNECT capability became available without an ACK"
    expectErrorCode (← opening.block) .internalError "opener survived failed SETTINGS ACK"
    expectEq (← Client.TestSupport.activeTunnelCount connection) 0 "failed ACK left a tunnel"

private def awaitWriterIdle (connection : Client.Connection) : IO Unit := do
  for _ in [:3000] do
    if (← connection.writerStats).items == 0 then return
    IO.sleep 1
  throw (IO.userError "client writer did not release its slot")

private def testFailedEndStreamAdmission : IO Unit :=
  withWirePeer (writerLimits := { maxItems := 1 }) fun connection peer => do
    awaitWriterIdle connection
    enableConnect connection
    discard <| readFrame peer .settings 0
    awaitWriterIdle connection
    let opening ← Async.toIO (connection.openExtendedConnect request)
    discard <| readFrame peer .headers 1
    let ok ← fieldsFrame 1 (Headers.singleton ":status" "200")
    (peer.send (← requireOk (Frame.encode ok))).block
    let .accepted _ tunnel ← requireOk (← opening.block)
      | throw (IO.userError "expected accepted CONNECT")
    let pending ← Async.toIO tunnel.wait
    awaitWaiters connection 1
    -- Reserve the sole slot directly so socket timing cannot free it before END_STREAM.
    awaitWriterIdle connection
    expect (← connection.writerBudget.reserve 1) "could not occupy the client writer"
    let first ← try tunnel.closeSend.block finally connection.writerBudget.release 1
    expectErrorCode first .enhanceYourCalm "closeSend did not report writer saturation"
    expect (← awaitBackgroundRetirement connection) "writer failure did not retire the reader"
    expectErrorCode (← pending.block) .enhanceYourCalm "pending wait lost the admission error"
    expectErrorCode (← tunnel.wait.block) .enhanceYourCalm "later wait lost the admission error"
    expectErrorCode (← tunnel.closeSend.block) .enhanceYourCalm "repeated closeSend lost the admission error"
    expectEq (← connection.writerStats).rejected 1 "retried rejected END_STREAM"

/-- Exercise real client writes with a silent peer. Hand a batch to the reader
in one call when a particular TCP segmentation is required. -/
private def testOpeningOrder : IO Unit :=
  withWirePeer fun connection peer => do
    let first ← Async.toIO (connection.openExtendedConnect request)
    awaitWaiters connection 1
    enableConnect connection
    let ack ← readFrame peer .settings 0
    expect (Settings.isAck ack && ack.payload.isEmpty) "CONNECT preceded SETTINGS ACK"
    discard <| readFrame peer .headers 1

    let second ← Async.toIO (connection.openExtendedConnect request)
    awaitWaiters connection 2
    expectEq (← Client.TestSupport.activeTunnelCount connection) 1 "stream limit was not enforced"
    let denied ← fieldsFrame 1 (Headers.singleton ":status" "403") true
    (peer.send (← requireOk (Frame.encode denied))).block
    let reset ← readFrame peer .rstStream 1
    expectEq (← requireOk (RstStream.decode reset)) ErrorCode.cancel "missing rejection cleanup"
    -- The peer sends nothing else until the second opener wakes.
    discard <| readFrame peer .headers 3
    let .rejected rejection ← requireOk (← first.block)
      | throw (IO.userError "first CONNECT unexpectedly accepted")
    expectEq rejection.status 403 "lost the rejected CONNECT status"

    let denied ← fieldsFrame 3 (Headers.singleton ":status" "403")
    let trailers ← fieldsFrame 3 (Headers.singleton "x-trailer" "done") true
    let batch ← requireOk (Frame.encodeBatch #[denied, trailers])
    expect (← Client.processInboundChunk connection batch) "rejection trailers closed connection"
    let .rejected response ← requireOk (← second.block)
      | throw (IO.userError "rejection with trailers was accepted")
    expectEq response.status 403 "trailers overwrote the rejected CONNECT status"
    discard <| readFrame peer .rstStream 3

    let third ← Async.toIO (connection.openExtendedConnect request)
    discard <| readFrame peer .headers 5
    let ok ← fieldsFrame 5 (Headers.singleton ":status" "200")
    let payload := "before reset".toUTF8
    let data : Frame := {
      header := { streamId := 5, frameType := .data, length := payload.size }, payload }
    let reset ← requireOk (RstStream.frame 5 .cancel)
    let batch ← requireOk (Frame.encodeBatch #[ok, data, reset])
    expect (← Client.processInboundChunk connection batch) "coalesced reset closed connection"
    let .accepted response tunnel ← requireOk (← third.block)
      | throw (IO.userError "successful CONNECT with DATA before reset was rejected")
    expectEq response.status 200 "missing successful CONNECT status"
    expectEq (← Client.TestSupport.activeTunnelCount connection) 0 "reset retained a tunnel"
    expectErrorCode (← tunnel.wait.block) .cancel "lost the reset during opening"
    expectEq (← requireOk (← tunnel.recv?.block)) (some payload) "reset discarded preceding DATA"
    expectErrorCode (← tunnel.recv?.block) .cancel "missing reset after buffered DATA"
    let credit ← readFrame peer .windowUpdate 0
    expectEq (← requireOk (WindowUpdate.decode credit)) payload.size "incorrect connection credit"

private def testTunnelRetirement : IO Unit := do
  let payload := "retained after pruning".toUTF8
  let serve : ExtendedConnect.Handler := fun incoming =>
    if incoming.path == "/buffer" then pure (.accept {
      run := fun tunnel => do
        requireOk (← tunnel.send payload)
        requireOk (← tunnel.closeSend)
        drain tunnel
    }) else handler incoming
  let server ← Server.serveExtendedConnect serve { address := Server.loopback 0 }
  try
    let connection ← Client.connect { address := server.localAddress }
    try
      let (_, buffered) ← openTunnel connection "/buffer"
      for _ in [:3000] do
        let ended ← connection.state.atomically do
          pure ((Connection.stream? (← get).protocol 1).any (·.phase == .halfClosedRemote))
        if ended then break
        IO.sleep 1
      expect (← connection.state.atomically do
        pure ((Connection.stream? (← get).protocol 1).any (·.phase == .halfClosedRemote)))
        "peer did not half-close before client closeSend"
      requireOk (← buffered.closeSend.block)
      requireOk (← buffered.closeSend.block)
      expectEq (← Client.TestSupport.activeTunnelCount connection) 0
        "successful completion required wait to release client ownership"
      let mut cancelled := #[]
      for _ in [:256] do
        let (_, tunnel) ← openTunnel connection
        tunnel.cancel.block
        cancelled := cancelled.push tunnel
      expectEq (← Client.TestSupport.activeTunnelCount connection) 0
        "256 cancellations without wait retained client tunnel records"
      let protocol ← connection.state.atomically do pure (← get).protocol
      expect (Connection.stream? protocol 1).isNone "client fixture did not prune stream 1"
      requireOk (← buffered.wait.block)
      expectEq (← requireOk (← buffered.recv?.block)) (some payload) "pruning lost client DATA"
      expectEq (← requireOk (← buffered.recv?.block)) none "pruned tunnel lost EOF"
      for tunnel in cancelled do
        expectErrorCode (← tunnel.wait.block) .cancel "reaped tunnel lost local cancellation"
    finally
      (Client.close connection).block
  finally
    Server.shutdown server
    Server.wait server (some 3000)

def run : IO Unit := do
  testOpeningOrder
  testAckAdmissionFailure
  testFailedEndStreamAdmission
  testTunnelRetirement
  testCapabilityDisabled
  testPeerClosureRetiresClient
  testRuntime
  IO.println "HTTP/2 client extended CONNECT tests passed"

end Http2.ClientExtendedConnectTest

public def main : IO Unit :=
  Http2.ClientExtendedConnectTest.run
