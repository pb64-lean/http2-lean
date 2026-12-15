import Http2
import Http2.TrustAnchors
import HaclStar.Random

open Std.Async

private def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def requireOk (value : Except String α) : IO α :=
  match value with
  | .ok result => pure result
  | .error err => throw (IO.userError err)

/- Disposable, directly trusted loopback certificates generated with OpenSSL.
Both are valid 2020–2120 and permit digital signatures. The P-256 server uses
public scalar 1 and serverAuth, with SANs localhost and 127.0.0.1. Its CN
deliberately differs. The Ed25519 client uses 32 bytes of 0x07 and clientAuth.
These public test keys must never be used outside tests. -/
private def serverPEM := "
-----BEGIN CERTIFICATE-----
MIIBgTCCASegAwIBAgIBATAKBggqhkjOPQQDAjAXMRUwEwYDVQQDDAxjbi1vbmx5
LnRlc3QwIBcNMjAwMTAxMDAwMDAwWhgPMjEyMDAxMDEwMDAwMDBaMBcxFTATBgNV
BAMMDGNuLW9ubHkudGVzdDBZMBMGByqGSM49AgEGCCqGSM49AwEHA0IABGsX0fLh
LEJH+Lzm5WOkQPJ3A32BLeszoPShOUXYmMKWT+NC4v4af5uO5+tKfA+eFivOM1dr
MV7Oy7ZAaDe/UfWjYjBgMA4GA1UdDwEB/wQEAwIHgDATBgNVHSUEDDAKBggrBgEF
BQcDATAaBgNVHREEEzARgglsb2NhbGhvc3SHBH8AAAEwHQYDVR0OBBYEFLRno5me
te+mcd4AMvCKnJ5e/aDhMAoGCCqGSM49BAMCA0gAMEUCIBEutTrUY38n6C+btzcz
CAMpvkUSE3lqvPxHcP/IbuouAiEAuzlmZ6DUzTr6hDrCOOPfeVOZCi3jrcFFyHFC
rIkcPGU=
-----END CERTIFICATE-----
"

private def clientPEM := "
-----BEGIN CERTIFICATE-----
MIIBGDCBy6ADAgECAgECMAUGAytlcDARMQ8wDQYDVQQDDAZjbGllbnQwIBcNMjAw
MTAxMDAwMDAwWhgPMjEyMDAxMDEwMDAwMDBaMBExDzANBgNVBAMMBmNsaWVudDAq
MAUGAytlcAMhAOpKbGPinFIKvvVQexMuxfmVR3auvr57kkIe6mkURtIso0YwRDAO
BgNVHQ8BAf8EBAMCB4AwEwYDVR0lBAwwCgYIKwYBBQUHAwIwHQYDVR0OBBYEFExe
zkAjoDQe4qz/zE0XFUqFTwLlMAUGAytlcANBAMh68zvRFlzSz2n4hHoLzW1EuMiR
8beGANBtcy0Cds25lhL7Gzb3ZZi1eKasGxUJQoPPufkyoazmbUAO+qcEqAg=
-----END CERTIFICATE-----
"

private def testTrustAnchors : IO Unit := do
  -- MAA= is an empty DER SEQUENCE, valid PEM but unusable as a certificate.
  let unsupported := "-----BEGIN CERTIFICATE-----\nMAA=\n-----END CERTIFICATE-----\n"
  let mixed := serverPEM ++ unsupported ++ clientPEM
  let (expected, diagnostics) ← requireOk (TLS13.X509.Chain.TrustStore.decodePEMResilient mixed)
  check (expected.anchors.size == 2 && diagnostics.size == 1)
    "unexpected anchors in mixed PEM fixture"
  let .ok pem := Http2.TrustAnchors.validateBundle mixed.toUTF8
    | throw (IO.userError "mixed bundle rejected despite two usable anchors")
  let normalized ← requireOk (TLS13.X509.Chain.TrustStore.decodePEM pem)
  check (normalized == expected) "filtered trust anchors changed or were reordered"
  for invalid in [unsupported, serverPEM ++ "-----BEGIN CERTIFICATE-----\n",
      serverPEM ++ "-----END CERTIFICATE-----\n",
      serverPEM ++ "-----BEGIN CERTIFICATE-----\n!!!!\n-----END CERTIFICATE-----\n"] do
    let .error (.invalidPem _) := Http2.TrustAnchors.validateBundle invalid.toUTF8
      | throw (IO.userError "invalid or unusable PEM was accepted")

private def now : IO Int := do
  return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.toInt

private def serverIdentity : IO Tls.Identity := do
  let certs ← requireOk (TLS13.X509.PEM.decodeCertificates serverPEM)
  let scalar := (ByteArray.mk (Array.replicate 31 0)).push 1
  requireOk (Tls.Identity.createWithKey certs (.p256 scalar) .serverAuth (← now))

private def clientIdentity : IO Tls.Identity := do
  let certs ← requireOk (TLS13.X509.PEM.decodeCertificates clientPEM)
  requireOk (Tls.Identity.create certs ⟨Array.replicate 32 7⟩ .clientAuth (← now))

private def clientAuth : IO Tls.Server.ClientAuthPolicy := do
  return {
    trustStore := ← requireOk (TLS13.X509.Chain.TrustStore.decodePEM clientPEM)
    now := ← now
  }

private def clientConfig : Http2.Client.TlsConfig := {
  serverName := some "127.0.0.1"
  trustAnchorsPEM := some serverPEM
  cipherSuites := #[.aes128GcmSha256]
  requireAlpn := true
}

/-- Supply a fresh identity and ephemeral keys for each loopback handshake. -/
private def serverConfig (alpn : List String) (mtls : Bool) : IO Tls.Server.Config := do
  let identity ← serverIdentity
  let policy ← if mtls then some <$> clientAuth else pure none
  return {
    serverRandom := ← HaclStar.Random.bytes 32
    x25519Private := ← HaclStar.Random.sampleX25519Private
    mlkemEntropy := some (← HaclStar.Random.sampleMLKEMCoins)
    certificateChain := identity.certificateChain
    signingKey := identity.signingKey
    alpnProtocols := alpn
    clientAuth := policy
  }

private def acceptOne (handshake : TCP.Socket.Client → Async α) :
    IO (Std.Net.SocketAddress × AsyncTask α) := do
  let listener ← TCP.Socket.Server.mk
  listener.bind (Http2.Server.loopback 0)
  listener.listen 1
  let task ← Async.toIO do
    let socket ← listener.accept
    try
      handshake socket
    catch error =>
      try socket.shutdown catch _ => pure ()
      throw error
  return (← listener.getSockName, task)

/-- Accept one connection with fragmented handshake reads. The caller joins
the handshake task on both the positive and negative paths. -/
private def listen (mtls : Bool := false) (protocol : String := "h2") :
    IO (Std.Net.SocketAddress × AsyncTask Http2.Tls.ServerSession) := do
  let config ← serverConfig [protocol] mtls
  acceptOne fun socket => do
    let (session, _) ← Http2.Tls.ServerSession.establishWithLeftover socket config 97
    pure session

private def testBootstrapDeadline : IO Unit := do
  -- Leave the TCP connection in the listen queue without sending ServerHello.
  let listener ← TCP.Socket.Server.mk
  listener.bind (Http2.Server.loopback 0)
  listener.listen 1
  let address ← listener.getSockName
  let deadline := (← IO.monoMsNow) + 250
  let error ← try
      let bootstrap ← Http2.Client.bootstrapTls { address } clientConfig (some deadline)
      Async.block bootstrap.close
      pure "succeeded"
    catch error => pure (toString error)
  check (error.contains "timed out" && (← IO.monoMsNow) >= deadline)
    s!"silent TLS bootstrap did not respect the absolute deadline ({error})"
  check (← listener.tryAccept).isSome "client did not connect to silent peer"

private def testManagedHandshakeDeadline : IO Unit := do
  let server ← Http2.Server.serveTlsApplications {} {
    identity? := some (← serverIdentity)
    clientAuth := some (← clientAuth)
    handshakeTimeoutMs := 100
  } { address := Http2.Server.loopback 0 }
  let socket ← TCP.Socket.Client.mk
  try
    Async.block (socket.connect server.localAddress)
    let deadline := (← IO.monoMsNow) + 3000
    while (← IO.monoMsNow) < deadline do
      if let some record := (← Http2.Server.closedConnectionRecords server).back? then
        let .transportError message := record.cause
          | throw (IO.userError s!"unexpected TLS close cause {repr record.cause}")
        check (message.contains "TLS server handshake timed out")
          s!"unexpected silent peer error ({message})"
        return
      IO.sleep 1
    throw (IO.userError "silent client outlived the managed TLS handshake deadline")
  finally
    try Async.block socket.shutdown catch _ => pure ()
    Http2.Server.shutdown server
    Http2.Server.wait server (some 3000)

private def withBootstrap (protocol : String)
    (action : Http2.Client.TlsBootstrap → Http2.Tls.ServerSession → IO Unit) : IO Unit := do
  let (address, task) ← listen (protocol := protocol)
  let bootstrap ← Http2.Client.bootstrapTls { address }
    { clientConfig with alpnProtocols := #[protocol] }
  try
    let server ← Async.block (Async.ofAsyncTask task)
    try action bootstrap server finally Async.block server.close
  finally Async.block bootstrap.close

/-- Seal with real handshake keys. Feed the precise prefix that would have
accompanied Finished, then deliver the suffix through the socket. This
exercises the handoff independently of TCP packet boundaries. -/
private def splitRecord (client : Http2.Tls.ClientSession) (server : Http2.Tls.ServerSession)
    (kind : Tls.Record.ContentType) (bytes : ByteArray) (split padding : Nat)
    (requestUpdate : Bool := false) : IO ByteArray := do
  let wire ← server.state.atomically do
    let state ← get
    let (state, control) ← if requestUpdate then do
        let update ← IO.ofExcept (Tls.Server.requestKeyUpdate state true)
        pure (update.state, update.wireBytes)
      else pure (state, ByteArray.empty)
    let some keys := state.writeKeys? | throw (IO.userError "missing server traffic keys")
    let (keys, wire) ← IO.ofExcept (Tls.Record.«seal» keys kind bytes padding)
    set { state with writeKeys? := some keys }
    pure (control ++ wire)
  if padding > 0 then check (wire.size == 16406) "wrong padded record size"
  let some initial ← client.feedInbound (wire.extract 0 split)
    | throw (IO.userError "unexpected peer close")
  if split < wire.size then
    check (initial.isEmpty && (← client.state.atomically get).decoder.buffered.size == split)
      "incomplete record did not survive the handoff"
    Async.block (server.socket.send (wire.extract split wire.size))
  pure initial

private def feedCloseNotify (client : Http2.Tls.ClientSession) (server : Http2.Tls.ServerSession) :
    IO Unit := do
  let alert ← server.state.atomically do
    let output ← IO.ofExcept (Tls.Server.closeNotify (← get))
    set output.state
    pure output.wireBytes
  check (← client.feedInbound alert).isNone "missing close_notify"

/-- One-byte handshake reads leave the decoder exactly at Finished. Send the
next record in the same write so it is already readable when bootstrap checks
the socket. The padded response cannot fit in a single 16 KiB poll. -/
private def testHttp1Bootstrap (response : ByteArray) : IO Unit := do
  let cases : List (Option (Tls.Record.ContentType × ByteArray × Nat) × String) := [
    (some (.applicationData, response, 16384 - response.size), "unsolicited TLS application data"),
    (some (.alert, ⟨#[1, 0]⟩, 0), "TLS peer closed before HTTP/1 request"),
    (none, toString Tls.Client.Error.unexpectedEOF)]
  for (record?, expected) in cases do
    let config ← serverConfig ["http/1.1"] false
    let (address, task) ← acceptOne fun socket => do
      let mut state := Tls.Server.start config
      while state.phase != .waitingClientFinished do
        let some chunk ← socket.recv? 16384 | throw (IO.userError "missing ClientHello")
        let output ← IO.ofExcept (Tls.Server.feed state chunk)
        state := output.state
        let mut flight := output.wireBytes
        if state.phase == .waitingClientFinished then
          if let some (kind, bytes, padding) := record? then
            let some keys := state.writeKeys? | throw (IO.userError "missing server traffic keys")
            let (_, wire) ← IO.ofExcept (Tls.Record.«seal» keys kind bytes padding)
            flight := flight ++ wire
        unless flight.isEmpty do socket.send flight
      if record?.isNone then socket.shutdown
      return socket
    let error ← try
        let bootstrap ← Http2.Client.bootstrapTls { address, readSize := 1 }
          { clientConfig with alpnProtocols := #["http/1.1"] } (some ((← IO.monoMsNow) + 5000))
        Async.block bootstrap.close
        pure "succeeded"
      catch error => pure (toString error)
    let socket ← Async.block (Async.ofAsyncTask task)
    if record?.isSome then
      try Async.block socket.shutdown catch _ => pure ()
    check (error.contains expected) s!"HTTP/1.1 bootstrap expected {expected}, got {error}"

private def testHttp1Adoption : IO Unit := do
  let response := "HTTP/1.1 200 OK\r\nContent-Length: 0\r\n\r\n".toUTF8
  testHttp1Bootstrap response
  -- Complete plaintext, two bytes of a header, a maximum-size record ending
  -- beyond the default 16 KiB receive buffer, then a split KeyUpdate before
  -- the response. The last case needs the reciprocal update before the alert.
  for (split, padding, update) in [(response.size + 22, 0, false), (2, 0, false),
      (16384, 16384 - response.size, false), (2, 0, true)] do
    withBootstrap "http/1.1" fun bootstrap server => do
      let client := bootstrap.session
      let initial ← splitRecord client server .applicationData response split padding update
      let deadline := (← IO.monoMsNow) + 3000
      let rejected ← try
          Async.block (client.ensureNoUnsolicitedApplicationData initial deadline)
          pure false
        catch _ => pure true
      check rejected s!"accepted unsolicited HTTP/1.1 response at split {split}"
      Async.block bootstrap.close
      let error ← try
          discard <| Async.block (server.recvApp (deadlineMs := some deadline))
          pure "missing alert"
        catch error => pure (toString error)
      check (error.contains (toString (Tls.Server.Error.peerAlert 2 10)))
        s!"peer did not receive fatal unexpected_message at split {split} ({error})"
      check (!(← server.state.atomically get).peerKeyUpdatePending)
        "fatal unexpected_message omitted the reciprocal KeyUpdate"
  withBootstrap "http/1.1" fun bootstrap server => do
    let ticket ← requireOk (Tls.Handshake.encodeNewSessionTicket 60 0 .empty "ticket".toUTF8)
    let client := bootstrap.session
    let initial ← splitRecord client server .handshake ticket.encoded 3 0
    Async.block (client.ensureNoUnsolicitedApplicationData initial ((← IO.monoMsNow) + 3000))
    let state ← client.state.atomically get
    check (state.receivedTickets.size == 1 && state.decoder.buffered.isEmpty)
      "HTTP/1.1 adoption did not consume a split NewSessionTicket"
  withBootstrap "http/1.1" fun bootstrap server => do
    let client := bootstrap.session
    feedCloseNotify client server
    let error ← try
        Async.block (client.ensureNoUnsolicitedApplicationData .empty ((← IO.monoMsNow) + 3000))
        pure "succeeded"
      catch error => pure (toString error)
    check (error == "TLS peer closed before HTTP/1 request")
      s!"unexpected HTTP/1.1 handoff after close_notify ({error})"
    -- The authenticated EOF is still cached. A later read must honor its own deadline.
    let error ← try
        discard <| Async.block (client.recvApp (deadlineMs := some 0))
        pure "succeeded"
      catch error => pure (toString error)
    check (error == "TLS read timed out" && (← client.state.atomically get).fatalClosed)
      s!"cached close_notify bypassed the client read deadline ({error})"
  for truncate in [false, true] do
    withBootstrap "http/1.1" fun bootstrap server => do
      let client := bootstrap.session
      let some initial ← client.feedInbound ⟨#[23, 3]⟩
        | throw (IO.userError "unexpected peer close")
      if truncate then Async.block server.socket.shutdown
      let deadline := (← IO.monoMsNow) + (if truncate then 3000 else 100)
      let error ← try
          Async.block (client.ensureNoUnsolicitedApplicationData initial deadline)
          pure "succeeded"
        catch error => pure (toString error)
      let expected := if truncate then toString Tls.Client.Error.unexpectedEOF else "timed out"
      check (error.contains expected) s!"incomplete record at HTTP/1.1 handoff ({error})"

private def testH2Adoption : IO Unit := do
  for closed in [false, true] do
    withBootstrap "h2" fun bootstrap server => do
      let settings ← IO.ofExcept (Http2.Connection.initialWireBytes
        (Http2.Connection.initial .server { enableConnectProtocol := true }))
      let initialInbound ← splitRecord bootstrap.session server .applicationData settings
        (settings.size + 22) 0
      let bootstrap := { bootstrap with initialInbound }
      if closed then
        feedCloseNotify bootstrap.session server
        let error ← try
            let connection ← Http2.Client.Connection.adoptTlsH2 {} bootstrap
            Async.block (Http2.Client.close connection)
            pure "succeeded"
          catch error => pure (toString error)
        check (error.contains "closed before HTTP/2 adoption")
          s!"adopted closed TLS peer ({error})"
        check ((← bootstrap.session.writerStats).peakBytes == 0)
          "sent HTTP/2 preface after close_notify"
      else
        let connection ← Http2.Client.Connection.adoptTlsH2 {} bootstrap
        try
          let .ok true ← Async.block connection.peerExtendedConnectEnabled
            | throw (IO.userError "HTTP/2 adoption lost initial SETTINGS")
          let deadline := (← IO.monoMsNow) + 3000
          let some first ← Async.block (server.recvApp (deadlineMs := some deadline))
            | throw (IO.userError "missing HTTP/2 preface")
          check (first.extract 0 Http2.connectionPreface.size == Http2.connectionPreface)
            "SETTINGS acknowledgement overtook the client preface"
        finally Async.block (Http2.Client.close connection)

/-- Reuse one listener policy across the certificate expiry boundary. Only
the server's per-connection clock changes. -/
private def testClientAuthTime : IO Unit := do
  let client ← clientIdentity
  let leaf ← requireOk (TLS13.X509.Certificate.decode client.certificateChain[0]!)
  let valid := leaf.tbsCertificate.validity
  let stale := valid.notBefore.unixSeconds
  let expiry := valid.notAfter.unixSeconds
  let config : Http2.Server.TlsConfig := {
    identity? := some (← serverIdentity)
    clientAuth := some { (← clientAuth) with now := stale }
    alpnProtocols := ["http/1.1", "h2"]
  }
  let trust ← requireOk (TLS13.X509.Chain.TrustStore.decodePEM serverPEM)
  for timestamp in [expiry, expiry + 1] do
    let fresh ← Http2.Server.TestSupport.freshTlsConfigAt config timestamp
    check (fresh.clientAuth.any (·.now == timestamp)) "stale client authentication time"
    check (fresh.alpnProtocols == ["h2"]) "managed server allowed a non-HTTP/2 protocol"
    let hello ← requireOk ((Tls.Client.start {
      clientRandom := ← HaclStar.Random.bytes 32
      x25519Private := ← HaclStar.Random.sampleX25519Private
      identity := some client
      peerAuth := some { trustStore := trust, hostname := "localhost", now := stale }
      alpnProtocols := #["http/1.1", "h2"]
      requireAlpn := true
    }).mapError toString)
    let server ← requireOk ((Tls.Server.feed (Tls.Server.start fresh) hello.wireBytes).mapError toString)
    let reply ← requireOk ((Tls.Client.feed hello.state server.wireBytes).mapError toString)
    check (reply.state.connected && reply.state.alpnSelected == some "h2")
      "client did not finish the h2 handshake"
    match Tls.Server.feed server.state reply.wireBytes with
    | .ok accepted =>
        check (timestamp == expiry && accepted.state.connected && accepted.state.clientCertificateVerified)
          "expired client certificate was accepted or the valid certificate was never authenticated"
    | .error .badClientCertificate =>
        check (timestamp > expiry) "client certificate rejected while still valid"
    | .error error => throw (IO.userError s!"unexpected client authentication error {error}")

/-- The only initial share is X25519. Selecting X25519MLKEM768 therefore
requires a HelloRetryRequest and a second ClientHello. -/
private def testHybridRetry : IO Unit := do
  let config : Tls.Client.Config := {
    clientRandom := ← HaclStar.Random.bytes 32
    x25519Private := ← HaclStar.Random.sampleX25519Private
    mlkemSeed := some (← HaclStar.Random.sampleMLKEMSeed)
    initialKeyShareGroups := some #[.x25519]
    cipherSuites := #[.aes128GcmSha256]
    alpnProtocols := #["h2"]
    requireAlpn := true
  }
  let (address, task) ← listen
  let socket ← TCP.Socket.Client.mk
  Async.block (socket.connect address)
  let (client, _) ← Async.block (Http2.Tls.ClientSession.establishWithLeftover socket config 113)
  try
    let server ← Async.block (Async.ofAsyncTask task)
    try
      let state ← server.state.atomically get
      check (state.groupSelected == some .x25519mlkem768 && state.suite == .aes128GcmSha256)
        "retry did not negotiate X25519MLKEM768 with AES-128-GCM"
      check (← client.verifiedPeerChain?).isNone "unauthenticated chain marked verified"
      Async.block (client.sendAcknowledged "retry".toUTF8)
      check ((← Async.block server.recvApp) == some "retry".toUTF8)
        "post-retry application record did not decrypt"
      -- A half-close ends input without waiting for a TCP FIN or a reply.
      client.closeNotify
      check (← Async.block server.recvApp).isNone "close_notify did not end input"
      server.receiveEOF
    finally
      Async.block server.close
  finally
    Async.block client.close

private def testBootstrap (config : Http2.Client.TlsConfig) (sni : Option String) : IO Unit := do
  let (address, task) ← listen (mtls := config.identity.isSome)
  let bootstrap ← Http2.Client.bootstrapTls { address } config
  try
    let server ← Async.block (Async.ofAsyncTask task)
    try
      check ((← server.peerServerName) == sni) "unexpected SNI"
      check ((← server.alpnSelected) == some "h2") "missing h2 negotiation"
      let state ← server.state.atomically get
      check (state.groupSelected == some .x25519mlkem768 && state.suite == .aes128GcmSha256)
        "bootstrap did not negotiate the configured suite and hybrid group"
      check ((← bootstrap.session.verifiedPeerChain?).any (·.leaf.tbsCertificate.serialNumber == 1))
        "bootstrap did not authenticate the server inside the engine"
      let verified ← server.verifiedPeerChain?
      if config.identity.isSome then
        check (verified.any (·.leaf.tbsCertificate.serialNumber == 2))
          "server did not verify the requested client certificate"
      else
        check verified.isNone "anonymous client acquired a verified identity"
    finally
      Async.block server.close
  finally
    Async.block bootstrap.close

private def testTruncatedTransport : IO Unit := do
  let (address, task) ← listen
  let bootstrap ← Http2.Client.bootstrapTls { address } clientConfig
  try
    let server ← Async.block (Async.ofAsyncTask task)
    try
      -- Shut down the transport without emitting close_notify.
      bootstrap.session.abort
      Async.block bootstrap.session.socket.shutdown
      let error ← try
          discard <| Async.block server.recvApp
          pure "truncated transport returned cleanly"
        catch error => pure (toString error)
      check (error.contains (toString Tls.Server.Error.unexpectedEOF))
        s!"missing TLS truncation error ({error})"
      check (← server.state.atomically get).fatalClosed "truncated TLS session remained usable"
    finally
      Async.block server.close
  finally
    Async.block bootstrap.close

/-- Both endpoints must see the failure. A successful server handshake would
mean ClientFinished reached the server before verification. -/
private def testClientRejection (config : Http2.Client.TlsConfig) (message : String)
    (description : UInt8) : IO Unit := do
  let (address, task) ← listen config.identity.isSome
  let clientError ← try
      let bootstrap ← Http2.Client.bootstrapTls { address } config
      Async.block bootstrap.close
      pure "client succeeded"
    catch error => pure (toString error)
  let serverError ← try
      let session ← Async.block (Async.ofAsyncTask task)
      Async.block session.close
      pure "server succeeded"
    catch error => pure (toString error)
  check (clientError.contains message) s!"unexpected client rejection {clientError}"
  check (serverError.contains (toString (Tls.Server.Error.peerAlert 2 description)))
    s!"server did not receive the encrypted fatal alert ({serverError})"

/-- Act as a peer that requests client authentication without selecting ALPN.
Inspect the entire reply on the wire, including coalesced and partial records,
before the engine can discard evidence when processing a fatal alert. -/
private partial def inspectAlpnRejection (config : Tls.Server.Config) (socket : TCP.Socket.Client) :
    Async Unit := do
  let mut state := Tls.Server.start config
  while state.phase != .waitingClientFinished do
    let some chunk ← socket.recv? 97 | throw (IO.userError "missing ClientHello")
    let output ← requireOk ((Tls.Server.feed state chunk).mapError toString)
    unless output.wireBytes.isEmpty do socket.send output.wireBytes
    state := output.state
  let mut transcript := state.transcript
  let mut requested := false
  while !transcript.isEmpty do
    let (message, rest) ← requireOk (Tls.Handshake.decodeOne transcript)
    if message.msgType == Tls.Handshake.certificateRequestType then requested := true
    transcript := rest
  check (requested && state.alpnSelected.isNone) "peer did not request mTLS without ALPN"
  let some keys := state.readKeys? | throw (IO.userError "missing client handshake keys")
  let mut wire := state.decoder.buffered
  repeat
    let some chunk ← socket.recv? 13 | break
    wire := wire ++ chunk
  let (rest, records) ← requireOk ((Tls.Record.decodeBuffered wire #[]).mapError toString)
  check rest.isEmpty "truncated client response"
  let mut readKeys := keys
  let mut handshakeRecords := 0
  let mut alerts := 0
  for record in records do
    if record.contentType == .changeCipherSpec && record.fragment == ⟨#[1]⟩ then continue
    let (next, clear) ← requireOk ((Tls.Record.«open» readKeys record).mapError toString)
    readKeys := next
    match clear.contentType with
    | .handshake => handshakeRecords := handshakeRecords + 1
    | .alert =>
        check (clear.fragment == ⟨#[2, 120]⟩) "expected fatal no_application_protocol"
        alerts := alerts + 1
    | _ => throw (IO.userError "unexpected client content before ALPN negotiation")
  -- Certificate and CertificateVerify can share a record or span many.
  check (handshakeRecords == 0) "client sent Certificate or CertificateVerify without ALPN"
  check (alerts == 1) "missing or repeated encrypted fatal alert"

private def testMissingAlpn (mtls : Http2.Client.TlsConfig) : IO Unit := do
  for managed in [false, true] do
    let (address, task) ← acceptOne (inspectAlpnRejection (← serverConfig [] true))
    let clientError ← try
        if managed then
          -- The managed HTTP/2 client must enforce h2 even if the caller omitted the requirement.
          let connection ← Http2.Client.connectTls { address } { mtls with requireAlpn := false }
          Async.block (Http2.Client.close connection)
        else
          let bootstrap ← Http2.Client.bootstrapTls { address } mtls
          Async.block bootstrap.close
        pure "client succeeded"
      catch error => pure (toString error)
    Async.block (Async.ofAsyncTask task)
    check (clientError.contains "TLS no_application_protocol")
      s!"unexpected client ALPN rejection {clientError}"

/-- With no ALPN extension, the first server record must be the plaintext
alert. Even a ServerHello before the alert would start the mTLS flight. -/
private def testAbsentAlpn (address : Std.Net.SocketAddress) : IO Unit := do
  let hello ← IO.ofExcept (Tls.Client.start {
    clientRandom := ← HaclStar.Random.bytes 32
    x25519Private := ← HaclStar.Random.sampleX25519Private
    alpnProtocols := #[]
  })
  let alert ← IO.ofExcept (Tls.Record.encodePlaintext .alert ⟨#[2, 120]⟩)
  let socket ← TCP.Socket.Client.mk
  try
    Async.block (socket.connect address)
    Async.block (socket.send hello.wireBytes)
    let mut wire := ByteArray.empty
    while wire.size < alert.size do
      let some raw ← Async.block (socket.recv? 16384)
        | throw (IO.userError "missing no_application_protocol alert")
      wire := wire ++ raw
    check (wire == alert) "managed mTLS server did not reject absent ALPN before ServerHello"
  finally
    try Async.block socket.shutdown catch _ => pure ()

/-- A TCP read may contain only part of the encrypted alert. -/
private partial def expectCertificateRequired (session : Http2.Tls.ClientSession) : Async Unit := do
  let some raw ← session.socket.recv? 16384
    | throw (IO.userError "missing certificate_required alert")
  let output ← try session.feedInbound raw catch error =>
    check ((toString error).contains (toString (Tls.Client.Error.peerAlert 2 116)))
      s!"unexpected rejection of anonymous client ({error})"
    return
  match output with
  | some bytes =>
      check bytes.isEmpty "server sent application data to an anonymous client"
      expectCertificateRequired session
  | none => throw (IO.userError "unexpected close_notify instead of certificate_required")

private def testManagedMTLS (serverId clientId : Tls.Identity) (serverTrust clientTrust : String) :
    IO Unit := do
  let server ← Http2.Server.serveTlsApplications {} {
    identity? := some serverId
    -- This policy predates the certificates. The live listener must refresh it.
    clientAuth := some {
      trustStore := ← requireOk (TLS13.X509.Chain.TrustStore.decodePEM clientTrust)
      now := 0
    }
    alpnProtocols := ["http/1.1", "h2"]
    cipherSuites := [.aes256GcmSha384]
  } { address := Http2.Server.loopback 0 }
  try
    let config : Http2.Client.Config := { address := server.localAddress, scheme := "https" }
    let tlsConfig := { clientConfig with
      trustAnchorsPEM := some serverTrust
      alpnProtocols := #["http/1.1", "h2"]
      cipherSuites := #[.chacha20Poly1305Sha256, .aes256GcmSha384] }
    testAbsentAlpn server.localAddress
    -- Generic bootstrap preserves the HTTP/1.1-only offer. The listener
    -- must reject it during negotiation, before asking for client credentials.
    let error ← try
        let other ← Http2.Client.bootstrapTls config { tlsConfig with
          alpnProtocols := #["http/1.1"], identity := some clientId }
        Async.block other.close
        pure "accepted HTTP/1.1"
      catch error => pure (toString error)
    check (error.contains (toString (Tls.Client.Error.peerAlert 2 120)))
      s!"expected no_application_protocol from the managed listener ({error})"
    let connection ← Http2.Client.connectTls config { tlsConfig with identity := some clientId }
    try
      match ← Async.block connection.peerExtendedConnectEnabled with
      | .ok false => pure ()
      | _ => throw (IO.userError "authenticated client did not receive HTTP/2 SETTINGS")
    finally
      Async.block (Http2.Client.close connection)
    -- ClientFinished can be written before the server rejects an empty
    -- Certificate. Observe the server's authenticated response before judging.
    let bootstrap ← Http2.Client.bootstrapTls config tlsConfig
    try
      check ((← bootstrap.session.alpnSelected) == some "h2")
        "managed server selected HTTP/1.1 over HTTP/2"
      check ((← bootstrap.session.state.atomically get).suite == .aes256GcmSha384)
        "server ignored its configured cipher suites"
      Async.block (expectCertificateRequired bootstrap.session)
    finally
      Async.block bootstrap.close
  finally
    Http2.Server.shutdown server
    Http2.Server.wait server (some 3000)

/-- Disposable OpenSSL RSA-2048 fixture valid 2020–2120, with both serverAuth
and clientAuth EKUs. The private key below is public test data only. -/
private def testManagedRSA : IO Unit := do
  let pem := "
-----BEGIN CERTIFICATE-----
MIIDGTCCAgGgAwIBAgIBBDANBgkqhkiG9w0BAQsFADAYMRYwFAYDVQQDDA1sb29w
YmFjay10ZXN0MCAXDTIwMDEwMTAwMDAwMFoYDzIxMjAwMTAxMDAwMDAwWjAYMRYw
FAYDVQQDDA1sb29wYmFjay10ZXN0MIIBIjANBgkqhkiG9w0BAQEFAAOCAQ8AMIIB
CgKCAQEAqOQjMTXlzaduToZXXRNA1akTsycoOQJmDy48w4A0tG2da7ErHwnh1ACx
SGhgqWoJ326VsUHxo1TPRqtcQ8OP2XG9t1wabUsoubLBYxxmLmeodqIJq6kWf5ZY
9KNu5zkKitVdbfMhG/gZKjGaw/HKBzPuTVPuQhnuJ3lIC3t4+W6oD/tZdL9MR5LV
YZfOK/udN9e9QkDKClBetr5eZJE+DzuvHsYpXd31pBE4XKPVOynP19sabqDNCZfH
JnuimyAZ530jaXOp7r+equSlfvXjqripkgyyKnKH+IGA2r/S1kHJxn0gcmlylExw
/EZw1HPWFskq7HNXTBQA8lAqEEvxewIDAQABo2wwajAOBgNVHQ8BAf8EBAMCB4Aw
HQYDVR0lBBYwFAYIKwYBBQUHAwEGCCsGAQUFBwMCMBoGA1UdEQQTMBGCCWxvY2Fs
aG9zdIcEfwAAATAdBgNVHQ4EFgQUrd8nQVjSUVO8O6p+VAx/tidPO+kwDQYJKoZI
hvcNAQELBQADggEBAAlKs7LnQxieu+qnL0sGg+DTl3YJduqFQvcAxIpjP50GQm0J
DuIZX91Xm6zLJb6F9w61iBjKDxll1GRpjaImMuWt7yntZruJRVZMpzsnkUm0tAlT
RACQ3Z0z8Ewq01+PsfjNe37dABV83Snx1I3kwTsT1xfGfFFcSiQYEnNcuugkGr4S
YFNzGjnQ8UvuCcbBGdzOB4V6ZYAbgVy+MY1A/Pkpo399uKSkspihF+kXsyrnNTyz
DDOvHbapdLlu3roBIw+uP3XHjizsS4ab29K2n6UzzpzUzisrNH2ivB1LYjyUg7+K
PW0mtnQGVJlwbDhzsDne5IEXGFd07n0FWeAZnoM=
-----END CERTIFICATE-----
"
  let keyPEM := "
-----BEGIN PRIVATE KEY-----
MIIEvgIBADANBgkqhkiG9w0BAQEFAASCBKgwggSkAgEAAoIBAQCo5CMxNeXNp25O
hlddE0DVqROzJyg5AmYPLjzDgDS0bZ1rsSsfCeHUALFIaGCpagnfbpWxQfGjVM9G
q1xDw4/Zcb23XBptSyi5ssFjHGYuZ6h2ogmrqRZ/llj0o27nOQqK1V1t8yEb+Bkq
MZrD8coHM+5NU+5CGe4neUgLe3j5bqgP+1l0v0xHktVhl84r+503171CQMoKUF62
vl5kkT4PO68exild3fWkEThco9U7Kc/X2xpuoM0Jl8cme6KbIBnnfSNpc6nuv56q
5KV+9eOquKmSDLIqcof4gYDav9LWQcnGfSByaXKUTHD8RnDUc9YWySrsc1dMFADy
UCoQS/F7AgMBAAECggEAGvdSJylT5+Iz2pXYnSPV1keIvbIi2fdoFERtr0lpIOXf
nLJNEEejpxX1OHpx9JrZuLMPc53z1wBTmBUERk2TSkS+5efu0ESP3BaOiiSerAog
+9AjeyUkUnrO+UCfFIwnAsPOhx+qyaxzWClTbLXObBf+lJoyEJvTSroypqKwTiL6
Lc68zANtFU/KFI/eiTJjuwrcT7rT3HLhAUFpfXpFMx7PEr6tEBwJdem9pjA4uBh9
kZB0ewuaqqLCXPYNJwITsl3Uy6Bl2Recx54SJM2F2BSOairybFBgG8Txq2DYp24F
7LY5WnJrtxOYoHw1qLdt7uHGjcB9MeVTGi8aZKCoAQKBgQDnAwZXt2zkOEz8iK3Q
OwHShJOwmqk1GNQ2MTGV6FLcG5hPd3Mt77wv6fmMEVgXw1xDosL2XwdkDxuqzuzG
BlWzjsaF6YDh9beZl0AASHojjr8AsGAdPMvelYo7aeYHGbep5fpz1e57tFRnIdLf
Hg3go+FDFC/+mwx4GwMD3PZ+2wKBgQC7KOwiv6pB4GB6y8DQtEfDU2XssGunKa/j
60O2gaG+ANlWnM92wz4c+ECv0ZxnJfaCkSFjMULDP3DVG3ZYWOto+lbt541c4NMI
OiFGailJwhTmwoWFfBDUJccv52UMgznx0PJ6GXPEid6aMZ+musZ7Kn9CR0JLtzsU
/NNM3I5J4QKBgQCLym7KIbsJF3Cu2F6lxS9DHuroUY7XDKFN8dLZre6GN0Shwdy3
DX1JWUKjGdO+/X8VhqaHw9WLHQFXCUSKSEcQEvPbEQPmuHRTwwz9nt4aKkU2u4RN
7P5JQSCW92w1G8DiVMKL2gcoYGU6y2L5lQw8xa6IkuzAGz8eZuoaKloXRQKBgQCd
h/JJxT2POUa71Og0QqnslDPEJzJVf1cW5h0WbsIu5RQKPO66rdeIFsSLuEiG4YM9
nt6VWQ8yvCFCnlzcO+vZbmzgzfdEZ8/4qsT7ObwK4xsoqC4ujqCzkCC6B3AcOg/5
o7+UWfwBP3JoIsCYW7lYTgrTRJtek5ldLvjDRxlUwQKBgFGmx97i8RPm5XUSg8XT
BfmOYvTjVl/xMhHO+8WejhPm8tp1xlaoh7XPZzOiCutp0XE72qxRqnFAuoUDnKXy
FjlavqN7M+PaBg/rcjnIqX6IO2lI42xsR4/D7VKGEqn+suqNWvEjahzCllkI5zkV
egPx1s8iHs5tOpAflWELYNCB
-----END PRIVATE KEY-----
"
  let certs ← requireOk (TLS13.X509.PEM.decodeCertificates pem)
  let key ← requireOk (TLS13.X509.PrivateKey.decodePEM keyPEM)
  let .rsa material := key | throw (IO.userError "expected an RSA key")
  check (Tls.Signing.rsaBits material == 2048) "incorrect RSA fixture size"
  let server ← requireOk (Tls.Identity.createWithKey certs key.toSigningKey .serverAuth (← now))
  let client ← requireOk (Tls.Identity.createWithKey certs key.toSigningKey .clientAuth (← now))
  testManagedMTLS server client pem pem

/-- Legacy server fields and the explicit chain-only path remain usable.
The public test seed is 32 bytes of 0x2a. -/
private def testLegacyConfig : IO Unit := do
  let pem := "
-----BEGIN CERTIFICATE-----
MIIBYzCCARWgAwIBAgIBAzAFBgMrZXAwETEPMA0GA1UEAwwGbGVnYWN5MCAXDTIw
MDEwMTAwMDAwMFoYDzIxMjAwMTAxMDAwMDAwWjARMQ8wDQYDVQQDDAZsZWdhY3kw
KjAFBgMrZXADIQAZf2sj4WyFMsaryDj6zV6nib4MdrKSAzQDm/qLPTaNYaOBjzCB
jDAdBgNVHQ4EFgQU0iTndxWWFxljH93u8zgqdFPjzC0wHwYDVR0jBBgwFoAU0iTn
dxWWFxljH93u8zgqdFPjzC0wDwYDVR0TAQH/BAUwAwEB/zAOBgNVHQ8BAf8EBAMC
B4AwEwYDVR0lBAwwCgYIKwYBBQUHAwEwFAYDVR0RBA0wC4IJbG9jYWxob3N0MAUG
AytlcANBANJ6PE3GBw5oFtmuVUyeL5OI9Ypj9TrsulHljjBd9gqWCWwqXmqliHHc
+g25Rh8jegbmS3Pktbsevbv3FSbqqQU=
-----END CERTIFICATE-----
"
  let certs ← requireOk (TLS13.X509.PEM.decodeCertificates pem)
  let server ← Http2.Server.serveTlsApplications {} {
    certificateChain := certs
    signingKey := ⟨Array.replicate 32 42⟩
    alpnProtocols := ["h2"]
  } { address := Http2.Server.loopback 0 }
  try
    let config : Http2.Client.Config := { address := server.localAddress }
    let tlsConfig : Http2.Client.TlsConfig := {
      verifyHostname := false
      trustAnchorsPEM := some pem
    }
    let connection ← Http2.Client.connectTls config tlsConfig
    try
      check ((← Async.block connection.peerExtendedConnectEnabled).isOk)
        "legacy server did not deliver SETTINGS"
    finally
      Async.block (Http2.Client.close connection)
    let error ← try
        let other ← Http2.Client.bootstrapTls config { tlsConfig with trustAnchorsPEM := some serverPEM }
        Async.block other.close
        pure "untrusted peer accepted"
      catch error => pure (toString error)
    check (error.contains "TLS certificate chain") s!"chain-only policy failed ({error})"
  finally
    Http2.Server.shutdown server
    Http2.Server.wait server (some 3000)

def main : IO Unit := do
  testTrustAnchors
  testBootstrapDeadline
  testManagedHandshakeDeadline
  testHybridRetry
  testHttp1Adoption
  testH2Adoption
  testTruncatedTransport
  testBootstrap clientConfig none
  let mtls := { clientConfig with identity := some (← clientIdentity) }
  testBootstrap { mtls with serverName := some "localhost." } (some "localhost")
  testBootstrap { clientConfig with serverName := some "bad name", verificationName := some "localhost" } none
  testBootstrap { clientConfig with serverName := some "localhost..", verificationName := some "localhost" } none
  testClientRejection { clientConfig with serverName := some "127.0.0.2" }
    "server hostname verification failed" 42
  testClientRejection { clientConfig with trustAnchorsPEM := some clientPEM }
    "server trust verification failed" 42
  testClientRejection { mtls with verificationName := some "cn-only.test" }
    "server hostname verification failed" 42
  testMissingAlpn mtls
  testClientAuthTime
  testManagedMTLS (← serverIdentity) (← clientIdentity) serverPEM clientPEM
  testManagedRSA
  testLegacyConfig
  IO.println "HTTP/2 TLS handshake tests passed"
