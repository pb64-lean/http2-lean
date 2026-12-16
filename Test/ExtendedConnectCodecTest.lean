import Http2.ExtendedConnect

open Http2

def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

def requireOk (result : Except Error α) : IO α :=
  match result with
  | .ok value => pure value
  | .error error => throw (IO.userError error.message)

def expectError (result : Except Error α) (message : String) : IO Unit :=
  match result with
  | .error _ => pure ()
  | .ok _ => throw (IO.userError message)

def validRequest : ExtendedConnect.Request := {
  protocol := "websocket"
  scheme := "https"
  authority := "example.test"
  path := "/chat?room=blue"
  headers := Headers.singleton "origin" "https://origin.test"
}

def testOrdinaryConnectAuthority : IO Unit := do
  for authority in #["example.test:443", "127.0.0.1:80", "[2001:db8::1]:65535"] do
    expect (RequestTarget.validConnectAuthority authority)
      s!"valid ordinary CONNECT authority {authority} was rejected"
  for authority in #["example.test", "example.test:", ":443", "example.test:https",
      "example.test:0", "example.test:65536", "user@example.test:443",
      "[2001:db8::1]", "2001:db8::1", "example.test:80:443"] do
    expect (!RequestTarget.validConnectAuthority authority)
      s!"invalid ordinary CONNECT authority {authority} was accepted"

def testRequestRoundTrip : IO Unit := do
  expect (ExtendedConnect.validProtocolToken "websocket")
    "an ordinary protocol token was rejected"
  expect (ExtendedConnect.validProtocolToken "a!#$%&'*+-.^_`|~9")
    "valid token punctuation was rejected"
  expect (!ExtendedConnect.validProtocolToken "") "an empty protocol token was accepted"
  expect (!ExtendedConnect.validProtocolToken "web socket")
    "a protocol token containing SP was accepted"
  expect (!ExtendedConnect.validProtocolToken "wébsocket")
    "a non-ASCII protocol token was accepted"

  let encoded ← requireOk (ExtendedConnect.encodeRequest validRequest)
  expect (encoded.map (fun header => header.name) ==
      #[":method", ":protocol", ":scheme", ":authority", ":path", "origin"])
    "request fields were not emitted in canonical pseudo-header order"
  let decoded ← requireOk (ExtendedConnect.decodeRequest encoded)
  expect (decoded == validRequest) "extended CONNECT request did not round-trip"

  let matching := { validRequest with headers := Headers.singleton "host" "EXAMPLE.TEST:0443" }
  let encoded ← requireOk (ExtendedConnect.encodeRequest matching)
  expect ((← requireOk (ExtendedConnect.decodeRequest encoded)) == matching)
    "a Host field matching the normalized authority changed or was rejected"

  let generic : ExtendedConnect.Request := {
    validRequest with
    headers := Headers.empty
      |>.insert "x!trace" "left\tright"
      |>.insert "x-bin" "literal-not-base64"
      |>.insert "te" "Trailers"
  }
  let decoded ← requireOk (ExtendedConnect.decodeRequest
    (← requireOk (ExtendedConnect.encodeRequest generic)))
  expect (decoded == generic)
    "generic HTTP fields were treated as protocol-specific metadata"

def testRequestFailures : IO Unit := do
  let encoded ← requireOk (ExtendedConnect.encodeRequest validRequest)
  expectError (ExtendedConnect.decodeRequest (encoded.insert ":protocol" "duplicate"))
    "a duplicate :protocol was accepted"
  expectError (ExtendedConnect.decodeRequest
      ((encoded.filter (fun header => header.name != ":path"))))
    "a missing :path was accepted"
  expectError (ExtendedConnect.decodeRequest
      (encoded.push { name := ":unknown", value := "value" }))
    "an unknown request pseudo-header was accepted"
  expectError (ExtendedConnect.decodeRequest
      (encoded.push { name := "X-Upper", value := "bad" }))
    "an uppercase ordinary field name was accepted"
  expectError (ExtendedConnect.decodeRequest
      ((Headers.singleton "ordinary" "first").append encoded))
    "a pseudo-header after an ordinary field was accepted"
  expectError (ExtendedConnect.decodeRequest
      (encoded.insert "connection" "keep-alive"))
    "a connection-specific field was accepted"
  expectError (ExtendedConnect.decodeRequest (encoded.insert "te" "gzip"))
    "a TE value other than trailers was accepted"
  let te : Header := { name := "te", value := "trailers", valueOctets? := some "gzip".toUTF8 }
  expect (!te.validTE true && !te.validFieldValue)
    "request TE validation ignored the wire value"
  let consistent := { te with valueOctets? := some te.value.toUTF8 }
  discard <| requireOk (ExtendedConnect.decodeRequest (encoded.push consistent))
  expectError (ExtendedConnect.decodeRequest (encoded.push te))
    "TE with inconsistent wire octets was decoded"
  expectError (ExtendedConnect.encodeRequest { validRequest with headers := #[te] })
    "TE with inconsistent wire octets was encoded"
  let duplicate := (Headers.singleton "host" "example.test").insert "host" "example.test"
  expectError (ExtendedConnect.decodeRequest (encoded.append duplicate))
    "duplicate matching Host fields were decoded"
  expectError (ExtendedConnect.encodeRequest { validRequest with headers := duplicate })
    "duplicate matching Host fields were encoded"
  expectError (ExtendedConnect.decodeRequest (encoded.insert "host" "other.test"))
    "a decoded Host differing from :authority was accepted"
  expectError (ExtendedConnect.encodeRequest {
      validRequest with headers := Headers.singleton "host" "example.test:8443"
    }) "an outbound Host port differing from :authority was accepted"
  expectError (ExtendedConnect.encodeRequest {
      validRequest with headers := #[{
        name := "host", value := "example.test", valueOctets? := some "other.test".toUTF8
      }]
    }) "outbound Host octets differing from :authority were accepted"
  expectError (ExtendedConnect.decodeRequest (encoded.insert "x-value" "line\rbreak"))
    "a field value containing CR was accepted"

  expectError (ExtendedConnect.encodeRequest {
      validRequest with protocol := "web socket"
    }) "an invalid outbound :protocol was accepted"
  expectError (ExtendedConnect.encodeRequest {
      validRequest with authority := "example.test\ninvalid"
    }) "an invalid outbound :authority value was accepted"
  expectError (ExtendedConnect.encodeRequest {
      validRequest with path := " /leading-space"
    }) "leading whitespace in outbound :path was accepted"
  expectError (ExtendedConnect.encodeRequest {
      validRequest with scheme := "1https"
    }) "an invalid outbound URI scheme was accepted"
  expectError (ExtendedConnect.encodeRequest {
      validRequest with path := "/chat#fragment"
    }) "a fragment in outbound :path was accepted"
  expectError (ExtendedConnect.encodeRequest {
      validRequest with authority := "user@example.test"
    }) "userinfo in outbound https :authority was accepted"
  expectError (ExtendedConnect.encodeRequest {
      validRequest with headers := #[{ name := ":status", value := "200" }]
    }) "an application-supplied pseudo-header was accepted"

  let replacePseudo (name value : String) : Headers :=
    encoded.map fun header => if header.name == name then { header with value } else header
  expectError (ExtendedConnect.decodeRequest (replacePseudo ":scheme" "1https"))
    "an invalid decoded URI scheme was accepted"
  expectError (ExtendedConnect.decodeRequest (replacePseudo ":path" "/chat%2"))
    "an invalid decoded percent escape was accepted"
  expectError (ExtendedConnect.decodeRequest
      (replacePseudo ":authority" "user@example.test"))
    "decoded userinfo in https :authority was accepted"
  for (name, wireValue) in #[(":method", "GET"), (":protocol", "other"),
      (":scheme", "http"), (":authority", "other.test"), (":path", "/other")] do
    let fields := encoded.map fun header =>
      if header.name == name then { header with valueOctets? := some wireValue.toUTF8 }
      else header
    expectError (ExtendedConnect.decodeRequest fields)
      s!"{name} with inconsistent wire octets was decoded"
  let rawInvalidPath := encoded.map fun header =>
    if header.name == ":path" then {
      header with
      value := String.singleton (Char.ofNat 0xff)
      valueOctets? := some (ByteArray.mk #[0xff])
    } else header
  expectError (ExtendedConnect.decodeRequest rawInvalidPath)
    "non-UTF-8 request-target octets were accepted"
  let rawControl := encoded.push {
    name := "x-raw"
    value := String.ofList [Char.ofNat 0x80, '\n']
    valueOctets? := some (ByteArray.mk #[0x80, 0x0a])
  }
  expectError (ExtendedConnect.decodeRequest rawControl)
    "raw control octets were accepted as ordinary field content"
  let rawObs := encoded.push {
    name := "x-raw"
    value := String.ofList [Char.ofNat 0x80, Char.ofNat 0xff]
    valueOctets? := some (ByteArray.mk #[0x80, 0xff])
  }
  let decodedRaw ← requireOk (ExtendedConnect.decodeRequest rawObs)
  expect (Headers.getOctets? decodedRaw.headers "x-raw" ==
      some (ByteArray.mk #[0x80, 0xff]))
    "valid raw obs-text was not retained by the codec"

def testResponses : IO Unit := do
  let response : ExtendedConnect.Response := {
    status := 204
    headers := Headers.singleton "x-selected" "yes"
  }
  let encoded ← requireOk (ExtendedConnect.encodeResponse response)
  let decoded ← requireOk (ExtendedConnect.decodeResponse encoded)
  expect (decoded == response) "extended CONNECT response did not round-trip"
  expect (ExtendedConnect.isSuccess response) "status 204 was not successful"
  expect (!ExtendedConnect.isSuccess { status := 300 }) "status 300 was successful"

  let informational ← requireOk
    (ExtendedConnect.decodeResponse (Headers.singleton ":status" "103"))
  expect (informational.status == 103) "an informational response was not preserved"
  expectError (ExtendedConnect.encodeResponse { status := 199 })
    "an informational response was encoded as final"
  expectError (ExtendedConnect.encodeResponse { status := 600 })
    "status 600 was encoded"
  expectError (ExtendedConnect.encodeResponse {
      status := 200, headers := Headers.singleton "te" "trailers"
    }) "TE was encoded in an extended CONNECT response"
  expectError (ExtendedConnect.decodeResponse (encoded.insert "te" "trailers"))
    "TE was decoded in an extended CONNECT response"
  expectError (ExtendedConnect.decodeResponse (Headers.singleton ":status" "101"))
    "HTTP/2 status 101 was accepted"
  expectError (ExtendedConnect.decodeResponse (Headers.singleton ":status" "099"))
    "status 099 was accepted"
  expectError (ExtendedConnect.decodeResponse (Headers.singleton ":status" "600"))
    "status 600 was accepted"
  expectError (ExtendedConnect.decodeResponse #[{
    name := ":status", value := "200", valueOctets? := some "403".toUTF8
  }]) ":status 200 with wire value 403 was accepted"
  let duplicate := (Headers.singleton "host" "example.test").insert "host" "example.test"
  expectError (ExtendedConnect.decodeResponse (encoded.append duplicate))
    "duplicate Host fields were decoded in a response"
  expectError (ExtendedConnect.encodeResponse { response with headers := Headers.singleton "host" ":443" })
    "an invalid Host was encoded in a response"
  expectError (ExtendedConnect.decodeResponse
      ((Headers.singleton ":status" "200").insert ":status" "204"))
    "duplicate :status was accepted"
  expectError (ExtendedConnect.decodeResponse
      ((Headers.singleton "x-first" "yes").insert ":status" "200"))
    "a response pseudo-header after an ordinary field was accepted"
  expectError (ExtendedConnect.decodeResponse
      ((Headers.singleton ":status" "200").insert ":method" "CONNECT"))
    "a request pseudo-header was accepted in a response"

def main : IO Unit := do
  testOrdinaryConnectAuthority
  testRequestRoundTrip
  testRequestFailures
  testResponses
  IO.println "extended CONNECT codec tests passed"
