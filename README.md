# http2-lean

[![CI](https://github.com/pb64-lean/http2-lean/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/pb64-lean/http2-lean/actions/workflows/ci.yml) [![Assurance](https://github.com/pb64-lean/http2-lean/actions/workflows/assurance.yml/badge.svg?branch=main)](https://github.com/pb64-lean/http2-lean/actions/workflows/assurance.yml) [![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

HTTP/2 protocol foundations for Lean 4.

The project is in pre-release development. Version `0.1.0` is a development
coordinate, not a compatibility promise, and public APIs may change before the
first stable release.

## Intended scope

The library provides application-independent HTTP/2 machinery:

- bounded incremental frame encoding and decoding;
- HPACK encoding, decoding, and dynamic-table management;
- settings, stream lifecycle, connection state, and error handling;
- connection- and stream-level flow control;
- header-block continuation and validation;
- Extended CONNECT support;
- transport-neutral state machines with explicit effectful adapters;
- managed h2c and TLS client connections for Extended CONNECT; and
- managed h2c and TLS listeners with graceful GOAWAY-based shutdown.

Application protocols and their message formats, metadata policies, status
models, dispatch rules, and service runtimes are outside this library's scope.
HTTP/1.1 remains a separate protocol concern.

Optional runtime-support targets provide callback-safe cancellation, bounded
DNS lookup, canonical numeric destinations, socket-driven TLS sessions, system
trust-anchor loading, and the narrow POSIX descriptor boundary required by
trust loading. These adapters are not imported by the wire-protocol core.

The conformance targets are RFC 9113 for HTTP/2, RFC 7541 for HPACK, and the
HTTP/2 protocol extension defined by RFC 8441. Server push is deliberately
disabled; an endpoint advertises that policy and rejects an unexpected push
promise as a connection protocol error.

## Build

Bazel is the authoritative build and test system:

```console
bazel build //...
bazel test //...
```

An optional Docker-backed interoperability smoke exercises the RFC 7541 HPACK
boundary against a digest-pinned external tool. Its intentionally narrow scope
and invocation are documented in [Conformance/README.md](Conformance/README.md).

The standalone dependency-mode check runs separately:

```console
cd integration/downstream
bazel test //... --lockfile_mode=error
```

Lake supplies an editor project model and a compatibility build:

```console
lake build
```

## Library layers

The protocol core is exposed as `@http2_lean//:http2_core`. It contains no
socket, TLS, DNS, or host-filesystem dependency. `@http2_lean//:http2_client`
and `@http2_lean//:http2_server` add managed transports. The `:http2` facade
exports all three layers, while `:runtime` provides the optional environment
adapters.

Client and server transports require the HTTP/2 connection preface and initial
SETTINGS exchange. The cleartext entry points use prior-knowledge h2c; they do
not implement an HTTP/1.1 Upgrade path. TLS entry points require ALPN `h2`.
Connections retain their reader and writer owners until explicit close or
server shutdown, and tunnel operations surface typed connection-, stream-, and
local-input failures.

A completed or canceled client tunnel releases its connection entry immediately.
Calling `wait` is optional. The handle keeps its outcome and any unread DATA,
so `recv?` delivers buffered bytes before EOF or a reset. Repeated `closeSend`
calls share one END_STREAM on both endpoints.

## Bazel module

Consumers declare:

```starlark
bazel_dep(
    name = "http2-lean",
    version = "0.1.0",
    repo_name = "http2_lean",
)
archive_override(
    module_name = "http2-lean",
    integrity = "sha256-rVteydmJ4HoqzdoL+9VEJMXCfJ07r++od1ftyBsnypI=",
    strip_prefix = "http2-lean-0.1.0",
    urls = [
        "https://github.com/pb64-lean/http2-lean/archive/refs/tags/v0.1.0.tar.gz",
    ],
)
```

The integrity value fixes the exact release contents even if a tag reference
is changed upstream. Until all transitive modules are available through a
Bazel registry, a root module must likewise provide immutable resolution for
the dependencies declared in `MODULE.bazel`.

The public Lean import root is `Http2`. Optional application-independent
adapters are imported through `Http2.Runtime`; their individual targets remain
available when a consumer needs a smaller dependency closure.

## Security

### TLS 1.3

The cooperative sessions use the sans-I/O engines from
[`tls13-lean` at `025ec49c`](https://github.com/pb64-lean/tls13-lean/tree/025ec49c68e3a6ef5f1745d3e3e52258b44a54c7).
Client and server `TlsConfig.cipherSuites` enable AES-128-GCM,
AES-256-GCM and ChaCha20-Poly1305 by default. The client sends initial
X25519MLKEM768, X25519 and P-256 key shares and can answer a HelloRetryRequest.
Both endpoints sample fresh handshake secrets from the OS.

The default client verifies the certificate chain and a DNS or IP
subjectAltName before sending its Finished or any client credentials. A
common name alone is insufficient. `verificationName` overrides `serverName`
for verification. SNI uses only a valid DNS name with one optional trailing
dot removed. IP literals never appear in SNI. HTTP/2 connections require
`h2` before client authentication. For a generic `bootstrapTlsAsync` call,
set `requireAlpn := true` to require selection from the offered protocols.

Servers can keep using `certificateChain` and an Ed25519 `signingKey`, or
supply `identity?` to use a validated Ed25519, ECDSA or RSA-PSS identity.
`clientAuth` enables optional or required client certificates. The managed
listener rejects missing or incompatible ALPN with alert 120 before sending
ServerHello or requesting a client certificate. Its `handshakeTimeoutMs`
defaults to 10,000 ms and starts before sampling `clientAuth.now` for the
accepted connection. Both sessions expose
`verifiedPeerChain?` after the peer's Finished authenticates the handshake.
Callers constructing the upstream `Tls.Server.Config` directly should wrap
an Ed25519 seed as `.ed25519 seed`.

TLS handshakes, `sendAcknowledged` and `recvApp` take an optional absolute
`deadlineMs` in the units of `IO.monoMsNow`. Reuse one deadline across
operations to share a time budget. Both sessions' `recvApp` calls also
wake on record-writer failure, including a failed KeyUpdate response.

When HTTP/1.1 is selected or offered as a fallback without ALPN,
`bootstrapTlsAsync` rejects unsolicited responses and early closure.
`ClientSession.ensureNoUnsolicitedApplicationData` polls for already-readable
TCP data at each record boundary and finishes partial records under the
supplied deadline. It allows control records such as NewSessionTicket.
Bootstrap gives this check 10 seconds when the caller omits the deadline.
HTTP/2 adoption retains eager SETTINGS and rejects a peer already known to
have closed.

Application writes rotate keys at the engine's soft limit, including between
records of a single write. A peer fatal alert discards queued writes and
suppresses replies. On a local fatal error, the writer discards any unsent
queued records and skips the alert because those records already consumed
sequence numbers. With an empty queue, the writer attempts to send any
committed reply from the failing read, then the fatal alert. Both share
one queue reservation and remain subject to the writer limits. An owner
calling `abort` still wakes application senders immediately. A pending local
alert gets up to 200 ms to drain in `close` or `retireOwned`.

`close_notify` ends only the peer's write direction. Direct socket readers
should check `peerClosed` after consuming plaintext and call `receiveEOF` on
TCP EOF to detect truncation. Both sessions' `recvApp` handle these checks.

### Bounded writers and native retirement

`Client.Config.writerLimits`, `Server.Config.writerLimits`, and the direct TLS
session constructors accept positive byte/item limits (defaults: 8MiB/1024).
Reservations include the send currently in flight, not only buffered FIFO
entries. Producers never wait for capacity under a protocol/TLS mutex. Capacity
exhaustion after protocol state has advanced poisons the connection. If queue
admission fails after sealing, TLS terminates the session and clears the
traffic keys. TLS rejects an oversized application write before sealing and
charges exact ciphertext bytes, including record overhead. An oversized
write or an acknowledgement timeout also terminates the connection. Send
large application bodies in small acknowledged chunks.

Writer failure or forced abort discards queued buffers and wakes every caller waiting
for acknowledgement, including the caller whose write is in flight. A successful
acknowledgement means the socket write completed. Graceful shutdown stops
admission before draining. Each TLS writer reserves a separate slot for one
`close_notify` record and sends it after all admitted writes. `writerStats`
reports current and peak charges and rejections for the regular queue, excluding
that slot. After forced retirement, a charge can remain for an in-flight native
send whose completion cannot be confirmed.

The pinned `Std.Async.TCP`/libuv API has no full cancel-send operation. The
200ms retirement windows bound Lean cleanup waits and cancel retained Lean
tasks, but cannot promise that an already-issued native send has stopped or its
buffer has been released. Socket shutdown is also bounded best effort. No
hard real-time cancellation or complete native-ownership proof is claimed.
Tests cover actual non-reading TCP peers, in-flight charging, byte/item
overflow, close, injected writer failures, and exact ACK settlement.

Validate the pinned dependency graph with
`bazel test //... --lockfile_mode=error --jobs=4`.
For an editor/source check, use `lake build`. To work against local sibling
sources, use `lake --packages=lake-workspace.json build`.

Remote peers and all received bytes are untrusted. Parsers and state machines
must reject invalid input with typed failures, enforce configured bounds, and
avoid silently weakening protocol requirements. The precise trusted boundary
and supported-version policy are documented in [SECURITY.md](SECURITY.md).

Please report suspected vulnerabilities privately rather than opening a public
issue.

## License

Licensed under the [Apache License 2.0](LICENSE).
