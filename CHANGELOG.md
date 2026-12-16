# Changelog

All notable changes to this project will be documented in this file. The
project remains pre-release; `0.1.0` does not promise API stability.

The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/).

## [Unreleased]

### Changed

- Bazel and Lake now build with Lean 4.35.0 and `tls13-lean` at `025ec49c`.
  Bazel uses the Nix toolchain supplied by `rules_lean`.

### Fixed

- CONNECT rejections release stream capacity and reset the stream if a response
  cannot be sent. Client tunnels retain unread DATA and terminal status without
  requiring a call to `wait`. Both endpoints support repeated `closeSend` calls
  and reads after stream pruning.
- Graceful TLS shutdown drains admitted writes before sending `close_notify`
  even when the writer queue is full.
- SETTINGS take effect in frame order across read boundaries. Clients queue
  the SETTINGS acknowledgement before opening an enabled CONNECT tunnel and
  accept a server's `ENABLE_PUSH=0`.
- A local reset during a fragmented field section preserves HPACK state and
  suppresses delivery. Skipped stream IDs take precedence over header size
  limits. Request authority, Host and response TE checks now reject invalid
  field combinations.

## [0.1.0] - 2026-08-28

### Added

- Initial Bazel module, public Lean import root, Lake editor model, continuous
  integration, dependency-mode smoke test, and project governance files.
- Separate runtime-support targets for callback-safe cancellation, bounded host
  resolution, TLS sessions, trust-anchor loading, and the audited POSIX extern
  boundary, without adding those dependencies to the wire-protocol core.
- Typed connection- and stream-scoped HTTP/2 errors, ordered field sections,
  frame codecs and incremental parsing, HPACK and Huffman coding, RFC 8441
  Extended CONNECT values, and a role-aware connection state machine with
  settings, continuation, lifecycle, and flow-control enforcement.
- Managed h2c and TLS client and server transports for Extended CONNECT,
  connection-wide compression synchronization across reset races, bounded
  graceful shutdown, keepalive supervision, and exact assurance policies for
  both the pure core and runtime boundary.
- State-derived initial SETTINGS and preface construction, so advertised wire
  values cannot drift from the settings enforced by the connection state.
- Automatic transport retirement when a peer closes or a background reader
  encounters a terminal protocol failure, with idempotent explicit close.
- A reproducible external HPACK smoke check using digest-pinned h2spec cases,
  explicitly scoped to RFC 7541 rather than the tool's broad RFC 7540 suite.
