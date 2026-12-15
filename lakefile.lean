import Lake
open Lake DSL

/-!
# Editor project model

Bazel owns release builds and tests. This Lake package supplies the source
model used by editors and `lake serve`.
-/

package «http2-lean» where
  version := v!"0.1.0"
  description := "HTTP/2 protocol foundations for Lean 4"
  keywords := #["http2", "hpack", "networking", "protocol"]
  leanOptions := #[⟨`experimental.module, true⟩]

require «tls13-lean» from git
  "https://github.com/pb64-lean/tls13-lean.git" @
  "54dc3e80ea8b26ccafc7cfdb2f4f293f95299c55"

@[default_target]
lean_lib «Http2» where
  srcDir := "lean"
  roots := #[`Http2, `Http2.Runtime]
