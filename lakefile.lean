import Lake
open Lake DSL

package «lean-sphincs-verity-bridge» where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require evmyul from "vendor/evmyul"
require verity from "vendor/verity"
require leansphincs from "vendor/lean-sphincs/formal"

@[default_target]
lean_lib «Bridge» where
  globs := #[.one `Bridge, .submodules `Bridge]
