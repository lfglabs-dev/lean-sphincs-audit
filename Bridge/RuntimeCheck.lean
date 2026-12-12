import Lean
import Bridge.Statement

namespace Bridge.RuntimeCheck

open Lean

/-- Inspect types and bodies, including opaque bodies. This supplements the
    axiom audit; it is not a proof about Lean's compiler or the entire VM. -/
def checkRuntime (roots : List Name) : CoreM Unit := do
  let env ← getEnv
  let replacements := (Compiler.CSimp.ext.getState env).map
  let mut seen : NameSet := {}
  let mut pending := roots
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "Missing declaration {name}"
    for dep in info.getUsedConstantsAsSet do
      pending := dep :: pending
    let some idx := env.getModuleIdxFor? name | throwError "Unknown origin of {name}"
    let origin := env.header.moduleNames[idx.toNat]!
    if [`Init, `Lean, `Std].contains origin.getRoot then continue
    if isExtern env name || (Compiler.getImplementedBy? env name).isSome ||
        (replacements.find? name).isSome || (info matches .opaqueInfo _) then
      throwError "Opaque definition or runtime substitution: {name} in {origin}"

#eval checkRuntime [``Bridge.Statement.expectedVerdict, ``Bridge.Statement.decodeVerifyCalldata,
  ``Bridge.Statement.abiEncodeBool, ``Bridge.Statement.deployedValidJumps,
  ``Bridge.Artifact.deployedBytecode, ``ffi.KEC]

end Bridge.RuntimeCheck
