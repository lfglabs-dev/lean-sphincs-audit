import Compiler.SolidityImport.Import
import Compiler.SolidityImport.Differential

/-!
# First-Class Verity `solidity_import` of Unmodified `LeanSphincs.sol`

Imports unmodified `vendor/lean-sphincs/evm/src/LeanSphincs.sol` directly via Verity's
`solidity_import` command (pinned `solc 0.8.33`, `viaIR := true`, `optimizerRuns := some 1000000`,
`evmVersion := "cancun"`):
- Zero `trustedImporterShortcuts` (`shortcuts = []`).
- Full kernel-verified `Denote` coverage (`imported.covered` & `denoteCovered = true`).
- Outlined internal Yul helpers (`isInternal := true`) for `fors`, `chain`, `wots`, `path5`, `path18`.
-/

namespace Bridge.Model

open Compiler.CompilationModel Compiler.CompilationModel.SolidityImport

solidity_import leanSphincsImported from "vendor/lean-sphincs/evm/src"
  entry "LeanSphincs.sol"
  using {
    solc := "0.8.33+commit.64118f21",
    evmVersion := "cancun",
    viaIR := true,
    optimizerRuns := some 1000000,
    bytecodeHash := "ipfs"
  }
  contract LeanSphincs
  function verify(bytes32, bytes32, bytes32, bytes32, bytes)

/-- The imported Verity `CompilationModel` for unmodified `LeanSphincs.sol`. -/
def model : CompilationModel := leanSphincsImported.model

set_option maxRecDepth 8192 in
/-- Kernel-verified `executableStmtListCovered` proof for every function in `model`. -/
theorem model_covered : model.functions.all (fun f => executableStmtListCovered f.body) = true :=
  by decide

theorem import_covered : modelImportCovered model = true :=
  leanSphincsImported.covered

-- Verify zero trusted shortcuts, 100% Denote coverage, and outlined Yul helpers.
#guard leanSphincsImported.report.functions.all (·.denoteCovered)
#guard leanSphincsImported.report.functions.all (fun f => f.shortcuts.isEmpty)
#guard model.functions.any (fun f => f.isInternal && f.name == "__yul_verify_fors")
#guard model.functions.any (fun f => f.isInternal && f.name == "__yul_verify_chain")
#guard model.functions.any (fun f => f.isInternal && f.name == "__yul_verify_wots")
#guard model.functions.any (fun f => f.isInternal && f.name == "__yul_verify_path5")
#guard model.functions.any (fun f => f.isInternal && f.name == "__yul_verify_path18")

end Bridge.Model
