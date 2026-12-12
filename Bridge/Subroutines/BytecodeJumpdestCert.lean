import Bridge.Artifact.Bytecode
import Compiler.Proofs.YulGeneration.BytecodeTranslationValidation

/-!
# Deployed Bytecode `JUMPDEST` & `XReaches` Infrastructure (`Bridge.Subroutines.BytecodeJumpdestCert`)

Checks the runtime length and selected jump destinations with Verity's scanner.
Execution proofs use the EVM jump table directly, not a translation certificate.
-/

namespace Bridge.Subroutines

open Compiler.Proofs.YulGeneration.BytecodeTranslationValidation

/-- Deployed runtime bytecode of unmodified `LeanSphincs.sol` as `List UInt8`. -/
def deployedCodeList : List UInt8 :=
  Bridge.Artifact.deployedBytecode.data.toList

/-- Exact bytecode length (`11,582` bytes). -/
theorem deployedCodeList_length : deployedCodeList.length = 11582 := by
  unfold deployedCodeList
  rw [Array.length_toList]
  exact Bridge.Artifact.deployedBytecode_size

-- Verify the exact dispatcher & subroutine entry `JUMPDEST`s via `scanValidJumpdests`
-- (skipping all `PUSH1..PUSH32` immediate bytes using `EvmYul.EVM.nextPcAfterOp`).
#guard (scanValidJumpdests deployedCodeList).length == 83
#guard isValidJumpdestList deployedCodeList 0x0011 == true
#guard isValidJumpdestList deployedCodeList 0x0024 == true

end Bridge.Subroutines
