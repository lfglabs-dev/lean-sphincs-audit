import Bridge.Statement
import Bridge.Subroutines.PureBytecodeFrame

/-!
# ABI Dispatcher Specification & Soundness (`Bridge.Subroutines.AbiDispatcher`)

Connects `Bridge.Statement.decodeVerifyCalldata` to the exact EVM bytecode dispatcher of
unmodified `LeanSphincs.sol` (`0x0000..0x00a9`):
- `0x0000..0x0010`: `mstore(0x40, 0x80)`; `calldatasize < 4` -> `REVERT(0, 0)`; else `JUMPI 0x0011`.
- `0x0011..0x0023`: `shr(0xe0, calldataload(0)) == 0xf2fd7e98` -> `JUMPI 0x0024`; else `REVERT(0, 0)`.
- `0x0024..0x0029`: `callvalue != 0` -> `JUMPI 0x00a6` (`REVERT(0, 0)`).
- `0x002a..0x00a5`: ABI head (`calldatasize >= 164`), `relOffset <= 2^64 - 1`, `sigLen <= 2^64 - 1`,
  and `4 + relOffset + 32 + sigLen <= calldatasize` -> `JUMP 0x28db` (`fun_verify`); else `JUMPI 0x00a6`.
- `0x00a6..0x00a9`: shared `JUMPDEST; PUSH0; DUP1; REVERT` sink.
-/

namespace Bridge.Subroutines.AbiDispatcher

open Bridge.Statement Bridge.Subroutines
open Compiler.Proofs.YulGeneration.BytecodeTranslationValidation

/-- Certified ABI dispatcher entry & sink PCs in `Bridge.Subroutines.deployedCodeList`. -/
def pcSelectorCheck : Nat := 0x0011
def pcPayableCheck : Nat := 0x0024
def pcRevertSink : Nat := 0x00a6
def pcFunVerify : Nat := 0x28db

-- Verify all four dispatcher control-flow targets are certified `JUMPDEST`s in `deployedCodeList`.
#guard isValidJumpdestList deployedCodeList pcSelectorCheck == true
#guard isValidJumpdestList deployedCodeList pcPayableCheck == true
#guard isValidJumpdestList deployedCodeList pcRevertSink == true
#guard isValidJumpdestList deployedCodeList pcFunVerify == true

/-- Necessary and sufficient calldata validity conditions matching `0x0000..0x00a5`. -/
def validAbiCalldata (calldata : ByteArray) : Prop :=
  4 ≤ calldata.size ∧
  readBeNat calldata 0 4 = verifySelector ∧
  4 + 160 ≤ calldata.size ∧
  readBeNat calldata 132 32 ≤ 0xffffffffffffffff ∧
  4 + readBeNat calldata 132 32 + 32 ≤ calldata.size ∧
  readBeNat calldata (4 + readBeNat calldata 132 32) 32 ≤ 0xffffffffffffffff ∧
  4 + readBeNat calldata 132 32 + 32 + readBeNat calldata (4 + readBeNat calldata 132 32) 32 ≤ calldata.size

/-- `decodeVerifyCalldata calldata` succeeds iff `validAbiCalldata calldata` holds. -/
theorem decodeVerifyCalldata_isSome_iff (calldata : ByteArray) :
    (decodeVerifyCalldata calldata).isSome ↔ validAbiCalldata calldata := by
  unfold decodeVerifyCalldata validAbiCalldata
  by_cases h1 : calldata.size < 4
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : readBeNat calldata 0 4 = verifySelector
    · have h2b : (readBeNat calldata 0 4 != verifySelector) = false := by simp [h2]
      simp only [h2b, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : calldata.size < 4 + 160
      · simp [h3]
      · simp only [h3, ↓reduceIte]
        set relOffset := readBeNat calldata 132 32
        by_cases h4 : relOffset > 0xffffffffffffffff
        · simp [h4]
        · simp only [h4, ↓reduceIte]
          by_cases h5 : calldata.size < 4 + relOffset + 32
          · simp [h5]
          · simp only [h5, ↓reduceIte]
            set sigLen := readBeNat calldata (4 + relOffset) 32
            by_cases h6 : sigLen > 0xffffffffffffffff
            · simp [h6]
            · simp only [h6, ↓reduceIte]
              by_cases h7 : calldata.size < 4 + relOffset + 32 + sigLen
              · simp [h7]
              · simp only [h7, ↓reduceIte, Option.isSome_some, true_iff]
                refine ⟨by omega, h2, by omega, by omega, by omega, by omega, by omega⟩
    · have h2b : (readBeNat calldata 0 4 != verifySelector) = true := by simp [h2]
      simp [h2b, h2]

/-- Short calldata (`< 4` bytes) always fails `decodeVerifyCalldata` (`none`). -/
theorem decodeVerifyCalldata_short (calldata : ByteArray) (h : calldata.size < 4) :
    decodeVerifyCalldata calldata = none := by
  unfold decodeVerifyCalldata
  simp [h]

/-- Wrong selector always fails `decodeVerifyCalldata` (`none`). -/
theorem decodeVerifyCalldata_bad_selector (calldata : ByteArray)
    (h : readBeNat calldata 0 4 ≠ verifySelector) :
    decodeVerifyCalldata calldata = none := by
  unfold decodeVerifyCalldata
  by_cases h1 : calldata.size < 4
  · simp [h1]
  · have hb : (readBeNat calldata 0 4 != verifySelector) = true := by simp [h]
    simp [h1, hb]

end Bridge.Subroutines.AbiDispatcher
