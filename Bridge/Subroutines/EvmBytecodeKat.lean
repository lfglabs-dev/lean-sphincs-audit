import Bridge.Artifact.Bytecode
import Bridge.Model.DifferentialKat
import Bridge.Subroutines.BytecodeJumpdestCert
import Bridge.Statement
import EvmYul.EVM.Semantics

/-!
# End-to-End Differential `EvmYul.EVM.X` Bytecode KAT Validation (`Bridge.Subroutines.EvmBytecodeKat`)

Executes the exact 11,582-byte deployed runtime bytecode of unmodified `LeanSphincs.sol`
(`Bridge.Artifact.deployedBytecode`) directly on `EvmYul.EVM.X` (using the 100% pure Lean
25-lane `Keccak-f[1600]` sponge with zero FFI) on:
1. Official 5,646-byte valid SPHINCS KAT -> `success`, 32-byte ABI `true`, `gasUsed ≤ 84,000`.
2. Bit-flipped 5,646-byte signature -> `success`, 32-byte ABI `false`, `gasUsed ≤ 102,500`.
3. Wrong-length (`5,645` B) signature -> `success`, 32-byte ABI `false`, `gasUsed ≤ 102,500`.
4. Non-canonical `P` (low bit set) -> `success`, 32-byte ABI `false`, `gasUsed ≤ 102,500`.
5. Nonzero `weiValue = 1` -> `revert` with empty output (`0` bytes).
6. Short 3-byte calldata -> `revert` with empty output (`0` bytes).
7. Wrong 4-byte selector -> `revert` with empty output (`0` bytes).
-/

namespace Bridge.Subroutines.EvmBytecodeKat

open EvmYul EvmYul.EVM
open Bridge.Statement Bridge.Subroutines
open Compiler.Proofs.YulGeneration.BytecodeTranslationValidation

#guard deployedValidJumps == ((scanValidJumpdests deployedCodeList).reverse.map UInt256.ofNat).toArray
#guard deployedValidJumps == EvmYul.EVM.D_J Bridge.Artifact.deployedBytecode ⟨0⟩
#guard cancunGasCeiling == 102500 && cancunGasCeilingValid == 84000

/-- Encode a 256-bit `Nat` as 32 big-endian bytes. -/
def wordToBytes32 (w : Nat) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat ((w / 2 ^ (8 * (31 - i))) % 256)

/-- ABI-encode raw calldata for `LeanSphincs.verify(bytes32,bytes32,bytes32,bytes32,bytes)`. -/
def buildVerifyCalldata (P root m0 m1 : Nat) (sig : List UInt8) : ByteArray :=
  let sel : List UInt8 := [0xf2, 0xfd, 0x7e, 0x98]
  let head := sel ++ wordToBytes32 P ++ wordToBytes32 root ++ wordToBytes32 m0 ++
    wordToBytes32 m1 ++ wordToBytes32 160
  let tail := wordToBytes32 sig.length ++ sig
  ⟨(head ++ tail).toArray⟩

/-- Initial `EvmYul.EVM.State` for executing `Bridge.Artifact.deployedBytecode` on `(calldata, weiValue, gas)`. -/
def mkInitialEvmState (calldata : ByteArray) (weiValue : UInt256 := 0)
    (gas : UInt256 := UInt256.ofNat cancunGasCeiling) : EVM.State :=
  let baseSt : EVM.State := default
  let execEnv : ExecutionEnv .EVM :=
    { baseSt.executionEnv with
      code := Bridge.Artifact.deployedBytecode
      calldata := calldata
      weiValue := weiValue }
  { baseSt with
    executionEnv := execEnv
    gasAvailable := gas }

/-- Run `EvmYul.EVM.X` on `Bridge.Artifact.deployedBytecode` and summarize `(isSuccess, output, gasUsed)`. -/
def execDeployed (calldata : ByteArray) (weiValue : UInt256 := 0)
    (gas : UInt256 := UInt256.ofNat cancunGasCeiling) : Option (Bool × List UInt8 × Nat) :=
  match X 200000 deployedValidJumps (mkInitialEvmState calldata weiValue gas) with
  | .ok (.success s out) =>
    if s.gasAvailable.toNat > gas.toNat then none
    else some (true, out.toList, gas.toNat - s.gasAvailable.toNat)
  | .ok (.revert g out) =>
    if g.toNat > gas.toNat then none
    else some (false, out.toList, gas.toNat - g.toNat)
  | .error _ => none

private def katP : Nat := Bridge.Model.DifferentialKat.bytesToLeftAlignedWord (Tests.Spec.publicKey.take 18)
private def katRoot : Nat := Bridge.Model.DifferentialKat.bytesToLeftAlignedWord (Tests.Spec.publicKey.drop 18)
private def katM0 : Nat := Bridge.Model.DifferentialKat.bytesToLeftAlignedWord (Tests.Spec.message.take 32)
private def katM1 : Nat := Bridge.Model.DifferentialKat.bytesToLeftAlignedWord (Tests.Spec.message.drop 32)
private def katSig : List UInt8 := Tests.Spec.signature

#guard
  match execDeployed (buildVerifyCalldata katP katRoot katM0 katM1 katSig) with
  | some (true, out, gasUsed) => out == (abiEncodeBool true).toList && gasUsed ≤ cancunGasCeilingValid
  | _ => false

#guard
  let badSig := katSig.set 0 ((katSig.getD 0 0) ^^^ 1)
  match execDeployed (buildVerifyCalldata katP katRoot katM0 katM1 badSig) with
  | some (true, out, gasUsed) => out == (abiEncodeBool false).toList && gasUsed ≤ cancunGasCeiling
  | _ => false

#guard
  match execDeployed (buildVerifyCalldata katP katRoot katM0 katM1 (katSig.take 5645)) with
  | some (true, out, gasUsed) => out == (abiEncodeBool false).toList && gasUsed ≤ cancunGasCeiling
  | _ => false

#guard
  match execDeployed (buildVerifyCalldata (katP + 1) katRoot katM0 katM1 katSig) with
  | some (true, out, gasUsed) => out == (abiEncodeBool false).toList && gasUsed ≤ cancunGasCeiling
  | _ => false

-- 5. Nonzero `weiValue` -> `revert` with empty output (`0` bytes).
#guard
  match execDeployed (buildVerifyCalldata katP katRoot katM0 katM1 katSig) (weiValue := 1) with
  | some (false, [], _) => true
  | _ => false

-- 6. Short 3-byte calldata -> `revert` with empty output (`0` bytes).
#guard
  match execDeployed ⟨#[0xf2, 0xfd, 0x7e]⟩ with
  | some (false, [], _) => true
  | _ => false

-- 7. Wrong 4-byte selector -> `revert` with empty output (`0` bytes).
#guard
  match execDeployed ⟨#[0xde, 0xad, 0xbe, 0xef]⟩ with
  | some (false, [], _) => true
  | _ => false

end Bridge.Subroutines.EvmBytecodeKat
