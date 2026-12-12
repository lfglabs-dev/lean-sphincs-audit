import Bridge.Model.ImportedLeanSphincs
import Tests.Spec

/-!
# End-to-End Differential KAT Validation: `Bridge.Model.model` (`Denote`) vs `leanSphincs.Spec.verify`

Executes the exact Verity `CompilationModel` imported from unmodified `LeanSphincs.sol`
(including all 5 outlined `isInternal := true` Yul helpers: `fors`, `chain`, `wots`,
`path5`, `path18`) under `Compiler.CompilationModel.Denote.denoteFunction` on the official
5,646-byte SPHINCS KAT from `Tests.Spec` (plus tampered, wrong-length, and non-canonical
negative cases), and checks exact agreement with `leanSphincs.Spec.verify`.
-/

namespace Bridge.Model.DifferentialKat

open Compiler.CompilationModel Compiler.CompilationModel.Denote
open Compiler.CompilationModel.SolidityImport

/-- Pack `bytes` (up to 32 bytes) left-aligned big-endian into a 256-bit `Nat` word. -/
def bytesToLeftAlignedWord (bs : List UInt8) : Nat :=
  (List.range 32).foldl (fun acc i => acc * 256 + (bs.getD i 0).toNat) 0

/-- Split arbitrary bytes into right-zero-padded 32-byte big-endian ABI words. -/
def bytesToPaddedWords (bs : List UInt8) : List Nat :=
  let count := (bs.length + 31) / 32
  (List.range count).map fun i =>
    bytesToLeftAlignedWord ((bs.drop (32 * i)).take 32)

/-- ABI-encode `(P, root, m0, m1, sig)` argument words for `verify(bytes32,bytes32,bytes32,bytes32,bytes)`. -/
def encodeVerifyArgs (PWord rootWord m0Word m1Word : Nat) (sig : List UInt8) : List Nat :=
  [PWord, rootWord, m0Word, m1Word, 160, sig.length] ++ bytesToPaddedWords sig

/-- Selector of `verify(bytes32,bytes32,bytes32,bytes32,bytes)` (`0xf2fd7e98`). -/
def verifySelector : Nat := 0xf2fd7e98

/-- Run the imported Verity `LeanSphincs.verify` model under `Denote.denoteFunction`. -/
def runImportedVerify (PWord rootWord m0Word m1Word : Nat) (sig : List UInt8) : Option DenoteResult :=
  match Bridge.Model.model.functions.find? (fun f => !f.isInternal && f.name == "verify") with
  | none => none
  | some fn =>
      let tx : DenoteTransaction :=
        { sender := 0x1001
          thisAddress := 0x2002
          functionSelector := verifySelector
          args := encodeVerifyArgs PWord rootWord m0Word m1Word sig }
      some (denoteFunction Differential.oracle Bridge.Model.model fn tx Verity.defaultState)

/-- 32-byte ABI encoding of `true` (`0x00..01`). -/
def abiTrueBytes : List UInt8 := List.replicate 31 0 ++ [1]

/-- 32-byte ABI encoding of `false` (`0x00..00`). -/
def abiFalseBytes : List UInt8 := List.replicate 32 0

private def katP : Nat := bytesToLeftAlignedWord (Tests.Spec.publicKey.take 18)
private def katRoot : Nat := bytesToLeftAlignedWord (Tests.Spec.publicKey.drop 18)
private def katM0 : Nat := bytesToLeftAlignedWord (Tests.Spec.message.take 32)
private def katM1 : Nat := bytesToLeftAlignedWord (Tests.Spec.message.drop 32)
private def katSig : List UInt8 := Tests.Spec.signature

-- 1. Valid 5,646-byte KAT: both `leanSphincs.Spec.verify` and imported `LeanSphincs.sol` return `true`!
#guard Tests.Spec.run (leanSphincs.Spec.verify Tests.Spec.publicKey Tests.Spec.message katSig) == true
#guard
  match runImportedVerify katP katRoot katM0 katM1 katSig with
  | some res => res.success && res.returnWords == [1]
  | none => false

-- 2. Tampered signature (flip 1 bit in byte 0): both return `false`!
private def tamperedSig : List UInt8 :=
  match katSig with
  | b :: rest => (b ^^^ 1) :: rest
  | [] => []

#guard Tests.Spec.run (leanSphincs.Spec.verify Tests.Spec.publicKey Tests.Spec.message tamperedSig) == false
#guard
  match runImportedVerify katP katRoot katM0 katM1 tamperedSig with
  | some res => res.success && res.returnWords == [0]
  | none => false

-- 3. Wrong-length signature (`5645` bytes): both return `false`!
#guard Tests.Spec.run (leanSphincs.Spec.verify Tests.Spec.publicKey Tests.Spec.message (katSig.drop 1)) == false
#guard
  match runImportedVerify katP katRoot katM0 katM1 (katSig.drop 1) with
  | some res => res.success && res.returnWords == [0]
  | none => false

-- 4. Non-canonical `P` (low bit set in trailing zero bytes): imported `LeanSphincs.sol` returns `false`!
#guard
  match runImportedVerify (katP + 1) katRoot katM0 katM1 katSig with
  | some res => res.success && res.returnWords == [0]
  | none => false

end Bridge.Model.DifferentialKat
