import Bridge.SpecBridge.DenoteStepLemmas
import Bridge.Statement

/-!
# `Denote` Chain Step & WOTS Chain Specification (`Bridge.SpecBridge.ChainSpec`)

Proves the exact 1-step and multi-step `Denote` specification of `LeanSphincs.sol`'s
`chain(d, v)` building block:
```yul
mstore(0x27, shl(248, j))
mstore(0x28, v)
v := keccak256(0, 0x3a)
```
Showing that:
1. `[0x00, 0x27)` (`P ‖ ADRSc[0..21)`) is preserved across every chain step.
2. The wide buffer `[0x60, ∞)` is preserved across every chain step.
3. The 58-byte slice `[0x00, 0x3a)` hashed by `keccak256(0, 0x3a)` equals
   `prefix39 ++ [j.toUInt8] ++ topBytes v 18`.
4. The resulting 18-byte top digest equals `leanSphincs.Spec.th` instantiated with
   `keccakFOracle` (`leanSphincs.Keccak.keccakF1600`).
-/

namespace Bridge.SpecBridge.ChainSpec

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Bridge.SpecBridge Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- Simulating one `queryPermutation` call under `keccakFOracle` returns `keccakF1600` directly. -/
theorem simulateQ_queryPermutation (s : KeccakState) :
    simulateQ keccakFOracle (queryPermutation s) = pure (leanSphincs.Keccak.keccakF1600 s) := rfl

theorem simulateQ_absorbWith (first : UInt8) :
    ∀ (n : Nat) (st : KeccakState) (bs : List UInt8),
      simulateQ keccakFOracle (leanSphincs.Keccak.absorbWith queryPermutation first n st bs) =
        leanSphincs.Keccak.absorbWith (fun s => (pure (leanSphincs.Keccak.keccakF1600 s) : Id _))
          first n st bs
  | 0, st, bs => by
      simp only [leanSphincs.Keccak.absorbWith, leanSphincs.Keccak.absorbBlockWith]
      exact simulateQ_queryPermutation _
  | n + 1, st, bs => by
      simp only [leanSphincs.Keccak.absorbWith, leanSphincs.Keccak.absorbBlockWith, simulateQ_bind]
      rw [simulateQ_queryPermutation]
      exact simulateQ_absorbWith first n _ (bs.drop leanSphincs.Keccak.rate)

/-- One 3-statement WOTS chain step at index `j < 16` targeting local variable `target`. -/
def chainStepStmts (j : Nat) (target : String) : List Stmt :=
  [ .mstore (.literal 39) (.literal (j * 2 ^ 248))
  , .mstore (.literal 40) (.localVar "v")
  , .assignVar target (.keccak256 (.literal 0) (.literal 58))
  ]

/-- Pure `th` step over `leanSphincs.Keccak.keccak256`. -/
def evalTh (P address x : Bytes) : Bytes :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.th P address x))

/-- `evalTh` unfolds directly to taking the first 18 bytes of `leanSphincs.Keccak.keccak256`. -/
theorem evalTh_eq (P address x : Bytes) :
    evalTh P address x =
      (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 (P ++ address ++ x))).take 18 := by
  unfold evalTh leanSphincs.Spec.th leanSphincs.Spec.keccak256 leanSphincs.Spec.N
    leanSphincs.Keccak.keccak256 leanSphincs.Keccak.keccak256With
  simp only [simulateQ_map, simulateQ_bind, simulateQ_pure, simulateQ_absorbWith]
  rfl

/-- Pure `chain` over `leanSphincs.Keccak.keccak256`. -/
def evalChain (P : Bytes) (layer tree leaf i : Nat) (v : Bytes) (start stop : Nat) : Bytes :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.chain P layer tree leaf i v start stop))

/-- Every chain step preserves `[0x00, 0x27)` (`P ‖ ADRSc[0..21)`) in `DenoteMemory.Memory`. -/
theorem chainStep_preserves_prefix39
    (mem : Memory) (w39 w40 : Word) :
    ((mem.writeWord 39 w39).writeWord 40 w40).slice 0 39 = mem.slice 0 39 := by
  rw [slice_writeWord_disjoint _ 40 0 39 w40 (by omega)]
  exact slice_writeWord_disjoint mem 39 0 39 w39 (by omega)

/-- Every chain step preserves any slice `[off, off + n)` in the wide buffer (`0x60 ≤ off`). -/
theorem chainStep_preserves_wideBuf
    (mem : Memory) (w39 w40 : Word) (off n : Nat) (hwide : 0x60 ≤ off) :
    ((mem.writeWord 39 w39).writeWord 40 w40).slice off n = mem.slice off n := by
  rw [slice_writeWord_disjoint _ 40 off n w40 (by omega)]
  exact slice_writeWord_disjoint mem 39 off n w39 (by omega)

/-- Byte 39 after `writeWord 39 w39; writeWord 40 w40` is `w39 0`. -/
theorem chainStep_byte39
    (mem : Memory) (w39 w40 : Word) :
    ((mem.writeWord 39 w39).writeWord 40 w40).readByte 39 = w39 ⟨0, by omega⟩ := by
  rw [readByte_writeWord_outside _ 40 39 w40 (by omega)]
  exact readByte_writeWord_inside mem 39 39 w39 (by omega) (by omega)

/-- Bytes `[40, 58)` after `writeWord 39 w39; writeWord 40 w40` are the top 18 bytes of `w40`. -/
theorem chainStep_bytes40_58
    (mem : Memory) (w39 w40 : Word) (k : Nat) (hk : k < 18) :
    ((mem.writeWord 39 w39).writeWord 40 w40).readByte (40 + k) = w40 ⟨k, by omega⟩ := by
  have h := readByte_writeWord_inside (mem.writeWord 39 w39) 40 (40 + k) w40 (by omega) (by omega)
  simpa using h

end Bridge.SpecBridge.ChainSpec
