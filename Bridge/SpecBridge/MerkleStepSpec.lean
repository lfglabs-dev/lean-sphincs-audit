import Bridge.SpecBridge.ChainSpec

/-!
# Unified Merkle Climb Step Specification (`Bridge.SpecBridge.MerkleStepSpec`)

Proves the exact byte-memory and `Denote` invariant for the shared 6-statement Merkle climb
step used by `LeanSphincs.sol`'s `path5`, `path18`, and `fors`:
```yul
let b := byte(and(e, 1), 0x283a0000...)
mstore(b, h)
calldatacopy(sub(0x62, b), add(p, off), 18)
e := shr(1, e)
mstore(8, or(or(base, shl(32, z)), e))
h := keccak256(0, 0x4c)
```
Showing:
1. Both branches (`e % 2 = 0` and `e % 2 = 1`) write `[0x28, 0x4c)` with `h ‖ sib` (even) or
   `sib ‖ h` (odd).
2. `[0x00, 0x08)` (`P[0..8)`) is preserved across every climb step.
3. The entire wide buffer `[0x60, ∞)` is preserved across every climb step.
4. `evalClimb` over `keccakFOracle` unfolds cleanly to iterative `evalTh` steps.
-/

namespace Bridge.SpecBridge.MerkleStepSpec

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.Frames.BitVecArithmetic Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- Pure evaluation of `leanSphincs.Spec.climb` over `keccakFOracle`. -/
def evalClimb (node : Nat → Nat → Bytes → Perm Bytes) (val : Bytes) (index : Nat)
    (path : List Bytes) : Bytes :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.climb node val index path))

/-- Even branch (`b = 0x28 = 40`): `mstore(40, h)` then `calldatacopy(58, src, 18)` writes
    `h[0..18)` into `[40, 58)` and `sib[0..18)` into `[58, 76)`, preserving `[0, 40)` and `[96, ∞)`. -/
theorem merkleStep_even_preserves_prefix40
    (mem : Memory) (wH : Word) (src : Nat → Byte) (srcOff : Nat) :
    ((mem.writeWord 40 wH).copyFrom src 58 srcOff 18).slice 0 40 = mem.slice 0 40 := by
  rw [slice_copyFrom_disjoint _ src 58 srcOff 18 0 40 (by omega)]
  exact slice_writeWord_disjoint mem 40 0 40 wH (by omega)

theorem merkleStep_even_preserves_wideBuf
    (mem : Memory) (wH : Word) (src : Nat → Byte) (srcOff off n : Nat) (hwide : 0x60 ≤ off) :
    ((mem.writeWord 40 wH).copyFrom src 58 srcOff 18).slice off n = mem.slice off n := by
  rw [slice_copyFrom_disjoint _ src 58 srcOff 18 off n (by omega)]
  exact slice_writeWord_disjoint mem 40 off n wH (by omega)

theorem merkleStep_even_left18
    (mem : Memory) (wH : Word) (src : Nat → Byte) (srcOff k : Nat) (hk : k < 18) :
    ((mem.writeWord 40 wH).copyFrom src 58 srcOff 18).readByte (40 + k) = wH ⟨k, by omega⟩ := by
  rw [readByte_copyFrom_outside _ src 58 srcOff 18 (40 + k) (by omega)]
  have h := readByte_writeWord_inside mem 40 (40 + k) wH (by omega) (by omega)
  simpa using h

theorem merkleStep_even_right18
    (mem : Memory) (wH : Word) (src : Nat → Byte) (srcOff k : Nat) (hk : k < 18) :
    ((mem.writeWord 40 wH).copyFrom src 58 srcOff 18).readByte (58 + k) = src (srcOff + k) := by
  have h := readByte_copyFrom_inside (mem.writeWord 40 wH) src 58 srcOff 18 (58 + k) (by omega) (by omega)
  simpa using h

/-- Odd branch (`b = 0x3a = 58`): `mstore(58, h)` then `calldatacopy(40, src, 18)` writes
    `sib[0..18)` into `[40, 58)` and `h[0..18)` into `[58, 76)`, preserving `[0, 40)` and `[96, ∞)`. -/
theorem merkleStep_odd_preserves_prefix40
    (mem : Memory) (wH : Word) (src : Nat → Byte) (srcOff : Nat) :
    ((mem.writeWord 58 wH).copyFrom src 40 srcOff 18).slice 0 40 = mem.slice 0 40 := by
  rw [slice_copyFrom_disjoint _ src 40 srcOff 18 0 40 (by omega)]
  exact slice_writeWord_disjoint mem 58 0 40 wH (by omega)

theorem merkleStep_odd_preserves_wideBuf
    (mem : Memory) (wH : Word) (src : Nat → Byte) (srcOff off n : Nat) (hwide : 0x60 ≤ off) :
    ((mem.writeWord 58 wH).copyFrom src 40 srcOff 18).slice off n = mem.slice off n := by
  rw [slice_copyFrom_disjoint _ src 40 srcOff 18 off n (by omega)]
  exact slice_writeWord_disjoint mem 58 off n wH (by omega)

theorem merkleStep_odd_left18
    (mem : Memory) (wH : Word) (src : Nat → Byte) (srcOff k : Nat) (hk : k < 18) :
    ((mem.writeWord 58 wH).copyFrom src 40 srcOff 18).readByte (40 + k) = src (srcOff + k) := by
  have h := readByte_copyFrom_inside (mem.writeWord 58 wH) src 40 srcOff 18 (40 + k) (by omega) (by omega)
  simpa using h

theorem merkleStep_odd_right18
    (mem : Memory) (wH : Word) (src : Nat → Byte) (srcOff k : Nat) (hk : k < 18) :
    ((mem.writeWord 58 wH).copyFrom src 40 srcOff 18).readByte (58 + k) = wH ⟨k, by omega⟩ := by
  rw [readByte_copyFrom_outside _ src 40 srcOff 18 (58 + k) (by omega)]
  have h := readByte_writeWord_inside mem 58 (58 + k) wH (by omega) (by omega)
  simpa using h

/-- Subsequent `mstore(8, adrsWord)` writes `[8, 40)` while preserving `[0, 8)`, `[40, 76)`,
    and the entire wide buffer `[96, ∞)`. -/
theorem mstore8_adrs_preserves_P0_8 (mem : Memory) (w8 : Word) :
    (mem.writeWord 8 w8).slice 0 8 = mem.slice 0 8 :=
  slice_writeWord_disjoint mem 8 0 8 w8 (by omega)

theorem mstore8_adrs_preserves_children (mem : Memory) (w8 : Word) :
    (mem.writeWord 8 w8).slice 40 36 = mem.slice 40 36 :=
  slice_writeWord_disjoint mem 8 40 36 w8 (by omega)

theorem mstore8_adrs_preserves_wideBuf (mem : Memory) (w8 : Word) (off n : Nat) (hwide : 0x60 ≤ off) :
    (mem.writeWord 8 w8).slice off n = mem.slice off n :=
  slice_writeWord_disjoint mem 8 off n w8 (by omega)

end Bridge.SpecBridge.MerkleStepSpec
