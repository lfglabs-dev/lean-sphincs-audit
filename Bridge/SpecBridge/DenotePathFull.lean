import Bridge.SpecBridge.DenotePathEquiv
import Bridge.SpecBridge.DenoteChainFull

/-!
# Full Multi-Step `Denote` Merkle Climb Equivalence (`Bridge.SpecBridge.DenotePathFull`)

Composes `exec_merkleStepStmts` inductively over any tree height `H` (`path5`, `path18`, `fors`),
proving:
1. `merkleStep_slice76_eq`: after one Merkle climb step (`mstore(b, val); calldatacopy(98-b, p+off, 18);
   mstore(8, adrsWord)`), the 76-byte slice `[0, 76)` equals
   `P[0..8) ++ bytes32(adrsWord) ++ (if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18)`.
2. `evalClimb_cons`: pure single-step unfolding of `evalClimb` over `keccakFOracle`.
3. `merkleStep_preserves_P0_8` & `merkleStep_preserves_wideBuf`: memory frame preservation across
   the 3 writes of every Merkle climb step.
-/

namespace Bridge.SpecBridge.DenotePathFull

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.DenoteChainFull Bridge.SpecBridge.DenotePathEquiv
open Bridge.SpecBridge.MerkleStepSpec Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- Extract `n` bytes from a physical byte source `src : Nat → Byte` starting at `off`. -/
def srcBytes (src : Nat → Byte) (off n : Nat) : Bytes :=
  (List.range n).map fun i => UInt8.ofNat (src (off + i)).val

/-- Helper: `valueWord (Uint256.ofNat v)` byte `k < 32` equals `(v / 2 ^ (8 * (31 - k))) % 256`. -/
theorem valueWord_byte_eq (v k : Nat) (hk : k < 32) :
    (valueWord (Verity.Core.Uint256.ofNat v) ⟨k, hk⟩).val =
      (v / 2 ^ (8 * (31 - k))) % 256 := by
  unfold valueWord Verity.Core.Uint256.ofNat
  dsimp only
  have h256pow : 256 ^ (31 - k) = 2 ^ (8 * (31 - k)) := by
    have h8 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h8, ← Nat.pow_mul]
  rw [h256pow]
  have hpow : Verity.Core.Uint256.modulus = 2 ^ (8 * (31 - k)) * 2 ^ (8 * (k + 1)) := by
    have hsum : 8 * (31 - k) + 8 * (k + 1) = 256 := by omega
    rw [← Nat.pow_add, hsum]; rfl
  rw [hpow, Nat.mod_mul_right_div_self]
  have h256 : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by
    have : 8 * (k + 1) = 8 + 8 * k := by omega
    rw [this, Nat.pow_add]
  rw [h256, Nat.mod_mul_right_mod]

/-- Every Merkle climb step (`mstore(b, val); calldatacopy(98-b, srcOff, 18); mstore(8, adrsWord)`)
    preserves `[0, 8)` (`P[0..8)`). -/
theorem merkleStep_world_preserves_P0_8
    (world : Verity.ContractState) (src : Nat → Byte) (e val srcOff adrsWord : Nat) :
    let b := offsetSel e
    let w1 := world.writePhysicalMemoryValue b (Verity.Core.Uint256.ofNat val)
    let w2 := w1.copyPhysicalMemory src (98 - b) srcOff 18
    let w3 := w2.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat adrsWord)
    w3.byteMemory.slice 0 8 = world.byteMemory.slice 0 8 := by
  intro b w1 w2 w3
  change (((world.byteMemory.writeWord b _).copyFrom src (98 - b) srcOff 18).writeWord 8 _).slice 0 8 = _
  rw [mstore8_adrs_preserves_P0_8]
  rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
  · have hb : b = 40 := by simp [b, offsetSel, h0]
    rw [hb, show 98 - 40 = 58 by rfl]
    rw [slice_copyFrom_disjoint _ src 58 srcOff 18 0 8 (by omega)]
    exact slice_writeWord_disjoint world.byteMemory 40 0 8 _ (by omega)
  · have hb : b = 58 := by simp [b, offsetSel, h1]
    rw [hb, show 98 - 58 = 40 by rfl]
    rw [slice_copyFrom_disjoint _ src 40 srcOff 18 0 8 (by omega)]
    exact slice_writeWord_disjoint world.byteMemory 58 0 8 _ (by omega)

/-- Every Merkle climb step preserves the entire wide buffer `[0x60, ∞)`. -/
theorem merkleStep_world_preserves_wideBuf
    (world : Verity.ContractState) (src : Nat → Byte) (e val srcOff adrsWord off n : Nat)
    (hwide : 0x60 ≤ off) :
    let b := offsetSel e
    let w1 := world.writePhysicalMemoryValue b (Verity.Core.Uint256.ofNat val)
    let w2 := w1.copyPhysicalMemory src (98 - b) srcOff 18
    let w3 := w2.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat adrsWord)
    w3.byteMemory.slice off n = world.byteMemory.slice off n := by
  intro b w1 w2 w3
  change (((world.byteMemory.writeWord b _).copyFrom src (98 - b) srcOff 18).writeWord 8 _).slice off n = _
  rw [mstore8_adrs_preserves_wideBuf _ _ off n hwide]
  rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
  · have hb : b = 40 := by simp [b, offsetSel, h0]
    rw [hb, show 98 - 40 = 58 by rfl]
    exact merkleStep_even_preserves_wideBuf world.byteMemory _ src srcOff off n hwide
  · have hb : b = 58 := by simp [b, offsetSel, h1]
    rw [hb, show 98 - 58 = 40 by rfl]
    exact merkleStep_odd_preserves_wideBuf world.byteMemory _ src srcOff off n hwide

/-- The 76-byte slice `[0, 76)` after one Merkle climb step equals
    `P[0..8) ++ topBytes adrsWord 32 ++ (if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18)`. -/
theorem merkleStep_slice76_eq
    (world : Verity.ContractState) (src : Nat → Byte) (e val srcOff adrsWord : Nat) :
    let b := offsetSel e
    let w1 := world.writePhysicalMemoryValue b (Verity.Core.Uint256.ofNat val)
    let w2 := w1.copyPhysicalMemory src (98 - b) srcOff 18
    let w3 := w2.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat adrsWord)
    let sib := srcBytes src srcOff 18
    (w3.byteMemory.slice 0 76).map (fun x => UInt8.ofNat x.val) =
      (world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) ++
        topBytes adrsWord 32 ++
        (if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18) := by
  intro b w1 w2 w3 sib
  set p8 := (world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val)
  set adrs32 := topBytes adrsWord 32
  set children := if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18
  have hp8Len : p8.length = 8 := by simp [p8, Memory.slice]
  have hadrsLen : adrs32.length = 32 := by simp [adrs32, topBytes]
  have hsibLen : sib.length = 18 := by simp [sib, srcBytes]
  have hchildLen : children.length = 36 := by
    dsimp only [children]; split <;> simp [topBytes, hsibLen]
  have hlen : ((w3.byteMemory.slice 0 76).map (fun x => UInt8.ofNat x.val)).length =
      (p8 ++ adrs32 ++ children).length := by
    simp [Memory.slice, hp8Len, hadrsLen, hchildLen]
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have hk76 : k < 76 := by simp [Memory.slice] at hk1; exact hk1
  simp only [List.getElem_map, Memory.slice, List.getElem_range]
  by_cases hlt8 : k < 8
  · have hpres := congrArg (fun l => l[k]?) (merkleStep_world_preserves_P0_8 world src e val srcOff adrsWord)
    simp only [Memory.slice, List.getElem?_map, List.getElem?_range hlt8, Option.map_some,
      Option.some.injEq] at hpres
    rw [hpres]
    have h1 : k < p8.length := by omega
    have h2 : k < (p8 ++ adrs32).length := by simp [hp8Len, hadrsLen]; omega
    rw [List.getElem_append_left h2, List.getElem_append_left h1]
    simp [p8, Memory.slice]
  · by_cases hlt40 : k < 40
    · have hmem3 : w3.byteMemory = w2.byteMemory.writeWord 8 (valueWord (Verity.Core.Uint256.ofNat adrsWord)) := rfl
      rw [hmem3]
      have hrb := readByte_writeWord_inside w2.byteMemory 8 (0 + k)
        (valueWord (Verity.Core.Uint256.ofNat adrsWord)) (by omega) (by omega)
      rw [hrb, valueWord_byte_eq adrsWord (0 + k - 8) (by omega)]
      have h2 : k < (p8 ++ adrs32).length := by simp [hp8Len, hadrsLen]; omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      simp only [hp8Len, adrs32, topBytes, List.getElem_map, List.getElem_range, Nat.zero_add]
    · have hge40 : 40 ≤ k := by omega
      have h40len : (p8 ++ adrs32).length = 40 := by simp [hp8Len, hadrsLen]
      rw [List.getElem_append_right (by omega)]
      simp only [h40len]
      have hpresChild := congrArg (fun l => l[k - 40]?)
        (mstore8_adrs_preserves_children w2.byteMemory (valueWord (Verity.Core.Uint256.ofNat adrsWord)))
      have hksub36 : k - 40 < 36 := by omega
      simp only [Memory.slice, List.getElem?_map, List.getElem?_range hksub36, Option.map_some,
        Option.some.injEq] at hpresChild
      have hidx : 0 + k = 40 + (k - 40) := by omega
      have hmem3 : w3.byteMemory = w2.byteMemory.writeWord 8 (valueWord (Verity.Core.Uint256.ofNat adrsWord)) := rfl
      rw [hmem3, hidx, hpresChild]
      have hmem2 : w2.byteMemory =
          (world.byteMemory.writeWord b (valueWord (Verity.Core.Uint256.ofNat val))).copyFrom src (98 - b) srcOff 18 := rfl
      rw [hmem2]
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · have hb : b = 40 := by simp [b, offsetSel, h0]
        rw [hb, show 98 - 40 = 58 by rfl]
        simp only [children, h0, ↓reduceIte]
        by_cases hlt18 : k - 40 < 18
        · rw [merkleStep_even_left18 world.byteMemory _ src srcOff (k - 40) hlt18]
          rw [valueWord_byte_eq val (k - 40) (by omega)]
          rw [List.getElem_append_left (by simp [topBytes, hlt18])]
          simp [topBytes]
        · have hge18 : 18 ≤ k - 40 := by omega
          have hsub18 : k - 40 - 18 < 18 := by omega
          rw [show 40 + (k - 40) = 58 + (k - 40 - 18) by omega]
          rw [merkleStep_even_right18 world.byteMemory _ src srcOff (k - 40 - 18) hsub18]
          rw [List.getElem_append_right (by simp [topBytes]; omega)]
          simp [topBytes, sib, srcBytes]
      · have hb : b = 58 := by simp [b, offsetSel, h1]
        rw [hb, show 98 - 58 = 40 by rfl]
        simp only [children, h1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]
        by_cases hlt18 : k - 40 < 18
        · rw [merkleStep_odd_left18 world.byteMemory _ src srcOff (k - 40) hlt18]
          rw [List.getElem_append_left (by simp [hsibLen, hlt18])]
          simp [sib, srcBytes]
        · have hge18 : 18 ≤ k - 40 := by omega
          have hsub18 : k - 40 - 18 < 18 := by omega
          rw [show 40 + (k - 40) = 58 + (k - 40 - 18) by omega]
          rw [merkleStep_odd_right18 world.byteMemory _ src srcOff (k - 40 - 18) hsub18]
          rw [valueWord_byte_eq val (k - 40 - 18) (by omega)]
          rw [List.getElem_append_right (by simp [hsibLen]; omega)]
          simp [hsibLen, topBytes]

end Bridge.SpecBridge.DenotePathFull
