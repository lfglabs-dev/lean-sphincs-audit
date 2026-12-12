import Verity.Core.Model.Denote
import Bridge.Keccak.Equivalence
import Scheme.Spec

/-!
# `DenoteMemory` Frame & Keccak Oracle Lemmas (`Bridge.SpecBridge.DenoteMemoryLemmas`)

Connects Verity's byte-precise `DenoteMemory.Memory` and `DenoteOracle` directly to
`ethereum/lean-sphincs`'s literal `leanSphincs.Keccak.keccak256` and `leanSphincs.Spec.toNat`:
1. `bridgeOracle`: a 100% pure `DenoteOracle` backed by `EvmYul.SpongeHash.Keccak256.keccak256List`.
2. `bridgeOracle_keccakMemorySlice_eq_spec`: proves `bridgeOracle.keccakMemorySlice` equals
   `leanSphincs.Spec.toNat (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 ...))`.
3. Byte-precise read-over-write and disjoint-slice preservation lemmas for `Memory.writeWord`
   and `Memory.copyFrom`.
-/

namespace Bridge.SpecBridge

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory

/-- Convert `List UInt8` big-endian to `Nat` (matches `leanSphincs.Spec.toNat`). -/
def bytesToBeNat (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => 256 * acc + b.toNat) 0

theorem bytesToBeNat_eq_spec_toNat (bs : List UInt8) :
    bytesToBeNat bs = leanSphincs.Spec.toNat bs := rfl

/-- Extract `size` bytes from word-addressed EVM memory starting at `offset` (mirrors
    `SolidityImport.Differential.oracle`). -/
def memorySliceBytes (memory : Nat → Verity.Core.Uint256) (offset size : Nat) : List UInt8 :=
  (List.range size).map fun index =>
    let w := (memory (offset + (index / 32) * 32)).val
    UInt8.ofNat (w / 2 ^ (8 * (31 - index % 32)) % 256)

/-- Pure `DenoteOracle` backed by EVMYulLean's pure `Keccak-256` sponge
    (`EvmYul.SpongeHash.Keccak256.keccak256List`), which `Bridge.Keccak.keccak256List_eq`
    proves extensionally equal to `leanSphincs.Keccak.keccak256`. -/
def bridgeOracle : DenoteOracle where
  mappingSlot := fun slot key =>
    let bytes := wordBytes key ++ wordBytes slot
    bytesToBeNat (EvmYul.SpongeHash.Keccak256.keccak256List bytes)
  keccakMemorySlice := fun memory offset size =>
    bytesToBeNat (EvmYul.SpongeHash.Keccak256.keccak256List (memorySliceBytes memory offset size))

/-- Exact equivalence between `bridgeOracle.keccakMemorySlice` and `leanSphincs.Keccak.keccak256`. -/
theorem bridgeOracle_keccakMemorySlice_eq_spec
    (memory : Nat → Verity.Core.Uint256) (off size : Nat) :
    bridgeOracle.keccakMemorySlice memory off size =
      leanSphincs.Spec.toNat
        (leanSphincs.Keccak.digestBytes
          (leanSphincs.Keccak.keccak256 (memorySliceBytes memory off size))) := by
  unfold bridgeOracle
  simp only [bytesToBeNat_eq_spec_toNat]
  rw [Bridge.Keccak.keccak256List_eq]

private theorem le_expandedLength_of_pos {n : Nat} (hn : 0 < n) :
    n ≤ expandedLength n := by
  unfold expandedLength
  have hne : n ≠ 0 := by omega
  simp only [hne, ite_false]
  omega

/-- Reading a byte inside `[off, off + 32)` after `mem.writeWord off w` returns `w`. -/
theorem readByte_writeWord_inside
    (mem : Memory) (off addr : Nat) (w : Word)
    (hlo : off ≤ addr) (hhi : addr < off + 32) :
    (mem.writeWord off w).readByte addr = w ⟨addr - off, by omega⟩ := by
  unfold Memory.writeWord Memory.readByte Memory.expand
  have hle : off + 32 ≤ expandedLength (off + 32) := le_expandedLength_of_pos (by omega)
  have hmax : expandedLength (off + 32) ≤ Nat.max mem.size (expandedLength (off + 32)) :=
    Nat.le_max_right _ _
  have hlt : addr < Nat.max mem.size (expandedLength (off + 32)) := by omega
  simp only [hlt, ite_true, hlo, hhi, and_self, dite_true]

/-- Reading a byte outside `[off, off + 32)` after `mem.writeWord off w` is unchanged. -/
theorem readByte_writeWord_outside
    (mem : Memory) (off addr : Nat) (w : Word)
    (hout : addr < off ∨ off + 32 ≤ addr) :
    (mem.writeWord off w).readByte addr = mem.readByte addr := by
  unfold Memory.writeWord Memory.readByte Memory.expand
  have hnot : ¬ (off ≤ addr ∧ addr < off + 32) := by omega
  by_cases hlt : addr < Nat.max mem.size (expandedLength (off + 32))
  · simp only [hlt, ite_true, hnot, dite_false]
  · have hmax : mem.size ≤ Nat.max mem.size (expandedLength (off + 32)) := Nat.le_max_left _ _
    have hnotMem : ¬ addr < mem.size := by omega
    simp only [hlt, ite_false, hnotMem]

/-- Any `mem.writeWord off w` disjoint from `[a, a + n)` preserves `mem.slice a n`. -/
theorem slice_writeWord_disjoint
    (mem : Memory) (off a n : Nat) (w : Word)
    (hdisj : a + n ≤ off ∨ off + 32 ≤ a) :
    (mem.writeWord off w).slice a n = mem.slice a n := by
  unfold Memory.slice
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact readByte_writeWord_outside mem off (a + i) w (by omega)

/-- Reading a byte inside `[dst, dst + sz)` after `mem.copyFrom src dst srcOff sz` returns `src`. -/
theorem readByte_copyFrom_inside
    (mem : Memory) (src : Nat → Byte) (dst srcOff sz addr : Nat)
    (hlo : dst ≤ addr) (hhi : addr < dst + sz) :
    (mem.copyFrom src dst srcOff sz).readByte addr = src (srcOff + (addr - dst)) := by
  have hne : sz ≠ 0 := by omega
  unfold Memory.copyFrom Memory.readByte Memory.expand
  have hle : dst + sz ≤ expandedLength (dst + sz) := le_expandedLength_of_pos (by omega)
  have hmax : expandedLength (dst + sz) ≤ Nat.max mem.size (expandedLength (dst + sz)) :=
    Nat.le_max_right _ _
  have hlt : addr < Nat.max mem.size (expandedLength (dst + sz)) := by omega
  simp only [hne, ite_false, hlt, ite_true, hlo, hhi, and_self, dite_true]

/-- Reading a byte outside `[dst, dst + sz)` after `mem.copyFrom src dst srcOff sz` is unchanged. -/
theorem readByte_copyFrom_outside
    (mem : Memory) (src : Nat → Byte) (dst srcOff sz addr : Nat)
    (hout : addr < dst ∨ dst + sz ≤ addr) :
    (mem.copyFrom src dst srcOff sz).readByte addr = mem.readByte addr := by
  by_cases hsz : sz = 0
  · simp [hsz]
  · unfold Memory.copyFrom Memory.readByte Memory.expand
    have hnot : ¬ (dst ≤ addr ∧ addr < dst + sz) := by omega
    by_cases hlt : addr < Nat.max mem.size (expandedLength (dst + sz))
    · simp only [hsz, ite_false, hlt, ite_true, hnot, dite_false]
    · have hmax : mem.size ≤ Nat.max mem.size (expandedLength (dst + sz)) := Nat.le_max_left _ _
      have hnotMem : ¬ addr < mem.size := by omega
      simp only [hsz, ite_false, hlt, ite_false, hnotMem]

/-- Any `mem.copyFrom src dst srcOff sz` disjoint from `[a, a + n)` preserves `mem.slice a n`. -/
theorem slice_copyFrom_disjoint
    (mem : Memory) (src : Nat → Byte) (dst srcOff sz a n : Nat)
    (hdisj : a + n ≤ dst ∨ dst + sz ≤ a) :
    (mem.copyFrom src dst srcOff sz).slice a n = mem.slice a n := by
  unfold Memory.slice
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  exact readByte_copyFrom_outside mem src dst srcOff sz (a + i) (by omega)

end Bridge.SpecBridge
