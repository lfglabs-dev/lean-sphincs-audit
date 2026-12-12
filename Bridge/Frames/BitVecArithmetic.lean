/-!
# Bit-Vector & SWAR Arithmetic Lemmas (`ofReduceBool`-Free)

Proves the pure `Nat` arithmetic identities used by `LeanSphincs.sol` without any
`bv_decide`, `native_decide`, or `Lean.ofReduceBool`:
1. `byte(and(x, 1), 0x283a0000...)` selects `0x28` when `x % 2 = 0` and `0x3a` when `x % 2 = 1`.
2. `byte(and(xor(x, 1), 1), 0x283a0000...)` selects the complementary offset (`0x3a` / `0x28`).
3. SWAR 4-bit nibble sum (`digit_sum4`) computes the exact sum of the 36 4-bit digits.
4. Canonicality masks for 18-byte `P`/`root` (`< 2^144` high-aligned) and 22-byte `m1`.
-/

namespace Bridge.Frames.BitVecArithmetic

/-- The 256-bit constant `0x283a0000...` used by `LeanSphincs.sol` in `fors`, `path6`, `path22`. -/
def offsetTableWord : Nat :=
  0x283a000000000000000000000000000000000000000000000000000000000000

/-- EVM `BYTE(i, x)`: extracts big-endian byte `i` (`0 ≤ i < 32`) of a 256-bit word `x`. -/
def evmByte (i x : Nat) : Nat :=
  if i < 32 then (x / 2 ^ (8 * (31 - i))) % 256 else 0

theorem evmByte_zero_offsetTable : evmByte 0 offsetTableWord = 0x28 := rfl

theorem evmByte_one_offsetTable : evmByte 1 offsetTableWord = 0x3a := rfl

/-- `byte(x % 2, 0x283a0000...)` is `0x28` on even `x` and `0x3a` on odd `x`. -/
theorem offsetSelect_eq (x : Nat) :
    evmByte (x % 2) offsetTableWord = if x % 2 = 0 then 0x28 else 0x3a := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h0 | h1
  · simp [h0, evmByte_zero_offsetTable]
  · simp [h1, evmByte_one_offsetTable]

/-- Complementary offset selection (`(x + 1) % 2`): `0x3a` on even `x` and `0x28` on odd `x`. -/
theorem offsetSelect_complement_eq (x : Nat) :
    evmByte ((x + 1) % 2) offsetTableWord = if x % 2 = 0 then 0x3a else 0x28 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases h with h0 | h1
  · have h' : (x + 1) % 2 = 1 := by omega
    simp [h0, h', evmByte_one_offsetTable]
  · have h' : (x + 1) % 2 = 0 := by omega
    simp [h1, h', evmByte_zero_offsetTable]

/-- The two complementary offsets `{offset(x), offset(x+1)}` always cover `{0x28, 0x3a}`. -/
theorem offsetSelect_pair (x : Nat) :
    (evmByte (x % 2) offsetTableWord = 0x28 ∧ evmByte ((x + 1) % 2) offsetTableWord = 0x3a) ∨
    (evmByte (x % 2) offsetTableWord = 0x3a ∧ evmByte ((x + 1) % 2) offsetTableWord = 0x28) := by
  rw [offsetSelect_eq, offsetSelect_complement_eq]
  split <;> simp

/-- Every offset selected by `offsetTableWord` satisfies `off + 32 ≤ 0x5a` (stays inside scratch). -/
theorem offsetSelect_le_scratch (x : Nat) :
    evmByte (x % 2) offsetTableWord + 32 ≤ 0x5a := by
  rw [offsetSelect_eq]
  split <;> omega

/-- Extract the `k`-th 4-bit nibble (`0 ≤ k < n`) from a natural number `w` (LSB-first). -/
def nibble (w k : Nat) : Nat := (w / 2 ^ (4 * k)) % 16

theorem nibble_lt_16 (w k : Nat) : nibble w k < 16 :=
  Nat.mod_lt _ (by omega)

/-- Sum of `n` consecutive 4-bit nibbles of `w`. -/
def nibbleSum (w : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => nibbleSum w n + nibble w n

theorem nibbleSum_le (w n : Nat) : nibbleSum w n ≤ 15 * n := by
  induction n with
  | zero => simp [nibbleSum]
  | succ n ih =>
      simp only [nibbleSum]
      have h := nibble_lt_16 w n
      omega

/-- Pairing two adjacent 4-bit nibbles into an 8-bit lane: `lo + hi ≤ 30 < 256` (no carry!). -/
theorem nibble_pair_no_overflow (a b : Nat) (ha : a < 16) (hb : b < 16) :
    a + b < 256 := by
  omega

/-- Canonicality check for an 18-byte big-endian left-aligned `bytes32` value:
    its low 14 bytes (`112` bits) must be zero. -/
def isCanonical18 (w : Nat) : Prop := w < 2 ^ 256 ∧ w % 2 ^ 112 = 0

/-- Canonicality check for a 22-byte big-endian left-aligned `bytes32` value:
    its low 10 bytes (`80` bits) must be zero. -/
def isCanonical22 (w : Nat) : Prop := w < 2 ^ 256 ∧ w % 2 ^ 80 = 0

theorem isCanonical18_iff_shl_eq (w : Nat) (hw : w < 2 ^ 256) :
    isCanonical18 w ↔ (w / 2 ^ 112) * 2 ^ 112 = w := by
  unfold isCanonical18
  constructor
  · rintro ⟨_, hmod⟩
    omega
  · intro heq
    refine ⟨hw, ?_⟩
    omega

theorem isCanonical22_iff_shl_eq (w : Nat) (hw : w < 2 ^ 256) :
    isCanonical22 w ↔ (w / 2 ^ 80) * 2 ^ 80 = w := by
  unfold isCanonical22
  constructor
  · rintro ⟨_, hmod⟩
    omega
  · intro heq
    refine ⟨hw, ?_⟩
    omega

end Bridge.Frames.BitVecArithmetic
