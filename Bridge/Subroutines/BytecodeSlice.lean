import Bridge.Subroutines.SymBB

/-!
# O(log N) Bytecode Slice Decoding (`Bridge.Subroutines.BytecodeSlice`)

Proves `decode_append_left`, `decode_append_right`, `checkCode_append_left`, and
`checkCode_append_right` so `decode` / `checkCode` on any subtree of the balanced-tree
`Bridge.Artifact.deployedBytecode` reduces in O(log N) = 6–10 steps and ~1ms without
ever normalizing the full 11,582-byte `ByteArray`.
-/

namespace Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB

theorem byteArray_get?_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b).get? i = a.get? i := by
  have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  unfold ByteArray.get?
  simp only [h1, h, dite_true]
  congr 1
  exact ByteArray.getElem_append_left h

theorem byteArray_get?_append_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) :
    (a ++ b).get? i = b.get? (i - a.size) := by
  unfold ByteArray.get?
  by_cases hb : i - a.size < b.size
  · have h1 : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
    simp only [h1, hb, dite_true]
    congr 1
    exact ByteArray.getElem_append_right h
  · have h1 : ¬ (i < (a ++ b).size) := by rw [ByteArray.size_append]; omega
    rw [dite_eq_right h1, dite_eq_right hb]

theorem byteArray_extract_append_left (a b : ByteArray) (s e : Nat) (he : e ≤ a.size) :
    (a ++ b).extract s e = a.extract s e := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract s e).size = (a.extract s e).size
    simp [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i hi1 hi2
    have hsz1 : i < ((a ++ b).extract s e).size := hi1
    have hsz2 : i < (a.extract s e).size := hi2
    have hi : i < e - s := by simp [ByteArray.size_extract] at hsz2; omega
    change ((a ++ b).extract s e)[i]'hsz1 = (a.extract s e)[i]'hsz2
    rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
    exact ByteArray.getElem_append_left (by omega)

theorem byteArray_extract_append_right (a b : ByteArray) (s e : Nat) (hs : a.size ≤ s) :
    (a ++ b).extract s e = b.extract (s - a.size) (e - a.size) := by
  apply ByteArray.ext
  apply Array.ext
  · change ((a ++ b).extract s e).size = (b.extract (s - a.size) (e - a.size)).size
    simp [ByteArray.size_extract, ByteArray.size_append]; omega
  · intro i hi1 hi2
    have hsz1 : i < ((a ++ b).extract s e).size := hi1
    have hsz2 : i < (b.extract (s - a.size) (e - a.size)).size := hi2
    have hi : i < min (e - a.size) b.size - (s - a.size) := by
      simp [ByteArray.size_extract] at hsz2; omega
    change ((a ++ b).extract s e)[i]'hsz1 = (b.extract (s - a.size) (e - a.size))[i]'hsz2
    rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
    rw [ByteArray.getElem_append_right (by omega)]
    congr 1; omega

theorem argOnNBytesOfInstr_le (instr : Operation .EVM) : argOnNBytesOfInstr instr ≤ 32 := by
  cases instr <;> simp [argOnNBytesOfInstr]
  rename_i p; cases p <;> simp

theorem decode_append_left (a b : ByteArray) (pc : UInt256)
    (hbound : pc.toNat + 33 ≤ a.size) (hsmall : a.size < 2 ^ 64) :
    decode (a ++ b) pc = decode a pc := by
  unfold decode
  rw [byteArray_get?_append_left a b pc.toNat (by omega)]
  cases h : (a.get? pc.toNat >>= EvmYul.EVM.parseInstr) with
  | none => rfl
  | some instr =>
    simp only [Bind.bind, Option.bind]
    have hw := argOnNBytesOfInstr_le instr
    split
    · rfl
    · congr 2
      unfold ByteArray.extract'
      have hb1 : pc.toNat.succ < 2 ^ 64 := by omega
      have hb2 : pc.toNat.succ + argOnNBytesOfInstr instr < 2 ^ 64 := by omega
      simp only [hb1, hb2, decide_true, Bool.and_self, ite_true]
      rw [byteArray_extract_append_left a b _ _ (by omega)]

theorem decode_append_right (a b : ByteArray) (pc : UInt256)
    (hge : a.size ≤ pc.toNat) (hsmall : pc.toNat + 33 < 2 ^ 64) :
    decode (a ++ b) pc = decode b (UInt256.ofNat (pc.toNat - a.size)) := by
  have hpcSub : (UInt256.ofNat (pc.toNat - a.size)).toNat = pc.toNat - a.size := by
    change (BitVec.ofNat 256 (pc.toNat - a.size)).toNat = pc.toNat - a.size
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold decode
  rw [hpcSub, byteArray_get?_append_right a b pc.toNat hge]
  cases h : (b.get? (pc.toNat - a.size) >>= EvmYul.EVM.parseInstr) with
  | none => rfl
  | some instr =>
    simp only [Bind.bind, Option.bind]
    have hw := argOnNBytesOfInstr_le instr
    split
    · rfl
    · congr 2
      unfold ByteArray.extract'
      have hb1 : pc.toNat.succ < 2 ^ 64 := by omega
      have hb2 : pc.toNat.succ + argOnNBytesOfInstr instr < 2 ^ 64 := by omega
      have hb3 : (pc.toNat - a.size).succ < 2 ^ 64 := by omega
      have hb4 : (pc.toNat - a.size).succ + argOnNBytesOfInstr instr < 2 ^ 64 := by omega
      simp only [hb1, hb2, hb3, hb4, decide_true, Bool.and_self, ite_true]
      rw [byteArray_extract_append_right a b _ _ (by omega)]
      have h1 : pc.toNat.succ - a.size = (pc.toNat - a.size).succ := by omega
      have h2 : pc.toNat.succ + argOnNBytesOfInstr instr - a.size =
          (pc.toNat - a.size).succ + argOnNBytesOfInstr instr := by omega
      rw [h1, h2]

/-- Total byte width of a `List SymOp`. -/
def blockWidth : List SymOp → Nat
  | [] => 0
  | op :: rest => op.pcDelta + blockWidth rest

theorem checkCode_append_left (a b : ByteArray) (pc : Nat) (ops : List SymOp)
    (hbound : pc + blockWidth ops + 33 ≤ a.size) (hsmall : a.size < 2 ^ 64) :
    checkCode (a ++ b) pc ops = checkCode a pc ops := by
  induction ops generalizing pc with
  | nil => rfl
  | cons op rest ih =>
    simp only [checkCode, blockWidth] at hbound ⊢
    have hpcToNat : (UInt256.ofNat pc).toNat = pc := by
      change (BitVec.ofNat 256 pc).toNat = pc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [decode_append_left a b (UInt256.ofNat pc) (by rw [hpcToNat]; omega) hsmall]
    rw [ih (pc + op.pcDelta) (by omega)]

theorem checkCode_append_right (a b : ByteArray) (pc : Nat) (ops : List SymOp)
    (hge : a.size ≤ pc) (hsmall : pc + blockWidth ops + 33 < 2 ^ 64) :
    checkCode (a ++ b) pc ops = checkCode b (pc - a.size) ops := by
  induction ops generalizing pc with
  | nil => rfl
  | cons op rest ih =>
    simp only [checkCode, blockWidth] at hsmall ⊢
    have hpcToNat : (UInt256.ofNat pc).toNat = pc := by
      change (BitVec.ofNat 256 pc).toNat = pc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [decode_append_right a b (UInt256.ofNat pc) (by rw [hpcToNat]; omega) (by rw [hpcToNat]; omega)]
    rw [hpcToNat]
    have hnext : pc + op.pcDelta - a.size = pc - a.size + op.pcDelta := by omega
    rw [ih (pc + op.pcDelta) (by omega) (by omega), hnext]

end Bridge.Subroutines.BytecodeSlice
