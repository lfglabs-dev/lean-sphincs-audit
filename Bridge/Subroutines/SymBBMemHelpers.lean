import Bridge.Subroutines.SymBBSound

namespace Bridge.Subroutines.SymBBMemHelpers

open EvmYul Bridge.Subroutines.SymBB

def offsetMask : UInt256 :=
  ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩

theorem execSymOps_append (env : ExecutionEnv .EVM) (ops1 ops2 : List SymOp) (st : SymState) :
    execSymOps env st (ops1 ++ ops2) = (execSymOps env st ops1).bind (fun st' => execSymOps env st' ops2) := by
  induction ops1 generalizing st with
  | nil => simp [execSymOps]
  | cons op rest ih =>
    simp only [List.cons_append, execSymOps]
    cases op.step env st <;> simp [ih]

theorem machineState_M_eq_self (aw off sz : Nat) (h : sz = 0 ∨ off + sz ≤ aw * 32) :
    MachineState.M aw off sz = aw := by
  rcases h with rfl | h
  · simp [MachineState.M]
  · cases sz with
    | zero => simp [MachineState.M]
    | succ sz =>
      simp only [MachineState.M]
      have : (off + (sz + 1) + 31) / 32 ≤ aw := by omega
      exact Nat.max_eq_left this

theorem memExpGas_self (aw : Nat) : memExpGas aw aw = 0 := by
  simp [memExpGas]

private theorem nat_of_word (a : UInt256) : a.toNat < 2 ^ 256 := a.toBitVec.isLt

private theorem word_of_nat (n : Nat) (h : n < 2 ^ 256) : (⟨BitVec.ofNat 256 n⟩ : UInt256).toNat = n := by
  show (BitVec.ofNat 256 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem eq_of_toNat {a b : UInt256} (h : a.toNat = b.toNat) : a = b :=
  UInt256.ext (BitVec.eq_of_toNat_eq h)

theorem byteAt_0x283a_cases (x : UInt256) :
    (UInt256.byteAt (UInt256.land x ⟨1⟩) offsetMask = ⟨0x28⟩ ∨
      UInt256.byteAt (UInt256.land x ⟨1⟩) offsetMask = ⟨0x3a⟩) ∧
    (UInt256.byteAt (UInt256.land x ⟨1⟩) offsetMask).toNat ≤ 0x3a := by
  have hmod : x.toNat % 2 = 0 ∨ x.toNat % 2 = 1 := Nat.mod_two_eq_zero_or_one x.toNat
  rcases hmod with h0 | h1
  · have hbit : UInt256.land x ⟨1⟩ = ⟨0⟩ := by
      apply eq_of_toNat
      show (BitVec.ofFin (Fin.land x.val (UInt256.mk (BitVec.ofNat 256 1)).val)).toNat = 0
      rw [BitVec.toNat_ofFin]
      have : (UInt256.mk (BitVec.ofNat 256 1)).val = (1 : Fin (2 ^ 256)) := rfl
      rw [this]
      show ((x.val : Nat) &&& 1) % 2 ^ 256 = 0
      rw [Nat.and_one_is_mod, show (x.val : Nat) = x.toNat from rfl, h0, Nat.zero_mod]
    rw [hbit]
    have hb : UInt256.byteAt ⟨0⟩ offsetMask = ⟨0x28⟩ := by
      apply eq_of_toNat
      unfold UInt256.byteAt
      have hnot : ¬ (⟨0⟩ : UInt256) > ⟨31⟩ := by decide
      simp only [hnot, ite_false]
      show ((offsetMask >>> ⟨(31 - (⟨0⟩ : UInt256).toNat) * 8⟩) &&& ⟨255⟩).toNat =
        (⟨BitVec.ofNat 256 0x28⟩ : UInt256).toNat
      rw [word_of_nat 0x28 (by decide)]
      decide
    exact ⟨Or.inl hb, by rw [hb]; decide⟩
  · have hbit : UInt256.land x ⟨1⟩ = ⟨1⟩ := by
      apply eq_of_toNat
      show (BitVec.ofFin (Fin.land x.val (UInt256.mk (BitVec.ofNat 256 1)).val)).toNat = 1
      rw [BitVec.toNat_ofFin]
      have : (UInt256.mk (BitVec.ofNat 256 1)).val = (1 : Fin (2 ^ 256)) := rfl
      rw [this]
      show ((x.val : Nat) &&& 1) % 2 ^ 256 = 1
      rw [Nat.and_one_is_mod, show (x.val : Nat) = x.toNat from rfl, h1, Nat.mod_eq_of_lt (by decide)]
    rw [hbit]
    have hb : UInt256.byteAt ⟨1⟩ offsetMask = ⟨0x3a⟩ := by
      apply eq_of_toNat
      unfold UInt256.byteAt
      have hnot : ¬ (⟨1⟩ : UInt256) > ⟨31⟩ := by decide
      simp only [hnot, ite_false]
      show ((offsetMask >>> ⟨(31 - (⟨1⟩ : UInt256).toNat) * 8⟩) &&& ⟨255⟩).toNat =
        (⟨BitVec.ofNat 256 0x3a⟩ : UInt256).toNat
      rw [word_of_nat 0x3a (by decide)]
      decide
    exact ⟨Or.inr hb, by rw [hb]; decide⟩

end Bridge.Subroutines.SymBBMemHelpers

