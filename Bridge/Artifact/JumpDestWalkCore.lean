import Bridge.Artifact.Bytecode
import Bridge.Subroutines.BytecodeSlice
import EvmYul.EVM.JumpdestTotal

open EvmYul EvmYul.EVM Bridge.Subroutines.BytecodeSlice

namespace Bridge.Artifact.JumpDestWalkCore

def walkWindow (lit : ByteArray) (base pc steps : Nat) (acc : Array UInt256) :
    Option (Nat × Array UInt256) :=
  match steps with
  | 0 => some (pc, acc)
  | steps' + 1 =>
    if _h : base ≤ pc ∧ pc < base + lit.size then
      let op := lit.data[pc - base]!
      let acc' := if op == 0x5b then acc.push (UInt256.ofNat pc) else acc
      walkWindow lit base (nextPcAfterOp op pc) steps' acc'
    else
      none

theorem collect_step_get (c : ByteArray) (pc fuel : Nat) (acc : Array UInt256) (op : UInt8)
    (h : c.get? pc = some op) :
    collectJumpdestsAux c pc (fuel + 1) acc =
      collectJumpdestsAux c (nextPcAfterOp op pc) fuel
        (if op == 0x5b then acc.push (UInt256.ofNat pc) else acc) := by
  conv_lhs => unfold collectJumpdestsAux
  rw [h]

theorem collectJumpdestsAux_mem_acc (c : ByteArray) (pc fuel : Nat) (acc : Array UInt256)
    {x : UInt256} (hx : x ∈ acc) :
    x ∈ collectJumpdestsAux c pc fuel acc := by
  induction fuel generalizing pc acc with
  | zero => simpa [collectJumpdestsAux] using hx
  | succ fuel ih =>
    unfold collectJumpdestsAux
    cases hget : c.get? pc with
    | none => simpa [hget] using hx
    | some op =>
      by_cases hop : op == 0x5b
      · have := ih (nextPcAfterOp op pc) (acc.push (UInt256.ofNat pc))
          (by simpa [Array.mem_push] using Or.inl hx)
        simpa [hget, hop] using this
      · have := ih (nextPcAfterOp op pc) acc hx
        simpa [hget, hop] using this

theorem walkWindow_sound_acc (pre slice post lit : ByteArray) (base pc steps pc' : Nat)
    (acc0 jds : Array UInt256) (hpre : pre.size = base) (hslice : slice = lit)
    (hw : walkWindow lit base pc steps acc0 = some (pc', jds)) :
    ∀ rem acc,
      collectJumpdestsAux (pre ++ slice ++ post) pc (steps + rem) (acc ++ acc0) =
        collectJumpdestsAux (pre ++ slice ++ post) pc' rem (acc ++ jds) ∧
      ∀ x ∈ jds, x ∈ collectJumpdestsAux (pre ++ slice ++ post) pc (steps + rem) (acc ++ acc0) := by
  induction steps generalizing pc pc' acc0 jds with
  | zero =>
    simp only [walkWindow, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    intro rem acc
    rw [Nat.zero_add]
    exact ⟨rfl, fun x hx => collectJumpdestsAux_mem_acc _ _ _ _
      (by simpa [Array.mem_append] using Or.inr hx)⟩
  | succ steps ih =>
    simp only [walkWindow] at hw
    split at hw
    · next hwin =>
      generalize hop : lit.data[pc - base]! = op at hw
      have hlt : pc - base < lit.size := by omega
      have hget : (pre ++ slice ++ post).get? pc = some op := by
        have hpc : pc < (pre ++ slice).size := by
          rw [ByteArray.size_append, hpre, hslice]; omega
        have hl : (pre ++ slice).get? pc = some op := by
          rw [byteArray_get?_append_right pre slice pc (by omega), hpre, hslice]
          unfold ByteArray.get? ByteArray.get
          simp only [hlt, dite_true]
          apply congrArg some
          show lit.data[pc - base] = op
          rw [← hop, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt,
            Option.getD_some]
        rw [byteArray_get?_append_left (pre ++ slice) post pc hpc, hl]
      intro rem acc
      have hfuel : steps + 1 + rem = steps + rem + 1 := by omega
      have hstep := collect_step_get (pre ++ slice ++ post) pc (steps + rem) (acc ++ acc0) op hget
      set acc0' := if op == 0x5b then acc0.push (UInt256.ofNat pc) else acc0
      have hjoin :
          (if op == 0x5b then (acc ++ acc0).push (UInt256.ofNat pc) else acc ++ acc0) =
            acc ++ acc0' := by
        by_cases hopb : op == 0x5b
        · simp [acc0', hopb]
        · simp [acc0', hopb]
      rw [hfuel, hstep, hjoin]
      exact ih (nextPcAfterOp op pc) pc' acc0' jds hw rem acc
    · simp at hw

theorem walkWindow_sound (pre slice post lit : ByteArray) (base pc steps pc' : Nat)
    (jds : Array UInt256) (hpre : pre.size = base) (hslice : slice = lit)
    (hw : walkWindow lit base pc steps #[] = some (pc', jds)) :
    ∀ rem acc,
      collectJumpdestsAux (pre ++ slice ++ post) pc (steps + rem) acc =
        collectJumpdestsAux (pre ++ slice ++ post) pc' rem (acc ++ jds) ∧
      ∀ x ∈ jds, x ∈ collectJumpdestsAux (pre ++ slice ++ post) pc (steps + rem) acc := by
  intro rem acc
  simpa [Array.append_empty] using
    walkWindow_sound_acc pre slice post lit base pc steps pc' #[] jds hpre hslice hw rem acc

set_option maxRecDepth 1000000 in
private theorem step_00aa :
    walkWindow Bridge.Artifact.dispSliceLit 0 0x00aa 1 #[] =
      some (0x00ab, #[UInt256.ofNat 0x00aa]) := by
  rfl

theorem window_00aa :
    walkWindow Bridge.Artifact.dispSliceLit 0 0x00aa 1 #[] =
      some (0x00ab, #[UInt256.ofNat 0x00aa]) :=
  step_00aa

end Bridge.Artifact.JumpDestWalkCore
