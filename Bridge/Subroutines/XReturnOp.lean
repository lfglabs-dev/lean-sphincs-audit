import Bridge.Subroutines.XReachesOps

open EvmYul EvmYul.EVM EvmYul.EVM.Proof EvmYul.EVM.Proof.Observation

private theorem sub0 (x : UInt256) : x - UInt256.ofNat 0 = x := by
  cases x with | mk bv => change UInt256.mk (bv - BitVec.ofNat 256 0) = UInt256.mk bv; simp

private theorem natId (a : UInt256) : UInt256.ofNat a.toNat = a := by
  cases a with | mk bv => apply UInt256.ext; change BitVec.ofNat 256 bv.toNat = bv; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem C0 (s : EVM.State) : C' s .RETURN = 0 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, GasConstants.Gzero]

theorem X_RETURN_0_32
    {validJumps : Array UInt256} {fuel : Nat} {s : EVM.State} {rest : List UInt256}
    (hdec : decodeAt s = (.RETURN, none))
    (hst : s.stack = ⟨0⟩ :: ⟨32⟩ :: rest)
    (haw : 1 ≤ s.activeWords.toNat)
    (hrest : rest.length ≤ 1024) :
    EVM.X (fuel + 2) validJumps s =
      .ok (.success (afterMachineOp 0 s MachineState.evmReturn ⟨0⟩ ⟨32⟩ rest)
        (s.memory.readWithPadding 0 32)) := by
  let s0 := { s with stack := ⟨0⟩ :: ⟨32⟩ :: rest }
  have hs0 : s0 = s := by
    show { s with stack := ⟨0⟩ :: ⟨32⟩ :: rest } = s
    rw [← hst]
  have hmem : memoryExpansionCost s0 .RETURN = 0 := by
    have hn : UInt256.ofNat s0.activeWords.toNat = s0.activeWords := natId _
    have haw0 : 1 ≤ s0.activeWords.toNat := hs0 ▸ haw
    unfold memoryExpansionCost memoryExpansionCost.μᵢ'
    have h0 : (s0.stack[0]?.getD (⟨0⟩ : UInt256)).toNat = 0 := by simp [s0]
    have h1 : (s0.stack[1]?.getD (⟨0⟩ : UInt256)).toNat = 32 := by simp [s0]
    simp only [h0, h1]
    change Cₘ (UInt256.ofNat (MachineState.M s0.activeWords.toNat 0 32)) - Cₘ s0.activeWords = 0
    simp only [MachineState.M, show (0 + 32 + 31) / 32 = 1 by decide, Nat.max_eq_left haw0, hn]
    exact Nat.sub_self _
  have hZ : Z validJumps .RETURN s = .ok (s, 0) := by
    rw [← hs0]
    simp only [Z, W, hmem, sub0, C0]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind,
      Except.bind, pure, Except.pure, s0, List.length_cons]
    simp [hrest]
  have hZ' : Z validJumps .RETURN s = .ok (s, 0) := hs0 ▸ hZ
  exact Observation.X_RETURN (gasCost := 0) (mid := s) hdec hZ' hst

#print axioms X_RETURN_0_32
