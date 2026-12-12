import Bridge.Subroutines.XReachesDispatcherFull

/-!
# Certified `EvmYul.EVM.X` Invalid-ABI Revert Paths (`Bridge.Subroutines.XReachesDispatcherReverts`)

Completes the two-sided dispatcher characterization over `EvmYul.EVM.X` by proving all five
remaining ABI-validation revert paths (`0x0053`, `0x0071`, `0x007c`, `0x0091`, `0x009d`)
jump to `0x00a6` (`REVERT(0, 0)`) and revert with `ByteArray.empty` within `≤ 274` Cancun gas.
-/

namespace Bridge.Subroutines.XReachesDispatcherReverts

open EvmYul EvmYul.EVM EvmYul.EVM.Proof
open Bridge.Subroutines.SymBB
open Bridge.Subroutines.SymBBSound
open Bridge.Subroutines.XReachesOps
open Bridge.Subroutines.XReachesDispatcherProof
open Bridge.Subroutines.XReachesDispatcherFull

private abbrev dispCode : ByteArray := Bridge.Artifact.deployedBytecode

private theorem decodeAt_of_code_pc {s : EVM.State} {p : UInt256}
    {op : Operation .EVM × Option (UInt256 × ℕ)}
    (hc : s.executionEnv.code = dispCode) (hp : s.pc = p)
    (h : decode dispCode p = some op) : decodeAt s = op := by
  unfold decodeAt
  rw [hc, hp, h]
  rfl

private theorem uint256_sub_toNat (x : UInt256) (k : Nat) (hk : k ≤ x.toNat) :
    (x - UInt256.ofNat k).toNat = x.toNat - k := by
  have hx : x.toNat < 2 ^ 256 := x.toBitVec.isLt
  have h1 : (UInt256.ofNat k).toNat = k := by
    change (BitVec.ofNat 256 k).toNat = k
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change (x.toBitVec - (UInt256.ofNat k).toBitVec).toNat = x.toNat - k
  rw [BitVec.toNat_sub_of_le (by change (UInt256.ofNat k).toNat ≤ x.toNat; omega)]
  exact congrArg (x.toNat - ·) h1

/-- **Case 4 (`calldata.size < 164` after valid selector and `weiValue = 0`)**:
    reverts at `0x00a6` with `ByteArray.empty` in `122` gas. -/
theorem X_short_abi_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = dispCode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hmem : s0.memory = ByteArray.empty)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hsz4 : 4 ≤ s0.executionEnv.calldata.size)
    (hszLt164 : s0.executionEnv.calldata.size < 164)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 122 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 34) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 122 := by
  obtain ⟨s5, hpre, henv5, hacc5, hsub5, hret5, hpc5, hst5, haw5, hmem5, hg5⟩ :=
    X_dispatcher_prefix_to_0x0029 (validJumps := validJumps) (fuel := fuel + 12)
      hcode hpc hstack haw hmem (by omega) (by omega) hSel hjd11 hjd24 (by omega)
  have hcode5 : s5.executionEnv.code = dispCode := by rw [henv5]; exact hcode
  have hst5' : s5.stack = [⟨0x00a6⟩, ⟨0⟩] := by rw [hst5, hval]
  have hji3 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 11) (pre := s5)
    (decodeAt_of_code_pc (s := s5) hcode5 hpc5 dec_0x0029) hst5' (by simp) (by omega)
  set s6 := (stepPre 10 s5).replaceStackAndIncrPC []
  have hg6 : s6.gasAvailable.toNat = s0.gasAvailable.toNat - 89 := by
    have := uint256_sub_toNat s5.gasAvailable 10 (by omega)
    change (s5.gasAvailable - UInt256.ofNat 10).toNat = _
    omega
  have hpc6 : s6.pc.toNat = 0x002a := by
    simp [s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, hpc5]; decide
  have haw6 : s6.activeWords.toNat = 3 := by
    simp [s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, haw5]
  have hst6 : s6.stack = [] := by
    simp [s6, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
  have hsz5_ge : 4 ≤ s5.executionEnv.calldata.size := by rw [henv5]; exact hsz4
  have hsz5_lt164 : s5.executionEnv.calldata.size < 164 := by rw [henv5]; exact hszLt164
  have hslt1 : UInt256.slt (UInt256.ofNat s5.executionEnv.calldata.size +
      ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc⟩) ⟨0xa0⟩ = ⟨1⟩ := by
    rw [uint256_add_neg4 s5.executionEnv.calldata.size (by omega) (by omega)]
    have h := uint256_slt_ofNat_small (s5.executionEnv.calldata.size - 4) 0xa0 (by omega) (by omega)
    rw [ite_eq_left (by omega)] at h
    exact h
  have hrun2a : execSymOps s6.executionEnv
      { stack := s6.stack, mem := s6.memory, aw := s6.activeWords.toNat, pc := s6.pc.toNat, gas := 0 }
      bb002a = some
      { stack := [⟨0x00a6⟩, ⟨1⟩], mem := s6.memory, aw := 3, pc := 0x0053, gas := 17 } := by
    rw [hst6, hpc6, haw6]
    simp only [bb002a, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true]
    change some ({ stack := [⟨0x00a6⟩, UInt256.slt (UInt256.ofNat s5.executionEnv.calldata.size +
      ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc⟩) ⟨0xa0⟩], mem := s6.memory, aw := 3, pc := 0x0053, gas := 17 } : SymState) = _
    rw [hslt1]
  have hreach2a := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 5)
    (by change checkCode s5.executionEnv.code s6.pc.toNat bb002a = true
        rw [hcode5, hpc6]; exact check_bb002a)
    hrun2a (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s7 : EVM.State :=
    { s6 with
      stack := [⟨0x00a6⟩, ⟨1⟩], memory := s6.memory, activeWords := UInt256.ofNat 3,
      pc := UInt256.ofNat 0x0053, gasAvailable := s6.gasAvailable - UInt256.ofNat 17,
      execLength := s6.execLength + 6 }
  have hg7 : s7.gasAvailable.toNat = s0.gasAvailable.toNat - 106 := by
    have := uint256_sub_toNat s6.gasAvailable 17 (by omega)
    change (s6.gasAvailable - UInt256.ofNat 17).toNat = _
    omega
  have hji4 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 4) (pre := s7)
    (decodeAt_of_code_pc (s := s7) hcode5 rfl dec_0x0053) rfl (by decide) hjda6 (by simp) (by omega)
  set s8 := { stepPre 10 s7 with pc := ⟨0x00a6⟩, stack := [] }
  have hg8 : s8.gasAvailable.toNat = s0.gasAvailable.toNat - 116 := by
    have := uint256_sub_toNat s7.gasAvailable 10 (by omega)
    change (s7.gasAvailable - UInt256.ofNat 10).toNat = _
    omega
  obtain ⟨g, hgX, hgVal⟩ := X_revert_sink_0x00a6 (validJumps := validJumps) (fuel := fuel) (s := s8)
    hcode5 rfl (by omega) (by simp [s8])
  have hfull : XReaches validJumps (fuel + 34) s0 (fuel + 5) s8 :=
    XReaches.trans hpre <|
    XReaches.trans (XReaches.of_stepAt hji3) <|
    XReaches.trans (by simpa [bb002a, s7] using hreach2a) <|
    XReaches.of_stepAt hji4
  rw [hfull.X_eq]
  exact ⟨g, hgX, by omega⟩

/-- Helper: reach `0x0054` (after `weiValue = 0` and `calldatasize ≥ 164`) in `116` gas. -/
theorem X_dispatcher_to_0x0054
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = dispCode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hmem : s0.memory = ByteArray.empty)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hgas : 116 ≤ s0.gasAvailable.toNat) :
    ∃ s8 : EVM.State,
      XReaches validJumps (fuel + 30) s0 (fuel + 1) s8 ∧
      s8.executionEnv = s0.executionEnv ∧
      s8.accountMap = s0.accountMap ∧
      s8.substate = s0.substate ∧
      s8.returnData = s0.returnData ∧
      s8.memory = Bridge.Statement.dispatcherMemory ∧
      s8.pc = ⟨0x0054⟩ ∧
      s8.stack = [] ∧
      s8.activeWords = ⟨3⟩ ∧
      s8.gasAvailable.toNat = s0.gasAvailable.toNat - 116 := by
  obtain ⟨s5, hpre, henv5, hacc5, hsub5, hret5, hpc5, hst5, haw5, hmem5, hg5⟩ :=
    X_dispatcher_prefix_to_0x0029 (validJumps := validJumps) (fuel := fuel + 8)
      hcode hpc hstack haw hmem (by omega) (by omega) hSel hjd11 hjd24 (by omega)
  have hcode5 : s5.executionEnv.code = dispCode := by rw [henv5]; exact hcode
  have hst5' : s5.stack = [⟨0x00a6⟩, ⟨0⟩] := by rw [hst5, hval]
  have hji3 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 7) (pre := s5)
    (decodeAt_of_code_pc (s := s5) hcode5 hpc5 dec_0x0029) hst5' (by simp) (by omega)
  set s6 := (stepPre 10 s5).replaceStackAndIncrPC []
  have hg6 : s6.gasAvailable.toNat = s5.gasAvailable.toNat - 10 :=
    uint256_sub_toNat s5.gasAvailable 10 (by omega)
  have hpc6 : s6.pc.toNat = 0x002a := by
    simp [s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, hpc5]; decide
  have haw6 : s6.activeWords.toNat = 3 := by
    simp [s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, haw5]
  have hslt0 : UInt256.slt (UInt256.ofNat s5.executionEnv.calldata.size +
      ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc⟩) ⟨0xa0⟩ = ⟨0⟩ := by
    have hsz5_ge : 164 ≤ s5.executionEnv.calldata.size := by rw [henv5]; exact hszGe
    have hsz5_lt : s5.executionEnv.calldata.size < 2 ^ 63 := by rw [henv5]; exact hszLt
    rw [uint256_add_neg4 s5.executionEnv.calldata.size (by omega) (by omega)]
    have h := uint256_slt_ofNat_small (s5.executionEnv.calldata.size - 4) 0xa0 (by omega) (by omega)
    rw [ite_eq_right (by omega)] at h
    exact h
  have hrun2a : execSymOps s6.executionEnv
      { stack := s6.stack, mem := s6.memory, aw := s6.activeWords.toNat, pc := s6.pc.toNat, gas := 0 }
      bb002a = some
      { stack := [⟨0x00a6⟩, ⟨0⟩], mem := s6.memory, aw := 3, pc := 0x0053, gas := 17 } := by
    have hst6 : s6.stack = [] := by simp [s6, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst6, hpc6, haw6]
    simp only [bb002a, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true]
    change some ({ stack := [⟨0x00a6⟩, UInt256.slt (UInt256.ofNat s5.executionEnv.calldata.size +
      ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc⟩) ⟨0xa0⟩], mem := s6.memory, aw := 3, pc := 0x0053, gas := 17 } : SymState) = _
    rw [hslt0]
  have hreach2a := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 1)
    (by change checkCode s5.executionEnv.code s6.pc.toNat bb002a = true
        rw [hcode5, hpc6]; exact check_bb002a)
    hrun2a (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s7 : EVM.State :=
    { s6 with
      stack := [⟨0x00a6⟩, ⟨0⟩], memory := s6.memory, activeWords := UInt256.ofNat 3,
      pc := UInt256.ofNat 0x0053, gasAvailable := s6.gasAvailable - UInt256.ofNat 17,
      execLength := s6.execLength + 6 }
  have hg7 : s7.gasAvailable.toNat = s5.gasAvailable.toNat - 27 := by
    have := uint256_sub_toNat s6.gasAvailable 17 (by omega)
    change (s6.gasAvailable - UInt256.ofNat 17).toNat = _; omega
  have hji4 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel) (pre := s7)
    (decodeAt_of_code_pc (s := s7) hcode5 rfl dec_0x0053) rfl (by simp) (by omega)
  set s8 := (stepPre 10 s7).replaceStackAndIncrPC []
  have hg8 : s8.gasAvailable.toNat = s5.gasAvailable.toNat - 37 := by
    have := uint256_sub_toNat s7.gasAvailable 10 (by omega)
    change (s7.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc8 : s8.pc = ⟨0x0054⟩ := by
    simp [s8, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s7]; decide
  have hfull : XReaches validJumps (fuel + 30) s0 (fuel + 1) s8 :=
    XReaches.trans hpre <|
    XReaches.trans (XReaches.of_stepAt hji3) <|
    XReaches.trans (by simpa [bb002a, s7] using hreach2a) <|
    XReaches.of_stepAt hji4
  have hmem8 : s8.memory = Bridge.Statement.dispatcherMemory := by
    simp [s8, s7, s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, hmem5]
  have hsub8 : s8.substate = s0.substate := by
    simp [s8, s7, s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, hsub5]
  have hret8 : s8.returnData = s0.returnData := by
    simp [s8, s7, s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, hret5]
  exact ⟨s8, hfull, henv5, hacc5, hsub8, hret8, hmem8, hpc8, rfl, rfl, by omega⟩

/-- **Case 5 (`relOff > 2^64 - 1`)**: reverts at `0x00a6` with `ByteArray.empty` in `174` gas. -/
theorem X_bad_relOff_bound_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = dispCode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hmem : s0.memory = ByteArray.empty)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hRelOver : 0xffffffffffffffff < (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 174 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 49) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 174 := by
  obtain ⟨s8, hto54, henv8, _, _, _, _, hpc8, hst8, haw8, hg8⟩ :=
    X_dispatcher_to_0x0054 (validJumps := validJumps) (fuel := fuel + 19)
      hcode hpc hstack haw hmem hval hszGe hszLt hSel hjd11 hjd24 (by omega)
  have hcode8 : s8.executionEnv.code = dispCode := by rw [henv8]; exact hcode
  set relOff := uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x84 32)
  set pWord := uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x04 32)
  set m1Word := uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x64 32)
  set m0Word := uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x44 32)
  set rootWord := uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x24 32)
  have hgtRel1 : UInt256.gt relOff ⟨0xffffffffffffffff⟩ = ⟨1⟩ := by
    unfold UInt256.gt
    have hgt : relOff > (⟨0xffffffffffffffff⟩ : UInt256) := by
      change (⟨0xffffffffffffffff⟩ : UInt256).toNat < relOff.toNat
      have hff : (⟨0xffffffffffffffff⟩ : UInt256).toNat = 0xffffffffffffffff := by decide
      rw [hff]; change 0xffffffffffffffff < (uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x84 32)).toNat
      rw [henv8]; exact hRelOver
    rw [decide_eq_true hgt]; rfl
  have hpc8n : s8.pc.toNat = 0x0054 := by rw [hpc8]; decide
  have haw8n : s8.activeWords.toNat = 3 := by rw [haw8]; decide
  have hrun54 : execSymOps s8.executionEnv
      { stack := s8.stack, mem := s8.memory, aw := s8.activeWords.toNat, pc := s8.pc.toNat, gas := 0 }
      bb0054 = some
      { stack := [⟨0x00a6⟩, ⟨1⟩, rootWord, m0Word, m1Word, pWord, relOff],
        mem := s8.memory, aw := 3, pc := 0x0071, gas := 42 } := by
    rw [hst8, hpc8n, haw8n]
    simp only [bb0054, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt relOff ⟨0xffffffffffffffff⟩, rootWord, m0Word, m1Word, pWord, relOff], mem := s8.memory, aw := 3, pc := 0x0071, gas := 42 } : SymState) = _
    rw [hgtRel1]
  have hreach54 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 5)
    (by rw [hcode8, hpc8n]; exact check_bb0054)
    hrun54 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s9 : EVM.State :=
    { s8 with
      stack := [⟨0x00a6⟩, ⟨1⟩, rootWord, m0Word, m1Word, pWord, relOff],
      memory := s8.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x0071,
      gasAvailable := s8.gasAvailable - UInt256.ofNat 42, execLength := s8.execLength + 14 }
  have hg9 : s9.gasAvailable.toNat = s8.gasAvailable.toNat - 42 :=
    uint256_sub_toNat s8.gasAvailable 42 (by omega)
  have hji5 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 4) (pre := s9)
    (decodeAt_of_code_pc (s := s9) hcode8 rfl dec_0x0071) rfl (by decide) hjda6 (by simp) (by omega)
  set s10 := { stepPre 10 s9 with pc := ⟨0x00a6⟩, stack := [rootWord, m0Word, m1Word, pWord, relOff] }
  have hg10 : s10.gasAvailable.toNat = s8.gasAvailable.toNat - 52 := by
    have := uint256_sub_toNat s9.gasAvailable 10 (by omega)
    change (s9.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  obtain ⟨g, hgX, hgVal⟩ := X_revert_sink_0x00a6 (validJumps := validJumps) (fuel := fuel) (s := s10)
    hcode8 rfl (by omega) (by simp [s10])
  have hreachAll : XReaches validJumps (fuel + 49) s0 (fuel + 5) s10 :=
    XReaches.trans hto54 <|
    XReaches.trans (by simpa [bb0054, s9] using hreach54) <|
    XReaches.of_stepAt hji5
  rw [hreachAll.X_eq]
  exact ⟨g, hgX, by omega⟩

/-- **Case 6 (`relOff ≤ 2^64 - 1`, `relOff + 36 > calldata.size`)**:
    reverts at `0x00a6` with `ByteArray.empty` in `204` gas. -/
theorem X_bad_relOff_fit_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = dispCode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hmem : s0.memory = ByteArray.empty)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hRelBound : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff)
    (hRelNoFit : s0.executionEnv.calldata.size < (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 204 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 57) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 204 := by
  obtain ⟨s8, hto54, henv8, _, _, _, _, hpc8, hst8, haw8, hg8⟩ :=
    X_dispatcher_to_0x0054 (validJumps := validJumps) (fuel := fuel + 27)
      hcode hpc hstack haw hmem hval hszGe hszLt hSel hjd11 hjd24 (by omega)
  have hcode8 : s8.executionEnv.code = dispCode := by rw [henv8]; exact hcode
  set relOff := uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x84 32)
  set pWord := uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x04 32)
  set m1Word := uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x64 32)
  set m0Word := uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x44 32)
  set rootWord := uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x24 32)
  have hRelBound8 : relOff.toNat ≤ 0xffffffffffffffff := by
    change (uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ _
    rw [henv8]; exact hRelBound
  have hRelNoFit8 : s8.executionEnv.calldata.size < relOff.toNat + 36 := by
    change s8.executionEnv.calldata.size < (uInt256OfByteArray (s8.executionEnv.calldata.readBytes 0x84 32)).toNat + 36
    rw [henv8]; exact hRelNoFit
  have hgtRel : UInt256.gt relOff ⟨0xffffffffffffffff⟩ = ⟨0⟩ := by
    unfold UInt256.gt
    have hnot : ¬ (relOff > (⟨0xffffffffffffffff⟩ : UInt256)) := by
      change ¬ ((⟨0xffffffffffffffff⟩ : UInt256).toNat < relOff.toNat)
      have hff : (⟨0xffffffffffffffff⟩ : UInt256).toNat = 0xffffffffffffffff := by decide
      omega
    rw [decide_eq_false hnot]; rfl
  have hpc8n : s8.pc.toNat = 0x0054 := by rw [hpc8]; decide
  have haw8n : s8.activeWords.toNat = 3 := by rw [haw8]; decide
  have hrun54 : execSymOps s8.executionEnv
      { stack := s8.stack, mem := s8.memory, aw := s8.activeWords.toNat, pc := s8.pc.toNat, gas := 0 }
      bb0054 = some
      { stack := [⟨0x00a6⟩, ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff],
        mem := s8.memory, aw := 3, pc := 0x0071, gas := 42 } := by
    rw [hst8, hpc8n, haw8n]
    simp only [bb0054, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt relOff ⟨0xffffffffffffffff⟩, rootWord, m0Word, m1Word, pWord, relOff], mem := s8.memory, aw := 3, pc := 0x0071, gas := 42 } : SymState) = _
    rw [hgtRel]
  have hreach54 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 13)
    (by rw [hcode8, hpc8n]; exact check_bb0054)
    hrun54 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s9 : EVM.State :=
    { s8 with
      stack := [⟨0x00a6⟩, ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff],
      memory := s8.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x0071,
      gasAvailable := s8.gasAvailable - UInt256.ofNat 42, execLength := s8.execLength + 14 }
  have hg9 : s9.gasAvailable.toNat = s8.gasAvailable.toNat - 42 :=
    uint256_sub_toNat s8.gasAvailable 42 (by omega)
  have hji5 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 12) (pre := s9)
    (decodeAt_of_code_pc (s := s9) hcode8 rfl dec_0x0071) rfl (by simp) (by omega)
  set s10 := (stepPre 10 s9).replaceStackAndIncrPC [rootWord, m0Word, m1Word, pWord, relOff]
  have hg10 : s10.gasAvailable.toNat = s8.gasAvailable.toNat - 52 := by
    have := uint256_sub_toNat s9.gasAvailable 10 (by omega)
    change (s9.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc10 : s10.pc.toNat = 0x0072 := by
    simp [s10, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s9]; decide
  have haw10 : s10.activeWords.toNat = 3 := by
    simp [s10, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s9]; decide
  have hsltRel0 : UInt256.slt (relOff + ⟨0x23⟩) (UInt256.ofNat s8.executionEnv.calldata.size) = ⟨0⟩ := by
    have hadd : relOff + ⟨0x23⟩ = UInt256.ofNat (relOff.toNat + 35) := uint256_add_ofNat relOff 35
    rw [hadd]
    have hsz8_lt : s8.executionEnv.calldata.size < 2 ^ 63 := by rw [henv8]; exact hszLt
    have h := uint256_slt_ofNat_small (relOff.toNat + 35) s8.executionEnv.calldata.size (by omega) (by omega)
    rw [ite_eq_right (by omega)] at h
    exact h
  have h00 : ((⟨0⟩ : UInt256) == ⟨0⟩) = true := by decide
  have hrun72 : execSymOps s10.executionEnv
      { stack := s10.stack, mem := s10.memory, aw := s10.activeWords.toNat, pc := s10.pc.toNat, gas := 0 }
      bb0072 = some
      { stack := [⟨0x00a6⟩, ⟨1⟩, rootWord, m0Word, m1Word, pWord, relOff],
        mem := s10.memory, aw := 3, pc := 0x007c, gas := 20 } := by
    have hst10 : s10.stack = [rootWord, m0Word, m1Word, pWord, relOff] := by
      simp [s10, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst10, hpc10, haw10]
    simp only [bb0072, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, if (UInt256.slt (relOff + ⟨0x23⟩) (UInt256.ofNat s8.executionEnv.calldata.size) == ⟨0⟩) then ⟨1⟩ else ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff], mem := s10.memory, aw := 3, pc := 0x007c, gas := 20 } : SymState) = _
    rw [hsltRel0, h00]; rfl
  have hreach72 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 5)
    (by change checkCode s8.executionEnv.code s10.pc.toNat bb0072 = true
        rw [hcode8, hpc10]; exact check_bb0072)
    hrun72 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s11 : EVM.State :=
    { s10 with
      stack := [⟨0x00a6⟩, ⟨1⟩, rootWord, m0Word, m1Word, pWord, relOff],
      memory := s10.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x007c,
      gasAvailable := s10.gasAvailable - UInt256.ofNat 20, execLength := s10.execLength + 7 }
  have hg11 : s11.gasAvailable.toNat = s8.gasAvailable.toNat - 72 := by
    have := uint256_sub_toNat s10.gasAvailable 20 (by omega)
    change (s10.gasAvailable - UInt256.ofNat 20).toNat = _; omega
  have hji6 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 4) (pre := s11)
    (decodeAt_of_code_pc (s := s11) hcode8 rfl dec_0x007c) rfl (by decide) hjda6 (by simp) (by omega)
  set s12 := { stepPre 10 s11 with pc := ⟨0x00a6⟩, stack := [rootWord, m0Word, m1Word, pWord, relOff] }
  have hg12 : s12.gasAvailable.toNat = s8.gasAvailable.toNat - 82 := by
    have := uint256_sub_toNat s11.gasAvailable 10 (by omega)
    change (s11.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  obtain ⟨g, hgX, hgVal⟩ := X_revert_sink_0x00a6 (validJumps := validJumps) (fuel := fuel) (s := s12)
    hcode8 rfl (by omega) (by simp [s12])
  have hreachAll : XReaches validJumps (fuel + 57) s0 (fuel + 5) s12 :=
    XReaches.trans hto54 <|
    XReaches.trans (by simpa [bb0054, s9] using hreach54) <|
    XReaches.trans (XReaches.of_stepAt hji5) <|
    XReaches.trans (by simpa [bb0072, s11] using hreach72) <|
    XReaches.of_stepAt hji6
  rw [hreachAll.X_eq]
  exact ⟨g, hgX, by omega⟩

/-- **Case 7 (`sigLen > 2^64 - 1`)**: reverts at `0x00a6` with `ByteArray.empty` in `241` gas. -/
theorem X_bad_sigLen_bound_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = dispCode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hmem : s0.memory = ByteArray.empty)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hRelBound : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff)
    (hRelFit : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 ≤ s0.executionEnv.calldata.size)
    (hLenOver : 0xffffffffffffffff < (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
      ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 241 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 67) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 241 := by
  have hpreApp :=
    X_dispatcher_prefix_to_0x0029 (validJumps := validJumps) (fuel := fuel + 45)
      hcode hpc hstack haw hmem (by omega) (by omega) hSel hjd11 hjd24 (by omega)
  obtain ⟨s5, hpre, henv5, hacc5, hsub5, hret5, hpc5, hst5, haw5, hmem5, hg5⟩ := hpreApp
  have hA : s5.executionEnv.code = dispCode := by rw [henv5]; exact hcode
  have hB : s5.stack = [⟨0x00a6⟩, s5.executionEnv.weiValue] := by rw [henv5]; exact hst5
  have hC : s5.executionEnv.weiValue = ⟨0⟩ := by rw [henv5]; exact hval
  have hD : 164 ≤ s5.executionEnv.calldata.size := by rw [henv5]; exact hszGe
  have hE : s5.executionEnv.calldata.size < 2 ^ 63 := by rw [henv5]; exact hszLt
  have hF : (uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff := by
    rw [henv5]; exact hRelBound
  have hG : (uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 ≤ s5.executionEnv.calldata.size := by
    rw [henv5]; exact hRelFit
  have hH : 119 ≤ s5.gasAvailable.toNat := by rw [hg5]; omega
  have hmidApp :=
    X_dispatcher_mid_0x0029_to_0x007d (validJumps := validJumps) (fuel := fuel + 14)
      hA hpc5 hB haw5 hC hD hE hF hG hH
  obtain ⟨s12, hmid, henv12, _, _, _, _, hpc12, hst12, haw12, hg12⟩ := hmidApp
  have henv12' : s12.executionEnv = s0.executionEnv := henv12.trans henv5
  have hcode12 : s12.executionEnv.code = dispCode := by rw [henv12']; exact hcode
  set relOff := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)
  set pWord := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x04 32)
  set m1Word := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x64 32)
  set m0Word := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x44 32)
  set rootWord := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x24 32)
  set sigLen := uInt256OfByteArray (s12.executionEnv.calldata.readBytes (⟨4⟩ + relOff).toNat 32)
  have hsigLenEq : sigLen = uInt256OfByteArray (s12.executionEnv.calldata.readBytes (relOff + ⟨4⟩).toNat 32) := by
    change uInt256OfByteArray (s12.executionEnv.calldata.readBytes ((⟨4⟩ + relOff).toNat) 32) = _
    rw [uint256_add_comm ⟨4⟩ relOff]
  have hgtLen1 : UInt256.gt sigLen ⟨0xffffffffffffffff⟩ = ⟨1⟩ := by
    unfold UInt256.gt
    have hgt : sigLen > (⟨0xffffffffffffffff⟩ : UInt256) := by
      change (⟨0xffffffffffffffff⟩ : UInt256).toNat < sigLen.toNat
      have hff : (⟨0xffffffffffffffff⟩ : UInt256).toNat = 0xffffffffffffffff := by decide
      rw [hff, hsigLenEq]
      change 0xffffffffffffffff < (uInt256OfByteArray (s12.executionEnv.calldata.readBytes
        ((uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat
      rw [henv12']; exact hLenOver
    rw [decide_eq_true hgt]; rfl
  have hpc12n : s12.pc.toNat = 0x007d := by rw [hpc12]; decide
  have haw12n : s12.activeWords.toNat = 3 := by rw [haw12]; decide
  have hst12' : s12.stack = [rootWord, m0Word, m1Word, pWord, relOff] := by
    rw [hst12]; simp only [rootWord, m0Word, m1Word, pWord, relOff, henv12]
  have hrun7d : execSymOps s12.executionEnv
      { stack := s12.stack, mem := s12.memory, aw := s12.activeWords.toNat, pc := s12.pc.toNat, gas := 0 }
      bb007d = some
      { stack := [⟨0x00a6⟩, ⟨1⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
        mem := s12.memory, aw := 3, pc := 0x0091, gas := 27 } := by
    rw [hst12', hpc12n, haw12n]
    simp only [bb007d, execSymOps, SymOp.step, SymOp.pcDelta, swapStack, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem_cons_succ, List.getElem_cons_zero,
      List.set_cons_succ, List.set_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt sigLen ⟨0xffffffffffffffff⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen], mem := s12.memory, aw := 3, pc := 0x0091, gas := 27 } : SymState) = _
    rw [hgtLen1]
  have hreach7d := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 5)
    (by rw [hcode12, hpc12n]; exact check_bb007d)
    hrun7d (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s13 : EVM.State :=
    { s12 with
      stack := [⟨0x00a6⟩, ⟨1⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
      memory := s12.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x0091,
      gasAvailable := s12.gasAvailable - UInt256.ofNat 27, execLength := s12.execLength + 9 }
  have hg13 : s13.gasAvailable.toNat = s12.gasAvailable.toNat - 27 :=
    uint256_sub_toNat s12.gasAvailable 27 (by omega)
  have hji7 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 4) (pre := s13)
    (decodeAt_of_code_pc (s := s13) hcode12 rfl dec_0x0091) rfl (by decide) hjda6 (by simp) (by omega)
  set s14 := { stepPre 10 s13 with pc := ⟨0x00a6⟩, stack := [relOff, rootWord, m0Word, m1Word, pWord, sigLen] }
  have hg14 : s14.gasAvailable.toNat = s12.gasAvailable.toNat - 37 := by
    have := uint256_sub_toNat s13.gasAvailable 10 (by omega)
    change (s13.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  obtain ⟨g, hgX, hgVal⟩ := X_revert_sink_0x00a6 (validJumps := validJumps) (fuel := fuel) (s := s14)
    hcode12 rfl (by omega) (by simp [s14])
  have hreachAll : XReaches validJumps (fuel + 67) s0 (fuel + 5) s14 :=
    XReaches.trans hpre <|
    XReaches.trans hmid <|
    XReaches.trans (by simpa [bb007d, s13] using hreach7d) <|
    XReaches.of_stepAt hji7
  rw [hreachAll.X_eq]
  exact ⟨g, hgX, by omega⟩

/-- **Case 8 (`sigLen ≤ 2^64 - 1`, `relOff + 36 + sigLen > calldata.size`)**:
    reverts at `0x00a6` with `ByteArray.empty` in `274` gas. -/
theorem X_bad_sigLen_fit_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = dispCode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hmem : s0.memory = ByteArray.empty)
    (hval : s0.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hRelBound : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff)
    (hRelFit : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 ≤ s0.executionEnv.calldata.size)
    (hLenBound : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
      ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤ 0xffffffffffffffff)
    (hLenNoFit : s0.executionEnv.calldata.size <
      (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 +
      (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
        ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 274 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 77) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 274 := by
  have hpreApp :=
    X_dispatcher_prefix_to_0x0029 (validJumps := validJumps) (fuel := fuel + 55)
      hcode hpc hstack haw hmem (by omega) (by omega) hSel hjd11 hjd24 (by omega)
  obtain ⟨s5, hpre, henv5, hacc5, hsub5, hret5, hpc5, hst5, haw5, hmem5, hg5⟩ := hpreApp
  have hmidApp :=
    X_dispatcher_mid_0x0029_to_0x007d (validJumps := validJumps) (fuel := fuel + 24)
      (by rw [henv5]; exact hcode) hpc5 (by rw [henv5]; exact hst5) haw5
      (by rw [henv5]; exact hval) (by rw [henv5]; exact hszGe) (by rw [henv5]; exact hszLt)
      (by rw [henv5]; exact hRelBound) (by rw [henv5]; exact hRelFit)
      (by rw [hg5]; omega)
  obtain ⟨s12, hmid, henv12, _, _, _, _, hpc12, hst12, haw12, hg12⟩ := hmidApp
  have henv12' : s12.executionEnv = s0.executionEnv := henv12.trans henv5
  have hcode12 : s12.executionEnv.code = dispCode := by rw [henv12']; exact hcode
  set relOff := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)
  set pWord := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x04 32)
  set m1Word := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x64 32)
  set m0Word := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x44 32)
  set rootWord := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x24 32)
  set sigLen := uInt256OfByteArray (s12.executionEnv.calldata.readBytes (⟨4⟩ + relOff).toNat 32)
  have hsigLenEq : sigLen = uInt256OfByteArray (s12.executionEnv.calldata.readBytes (relOff + ⟨4⟩).toNat 32) := by
    change uInt256OfByteArray (s12.executionEnv.calldata.readBytes ((⟨4⟩ + relOff).toNat) 32) = _
    rw [uint256_add_comm ⟨4⟩ relOff]
  have hRelBound12 : relOff.toNat ≤ 0xffffffffffffffff := by
    change (uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ _
    rw [henv12']; exact hRelBound
  have hLenBound12 : sigLen.toNat ≤ 0xffffffffffffffff := by
    rw [hsigLenEq]
    change (uInt256OfByteArray (s12.executionEnv.calldata.readBytes
      ((uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤ _
    rw [henv12']; exact hLenBound
  have hgtLen : UInt256.gt sigLen ⟨0xffffffffffffffff⟩ = ⟨0⟩ := by
    unfold UInt256.gt
    have hnot : ¬ (sigLen > (⟨0xffffffffffffffff⟩ : UInt256)) := by
      change ¬ ((⟨0xffffffffffffffff⟩ : UInt256).toNat < sigLen.toNat)
      have hff : (⟨0xffffffffffffffff⟩ : UInt256).toNat = 0xffffffffffffffff := by decide
      omega
    rw [decide_eq_false hnot]; rfl
  have hpc12n : s12.pc.toNat = 0x007d := by rw [hpc12]; decide
  have haw12n : s12.activeWords.toNat = 3 := by rw [haw12]; decide
  have hst12' : s12.stack = [rootWord, m0Word, m1Word, pWord, relOff] := by
    rw [hst12]; simp only [rootWord, m0Word, m1Word, pWord, relOff, henv12]
  have hrun7d : execSymOps s12.executionEnv
      { stack := s12.stack, mem := s12.memory, aw := s12.activeWords.toNat, pc := s12.pc.toNat, gas := 0 }
      bb007d = some
      { stack := [⟨0x00a6⟩, ⟨0⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
        mem := s12.memory, aw := 3, pc := 0x0091, gas := 27 } := by
    rw [hst12', hpc12n, haw12n]
    simp only [bb007d, execSymOps, SymOp.step, SymOp.pcDelta, swapStack, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem_cons_succ, List.getElem_cons_zero,
      List.set_cons_succ, List.set_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt sigLen ⟨0xffffffffffffffff⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen], mem := s12.memory, aw := 3, pc := 0x0091, gas := 27 } : SymState) = _
    rw [hgtLen]
  have hreach7d := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 15)
    (by rw [hcode12, hpc12n]; exact check_bb007d)
    hrun7d (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s13 : EVM.State :=
    { s12 with
      stack := [⟨0x00a6⟩, ⟨0⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
      memory := s12.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x0091,
      gasAvailable := s12.gasAvailable - UInt256.ofNat 27, execLength := s12.execLength + 9 }
  have hg13 : s13.gasAvailable.toNat = s12.gasAvailable.toNat - 27 :=
    uint256_sub_toNat s12.gasAvailable 27 (by omega)
  have hji7 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 14) (pre := s13)
    (decodeAt_of_code_pc (s := s13) hcode12 rfl dec_0x0091) rfl (by simp) (by omega)
  set s14 := (stepPre 10 s13).replaceStackAndIncrPC [relOff, rootWord, m0Word, m1Word, pWord, sigLen]
  have hg14 : s14.gasAvailable.toNat = s12.gasAvailable.toNat - 37 := by
    have := uint256_sub_toNat s13.gasAvailable 10 (by omega)
    change (s13.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc14 : s14.pc.toNat = 0x0092 := by
    simp [s14, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s13]; decide
  have haw14 : s14.activeWords.toNat = 3 := by
    simp [s14, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s13]; decide
  have hgtFit1 : UInt256.gt ((relOff + sigLen) + ⟨0x24⟩) (UInt256.ofNat s12.executionEnv.calldata.size) = ⟨1⟩ := by
    have hsumToNat : ((relOff + sigLen) + (⟨0x24⟩ : UInt256)).toNat = relOff.toNat + sigLen.toNat + 36 :=
      uint256_add_add36_toNat relOff sigLen hRelBound12 hLenBound12
    have hLenNoFit12 : s12.executionEnv.calldata.size < relOff.toNat + 36 + sigLen.toNat := by
      rw [hsigLenEq]
      change s12.executionEnv.calldata.size <
        (uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 +
        (uInt256OfByteArray (s12.executionEnv.calldata.readBytes
          ((uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat
      rw [henv12']; exact hLenNoFit
    have hsz12_lt : s12.executionEnv.calldata.size < 2 ^ 63 := by rw [henv12']; exact hszLt
    unfold UInt256.gt
    have hgt : (relOff + sigLen) + ⟨0x24⟩ > UInt256.ofNat s12.executionEnv.calldata.size := by
      change (UInt256.ofNat s12.executionEnv.calldata.size).toNat < ((relOff + sigLen) + ⟨0x24⟩).toNat
      have hcd : (UInt256.ofNat s12.executionEnv.calldata.size).toNat = s12.executionEnv.calldata.size := by
        change (BitVec.ofNat 256 s12.executionEnv.calldata.size).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hcd, hsumToNat]; omega
    rw [decide_eq_true hgt]; rfl
  have hrun92 : execSymOps s14.executionEnv
      { stack := s14.stack, mem := s14.memory, aw := s14.activeWords.toNat, pc := s14.pc.toNat, gas := 0 }
      bb0092 = some
      { stack := [⟨0x00a6⟩, ⟨1⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
        mem := s14.memory, aw := 3, pc := 0x009d, gas := 23 } := by
    have hst14 : s14.stack = [relOff, rootWord, m0Word, m1Word, pWord, sigLen] := by
      simp [s14, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst14, hpc14, haw14]
    simp only [bb0092, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt ((relOff + sigLen) + ⟨0x24⟩) (UInt256.ofNat s12.executionEnv.calldata.size), relOff, rootWord, m0Word, m1Word, pWord, sigLen], mem := s14.memory, aw := 3, pc := 0x009d, gas := 23 } : SymState) = _
    rw [hgtFit1]
  have hreach92 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 6)
    (by change checkCode s12.executionEnv.code s14.pc.toNat bb0092 = true
        rw [hcode12, hpc14]; exact check_bb0092)
    hrun92 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s15 : EVM.State :=
    { s14 with
      stack := [⟨0x00a6⟩, ⟨1⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
      memory := s14.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x009d,
      gasAvailable := s14.gasAvailable - UInt256.ofNat 23, execLength := s14.execLength + 8 }
  have hg15 : s15.gasAvailable.toNat = s12.gasAvailable.toNat - 60 := by
    have := uint256_sub_toNat s14.gasAvailable 23 (by omega)
    change (s14.gasAvailable - UInt256.ofNat 23).toNat = _; omega
  have hji8 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 5) (pre := s15)
    (decodeAt_of_code_pc (s := s15) hcode12 rfl dec_0x009d) rfl (by decide) hjda6 (by simp) (by omega)
  set s16 := { stepPre 10 s15 with pc := ⟨0x00a6⟩, stack := [relOff, rootWord, m0Word, m1Word, pWord, sigLen] }
  have hg16 : s16.gasAvailable.toNat = s12.gasAvailable.toNat - 70 := by
    have := uint256_sub_toNat s15.gasAvailable 10 (by omega)
    change (s15.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  obtain ⟨g, hgX, hgVal⟩ := X_revert_sink_0x00a6 (validJumps := validJumps) (fuel := fuel + 1) (s := s16)
    hcode12 rfl (by omega) (by simp [s16])
  have hreachAll : XReaches validJumps (fuel + 77) s0 (fuel + 6) s16 :=
    XReaches.trans hpre <|
    XReaches.trans hmid <|
    XReaches.trans (by simpa [bb007d, s13] using hreach7d) <|
    XReaches.trans (XReaches.of_stepAt hji7) <|
    XReaches.trans (by simpa [bb0092, s15] using hreach92) <|
    XReaches.of_stepAt hji8
  rw [hreachAll.X_eq]
  exact ⟨g, hgX, by omega⟩

end Bridge.Subroutines.XReachesDispatcherReverts
