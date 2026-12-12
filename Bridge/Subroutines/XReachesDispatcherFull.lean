import Bridge.Subroutines.XReachesDispatcherProof

/-!
# Complete ABI Dispatcher `EvmYul.EVM.X` Theorems (`Bridge.Subroutines.XReachesDispatcherFull`)

Completes the ABI dispatcher (`0x0000..0x00a9`) over `EvmYul.EVM.X`:
1. `X_dispatcher_prefix_to_0x0029`: for `4 ≤ calldata.size` and selector `= 0xf2fd7e98`,
   reaches `pc = 0x0029` with stack `[0x00a6, weiValue]` in `79` gas.
2. `X_nonzero_weiValue_reverts`: for `weiValue ≠ 0`, reverts with `ByteArray.empty` in `95` gas.
3. `X_valid_abi_reaches_fun_verify`: for `weiValue = 0` and valid ABI calldata, reaches
   `pc = 0x28db` (`fun_verify`) with exact stack `[sigLen, root, m0, m1, P, sigOff]`,
   `activeWords = 3`, and exact gas `222`.
-/

namespace Bridge.Subroutines.XReachesDispatcherFull

open EvmYul EvmYul.EVM EvmYul.EVM.Proof EvmYul.EVM.Proof.Observation
open Bridge.Subroutines.XReachesDispatcher Bridge.Subroutines.XReachesOps
open Bridge.Subroutines.SymBB Bridge.Subroutines.SymBBSound Bridge.Subroutines.BytecodeSlice
open Bridge.Subroutines.XReachesDispatcherProof

set_option maxRecDepth 2000

private abbrev code : ByteArray := Bridge.Artifact.deployedBytecode

private theorem decode_code_disp {pc : UInt256} (h : pc.toNat + 33 ≤ 352) :
    decode code pc = decode Bridge.Artifact.dispSliceLit pc := by
  obtain ⟨rest, hrest⟩ := Bridge.Artifact.deployedBytecode_eq_dispSlice_append
  rw [code, hrest,
      decode_append_left Bridge.Artifact.dispSlice rest pc
        (by rw [Bridge.Artifact.dispSlice_size]; exact h)
        (by rw [Bridge.Artifact.dispSlice_size]; omega),
      Bridge.Artifact.dispSlice_eq_lit]

private theorem dec_0x000d : decode code ⟨0x000d⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x0020 : decode code ⟨0x0020⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
theorem dec_0x0029 : decode code ⟨0x0029⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
theorem dec_0x0053 : decode code ⟨0x0053⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
theorem dec_0x0071 : decode code ⟨0x0071⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
theorem dec_0x007c : decode code ⟨0x007c⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
theorem dec_0x0091 : decode code ⟨0x0091⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
theorem dec_0x009d : decode code ⟨0x009d⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x00a5 : decode code ⟨0x00a5⟩ = some (.JUMP, none) := by
  rw [decode_code_disp (by decide)]; decide

private theorem decodeAt_of_code_pc {s : EVM.State} {p : UInt256}
    {res : Operation .EVM × Option (UInt256 × Nat)}
    (hcode : s.executionEnv.code = code) (hpc : s.pc = p) (hdec : decode code p = some res) :
    decodeAt s = res := by
  unfold decodeAt; rw [hcode, hpc, hdec]; rfl

private theorem uint256_sub_toNat (x : UInt256) (k : Nat) (hk : k ≤ x.toNat) :
    (x - UInt256.ofNat k).toNat = x.toNat - k := by
  cases x with | mk bv =>
  have hlt : k < 2 ^ 256 := Nat.lt_of_le_of_lt hk bv.isLt
  change (bv - BitVec.ofNat 256 k).toNat = bv.toNat - k
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · change (BitVec.ofNat 256 k).toNat ≤ bv.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact hk

/-- **Dispatcher Prefix (`0x0000` -> `0x0029`)**:
    For ANY `calldata` with `4 ≤ calldata.size < 2^256` and selector `= 0xf2fd7e98`,
    `EvmYul.EVM.X` reaches `pc = 0x0029` with stack `[0x00a6, weiValue]`, `activeWords = 3`,
    and exact gas `79` (`32 + 10 + 21 + 10 + 6`). -/
theorem X_dispatcher_prefix_to_0x0029
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = code)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hmem : s0.memory = ByteArray.empty)
    (hge4 : 4 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 256)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hgas : 79 ≤ s0.gasAvailable.toNat) :
    ∃ s5 : EVM.State,
      XReaches validJumps (fuel + 22) s0 (fuel + 1) s5 ∧
      s5.executionEnv = s0.executionEnv ∧
      s5.accountMap = s0.accountMap ∧
      s5.substate = s0.substate ∧
      s5.returnData = s0.returnData ∧
      s5.pc = ⟨0x0029⟩ ∧
      s5.stack = [⟨0x00a6⟩, s0.executionEnv.weiValue] ∧
      s5.activeWords = ⟨3⟩ ∧
      s5.memory = Bridge.Statement.dispatcherMemory ∧
      s5.gasAvailable.toNat = s0.gasAvailable.toNat - 79 := by
  have hlt0 : UInt256.lt (UInt256.ofNat s0.executionEnv.calldata.size) ⟨0x04⟩ = ⟨0⟩ := by
    unfold UInt256.lt
    have hnotLt : ¬ ((UInt256.ofNat s0.executionEnv.calldata.size).toNat < (⟨0x04⟩ : UInt256).toNat) := by
      change ¬ ((BitVec.ofNat 256 s0.executionEnv.calldata.size).toNat < 4)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hszLt]; omega
    have hnot : ¬ (UInt256.ofNat s0.executionEnv.calldata.size < (⟨0x04⟩ : UInt256)) := hnotLt
    rw [decide_eq_false hnot]; rfl
  have h00 : ((⟨0⟩ : UInt256) == ⟨0⟩) = true := by decide
  have hrun0 : execSymOps s0.executionEnv
      { stack := s0.stack, mem := s0.memory, aw := s0.activeWords.toNat, pc := s0.pc.toNat, gas := 0 }
      bb0000 = some
      { stack := [⟨0x0011⟩, ⟨1⟩]
        mem := (⟨0x80⟩ : UInt256).toByteArray.write 0 s0.memory (⟨0x40⟩ : UInt256).toNat 32
        aw := 3, pc := 0x000d, gas := 32 } := by
    rw [hstack, haw, hpc]
    simp only [bb0000, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, hlt0, h00]
    rfl
  have hreach0 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 13)
    (by simpa [hcode, hpc] using check_bb0000) hrun0 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s1 : EVM.State :=
    { s0 with
      stack := [⟨0x0011⟩, ⟨1⟩]
      memory := (⟨0x80⟩ : UInt256).toByteArray.write 0 s0.memory (⟨0x40⟩ : UInt256).toNat 32
      activeWords := UInt256.ofNat 3
      pc := UInt256.ofNat 0x000d
      gasAvailable := s0.gasAvailable - UInt256.ofNat 32
      execLength := s0.execLength + 8 }
  have hg1 : s1.gasAvailable.toNat = s0.gasAvailable.toNat - 32 :=
    uint256_sub_toNat s0.gasAvailable 32 (by omega)
  have hji1 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 12) (pre := s1)
    (decodeAt_of_code_pc (s := s1) hcode rfl dec_0x000d) rfl (by decide) hjd11 (by simp) (by omega)
  set s2 := { stepPre 10 s1 with pc := ⟨0x0011⟩, stack := [] }
  have hg2 : s2.gasAvailable.toNat = s0.gasAvailable.toNat - 42 := by
    have := uint256_sub_toNat s1.gasAvailable 10 (by omega)
    change (s1.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have heq1 : UInt256.eq ⟨0xf2fd7e98⟩
      (UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩) = ⟨1⟩ := by
    rw [hSel]; decide
  have hpc2 : s2.pc.toNat = 0x0011 := rfl
  have haw2 : s2.activeWords.toNat = 3 := rfl
  have h0toNat : (⟨0⟩ : UInt256).toNat = 0 := rfl
  have hrun1 : execSymOps s2.executionEnv
      { stack := s2.stack, mem := s2.memory, aw := s2.activeWords.toNat, pc := s2.pc.toNat, gas := 0 }
      bb0011 = some
      { stack := [⟨0x0024⟩, ⟨1⟩]
        mem := s2.memory, aw := 3, pc := 0x0020, gas := 21 } := by
    rw [hpc2, haw2]
    simp only [bb0011, execSymOps, SymOp.step, SymOp.pcDelta, s2, s1, stepPre, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, h0toNat, heq1]
  have hreach1 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 4)
    (by simpa [s2, s1, hcode, hpc2] using check_bb0011)
    hrun1 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s3 : EVM.State :=
    { s2 with
      stack := [⟨0x0024⟩, ⟨1⟩]
      memory := s2.memory
      activeWords := UInt256.ofNat 3
      pc := UInt256.ofNat 0x0020
      gasAvailable := s2.gasAvailable - UInt256.ofNat 21
      execLength := s2.execLength + 8 }
  have hg3 : s3.gasAvailable.toNat = s0.gasAvailable.toNat - 63 := by
    have := uint256_sub_toNat s2.gasAvailable 21 (by omega)
    change (s2.gasAvailable - UInt256.ofNat 21).toNat = _; omega
  have hji2 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 3) (pre := s3)
    (decodeAt_of_code_pc (s := s3) hcode rfl dec_0x0020) rfl (by decide) hjd24 (by simp) (by omega)
  set s4 := { stepPre 10 s3 with pc := ⟨0x0024⟩, stack := [] }
  have hg4 : s4.gasAvailable.toNat = s0.gasAvailable.toNat - 73 := by
    have := uint256_sub_toNat s3.gasAvailable 10 (by omega)
    change (s3.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc4 : s4.pc.toNat = 0x0024 := rfl
  have haw4 : s4.activeWords.toNat = 3 := rfl
  have hrun2 : execSymOps s4.executionEnv
      { stack := s4.stack, mem := s4.memory, aw := s4.activeWords.toNat, pc := s4.pc.toNat, gas := 0 }
      bb0024 = some
      { stack := [⟨0x00a6⟩, s0.executionEnv.weiValue]
        mem := s4.memory, aw := 3, pc := 0x0029, gas := 6 } := by
    rw [hpc4, haw4]
    simp only [bb0024, execSymOps, SymOp.step, SymOp.pcDelta, s4, s3, s2, s1, stepPre,
      List.length_nil, List.length_cons, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true]
  have hreach2 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel)
    (by simpa [s4, s3, s2, s1, hcode, hpc4] using check_bb0024)
    hrun2 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s5 : EVM.State :=
    { s4 with
      stack := [⟨0x00a6⟩, s0.executionEnv.weiValue]
      memory := s4.memory
      activeWords := UInt256.ofNat 3
      pc := UInt256.ofNat 0x0029
      gasAvailable := s4.gasAvailable - UInt256.ofNat 6
      execLength := s4.execLength + 3 }
  have hg5 : s5.gasAvailable.toNat = s0.gasAvailable.toNat - 79 := by
    have h6 := uint256_sub_toNat s4.gasAvailable 6 (by rw [hg4]; omega)
    change (s4.gasAvailable - UInt256.ofNat 6).toNat = _
    rw [h6, hg4]; omega
  have hfull : XReaches validJumps (fuel + 22) s0 (fuel + 1) s5 :=
    XReaches.trans (by simpa [bb0000, s1] using hreach0) <|
    XReaches.trans (XReaches.of_stepAt hji1) <|
    XReaches.trans (by simpa [bb0011, s3] using hreach1) <|
    XReaches.trans (XReaches.of_stepAt hji2) <|
    (by simpa [bb0024, s5] using hreach2)
  have hmem5 : s5.memory = Bridge.Statement.dispatcherMemory := by
    change s5.memory = (⟨0x80⟩ : UInt256).toByteArray.write 0 ByteArray.empty (⟨0x40⟩ : UInt256).toNat 32
    simp [s5, s4, s3, s2, s1, stepPre, hmem]
  have hsub5 : s5.substate = s0.substate := by simp [s5, s4, s3, s2, s1, stepPre]
  have hret5 : s5.returnData = s0.returnData := by simp [s5, s4, s3, s2, s1, stepPre]
  exact ⟨s5, hfull, rfl, rfl, hsub5, hret5, rfl, rfl, rfl, hmem5, hg5⟩

/-- **Nonzero `weiValue` Revert Theorem**:
    For ANY `calldata` with `4 ≤ calldata.size < 2^256`, selector `= 0xf2fd7e98`, and `weiValue ≠ 0`,
    `EvmYul.EVM.X` halts with `.ok (.revert _ .empty)` charging exactly `95` gas. -/
theorem X_nonzero_weiValue_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = code)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hmem : s0.memory = ByteArray.empty)
    (hge4 : 4 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 256)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hval : s0.executionEnv.weiValue ≠ ⟨0⟩)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjda6 : validJumps.contains ⟨0x00a6⟩ = true)
    (hgas : 95 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 27) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 95 := by
  obtain ⟨s5, hpre, henv, _, _, _, hpc5, hst5, _, _, hg5⟩ :=
    X_dispatcher_prefix_to_0x0029 (validJumps := validJumps) (fuel := fuel + 5)
      hcode hpc hstack haw hmem hge4 hszLt hSel hjd11 hjd24 (by omega)
  have hcode5 : s5.executionEnv.code = code := by rw [henv]; exact hcode
  have hji3 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 4) (pre := s5)
    (decodeAt_of_code_pc (s := s5) hcode5 hpc5 dec_0x0029) hst5
    hval hjda6 (by simp) (by omega)
  set s6 := { stepPre 10 s5 with pc := ⟨0x00a6⟩, stack := [] }
  have hg6 : s6.gasAvailable.toNat = s0.gasAvailable.toNat - 89 := by
    have := uint256_sub_toNat s5.gasAvailable 10 (by omega)
    change (s5.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hrev := X_revert_sink_0x00a6 (validJumps := validJumps) (fuel := fuel) (s := s6)
    hcode5 rfl (by omega) (by simp [s6])
  have hfull : XReaches validJumps (fuel + 27) s0 (fuel + 5) s6 :=
    XReaches.trans hpre (XReaches.of_stepAt hji3)
  rw [hfull.X_eq]
  obtain ⟨g, hgX, hgVal⟩ := hrev
  exact ⟨g, hgX, by omega⟩

theorem uint256_slt_ofNat_small (a b : Nat) (ha : a < 2 ^ 255) (hb : b < 2 ^ 255) :
    UInt256.slt (UInt256.ofNat a) (UInt256.ofNat b) = if a < b then ⟨1⟩ else ⟨0⟩ := by
  have haNat : (UInt256.ofNat a).toNat = a := by
    change (BitVec.ofNat 256 a).toNat = a
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbNat : (UInt256.ofNat b).toNat = b := by
    change (BitVec.ofNat 256 b).toNat = b
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold UInt256.slt UInt256.sltBool
  rw [haNat, hbNat, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hlt : (UInt256.ofNat a < UInt256.ofNat b) ↔ (a < b) := by
    change (UInt256.ofNat a).toNat < (UInt256.ofNat b).toNat ↔ a < b
    rw [haNat, hbNat]
  by_cases h : a < b
  · rw [decide_eq_true (hlt.mpr h)]; simp only [h, ite_true]; rfl
  · rw [decide_eq_false (fun h' => h (hlt.mp h'))]; simp only [h, ite_false]; rfl

theorem uint256_add_comm (a b : UInt256) : a + b = b + a := by
  cases a with | mk av =>
  cases b with | mk bv =>
  change UInt256.mk (av + bv) = UInt256.mk (bv + av)
  congr 1; exact BitVec.add_comm av bv

theorem uint256_add_ofNat (x : UInt256) (k : Nat) :
    x + UInt256.ofNat k = UInt256.ofNat (x.toNat + k) := by
  cases x with | mk bv =>
  change UInt256.mk (bv + BitVec.ofNat 256 k) = UInt256.mk (BitVec.ofNat 256 (bv.toNat + k))
  congr 1; rw [BitVec.ofNat_add]; simp

theorem uint256_add_add36_toNat (a b : UInt256)
    (ha : a.toNat ≤ 0xffffffffffffffff) (hb : b.toNat ≤ 0xffffffffffffffff) :
    ((a + b) + (⟨0x24⟩ : UInt256)).toNat = a.toNat + b.toNat + 36 := by
  cases a with | mk av =>
  cases b with | mk bv =>
  change av.toNat ≤ 0xffffffffffffffff at ha
  change bv.toNat ≤ 0xffffffffffffffff at hb
  change ((av + bv) + BitVec.ofNat 256 36).toNat = av.toNat + bv.toNat + 36
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem uint256_add_neg4 (n : Nat) (hge : 4 ≤ n) (hlt : n < 2 ^ 256) :
    UInt256.ofNat n + ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc⟩ =
      UInt256.ofNat (n - 4) := by
  have hff : (⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc⟩ : UInt256).toNat =
      2 ^ 256 - 4 := by decide
  change UInt256.mk (BitVec.ofNat 256 n + BitVec.ofNat 256 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc) =
    UInt256.mk (BitVec.ofNat 256 (n - 4))
  apply congrArg UInt256.mk
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hffNat : 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc % 2 ^ 256 = 2 ^ 256 - 4 := by
    change (⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc⟩ : UInt256).toNat = _; exact hff
  rw [hffNat, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : n - 4 < 2 ^ 256)]
  have h1 : n + (2 ^ 256 - 4) = (n - 4) + 2 ^ 256 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Mid-dispatcher (`0x0029` -> `0x007d`): checks `weiValue = 0`, `calldatasize ≥ 164`,
    loads `(relOff, P, m1, m0, root)`, checks `relOff ≤ 2^64 - 1` and `relOff + 36 ≤ calldatasize`. -/
theorem X_dispatcher_mid_0x0029_to_0x007d
    {validJumps : Array UInt256} {fuel : Nat} {s5 : EVM.State}
    (hcode : s5.executionEnv.code = code)
    (hpc5 : s5.pc = ⟨0x0029⟩)
    (hst5 : s5.stack = [⟨0x00a6⟩, s5.executionEnv.weiValue])
    (haw5 : s5.activeWords = ⟨3⟩)
    (hval : s5.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s5.executionEnv.calldata.size)
    (hszLt : s5.executionEnv.calldata.size < 2 ^ 63)
    (hRelBound : (uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff)
    (hRelFit : (uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 ≤ s5.executionEnv.calldata.size)
    (hgas : 119 ≤ s5.gasAvailable.toNat) :
    ∃ s12 : EVM.State,
      XReaches validJumps (fuel + 32) s5 (fuel + 1) s12 ∧
      s12.executionEnv = s5.executionEnv ∧
      s12.accountMap = s5.accountMap ∧
      s12.substate = s5.substate ∧
      s12.returnData = s5.returnData ∧
      s12.memory = s5.memory ∧
      s12.pc = ⟨0x007d⟩ ∧
      s12.stack = [uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x24 32),
                   uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x44 32),
                   uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x64 32),
                   uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x04 32),
                   uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x84 32)] ∧
      s12.activeWords = ⟨3⟩ ∧
      s12.gasAvailable.toNat = s5.gasAvailable.toNat - 119 := by
  -- 1. JUMPI false at 0x0029 (10 gas) -> 0x002a
  have hji3 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 30) (pre := s5)
    (decodeAt_of_code_pc (s := s5) hcode hpc5 dec_0x0029) (by rw [hst5, hval]) (by simp) (by omega)
  set s6 := (stepPre 10 s5).replaceStackAndIncrPC []
  have hg6 : s6.gasAvailable.toNat = s5.gasAvailable.toNat - 10 :=
    uint256_sub_toNat s5.gasAvailable 10 (by omega)
  have hpc6 : s6.pc.toNat = 0x002a := by
    simp [s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, hpc5]; decide
  have haw6 : s6.activeWords.toNat = 3 := by
    simp [s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, haw5]
  -- 2. bb002a (17 gas)
  have hslt0 : UInt256.slt (UInt256.ofNat s5.executionEnv.calldata.size +
      ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc⟩) ⟨0xa0⟩ = ⟨0⟩ := by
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
  have hreach2a := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 24)
    (by change checkCode s5.executionEnv.code s6.pc.toNat bb002a = true
        rw [hcode, hpc6]; exact check_bb002a)
    hrun2a (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s7 : EVM.State :=
    { s6 with
      stack := [⟨0x00a6⟩, ⟨0⟩], memory := s6.memory, activeWords := UInt256.ofNat 3,
      pc := UInt256.ofNat 0x0053, gasAvailable := s6.gasAvailable - UInt256.ofNat 17,
      execLength := s6.execLength + 6 }
  have hg7 : s7.gasAvailable.toNat = s5.gasAvailable.toNat - 27 := by
    have := uint256_sub_toNat s6.gasAvailable 17 (by omega)
    change (s6.gasAvailable - UInt256.ofNat 17).toNat = _; omega
  -- 3. JUMPI false at 0x0053 (10 gas) -> 0x0054
  have hji4 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 23) (pre := s7)
    (decodeAt_of_code_pc (s := s7) hcode rfl dec_0x0053) rfl (by simp) (by omega)
  set s8 := (stepPre 10 s7).replaceStackAndIncrPC []
  have hg8 : s8.gasAvailable.toNat = s5.gasAvailable.toNat - 37 := by
    have := uint256_sub_toNat s7.gasAvailable 10 (by omega)
    change (s7.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc8 : s8.pc.toNat = 0x0054 := by
    simp [s8, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s7]; decide
  have haw8 : s8.activeWords.toNat = 3 := by
    simp [s8, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s7]; decide
  -- 4. bb0054 (42 gas)
  set relOff := uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x84 32)
  set pWord := uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x04 32)
  set m1Word := uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x64 32)
  set m0Word := uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x44 32)
  set rootWord := uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x24 32)
  have hgtRel : UInt256.gt relOff ⟨0xffffffffffffffff⟩ = ⟨0⟩ := by
    unfold UInt256.gt
    have hnot : ¬ (relOff > (⟨0xffffffffffffffff⟩ : UInt256)) := by
      change ¬ ((⟨0xffffffffffffffff⟩ : UInt256).toNat < relOff.toNat)
      have hff : (⟨0xffffffffffffffff⟩ : UInt256).toNat = 0xffffffffffffffff := by decide
      omega
    rw [decide_eq_false hnot]; rfl
  have hrun54 : execSymOps s8.executionEnv
      { stack := s8.stack, mem := s8.memory, aw := s8.activeWords.toNat, pc := s8.pc.toNat, gas := 0 }
      bb0054 = some
      { stack := [⟨0x00a6⟩, ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff],
        mem := s8.memory, aw := 3, pc := 0x0071, gas := 42 } := by
    have hst8 : s8.stack = [] := by simp [s8, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst8, hpc8, haw8]
    simp only [bb0054, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt relOff ⟨0xffffffffffffffff⟩, rootWord, m0Word, m1Word, pWord, relOff], mem := s8.memory, aw := 3, pc := 0x0071, gas := 42 } : SymState) = _
    rw [hgtRel]
  have hreach54 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 9)
    (by change checkCode s5.executionEnv.code s8.pc.toNat bb0054 = true
        rw [hcode, hpc8]; exact check_bb0054)
    hrun54 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s9 : EVM.State :=
    { s8 with
      stack := [⟨0x00a6⟩, ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff],
      memory := s8.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x0071,
      gasAvailable := s8.gasAvailable - UInt256.ofNat 42, execLength := s8.execLength + 14 }
  have hg9 : s9.gasAvailable.toNat = s5.gasAvailable.toNat - 79 := by
    have := uint256_sub_toNat s8.gasAvailable 42 (by omega)
    change (s8.gasAvailable - UInt256.ofNat 42).toNat = _; omega
  -- 5. JUMPI false at 0x0071 (10 gas) -> 0x0072
  have hji5 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 8) (pre := s9)
    (decodeAt_of_code_pc (s := s9) hcode rfl dec_0x0071) rfl (by simp) (by omega)
  set s10 := (stepPre 10 s9).replaceStackAndIncrPC [rootWord, m0Word, m1Word, pWord, relOff]
  have hg10 : s10.gasAvailable.toNat = s5.gasAvailable.toNat - 89 := by
    have := uint256_sub_toNat s9.gasAvailable 10 (by omega)
    change (s9.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc10 : s10.pc.toNat = 0x0072 := by
    simp [s10, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s9]; decide
  have haw10 : s10.activeWords.toNat = 3 := by
    simp [s10, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s9]; decide
  -- 6. bb0072 (20 gas)
  have hsltRel : UInt256.slt (relOff + ⟨0x23⟩) (UInt256.ofNat s5.executionEnv.calldata.size) = ⟨1⟩ := by
    have hadd : relOff + ⟨0x23⟩ = UInt256.ofNat (relOff.toNat + 35) := uint256_add_ofNat relOff 35
    rw [hadd]
    have h := uint256_slt_ofNat_small (relOff.toNat + 35) s5.executionEnv.calldata.size (by omega) (by omega)
    have hlt : relOff.toNat + 35 < s5.executionEnv.calldata.size := by omega
    simp only [hlt, ite_true] at h
    exact h
  have h10 : ((⟨1⟩ : UInt256) == ⟨0⟩) = false := by decide
  have hrun72 : execSymOps s10.executionEnv
      { stack := s10.stack, mem := s10.memory, aw := s10.activeWords.toNat, pc := s10.pc.toNat, gas := 0 }
      bb0072 = some
      { stack := [⟨0x00a6⟩, ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff],
        mem := s10.memory, aw := 3, pc := 0x007c, gas := 20 } := by
    have hst10 : s10.stack = [rootWord, m0Word, m1Word, pWord, relOff] := by
      simp [s10, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst10, hpc10, haw10]
    simp only [bb0072, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, if (UInt256.slt (relOff + ⟨0x23⟩) (UInt256.ofNat s5.executionEnv.calldata.size) == ⟨0⟩) then ⟨1⟩ else ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff], mem := s10.memory, aw := 3, pc := 0x007c, gas := 20 } : SymState) = _
    rw [hsltRel, h10]; rfl
  have hreach72 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 1)
    (by change checkCode s5.executionEnv.code s10.pc.toNat bb0072 = true
        rw [hcode, hpc10]; exact check_bb0072)
    hrun72 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s11 : EVM.State :=
    { s10 with
      stack := [⟨0x00a6⟩, ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff],
      memory := s10.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x007c,
      gasAvailable := s10.gasAvailable - UInt256.ofNat 20, execLength := s10.execLength + 7 }
  have hg11 : s11.gasAvailable.toNat = s5.gasAvailable.toNat - 109 := by
    have := uint256_sub_toNat s10.gasAvailable 20 (by omega)
    change (s10.gasAvailable - UInt256.ofNat 20).toNat = _; omega
  -- 7. JUMPI false at 0x007c (10 gas) -> 0x007d
  have hji6 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel) (pre := s11)
    (decodeAt_of_code_pc (s := s11) hcode rfl dec_0x007c) rfl (by simp) (by omega)
  set s12 := (stepPre 10 s11).replaceStackAndIncrPC [rootWord, m0Word, m1Word, pWord, relOff]
  have hg12 : s12.gasAvailable.toNat = s5.gasAvailable.toNat - 119 := by
    have := uint256_sub_toNat s11.gasAvailable 10 (by omega)
    change (s11.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc12 : s12.pc = ⟨0x007d⟩ := by
    simp [s12, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s11]; decide
  have hfull : XReaches validJumps (fuel + 32) s5 (fuel + 1) s12 :=
    XReaches.trans (XReaches.of_stepAt hji3) <|
    XReaches.trans (by simpa [bb002a, s7] using hreach2a) <|
    XReaches.trans (XReaches.of_stepAt hji4) <|
    XReaches.trans (by simpa [bb0054, s9] using hreach54) <|
    XReaches.trans (XReaches.of_stepAt hji5) <|
    XReaches.trans (by simpa [bb0072, s11] using hreach72) <|
    XReaches.of_stepAt hji6
  have hframe12 : s12.substate = s5.substate ∧ s12.returnData = s5.returnData ∧ s12.memory = s5.memory := by
    simp [s12, s11, s10, s9, s8, s7, s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
  exact ⟨s12, hfull, rfl, rfl, hframe12.1, hframe12.2.1, hframe12.2.2, hpc12, rfl, rfl, hg12⟩

/-- Tail-dispatcher (`0x007d` -> `0x28db`): loads `sigLen`, validates `sigLen ≤ 2^64 - 1`
    and `relOff + 36 + sigLen ≤ calldatasize`, and jumps to `fun_verify` (`0x28db`). -/
theorem X_dispatcher_tail_0x007d_to_0x28db
    {validJumps : Array UInt256} {fuel : Nat} {s12 : EVM.State}
    (hcode : s12.executionEnv.code = code)
    (hpc12 : s12.pc = ⟨0x007d⟩)
    (hst12 : s12.stack = [uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x24 32),
                          uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x44 32),
                          uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x64 32),
                          uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x04 32),
                          uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)])
    (haw12 : s12.activeWords = ⟨3⟩)
    (hszLt : s12.executionEnv.calldata.size < 2 ^ 63)
    (hRelBound : (uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff)
    (hLenBound : (uInt256OfByteArray (s12.executionEnv.calldata.readBytes
      ((uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤ 0xffffffffffffffff)
    (hLenFit : (uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 +
      (uInt256OfByteArray (s12.executionEnv.calldata.readBytes
        ((uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤
      s12.executionEnv.calldata.size)
    (hjd28db : validJumps.contains ⟨0x28db⟩ = true)
    (hgas : 90 ≤ s12.gasAvailable.toNat) :
    ∃ sEnd : EVM.State,
      XReaches validJumps (fuel + 25) s12 (fuel + 1) sEnd ∧
      sEnd.executionEnv = s12.executionEnv ∧
      sEnd.accountMap = s12.accountMap ∧
      sEnd.substate = s12.substate ∧
      sEnd.returnData = s12.returnData ∧
      sEnd.memory = s12.memory ∧
      sEnd.pc = ⟨0x28db⟩ ∧
      sEnd.stack = [uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x04 32),
                    uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x24 32),
                    uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x44 32),
                    uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x64 32),
                    (⟨0x24⟩ : UInt256) + uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32),
                    uInt256OfByteArray (s12.executionEnv.calldata.readBytes
                      ((uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)] ∧
      sEnd.activeWords = ⟨3⟩ ∧
      sEnd.gasAvailable.toNat = s12.gasAvailable.toNat - 90 := by
  set relOff := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)
  set pWord := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x04 32)
  set m1Word := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x64 32)
  set m0Word := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x44 32)
  set rootWord := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x24 32)
  set sigLen := uInt256OfByteArray (s12.executionEnv.calldata.readBytes (⟨4⟩ + relOff).toNat 32)
  have haddComm : (⟨4⟩ : UInt256) + relOff = relOff + ⟨4⟩ := uint256_add_comm ⟨4⟩ relOff
  have hsigLenEq : sigLen = uInt256OfByteArray (s12.executionEnv.calldata.readBytes (relOff + ⟨4⟩).toNat 32) := by
    change uInt256OfByteArray (s12.executionEnv.calldata.readBytes ((⟨4⟩ + relOff).toNat) 32) = _
    rw [haddComm]
  have hgtLen : UInt256.gt sigLen ⟨0xffffffffffffffff⟩ = ⟨0⟩ := by
    unfold UInt256.gt
    have hnot : ¬ (sigLen > (⟨0xffffffffffffffff⟩ : UInt256)) := by
      change ¬ ((⟨0xffffffffffffffff⟩ : UInt256).toNat < sigLen.toNat)
      have hff : (⟨0xffffffffffffffff⟩ : UInt256).toNat = 0xffffffffffffffff := by decide
      rw [hsigLenEq]; omega
    rw [decide_eq_false hnot]; rfl
  have hpc12n : s12.pc.toNat = 0x007d := by rw [hpc12]; decide
  have haw12n : s12.activeWords.toNat = 3 := by rw [haw12]; decide
  have hrun7d : execSymOps s12.executionEnv
      { stack := s12.stack, mem := s12.memory, aw := s12.activeWords.toNat, pc := s12.pc.toNat, gas := 0 }
      bb007d = some
      { stack := [⟨0x00a6⟩, ⟨0⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
        mem := s12.memory, aw := 3, pc := 0x0091, gas := 27 } := by
    rw [hst12, hpc12n, haw12n]
    simp only [bb007d, execSymOps, SymOp.step, SymOp.pcDelta, swapStack, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem_cons_succ, List.getElem_cons_zero,
      List.set_cons_succ, List.set_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt sigLen ⟨0xffffffffffffffff⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen], mem := s12.memory, aw := 3, pc := 0x0091, gas := 27 } : SymState) = _
    rw [hgtLen]
  have hreach7d := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 15)
    (by rw [hcode, hpc12n]; exact check_bb007d)
    hrun7d (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s13 : EVM.State :=
    { s12 with
      stack := [⟨0x00a6⟩, ⟨0⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
      memory := s12.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x0091,
      gasAvailable := s12.gasAvailable - UInt256.ofNat 27, execLength := s12.execLength + 9 }
  have hg13 : s13.gasAvailable.toNat = s12.gasAvailable.toNat - 27 :=
    uint256_sub_toNat s12.gasAvailable 27 (by omega)
  have hji7 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 14) (pre := s13)
    (decodeAt_of_code_pc (s := s13) hcode rfl dec_0x0091) rfl (by simp) (by omega)
  set s14 := (stepPre 10 s13).replaceStackAndIncrPC [relOff, rootWord, m0Word, m1Word, pWord, sigLen]
  have hg14 : s14.gasAvailable.toNat = s12.gasAvailable.toNat - 37 := by
    have := uint256_sub_toNat s13.gasAvailable 10 (by omega)
    change (s13.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc14 : s14.pc.toNat = 0x0092 := by
    simp [s14, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s13]; decide
  have haw14 : s14.activeWords.toNat = 3 := by
    simp [s14, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s13]; decide
  have hgtFit' : UInt256.gt ((relOff + sigLen) + ⟨0x24⟩) (UInt256.ofNat s12.executionEnv.calldata.size) = ⟨0⟩ := by
    have hsumToNat : ((relOff + sigLen) + (⟨0x24⟩ : UInt256)).toNat = relOff.toNat + sigLen.toNat + 36 :=
      uint256_add_add36_toNat relOff sigLen hRelBound (by rw [← hsigLenEq] at hLenBound; exact hLenBound)
    unfold UInt256.gt
    have hnot : ¬ ((relOff + sigLen) + ⟨0x24⟩ > UInt256.ofNat s12.executionEnv.calldata.size) := by
      change ¬ ((UInt256.ofNat s12.executionEnv.calldata.size).toNat < ((relOff + sigLen) + ⟨0x24⟩).toNat)
      have hcd : (UInt256.ofNat s12.executionEnv.calldata.size).toNat = s12.executionEnv.calldata.size := by
        change (BitVec.ofNat 256 s12.executionEnv.calldata.size).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hcd, hsumToNat, hsigLenEq]; omega
    rw [decide_eq_false hnot]; rfl
  have hrun92 : execSymOps s14.executionEnv
      { stack := s14.stack, mem := s14.memory, aw := s14.activeWords.toNat, pc := s14.pc.toNat, gas := 0 }
      bb0092 = some
      { stack := [⟨0x00a6⟩, ⟨0⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
        mem := s14.memory, aw := 3, pc := 0x009d, gas := 23 } := by
    have hst14 : s14.stack = [relOff, rootWord, m0Word, m1Word, pWord, sigLen] := by
      simp [s14, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst14, hpc14, haw14]
    simp only [bb0092, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt ((relOff + sigLen) + ⟨0x24⟩) (UInt256.ofNat s12.executionEnv.calldata.size), relOff, rootWord, m0Word, m1Word, pWord, sigLen], mem := s14.memory, aw := 3, pc := 0x009d, gas := 23 } : SymState) = _
    rw [hgtFit']
  have hreach92 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 6)
    (by change checkCode s12.executionEnv.code s14.pc.toNat bb0092 = true
        rw [hcode, hpc14]; exact check_bb0092)
    hrun92 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s15 : EVM.State :=
    { s14 with
      stack := [⟨0x00a6⟩, ⟨0⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
      memory := s14.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x009d,
      gasAvailable := s14.gasAvailable - UInt256.ofNat 23, execLength := s14.execLength + 8 }
  have hg15 : s15.gasAvailable.toNat = s12.gasAvailable.toNat - 60 := by
    have := uint256_sub_toNat s14.gasAvailable 23 (by omega)
    change (s14.gasAvailable - UInt256.ofNat 23).toNat = _; omega
  have hji8 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 5) (pre := s15)
    (decodeAt_of_code_pc (s := s15) hcode rfl dec_0x009d) rfl (by simp) (by omega)
  set s16 := (stepPre 10 s15).replaceStackAndIncrPC [relOff, rootWord, m0Word, m1Word, pWord, sigLen]
  have hg16 : s16.gasAvailable.toNat = s12.gasAvailable.toNat - 70 := by
    have := uint256_sub_toNat s15.gasAvailable 10 (by omega)
    change (s15.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc16 : s16.pc.toNat = 0x009e := by
    simp [s16, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s15]; decide
  have haw16 : s16.activeWords.toNat = 3 := by
    simp [s16, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s15]; decide
  have hrun9e : execSymOps s16.executionEnv
      { stack := s16.stack, mem := s16.memory, aw := s16.activeWords.toNat, pc := s16.pc.toNat, gas := 0 }
      bb009e = some
      { stack := [⟨0x28db⟩, pWord, rootWord, m0Word, m1Word, ⟨0x24⟩ + relOff, sigLen],
        mem := s16.memory, aw := 3, pc := 0x00a5, gas := 12 } := by
    have hst16 : s16.stack = [relOff, rootWord, m0Word, m1Word, pWord, sigLen] := by
      simp [s16, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst16, hpc16, haw16]
    simp only [bb009e, execSymOps, SymOp.step, SymOp.pcDelta, swapStack, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_true, dite_true, true_and,
      List.getElem_cons_succ, List.getElem_cons_zero, List.set_cons_succ, List.set_cons_zero]
  have hreach9e := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 1)
    (by change checkCode s12.executionEnv.code s16.pc.toNat bb009e = true
        rw [hcode, hpc16]; exact check_bb009e)
    hrun9e (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s17 : EVM.State :=
    { s16 with
      stack := [⟨0x28db⟩, pWord, rootWord, m0Word, m1Word, ⟨0x24⟩ + relOff, sigLen],
      memory := s16.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x00a5,
      gasAvailable := s16.gasAvailable - UInt256.ofNat 12, execLength := s16.execLength + 4 }
  have hg17 : s17.gasAvailable.toNat = s12.gasAvailable.toNat - 82 := by
    have := uint256_sub_toNat s16.gasAvailable 12 (by omega)
    change (s16.gasAvailable - UInt256.ofNat 12).toNat = _; omega
  have hjmp := xStepAt_JUMP (validJumps := validJumps) (fuel := fuel) (pre := s17)
    (decodeAt_of_code_pc (s := s17) hcode rfl dec_0x00a5) rfl hjd28db (by simp) (by omega)
  set sEnd := { stepPre 8 s17 with pc := ⟨0x28db⟩, stack := [pWord, rootWord, m0Word, m1Word, (⟨0x24⟩ : UInt256) + relOff, sigLen] }
  have hgEnd : sEnd.gasAvailable.toNat = s12.gasAvailable.toNat - 90 := by
    have := uint256_sub_toNat s17.gasAvailable 8 (by omega)
    change (s17.gasAvailable - UInt256.ofNat 8).toNat = _; omega
  have hfull : XReaches validJumps (fuel + 25) s12 (fuel + 1) sEnd :=
    XReaches.trans (by simpa [bb007d, s13] using hreach7d) <|
    XReaches.trans (XReaches.of_stepAt hji7) <|
    XReaches.trans (by simpa [bb0092, s15] using hreach92) <|
    XReaches.trans (XReaches.of_stepAt hji8) <|
    XReaches.trans (by simpa [bb009e, s17] using hreach9e) <|
    XReaches.of_stepAt hjmp
  have hstEnd : sEnd.stack = [pWord, rootWord, m0Word, m1Word, (⟨0x24⟩ : UInt256) + relOff,
      uInt256OfByteArray (s12.executionEnv.calldata.readBytes (relOff + ⟨4⟩).toNat 32)] := by
    change [pWord, rootWord, m0Word, m1Word, (⟨0x24⟩ : UInt256) + relOff, sigLen] = _
    rw [hsigLenEq]
  have hframeEnd : sEnd.substate = s12.substate ∧ sEnd.returnData = s12.returnData ∧ sEnd.memory = s12.memory := by
    simp [sEnd, s17, s16, s15, s14, s13, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
  exact ⟨sEnd, hfull, rfl, rfl, hframeEnd.1, hframeEnd.2.1, hframeEnd.2.2, rfl, hstEnd, rfl, hgEnd⟩

/-- **Valid ABI Calldata Reaches `fun_verify` (`0x28db`)**:
    Composes prefix (`79` gas), mid (`119` gas), and tail (`90` gas) for exact total `288` gas. -/
theorem X_valid_abi_reaches_fun_verify
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = code)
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
    (hLenFit : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 +
      (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
        ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤
      s0.executionEnv.calldata.size)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjd28db : validJumps.contains ⟨0x28db⟩ = true)
    (hgas : 288 ≤ s0.gasAvailable.toNat) :
    ∃ sEnd : EVM.State,
      XReaches validJumps (fuel + 77) s0 (fuel + 1) sEnd ∧
      sEnd.executionEnv = s0.executionEnv ∧
      sEnd.accountMap = s0.accountMap ∧
      sEnd.substate = s0.substate ∧
      sEnd.returnData = s0.returnData ∧
      sEnd.pc = ⟨0x28db⟩ ∧
      sEnd.stack = [uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x04 32),
                    uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x24 32),
                    uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x44 32),
                    uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x64 32),
                    (⟨0x24⟩ : UInt256) + uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32),
                    uInt256OfByteArray (s0.executionEnv.calldata.readBytes
                      ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)] ∧
      sEnd.activeWords = ⟨3⟩ ∧
      sEnd.memory = Bridge.Statement.dispatcherMemory ∧
      sEnd.gasAvailable.toNat = s0.gasAvailable.toNat - 288 := by
  obtain ⟨s5, hpre, henv5, hacc5, hsub5, hret5, hpc5, hst5, haw5, hmem5, hg5⟩ :=
    X_dispatcher_prefix_to_0x0029 (validJumps := validJumps) (fuel := fuel + 55)
      hcode hpc hstack haw hmem (by omega) (by omega) hSel hjd11 hjd24 (by omega)
  obtain ⟨s12, hmid, henv12, hacc12, hsub12, hret12, hmem12, hpc12, hst12, haw12, hg12⟩ :=
    X_dispatcher_mid_0x0029_to_0x007d (validJumps := validJumps) (fuel := fuel + 24)
      (by rw [henv5]; exact hcode) hpc5 (by rw [henv5]; exact hst5) haw5
      (by rw [henv5]; exact hval) (by rw [henv5]; exact hszGe) (by rw [henv5]; exact hszLt)
      (by rw [henv5]; exact hRelBound) (by rw [henv5]; exact hRelFit) (by omega)
  obtain ⟨sEnd, htail, henvE, haccE, hsubE, hretE, hmemE, hpcE, hstE, hawE, hgE⟩ :=
    X_dispatcher_tail_0x007d_to_0x28db (validJumps := validJumps) (fuel := fuel)
      (by rw [henv12, henv5]; exact hcode) hpc12 (by rw [henv12]; exact hst12) haw12
      (by rw [henv12, henv5]; exact hszLt) (by rw [henv12, henv5]; exact hRelBound)
      (by rw [henv12, henv5]; exact hLenBound) (by rw [henv12, henv5]; exact hLenFit)
      hjd28db (by omega)
  exact ⟨sEnd, XReaches.trans hpre (XReaches.trans hmid htail),
    henvE.trans (henv12.trans henv5), haccE.trans (hacc12.trans hacc5),
    hsubE.trans (hsub12.trans hsub5), hretE.trans (hret12.trans hret5),
    hpcE, by rw [henv12, henv5] at hstE; exact hstE, hawE,
    hmemE.trans (hmem12.trans hmem5), by omega⟩

private theorem X_dispatcher_prefix_uniform
    {validJumps : Array UInt256} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = code)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hmem : s0.memory = ByteArray.empty)
    (hge4 : 4 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 256)
    (hSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ = ⟨0xf2fd7e98⟩)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hgas : 79 ≤ s0.gasAvailable.toNat) :
    ∃ s5 : EVM.State,
      (∀ fuel : Nat, XReaches validJumps (fuel + 22) s0 (fuel + 1) s5) ∧
      s5.executionEnv = s0.executionEnv ∧
      s5.accountMap = s0.accountMap ∧
      s5.substate = s0.substate ∧
      s5.returnData = s0.returnData ∧
      s5.pc = ⟨0x0029⟩ ∧
      s5.stack = [⟨0x00a6⟩, s0.executionEnv.weiValue] ∧
      s5.activeWords = ⟨3⟩ ∧
      s5.memory = Bridge.Statement.dispatcherMemory ∧
      s5.gasAvailable.toNat = s0.gasAvailable.toNat - 79 := by
  have hlt0 : UInt256.lt (UInt256.ofNat s0.executionEnv.calldata.size) ⟨0x04⟩ = ⟨0⟩ := by
    unfold UInt256.lt
    have hnotLt : ¬ ((UInt256.ofNat s0.executionEnv.calldata.size).toNat < (⟨0x04⟩ : UInt256).toNat) := by
      change ¬ ((BitVec.ofNat 256 s0.executionEnv.calldata.size).toNat < 4)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hszLt]; omega
    have hnot : ¬ (UInt256.ofNat s0.executionEnv.calldata.size < (⟨0x04⟩ : UInt256)) := hnotLt
    rw [decide_eq_false hnot]; rfl
  have h00 : ((⟨0⟩ : UInt256) == ⟨0⟩) = true := by decide
  have hrun0 : execSymOps s0.executionEnv
      { stack := s0.stack, mem := s0.memory, aw := s0.activeWords.toNat, pc := s0.pc.toNat, gas := 0 }
      bb0000 = some
      { stack := [⟨0x0011⟩, ⟨1⟩]
        mem := (⟨0x80⟩ : UInt256).toByteArray.write 0 s0.memory (⟨0x40⟩ : UInt256).toNat 32
        aw := 3, pc := 0x000d, gas := 32 } := by
    rw [hstack, haw, hpc]
    simp only [bb0000, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, hlt0, h00]
    rfl
  set s1 : EVM.State :=
    { s0 with
      stack := [⟨0x0011⟩, ⟨1⟩]
      memory := (⟨0x80⟩ : UInt256).toByteArray.write 0 s0.memory (⟨0x40⟩ : UInt256).toNat 32
      activeWords := UInt256.ofNat 3
      pc := UInt256.ofNat 0x000d
      gasAvailable := s0.gasAvailable - UInt256.ofNat 32
      execLength := s0.execLength + 8 }
  have hg1 : s1.gasAvailable.toNat = s0.gasAvailable.toNat - 32 :=
    uint256_sub_toNat s0.gasAvailable 32 (by omega)
  set s2 := { stepPre 10 s1 with pc := ⟨0x0011⟩, stack := [] } with hs2
  have hg2 : s2.gasAvailable.toNat = s0.gasAvailable.toNat - 42 := by
    have := uint256_sub_toNat s1.gasAvailable 10 (by omega)
    change (s1.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have heq1 : UInt256.eq ⟨0xf2fd7e98⟩
      (UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩) = ⟨1⟩ := by
    rw [hSel]; decide
  have hpc2 : s2.pc.toNat = 0x0011 := rfl
  have haw2 : s2.activeWords.toNat = 3 := rfl
  have h0toNat : (⟨0⟩ : UInt256).toNat = 0 := rfl
  have hrun1 : execSymOps s2.executionEnv
      { stack := s2.stack, mem := s2.memory, aw := s2.activeWords.toNat, pc := s2.pc.toNat, gas := 0 }
      bb0011 = some
      { stack := [⟨0x0024⟩, ⟨1⟩]
        mem := s2.memory, aw := 3, pc := 0x0020, gas := 21 } := by
    rw [hpc2, haw2]
    simp only [bb0011, execSymOps, SymOp.step, SymOp.pcDelta, s2, s1, stepPre, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, h0toNat, heq1]
  set s3 : EVM.State :=
    { s2 with
      stack := [⟨0x0024⟩, ⟨1⟩]
      memory := s2.memory
      activeWords := UInt256.ofNat 3
      pc := UInt256.ofNat 0x0020
      gasAvailable := s2.gasAvailable - UInt256.ofNat 21
      execLength := s2.execLength + 8 }
  have hg3 : s3.gasAvailable.toNat = s0.gasAvailable.toNat - 63 := by
    have := uint256_sub_toNat s2.gasAvailable 21 (by omega)
    change (s2.gasAvailable - UInt256.ofNat 21).toNat = _; omega
  set s4 := { stepPre 10 s3 with pc := ⟨0x0024⟩, stack := [] } with hs4
  have hg4 : s4.gasAvailable.toNat = s0.gasAvailable.toNat - 73 := by
    have := uint256_sub_toNat s3.gasAvailable 10 (by omega)
    change (s3.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc4 : s4.pc.toNat = 0x0024 := rfl
  have haw4 : s4.activeWords.toNat = 3 := rfl
  have hrun2 : execSymOps s4.executionEnv
      { stack := s4.stack, mem := s4.memory, aw := s4.activeWords.toNat, pc := s4.pc.toNat, gas := 0 }
      bb0024 = some
      { stack := [⟨0x00a6⟩, s0.executionEnv.weiValue]
        mem := s4.memory, aw := 3, pc := 0x0029, gas := 6 } := by
    rw [hpc4, haw4]
    simp only [bb0024, execSymOps, SymOp.step, SymOp.pcDelta, s4, s3, s2, s1, stepPre,
      List.length_nil, List.length_cons, Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true]
  set s5 : EVM.State :=
    { s4 with
      stack := [⟨0x00a6⟩, s0.executionEnv.weiValue]
      memory := s4.memory
      activeWords := UInt256.ofNat 3
      pc := UInt256.ofNat 0x0029
      gasAvailable := s4.gasAvailable - UInt256.ofNat 6
      execLength := s4.execLength + 3 }
  have hg5 : s5.gasAvailable.toNat = s0.gasAvailable.toNat - 79 := by
    have h6 := uint256_sub_toNat s4.gasAvailable 6 (by rw [hg4]; omega)
    change (s4.gasAvailable - UInt256.ofNat 6).toNat = _
    rw [h6, hg4]; omega
  have hmem5 : s5.memory = Bridge.Statement.dispatcherMemory := by
    change s5.memory = (⟨0x80⟩ : UInt256).toByteArray.write 0 ByteArray.empty (⟨0x40⟩ : UInt256).toNat 32
    simp [s5, s4, s3, s2, s1, stepPre, hmem]
  have hsub5 : s5.substate = s0.substate := by simp [s5, s4, s3, s2, s1, stepPre]
  have hret5 : s5.returnData = s0.returnData := by simp [s5, s4, s3, s2, s1, stepPre]
  refine ⟨s5, ?_, rfl, rfl, hsub5, hret5, rfl, rfl, rfl, hmem5, hg5⟩
  intro fuel
  have hreach0 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 13)
    (by simpa [hcode, hpc] using check_bb0000) hrun0 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hji1 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 12) (pre := s1)
    (decodeAt_of_code_pc (s := s1) hcode rfl dec_0x000d) rfl (by decide) hjd11 (by simp) (by omega)
  have hreach1 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 4)
    (by simpa [s2, s1, hcode, hpc2] using check_bb0011)
    hrun1 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hji2 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 3) (pre := s3)
    (decodeAt_of_code_pc (s := s3) hcode rfl dec_0x0020) rfl (by decide) hjd24 (by simp) (by omega)
  have hreach2 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel)
    (by simpa [s4, s3, s2, s1, hcode, hpc4] using check_bb0024)
    hrun2 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  exact (
    XReaches.trans (by simpa [bb0000, s1] using hreach0) <|
    XReaches.trans (XReaches.of_stepAt hji1) <|
    XReaches.trans (by simpa [bb0011, s3, hs2] using hreach1) <|
    XReaches.trans (XReaches.of_stepAt hji2) <|
    (by simpa [bb0024, s5, hs4] using hreach2)
  )


private theorem X_dispatcher_mid_uniform
    {validJumps : Array UInt256} {s5 : EVM.State}
    (hcode : s5.executionEnv.code = code)
    (hpc5 : s5.pc = ⟨0x0029⟩)
    (hst5 : s5.stack = [⟨0x00a6⟩, s5.executionEnv.weiValue])
    (haw5 : s5.activeWords = ⟨3⟩)
    (hval : s5.executionEnv.weiValue = ⟨0⟩)
    (hszGe : 164 ≤ s5.executionEnv.calldata.size)
    (hszLt : s5.executionEnv.calldata.size < 2 ^ 63)
    (hRelBound : (uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff)
    (hRelFit : (uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 ≤ s5.executionEnv.calldata.size)
    (hgas : 119 ≤ s5.gasAvailable.toNat) :
    ∃ s12 : EVM.State,
      (∀ fuel : Nat, XReaches validJumps (fuel + 32) s5 (fuel + 1) s12) ∧
      s12.executionEnv = s5.executionEnv ∧
      s12.accountMap = s5.accountMap ∧
      s12.substate = s5.substate ∧
      s12.returnData = s5.returnData ∧
      s12.memory = s5.memory ∧
      s12.pc = ⟨0x007d⟩ ∧
      s12.stack = [uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x24 32),
                   uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x44 32),
                   uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x64 32),
                   uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x04 32),
                   uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x84 32)] ∧
      s12.activeWords = ⟨3⟩ ∧
      s12.gasAvailable.toNat = s5.gasAvailable.toNat - 119 := by
  -- 1. JUMPI false at 0x0029 (10 gas) -> 0x002a
  set s6 := (stepPre 10 s5).replaceStackAndIncrPC []
  have hg6 : s6.gasAvailable.toNat = s5.gasAvailable.toNat - 10 :=
    uint256_sub_toNat s5.gasAvailable 10 (by omega)
  have hpc6 : s6.pc.toNat = 0x002a := by
    simp [s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, hpc5]; decide
  have haw6 : s6.activeWords.toNat = 3 := by
    simp [s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, haw5]
  -- 2. bb002a (17 gas)
  have hslt0 : UInt256.slt (UInt256.ofNat s5.executionEnv.calldata.size +
      ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc⟩) ⟨0xa0⟩ = ⟨0⟩ := by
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
  set s7 : EVM.State :=
    { s6 with
      stack := [⟨0x00a6⟩, ⟨0⟩], memory := s6.memory, activeWords := UInt256.ofNat 3,
      pc := UInt256.ofNat 0x0053, gasAvailable := s6.gasAvailable - UInt256.ofNat 17,
      execLength := s6.execLength + 6 }
  have hg7 : s7.gasAvailable.toNat = s5.gasAvailable.toNat - 27 := by
    have := uint256_sub_toNat s6.gasAvailable 17 (by omega)
    change (s6.gasAvailable - UInt256.ofNat 17).toNat = _; omega
  -- 3. JUMPI false at 0x0053 (10 gas) -> 0x0054
  set s8 := (stepPre 10 s7).replaceStackAndIncrPC []
  have hg8 : s8.gasAvailable.toNat = s5.gasAvailable.toNat - 37 := by
    have := uint256_sub_toNat s7.gasAvailable 10 (by omega)
    change (s7.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc8 : s8.pc.toNat = 0x0054 := by
    simp [s8, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s7]; decide
  have haw8 : s8.activeWords.toNat = 3 := by
    simp [s8, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s7]; decide
  -- 4. bb0054 (42 gas)
  set relOff := uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x84 32)
  set pWord := uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x04 32)
  set m1Word := uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x64 32)
  set m0Word := uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x44 32)
  set rootWord := uInt256OfByteArray (s5.executionEnv.calldata.readBytes 0x24 32)
  have hgtRel : UInt256.gt relOff ⟨0xffffffffffffffff⟩ = ⟨0⟩ := by
    unfold UInt256.gt
    have hnot : ¬ (relOff > (⟨0xffffffffffffffff⟩ : UInt256)) := by
      change ¬ ((⟨0xffffffffffffffff⟩ : UInt256).toNat < relOff.toNat)
      have hff : (⟨0xffffffffffffffff⟩ : UInt256).toNat = 0xffffffffffffffff := by decide
      omega
    rw [decide_eq_false hnot]; rfl
  have hrun54 : execSymOps s8.executionEnv
      { stack := s8.stack, mem := s8.memory, aw := s8.activeWords.toNat, pc := s8.pc.toNat, gas := 0 }
      bb0054 = some
      { stack := [⟨0x00a6⟩, ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff],
        mem := s8.memory, aw := 3, pc := 0x0071, gas := 42 } := by
    have hst8 : s8.stack = [] := by simp [s8, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst8, hpc8, haw8]
    simp only [bb0054, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt relOff ⟨0xffffffffffffffff⟩, rootWord, m0Word, m1Word, pWord, relOff], mem := s8.memory, aw := 3, pc := 0x0071, gas := 42 } : SymState) = _
    rw [hgtRel]
  set s9 : EVM.State :=
    { s8 with
      stack := [⟨0x00a6⟩, ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff],
      memory := s8.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x0071,
      gasAvailable := s8.gasAvailable - UInt256.ofNat 42, execLength := s8.execLength + 14 }
  have hg9 : s9.gasAvailable.toNat = s5.gasAvailable.toNat - 79 := by
    have := uint256_sub_toNat s8.gasAvailable 42 (by omega)
    change (s8.gasAvailable - UInt256.ofNat 42).toNat = _; omega
  -- 5. JUMPI false at 0x0071 (10 gas) -> 0x0072
  set s10 := (stepPre 10 s9).replaceStackAndIncrPC [rootWord, m0Word, m1Word, pWord, relOff]
  have hg10 : s10.gasAvailable.toNat = s5.gasAvailable.toNat - 89 := by
    have := uint256_sub_toNat s9.gasAvailable 10 (by omega)
    change (s9.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc10 : s10.pc.toNat = 0x0072 := by
    simp [s10, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s9]; decide
  have haw10 : s10.activeWords.toNat = 3 := by
    simp [s10, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s9]; decide
  -- 6. bb0072 (20 gas)
  have hsltRel : UInt256.slt (relOff + ⟨0x23⟩) (UInt256.ofNat s5.executionEnv.calldata.size) = ⟨1⟩ := by
    have hadd : relOff + ⟨0x23⟩ = UInt256.ofNat (relOff.toNat + 35) := uint256_add_ofNat relOff 35
    rw [hadd]
    have h := uint256_slt_ofNat_small (relOff.toNat + 35) s5.executionEnv.calldata.size (by omega) (by omega)
    have hlt : relOff.toNat + 35 < s5.executionEnv.calldata.size := by omega
    simp only [hlt, ite_true] at h
    exact h
  have h10 : ((⟨1⟩ : UInt256) == ⟨0⟩) = false := by decide
  have hrun72 : execSymOps s10.executionEnv
      { stack := s10.stack, mem := s10.memory, aw := s10.activeWords.toNat, pc := s10.pc.toNat, gas := 0 }
      bb0072 = some
      { stack := [⟨0x00a6⟩, ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff],
        mem := s10.memory, aw := 3, pc := 0x007c, gas := 20 } := by
    have hst10 : s10.stack = [rootWord, m0Word, m1Word, pWord, relOff] := by
      simp [s10, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst10, hpc10, haw10]
    simp only [bb0072, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, if (UInt256.slt (relOff + ⟨0x23⟩) (UInt256.ofNat s5.executionEnv.calldata.size) == ⟨0⟩) then ⟨1⟩ else ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff], mem := s10.memory, aw := 3, pc := 0x007c, gas := 20 } : SymState) = _
    rw [hsltRel, h10]; rfl
  set s11 : EVM.State :=
    { s10 with
      stack := [⟨0x00a6⟩, ⟨0⟩, rootWord, m0Word, m1Word, pWord, relOff],
      memory := s10.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x007c,
      gasAvailable := s10.gasAvailable - UInt256.ofNat 20, execLength := s10.execLength + 7 }
  have hg11 : s11.gasAvailable.toNat = s5.gasAvailable.toNat - 109 := by
    have := uint256_sub_toNat s10.gasAvailable 20 (by omega)
    change (s10.gasAvailable - UInt256.ofNat 20).toNat = _; omega
  -- 7. JUMPI false at 0x007c (10 gas) -> 0x007d
  set s12 := (stepPre 10 s11).replaceStackAndIncrPC [rootWord, m0Word, m1Word, pWord, relOff]
  have hg12 : s12.gasAvailable.toNat = s5.gasAvailable.toNat - 119 := by
    have := uint256_sub_toNat s11.gasAvailable 10 (by omega)
    change (s11.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc12 : s12.pc = ⟨0x007d⟩ := by
    simp [s12, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s11]; decide
  have hframe12 : s12.substate = s5.substate ∧ s12.returnData = s5.returnData ∧ s12.memory = s5.memory := by
    simp [s12, s11, s10, s9, s8, s7, s6, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
  refine ⟨s12, ?_, rfl, rfl, hframe12.1, hframe12.2.1, hframe12.2.2, hpc12, rfl, rfl, hg12⟩
  intro fuel
  have hji3 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 30) (pre := s5)
    (decodeAt_of_code_pc (s := s5) hcode hpc5 dec_0x0029) (by rw [hst5, hval]) (by simp) (by omega)
  have hreach2a := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 24)
    (by change checkCode s5.executionEnv.code s6.pc.toNat bb002a = true
        rw [hcode, hpc6]; exact check_bb002a)
    hrun2a (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hji4 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 23) (pre := s7)
    (decodeAt_of_code_pc (s := s7) hcode rfl dec_0x0053) rfl (by simp) (by omega)
  have hreach54 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 9)
    (by change checkCode s5.executionEnv.code s8.pc.toNat bb0054 = true
        rw [hcode, hpc8]; exact check_bb0054)
    hrun54 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hji5 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 8) (pre := s9)
    (decodeAt_of_code_pc (s := s9) hcode rfl dec_0x0071) rfl (by simp) (by omega)
  have hreach72 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 1)
    (by change checkCode s5.executionEnv.code s10.pc.toNat bb0072 = true
        rw [hcode, hpc10]; exact check_bb0072)
    hrun72 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hji6 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel) (pre := s11)
    (decodeAt_of_code_pc (s := s11) hcode rfl dec_0x007c) rfl (by simp) (by omega)
  exact (
    XReaches.trans (XReaches.of_stepAt hji3) <|
    XReaches.trans (by simpa [bb002a, s7] using hreach2a) <|
    XReaches.trans (XReaches.of_stepAt hji4) <|
    XReaches.trans (by simpa [bb0054, s9] using hreach54) <|
    XReaches.trans (XReaches.of_stepAt hji5) <|
    XReaches.trans (by simpa [bb0072, s11] using hreach72) <|
    XReaches.of_stepAt hji6
  )


private theorem X_dispatcher_tail_uniform
    {validJumps : Array UInt256} {s12 : EVM.State}
    (hcode : s12.executionEnv.code = code)
    (hpc12 : s12.pc = ⟨0x007d⟩)
    (hst12 : s12.stack = [uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x24 32),
                          uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x44 32),
                          uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x64 32),
                          uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x04 32),
                          uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)])
    (haw12 : s12.activeWords = ⟨3⟩)
    (hszLt : s12.executionEnv.calldata.size < 2 ^ 63)
    (hRelBound : (uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff)
    (hLenBound : (uInt256OfByteArray (s12.executionEnv.calldata.readBytes
      ((uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤ 0xffffffffffffffff)
    (hLenFit : (uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 +
      (uInt256OfByteArray (s12.executionEnv.calldata.readBytes
        ((uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤
      s12.executionEnv.calldata.size)
    (hjd28db : validJumps.contains ⟨0x28db⟩ = true)
    (hgas : 90 ≤ s12.gasAvailable.toNat) :
    ∃ sEnd : EVM.State,
      (∀ fuel : Nat, XReaches validJumps (fuel + 25) s12 (fuel + 1) sEnd) ∧
      sEnd.executionEnv = s12.executionEnv ∧
      sEnd.accountMap = s12.accountMap ∧
      sEnd.substate = s12.substate ∧
      sEnd.returnData = s12.returnData ∧
      sEnd.memory = s12.memory ∧
      sEnd.pc = ⟨0x28db⟩ ∧
      sEnd.stack = [uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x04 32),
                    uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x24 32),
                    uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x44 32),
                    uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x64 32),
                    (⟨0x24⟩ : UInt256) + uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32),
                    uInt256OfByteArray (s12.executionEnv.calldata.readBytes
                      ((uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)] ∧
      sEnd.activeWords = ⟨3⟩ ∧
      sEnd.gasAvailable.toNat = s12.gasAvailable.toNat - 90 := by
  set relOff := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x84 32)
  set pWord := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x04 32)
  set m1Word := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x64 32)
  set m0Word := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x44 32)
  set rootWord := uInt256OfByteArray (s12.executionEnv.calldata.readBytes 0x24 32)
  set sigLen := uInt256OfByteArray (s12.executionEnv.calldata.readBytes (⟨4⟩ + relOff).toNat 32)
  have haddComm : (⟨4⟩ : UInt256) + relOff = relOff + ⟨4⟩ := uint256_add_comm ⟨4⟩ relOff
  have hsigLenEq : sigLen = uInt256OfByteArray (s12.executionEnv.calldata.readBytes (relOff + ⟨4⟩).toNat 32) := by
    change uInt256OfByteArray (s12.executionEnv.calldata.readBytes ((⟨4⟩ + relOff).toNat) 32) = _
    rw [haddComm]
  have hgtLen : UInt256.gt sigLen ⟨0xffffffffffffffff⟩ = ⟨0⟩ := by
    unfold UInt256.gt
    have hnot : ¬ (sigLen > (⟨0xffffffffffffffff⟩ : UInt256)) := by
      change ¬ ((⟨0xffffffffffffffff⟩ : UInt256).toNat < sigLen.toNat)
      have hff : (⟨0xffffffffffffffff⟩ : UInt256).toNat = 0xffffffffffffffff := by decide
      rw [hsigLenEq]; omega
    rw [decide_eq_false hnot]; rfl
  have hpc12n : s12.pc.toNat = 0x007d := by rw [hpc12]; decide
  have haw12n : s12.activeWords.toNat = 3 := by rw [haw12]; decide
  have hrun7d : execSymOps s12.executionEnv
      { stack := s12.stack, mem := s12.memory, aw := s12.activeWords.toNat, pc := s12.pc.toNat, gas := 0 }
      bb007d = some
      { stack := [⟨0x00a6⟩, ⟨0⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
        mem := s12.memory, aw := 3, pc := 0x0091, gas := 27 } := by
    rw [hst12, hpc12n, haw12n]
    simp only [bb007d, execSymOps, SymOp.step, SymOp.pcDelta, swapStack, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem_cons_succ, List.getElem_cons_zero,
      List.set_cons_succ, List.set_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt sigLen ⟨0xffffffffffffffff⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen], mem := s12.memory, aw := 3, pc := 0x0091, gas := 27 } : SymState) = _
    rw [hgtLen]
  set s13 : EVM.State :=
    { s12 with
      stack := [⟨0x00a6⟩, ⟨0⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
      memory := s12.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x0091,
      gasAvailable := s12.gasAvailable - UInt256.ofNat 27, execLength := s12.execLength + 9 }
  have hg13 : s13.gasAvailable.toNat = s12.gasAvailable.toNat - 27 :=
    uint256_sub_toNat s12.gasAvailable 27 (by omega)
  set s14 := (stepPre 10 s13).replaceStackAndIncrPC [relOff, rootWord, m0Word, m1Word, pWord, sigLen]
  have hg14 : s14.gasAvailable.toNat = s12.gasAvailable.toNat - 37 := by
    have := uint256_sub_toNat s13.gasAvailable 10 (by omega)
    change (s13.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc14 : s14.pc.toNat = 0x0092 := by
    simp [s14, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s13]; decide
  have haw14 : s14.activeWords.toNat = 3 := by
    simp [s14, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s13]; decide
  have hgtFit' : UInt256.gt ((relOff + sigLen) + ⟨0x24⟩) (UInt256.ofNat s12.executionEnv.calldata.size) = ⟨0⟩ := by
    have hsumToNat : ((relOff + sigLen) + (⟨0x24⟩ : UInt256)).toNat = relOff.toNat + sigLen.toNat + 36 :=
      uint256_add_add36_toNat relOff sigLen hRelBound (by rw [← hsigLenEq] at hLenBound; exact hLenBound)
    unfold UInt256.gt
    have hnot : ¬ ((relOff + sigLen) + ⟨0x24⟩ > UInt256.ofNat s12.executionEnv.calldata.size) := by
      change ¬ ((UInt256.ofNat s12.executionEnv.calldata.size).toNat < ((relOff + sigLen) + ⟨0x24⟩).toNat)
      have hcd : (UInt256.ofNat s12.executionEnv.calldata.size).toNat = s12.executionEnv.calldata.size := by
        change (BitVec.ofNat 256 s12.executionEnv.calldata.size).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hcd, hsumToNat, hsigLenEq]; omega
    rw [decide_eq_false hnot]; rfl
  have hrun92 : execSymOps s14.executionEnv
      { stack := s14.stack, mem := s14.memory, aw := s14.activeWords.toNat, pc := s14.pc.toNat, gas := 0 }
      bb0092 = some
      { stack := [⟨0x00a6⟩, ⟨0⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
        mem := s14.memory, aw := 3, pc := 0x009d, gas := 23 } := by
    have hst14 : s14.stack = [relOff, rootWord, m0Word, m1Word, pWord, sigLen] := by
      simp [s14, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst14, hpc14, haw14]
    simp only [bb0092, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_true, true_and,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    change some ({ stack := [⟨0x00a6⟩, UInt256.gt ((relOff + sigLen) + ⟨0x24⟩) (UInt256.ofNat s12.executionEnv.calldata.size), relOff, rootWord, m0Word, m1Word, pWord, sigLen], mem := s14.memory, aw := 3, pc := 0x009d, gas := 23 } : SymState) = _
    rw [hgtFit']
  set s15 : EVM.State :=
    { s14 with
      stack := [⟨0x00a6⟩, ⟨0⟩, relOff, rootWord, m0Word, m1Word, pWord, sigLen],
      memory := s14.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x009d,
      gasAvailable := s14.gasAvailable - UInt256.ofNat 23, execLength := s14.execLength + 8 }
  have hg15 : s15.gasAvailable.toNat = s12.gasAvailable.toNat - 60 := by
    have := uint256_sub_toNat s14.gasAvailable 23 (by omega)
    change (s14.gasAvailable - UInt256.ofNat 23).toNat = _; omega
  set s16 := (stepPre 10 s15).replaceStackAndIncrPC [relOff, rootWord, m0Word, m1Word, pWord, sigLen]
  have hg16 : s16.gasAvailable.toNat = s12.gasAvailable.toNat - 70 := by
    have := uint256_sub_toNat s15.gasAvailable 10 (by omega)
    change (s15.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc16 : s16.pc.toNat = 0x009e := by
    simp [s16, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s15]; decide
  have haw16 : s16.activeWords.toNat = 3 := by
    simp [s16, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s15]; decide
  have hrun9e : execSymOps s16.executionEnv
      { stack := s16.stack, mem := s16.memory, aw := s16.activeWords.toNat, pc := s16.pc.toNat, gas := 0 }
      bb009e = some
      { stack := [⟨0x28db⟩, pWord, rootWord, m0Word, m1Word, ⟨0x24⟩ + relOff, sigLen],
        mem := s16.memory, aw := 3, pc := 0x00a5, gas := 12 } := by
    have hst16 : s16.stack = [relOff, rootWord, m0Word, m1Word, pWord, sigLen] := by
      simp [s16, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
    rw [hst16, hpc16, haw16]
    simp only [bb009e, execSymOps, SymOp.step, SymOp.pcDelta, swapStack, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceSub, ite_true, dite_true, true_and,
      List.getElem_cons_succ, List.getElem_cons_zero, List.set_cons_succ, List.set_cons_zero]
  set s17 : EVM.State :=
    { s16 with
      stack := [⟨0x28db⟩, pWord, rootWord, m0Word, m1Word, ⟨0x24⟩ + relOff, sigLen],
      memory := s16.memory, activeWords := UInt256.ofNat 3, pc := UInt256.ofNat 0x00a5,
      gasAvailable := s16.gasAvailable - UInt256.ofNat 12, execLength := s16.execLength + 4 }
  have hg17 : s17.gasAvailable.toNat = s12.gasAvailable.toNat - 82 := by
    have := uint256_sub_toNat s16.gasAvailable 12 (by omega)
    change (s16.gasAvailable - UInt256.ofNat 12).toNat = _; omega
  set sEnd := { stepPre 8 s17 with pc := ⟨0x28db⟩, stack := [pWord, rootWord, m0Word, m1Word, (⟨0x24⟩ : UInt256) + relOff, sigLen] }
  have hgEnd : sEnd.gasAvailable.toNat = s12.gasAvailable.toNat - 90 := by
    have := uint256_sub_toNat s17.gasAvailable 8 (by omega)
    change (s17.gasAvailable - UInt256.ofNat 8).toNat = _; omega
  have hstEnd : sEnd.stack = [pWord, rootWord, m0Word, m1Word, (⟨0x24⟩ : UInt256) + relOff,
      uInt256OfByteArray (s12.executionEnv.calldata.readBytes (relOff + ⟨4⟩).toNat 32)] := by
    change [pWord, rootWord, m0Word, m1Word, (⟨0x24⟩ : UInt256) + relOff, sigLen] = _
    rw [hsigLenEq]
  have hframeEnd : sEnd.substate = s12.substate ∧ sEnd.returnData = s12.returnData ∧ sEnd.memory = s12.memory := by
    simp [sEnd, s17, s16, s15, s14, s13, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC]
  refine ⟨sEnd, ?_, rfl, rfl, hframeEnd.1, hframeEnd.2.1, hframeEnd.2.2, rfl, hstEnd, rfl, hgEnd⟩
  intro fuel
  have hreach7d := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 15)
    (by rw [hcode, hpc12n]; exact check_bb007d)
    hrun7d (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hji7 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 14) (pre := s13)
    (decodeAt_of_code_pc (s := s13) hcode rfl dec_0x0091) rfl (by simp) (by omega)
  have hreach92 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 6)
    (by change checkCode s12.executionEnv.code s14.pc.toNat bb0092 = true
        rw [hcode, hpc14]; exact check_bb0092)
    hrun92 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hji8 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 5) (pre := s15)
    (decodeAt_of_code_pc (s := s15) hcode rfl dec_0x009d) rfl (by simp) (by omega)
  have hreach9e := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 1)
    (by change checkCode s12.executionEnv.code s16.pc.toNat bb009e = true
        rw [hcode, hpc16]; exact check_bb009e)
    hrun9e (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hjmp := xStepAt_JUMP (validJumps := validJumps) (fuel := fuel) (pre := s17)
    (decodeAt_of_code_pc (s := s17) hcode rfl dec_0x00a5) rfl hjd28db (by simp) (by omega)
  exact (
    XReaches.trans (by simpa [bb007d, s13] using hreach7d) <|
    XReaches.trans (XReaches.of_stepAt hji7) <|
    XReaches.trans (by simpa [bb0092, s15] using hreach92) <|
    XReaches.trans (XReaches.of_stepAt hji8) <|
    XReaches.trans (by simpa [bb009e, s17] using hreach9e) <|
    XReaches.of_stepAt hjmp
  )


theorem X_valid_abi_reaches_fun_verify_uniform
    {validJumps : Array UInt256} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = code)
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
    (hLenFit : (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 +
      (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
        ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤
      s0.executionEnv.calldata.size)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hjd24 : validJumps.contains ⟨0x0024⟩ = true)
    (hjd28db : validJumps.contains ⟨0x28db⟩ = true)
    (hgas : 288 ≤ s0.gasAvailable.toNat) :
    ∃ sEnd : EVM.State,
      (∀ fuel : Nat, XReaches validJumps (fuel + 77) s0 (fuel + 1) sEnd) ∧
      sEnd.executionEnv = s0.executionEnv ∧
      sEnd.accountMap = s0.accountMap ∧
      sEnd.substate = s0.substate ∧
      sEnd.returnData = s0.returnData ∧
      sEnd.pc = ⟨0x28db⟩ ∧
      sEnd.stack = [uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x04 32),
                    uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x24 32),
                    uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x44 32),
                    uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x64 32),
                    (⟨0x24⟩ : UInt256) + uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32),
                    uInt256OfByteArray (s0.executionEnv.calldata.readBytes
                      ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)] ∧
      sEnd.activeWords = ⟨3⟩ ∧
      sEnd.memory = Bridge.Statement.dispatcherMemory ∧
      sEnd.gasAvailable.toNat = s0.gasAvailable.toNat - 288 := by
  obtain ⟨s5, hpre, henv5, hacc5, hsub5, hret5, hpc5, hst5, haw5, hmem5, hg5⟩ :=
    X_dispatcher_prefix_uniform (validJumps := validJumps)
      hcode hpc hstack haw hmem (by omega) (by omega) hSel hjd11 hjd24 (by omega)
  obtain ⟨s12, hmid, henv12, hacc12, hsub12, hret12, hmem12, hpc12, hst12, haw12, hg12⟩ :=
    X_dispatcher_mid_uniform (validJumps := validJumps)
      (by rw [henv5]; exact hcode) hpc5 (by rw [henv5]; exact hst5) haw5
      (by rw [henv5]; exact hval) (by rw [henv5]; exact hszGe) (by rw [henv5]; exact hszLt)
      (by rw [henv5]; exact hRelBound) (by rw [henv5]; exact hRelFit) (by omega)
  obtain ⟨sEnd, htail, henvE, haccE, hsubE, hretE, hmemE, hpcE, hstE, hawE, hgE⟩ :=
    X_dispatcher_tail_uniform (validJumps := validJumps)
      (by rw [henv12, henv5]; exact hcode) hpc12 (by rw [henv12]; exact hst12) haw12
      (by rw [henv12, henv5]; exact hszLt) (by rw [henv12, henv5]; exact hRelBound)
      (by rw [henv12, henv5]; exact hLenBound) (by rw [henv12, henv5]; exact hLenFit)
      hjd28db (by omega)
  refine ⟨sEnd, ?_, henvE.trans (henv12.trans henv5), haccE.trans (hacc12.trans hacc5),
    hsubE.trans (hsub12.trans hsub5), hretE.trans (hret12.trans hret5), hpcE,
    by rw [henv12, henv5] at hstE; exact hstE, hawE,
    hmemE.trans (hmem12.trans hmem5), by omega⟩
  intro fuel
  exact XReaches.trans (hpre (fuel + 55)) (XReaches.trans (hmid (fuel + 24)) (htail fuel))


end Bridge.Subroutines.XReachesDispatcherFull
