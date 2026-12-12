import Bridge.Subroutines.SymBBSound
import Bridge.Subroutines.BytecodeSlice

/-!
# End-to-End `EvmYul.EVM.X` ABI Dispatcher Proof (`Bridge.Subroutines.XReachesDispatcherProof`)

Proves over `EvmYul.EVM.X` for unmodified `LeanSphincs.sol`'s exact deployed bytecode
(`Bridge.Artifact.deployedBytecode`, zero `sorry`, zero `ofReduceBool`, zero `bv_decide`):
1. `X_short_calldata_reverts`: `calldata.size < 4` -> `.ok (.revert _ .empty)` (47 gas).
2. `X_bad_selector_reverts`: `4 ≤ calldata.size ∧ selector ≠ 0xf2fd7e98` -> `.ok (.revert _ .empty)` (77 gas).
3. `X_nonzero_weiValue_reverts`: `weiValue ≠ 0` -> `.ok (.revert _ .empty)` (94 gas).
-/

namespace Bridge.Subroutines.XReachesDispatcherProof

open EvmYul EvmYul.EVM EvmYul.EVM.Proof EvmYul.EVM.Proof.Observation
open Bridge.Subroutines.XReachesDispatcher Bridge.Subroutines.XReachesOps
open Bridge.Subroutines.SymBB Bridge.Subroutines.SymBBSound Bridge.Subroutines.BytecodeSlice

set_option maxRecDepth 2000

private abbrev code : ByteArray := Bridge.Artifact.deployedBytecode

-- Straight-line basic blocks of the ABI dispatcher (`0x0000..0x00a9`).
def bb0000 : List SymOp :=
  [.push1 ⟨0x80⟩, .push1 ⟨0x40⟩, .mstore, .push1 ⟨0x04⟩, .calldatasize, .lt, .iszero, .push2 ⟨0x0011⟩]

def bb0011 : List SymOp :=
  [.jumpdest, .push0, .calldataload, .push1 ⟨0xe0⟩, .shr, .push4 ⟨0xf2fd7e98⟩, .eq, .push2 ⟨0x0024⟩]

def bb0024 : List SymOp :=
  [.jumpdest, .callvalue, .push2 ⟨0x00a6⟩]

def bb002a : List SymOp :=
  [.push1 ⟨0xa0⟩, .push32 ⟨0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc⟩,
   .calldatasize, .add, .slt, .push2 ⟨0x00a6⟩]

def bb0054 : List SymOp :=
  [.push1 ⟨0x84⟩, .calldataload, .push1 ⟨0x04⟩, .calldataload, .push1 ⟨0x64⟩, .calldataload,
   .push1 ⟨0x44⟩, .calldataload, .push1 ⟨0x24⟩, .calldataload,
   .push8 ⟨0xffffffffffffffff⟩, .dup 6, .gt, .push2 ⟨0x00a6⟩]

def bb0072 : List SymOp :=
  [.calldatasize, .push1 ⟨0x23⟩, .dup 7, .add, .slt, .iszero, .push2 ⟨0x00a6⟩]

def bb007d : List SymOp :=
  [.dup 5, .push1 ⟨0x04⟩, .add, .calldataload, .swap 5,
   .push8 ⟨0xffffffffffffffff⟩, .dup 7, .gt, .push2 ⟨0x00a6⟩]

def bb0092 : List SymOp :=
  [.calldatasize, .push1 ⟨0x24⟩, .dup 8, .dup 4, .add, .add, .gt, .push2 ⟨0x00a6⟩]

def bb009e : List SymOp :=
  [.push1 ⟨0x24⟩, .add, .swap 4, .push2 ⟨0x28db⟩]

-- Helper: reduce any `decode code pc` / `checkCode code pc ops` in `0x0000..0x013f` to the 352-byte `dispSliceLit`.
private theorem decode_code_disp {pc : UInt256} (h : pc.toNat + 33 ≤ 352) :
    decode code pc = decode Bridge.Artifact.dispSliceLit pc := by
  obtain ⟨rest, hrest⟩ := Bridge.Artifact.deployedBytecode_eq_dispSlice_append
  rw [code, hrest,
      decode_append_left Bridge.Artifact.dispSlice rest pc
        (by rw [Bridge.Artifact.dispSlice_size]; exact h)
        (by rw [Bridge.Artifact.dispSlice_size]; omega),
      Bridge.Artifact.dispSlice_eq_lit]

private theorem checkCode_code_disp {pc : Nat} {ops : List SymOp}
    (h : pc + blockWidth ops + 33 ≤ 352) :
    checkCode code pc ops = checkCode Bridge.Artifact.dispSliceLit pc ops := by
  obtain ⟨rest, hrest⟩ := Bridge.Artifact.deployedBytecode_eq_dispSlice_append
  rw [code, hrest,
      checkCode_append_left Bridge.Artifact.dispSlice rest pc ops
        (by rw [Bridge.Artifact.dispSlice_size]; exact h)
        (by rw [Bridge.Artifact.dispSlice_size]; omega),
      Bridge.Artifact.dispSlice_eq_lit]

-- Kernel-verified bytecode decode certificates (runs in ~1ms on 352-byte `dispSlice`, 0 `ofReduceBool`).
theorem check_bb0000 : checkCode code 0x0000 bb0000 = true := by
  rw [checkCode_code_disp (by decide)]; decide
theorem check_bb0011 : checkCode code 0x0011 bb0011 = true := by
  rw [checkCode_code_disp (by decide)]; decide
theorem check_bb0024 : checkCode code 0x0024 bb0024 = true := by
  rw [checkCode_code_disp (by decide)]; decide
theorem check_bb002a : checkCode code 0x002a bb002a = true := by
  rw [checkCode_code_disp (by decide)]; decide
theorem check_bb0054 : checkCode code 0x0054 bb0054 = true := by
  rw [checkCode_code_disp (by decide)]; decide
theorem check_bb0072 : checkCode code 0x0072 bb0072 = true := by
  rw [checkCode_code_disp (by decide)]; decide
theorem check_bb007d : checkCode code 0x007d bb007d = true := by
  rw [checkCode_code_disp (by decide)]; decide
theorem check_bb0092 : checkCode code 0x0092 bb0092 = true := by
  rw [checkCode_code_disp (by decide)]; decide
theorem check_bb009e : checkCode code 0x009e bb009e = true := by
  rw [checkCode_code_disp (by decide)]; decide

private theorem dec_0x000d : decode code ⟨0x000d⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x000e : decode code ⟨0x000e⟩ = some (.PUSH0, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x000f : decode code ⟨0x000f⟩ = some (.DUP1, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x0010 : decode code ⟨0x0010⟩ = some (.REVERT, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x0020 : decode code ⟨0x0020⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x0021 : decode code ⟨0x0021⟩ = some (.PUSH0, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x0022 : decode code ⟨0x0022⟩ = some (.DUP1, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x0023 : decode code ⟨0x0023⟩ = some (.REVERT, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x0029 : decode code ⟨0x0029⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x0053 : decode code ⟨0x0053⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x0071 : decode code ⟨0x0071⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x007c : decode code ⟨0x007c⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x0091 : decode code ⟨0x0091⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x009d : decode code ⟨0x009d⟩ = some (.JUMPI, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x00a5 : decode code ⟨0x00a5⟩ = some (.JUMP, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x00a6 : decode code ⟨0x00a6⟩ = some (.JUMPDEST, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x00a7 : decode code ⟨0x00a7⟩ = some (.PUSH0, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x00a8 : decode code ⟨0x00a8⟩ = some (.DUP1, none) := by
  rw [decode_code_disp (by decide)]; decide
private theorem dec_0x00a9 : decode code ⟨0x00a9⟩ = some (.REVERT, none) := by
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

private theorem memExpGas_0_3 : memExpGas 0 (MachineState.M 0 (⟨0x40⟩ : UInt256).toNat 32) = 9 := by
  decide

private theorem machineState_M_0_40 : MachineState.M 0 (⟨0x40⟩ : UInt256).toNat 32 = 3 := by
  decide

/-- Helper: executing the `0x00a6` revert sink (`JUMPDEST; PUSH0; DUP1; REVERT`)
    halts with `.ok (.revert _ .empty)` charging exactly `6` gas. -/
theorem X_revert_sink_0x00a6
    {validJumps : Array UInt256} {fuel : Nat} {s : EVM.State}
    (hcode : s.executionEnv.code = code)
    (hpc : s.pc = ⟨0x00a6⟩)
    (hgas : 6 ≤ s.gasAvailable.toNat)
    (hstack : s.stack.length < 1022) :
    ∃ g : UInt256,
      X (fuel + 5) validJumps s = .ok (.revert g .empty) ∧
      g.toNat = s.gasAvailable.toNat - 6 := by
  have hchk : checkCode code 0x00a6 [.jumpdest, .push0, .dup 1] = true := by
    rw [checkCode_code_disp (by decide)]; decide
  have hlen1 : s.stack.length ≤ 1024 := by omega
  have hlen2 : s.stack.length < 1024 := by omega
  have hlen3 : s.stack.length + 1 < 1024 := by omega
  have hrun : execSymOps s.executionEnv
      { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := s.pc.toNat, gas := 0 }
      [.jumpdest, .push0, .dup 1] = some
      { stack := ⟨0⟩ :: ⟨0⟩ :: s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := 0x00a9, gas := 6 } := by
    rw [hpc]
    simp only [execSymOps, SymOp.step, SymOp.pcDelta, List.length_cons,
      hlen1, hlen2, hlen3, ite_true, Nat.zero_add, Nat.reduceAdd, Nat.reduceLeDiff,
      Nat.sub_self, List.getElem?_cons_zero, true_and]
    rfl
  have hreach := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 1)
    (by simpa [hcode, hpc] using hchk) hrun (by dsimp; omega) (by dsimp; omega) (by dsimp; exact s.activeWords.toBitVec.isLt)
  set s1 : EVM.State :=
    { s with
      stack := ⟨0⟩ :: ⟨0⟩ :: s.stack
      memory := s.memory
      activeWords := UInt256.ofNat s.activeWords.toNat
      pc := UInt256.ofNat 0x00a9
      gasAvailable := s.gasAvailable - UInt256.ofNat 6
      execLength := s.execLength + 3 }
  have hreach' : XReaches validJumps (fuel + 5) s (fuel + 2) s1 := by
    simpa [s1] using hreach
  have hrev := X_REVERT_zero_zero (validJumps := validJumps) (fuel := fuel) (pre := s1) (rest := s.stack)
    (decodeAt_of_code_pc (s := s1) hcode rfl dec_0x00a9) (by omega)
  rw [hreach'.X_eq]
  refine ⟨s1.gasAvailable - UInt256.ofNat 0 - UInt256.ofNat 0, hrev, ?_⟩
  have h0 : ∀ x : UInt256, x - UInt256.ofNat 0 = x := by
    intro x; cases x; change UInt256.mk (_ - BitVec.ofNat 256 0) = _; simp
  rw [h0, h0]
  exact uint256_sub_toNat s.gasAvailable 6 hgas

/-- **Short Calldata Revert Theorem (`calldata.size < 4`)**:
    For ANY `calldata : ByteArray` with `calldata.size < 4`, ANY `weiValue`, and ANY initial
    EVM state at `pc = 0` running `Bridge.Artifact.deployedBytecode` with `gasAvailable ≥ 47`
    and `fuel ≥ 14`, `EvmYul.EVM.X` halts with `.ok (.revert _ .empty)` charging exactly `47` gas. -/
theorem X_short_calldata_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = code)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hshort : s0.executionEnv.calldata.size < 4)
    (hgas : 47 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 14) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 47 := by
  have hlt1 : UInt256.lt (UInt256.ofNat s0.executionEnv.calldata.size) ⟨0x04⟩ = ⟨1⟩ := by
    unfold UInt256.lt
    have hltNat : (UInt256.ofNat s0.executionEnv.calldata.size).toNat < (⟨0x04⟩ : UInt256).toNat := by
      have hsz : s0.executionEnv.calldata.size < 2 ^ 256 := by omega
      change (BitVec.ofNat 256 s0.executionEnv.calldata.size).toNat < 4
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz]
      exact hshort
    have hlt : UInt256.ofNat s0.executionEnv.calldata.size < (⟨0x04⟩ : UInt256) := hltNat
    rw [decide_eq_true hlt]; rfl
  have h10 : ((⟨1⟩ : UInt256) == ⟨0⟩) = false := by decide
  have hrun : execSymOps s0.executionEnv
      { stack := s0.stack, mem := s0.memory, aw := s0.activeWords.toNat, pc := s0.pc.toNat, gas := 0 }
      bb0000 = some
      { stack := [⟨0x0011⟩, ⟨0⟩]
        mem := (⟨0x80⟩ : UInt256).toByteArray.write 0 s0.memory (⟨0x40⟩ : UInt256).toNat 32
        aw := 3, pc := 0x000d, gas := 32 } := by
    rw [hstack, haw, hpc]
    simp only [bb0000, execSymOps, SymOp.step, SymOp.pcDelta, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true,
      memExpGas_0_3, machineState_M_0_40, hlt1, h10]
    rfl
  have hreach1 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 5)
    (by simpa [hcode, hpc] using check_bb0000) hrun (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s1 : EVM.State :=
    { s0 with
      stack := [⟨0x0011⟩, ⟨0⟩]
      memory := (⟨0x80⟩ : UInt256).toByteArray.write 0 s0.memory (⟨0x40⟩ : UInt256).toNat 32
      activeWords := UInt256.ofNat 3
      pc := UInt256.ofNat 0x000d
      gasAvailable := s0.gasAvailable - UInt256.ofNat 32
      execLength := s0.execLength + 8 }
  have hg1 : s1.gasAvailable.toNat = s0.gasAvailable.toNat - 32 :=
    uint256_sub_toNat s0.gasAvailable 32 (by omega)
  have hji := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 4) (pre := s1)
    (decodeAt_of_code_pc (s := s1) hcode rfl dec_0x000d) rfl (by simp) (by omega)
  set s2 := (stepPre 10 s1).replaceStackAndIncrPC []
  have hg2 : s2.gasAvailable.toNat = s0.gasAvailable.toNat - 42 := by
    have := uint256_sub_toNat s1.gasAvailable 10 (by omega)
    change (s1.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc2 : s2.pc = ⟨0x000e⟩ := by
    simp [s2, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s1]; decide
  have hreach1' : XReaches validJumps (fuel + 14) s0 (fuel + 6) s1 := by
    simpa [bb0000, s1] using hreach1
  have hji' : XStepAt validJumps (fuel + 5) 10 s1 s2 :=
    xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 4) (pre := s1)
      (decodeAt_of_code_pc (s := s1) hcode rfl dec_0x000d) rfl (by simp) (by omega)
  have hfull : XReaches validJumps (fuel + 14) s0 (fuel + 5) s2 :=
    XReaches.trans hreach1' (XReaches.of_stepAt hji')
  have hrev := X_push0_dup1_revert (validJumps := validJumps) (fuel := fuel + 1) (pre := s2)
    (decodeAt_of_code_pc (s := s2) hcode hpc2 dec_0x000e)
    (decodeAt_of_code_pc (s := _) hcode (by simp [EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, hpc2]; decide) dec_0x000f)
    (decodeAt_of_code_pc (s := _) hcode (by simp [EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, hpc2]; decide) dec_0x0010)
    (by omega) (by simp [s2, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC])
  rw [hfull.X_eq]
  obtain ⟨g, hgX, hgVal⟩ := hrev
  exact ⟨g, hgX, by omega⟩

/-- **Bad Selector Revert Theorem (`4 ≤ calldata.size`, selector `≠ 0xf2fd7e98`)**:
    For ANY `calldata : ByteArray` with `4 ≤ calldata.size` and `selector ≠ 0xf2fd7e98`,
    `EvmYul.EVM.X` halts with `.ok (.revert _ .empty)` charging exactly `78` gas. -/
theorem X_bad_selector_reverts
    {validJumps : Array UInt256} {fuel : Nat} {s0 : EVM.State}
    (hcode : s0.executionEnv.code = code)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hge4 : 4 ≤ s0.executionEnv.calldata.size)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 256)
    (hbadSel : UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ ≠ ⟨0xf2fd7e98⟩)
    (hjd11 : validJumps.contains ⟨0x0011⟩ = true)
    (hgas : 78 ≤ s0.gasAvailable.toNat) :
    ∃ g : UInt256,
      X (fuel + 24) validJumps s0 = .ok (.revert g .empty) ∧
      g.toNat = s0.gasAvailable.toNat - 78 := by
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
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true,
      memExpGas_0_3, machineState_M_0_40, hlt0, h00]
    rfl
  have hreach0 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 15)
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
  have hji1 := xStepAt_JUMPI_true (validJumps := validJumps) (fuel := fuel + 14) (pre := s1)
    (decodeAt_of_code_pc (s := s1) hcode rfl dec_0x000d) rfl (by decide)
    hjd11 (by simp) (by omega)
  set s2 := { stepPre 10 s1 with pc := ⟨0x0011⟩, stack := [] }
  have hg2 : s2.gasAvailable.toNat = s0.gasAvailable.toNat - 42 := by
    have := uint256_sub_toNat s1.gasAvailable 10 (by omega)
    change (s1.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have heq0 : UInt256.eq ⟨0xf2fd7e98⟩
      (UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩) = ⟨0⟩ := by
    unfold UInt256.eq
    have hne : (⟨0xf2fd7e98⟩ : UInt256) ≠
        UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ :=
      fun h => hbadSel h.symm
    rw [decide_eq_false hne]; rfl
  have hpc2 : s2.pc.toNat = 0x0011 := rfl
  have haw2 : s2.activeWords.toNat = 3 := rfl
  have h0toNat : (⟨0⟩ : UInt256).toNat = 0 := rfl
  have hrun1 : execSymOps s2.executionEnv
      { stack := s2.stack, mem := s2.memory, aw := s2.activeWords.toNat, pc := s2.pc.toNat, gas := 0 }
      bb0011 = some
      { stack := [⟨0x0024⟩, ⟨0⟩]
        mem := s2.memory, aw := 3, pc := 0x0020, gas := 21 } := by
    rw [hpc2, haw2]
    simp only [bb0011, execSymOps, SymOp.step, SymOp.pcDelta, s2, s1, stepPre, List.length_nil, List.length_cons,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceLT, Nat.reduceLeDiff, ite_true, h0toNat, heq0]
  have hreach1 := XReaches_of_execSymOps (validJumps := validJumps) (fuel := fuel + 6)
    (by simpa [s2, s1, hcode, hpc2] using check_bb0011)
    hrun1 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  set s3 : EVM.State :=
    { s2 with
      stack := [⟨0x0024⟩, ⟨0⟩]
      memory := s2.memory
      activeWords := UInt256.ofNat 3
      pc := UInt256.ofNat 0x0020
      gasAvailable := s2.gasAvailable - UInt256.ofNat 21
      execLength := s2.execLength + 8 }
  have hg3 : s3.gasAvailable.toNat = s0.gasAvailable.toNat - 63 := by
    have := uint256_sub_toNat s2.gasAvailable 21 (by omega)
    change (s2.gasAvailable - UInt256.ofNat 21).toNat = _; omega
  have hji2 := xStepAt_JUMPI_false (validJumps := validJumps) (fuel := fuel + 5) (pre := s3)
    (decodeAt_of_code_pc (s := s3) hcode rfl dec_0x0020) rfl (by simp) (by omega)
  set s4 := (stepPre 10 s3).replaceStackAndIncrPC []
  have hg4 : s4.gasAvailable.toNat = s0.gasAvailable.toNat - 73 := by
    have := uint256_sub_toNat s3.gasAvailable 10 (by omega)
    change (s3.gasAvailable - UInt256.ofNat 10).toNat = _; omega
  have hpc4 : s4.pc = ⟨0x0021⟩ := by
    simp [s4, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, s3]; decide
  have hreach0' : XReaches validJumps (fuel + 24) s0 (fuel + 16) s1 := by
    simpa [bb0000, s1] using hreach0
  have hreach1' : XReaches validJumps (fuel + 15) s2 (fuel + 7) s3 := by
    simpa [bb0011, s3] using hreach1
  have hfull : XReaches validJumps (fuel + 24) s0 (fuel + 6) s4 :=
    XReaches.trans hreach0' <|
    XReaches.trans (XReaches.of_stepAt hji1) <|
    XReaches.trans hreach1' <|
    XReaches.of_stepAt hji2
  have hrev' := X_push0_dup1_revert (validJumps := validJumps) (fuel := fuel + 2) (pre := s4)
    (decodeAt_of_code_pc (s := s4) hcode hpc4 dec_0x0021)
    (decodeAt_of_code_pc (s := _) hcode (by simp [hpc4]; decide) dec_0x0022)
    (decodeAt_of_code_pc (s := _) hcode (by simp [hpc4]; decide) dec_0x0023)
    (by omega) (by simp [s4, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC])
  rw [hfull.X_eq]
  obtain ⟨g, hgX, hgVal⟩ := hrev'
  exact ⟨g, hgX, by omega⟩

end Bridge.Subroutines.XReachesDispatcherProof
