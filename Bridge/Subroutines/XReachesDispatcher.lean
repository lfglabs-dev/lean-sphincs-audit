import Bridge.Subroutines.AbiDispatcher
import Bridge.Subroutines.PureExecutionFrame
import EvmYul.EVM.Proof.Block
import EvmYul.EVM.Proof.Observation

/-!
# Real `EvmYul.EVM.Proof.Block.XReaches` Certificates for the ABI Dispatcher (`Bridge.Subroutines.XReachesDispatcher`)

Proves reusable `XStepAt` / `XReaches` / `X_revert` stepping lemmas over `EvmYul.EVM.X`
(zero `sorry`, zero `ofReduceBool`, zero `bv_decide`) and applies them to the exact ABI
dispatcher of unmodified `LeanSphincs.sol` (`0x0000..0x00a9`):
- `xStepAt_PUSH1`, `xStepAt_PUSH2`, `xStepAt_PUSH0`, `xStepAt_DUP1`
- `X_REVERT_zero_zero`: `REVERT` with stack `0 :: 0 :: rest` halts with `.ok (.revert g .empty)`.
- `X_push0_dup1_revert`: the 3-instruction `PUSH0; DUP1; REVERT` sink at `0x000e`, `0x0021`,
  and `0x00a7` reverts with `ByteArray.empty` charging exactly `5` Cancun gas.
-/

namespace Bridge.Subroutines.XReachesDispatcher

open EvmYul EvmYul.EVM EvmYul.EVM.Proof EvmYul.EVM.Proof.Observation

/-- Helper: `stepPre` preserves `executionEnv`, `stack`, `memory`, `pc`, `activeWords`. -/
@[simp] theorem stepPre_stack (g : Nat) (s : EVM.State) : (stepPre g s).stack = s.stack := rfl
@[simp] theorem stepPre_pc (g : Nat) (s : EVM.State) : (stepPre g s).pc = s.pc := rfl
@[simp] theorem stepPre_memory (g : Nat) (s : EVM.State) : (stepPre g s).memory = s.memory := rfl
@[simp] theorem stepPre_activeWords (g : Nat) (s : EVM.State) : (stepPre g s).activeWords = s.activeWords := rfl
@[simp] theorem stepPre_executionEnv (g : Nat) (s : EVM.State) : (stepPre g s).executionEnv = s.executionEnv := rfl

private theorem uint256_ofNat_toNat (x : UInt256) : UInt256.ofNat x.toNat = x := by
  cases x with | mk bv =>
  change UInt256.mk (BitVec.ofNat 256 bv.toNat) = UInt256.mk bv
  simp

private theorem uint256_sub_zero (x : UInt256) : x - UInt256.ofNat 0 = x := by
  cases x with | mk bv =>
  change UInt256.mk (bv - BitVec.ofNat 256 0) = UInt256.mk bv
  simp

private theorem uint256_toNat_sub_of_le (x : UInt256) (k : Nat) (hk : k ≤ x.toNat) :
    (x - UInt256.ofNat k).toNat = x.toNat - k := by
  cases x with | mk bv =>
  have hlt : k < 2 ^ 256 := Nat.lt_of_le_of_lt hk bv.isLt
  change (bv - BitVec.ofNat 256 k).toNat = bv.toNat - k
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  · change (BitVec.ofNat 256 k).toNat ≤ bv.toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    exact hk

private theorem C'_PUSH1 (s : EVM.State) : C' s .PUSH1 = 3 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, InstructionGasGroups.Wverylow,
    InstructionGasGroups.Wverylow.pushInstrsWithoutZero, GasConstants.Gverylow]

private theorem C'_PUSH2 (s : EVM.State) : C' s .PUSH2 = 3 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, InstructionGasGroups.Wverylow,
    InstructionGasGroups.Wverylow.pushInstrsWithoutZero, GasConstants.Gverylow]

private theorem C'_PUSH0 (s : EVM.State) : C' s .PUSH0 = 2 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, GasConstants.Gbase]

private theorem C'_DUP1 (s : EVM.State) : C' s .DUP1 = 3 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, InstructionGasGroups.Wverylow,
    InstructionGasGroups.Wverylow.dupInstrs, GasConstants.Gverylow]

private theorem C'_REVERT (s : EVM.State) : C' s .REVERT = 0 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, GasConstants.Gzero]

/-- Generic `XStepAt` for `PUSH1` (`Gverylow = 3` gas, `pcΔ = 2`). -/
theorem xStepAt_PUSH1 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State} {v : UInt256}
    (hdec : decodeAt pre = (.PUSH1, some (v, 1)))
    (hgas : 3 ≤ pre.gasAvailable.toNat)
    (hstack : pre.stack.length < 1024) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 { pre with gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }).replaceStackAndIncrPC
        (pre.stack.push v) (pcΔ := 2)) := by
  refine ⟨{ pre with gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, C'_PUSH1,
      uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    simp [hstack]
  · simp only [hdec]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `PUSH2` (`Gverylow = 3` gas, `pcΔ = 3`). -/
theorem xStepAt_PUSH2 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State} {v : UInt256}
    (hdec : decodeAt pre = (.PUSH2, some (v, 2)))
    (hgas : 3 ≤ pre.gasAvailable.toNat)
    (hstack : pre.stack.length < 1024) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 { pre with gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }).replaceStackAndIncrPC
        (pre.stack.push v) (pcΔ := 3)) := by
  refine ⟨{ pre with gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, C'_PUSH2,
      uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    simp [hstack]
  · simp only [hdec]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `PUSH0` (`Gbase = 2` gas, `pcΔ = 1`). -/
theorem xStepAt_PUSH0 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    (hdec : decodeAt pre = (.PUSH0, none))
    (hgas : 2 ≤ pre.gasAvailable.toNat)
    (hstack : pre.stack.length < 1024) :
    XStepAt validJumps (fuel + 1) 2 pre
      ((stepPre 2 { pre with gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }).replaceStackAndIncrPC
        (pre.stack.push ⟨0⟩)) := by
  refine ⟨{ pre with gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, C'_PUSH0,
      uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    simp [hstack]
  · simp only [hdec]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `DUP1` on a non-empty literal stack `x :: rest` (`Gverylow = 3` gas). -/
theorem xStepAt_DUP1 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {x : UInt256} {rest : List UInt256}
    (hdec : decodeAt { pre with stack := x :: rest } = (.DUP1, none))
    (hgas : 3 ≤ pre.gasAvailable.toNat)
    (hstack : rest.length < 1023) :
    XStepAt validJumps (fuel + 1) 3 { pre with stack := x :: rest }
      ((stepPre 3 { pre with stack := x :: rest, gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }).replaceStackAndIncrPC
        (x :: x :: rest)) := by
  refine ⟨{ pre with stack := x :: rest, gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }, ?_, ?_, ?_⟩
  · rw [hdec]
    simp only [Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, C'_DUP1,
      uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure, List.length_cons]
    simp [(by omega : rest.length + 1 + 1 ≤ 1024)]
  · rw [hdec]; rfl
  · rw [hdec]; rfl

/-- Generic `X` halting theorem for `REVERT(0, 0)` on literal stack `⟨0⟩ :: ⟨0⟩ :: rest`:
    halts immediately with `.ok (.revert pre.gasAvailable ByteArray.empty)` (0 gas charged!). -/
theorem X_REVERT_zero_zero {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {rest : List UInt256}
    (hdec : decodeAt { pre with stack := ⟨0⟩ :: ⟨0⟩ :: rest } = (.REVERT, none))
    (hstack : rest.length ≤ 1024) :
    X (fuel + 2) validJumps { pre with stack := ⟨0⟩ :: ⟨0⟩ :: rest } =
      .ok (.revert (pre.gasAvailable - UInt256.ofNat 0 - UInt256.ofNat 0) ByteArray.empty) := by
  have hmem0 : memoryExpansionCost { pre with stack := ⟨0⟩ :: ⟨0⟩ :: rest } .REVERT = 0 := by
    simp [memoryExpansionCost, memoryExpansionCost.μᵢ', MachineState.M, uint256_ofNat_toNat]
  have hZ : Z validJumps .REVERT { pre with stack := ⟨0⟩ :: ⟨0⟩ :: rest } =
      .ok ({ pre with stack := ⟨0⟩ :: ⟨0⟩ :: rest, gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }, 0) := by
    simp only [Z, W, hmem0, uint256_sub_zero, C'_REVERT]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure, List.length_cons]
    simp [hstack]
  set zmid : EVM.State :=
    { pre with stack := ⟨0⟩ :: ⟨0⟩ :: rest, gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }
  have hs := step_REVERT (fuel := fuel) (gasCost := 0) (arg := none) (pre := zmid)
    (μ₀ := ⟨0⟩) (μ₁ := ⟨0⟩) (rest := rest) rfl
  have hH : H (afterMachineOp 0 zmid MachineState.evmRevert ⟨0⟩ ⟨0⟩ rest).toMachineState .REVERT =
      some ByteArray.empty := by
    have hread : zmid.memory.readWithPadding 0 0 = ByteArray.empty := by
      have h0 : zmid.memory.readWithoutPadding 0 0 = ByteArray.empty := by
        unfold ByteArray.readWithoutPadding
        split
        · rfl
        · simp [ByteArray.extract, ByteArray.copySlice]; rfl
      simp [ByteArray.readWithPadding, h0, ffi.ByteArray.zeroes]
      rfl
    simp [afterMachineOp, MachineState.evmRevert, MachineState.evmReturn,
      H, EvmYul.EVM.State.replaceStackAndIncrPC, EvmYul.EVM.State.incrPC, hread]
  exact X_succ_of_revert hdec hZ hs hH rfl

/-- Generic `X` theorem for the 3-instruction `PUSH0; DUP1; REVERT` sink used at
    `0x000e`, `0x0021`, and `0x00a7` in `LeanSphincs.sol`: reverts with `ByteArray.empty`
    charging exactly `5` gas (`2 + 3 + 0`). -/
theorem X_push0_dup1_revert {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    (hdec0 : decodeAt pre = (.PUSH0, none))
    (hdec1 : decodeAt { pre with pc := pre.pc + ⟨1⟩ } = (.DUP1, none))
    (hdec2 : decodeAt { pre with pc := pre.pc + ⟨1⟩ + ⟨1⟩ } = (.REVERT, none))
    (hgas : 5 ≤ pre.gasAvailable.toNat)
    (hstack : pre.stack.length < 1022) :
    ∃ g : UInt256,
      X (fuel + 4) validJumps pre = .ok (.revert g ByteArray.empty) ∧
      pre.gasAvailable.toNat - g.toNat = 5 := by
  have hstep1 := xStepAt_PUSH0 (validJumps := validJumps) (fuel := fuel + 2) hdec0 (by omega) (by omega)
  set s1 := (stepPre 2 { pre with gasAvailable := pre.gasAvailable - UInt256.ofNat 0 }).replaceStackAndIncrPC
    (pre.stack.push ⟨0⟩)
  have hs1Gas : s1.gasAvailable.toNat = pre.gasAvailable.toNat - 2 := by
    simp only [s1, stepPre, EvmYul.EVM.State.replaceStackAndIncrPC, uint256_sub_zero]
    exact uint256_toNat_sub_of_le pre.gasAvailable 2 (by omega)
  have hdec1' : decodeAt { s1 with stack := ⟨0⟩ :: pre.stack } = (.DUP1, none) := hdec1
  have hstep2 := xStepAt_DUP1 (validJumps := validJumps) (fuel := fuel + 1) (pre := s1)
    (x := ⟨0⟩) (rest := pre.stack) hdec1' (by omega) (by omega)
  have hs1Eq : { s1 with stack := ⟨0⟩ :: pre.stack } = s1 := rfl
  rw [hs1Eq] at hstep2
  set s2 := (stepPre 3 { s1 with gasAvailable := s1.gasAvailable - UInt256.ofNat 0 }).replaceStackAndIncrPC
    (⟨0⟩ :: ⟨0⟩ :: pre.stack)
  have hs2Gas : s2.gasAvailable.toNat = pre.gasAvailable.toNat - 5 := by
    have h1 : s2.gasAvailable.toNat = s1.gasAvailable.toNat - 3 := by
      simp only [s2, stepPre, EvmYul.EVM.State.replaceStackAndIncrPC, uint256_sub_zero]
      exact uint256_toNat_sub_of_le s1.gasAvailable 3 (by omega)
    omega
  have hdec2' : decodeAt { s2 with stack := ⟨0⟩ :: ⟨0⟩ :: pre.stack } = (.REVERT, none) := hdec2
  have hrev := X_REVERT_zero_zero (validJumps := validJumps) (fuel := fuel) (pre := s2)
    (rest := pre.stack) hdec2' (by omega)
  have hs2Eq : { s2 with stack := ⟨0⟩ :: ⟨0⟩ :: pre.stack } = s2 := rfl
  rw [hs2Eq] at hrev
  have hreach : XReaches validJumps (fuel + 4) pre (fuel + 2) s2 :=
    XReaches.head hstep1 (XReaches.head hstep2 (XReaches.refl ..))
  refine ⟨s2.gasAvailable - UInt256.ofNat 0 - UInt256.ofNat 0, ?_, ?_⟩
  · rw [hreach.X_eq, hrev]
  · rw [uint256_sub_zero, uint256_sub_zero, hs2Gas]
    omega

end Bridge.Subroutines.XReachesDispatcher
