import Bridge.Subroutines.XReachesDispatcher
import Bridge.Keccak.Equivalence

/-!
# Reusable `EvmYul.EVM.Proof.Block.XStepAt` Opcode Lemmas (`Bridge.Subroutines.XReachesOps`)

Provides clean, zero-axiom `XStepAt` / `X_RETURN` lemmas over `EvmYul.EVM.X` for every EVM
opcode family appearing in unmodified `LeanSphincs.sol`'s deployed bytecode:
- Stack & control: `JUMPDEST`, `POP`, `JUMP`, `JUMPI` (taken / not taken), `PUSH4`, `PUSH8`, `PUSH32`, `DUP2..DUP8`, `SWAP1..SWAP5`
- Environment: `CALLDATASIZE`, `CALLVALUE`, `CALLDATALOAD`
- Arithmetic & bitwise: `ADD`, `SUB`, `MUL`, `AND`, `OR`, `SHL`, `SHR`, `BYTE`, `EQ`, `LT`, `GT`, `SLT`, `ISZERO`
- Memory & hashing: `MSTORE`, `RETURN`
-/

namespace Bridge.Subroutines.XReachesOps

open EvmYul EvmYul.EVM EvmYul.EVM.Proof EvmYul.EVM.Proof.Observation
open Bridge.Subroutines.XReachesDispatcher

private theorem uint256_sub_zero (x : UInt256) : x - UInt256.ofNat 0 = x := by
  cases x with | mk bv =>
  change UInt256.mk (bv - BitVec.ofNat 256 0) = UInt256.mk bv
  simp

private theorem C'_JUMPDEST (s : EVM.State) : C' s .JUMPDEST = 1 := by
  simp [C', GasConstants.Gjumpdest]

private theorem C'_CALLDATASIZE (s : EVM.State) : C' s .CALLDATASIZE = 2 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, GasConstants.Gbase]

private theorem C'_CALLVALUE (s : EVM.State) : C' s .CALLVALUE = 2 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, GasConstants.Gbase]

private theorem C'_POP (s : EVM.State) : C' s .POP = 2 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, GasConstants.Gbase]

private theorem C'_verylow (s : EVM.State) (op : Operation .EVM)
    (h : op ∈ [Operation.ADD, .SUB, .LT, .GT, .SLT, .EQ, .ISZERO, .AND, .OR, .BYTE, .SHL, .SHR,
               .CALLDATALOAD, .MSTORE, .PUSH1, .PUSH2, .PUSH4, .PUSH8, .PUSH32,
               .DUP1, .DUP2, .DUP3, .DUP4, .DUP5, .DUP6, .DUP7, .DUP8,
               .SWAP1, .SWAP2, .SWAP3, .SWAP4, .SWAP5]) :
    C' s op = 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
      InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, InstructionGasGroups.Wverylow,
      InstructionGasGroups.Wverylow.pushInstrsWithoutZero, InstructionGasGroups.Wverylow.dupInstrs,
      InstructionGasGroups.Wverylow.swapInstrs, GasConstants.Gverylow]

private theorem C'_JUMP (s : EVM.State) : C' s .JUMP = 8 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, InstructionGasGroups.Wverylow,
    InstructionGasGroups.Wverylow.pushInstrsWithoutZero, InstructionGasGroups.Wverylow.dupInstrs,
    InstructionGasGroups.Wverylow.swapInstrs, InstructionGasGroups.Wlow, InstructionGasGroups.Wmid,
    GasConstants.Gmid]

private theorem C'_JUMPI (s : EVM.State) : C' s .JUMPI = 10 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, InstructionGasGroups.Wverylow,
    InstructionGasGroups.Wverylow.pushInstrsWithoutZero, InstructionGasGroups.Wverylow.dupInstrs,
    InstructionGasGroups.Wverylow.swapInstrs, InstructionGasGroups.Wlow, InstructionGasGroups.Wmid,
    InstructionGasGroups.Whigh, GasConstants.Ghigh]

/-- Generic `XStepAt` for `JUMPDEST` (`Gjumpdest = 1` gas, `pcΔ = 1`). -/
theorem xStepAt_JUMPDEST {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    (hdec : decodeAt pre = (.JUMPDEST, none))
    (hgas : 1 ≤ pre.gasAvailable.toNat)
    (hstack : pre.stack.length ≤ 1024) :
    XStepAt validJumps (fuel + 1) 1 pre
      ((stepPre 1 pre).incrPC) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, C'_JUMPDEST,
      uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    simp [hstack]
  · simp only [hdec]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `CALLDATASIZE` (`Gbase = 2` gas, `pcΔ = 1`). -/
theorem xStepAt_CALLDATASIZE {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    (hdec : decodeAt pre = (.CALLDATASIZE, none))
    (hgas : 2 ≤ pre.gasAvailable.toNat)
    (hstack : pre.stack.length < 1024) :
    XStepAt validJumps (fuel + 1) 2 pre
      ((stepPre 2 pre).replaceStackAndIncrPC (pre.stack.push (UInt256.ofNat pre.executionEnv.calldata.size))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, C'_CALLDATASIZE,
      uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    simp [hstack]
  · simp only [hdec]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `CALLVALUE` (`Gbase = 2` gas, `pcΔ = 1`). -/
theorem xStepAt_CALLVALUE {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    (hdec : decodeAt pre = (.CALLVALUE, none))
    (hgas : 2 ≤ pre.gasAvailable.toNat)
    (hstack : pre.stack.length < 1024) :
    XStepAt validJumps (fuel + 1) 2 pre
      ((stepPre 2 pre).replaceStackAndIncrPC (pre.stack.push pre.executionEnv.weiValue)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, C'_CALLVALUE,
      uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    simp [hstack]
  · simp only [hdec]; rfl
  · simp only [hdec]; rfl

private theorem notIn_some_false_of_contains {dest : UInt256} {validJumps : Array UInt256}
    (h : validJumps.contains dest = true) : X.notIn (some dest) validJumps = false := by
  unfold X.notIn X.belongs
  simp only [h, Bool.not_true]

/-- Generic `XStepAt` for `CALLDATALOAD` (`Gverylow = 3` gas, `pcΔ = 1`). -/
theorem xStepAt_CALLDATALOAD {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {off : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.CALLDATALOAD, none))
    (hstack : pre.stack = off :: rest)
    (hrest : rest.length < 1024)
    (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC
        (rest.push (EvmYul.State.calldataload pre.toState off))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .CALLDATALOAD (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 1) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 1 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]
    rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `ISZERO` (`Gverylow = 3` gas, `pcΔ = 1`). -/
theorem xStepAt_ISZERO {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.ISZERO, none))
    (hstack : pre.stack = a :: rest)
    (hrest : rest.length < 1024)
    (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (rest.push (if a == ⟨0⟩ then ⟨1⟩ else ⟨0⟩))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .ISZERO (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 1) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 1 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]
    rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `JUMPI` when condition is **zero** (branch not taken, `Ghigh = 10`, `pcΔ = 1`). -/
theorem xStepAt_JUMPI_false {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {dest : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.JUMPI, none))
    (hstack : pre.stack = dest :: ⟨0⟩ :: rest)
    (hrest : rest.length ≤ 1024)
    (hgas : 10 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 10 pre
      ((stepPre 10 pre).replaceStackAndIncrPC rest) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, C'_JUMPI,
      uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2) := by rw [hstack]; simp; omega
    have h1 : pre.stack[1]? = some ⟨0⟩ := by rw [hstack]; rfl
    simp [hlen, hnot, h1]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]
    rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `JUMPI` when condition is **nonzero** and `validJumps.contains dest` (`Ghigh = 10`). -/
theorem xStepAt_JUMPI_true {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {dest cond : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.JUMPI, none))
    (hstack : pre.stack = dest :: cond :: rest)
    (hcond : cond ≠ ⟨0⟩)
    (hvalid : validJumps.contains dest = true)
    (hrest : rest.length ≤ 1024)
    (hgas : 10 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 10 pre
      ({ (stepPre 10 pre) with stack := rest, pc := dest }) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, C'_JUMPI,
      uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2) := by rw [hstack]; simp; omega
    have h0 : pre.stack[0]? = some dest := by rw [hstack]; rfl
    simp [hlen, hnot, h0, notIn_some_false_of_contains hvalid]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]
    have hbne : (cond != (⟨0⟩ : UInt256)) = true := bne_iff_ne.mpr hcond
    change Except.ok { (stepPre 10 pre) with pc := if (cond != (⟨0⟩ : UInt256)) = true then dest else pre.pc + (⟨1⟩ : UInt256), stack := rest } = _
    rw [hbne]
    rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `JUMP` when `validJumps.contains dest` (`Gmid = 8`). -/
theorem xStepAt_JUMP {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {dest : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.JUMP, none))
    (hstack : pre.stack = dest :: rest)
    (hvalid : validJumps.contains dest = true)
    (hrest : rest.length ≤ 1024)
    (hgas : 8 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 8 pre
      ({ (stepPre 8 pre) with stack := rest, pc := dest }) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, C'_JUMP,
      uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 1) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 1) := by rw [hstack]; simp; omega
    have h0 : pre.stack[0]? = some dest := by rw [hstack]; rfl
    simp [hlen, hnot, h0, notIn_some_false_of_contains hvalid]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]
    rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `PUSH4` (`Gverylow = 3`, `pcΔ = 5`). -/
theorem xStepAt_PUSH4 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State} {v : UInt256}
    (hdec : decodeAt pre = (.PUSH4, some (v, 4)))
    (hgas : 3 ≤ pre.gasAvailable.toNat)
    (hstack : pre.stack.length < 1024) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (pre.stack.push v) (pcΔ := 5)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .PUSH4 (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    simp [hstack]
  · simp only [hdec]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `PUSH8` (`Gverylow = 3`, `pcΔ = 9`). -/
theorem xStepAt_PUSH8 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State} {v : UInt256}
    (hdec : decodeAt pre = (.PUSH8, some (v, 8)))
    (hgas : 3 ≤ pre.gasAvailable.toNat)
    (hstack : pre.stack.length < 1024) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (pre.stack.push v) (pcΔ := 9)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .PUSH8 (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    simp [hstack]
  · simp only [hdec]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `PUSH32` (`Gverylow = 3`, `pcΔ = 33`). -/
theorem xStepAt_PUSH32 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State} {v : UInt256}
    (hdec : decodeAt pre = (.PUSH32, some (v, 32)))
    (hgas : 3 ≤ pre.gasAvailable.toNat)
    (hstack : pre.stack.length < 1024) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (pre.stack.push v) (pcΔ := 33)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .PUSH32 (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure]
    simp [hstack]
  · simp only [hdec]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for binary verylow ops (`ADD`, `LT`, `GT`, `SLT`, `EQ`, `SHR`). -/
theorem xStepAt_ADD {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.ADD, none)) (hstack : pre.stack = a :: b :: rest)
    (hrest : rest.length < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre ((stepPre 3 pre).replaceStackAndIncrPC (rest.push (a + b))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .ADD (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

theorem xStepAt_LT {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.LT, none)) (hstack : pre.stack = a :: b :: rest)
    (hrest : rest.length < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (rest.push (UInt256.lt a b))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .LT (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

theorem xStepAt_GT {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.GT, none)) (hstack : pre.stack = a :: b :: rest)
    (hrest : rest.length < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (rest.push (UInt256.gt a b))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .GT (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

theorem xStepAt_SLT {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.SLT, none)) (hstack : pre.stack = a :: b :: rest)
    (hrest : rest.length < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (rest.push (UInt256.slt a b))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .SLT (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

theorem xStepAt_EQ {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.EQ, none)) (hstack : pre.stack = a :: b :: rest)
    (hrest : rest.length < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (rest.push (UInt256.eq a b))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .EQ (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

theorem xStepAt_SHR {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {s x : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.SHR, none)) (hstack : pre.stack = s :: x :: rest)
    (hrest : rest.length < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (rest.push (UInt256.shiftRight x s))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .SHR (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

theorem xStepAt_SHL {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {s x : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.SHL, none)) (hstack : pre.stack = s :: x :: rest)
    (hrest : rest.length < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (rest.push (UInt256.shiftLeft x s))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .SHL (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

theorem xStepAt_AND {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.AND, none)) (hstack : pre.stack = a :: b :: rest)
    (hrest : rest.length < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (rest.push (UInt256.land a b))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .AND (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

theorem xStepAt_OR {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.OR, none)) (hstack : pre.stack = a :: b :: rest)
    (hrest : rest.length < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (rest.push (UInt256.lor a b))) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .OR (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 2 + 1) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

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

/-- Generic `XStepAt` for `MSTORE` at offset `0x40` from `activeWords = 0` (`9` expansion + `3` base = `12` gas). -/
theorem xStepAt_MSTORE_40_80 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {val : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.MSTORE, none))
    (hstack : pre.stack = ⟨0x40⟩ :: val :: rest)
    (haw : pre.activeWords = ⟨0⟩)
    (hrest : rest.length ≤ 1024)
    (hgas : 12 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      (afterMachineOp 3 { pre with gasAvailable := pre.gasAvailable - UInt256.ofNat 9 }
        MachineState.mstore ⟨0x40⟩ val rest) := by
  apply Observation.xStepAt_MSTORE (mid := { pre with gasAvailable := pre.gasAvailable - UInt256.ofNat 9 }) hdec _ hstack
  have hmem : memoryExpansionCost pre .MSTORE = 9 := by
    simp only [memoryExpansionCost, memoryExpansionCost.μᵢ', Cₘ, haw, hstack, GasConstants.Gmemory,
      List.getElem?_cons_zero, Option.getD_some]
    decide
  have hsub : (pre.gasAvailable - UInt256.ofNat 9).toNat = pre.gasAvailable.toNat - 9 :=
    uint256_toNat_sub_of_le pre.gasAvailable 9 (by omega)
  simp only [Z, W, hmem, C'_verylow _ .MSTORE (by simp)]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
  have hlen : ¬ (pre.stack.length < 2) := by rw [hstack]; simp
  have hnot : ¬ (1024 < pre.stack.length - 2) := by rw [hstack]; simp; omega
  simp [hlen, hnot]

/-- Generic `XStepAt` for `DUP4` (`Gverylow = 3`, `pcΔ = 1`). -/
theorem xStepAt_DUP4 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b c d : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.DUP4, none)) (hstack : pre.stack = a :: b :: c :: d :: rest)
    (hrest : rest.length + 4 < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (d :: a :: b :: c :: d :: rest)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .DUP4 (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 4) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 4 + 5) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `DUP5` (`Gverylow = 3`, `pcΔ = 1`). -/
theorem xStepAt_DUP5 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b c d e : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.DUP5, none)) (hstack : pre.stack = a :: b :: c :: d :: e :: rest)
    (hrest : rest.length + 5 < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (e :: a :: b :: c :: d :: e :: rest)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .DUP5 (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 5) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 5 + 6) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `DUP6` (`Gverylow = 3`, `pcΔ = 1`). -/
theorem xStepAt_DUP6 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b c d e f : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.DUP6, none)) (hstack : pre.stack = a :: b :: c :: d :: e :: f :: rest)
    (hrest : rest.length + 6 < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (f :: a :: b :: c :: d :: e :: f :: rest)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .DUP6 (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 6) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 6 + 7) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `DUP7` (`Gverylow = 3`, `pcΔ = 1`). -/
theorem xStepAt_DUP7 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b c d e f g : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.DUP7, none)) (hstack : pre.stack = a :: b :: c :: d :: e :: f :: g :: rest)
    (hrest : rest.length + 7 < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (g :: a :: b :: c :: d :: e :: f :: g :: rest)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .DUP7 (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 7) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 7 + 8) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `DUP8` (`Gverylow = 3`, `pcΔ = 1`). -/
theorem xStepAt_DUP8 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b c d e f g h : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.DUP8, none)) (hstack : pre.stack = a :: b :: c :: d :: e :: f :: g :: h :: rest)
    (hrest : rest.length + 8 < 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (h :: a :: b :: c :: d :: e :: f :: g :: h :: rest)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .DUP8 (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 8) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 8 + 9) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `SWAP4` (`Gverylow = 3`, `pcΔ = 1`). -/
theorem xStepAt_SWAP4 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b c d e : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.SWAP4, none)) (hstack : pre.stack = a :: b :: c :: d :: e :: rest)
    (hrest : rest.length + 5 ≤ 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (e :: b :: c :: d :: a :: rest)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .SWAP4 (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 5) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 5 + 5) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

/-- Generic `XStepAt` for `SWAP5` (`Gverylow = 3`, `pcΔ = 1`). -/
theorem xStepAt_SWAP5 {validJumps : Array UInt256} {fuel : Nat} {pre : EVM.State}
    {a b c d e f : UInt256} {rest : Stack UInt256}
    (hdec : decodeAt pre = (.SWAP5, none)) (hstack : pre.stack = a :: b :: c :: d :: e :: f :: rest)
    (hrest : rest.length + 6 ≤ 1024) (hgas : 3 ≤ pre.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 pre
      ((stepPre 3 pre).replaceStackAndIncrPC (f :: b :: c :: d :: e :: a :: rest)) := by
  refine ⟨pre, ?_, ?_, ?_⟩
  · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
      C'_verylow _ .SWAP5 (by simp), uint256_sub_zero]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind, pure, Except.pure]
    have hlen : ¬ (pre.stack.length < 6) := by rw [hstack]; simp
    have hnot : ¬ (1024 < pre.stack.length - 6 + 6) := by rw [hstack]; simp; omega
    simp [hlen, hnot]
  · simp only [hdec, StepOk, Step, EVM.step, stepPre, hstack]; rfl
  · simp only [hdec]; rfl

end Bridge.Subroutines.XReachesOps
