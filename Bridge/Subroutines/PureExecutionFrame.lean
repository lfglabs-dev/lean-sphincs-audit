import Bridge.Subroutines.PureBytecodeFrame
import EvmYul.EVM.Proof.Block

/-!
# Pure-Execution `accountMap` & `logSeries` Frame Theorem (`Bridge.Subroutines.PureExecutionFrame`)

Proves in Lean's kernel over `EvmYul.EVM.X` that any execution using only the strictly pure
opcode subset of `LeanSphincs.sol` (`isPureOp`) preserves `accountMap`, `substate.logSeries`,
and `executionEnv` across every single `step`, `Z`, and full `X` run!
-/

namespace Bridge.Subroutines.PureExecutionFrame

open EvmYul EvmYul.EVM EvmYul.EVM.Proof

/-- Strictly pure EVM operations used in `LeanSphincs.sol` (plus `STOP`), none of which can
    modify `accountMap`, `substate.logSeries`, or `executionEnv`. -/
def isPureOp : Operation .EVM → Bool
  | .STOP => true
  | .ADD | .MUL | .SUB => true
  | .LT | .GT | .SLT | .EQ | .ISZERO => true
  | .AND | .OR | .BYTE | .SHL | .SHR => true
  | .KECCAK256 => true
  | .CALLVALUE | .CALLDATALOAD | .CALLDATASIZE | .CALLDATACOPY => true
  | .POP | .MSTORE | .JUMP | .JUMPI | .JUMPDEST => true
  | .PUSH0 | .PUSH1 | .PUSH2 | .PUSH3 | .PUSH4 | .PUSH5 | .PUSH6 | .PUSH7 | .PUSH8
  | .PUSH9 | .PUSH10 | .PUSH11 | .PUSH12 | .PUSH13 | .PUSH14 | .PUSH15 | .PUSH16
  | .PUSH17 | .PUSH18 | .PUSH19 | .PUSH20 | .PUSH21 | .PUSH22 | .PUSH23 | .PUSH24
  | .PUSH25 | .PUSH26 | .PUSH27 | .PUSH28 | .PUSH29 | .PUSH30 | .PUSH31 | .PUSH32 => true
  | .DUP1 | .DUP2 | .DUP3 | .DUP4 | .DUP5 | .DUP6 | .DUP7 | .DUP8
  | .DUP9 | .DUP10 | .DUP11 | .DUP12 | .DUP13 | .DUP14 | .DUP15 | .DUP16 => true
  | .SWAP1 | .SWAP2 | .SWAP3 | .SWAP4 | .SWAP5 | .SWAP6 | .SWAP7 | .SWAP8
  | .SWAP9 | .SWAP10 | .SWAP11 | .SWAP12 | .SWAP13 | .SWAP14 | .SWAP15 | .SWAP16 => true
  | .RETURN | .REVERT => true
  | _ => false

/-- State-frame predicate: `post` has identical `accountMap`, `substate.logSeries`, and
    `executionEnv` to `pre`. -/
def SameObsFrame (pre post : EVM.State) : Prop :=
  post.accountMap = pre.accountMap ∧
  post.substate.logSeries = pre.substate.logSeries ∧
  post.executionEnv = pre.executionEnv

private theorem dup_frame {n : Nat} {pre post : EVM.State} (h : EvmYul.dup n pre = .ok post) :
    SameObsFrame pre post := by
  unfold EvmYul.dup at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

private theorem swap_frame {n : Nat} {pre post : EVM.State} (h : EvmYul.swap n pre = .ok post) :
    SameObsFrame pre post := by
  unfold EvmYul.swap at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  · cases h

private theorem evmUnOp_frame {f : Primop.Unary} {pre post : EVM.State}
    (h : EvmYul.EVM.execUnOp f pre = .ok post) :
    SameObsFrame pre post := by
  unfold EvmYul.EVM.execUnOp at h
  cases hs : pre.stack.pop <;> simp [hs] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem evmBinOp_frame {f : Primop.Binary} {pre post : EVM.State}
    (h : EvmYul.EVM.execBinOp f pre = .ok post) :
    SameObsFrame pre post := by
  unfold EvmYul.EVM.execBinOp at h
  cases hs : pre.stack.pop2 <;> simp [hs] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem evmExecEnvOp_frame {f : ExecutionEnv .EVM → UInt256} {pre post : EVM.State}
    (h : EvmYul.EVM.executionEnvOp f pre = .ok post) :
    SameObsFrame pre post := by
  unfold EvmYul.EVM.executionEnvOp at h
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem binaryMachineStateOp_frame {f : MachineState → UInt256 → UInt256 → MachineState}
    {pre post : EVM.State} (h : EvmYul.EVM.binaryMachineStateOp f pre = .ok post) :
    SameObsFrame pre post := by
  unfold EvmYul.EVM.binaryMachineStateOp at h
  cases hs : pre.stack.pop2 <;> simp [hs] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem binaryMachineStateOp'_frame {f : MachineState → UInt256 → UInt256 → UInt256 × MachineState}
    {pre post : EVM.State} (h : EvmYul.EVM.binaryMachineStateOp' f pre = .ok post) :
    SameObsFrame pre post := by
  unfold EvmYul.EVM.binaryMachineStateOp' at h
  cases hs : pre.stack.pop2 <;> simp [hs] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem unaryStateOp_pure_frame {f : EvmYul.State .EVM → UInt256 → UInt256}
    {pre post : EVM.State}
    (h : EvmYul.EVM.unaryStateOp (fun s v => (s, f s v)) pre = .ok post) :
    SameObsFrame pre post := by
  unfold EvmYul.EVM.unaryStateOp at h
  cases hs : pre.stack.pop <;> simp [hs] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem calldatacopy_frame {pre post : EVM.State}
    (h : EvmYul.EVM.ternaryCopyOp .calldatacopy pre = .ok post) :
    SameObsFrame pre post := by
  unfold EvmYul.EVM.ternaryCopyOp at h
  cases hs : pre.stack.pop3 <;> simp [hs] at h
  cases h; exact ⟨rfl, rfl, rfl⟩

private theorem yulStep_pure_frame
    {w : Operation .EVM} {arg : Option (UInt256 × Nat)}
    {pre post : EVM.State}
    (hpure : isPureOp w = true)
    (hstep : EvmYul.step w arg pre = .ok post) :
    SameObsFrame pre post := by
  cases w with
  | StopArith op =>
    cases op <;> simp [isPureOp] at hpure
    case STOP =>
      dsimp only [EvmYul.step] at hstep
      cases hstep; exact ⟨rfl, rfl, rfl⟩
    all_goals exact evmBinOp_frame hstep
  | CompBit op =>
    cases op <;> simp [isPureOp] at hpure
    case ISZERO => exact evmUnOp_frame hstep
    all_goals exact evmBinOp_frame hstep
  | Keccak op =>
    cases op
    exact binaryMachineStateOp'_frame (f := MachineState.keccak256) hstep
  | Env op =>
    cases op <;> simp [isPureOp] at hpure
    case CALLVALUE | CALLDATASIZE => exact evmExecEnvOp_frame hstep
    case CALLDATALOAD => exact unaryStateOp_pure_frame hstep
    case CALLDATACOPY => exact calldatacopy_frame hstep
  | StackMemFlow op =>
    cases op <;> simp [isPureOp] at hpure
    case POP | JUMP =>
      dsimp only [EvmYul.step] at hstep
      cases hs : pre.stack.pop <;> simp [hs] at hstep
      cases hstep; exact ⟨rfl, rfl, rfl⟩
    case MSTORE =>
      exact binaryMachineStateOp_frame hstep
    case JUMPI =>
      dsimp only [EvmYul.step] at hstep
      cases hs : pre.stack.pop2 <;> simp [hs] at hstep
      cases hstep; exact ⟨rfl, rfl, rfl⟩
    case JUMPDEST =>
      dsimp only [EvmYul.step] at hstep
      cases hstep; exact ⟨rfl, rfl, rfl⟩
  | Push op =>
    cases op
    case PUSH0 =>
      dsimp only [EvmYul.step] at hstep
      cases hstep; exact ⟨rfl, rfl, rfl⟩
    all_goals (dsimp only [EvmYul.step] at hstep; cases arg <;> simp at hstep; cases hstep; exact ⟨rfl, rfl, rfl⟩)
  | Dup op =>
    cases op <;> exact dup_frame hstep
  | Exchange op =>
    cases op <;> exact swap_frame hstep
  | System op =>
    cases op <;> simp [isPureOp] at hpure
    case RETURN | REVERT =>
      exact binaryMachineStateOp_frame hstep
  | Block op => cases op <;> simp [isPureOp] at hpure
  | Log op => cases op <;> simp [isPureOp] at hpure

/-- Every `isPureOp` instruction executed by `EvmYul.EVM.step` preserves `accountMap`,
    `substate.logSeries`, and `executionEnv`. -/
theorem step_pure_frame
    {fuel gasCost : Nat} {w : Operation .EVM} {arg : Option (UInt256 × Nat)}
    {pre post : EVM.State}
    (hpure : isPureOp w = true)
    (hstep : EvmYul.EVM.step fuel gasCost (some (w, arg)) pre = .ok post) :
    SameObsFrame pre post := by
  cases fuel with
  | zero => simp [EvmYul.EVM.step] at hstep
  | succ f =>
    have hnotSys : ∀ s : EVM.State,
        EvmYul.EVM.step (f + 1) gasCost (some (w, arg)) s =
        EvmYul.step w arg
          { s with execLength := s.execLength + 1,
                   gasAvailable := s.gasAvailable - UInt256.ofNat gasCost } := by
      intro s
      cases w with
      | System op => cases op <;> simp [isPureOp] at hpure <;> rfl
      | _ => rfl
    rw [hnotSys] at hstep
    simpa [SameObsFrame] using yulStep_pure_frame hpure hstep

/-- Every `EvmYul.EVM.Proof.Z` acceptance preserves `accountMap`, `substate.logSeries`, and
    `executionEnv` (direct corollary of `Z_ok_state`). -/
theorem Z_ok_frame
    {validJumps : Array UInt256} {w : Operation .EVM} {pre zmid : EVM.State} {gasCost : Nat}
    (hZ : EvmYul.EVM.Proof.Z validJumps w pre = .ok (zmid, gasCost)) :
    SameObsFrame pre zmid := by
  have h := Z_ok_state hZ
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

/-- **General Pure-Execution Frame Theorem for `EvmYul.EVM.X`**:
    Given any state invariant `Inv : EVM.State → Prop` such that:
    1. Every state satisfying `Inv` decodes to a pure opcode (`isPureOp = true`), and
    2. Every non-halting `X` step preserves `Inv`,
    then whenever `X fuel validJumps pre = .ok (.success post out)`, `post` has the exact same
    `accountMap` and `substate.logSeries` as `pre`. -/
theorem X_pure_preserves_accountMap_logSeries
    (validJumps : Array UInt256)
    (Inv : EVM.State → Prop)
    (hInvPure : ∀ s, Inv s → isPureOp (decodeAt s).1 = true)
    (hInvStep : ∀ f g s s', Inv s → XStepAt validJumps f g s s' → Inv s') :
    ∀ (fuel : Nat) (pre post : EVM.State) (out : ByteArray),
      Inv pre →
      X fuel validJumps pre = .ok (.success post out) →
      post.accountMap = pre.accountMap ∧ post.substate.logSeries = pre.substate.logSeries := by
  intro fuel
  induction fuel with
  | zero =>
      intro pre post out _ hX
      simp [X] at hX
  | succ f ih =>
      intro pre post out hInv hX
      have hpure : isPureOp (decodeAt pre).1 = true := hInvPure pre hInv
      have hdec : decodeAt pre = ((decodeAt pre).1, (decodeAt pre).2) := by rfl
      cases hZ : EvmYul.EVM.Proof.Z validJumps (decodeAt pre).1 pre with
      | error e =>
          rw [X_succ_of_Z_error hdec hZ] at hX
          cases hX
      | ok zres =>
          obtain ⟨zmid, gasCost⟩ := zres
          have hZf := Z_ok_frame hZ
          cases hs : EvmYul.EVM.step f gasCost (some (decodeAt pre)) zmid with
          | error e =>
              rw [X_succ_of_step_error hdec hZ hs] at hX
              cases hX
          | ok mid =>
              have hsf := step_pure_frame hpure hs
              cases hH : H mid.toMachineState (decodeAt pre).1 with
              | none =>
                  rw [X_succ_of_continue hdec hZ hs hH] at hX
                  have hstepAt : XStepAt validJumps f gasCost pre mid := ⟨zmid, hZ, hs, hH⟩
                  have hInvMid : Inv mid := hInvStep f gasCost pre mid hInv hstepAt
                  obtain ⟨hAcc, hLog⟩ := ih mid post out hInvMid hX
                  exact ⟨hAcc.trans (hsf.1.trans hZf.1), hLog.trans (hsf.2.1.trans hZf.2.1)⟩
              | some o =>
                  by_cases hrev : (decodeAt pre).1 = .REVERT
                  · rw [X_succ_of_revert hdec hZ hs hH hrev] at hX
                    cases hX
                  · rw [X_succ_of_halt hdec hZ hs hH hrev] at hX
                    cases hX
                    exact ⟨hsf.1.trans hZf.1, hsf.2.1.trans hZf.2.1⟩

end Bridge.Subroutines.PureExecutionFrame
