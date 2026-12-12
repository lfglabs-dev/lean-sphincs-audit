import Bridge.Subroutines.SymBB

/-!
# Soundness of `SymBB` over `EvmYul.EVM.X` (`Bridge.Subroutines.SymBBSound`)

Proves the master soundness theorem `XReaches_of_execSymOps`: any straight-line basic
block validated by `checkCode` and symbolically executed by `execSymOps` induces a
zero-axiom `EvmYul.EVM.Proof.Block.XReaches` certificate over `EvmYul.EVM.X`,
preserving `executionEnv`, `accountMap`, and `logSeries` definitionally.
-/

namespace Bridge.Subroutines.SymBBSound

open EvmYul EvmYul.EVM EvmYul.EVM.Proof EvmYul.EVM.Proof.Observation
open Bridge.Subroutines.XReachesDispatcher Bridge.Subroutines.XReachesOps
open Bridge.Subroutines.SymBB

private theorem uint256_ofNat_toNat (x : UInt256) : UInt256.ofNat x.toNat = x := by
  cases x with | mk bv =>
  change UInt256.mk (BitVec.ofNat 256 bv.toNat) = UInt256.mk bv
  simp

private theorem uint256_sub_zero (x : UInt256) : x - UInt256.ofNat 0 = x := by
  cases x with | mk bv =>
  change UInt256.mk (bv - BitVec.ofNat 256 0) = UInt256.mk bv
  simp

private theorem uint256_sub_sub (x : UInt256) (a b : Nat) :
    (x - UInt256.ofNat a) - UInt256.ofNat b = x - UInt256.ofNat (a + b) := by
  cases x with | mk bv =>
  change UInt256.mk ((bv - BitVec.ofNat 256 a) - BitVec.ofNat 256 b) =
    UInt256.mk (bv - BitVec.ofNat 256 (a + b))
  congr 1
  rw [BitVec.sub_sub, ← BitVec.ofNat_add]

private theorem uint256_add_ofNat (x : UInt256) (k : Nat) :
    x + UInt256.ofNat k = UInt256.ofNat (x.toNat + k) := by
  cases x with | mk bv =>
  change UInt256.mk (bv + BitVec.ofNat 256 k) = UInt256.mk (BitVec.ofNat 256 (bv.toNat + k))
  congr 1
  rw [BitVec.ofNat_add]
  simp

private theorem uint256_add_mk (x : UInt256) (k : Nat) :
    x + ⟨BitVec.ofNat 256 k⟩ = UInt256.ofNat (x.toNat + k) :=
  uint256_add_ofNat x k

private theorem uint256_toNat_ofNat_of_lt {n : Nat} (h : n < 2 ^ 256) :
    (UInt256.ofNat n).toNat = n := by
  change (BitVec.ofNat 256 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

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

private theorem SymOp.step_gas_shift (env : ExecutionEnv .EVM) (st : SymState) (g0 : Nat) (op : SymOp) :
    op.step env { st with gas := g0 + st.gas } =
      (op.step env st).map (fun r => { r with gas := g0 + r.gas }) := by
  cases op <;> simp only [SymOp.step] <;>
    split <;>
    (try rfl) <;>
    (try (split <;> simp [Nat.add_assoc])) <;>
    simp [Nat.add_assoc]

private theorem execSymOps_gas_shift (env : ExecutionEnv .EVM) (ops : List SymOp) (st : SymState) (g0 : Nat) :
    execSymOps env { st with gas := g0 + st.gas } ops =
      (execSymOps env st ops).map (fun r => { r with gas := g0 + r.gas }) := by
  induction ops generalizing st with
  | nil => simp [execSymOps]
  | cons op rest ih =>
    simp only [execSymOps]
    rw [SymOp.step_gas_shift]
    cases h1 : op.step env st with
    | none => rfl
    | some st1 =>
      simp only [Option.map_some]
      exact ih st1

private theorem C'_verylow_all {s : EVM.State} {op : Operation .EVM}
    (h : op ∈ [Operation.ADD, .SUB, .LT, .GT, .SLT, .EQ, .ISZERO, .AND, .OR, .BYTE, .SHL, .SHR,
               .CALLDATALOAD, .MSTORE,
               .PUSH1, .PUSH2, .PUSH3, .PUSH4, .PUSH5, .PUSH8, .PUSH9, .PUSH11, .PUSH13,
               .PUSH16, .PUSH17, .PUSH18, .PUSH22, .PUSH31, .PUSH32,
               .DUP1, .DUP2, .DUP3, .DUP4, .DUP5, .DUP6, .DUP7, .DUP8, .DUP9, .DUP10, .DUP11, .DUP12, .DUP13,
               .SWAP1, .SWAP2, .SWAP3, .SWAP4, .SWAP5, .SWAP6, .SWAP7]) :
    C' s op = 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
      InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, InstructionGasGroups.Wverylow,
      InstructionGasGroups.Wverylow.pushInstrsWithoutZero, InstructionGasGroups.Wverylow.dupInstrs,
      InstructionGasGroups.Wverylow.swapInstrs, GasConstants.Gverylow]

private theorem C'_MUL {s : EVM.State} : C' s .MUL = 5 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, InstructionGasGroups.Wverylow,
    InstructionGasGroups.Wverylow.pushInstrsWithoutZero, InstructionGasGroups.Wverylow.dupInstrs,
    InstructionGasGroups.Wverylow.swapInstrs, InstructionGasGroups.Wlow, GasConstants.Glow]

private theorem C'_POP {s : EVM.State} : C' s .POP = 2 := by
  simp [C', InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, GasConstants.Gbase]

private theorem C'_CALLDATACOPY {s : EVM.State} (dst src sz : UInt256) (rest : List UInt256)
    (hst : s.stack = dst :: src :: sz :: rest) :
    C' s .CALLDATACOPY = 3 + 3 * ((sz.toNat + 31) / 32) := by
  simp [C', CcopyPure, hst, InstructionGasGroups.Wcopy, GasConstants.Gverylow, GasConstants.Gcopy,
    List.getElem?_cons_succ, List.getElem?_cons_zero]

private theorem C'_KECCAK256 {s : EVM.State} (off sz : UInt256) (rest : List UInt256)
    (hst : s.stack = off :: sz :: rest) :
    C' s .KECCAK256 = 30 + 6 * ((sz.toNat + 31) / 32) := by
  simp [C', hst, InstructionGasGroups.Wcopy, InstructionGasGroups.Wextaccount,
    InstructionGasGroups.Wzero, InstructionGasGroups.Wbase, InstructionGasGroups.Wverylow,
    InstructionGasGroups.Wverylow.pushInstrsWithoutZero, InstructionGasGroups.Wverylow.dupInstrs,
    InstructionGasGroups.Wverylow.swapInstrs, InstructionGasGroups.Wlow, InstructionGasGroups.Wmid,
    InstructionGasGroups.Whigh, InstructionGasGroups.Wcall, Ckeccak256Pure,
    GasConstants.Gkeccak256, GasConstants.Gkeccak256word,
    List.getElem?_cons_succ, List.getElem?_cons_zero]

private theorem getLast!_eq_getElem_length_sub_one {α : Type} [Inhabited α] :
    ∀ (l : List α) (h : 0 < l.length), l.getLast! = l[l.length - 1]'(by omega)
  | [], h => by simp at h
  | [x], _ => rfl
  | _ :: y :: ys, _ => by
    have ih := getLast!_eq_getElem_length_sub_one (y :: ys) (by simp)
    simpa [List.getLast!] using ih

private theorem take_getLast_eq_getElem {α : Type} [Inhabited α] (l : List α) (k : Nat)
    (hk1 : 1 ≤ k) (hk2 : k ≤ l.length) :
    (l.take k).getLast! = l[k - 1]'(by omega) := by
  have hlen : (l.take k).length = k := by simp [List.length_take, Nat.min_eq_left hk2]
  rw [getLast!_eq_getElem_length_sub_one (l.take k) (by omega)]
  simp [hlen]

private theorem list_set_eq_take_cons_drop {α : Type} :
    ∀ (l : List α) (i : Nat) (a : α), i < l.length →
      l.set i a = l.take i ++ a :: l.drop (i + 1)
  | [], _, _, h => by simp at h
  | _ :: xs, 0, a, _ => rfl
  | x :: xs, i + 1, a, h => by
    simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
    congr 1
    exact list_set_eq_take_cons_drop xs i a (by simp at h; omega)

private theorem swap_list_eq {α : Type} [Inhabited α] (k : Nat) (top : α) (rest : List α)
    (hk1 : 1 ≤ k) (hk2 : k - 1 < rest.length) :
    let l := top :: rest
    let tk := l.take (k + 1)
    let bot := l.drop (k + 1)
    tk.getLast! :: tk.tail!.dropLast ++ [tk.head!] ++ bot =
      rest[k - 1] :: rest.set (k - 1) top := by
  intro l tk bot
  have hlen : tk.length = k + 1 := by
    simp [tk, l, List.length_take]; omega
  have hlast : tk.getLast! = rest[k - 1] := by
    rw [getLast!_eq_getElem_length_sub_one tk (by omega)]
    simp only [hlen, Nat.add_sub_cancel, tk, l, List.getElem_take]
    cases k with
    | zero => omega
    | succ m => rfl
  have hhead : tk.head! = top := by simp [tk, l]
  have htail : tk.tail! = rest.take k := by simp [tk, l]
  have hdropLast : (rest.take k).dropLast = rest.take (k - 1) := by
    rw [List.dropLast_eq_take]
    simp [List.length_take, Nat.min_eq_left (by omega : k ≤ rest.length), List.take_take]
  have hbot : bot = rest.drop k := by simp [bot, l]
  rw [hlast, hhead, htail, hdropLast, hbot]
  have hset : rest.set (k - 1) top = rest.take (k - 1) ++ top :: rest.drop k := by
    have h1 := list_set_eq_take_cons_drop rest (k - 1) top hk2
    have hidx : k - 1 + 1 = k := by omega
    rwa [hidx] at h1
  rw [hset]
  simp [List.append_assoc]

/-- Transport `XStepAt` along post-state equality. -/
private theorem xStepAt_of_eq {validJumps : Array UInt256} {fuel g : Nat} {pre post1 post2 : EVM.State}
    (h : XStepAt validJumps fuel g pre post1) (heq : post1 = post2) :
    XStepAt validJumps fuel g pre post2 := heq ▸ h

private theorem decodeAt_eq {s : EVM.State} {d : Operation .EVM × Option (UInt256 × Nat)}
    (h : decode s.executionEnv.code s.pc = some d) : decodeAt s = d := by
  unfold decodeAt; rw [h]; rfl

/-- Helper: `stepPre` + `replaceStackAndIncrPC` equals flat record update. -/
private theorem stepPre_replace_eq (s : EVM.State) (g : Nat) (st : Stack UInt256) (pcΔ : Nat) :
    (stepPre g s).replaceStackAndIncrPC st (pcΔ := pcΔ) =
      { s with
        stack := st
        memory := s.memory
        activeWords := UInt256.ofNat s.activeWords.toNat
        pc := UInt256.ofNat (s.pc.toNat + pcΔ)
        gasAvailable := s.gasAvailable - UInt256.ofNat g
        execLength := s.execLength + 1 } := by
  simp [stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, uint256_ofNat_toNat, uint256_add_ofNat]

/-- Generic `XStepAt` for any `PUSH` (`PUSH1..PUSH32`, `3` gas, `pcΔ = w + 1`). -/
private theorem xStepAt_push_generic {validJumps : Array UInt256} {fuel w : Nat}
    {s : EVM.State} {op : Operation .EVM} {v : UInt256}
    (hmem : op ∈ [Operation.PUSH3, .PUSH5, .PUSH9, .PUSH11, .PUSH13,
                  .PUSH16, .PUSH17, .PUSH18, .PUSH22, .PUSH31])
    (hdec : decodeAt s = (op, some (v, w)))
    (hgas : 3 ≤ s.gasAvailable.toNat)
    (hstack : s.stack.length < 1024) :
    XStepAt validJumps (fuel + 1) 3 s
      ((stepPre 3 s).replaceStackAndIncrPC (v :: s.stack) (pcΔ := w + 1)) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (refine ⟨s, ?_, ?_, ?_⟩
     · simp only [hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self, uint256_sub_zero]
       rw [C'_verylow_all (by simp)]
       rw [ite_eq_right (by omega), ite_eq_right (by omega)]
       simp only [δ, α, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
         pure, Except.pure]
       have : ¬ (s.stack.length + 1 > 1024) := by omega
       simp [this]
     · simp only [hdec]; rfl
     · simp only [hdec]; rfl)

/-- Helper for `dup k` (`1 ≤ k ≤ 13`). -/
private theorem xStepAt_dup_sym {validJumps : Array UInt256} {fuel k : Nat} {s : EVM.State} {v : UInt256}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 13)
    (hdec : match (dupOp k).map (·, none) with
      | some d => decode s.executionEnv.code s.pc = some d
      | none => False)
    (hget : s.stack[k - 1]? = some v)
    (hgas : 3 ≤ s.gasAvailable.toNat)
    (hstack : s.stack.length < 1024) :
    XStepAt validJumps (fuel + 1) 3 s
      ((stepPre 3 s).replaceStackAndIncrPC (v :: s.stack)) := by
  have hkl : k ≤ s.stack.length := by
    have := List.getElem?_eq_some_iff.mp hget
    rcases this with ⟨hlt, _⟩; omega
  have hv : (s.stack.take k).getLast! = v := by
    rw [take_getLast_eq_getElem s.stack k hk1 hkl]
    rcases List.getElem?_eq_some_iff.mp hget with ⟨_, h⟩; exact h
  have htk : (s.stack.take k).length = k := by simp [List.length_take, Nat.min_eq_left hkl]
  have hks : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
             k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases hks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [dupOp, Option.map_some] at hdec
     refine ⟨s, ?_, ?_, ?_⟩
     · simp only [decodeAt_eq hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
         uint256_sub_zero]
       rw [C'_verylow_all (by simp)]
       rw [ite_eq_right (by omega), ite_eq_right (by omega)]
       simp only [δ, α, Option.getD_some, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
         pure, Except.pure]
       rw [ite_eq_right (by omega), ite_eq_right (by omega)]
       simp
     · simp only [decodeAt_eq hdec, StepOk, Step, EVM.step, stepPre]
       dsimp only [Bind.bind, Except.bind, pure, Except.pure, EvmYul.step, EvmYul.dup]
       simp only [htk, ite_true, hv]
     · simp only [decodeAt_eq hdec]; rfl)

/-- Helper for `swap k` (`1 ≤ k ≤ 7`). -/
private theorem xStepAt_swap_sym {validJumps : Array UInt256} {fuel k : Nat} {s : EVM.State}
    {top : UInt256} {rest : List UInt256}
    (hk1 : 1 ≤ k) (hk2 : k ≤ 7)
    (hdec : match (swapOp k).map (·, none) with
      | some d => decode s.executionEnv.code s.pc = some d
      | none => False)
    (hst : s.stack = top :: rest)
    (hlt : k - 1 < rest.length)
    (hgas : 3 ≤ s.gasAvailable.toNat)
    (hstack : s.stack.length ≤ 1024) :
    XStepAt validJumps (fuel + 1) 3 s
      ((stepPre 3 s).replaceStackAndIncrPC (rest[k - 1] :: rest.set (k - 1) top)) := by
  have htk : ((top :: rest).take (k + 1)).length = k + 1 := by simp [List.length_take]; omega
  have hswEq := swap_list_eq k top rest hk1 hlt
  have hks : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hks with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [swapOp, Option.map_some] at hdec
     refine ⟨s, ?_, ?_, ?_⟩
     · simp only [decodeAt_eq hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
         uint256_sub_zero]
       rw [C'_verylow_all (by simp)]
       rw [ite_eq_right (by omega), ite_eq_right (by omega)]
       simp only [δ, α, Option.getD_some, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
         pure, Except.pure, hst, List.length_cons]
       have hlen : rest.length + 1 ≤ 1024 := by rw [hst] at hstack; simpa using hstack
       rw [ite_eq_right (by omega), ite_eq_right (by omega)]
       simp [← hst]
     · simp only [decodeAt_eq hdec, StepOk, Step, EVM.step, stepPre]
       dsimp only [Bind.bind, Except.bind, pure, Except.pure, EvmYul.step, EvmYul.swap]
       simp only [hst, htk, ite_true]
       rw [hswEq]
     · simp only [decodeAt_eq hdec]; rfl)

/-- Helper for `mstore`, `calldatacopy`, and `keccak256`. -/
private theorem xStepAt_mstore_sym {validJumps : Array UInt256} {fuel : Nat} {s : EVM.State}
    {off val : UInt256} {rest : List UInt256}
    (hdec : decode s.executionEnv.code s.pc = some (.MSTORE, none))
    (hst : s.stack = off :: val :: rest)
    (hstack : s.stack.length ≤ 1024)
    (hgas : memExpGas s.activeWords.toNat (MachineState.M s.activeWords.toNat off.toNat 32) + 3 ≤ s.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) 3 s
      { s with
        stack := rest
        memory := val.toByteArray.write 0 s.memory off.toNat 32
        activeWords := UInt256.ofNat (MachineState.M s.activeWords.toNat off.toNat 32)
        pc := UInt256.ofNat (s.pc.toNat + 1)
        gasAvailable := s.gasAvailable - UInt256.ofNat (memExpGas s.activeWords.toNat (MachineState.M s.activeWords.toNat off.toNat 32) + 3)
        execLength := s.execLength + 1 } := by
  set aw' := MachineState.M s.activeWords.toNat off.toNat 32
  set exp := memExpGas s.activeWords.toNat aw'
  refine ⟨{ s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }, ?_, ?_, ?_⟩
  · have hmem : memoryExpansionCost s .MSTORE = exp := by
      dsimp only [exp, memExpGas, aw']
      unfold memoryExpansionCost memoryExpansionCost.μᵢ'
      simp only [hst, List.getElem?_cons_zero, Option.getD_some, uint256_ofNat_toNat]
    simp only [decodeAt_eq hdec, Z, W, hmem]
    rw [C'_verylow_all (by simp)]
    have hsub : (s.gasAvailable - UInt256.ofNat exp).toNat = s.gasAvailable.toNat - exp :=
      uint256_toNat_sub_of_le s.gasAvailable exp (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Option.getD_some, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure, hst, List.length_cons]
    have hlen : rest.length + 2 ≤ 1024 := by simp [hst] at hstack; omega
    simp [← hst]; omega
  · have h1 : StepOk (fuel + 1) 3 (decodeAt s)
        { s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }
        (afterMachineOp 3 { s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }
          MachineState.mstore off val rest) := by
      simp only [decodeAt_eq hdec, StepOk, Step]
      exact step_MSTORE (pre := { s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }) hst
    have hpost : afterMachineOp 3 { s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }
          MachineState.mstore off val rest =
        { s with
          stack := rest
          memory := val.toByteArray.write 0 s.memory off.toNat 32
          activeWords := UInt256.ofNat aw'
          pc := UInt256.ofNat (s.pc.toNat + 1)
          gasAvailable := s.gasAvailable - UInt256.ofNat (exp + 3)
          execLength := s.execLength + 1 } := by
      simp [afterMachineOp, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC,
        MachineState.mstore, MachineState.writeWord, EvmYul.writeBytes,
        uint256_sub_sub, uint256_add_ofNat, aw']
    rwa [← hpost]
  · simp only [decodeAt_eq hdec]; rfl

private theorem xStepAt_calldatacopy_sym {validJumps : Array UInt256} {fuel : Nat} {s : EVM.State}
    {dst src sz : UInt256} {rest : List UInt256}
    (hdec : decode s.executionEnv.code s.pc = some (.CALLDATACOPY, none))
    (hst : s.stack = dst :: src :: sz :: rest)
    (hstack : s.stack.length ≤ 1024)
    (hgas : memExpGas s.activeWords.toNat (MachineState.M s.activeWords.toNat dst.toNat sz.toNat) +
      (3 + 3 * ((sz.toNat + 31) / 32)) ≤ s.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) (3 + 3 * ((sz.toNat + 31) / 32)) s
      { s with
        stack := rest
        memory := s.executionEnv.calldata.write src.toNat s.memory dst.toNat sz.toNat
        activeWords := UInt256.ofNat (MachineState.M s.activeWords.toNat dst.toNat sz.toNat)
        pc := UInt256.ofNat (s.pc.toNat + 1)
        gasAvailable := s.gasAvailable - UInt256.ofNat
          (memExpGas s.activeWords.toNat (MachineState.M s.activeWords.toNat dst.toNat sz.toNat) +
           (3 + 3 * ((sz.toNat + 31) / 32)))
        execLength := s.execLength + 1 } := by
  set aw' := MachineState.M s.activeWords.toNat dst.toNat sz.toNat
  set exp := memExpGas s.activeWords.toNat aw'
  set copyGas := 3 + 3 * ((sz.toNat + 31) / 32)
  refine ⟨{ s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }, ?_, ?_, ?_⟩
  · have hmem : memoryExpansionCost s .CALLDATACOPY = exp := by
      dsimp only [exp, memExpGas, aw']
      unfold memoryExpansionCost memoryExpansionCost.μᵢ'
      simp only [hst, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, uint256_ofNat_toNat]
    have hC : C' { s with gasAvailable := s.gasAvailable - UInt256.ofNat exp } .CALLDATACOPY = copyGas :=
      C'_CALLDATACOPY (s := { s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }) dst src sz rest hst
    simp only [decodeAt_eq hdec, Z, W, hmem, hC]
    have hsub : (s.gasAvailable - UInt256.ofNat exp).toNat = s.gasAvailable.toNat - exp :=
      uint256_toNat_sub_of_le s.gasAvailable exp (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Option.getD_some, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure, hst, List.length_cons]
    have hlen : rest.length + 3 ≤ 1024 := by simp [hst] at hstack; omega
    simp only [← hst]
    rw [ite_eq_right (by omega)]
    simp; omega
  · set mid := { s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }
    have h1 : StepOk (fuel + 1) copyGas (decodeAt s) mid
        (let pre1 := stepPre copyGas mid
         let sh' := pre1.toSharedState.calldatacopy dst src sz
         ({ pre1 with toSharedState := sh' }).replaceStackAndIncrPC rest) := by
      simp only [decodeAt_eq hdec, StepOk, Step, EVM.step, stepPre, mid, hst]; rfl
    have hpost :
        (let pre1 := stepPre copyGas mid
         let sh' := pre1.toSharedState.calldatacopy dst src sz
         ({ pre1 with toSharedState := sh' }).replaceStackAndIncrPC rest) =
        { s with
          stack := rest
          memory := s.executionEnv.calldata.write src.toNat s.memory dst.toNat sz.toNat
          activeWords := UInt256.ofNat aw'
          pc := UInt256.ofNat (s.pc.toNat + 1)
          gasAvailable := s.gasAvailable - UInt256.ofNat (exp + copyGas)
          execLength := s.execLength + 1 } := by
      simp [mid, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC,
        SharedState.calldatacopy, uint256_sub_sub, uint256_add_ofNat, aw']
    rwa [← hpost]
  · simp only [decodeAt_eq hdec]; rfl

private theorem xStepAt_keccak256_sym {validJumps : Array UInt256} {fuel : Nat} {s : EVM.State}
    {off sz : UInt256} {rest : List UInt256}
    (hdec : decode s.executionEnv.code s.pc = some (.KECCAK256, none))
    (hst : s.stack = off :: sz :: rest)
    (hstack : s.stack.length ≤ 1024)
    (hgas : memExpGas s.activeWords.toNat (MachineState.M s.activeWords.toNat off.toNat sz.toNat) +
      (30 + 6 * ((sz.toNat + 31) / 32)) ≤ s.gasAvailable.toNat) :
    XStepAt validJumps (fuel + 1) (30 + 6 * ((sz.toNat + 31) / 32)) s
      { s with
        stack := UInt256.ofNat (fromByteArrayBigEndian
          (EvmYul.SpongeHash.Keccak256.keccak256 (s.memory.readWithPadding off.toNat sz.toNat))) :: rest
        memory := s.memory
        activeWords := UInt256.ofNat (MachineState.M s.activeWords.toNat off.toNat sz.toNat)
        pc := UInt256.ofNat (s.pc.toNat + 1)
        gasAvailable := s.gasAvailable - UInt256.ofNat
          (memExpGas s.activeWords.toNat (MachineState.M s.activeWords.toNat off.toNat sz.toNat) +
           (30 + 6 * ((sz.toNat + 31) / 32)))
        execLength := s.execLength + 1 } := by
  set aw' := MachineState.M s.activeWords.toNat off.toNat sz.toNat
  set exp := memExpGas s.activeWords.toNat aw'
  set hashGas := 30 + 6 * ((sz.toNat + 31) / 32)
  refine ⟨{ s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }, ?_, ?_, ?_⟩
  · have hmem : memoryExpansionCost s .KECCAK256 = exp := by
      dsimp only [exp, memExpGas, aw']
      unfold memoryExpansionCost memoryExpansionCost.μᵢ'
      simp only [hst, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, uint256_ofNat_toNat]
    have hC : C' { s with gasAvailable := s.gasAvailable - UInt256.ofNat exp } .KECCAK256 = hashGas :=
      C'_KECCAK256 (s := { s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }) off sz rest hst
    simp only [decodeAt_eq hdec, Z, W, hmem, hC]
    have hsub : (s.gasAvailable - UInt256.ofNat exp).toNat = s.gasAvailable.toNat - exp :=
      uint256_toNat_sub_of_le s.gasAvailable exp (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [δ, α, Option.getD_some, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
      pure, Except.pure, hst, List.length_cons]
    have hlen : rest.length + 2 ≤ 1024 := by simp [hst] at hstack; omega
    simp [← hst]; omega
  · set mid := { s with gasAvailable := s.gasAvailable - UInt256.ofNat exp }
    have h1 : StepOk (fuel + 1) hashGas (decodeAt s) mid
        (let pre1 := stepPre hashGas mid
         let (v, m') := pre1.toMachineState.keccak256 off sz
         ({ pre1 with toMachineState := m' }).replaceStackAndIncrPC (v :: rest)) := by
      simp only [decodeAt_eq hdec, StepOk, Step, EVM.step, stepPre, mid, hst]; rfl
    have hpost :
        (let pre1 := stepPre hashGas mid
         let (v, m') := pre1.toMachineState.keccak256 off sz
         ({ pre1 with toMachineState := m' }).replaceStackAndIncrPC (v :: rest)) =
        { s with
          stack := UInt256.ofNat (fromByteArrayBigEndian
            (EvmYul.SpongeHash.Keccak256.keccak256 (s.memory.readWithPadding off.toNat sz.toNat))) :: rest
          memory := s.memory
          activeWords := UInt256.ofNat aw'
          pc := UInt256.ofNat (s.pc.toNat + 1)
          gasAvailable := s.gasAvailable - UInt256.ofNat (exp + hashGas)
          execLength := s.execLength + 1 } := by
      simp [mid, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC,
        MachineState.keccak256, uint256_sub_sub, uint256_add_ofNat, aw']
    rwa [← hpost]
  · simp only [decodeAt_eq hdec]; rfl

set_option maxHeartbeats 400000 in
/-- Single-step soundness for every `SymOp` in `SymBB`. -/
theorem xStepAt_of_symOp
    {validJumps : Array UInt256} {fuel : Nat} {s : EVM.State} {op : SymOp} {st1 : SymState}
    (hdec : match op.toDecoded with
      | some d => decode s.executionEnv.code s.pc = some d
      | none => False)
    (hstep : op.step s.executionEnv
      { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := s.pc.toNat, gas := 0 } = some st1)
    (hgas : st1.gas ≤ s.gasAvailable.toNat) :
    ∃ g : Nat,
      XStepAt validJumps (fuel + 1) g s
        { s with
          stack := st1.stack
          memory := st1.mem
          activeWords := UInt256.ofNat st1.aw
          pc := UInt256.ofNat st1.pc
          gasAvailable := s.gasAvailable - UInt256.ofNat st1.gas
          execLength := s.execLength + 1 } := by
  cases op with
  | jumpdest =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hstep; dsimp only at hgas
    refine ⟨1, xStepAt_of_eq (xStepAt_JUMPDEST (validJumps := validJumps) (fuel := fuel)
      (decodeAt_eq hdec) (by omega) (by assumption)) ?_⟩
    simp [stepPre, EVM.State.incrPC, uint256_ofNat_toNat, uint256_add_ofNat]
  | push0 =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hstep; dsimp only at hgas
    refine ⟨2, xStepAt_of_eq (xStepAt_PUSH0 (validJumps := validJumps) (fuel := fuel)
      (decodeAt_eq hdec) (by omega) (by assumption)) ?_⟩
    simp [stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, Stack.push, uint256_ofNat_toNat, uint256_sub_zero, uint256_add_ofNat]
  | push1 v =>
    simp only [SymOp.step, SymOp.pcDelta] at hstep; split at hstep; swap; cases hstep
    cases hstep; dsimp only at hgas
    refine ⟨3, xStepAt_of_eq (xStepAt_PUSH1 (validJumps := validJumps) (fuel := fuel)
      (decodeAt_eq hdec) (by omega) (by assumption)) ?_⟩
    simp [stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, Stack.push, uint256_ofNat_toNat, uint256_sub_zero, uint256_add_ofNat]
  | push2 v =>
    simp only [SymOp.step, SymOp.pcDelta] at hstep; split at hstep; swap; cases hstep
    cases hstep; dsimp only at hgas
    refine ⟨3, xStepAt_of_eq (xStepAt_PUSH2 (validJumps := validJumps) (fuel := fuel)
      (decodeAt_eq hdec) (by omega) (by assumption)) ?_⟩
    simp [stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, Stack.push, uint256_ofNat_toNat, uint256_sub_zero, uint256_add_ofNat]
  | push4 v =>
    simp only [SymOp.step, SymOp.pcDelta] at hstep; split at hstep; swap; cases hstep
    cases hstep; dsimp only at hgas
    refine ⟨3, xStepAt_of_eq (xStepAt_PUSH4 (validJumps := validJumps) (fuel := fuel)
      (decodeAt_eq hdec) (by omega) (by assumption)) ?_⟩
    simp [stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, Stack.push, uint256_ofNat_toNat, uint256_add_ofNat]
  | push8 v =>
    simp only [SymOp.step, SymOp.pcDelta] at hstep; split at hstep; swap; cases hstep
    cases hstep; dsimp only at hgas
    refine ⟨3, xStepAt_of_eq (xStepAt_PUSH8 (validJumps := validJumps) (fuel := fuel)
      (decodeAt_eq hdec) (by omega) (by assumption)) ?_⟩
    simp [stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, Stack.push, uint256_ofNat_toNat, uint256_add_ofNat]
  | push32 v =>
    simp only [SymOp.step, SymOp.pcDelta] at hstep; split at hstep; swap; cases hstep
    cases hstep; dsimp only at hgas
    refine ⟨3, xStepAt_of_eq (xStepAt_PUSH32 (validJumps := validJumps) (fuel := fuel)
      (decodeAt_eq hdec) (by omega) (by assumption)) ?_⟩
    simp [stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, Stack.push, uint256_ofNat_toNat, uint256_add_ofNat]
  | push3 v | push5 v | push9 v | push11 v | push13 v | push16 v | push17 v
  | push18 v | push22 v | push31 v =>
    simp only [SymOp.step, SymOp.pcDelta] at hstep; split at hstep; swap; cases hstep
    cases hstep; dsimp only at hgas
    refine ⟨3, xStepAt_of_eq (xStepAt_push_generic (validJumps := validJumps) (fuel := fuel) (by simp)
      (decodeAt_eq hdec) (by omega) (by assumption)) ?_⟩
    exact stepPre_replace_eq s 3 (v :: s.stack) _
  | dup k =>
    simp only [SymOp.toDecoded] at hdec
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    rename_i hk
    cases hget : s.stack[k - 1]? with
    | none => rw [hget] at hstep; cases hstep
    | some v =>
      rw [hget] at hstep; cases hstep; dsimp only at hgas
      refine ⟨3, xStepAt_of_eq (xStepAt_dup_sym (validJumps := validJumps) (fuel := fuel)
        hk.1 hk.2.1 hdec hget (by omega) hk.2.2) ?_⟩
      exact stepPre_replace_eq s 3 (v :: s.stack) 1
  | swap k =>
    simp only [SymOp.toDecoded] at hdec
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    rename_i hk
    cases hsw : swapStack k s.stack with
    | none => rw [hsw] at hstep; cases hstep
    | some st' =>
      rw [hsw] at hstep; cases hstep; dsimp only at hgas
      cases hst : s.stack with
      | nil => simp [swapStack, hst] at hsw
      | cons top rest =>
        simp only [swapStack, hst] at hsw; split at hsw; swap; cases hsw
        rename_i hlt; cases hsw
        refine ⟨3, xStepAt_of_eq (xStepAt_swap_sym (validJumps := validJumps) (fuel := fuel)
          hk.1 hk.2.1 hdec hst hlt (by omega) hk.2.2) ?_⟩
        exact stepPre_replace_eq s 3 (rest[k - 1] :: rest.set (k - 1) top) 1
  | pop =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons top rest =>
      simp only [hst] at hstep; cases hstep; dsimp only at hgas
      refine ⟨2, xStepAt_of_eq (⟨s, ?_, ?_, ?_⟩ : XStepAt validJumps (fuel + 1) 2 s
        ((stepPre 2 s).replaceStackAndIncrPC rest)) (stepPre_replace_eq s 2 rest 1)⟩
      · simp only [decodeAt_eq hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
          C'_POP, uint256_sub_zero]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp only [δ, α, Option.getD_some, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
          pure, Except.pure, hst, List.length_cons]
        have hlen : rest.length + 1 ≤ 1024 := by simp [hst] at *; omega
        simp [← hst]; omega
      · simp only [decodeAt_eq hdec, StepOk, Step, EVM.step, stepPre, hst]; rfl
      · simp only [decodeAt_eq hdec]; rfl
  | add =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons a tl => cases tl with
      | nil => simp [hst] at hstep
      | cons b rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (xStepAt_ADD (validJumps := validJumps) (fuel := fuel)
          (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
        exact stepPre_replace_eq s 3 ((a + b) :: rest) 1
  | sub =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons a tl => cases tl with
      | nil => simp [hst] at hstep
      | cons b rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (⟨s, ?_, ?_, ?_⟩ : XStepAt validJumps (fuel + 1) 3 s
          ((stepPre 3 s).replaceStackAndIncrPC ((a - b) :: rest))) (stepPre_replace_eq s 3 _ 1)⟩
        · simp only [decodeAt_eq hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
            uint256_sub_zero]
          rw [C'_verylow_all (by simp)]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp only [δ, α, Option.getD_some, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
            pure, Except.pure, hst, List.length_cons]
          have hlen : rest.length + 2 ≤ 1024 := by simp [hst] at *; omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp [← hst]
        · simp only [decodeAt_eq hdec, StepOk, Step, EVM.step, stepPre, hst]; rfl
        · simp only [decodeAt_eq hdec]; rfl
  | mul =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons a tl => cases tl with
      | nil => simp [hst] at hstep
      | cons b rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨5, xStepAt_of_eq (⟨s, ?_, ?_, ?_⟩ : XStepAt validJumps (fuel + 1) 5 s
          ((stepPre 5 s).replaceStackAndIncrPC ((a * b) :: rest))) (stepPre_replace_eq s 5 _ 1)⟩
        · simp only [decodeAt_eq hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
            C'_MUL, uint256_sub_zero]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp only [δ, α, Option.getD_some, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
            pure, Except.pure, hst, List.length_cons]
          have hlen : rest.length + 2 ≤ 1024 := by simp [hst] at *; omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp [← hst]
        · simp only [decodeAt_eq hdec, StepOk, Step, EVM.step, stepPre, hst]; rfl
        · simp only [decodeAt_eq hdec]; rfl
  | lt =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons a tl => cases tl with
      | nil => simp [hst] at hstep
      | cons b rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (xStepAt_LT (validJumps := validJumps) (fuel := fuel)
          (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
        exact stepPre_replace_eq s 3 _ 1
  | gt =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons a tl => cases tl with
      | nil => simp [hst] at hstep
      | cons b rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (xStepAt_GT (validJumps := validJumps) (fuel := fuel)
          (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
        exact stepPre_replace_eq s 3 _ 1
  | slt =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons a tl => cases tl with
      | nil => simp [hst] at hstep
      | cons b rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (xStepAt_SLT (validJumps := validJumps) (fuel := fuel)
          (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
        exact stepPre_replace_eq s 3 _ 1
  | eq =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons a tl => cases tl with
      | nil => simp [hst] at hstep
      | cons b rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (xStepAt_EQ (validJumps := validJumps) (fuel := fuel)
          (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
        exact stepPre_replace_eq s 3 _ 1
  | iszero =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons a rest =>
      simp only [hst] at hstep; cases hstep; dsimp only at hgas
      refine ⟨3, xStepAt_of_eq (xStepAt_ISZERO (validJumps := validJumps) (fuel := fuel)
        (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
      exact stepPre_replace_eq s 3 _ 1
  | and =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons a tl => cases tl with
      | nil => simp [hst] at hstep
      | cons b rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (xStepAt_AND (validJumps := validJumps) (fuel := fuel)
          (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
        exact stepPre_replace_eq s 3 _ 1
  | or =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons a tl => cases tl with
      | nil => simp [hst] at hstep
      | cons b rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (xStepAt_OR (validJumps := validJumps) (fuel := fuel)
          (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
        exact stepPre_replace_eq s 3 _ 1
  | shl =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons sh tl => cases tl with
      | nil => simp [hst] at hstep
      | cons v rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (xStepAt_SHL (validJumps := validJumps) (fuel := fuel)
          (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
        exact stepPre_replace_eq s 3 _ 1
  | shr =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons sh tl => cases tl with
      | nil => simp [hst] at hstep
      | cons v rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (xStepAt_SHR (validJumps := validJumps) (fuel := fuel)
          (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
        exact stepPre_replace_eq s 3 _ 1
  | byte =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons idx tl => cases tl with
      | nil => simp [hst] at hstep
      | cons v rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas
        refine ⟨3, xStepAt_of_eq (⟨s, ?_, ?_, ?_⟩ : XStepAt validJumps (fuel + 1) 3 s
          ((stepPre 3 s).replaceStackAndIncrPC ((UInt256.byteAt idx v) :: rest))) (stepPre_replace_eq s 3 _ 1)⟩
        · simp only [decodeAt_eq hdec, Z, W, memoryExpansionCost, memoryExpansionCost.μᵢ', Nat.sub_self,
            uint256_sub_zero]
          rw [C'_verylow_all (by simp)]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp only [δ, α, Option.getD_some, Operation.isCreate, reduceIte, reduceCtorEq, false_and, Bind.bind, Except.bind,
            pure, Except.pure, hst, List.length_cons]
          have hlen : rest.length + 2 ≤ 1024 := by simp [hst] at *; omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp [← hst]
        · simp only [decodeAt_eq hdec, StepOk, Step, EVM.step, stepPre, hst]; rfl
        · simp only [decodeAt_eq hdec]; rfl
  | calldatasize =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hstep; dsimp only at hgas
    refine ⟨2, xStepAt_of_eq (xStepAt_CALLDATASIZE (validJumps := validJumps) (fuel := fuel)
      (decodeAt_eq hdec) (by omega) (by assumption)) ?_⟩
    exact stepPre_replace_eq s 2 _ 1
  | callvalue =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hstep; dsimp only at hgas
    refine ⟨2, xStepAt_of_eq (xStepAt_CALLVALUE (validJumps := validJumps) (fuel := fuel)
      (decodeAt_eq hdec) (by omega) (by assumption)) ?_⟩
    exact stepPre_replace_eq s 2 _ 1
  | calldataload =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons off rest =>
      simp only [hst] at hstep; cases hstep; dsimp only at hgas
      refine ⟨3, xStepAt_of_eq (xStepAt_CALLDATALOAD (validJumps := validJumps) (fuel := fuel)
        (decodeAt_eq hdec) hst (by simp [hst] at *; omega) (by omega)) ?_⟩
      simp [EvmYul.State.calldataload, stepPre, EVM.State.replaceStackAndIncrPC, EVM.State.incrPC, Stack.push,
        uint256_ofNat_toNat, uint256_add_ofNat]
  | mstore =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons off tl => cases tl with
      | nil => simp [hst] at hstep
      | cons val rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas ⊢
        rw [Nat.zero_add] at hgas ⊢
        exact ⟨3, xStepAt_mstore_sym hdec hst (by assumption) (by omega)⟩
  | calldatacopy =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons dst tl => cases tl with
      | nil => simp [hst] at hstep
      | cons src tl2 => cases tl2 with
        | nil => simp [hst] at hstep
        | cons sz rest =>
          simp only [hst] at hstep; cases hstep; dsimp only at hgas ⊢
          rw [Nat.zero_add] at hgas ⊢
          exact ⟨3 + 3 * ((sz.toNat + 31) / 32),
            xStepAt_calldatacopy_sym hdec hst (by assumption) (by omega)⟩
  | keccak256 =>
    simp only [SymOp.step] at hstep; split at hstep; swap; cases hstep
    cases hst : s.stack with
    | nil => simp [hst] at hstep
    | cons off tl => cases tl with
      | nil => simp [hst] at hstep
      | cons sz rest =>
        simp only [hst] at hstep; cases hstep; dsimp only at hgas ⊢
        rw [Nat.zero_add] at hgas ⊢
        exact ⟨30 + 6 * ((sz.toNat + 31) / 32),
          xStepAt_keccak256_sym hdec hst (by assumption) (by omega)⟩

private theorem SymOp.step_pc_eq {env : ExecutionEnv .EVM} {st st' : SymState} {op : SymOp}
    (h : op.step env st = some st') : st'.pc = st.pc + op.pcDelta := by
  cases op <;> simp only [SymOp.step, SymOp.pcDelta] at h <;>
    (split at h; swap; cases h) <;>
    (try (split at h <;> cases h)) <;>
    (try cases h) <;> rfl

/-- **Master Soundness Theorem for `SymBB`**:
    Any straight-line basic block `ops` validated by `checkCode` and symbolically executed by
    `execSymOps` produces an exact, zero-axiom `EvmYul.EVM.Proof.Block.XReaches` certificate. -/
theorem XReaches_of_execSymOps
    {validJumps : Array UInt256} {fuel : Nat} {s : EVM.State} {ops : List SymOp} {st' : SymState}
    (hcode : checkCode s.executionEnv.code s.pc.toNat ops = true)
    (hrun : execSymOps s.executionEnv
      { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := s.pc.toNat, gas := 0 } ops = some st')
    (hgas : st'.gas ≤ s.gasAvailable.toNat)
    (hpc : st'.pc < 2 ^ 256)
    (haw : st'.aw < 2 ^ 256) :
    XReaches validJumps (fuel + ops.length + 1) s (fuel + 1)
      { s with
        stack := st'.stack
        memory := st'.mem
        activeWords := UInt256.ofNat st'.aw
        pc := UInt256.ofNat st'.pc
        gasAvailable := s.gasAvailable - UInt256.ofNat st'.gas
        execLength := s.execLength + ops.length } := by
  induction ops generalizing s st' with
  | nil =>
    simp only [execSymOps, Option.some.injEq] at hrun
    subst hrun
    dsimp only [List.length_nil]
    have hEq :
        { s with
          stack := s.stack
          memory := s.memory
          activeWords := UInt256.ofNat s.activeWords.toNat
          pc := UInt256.ofNat s.pc.toNat
          gasAvailable := s.gasAvailable - UInt256.ofNat 0
          execLength := s.execLength + 0 } = s := by
      simp [uint256_ofNat_toNat, uint256_sub_zero]
    rw [hEq]
    exact XReaches.refl validJumps (fuel + 1) s
  | cons op rest ih =>
    simp only [checkCode, Bool.and_eq_true] at hcode
    obtain ⟨hdecBool, hcodeRest⟩ := hcode
    simp only [execSymOps] at hrun
    cases hstep1 : op.step s.executionEnv
        { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := s.pc.toNat, gas := 0 } with
    | none => rw [hstep1] at hrun; cases hrun
    | some st1 =>
      rw [hstep1] at hrun
      dsimp only at hrun
      have hgas1Le : st1.gas ≤ st'.gas := execSymOps_gas_le hrun
      have hpc1Le : st1.pc ≤ st'.pc := execSymOps_pc_le hrun
      have haw1Le : st1.aw ≤ st'.aw := execSymOps_aw_le hrun
      have hdec1 : match op.toDecoded with
          | some d => decode s.executionEnv.code s.pc = some d
          | none => False := by
        cases htd : op.toDecoded with
        | none => rw [htd] at hdecBool; cases hdecBool
        | some d =>
          rw [htd] at hdecBool
          have hbeq : decode s.executionEnv.code (UInt256.ofNat s.pc.toNat) = some d :=
            beq_iff_eq.mp hdecBool
          rwa [uint256_ofNat_toNat] at hbeq
      obtain ⟨g, hStepX⟩ := xStepAt_of_symOp (validJumps := validJumps) (fuel := fuel + rest.length)
        hdec1 hstep1 (by omega)
      set s1 : EVM.State :=
        { s with
          stack := st1.stack
          memory := st1.mem
          activeWords := UInt256.ofNat st1.aw
          pc := UInt256.ofNat st1.pc
          gasAvailable := s.gasAvailable - UInt256.ofNat st1.gas
          execLength := s.execLength + 1 }
      have hshift := execSymOps_gas_shift s.executionEnv rest { st1 with gas := 0 } st1.gas
      have hst1Eq : { st1 with gas := st1.gas + 0 } = st1 := by simp
      rw [hst1Eq, hrun] at hshift
      cases hrunRest : execSymOps s.executionEnv { st1 with gas := 0 } rest with
      | none => rw [hrunRest] at hshift; cases hshift
      | some st2 =>
        rw [hrunRest] at hshift
        simp only [Option.map_some, Option.some.injEq] at hshift
        have hst1PcEq : st1.pc = s.pc.toNat + op.pcDelta := SymOp.step_pc_eq hstep1
        have hs1Pc : s1.pc.toNat = st1.pc := uint256_toNat_ofNat_of_lt (by omega)
        have hs1Aw : s1.activeWords.toNat = st1.aw := uint256_toNat_ofNat_of_lt (by omega)
        have hs1Gas : s1.gasAvailable.toNat = s.gasAvailable.toNat - st1.gas :=
          uint256_toNat_sub_of_le s.gasAvailable st1.gas (by omega)
        have hst2Gas : st'.gas = st1.gas + st2.gas := by rw [hshift]
        have hst2Pc : st'.pc = st2.pc := by rw [hshift]
        have hst2Aw : st'.aw = st2.aw := by rw [hshift]
        have hcode1 : checkCode s1.executionEnv.code s1.pc.toNat rest = true := by
          dsimp only [s1]
          rw [hs1Pc, hst1PcEq]
          exact hcodeRest
        have hrun1 : execSymOps s1.executionEnv
            { stack := s1.stack, mem := s1.memory, aw := s1.activeWords.toNat, pc := s1.pc.toNat, gas := 0 } rest = some st2 := by
          simpa [s1, hs1Pc, hs1Aw] using hrunRest
        have hreachRest := ih (s := s1) (st' := st2) hcode1 hrun1
          (by omega) (by omega) (by omega)
        have hhead : XReaches validJumps (fuel + rest.length + 1 + 1) s (fuel + 1)
            { s1 with
              stack := st2.stack
              memory := st2.mem
              activeWords := UInt256.ofNat st2.aw
              pc := UInt256.ofNat st2.pc
              gasAvailable := s1.gasAvailable - UInt256.ofNat st2.gas
              execLength := s1.execLength + rest.length } :=
          XReaches.head hStepX hreachRest
        have hpostEq :
            { s1 with
              stack := st2.stack
              memory := st2.mem
              activeWords := UInt256.ofNat st2.aw
              pc := UInt256.ofNat st2.pc
              gasAvailable := s1.gasAvailable - UInt256.ofNat st2.gas
              execLength := s1.execLength + rest.length } =
            { s with
              stack := st'.stack
              memory := st'.mem
              activeWords := UInt256.ofNat st'.aw
              pc := UInt256.ofNat st'.pc
              gasAvailable := s.gasAvailable - UInt256.ofNat st'.gas
              execLength := s.execLength + (op :: rest).length } := by
          rw [hshift]
          simp [s1, uint256_sub_sub, List.length_cons]
          omega
        simpa [List.length_cons, Nat.add_assoc, hpostEq] using hhead

end Bridge.Subroutines.SymBBSound
