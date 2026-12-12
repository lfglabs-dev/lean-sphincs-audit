import Bridge.Subroutines.Path5Check
import Bridge.Subroutines.MerkleRoundStep
import Bridge.Subroutines.SubroutineContracts
import Bridge.Keccak.Equivalence

/-!
# Certified `XReaches` Proof for `fun_path5` (`Bridge.Subroutines.XReachesPath5`)

Composes the 5 Merkle authentication-path rounds of `fun_path5` (`0x228e..0x23eb`)
using `MerkleRoundStep.execSymOps_merkleRound` and `SymBBSound.XReaches_of_execSymOps`,
connecting the final `KECCAK256` digest directly to `SubroutineContracts.Model.path5`
(`DenotePathLoop.iterMerkleWord`).

### Soundness note vs `SubroutineContracts.X_path5_contract`
The placeholder signature in `SubroutineContracts.lean` has 6 unsoundness bugs that make
its literal statement unprovable:
1. `CallStack retPc [h0, e, p, base] rest s` puts `retPc` on top (`retPc :: h0 :: e :: p :: base :: rest`),
   whereas `fun_path5` (`0x228e`) uses `h0 :: e :: p :: base :: retPc :: rest` (`retPc` below args).
2. `PreservesPkRoot s s'` demands `PreservesScratchPrefix 0x28 s s'`, which is false because
   `fun_path5` overwrites `[0x08, 0x28)` with `adrsWord` via `MSTORE(8, adrsWord)` on every round;
   only `PreservesScratchPrefix 0x08 s s'` (`[0x00, 0x08)`) is preserved.
3. `p8 : SpecBytes` is unconstrained (must match `(s.memory.readWithPadding 0 8).data.toList`).
4. `src : Nat → PhysByte` is unconstrained (must match `s.executionEnv.calldata` on `[p, p + 90)`).
5. `rest.length` is unconstrained (peak stack depth is `rest.length + 13 ≤ 1024`).
6. `p.toNat + 0x48 < 2 ^ 256` is missing (calldata offsets `p + 0x12..0x48` are 256-bit modular).

This module proves the exact, sound `X_path5_contract` with these 6 fixes, 0 `sorry`, 0 axioms.
-/

open EvmYul EvmYul.EVM EvmYul.EVM.Proof EvmYul.EVM.Proof.Observation
open Bridge.Subroutines.SymBB Bridge.Subroutines.SymBBSound
open Bridge.Subroutines.SymBBMemHelpers Bridge.Subroutines.SymBBStepLemmas
open Bridge.Subroutines.MerkleRoundStep Bridge.Subroutines.Path5Check
open Bridge.Subroutines.BytecodeSlice
open Bridge.Subroutines.SubroutineContracts
open Bridge.Subroutines.XReachesOps
open Bridge.Frames.ScratchWindow
open Bridge.SpecBridge.DenotePathModel Bridge.SpecBridge.DenotePathLoop Bridge.SpecBridge.DenotePathFull
open Bridge.Statement

namespace Bridge.Subroutines.XReachesPath5

/-! ### Part 1: Compact `SymOp` decomposition of `bbPath5A ++ bbPath5B` -/

private def path5Prologue : List SymOp :=
  [.jumpdest, .dup 3, .push1 ⟨0x12⟩, .push5 ⟨0x500000000⟩,
   .swap 6, .swap 5, .dup 2, .swap 4,
   .push32 offsetMask, .push1 ⟨0x1⟩, .dup 8, .and,
   .byte, .swap 1, .dup 2, .mstore]

private def path5Mid1 : List SymOp :=
  [.dup 2, .mstore, .dup 2, .dup 4, .add, .swap 1]

private def merkleRoundN (sh lvl : UInt256) : List SymOp :=
  [.push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2,
   .push32 offsetMask, .push1 ⟨0x1⟩, .dup 6, .push1 sh,
   .shr, .push5 lvl, .dup 2, .dup 10,
   .or, .or, .push1 ⟨0x8⟩, .mstore,
   .and, .byte, .push1 ⟨0x4c⟩, .push0,
   .keccak256]

private def path5MidN (off : UInt256) : List SymOp :=
  [.dup 2, .mstore, .push1 off, .dup 4, .add, .swap 1]

private def path5Round4 : List SymOp :=
  [.push1 ⟨0x62⟩, .sub, .calldatacopy, .push1 ⟨0x48⟩,
   .push32 offsetMask, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x4⟩,
   .shr, .push5 ⟨0x400000000⟩, .dup 2, .dup 10,
   .or, .or, .push1 ⟨0x8⟩, .mstore,
   .and, .byte, .swap 2, .push1 ⟨0x4c⟩,
   .push0, .keccak256]

private def path5Round5 : List SymOp :=
  [.dup 4, .mstore, .add, .swap 1,
   .push1 ⟨0x62⟩, .sub, .calldatacopy, .push1 ⟨0x5⟩,
   .shr, .or, .or, .push1 ⟨0x8⟩,
   .mstore, .push1 ⟨0x4c⟩, .push0, .keccak256,
   .swap 1]

private theorem path5_ops_split :
    bbPath5A ++ bbPath5B =
      path5Prologue ++ merkleRound ++ path5Mid1 ++
      merkleRoundN ⟨0x2⟩ ⟨0x200000000⟩ ++ path5MidN ⟨0x24⟩ ++
      merkleRoundN ⟨0x3⟩ ⟨0x300000000⟩ ++ path5MidN ⟨0x36⟩ ++
      path5Round4 ++ path5Round5 := rfl

private theorem path5_ops_len : (bbPath5A ++ bbPath5B).length = 136 := by
  rw [List.length_append]; decide

private theorem checkCode_path5_all :
    checkCode Bridge.Artifact.deployedBytecode 0x228e (bbPath5A ++ bbPath5B) = true := by
  rw [checkCode_append_split, checkCode_bbPath5A]
  have hpc : 0x228e + blockWidth bbPath5A = 0x234d := by decide
  rw [hpc, checkCode_bbPath5B]
  rfl

private theorem sub_0x62_toNat (bOff : UInt256) (hbOff : bOff.toNat ≤ 0x62) :
    ((⟨0x62⟩ : UInt256) - bOff).toNat = 0x62 - bOff.toNat := by
  have h62 : (⟨0x62⟩ : UInt256).toBitVec.toNat = 0x62 := by decide
  have hle : bOff.toBitVec ≤ (⟨0x62⟩ : UInt256).toBitVec := by
    rw [BitVec.le_def]; exact hbOff.trans_eq h62.symm
  show ((⟨0x62⟩ : UInt256).toBitVec - bOff.toBitVec).toNat = 0x62 - bOff.toNat
  rw [BitVec.toNat_sub_of_le hle, h62]; rfl

private theorem execSymOps_prologue (env : ExecutionEnv .EVM) (st : SymState)
    (h0 e p base retPc : UInt256) (rest : List UInt256)
    (hstk : st.stack = h0 :: e :: p :: base :: retPc :: rest)
    (hlen : rest.length + 13 ≤ 1024)
    (haw : 3 ≤ st.aw) :
    let b0 := UInt256.byteAt (UInt256.land e ⟨1⟩) offsetMask
    execSymOps env st path5Prologue =
      some { st with
        stack := b0 :: p :: ⟨0x12⟩ :: p :: ⟨0x12⟩ :: e :: base :: ⟨0x500000000⟩ :: retPc :: rest
        mem := h0.toByteArray.write 0 st.mem b0.toNat 32
        pc := st.pc + 55
        gas := st.gas + 46 } := by
  cases st with | mk stack mem aw pc gas =>
  dsimp only at hstk haw ⊢
  subst hstk
  have hb0 : (UInt256.byteAt (UInt256.land e ⟨1⟩) offsetMask).toNat ≤ 0x3a :=
    (byteAt_0x283a_cases e).2
  have hM : MachineState.M aw (UInt256.byteAt (UInt256.land e ⟨1⟩) offsetMask).toNat 32 = aw :=
    machineState_M_eq_self aw _ 32 (Or.inr (by omega))
  have hlt5 : rest.length + 5 < 1024 := by omega
  have hlt6 : rest.length + 6 < 1024 := by omega
  have hlt7 : rest.length + 7 < 1024 := by omega
  have hlt8 : rest.length + 8 < 1024 := by omega
  have hlt9 : rest.length + 9 < 1024 := by omega
  have hlt10 : rest.length + 10 < 1024 := by omega
  have hlt11 : rest.length + 11 < 1024 := by omega
  have hle5 : rest.length + 5 ≤ 1024 := by omega
  have hle8 : rest.length + 8 ≤ 1024 := by omega
  have hle9 : rest.length + 9 ≤ 1024 := by omega
  have hle10 : rest.length + 10 ≤ 1024 := by omega
  have hle11 : rest.length + 11 ≤ 1024 := by omega
  have hle12 : rest.length + 12 ≤ 1024 := by omega
  simp only [path5Prologue, execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta,
    swapStack_1, swapStack_4, swapStack_5, swapStack_6,
    List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Nat.add_assoc, hlt5, hlt6, hlt7, hlt8, hlt9, hlt10, hlt11,
    hle5, hle8, hle9, hle10, hle11, hle12,
    (by decide : 1 ≤ 1 ∧ 1 ≤ 7), (by decide : 1 ≤ 4 ∧ 4 ≤ 7),
    (by decide : 1 ≤ 5 ∧ 5 ≤ 7), (by decide : 1 ≤ 6 ∧ 6 ≤ 7),
    (by decide : 1 ≤ 2 ∧ 2 ≤ 13), (by decide : 1 ≤ 3 ∧ 3 ≤ 13), (by decide : 1 ≤ 8 ∧ 8 ≤ 13),
    true_and, ite_true, Option.bind_some, hM, memExpGas_self]

private theorem execSymOps_mid1 (env : ExecutionEnv .EVM) (st : SymState)
    (hVal bOff stride baseOff e base : UInt256) (rest : List UInt256)
    (hstk : st.stack = hVal :: bOff :: stride :: baseOff :: stride :: e :: base :: rest)
    (hlen : rest.length + 11 ≤ 1024)
    (hbOff : bOff.toNat ≤ 0x3a)
    (haw : 3 ≤ st.aw) :
    execSymOps env st path5Mid1 =
      some { st with
        stack := bOff :: (baseOff + stride) :: stride :: baseOff :: stride :: e :: base :: rest
        mem := hVal.toByteArray.write 0 st.mem bOff.toNat 32
        pc := st.pc + 6
        gas := st.gas + 18 } := by
  cases st with | mk stack mem aw pc gas =>
  dsimp only at hstk haw ⊢
  subst hstk
  have hM : MachineState.M aw bOff.toNat 32 = aw :=
    machineState_M_eq_self aw _ 32 (Or.inr (by omega))
  have hlt6 : rest.length + 6 < 1024 := by omega
  have hlt7 : rest.length + 7 < 1024 := by omega
  have hle7 : rest.length + 7 ≤ 1024 := by omega
  have hle8 : rest.length + 8 ≤ 1024 := by omega
  simp only [path5Mid1, execSymOps_cons, execSymOps, SymOp.step, swapStack_1,
    List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Nat.add_assoc, hlt6, hlt7, hle7, hle8,
    (by decide : 1 ≤ 1 ∧ 1 ≤ 7), (by decide : 1 ≤ 2 ∧ 2 ≤ 13), (by decide : 1 ≤ 4 ∧ 4 ≤ 13),
    true_and, ite_true, Option.bind_some, hM, memExpGas_self]

private theorem execSymOps_midN (env : ExecutionEnv .EVM) (st : SymState)
    (off hVal bOff stride baseOff e base : UInt256) (rest : List UInt256)
    (hstk : st.stack = hVal :: bOff :: stride :: baseOff :: stride :: e :: base :: rest)
    (hlen : rest.length + 11 ≤ 1024)
    (hbOff : bOff.toNat ≤ 0x3a)
    (haw : 3 ≤ st.aw) :
    execSymOps env st (path5MidN off) =
      some { st with
        stack := bOff :: (baseOff + off) :: stride :: baseOff :: stride :: e :: base :: rest
        mem := hVal.toByteArray.write 0 st.mem bOff.toNat 32
        pc := st.pc + 7
        gas := st.gas + 18 } := by
  cases st with | mk stack mem aw pc gas =>
  dsimp only at hstk haw ⊢
  subst hstk
  have hM : MachineState.M aw bOff.toNat 32 = aw :=
    machineState_M_eq_self aw _ 32 (Or.inr (by omega))
  have hlt6 : rest.length + 6 < 1024 := by omega
  have hlt7 : rest.length + 7 < 1024 := by omega
  have hle7 : rest.length + 7 ≤ 1024 := by omega
  have hle8 : rest.length + 8 ≤ 1024 := by omega
  simp only [path5MidN, execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta, swapStack_1,
    List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Nat.add_assoc, hlt6, hlt7, hle7, hle8,
    (by decide : 1 ≤ 1 ∧ 1 ≤ 7), (by decide : 1 ≤ 2 ∧ 2 ≤ 13), (by decide : 1 ≤ 4 ∧ 4 ≤ 13),
    true_and, ite_true, Option.bind_some, hM, memExpGas_self]

private theorem execSymOps_merkleRoundN (env : ExecutionEnv .EVM) (st : SymState)
    (sh lvl bOff sibOff baseOff stride idx adrsBase : UInt256) (rest : List UInt256)
    (hstk : st.stack = bOff :: sibOff :: ⟨0x12⟩ :: baseOff :: stride :: idx :: adrsBase :: rest)
    (hlen : rest.length + 11 ≤ 1024)
    (hbOff : bOff.toNat ≤ 0x62)
    (hcopy : 0x62 - bOff.toNat + 18 ≤ st.aw * 32)
    (haw : 3 ≤ st.aw) :
    let shrN := UInt256.shiftRight idx sh
    let adrsWord := UInt256.lor (UInt256.lor adrsBase shrN) lvl
    let nextOff := UInt256.byteAt (UInt256.land shrN ⟨0x1⟩) offsetMask
    let mem1 := env.calldata.write sibOff.toNat st.mem (0x62 - bOff.toNat) 18
    let mem2 := adrsWord.toByteArray.write 0 mem1 8 32
    let hashVal := UInt256.ofNat (fromByteArrayBigEndian
      (EvmYul.SpongeHash.Keccak256.keccak256 (mem2.readWithPadding 0 0x4c)))
    execSymOps env st (merkleRoundN sh lvl) =
      some { st with
        stack := hashVal :: nextOff :: stride :: baseOff :: stride :: idx :: adrsBase :: rest
        mem := mem2
        pc := st.pc + 63
        gas := st.gas + 110 } := by
  cases st with | mk stack mem aw pc gas =>
  dsimp only at hstk hcopy haw ⊢
  subst hstk
  have hlt4 : rest.length + 4 < 1024 := by omega
  have hlt5 : rest.length + 5 < 1024 := by omega
  have hlt6 : rest.length + 6 < 1024 := by omega
  have hlt7 : rest.length + 7 < 1024 := by omega
  have hlt8 : rest.length + 8 < 1024 := by omega
  have hlt9 : rest.length + 9 < 1024 := by omega
  have hlt10 : rest.length + 10 < 1024 := by omega
  have hle7 : rest.length + 7 ≤ 1024 := by omega
  have hle8 : rest.length + 8 ≤ 1024 := by omega
  have hle9 : rest.length + 9 ≤ 1024 := by omega
  have hle10 : rest.length + 10 ≤ 1024 := by omega
  have hle11 : rest.length + 11 ≤ 1024 := by omega
  have hdst := sub_0x62_toNat bOff hbOff
  have h18 : (⟨0x12⟩ : UInt256).toNat = 18 := by decide
  have h8 : (⟨0x8⟩ : UInt256).toNat = 8 := by decide
  have h0 : (⟨0⟩ : UInt256).toNat = 0 := by decide
  have h4c : (⟨0x4c⟩ : UInt256).toNat = 0x4c := by decide
  have hM1 : MachineState.M aw (0x62 - bOff.toNat) 18 = aw :=
    machineState_M_eq_self aw (0x62 - bOff.toNat) 18 (Or.inr hcopy)
  have hM2 : MachineState.M aw 8 32 = aw :=
    machineState_M_eq_self aw 8 32 (Or.inr (by omega))
  have hM3 : MachineState.M aw 0 0x4c = aw :=
    machineState_M_eq_self aw 0 0x4c (Or.inr (by omega))
  simp only [merkleRoundN, execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta,
    List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Nat.add_assoc, hlt4, hlt5, hlt6, hlt7, hlt8, hlt9, hlt10,
    hle7, hle8, hle9, hle10, hle11,
    (by decide : 1 ≤ 2 ∧ 2 ≤ 13), (by decide : 1 ≤ 6 ∧ 6 ≤ 13), (by decide : 1 ≤ 10 ∧ 10 ≤ 13),
    true_and, ite_true, Option.bind_some,
    hdst, h18, h8, h0, h4c, hM1, hM2, hM3, memExpGas_self]

private theorem execSymOps_round4 (env : ExecutionEnv .EVM) (st : SymState)
    (bOff sibOff baseOff stride idx adrsBase : UInt256) (rest : List UInt256)
    (hstk : st.stack = bOff :: sibOff :: ⟨0x12⟩ :: baseOff :: stride :: idx :: adrsBase :: rest)
    (hlen : rest.length + 11 ≤ 1024)
    (hbOff : bOff.toNat ≤ 0x62)
    (hcopy : 0x62 - bOff.toNat + 18 ≤ st.aw * 32)
    (haw : 3 ≤ st.aw) :
    let shr4 := UInt256.shiftRight idx ⟨0x4⟩
    let adrsWord := UInt256.lor (UInt256.lor adrsBase shr4) ⟨0x400000000⟩
    let nextOff := UInt256.byteAt (UInt256.land shr4 ⟨0x1⟩) offsetMask
    let mem1 := env.calldata.write sibOff.toNat st.mem (0x62 - bOff.toNat) 18
    let mem2 := adrsWord.toByteArray.write 0 mem1 8 32
    let hashVal := UInt256.ofNat (fromByteArrayBigEndian
      (EvmYul.SpongeHash.Keccak256.keccak256 (mem2.readWithPadding 0 0x4c)))
    execSymOps env st path5Round4 =
      some { st with
        stack := hashVal :: baseOff :: ⟨0x48⟩ :: nextOff :: stride :: idx :: adrsBase :: rest
        mem := mem2
        pc := st.pc + 65
        gas := st.gas + 113 } := by
  cases st with | mk stack mem aw pc gas =>
  dsimp only at hstk hcopy haw ⊢
  subst hstk
  have hlt4 : rest.length + 4 < 1024 := by omega
  have hlt5 : rest.length + 5 < 1024 := by omega
  have hlt6 : rest.length + 6 < 1024 := by omega
  have hlt7 : rest.length + 7 < 1024 := by omega
  have hlt8 : rest.length + 8 < 1024 := by omega
  have hlt9 : rest.length + 9 < 1024 := by omega
  have hlt10 : rest.length + 10 < 1024 := by omega
  have hle6 : rest.length + 6 ≤ 1024 := by omega
  have hle7 : rest.length + 7 ≤ 1024 := by omega
  have hle8 : rest.length + 8 ≤ 1024 := by omega
  have hle9 : rest.length + 9 ≤ 1024 := by omega
  have hle10 : rest.length + 10 ≤ 1024 := by omega
  have hle11 : rest.length + 11 ≤ 1024 := by omega
  have hdst := sub_0x62_toNat bOff hbOff
  have h18 : (⟨0x12⟩ : UInt256).toNat = 18 := by decide
  have h8 : (⟨0x8⟩ : UInt256).toNat = 8 := by decide
  have h0 : (⟨0⟩ : UInt256).toNat = 0 := by decide
  have h4c : (⟨0x4c⟩ : UInt256).toNat = 0x4c := by decide
  have hM1 : MachineState.M aw (0x62 - bOff.toNat) 18 = aw :=
    machineState_M_eq_self aw (0x62 - bOff.toNat) 18 (Or.inr hcopy)
  have hM2 : MachineState.M aw 8 32 = aw :=
    machineState_M_eq_self aw 8 32 (Or.inr (by omega))
  have hM3 : MachineState.M aw 0 0x4c = aw :=
    machineState_M_eq_self aw 0 0x4c (Or.inr (by omega))
  simp only [path5Round4, execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta, swapStack_2,
    List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Nat.add_assoc, hlt4, hlt5, hlt6, hlt7, hlt8, hlt9, hlt10,
    hle6, hle7, hle8, hle9, hle10, hle11,
    (by decide : 1 ≤ 2 ∧ 2 ≤ 7), (by decide : 1 ≤ 2 ∧ 2 ≤ 13),
    (by decide : 1 ≤ 6 ∧ 6 ≤ 13), (by decide : 1 ≤ 10 ∧ 10 ≤ 13),
    true_and, ite_true, Option.bind_some,
    hdst, h18, h8, h0, h4c, hM1, hM2, hM3, memExpGas_self]

private theorem execSymOps_round5 (env : ExecutionEnv .EVM) (st : SymState)
    (hVal baseOff bOff idx adrsBase retPc : UInt256) (rest : List UInt256)
    (hstk : st.stack = hVal :: baseOff :: ⟨0x48⟩ :: bOff :: ⟨0x12⟩ :: idx :: adrsBase :: ⟨0x500000000⟩ :: retPc :: rest)
    (hlen : rest.length + 13 ≤ 1024)
    (hbOff : bOff.toNat ≤ 0x3a)
    (hcopy : 0x62 - bOff.toNat + 18 ≤ st.aw * 32)
    (haw : 3 ≤ st.aw) :
    let shr5 := UInt256.shiftRight idx ⟨0x5⟩
    let adrsWord := UInt256.lor (UInt256.lor shr5 adrsBase) ⟨0x500000000⟩
    let mem1 := hVal.toByteArray.write 0 st.mem bOff.toNat 32
    let mem2 := env.calldata.write (baseOff + ⟨0x48⟩).toNat mem1 (0x62 - bOff.toNat) 18
    let mem3 := adrsWord.toByteArray.write 0 mem2 8 32
    let hashVal := UInt256.ofNat (fromByteArrayBigEndian
      (EvmYul.SpongeHash.Keccak256.keccak256 (mem3.readWithPadding 0 0x4c)))
    execSymOps env st path5Round5 =
      some { st with
        stack := retPc :: hashVal :: rest
        mem := mem3
        pc := st.pc + 21
        gas := st.gas + 98 } := by
  cases st with | mk stack mem aw pc gas =>
  dsimp only at hstk hcopy haw ⊢
  subst hstk
  have hlt1 : rest.length + 1 < 1024 := by omega
  have hlt2 : rest.length + 2 < 1024 := by omega
  have hlt4 : rest.length + 4 < 1024 := by omega
  have hlt7 : rest.length + 7 < 1024 := by omega
  have hlt9 : rest.length + 9 < 1024 := by omega
  have hle2 : rest.length + 2 ≤ 1024 := by omega
  have hle3 : rest.length + 3 ≤ 1024 := by omega
  have hle4 : rest.length + 4 ≤ 1024 := by omega
  have hle5 : rest.length + 5 ≤ 1024 := by omega
  have hle7 : rest.length + 7 ≤ 1024 := by omega
  have hle8 : rest.length + 8 ≤ 1024 := by omega
  have hle10 : rest.length + 10 ≤ 1024 := by omega
  have hdst := sub_0x62_toNat bOff (by omega)
  have h18 : (⟨0x12⟩ : UInt256).toNat = 18 := by decide
  have h8 : (⟨0x8⟩ : UInt256).toNat = 8 := by decide
  have h0 : (⟨0⟩ : UInt256).toNat = 0 := by decide
  have h4c : (⟨0x4c⟩ : UInt256).toNat = 0x4c := by decide
  have hM0 : MachineState.M aw bOff.toNat 32 = aw :=
    machineState_M_eq_self aw bOff.toNat 32 (Or.inr (by omega))
  have hM1 : MachineState.M aw (0x62 - bOff.toNat) 18 = aw :=
    machineState_M_eq_self aw (0x62 - bOff.toNat) 18 (Or.inr hcopy)
  have hM2 : MachineState.M aw 8 32 = aw :=
    machineState_M_eq_self aw 8 32 (Or.inr (by omega))
  have hM3 : MachineState.M aw 0 0x4c = aw :=
    machineState_M_eq_self aw 0 0x4c (Or.inr (by omega))
  simp only [path5Round5, execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta, swapStack_1,
    List.length_cons, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Nat.add_assoc, hlt1, hlt2, hlt4, hlt7, hlt9,
    hle2, hle3, hle4, hle5, hle7, hle8, hle10,
    (by decide : 1 ≤ 1 ∧ 1 ≤ 7), (by decide : 1 ≤ 4 ∧ 4 ≤ 13),
    true_and, ite_true, Option.bind_some,
    hdst, h18, h8, h0, h4c, hM0, hM1, hM2, hM3, memExpGas_self]

/-! ### Part 2: Universal Byte-Level Memory & Keccak Equivalence -/

private theorem zeroes_data_eq (n : Nat) (hn : n < 2 ^ 32) :
    (ffi.ByteArray.zeroes ⟨n⟩).data = Array.replicate n (0 : UInt8) := by
  have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) System.Platform.le_numBits
  have hlt : n < 2 ^ System.Platform.numBits := Nat.lt_of_lt_of_le hn hpow
  show Array.replicate ({ toBitVec := (n : BitVec System.Platform.numBits) } : USize).toNat 0 = _
  simp only [USize.toNat, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem zeroes_sub_data_eq (a b : Nat) (ha : a < 2 ^ 32) (hb : b ≤ a) :
    (ffi.ByteArray.zeroes
      ({ toBitVec := (a : BitVec System.Platform.numBits) - (b : BitVec System.Platform.numBits) } : USize)).data =
      Array.replicate (a - b) (0 : UInt8) := by
  have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide) System.Platform.le_numBits
  have ha' : a < 2 ^ System.Platform.numBits := Nat.lt_of_lt_of_le ha hpow
  have hb' : b < 2 ^ System.Platform.numBits := Nat.lt_of_le_of_lt hb ha'
  show Array.replicate ({ toBitVec := (a : BitVec System.Platform.numBits) - (b : BitVec System.Platform.numBits) } : USize).toNat 0 = _
  have htoNat : ({ toBitVec := (a : BitVec System.Platform.numBits) - (b : BitVec System.Platform.numBits) } : USize).toNat = a - b := by
    simp only [USize.toNat, BitVec.toNat_sub, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb']
    rw [show 2 ^ System.Platform.numBits - b + a = 2 ^ System.Platform.numBits + (a - b) from by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [htoNat]

private theorem copySlice_getD (src dest : ByteArray) (srcOff destOff len i : Nat)
    (hsrc : srcOff + len ≤ src.size) (hdest : destOff ≤ dest.size) :
    (src.copySlice srcOff dest destOff len).data.getD i 0 =
      if destOff ≤ i ∧ i < destOff + len then
        src.data.getD (srcOff + (i - destOff)) 0
      else
        dest.data.getD i 0 := by
  have hcs := ByteArray.data_copySlice src srcOff dest destOff len true
  rw [hcs]
  have hdsz : dest.size = dest.data.size := rfl
  have hssz : src.size = src.data.size := rfl
  have hsz1 : (dest.data.extract 0 destOff).size = destOff := by
    simp [Array.size_extract]; omega
  have hsz2 : (src.data.extract srcOff (srcOff + len)).size = len := by
    simp [Array.size_extract]; omega
  have hmin : min len (src.data.size - srcOff) = len := by omega
  rw [hmin]
  have hsz3 : (dest.data.extract (destOff + len) dest.data.size).size =
      dest.data.size - (destOff + len) := by
    simp [Array.size_extract]
  set A := dest.data.extract 0 destOff
  set B := src.data.extract srcOff (srcOff + len)
  set C := dest.data.extract (destOff + len) dest.data.size
  by_cases hi1 : i < destOff
  · rw [ite_eq_right (by omega)]
    have hlt : i < ((A ++ B) ++ C).size := by simp [Array.size_append, hsz1, hsz2]; omega
    rw [← Array.getElem_eq_getD (fallback := 0) (h := hlt),
      Array.getElem_append_left (by simp [Array.size_append, hsz1, hsz2]; omega),
      Array.getElem_append_left (by omega)]
    have hdi : i < dest.data.size := by omega
    rw [← Array.getElem_eq_getD (fallback := 0) (h := hdi)]
    simp [A, Array.getElem_extract]
  · by_cases hi2 : i < destOff + len
    · rw [ite_eq_left (by omega)]
      have hlt : i < ((A ++ B) ++ C).size := by simp [Array.size_append, hsz1, hsz2]; omega
      rw [← Array.getElem_eq_getD (fallback := 0) (h := hlt),
        Array.getElem_append_left (by simp [Array.size_append, hsz1, hsz2]; omega),
        Array.getElem_append_right (by omega)]
      have hsi : srcOff + (i - destOff) < src.data.size := by omega
      rw [← Array.getElem_eq_getD (fallback := 0) (h := hsi)]
      simp [B, hsz1, Array.getElem_extract]
    · rw [ite_eq_right (by omega)]
      by_cases hi3 : i < dest.data.size
      · have hlt : i < ((A ++ B) ++ C).size := by
          simp [Array.size_append, hsz1, hsz2, hsz3]; omega
        rw [← Array.getElem_eq_getD (fallback := 0) (h := hlt),
          Array.getElem_append_right (by simp [Array.size_append, hsz1, hsz2]; omega)]
        rw [← Array.getElem_eq_getD (fallback := 0) (h := hi3)]
        simp [C, Array.size_append, hsz1, hsz2, Array.getElem_extract,
          show destOff + len + (i - (destOff + len)) = i by omega]
      · have hge : ((A ++ B) ++ C).size ≤ i := by
          simp [Array.size_append, hsz1, hsz2, hsz3]; omega
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hge,
          Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]

private theorem byteArray_write_getD (src dest : ByteArray) (srcAddr destAddr len i : Nat)
    (hd : destAddr < 2 ^ 32) (hl : len < 2 ^ 32) :
    (src.write srcAddr dest destAddr len).data.getD i 0 =
      if destAddr ≤ i ∧ i < destAddr + len then
        src.data.getD (srcAddr + (i - destAddr)) 0
      else
        dest.data.getD i 0 := by
  unfold ByteArray.write
  by_cases hlen : len = 0
  · rw [ite_eq_left hlen, ite_eq_right (by omega)]
  · rw [ite_eq_right hlen]
    by_cases hge : srcAddr ≥ src.size
    · rw [ite_eq_left hge]
      dsimp only
      set len' := min len (dest.size - destAddr)
      set dAddr' := min destAddr dest.size
      have hzero : (ffi.ByteArray.zeroes ⟨len'⟩).size = len' := by
        show (ffi.ByteArray.zeroes ⟨len'⟩).data.size = len'
        rw [zeroes_data_eq len' (by omega), Array.size_replicate]
      rw [copySlice_getD _ dest 0 dAddr' len' i (by rw [hzero]; omega) (by omega)]
      by_cases h1 : destAddr ≤ i ∧ i < destAddr + len
      · rw [ite_eq_left h1]
        have hsZero : src.data.getD (srcAddr + (i - destAddr)) 0 = 0 := by
          have hsOut : src.data.size ≤ srcAddr + (i - destAddr) := by
            have : src.size = src.data.size := rfl; omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsOut]; rfl
        rw [hsZero]
        by_cases h2 : dAddr' ≤ i ∧ i < dAddr' + len'
        · rw [ite_eq_left h2, zeroes_data_eq len' (by omega)]
          rw [← Array.getElem_eq_getD (fallback := 0) (h := by simp; omega), Array.getElem_replicate]
        · rw [ite_eq_right h2]
          have hdOut : dest.data.size ≤ i := by
            have : dest.size = dest.data.size := rfl; omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hdOut]; rfl
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
    · rw [ite_eq_right hge]
      dsimp only
      set pLen := min len (src.size - srcAddr)
      set endPad := min dest.size (destAddr + len)
      set sPad := endPad - (destAddr + pLen)
      set dPad := destAddr - dest.size
      have hsPadSz : (ffi.ByteArray.zeroes ⟨sPad⟩).size = sPad := by
        show (ffi.ByteArray.zeroes ⟨sPad⟩).data.size = sPad
        rw [zeroes_data_eq sPad (by omega), Array.size_replicate]
      have hdPadSz : (ffi.ByteArray.zeroes ⟨dPad⟩).size = dPad := by
        show (ffi.ByteArray.zeroes ⟨dPad⟩).data.size = dPad
        rw [zeroes_data_eq dPad (by omega), Array.size_replicate]
      have hsrcFit : srcAddr + (pLen + sPad) ≤ (src ++ ffi.ByteArray.zeroes ⟨sPad⟩).size := by
        rw [ByteArray.size_append, hsPadSz]; omega
      have hdestFit : destAddr ≤ (dest ++ ffi.ByteArray.zeroes ⟨dPad⟩).size := by
        rw [ByteArray.size_append, hdPadSz]; omega
      rw [copySlice_getD _ _ srcAddr destAddr (pLen + sPad) i hsrcFit hdestFit]
      have hzeroGetD : ∀ (a : ByteArray) (k idx : Nat) (hk : k < 2 ^ 32),
          (a ++ ffi.ByteArray.zeroes ⟨k⟩).data.getD idx 0 = a.data.getD idx 0 := by
        intro a k idx hk
        rw [ByteArray.data_append, zeroes_data_eq k hk]
        by_cases hlt : idx < a.data.size
        · rw [← Array.getElem_eq_getD (fallback := 0) (h := by rw [Array.size_append]; omega),
            Array.getElem_append_left hlt, ← Array.getElem_eq_getD (fallback := 0) (h := hlt)]
        · have haZero : a.data.getD idx 0 = 0 := by
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
          rw [haZero]
          by_cases hlt2 : idx < (a.data ++ Array.replicate k 0).size
          · rw [← Array.getElem_eq_getD (fallback := 0) (h := hlt2),
              Array.getElem_append_right (by omega), Array.getElem_replicate]
          · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
      rw [hzeroGetD src sPad _ (by omega), hzeroGetD dest dPad _ (by omega)]
      by_cases h1 : destAddr ≤ i ∧ i < destAddr + (pLen + sPad)
      · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
      · rw [ite_eq_right h1]
        by_cases h2 : destAddr ≤ i ∧ i < destAddr + len
        · rw [ite_eq_left h2]
          have hsOut : src.data.size ≤ srcAddr + (i - destAddr) := by
            have : src.size = src.data.size := rfl; omega
          have hdOut : dest.data.size ≤ i := by
            have : dest.size = dest.data.size := rfl; omega
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hdOut,
            Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hsOut]
        · rw [ite_eq_right h2]

private theorem readWithPadding_toList (a : ByteArray) (off len : Nat) (hl : len < 2 ^ 32) :
    (a.readWithPadding off len).data.toList = (List.range len).map (fun i => a.data.getD (off + i) 0) := by
  unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
  rw [ite_eq_right (by omega : ¬ len ≥ 2 ^ 64)]
  dsimp only
  by_cases hge : off ≥ a.size
  · rw [ite_eq_left hge]
    have hzero : (ffi.ByteArray.zeroes ⟨len - ByteArray.empty.size⟩).data = Array.replicate len 0 := by
      simpa [Nat.sub_zero] using zeroes_sub_data_eq len 0 hl (Nat.zero_le len)
    rw [ByteArray.data_append, hzero, Array.toList_append]
    change [] ++ (Array.replicate len (0 : UInt8)).toList = _
    rw [List.nil_append, Array.toList_replicate]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_replicate, List.getElem_map, List.getElem_range]
    have hOut : a.data.size ≤ off + i := by
      have : a.size = a.data.size := rfl; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hOut]; rfl
  · rw [ite_eq_right hge]
    set l' := min len a.size
    set rd := a.extract off (off + l')
    have haSz : a.size = a.data.size := rfl
    have hrdSz : rd.size = min (off + len) a.size - off := by
      simp [rd, l', ByteArray.size_extract]; omega
    have hrdDataSz : rd.data.size = rd.size := rfl
    have hzero : (ffi.ByteArray.zeroes ⟨len - rd.size⟩).data = Array.replicate (len - rd.size) 0 :=
      zeroes_sub_data_eq len rd.size hl (by omega)
    have hlenEq : (rd ++ ffi.ByteArray.zeroes ⟨len - rd.size⟩).data.toList.length =
        ((List.range len).map (fun i => a.data.getD (off + i) 0)).length := by
      rw [Array.length_toList, ByteArray.data_append, hzero, Array.size_append, Array.size_replicate]
      simp [ByteArray.size_data, List.length_map, List.length_range]; omega
    apply List.ext_getElem hlenEq
    intro i hi1 hi2
    have hi : i < len := by simp at hi2; exact hi2
    rw [Array.getElem_toList, List.getElem_map, List.getElem_range]
    simp only [ByteArray.data_append, hzero]
    by_cases hlt : i < rd.data.size
    · rw [Array.getElem_append_left hlt]
      have hai : off + i < a.data.size := by omega
      rw [← Array.getElem_eq_getD (fallback := 0) (h := hai)]
      simp [rd, ByteArray.data_extract, Array.getElem_extract]
    · rw [Array.getElem_append_right (by omega), Array.getElem_replicate]
      have hOut : a.data.size ≤ off + i := by omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hOut]; rfl

private theorem readWithPadding_eq_of_getD (a b : ByteArray) (off len : Nat) (hl : len < 2 ^ 32)
    (h : ∀ i < len, a.data.getD (off + i) 0 = b.data.getD (off + i) 0) :
    a.readWithPadding off len = b.readWithPadding off len := by
  ext1
  apply Array.ext'
  rw [readWithPadding_toList a off len hl, readWithPadding_toList b off len hl]
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  simp only [List.getElem_map, List.getElem_range]
  exact h i (by simp at hi1; exact hi1)

private theorem uint256_toByteArray_getD (v : UInt256) (i : Nat) (hi : i < 32) :
    v.toByteArray.data.getD i 0 = UInt8.ofNat ((v.toNat / 2 ^ (8 * (31 - i))) % 256) := by
  have hsz : i < v.toByteArray.data.size := by
    have := UInt256.size_toByteArray v; exact hi.trans_eq this.symm
  rw [← Array.getElem_eq_getD (fallback := 0) (h := hsz)]
  have h1 := UInt256.toNat_get!_toByteArray v i hi
  have hget : (v.toByteArray.get! i) = v.toByteArray.data[i] := by
    show v.toByteArray.data[i]! = v.toByteArray.data[i]
    exact getElem!_pos v.toByteArray.data i hsz
  rw [hget] at h1
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  show v.toByteArray.data[i].toNat = (UInt8.ofNat ((v.toNat / 2 ^ (8 * (31 - i))) % 256)).toNat
  rw [h1, UInt8.toNat_ofNat', Nat.mod_mod]
  have h256 : 256 ^ (31 - i) = 2 ^ (8 * (31 - i)) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [h256]

private theorem fromBytesBigEndian_eq_toNat :
    ∀ (bs : List UInt8), EvmYul.fromBytesBigEndian bs = leanSphincs.Spec.toNat bs := by
  have haux : ∀ (bs : List UInt8) (acc : Nat),
      bs.foldl (fun a b => 256 * a + b.toNat) acc =
        EvmYul.fromBytes' bs.reverse + acc * 256 ^ bs.length := by
    intro bs
    induction bs with
    | nil => intro acc; simp [EvmYul.fromBytes']
    | cons b rest ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.length_cons]
      rw [ih]
      have happ : ∀ (xs : List UInt8) (y : UInt8),
          EvmYul.fromBytes' (xs ++ [y]) = EvmYul.fromBytes' xs + y.toNat * 256 ^ xs.length := by
        intro xs y
        induction xs with
        | nil => simp [EvmYul.fromBytes']
        | cons x xs ihx =>
          simp only [List.cons_append, List.length_cons]
          change x.toNat + 2 ^ 8 * EvmYul.fromBytes' (xs ++ [y]) =
            (x.toNat + 2 ^ 8 * EvmYul.fromBytes' xs) + y.toNat * 256 ^ (xs.length + 1)
          rw [ihx, show (2 : Nat) ^ 8 = 256 by decide, Nat.pow_succ]
          ring
      rw [happ, List.length_reverse, Nat.pow_succ]
      ring
  intro bs
  have h := haux bs 0
  simp only [Nat.zero_mul, Nat.add_zero] at h
  exact h.symm

private theorem byteArray_toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  have hloop : ∀ (i : Nat) (r : List UInt8),
      ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro i
    induction hrem : b.size - i generalizing i with
    | zero =>
      intro r
      unfold ByteArray.toList.loop
      have hge : ¬ i < b.size := by omega
      rw [ite_eq_right hge, List.drop_of_length_le (by simp; omega), List.append_nil]
    | succ k ih =>
      intro r
      unfold ByteArray.toList.loop
      have hlt : i < b.size := by omega
      rw [ite_eq_left hlt, ih (i + 1) (by omega) (b.get! i :: r)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 1
      have hget : b.get! i = b.data[i] := by
        show b.data[i]! = b.data[i]; exact getElem!_pos b.data i hlt
      rw [hget, ← List.getElem_cons_drop (as := b.data.toList) (i := i) (h := by simp; exact hlt)]
      rfl
  simpa [ByteArray.toList] using hloop 0 []

private theorem keccak_evm_eq_toNat (msg : ByteArray) :
    fromByteArrayBigEndian (EvmYul.SpongeHash.Keccak256.keccak256 msg) =
      leanSphincs.Spec.toNat
        (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 msg.data.toList)) := by
  unfold fromByteArrayBigEndian EvmYul.SpongeHash.Keccak256.keccak256
  rw [byteArray_toList_eq]
  change fromBytesBigEndian (EvmYul.SpongeHash.Keccak256.keccak256List msg.data.toList).toArray.toList = _
  rw [List.toList_toArray, Bridge.Keccak.keccak256List_eq, fromBytesBigEndian_eq_toNat]

private theorem evm_merkle_step_eq (mem calldata : ByteArray) (p8 : SpecBytes)
    (src : Nat → PhysByte) (e val adrsWord : UInt256) (sibOff : Nat)
    (hp8 : (mem.readWithPadding 0 8).data.toList = p8)
    (hsrc : ∀ i < 18, UInt8.ofNat (src (sibOff + i)).val = calldata.data.getD (sibOff + i) 0) :
    let bOff := UInt256.byteAt (UInt256.land e ⟨1⟩) offsetMask
    let mem1 := val.toByteArray.write 0 mem bOff.toNat 32
    let mem2 := calldata.write sibOff mem1 (0x62 - bOff.toNat) 18
    let mem3 := adrsWord.toByteArray.write 0 mem2 8 32
    (UInt256.ofNat (fromByteArrayBigEndian
      (EvmYul.SpongeHash.Keccak256.keccak256 (mem3.readWithPadding 0 0x4c)))).toNat =
        merkleStepWord p8 adrsWord.toNat e.toNat val.toNat (srcBytes src sibOff 18) ∧
    (mem3.readWithPadding 0 8).data.toList = p8 ∧
    (∀ i, i < 8 ∨ 0x5a ≤ i → mem3.data.getD i 0 = mem.data.getD i 0) := by
  intro bOff mem1 mem2 mem3
  have hbCases : bOff = ⟨0x28⟩ ∨ bOff = ⟨0x3a⟩ := (byteAt_0x283a_cases e).1
  have hbRange : 0x28 ≤ bOff.toNat ∧ bOff.toNat ≤ 0x3a := by
    rcases hbCases with h | h <;> rw [h] <;> decide
  have hpres : ∀ i, i < 8 ∨ 0x5a ≤ i → mem3.data.getD i 0 = mem.data.getD i 0 := by
    intro i hi
    simp only [mem3, mem2, mem1]
    rw [byteArray_write_getD _ _ 0 8 32 i (by decide) (by decide),
      ite_eq_right (by omega),
      byteArray_write_getD _ _ sibOff (0x62 - bOff.toNat) 18 i (by omega) (by decide),
      ite_eq_right (by omega),
      byteArray_write_getD _ _ 0 bOff.toNat 32 i (by omega) (by decide),
      ite_eq_right (by omega)]
  have hp8' : (mem3.readWithPadding 0 8).data.toList = p8 := by
    rw [readWithPadding_eq_of_getD mem3 mem 0 8 (by decide) (fun i hi => by simpa using hpres i (Or.inl hi)), hp8]
  refine ⟨?_, hp8', hpres⟩
  have hp8Len : p8.length = 8 := by rw [← hp8, readWithPadding_toList _ 0 8 (by decide)]; simp
  have h76 : (mem3.readWithPadding 0 0x4c).data.toList =
      p8 ++ topBytes adrsWord.toNat 32 ++
        (if e.toNat % 2 = 0 then topBytes val.toNat 18 ++ srcBytes src sibOff 18
         else srcBytes src sibOff 18 ++ topBytes val.toNat 18) := by
    rw [readWithPadding_toList mem3 0 0x4c (by decide)]
    have hlen : ((List.range 0x4c).map (fun i => mem3.data.getD (0 + i) 0)).length =
        (p8 ++ topBytes adrsWord.toNat 32 ++
          (if e.toNat % 2 = 0 then topBytes val.toNat 18 ++ srcBytes src sibOff 18
           else srcBytes src sibOff 18 ++ topBytes val.toNat 18)).length := by
      split_ifs <;> simp [hp8Len, topBytes, srcBytes]
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hi76 : i < 76 := by simp at hi1; exact hi1
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
    by_cases hlt8 : i < 8
    · rw [hpres i (Or.inl hlt8)]
      have h1 : i < (p8 ++ topBytes adrsWord.toNat 32).length := by simp [hp8Len, topBytes]; omega
      rw [List.getElem_append_left h1, List.getElem_append_left (by omega)]
      have hp8i := congrArg (fun l => l[i]?) hp8
      rw [readWithPadding_toList mem 0 8 (by decide), List.getElem?_map, List.getElem?_range hlt8,
        Option.map_some, List.getElem?_eq_getElem (by omega), Option.some.injEq] at hp8i
      simpa using hp8i
    · by_cases hlt40 : i < 40
      · have h1 : i < (p8 ++ topBytes adrsWord.toNat 32).length := by simp [hp8Len, topBytes]; omega
        rw [List.getElem_append_left h1, List.getElem_append_right (by omega)]
        simp only [hp8Len, topBytes, List.getElem_map, List.getElem_range]
        simp only [mem3]
        rw [byteArray_write_getD _ _ 0 8 32 i (by decide) (by decide), ite_eq_left (by omega), Nat.zero_add]
        exact uint256_toByteArray_getD adrsWord (i - 8) (by omega)
      · have h40 : (p8 ++ topBytes adrsWord.toNat 32).length = 40 := by simp [hp8Len, topBytes]
        rw [List.getElem_append_right (by omega)]
        simp only [h40]
        simp only [mem3, mem2, mem1]
        rw [byteArray_write_getD _ _ 0 8 32 i (by decide) (by decide), ite_eq_right (by omega)]
        rcases Nat.mod_two_eq_zero_or_one e.toNat with he0 | he1
        · have hb28 : bOff = ⟨0x28⟩ := by
            have hbit : UInt256.land e ⟨1⟩ = ⟨0⟩ := by
              apply UInt256.ext; apply BitVec.eq_of_toNat_eq
              show ((e.val : Nat) &&& 1) % 2 ^ 256 = 0
              rw [Nat.and_one_is_mod, show (e.val : Nat) = e.toNat from rfl, he0, Nat.zero_mod]
            change UInt256.byteAt (UInt256.land e ⟨1⟩) offsetMask = ⟨0x28⟩
            rw [hbit]; decide
          have hbNat : bOff.toNat = 40 := by rw [hb28]; decide
          simp only [he0, ↓reduceIte, hbNat, show 0x62 - 40 = 58 by rfl]
          by_cases hlt58 : i < 58
          · rw [byteArray_write_getD _ _ sibOff 58 18 i (by decide) (by decide), ite_eq_right (by omega),
              byteArray_write_getD _ _ 0 40 32 i (by decide) (by decide), ite_eq_left (by omega), Nat.zero_add,
              List.getElem_append_left (by simp [topBytes]; omega)]
            simp only [topBytes, List.getElem_map, List.getElem_range]
            exact uint256_toByteArray_getD val (i - 40) (by omega)
          · rw [byteArray_write_getD _ _ sibOff 58 18 i (by decide) (by decide), ite_eq_left (by omega),
              List.getElem_append_right (by simp [topBytes]; omega)]
            simp only [topBytes, List.length_map, List.length_range, srcBytes,
              List.getElem_map, List.getElem_range, show i - 40 - 18 = i - 58 by omega]
            exact (hsrc (i - 58) (by omega)).symm
        · have hb3a : bOff = ⟨0x3a⟩ := by
            have hbit : UInt256.land e ⟨1⟩ = ⟨1⟩ := by
              apply UInt256.ext; apply BitVec.eq_of_toNat_eq
              show ((e.val : Nat) &&& 1) % 2 ^ 256 = 1
              rw [Nat.and_one_is_mod, show (e.val : Nat) = e.toNat from rfl, he1, Nat.mod_eq_of_lt (by decide)]
            change UInt256.byteAt (UInt256.land e ⟨1⟩) offsetMask = ⟨0x3a⟩
            rw [hbit]; decide
          have hbNat : bOff.toNat = 58 := by rw [hb3a]; decide
          simp only [he1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, hbNat, show 0x62 - 58 = 40 by rfl]
          by_cases hlt58 : i < 58
          · rw [byteArray_write_getD _ _ sibOff 40 18 i (by decide) (by decide), ite_eq_left (by omega),
              List.getElem_append_left (by simp [srcBytes]; omega)]
            simp only [srcBytes, List.getElem_map, List.getElem_range]
            exact (hsrc (i - 40) (by omega)).symm
          · rw [byteArray_write_getD _ _ sibOff 40 18 i (by decide) (by decide), ite_eq_right (by omega),
              byteArray_write_getD _ _ 0 58 32 i (by decide) (by decide), ite_eq_left (by omega), Nat.zero_add,
              List.getElem_append_right (by simp [srcBytes]; omega)]
            simp only [srcBytes, List.length_map, List.length_range, topBytes,
              List.getElem_map, List.getElem_range, show i - 40 - 18 = i - 58 by omega]
            exact uint256_toByteArray_getD val (i - 58) (by omega)
  rw [keccak_evm_eq_toNat, h76]
  have hlt256 : merkleStepWord p8 adrsWord.toNat e.toNat val.toNat (srcBytes src sibOff 18) < 2 ^ 256 := by
    unfold merkleStepWord
    have hfold_lt : ∀ (bs : List UInt8), leanSphincs.Spec.toNat bs < 256 ^ bs.length := by
      intro bs
      have haux : ∀ (xs : List UInt8) (acc : Nat),
          xs.foldl (fun a b => 256 * a + b.toNat) acc < (acc + 1) * 256 ^ xs.length := by
        intro xs; induction xs with
        | nil => intro acc; simp
        | cons x rest ih =>
          intro acc; simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
          have h1 := ih (256 * acc + x.toNat)
          have hx : x.toNat < 256 := x.toFin.isLt
          have h2 : (256 * acc + x.toNat + 1) * 256 ^ rest.length ≤ (acc + 1) * (256 ^ rest.length * 256) := by
            have : 256 * acc + x.toNat + 1 ≤ (acc + 1) * 256 := by omega
            calc (256 * acc + x.toNat + 1) * 256 ^ rest.length
                ≤ (acc + 1) * 256 * 256 ^ rest.length := Nat.mul_le_mul_right _ this
              _ = (acc + 1) * (256 ^ rest.length * 256) := by ring
          exact Nat.lt_of_lt_of_le h1 h2
      simpa [leanSphincs.Spec.toNat] using haux bs 0
    have h32 : ∀ d, (leanSphincs.Keccak.digestBytes d).length = 32 := by
      intro ⟨⟨l⟩, hl⟩
      rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | _⟩⟩⟩⟩ <;> simp at hl
      simp [leanSphincs.Keccak.digestBytes, leanSphincs.Keccak.wordBytes]
    have h := hfold_lt (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256
      (p8 ++ topBytes adrsWord.toNat 32 ++
        (if e.toNat % 2 = 0 then topBytes val.toNat 18 ++ srcBytes src sibOff 18
         else srcBytes src sibOff 18 ++ topBytes val.toNat 18))))
    rw [h32] at h
    exact h.trans_eq (by decide : 256 ^ 32 = 2 ^ 256)
  change (BitVec.ofNat 256 (merkleStepWord p8 adrsWord.toNat e.toNat val.toNat (srcBytes src sibOff 18))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]

private theorem shiftRight_toNat (x : UInt256) (k : Nat) (hk : k < 256) :
    (UInt256.shiftRight x (UInt256.ofNat k)).toNat = x.toNat / 2 ^ k := by
  have hkToNat : (UInt256.ofNat k).toNat = k := by
    change (BitVec.ofNat 256 k).toNat = k
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnot : ¬ (UInt256.ofNat k).val ≥ 256 := by
    show ¬ (UInt256.ofNat k).toNat ≥ 256; omega
  have h1 : (UInt256.shiftRight x (UInt256.ofNat k)).toNat = (x.toNat >>> k) % 2 ^ 256 := by
    unfold UInt256.shiftRight
    rw [ite_eq_right hnot]
    show (BitVec.ofFin (x.val >>> (UInt256.ofNat k).val)).toNat = _
    rw [BitVec.toNat_ofFin]
    show ((x.val : Nat) >>> ((UInt256.ofNat k).val : Nat)) % 2 ^ 256 = _
    rw [show ((UInt256.ofNat k).val : Nat) = (UInt256.ofNat k).toNat from rfl, hkToNat]; rfl
  have hxLt : x.toNat < 2 ^ 256 := x.toBitVec.isLt
  rw [h1, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hxLt)]

private theorem uint256_lor_toNat (a b : UInt256) :
    (UInt256.lor a b).toNat = a.toNat ||| b.toNat := by
  show (BitVec.ofFin (Fin.lor a.val b.val)).toNat = _
  rw [BitVec.toNat_ofFin]
  show ((a.val : Nat) ||| (b.val : Nat)) % 2 ^ 256 = _
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.toBitVec.isLt b.toBitVec.isLt)

private theorem lor_adrs_toNat (base shrVal : UInt256) (h : Nat) (hh : h * 2 ^ 32 < 2 ^ 256) :
    (UInt256.lor (UInt256.lor base shrVal) (UInt256.ofNat (h * 2 ^ 32))).toNat =
      pathAdrsWord base.toNat h shrVal.toNat := by
  rw [uint256_lor_toNat, uint256_lor_toNat]
  have hlToNat : (UInt256.ofNat (h * 2 ^ 32)).toNat = h * 2 ^ 32 := by
    change (BitVec.ofNat 256 (h * 2 ^ 32)).toNat = h * 2 ^ 32
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh]
  rw [hlToNat]
  unfold pathAdrsWord Verity.Core.Uint256.or Verity.Core.Uint256.ofNat
  have hbLt : base.toNat < 2 ^ 256 := base.toBitVec.isLt
  have hsLt : shrVal.toNat < 2 ^ 256 := shrVal.toBitVec.isLt
  have hb : base.toNat % Verity.Core.Uint256.modulus = base.toNat := Nat.mod_eq_of_lt hbLt
  have hs : shrVal.toNat % Verity.Core.Uint256.modulus = shrVal.toNat := Nat.mod_eq_of_lt hsLt
  have hl : (h * 2 ^ 32) % Verity.Core.Uint256.modulus = h * 2 ^ 32 := Nat.mod_eq_of_lt hh
  simp only [hb, hs, hl]
  change (base.toNat ||| shrVal.toNat) ||| h * 2 ^ 32 =
    (((base.toNat ||| h * 2 ^ 32) % 2 ^ 256) % 2 ^ 256 ||| shrVal.toNat) % 2 ^ 256
  rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow hbLt hh),
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow hbLt hh),
    Nat.mod_eq_of_lt (Nat.or_lt_two_pow (Nat.or_lt_two_pow hbLt hh) hsLt)]
  rw [Nat.or_assoc, Nat.or_comm shrVal.toNat (h * 2 ^ 32), ← Nat.or_assoc]

private theorem lor_adrs5_toNat (base shrVal : UInt256) :
    (UInt256.lor (UInt256.lor shrVal base) ⟨0x500000000⟩).toNat =
      pathAdrsWord base.toNat 5 shrVal.toNat := by
  have hcomm : UInt256.lor shrVal base = UInt256.lor base shrVal := by
    apply UInt256.ext; apply BitVec.eq_of_toNat_eq
    change (UInt256.lor shrVal base).toNat = (UInt256.lor base shrVal).toNat
    rw [uint256_lor_toNat, uint256_lor_toNat, Nat.or_comm]
  rw [hcomm]
  exact lor_adrs_toNat base shrVal 5 (by decide)

/-! ### Part 3: Main Theorem `X_path5_contract` -/

private theorem merkle_step_ex (mem calldata : ByteArray) (p8 : SpecBytes)
    (src : Nat → PhysByte) (e val adrsWord : UInt256) (sibOff : Nat)
    (hp8 : (mem.readWithPadding 0 8).data.toList = p8)
    (hsrc : ∀ i < 18, UInt8.ofNat (src (sibOff + i)).val = calldata.data.getD (sibOff + i) 0) :
    let bOff := UInt256.byteAt (UInt256.land e ⟨1⟩) offsetMask
    let mem1 := val.toByteArray.write 0 mem bOff.toNat 32
    let mem2 := calldata.write sibOff mem1 (0x62 - bOff.toNat) 18
    let mem3 := adrsWord.toByteArray.write 0 mem2 8 32
    ∃ (hOut : UInt256) (memOut : ByteArray),
      memOut = mem3 ∧
      hOut = UInt256.ofNat (fromByteArrayBigEndian
        (EvmYul.SpongeHash.Keccak256.keccak256 (mem3.readWithPadding 0 0x4c))) ∧
      hOut.toNat = merkleStepWord p8 adrsWord.toNat e.toNat val.toNat (srcBytes src sibOff 18) ∧
      (memOut.readWithPadding 0 8).data.toList = p8 ∧
      (∀ i, i < 8 ∨ 0x5a ≤ i → memOut.data.getD i 0 = mem.data.getD i 0) :=
  ⟨_, _, rfl, rfl, evm_merkle_step_eq mem calldata p8 src e val adrsWord sibOff hp8 hsrc⟩

/-- Exact, sound `XReaches` contract for `fun_path5` (`0x228e → retPc`):
    137 steps, 649 Cancun gas at `aw ≥ 3`, preserving `[0x60, 0x31e)`, `[0x00, 0x08)`,
    `activeWords`, and world state, and returning `Model.path5`. -/
theorem X_path5_contract
    (s : EVM.State) (retPc : UInt256) (rest : List UInt256)
    (h0 e p base : UInt256) (p8 : SpecBytes) (src : Nat → PhysByte)
    (hEntry : SubroutineEntry 0x228e s retPc)
    (hStack : s.stack = h0 :: e :: p :: base :: retPc :: rest)
    (hStackLen : rest.length + 13 ≤ 1024)
    (hGas : path5Budget.2 ≤ s.gasAvailable.toNat)
    (hAw : 3 ≤ s.activeWords.toNat)
    (hp8 : (s.memory.readWithPadding 0 8).data.toList = p8)
    (hsrc : ∀ i < 90, UInt8.ofNat (src (p.toNat + i)).val = s.executionEnv.calldata.data.getD (p.toNat + i) 0)
    (hpBound : p.toNat + 0x48 < 2 ^ 256) :
    ∃ fuel0 fuel1 s',
      XReaches Bridge.Statement.deployedValidJumps fuel0 s fuel1 s' ∧
      s'.pc = retPc ∧
      Steps fuel0 fuel1 = path5Budget.1 ∧
      GasSpent s s' = path5Budget.2 ∧
      PreservesWideBuf s s' ∧
      PreservesScratchPrefix 0x08 s s' ∧
      PreservesActiveWords s s' ∧
      PreservesWorld s s' ∧
      ReturnsWord (Model.path5 p8 base.toNat e.toNat h0.toNat p.toNat src) rest s' := by
  rcases hEntry with ⟨hcode, hpc, hJ, _⟩
  set env := s.executionEnv
  set aw := s.activeWords.toNat
  have haddNat : ∀ (k : Nat), k ≤ 0x48 → (p + UInt256.ofNat k).toNat = p.toNat + k := by
    intro k hk
    have hpEq : p.toBitVec.toNat = p.toNat := rfl
    change (p.toBitVec + BitVec.ofNat 256 k).toNat = p.toNat + k
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hpEq,
      Nat.mod_eq_of_lt (by omega : k < 2 ^ 256),
      Nat.mod_eq_of_lt (by omega : p.toNat + k < 2 ^ 256)]
  -- Step 1: Opaque round-by-round Merkle state & hash abstractions
  set b0 := UInt256.byteAt (UInt256.land e ⟨1⟩) offsetMask
  have hb0Range : 0x28 ≤ b0.toNat ∧ b0.toNat ≤ 0x3a := by
    rcases (byteAt_0x283a_cases e).1 with h | h <;> rw [show b0 = _ from h] <;> decide
  set shr1 := UInt256.shiftRight e ⟨1⟩
  set adrs1 := UInt256.lor (UInt256.lor base shr1) ⟨0x100000000⟩
  set b1 := UInt256.byteAt (UInt256.land shr1 ⟨1⟩) offsetMask
  have hb1Range : 0x28 ≤ b1.toNat ∧ b1.toNat ≤ 0x3a := by
    rcases (byteAt_0x283a_cases shr1).1 with h | h <;> rw [show b1 = _ from h] <;> decide
  obtain ⟨h1, mem1c, hmem1c, hh1def, hh1Val, hp8_1, hpres1⟩ :=
    merkle_step_ex s.memory env.calldata p8 src e h0 adrs1 p.toNat hp8
      (fun i hi => hsrc i (by omega))
  set shr2 := UInt256.shiftRight e ⟨2⟩
  set adrs2 := UInt256.lor (UInt256.lor base shr2) ⟨0x200000000⟩
  set b2 := UInt256.byteAt (UInt256.land shr2 ⟨1⟩) offsetMask
  have hb2Range : 0x28 ≤ b2.toNat ∧ b2.toNat ≤ 0x3a := by
    rcases (byteAt_0x283a_cases shr2).1 with h | h <;> rw [show b2 = _ from h] <;> decide
  obtain ⟨h2, mem2c, hmem2c, hh2def, hh2Val, hp8_2, hpres2⟩ :=
    merkle_step_ex mem1c env.calldata p8 src shr1 h1 adrs2 (p.toNat + 18) hp8_1
      (fun i hi => by rw [Nat.add_assoc]; exact hsrc (18 + i) (by omega))
  set shr3 := UInt256.shiftRight e ⟨3⟩
  set adrs3 := UInt256.lor (UInt256.lor base shr3) ⟨0x300000000⟩
  set b3 := UInt256.byteAt (UInt256.land shr3 ⟨1⟩) offsetMask
  have hb3Range : 0x28 ≤ b3.toNat ∧ b3.toNat ≤ 0x3a := by
    rcases (byteAt_0x283a_cases shr3).1 with h | h <;> rw [show b3 = _ from h] <;> decide
  obtain ⟨h3, mem3c, hmem3c, hh3def, hh3Val, hp8_3, hpres3⟩ :=
    merkle_step_ex mem2c env.calldata p8 src shr2 h2 adrs3 (p.toNat + 36) hp8_2
      (fun i hi => by rw [Nat.add_assoc]; exact hsrc (36 + i) (by omega))
  set shr4 := UInt256.shiftRight e ⟨4⟩
  set adrs4 := UInt256.lor (UInt256.lor base shr4) ⟨0x400000000⟩
  set b4 := UInt256.byteAt (UInt256.land shr4 ⟨1⟩) offsetMask
  have hb4Range : 0x28 ≤ b4.toNat ∧ b4.toNat ≤ 0x3a := by
    rcases (byteAt_0x283a_cases shr4).1 with h | h <;> rw [show b4 = _ from h] <;> decide
  obtain ⟨h4, mem4c, hmem4c, hh4def, hh4Val, hp8_4, hpres4⟩ :=
    merkle_step_ex mem3c env.calldata p8 src shr3 h3 adrs4 (p.toNat + 54) hp8_3
      (fun i hi => by rw [Nat.add_assoc]; exact hsrc (54 + i) (by omega))
  set shr5 := UInt256.shiftRight e ⟨5⟩
  set adrs5 := UInt256.lor (UInt256.lor shr5 base) ⟨0x500000000⟩
  obtain ⟨h5, mem5c, hmem5c, hh5def, hh5Val, _, hpres5⟩ :=
    merkle_step_ex mem4c env.calldata p8 src shr4 h4 adrs5 (p.toNat + 72) hp8_4
      (fun i hi => by rw [Nat.add_assoc]; exact hsrc (72 + i) (by omega))
  -- Step 2: Compose the 5 rounds of symbolic execution
  set st0 : SymState := { stack := s.stack, mem := s.memory, aw := aw, pc := 0x228e, gas := 0 }
  set st1 : SymState := {
    stack := b0 :: p :: ⟨0x12⟩ :: p :: ⟨0x12⟩ :: e :: base :: ⟨0x500000000⟩ :: retPc :: rest
    mem := h0.toByteArray.write 0 s.memory b0.toNat 32, aw := aw, pc := 0x22c5, gas := 46 }
  set st2 : SymState := {
    stack := h1 :: b1 :: ⟨0x12⟩ :: p :: ⟨0x12⟩ :: e :: base :: ⟨0x500000000⟩ :: retPc :: rest
    mem := mem1c, aw := aw, pc := 0x2303, gas := 156 }
  set st3 : SymState := {
    stack := b1 :: (p + ⟨0x12⟩) :: ⟨0x12⟩ :: p :: ⟨0x12⟩ :: e :: base :: ⟨0x500000000⟩ :: retPc :: rest
    mem := h1.toByteArray.write 0 mem1c b1.toNat 32, aw := aw, pc := 0x2309, gas := 174 }
  set st4 : SymState := {
    stack := h2 :: b2 :: ⟨0x12⟩ :: p :: ⟨0x12⟩ :: e :: base :: ⟨0x500000000⟩ :: retPc :: rest
    mem := mem2c, aw := aw, pc := 0x2348, gas := 284 }
  set st5 : SymState := {
    stack := b2 :: (p + ⟨0x24⟩) :: ⟨0x12⟩ :: p :: ⟨0x12⟩ :: e :: base :: ⟨0x500000000⟩ :: retPc :: rest
    mem := h2.toByteArray.write 0 mem2c b2.toNat 32, aw := aw, pc := 0x234f, gas := 302 }
  set st6 : SymState := {
    stack := h3 :: b3 :: ⟨0x12⟩ :: p :: ⟨0x12⟩ :: e :: base :: ⟨0x500000000⟩ :: retPc :: rest
    mem := mem3c, aw := aw, pc := 0x238e, gas := 412 }
  set st7 : SymState := {
    stack := b3 :: (p + ⟨0x36⟩) :: ⟨0x12⟩ :: p :: ⟨0x12⟩ :: e :: base :: ⟨0x500000000⟩ :: retPc :: rest
    mem := h3.toByteArray.write 0 mem3c b3.toNat 32, aw := aw, pc := 0x2395, gas := 430 }
  set st8 : SymState := {
    stack := h4 :: p :: ⟨0x48⟩ :: b4 :: ⟨0x12⟩ :: e :: base :: ⟨0x500000000⟩ :: retPc :: rest
    mem := mem4c, aw := aw, pc := 0x23d6, gas := 543 }
  set st9 : SymState := {
    stack := retPc :: h5 :: rest, mem := mem5c, aw := aw, pc := 0x23eb, gas := 641 }
  have hProl : execSymOps env st0 path5Prologue = some st1 :=
    execSymOps_prologue env st0 h0 e p base retPc rest hStack hStackLen hAw
  have hadd18 : (p + ⟨0x12⟩).toNat = p.toNat + 18 := haddNat 0x12 (by decide)
  have hadd36 : (p + ⟨0x24⟩).toNat = p.toNat + 36 := haddNat 0x24 (by decide)
  have hadd54 : (p + ⟨0x36⟩).toNat = p.toNat + 54 := haddNat 0x36 (by decide)
  have hadd72 : (p + ⟨0x48⟩).toNat = p.toNat + 72 := haddNat 0x48 (by decide)
  have hR1 : execSymOps env st1 merkleRound = some st2 := by
    have h := execSymOps_merkleRound env st1 b0 p p ⟨0x12⟩ e base (⟨0x500000000⟩ :: retPc :: rest)
      rfl (by simp [st1]; omega) (by omega) (by dsimp [st1]; omega) (by dsimp [st1]; omega) (by dsimp [st1]; omega)
    rw [h]; apply congrArg some; dsimp only [st1, st2]
    exact congrArg₂ (fun s m => SymState.mk s m aw 0x2303 156) (by rw [hh1def]) hmem1c.symm
  have hM1 : execSymOps env st2 path5Mid1 = some st3 :=
    execSymOps_mid1 env st2 h1 b1 ⟨0x12⟩ p e base (⟨0x500000000⟩ :: retPc :: rest)
      rfl (by simp; omega) hb1Range.2 hAw
  have hR2 : execSymOps env st3 (merkleRoundN ⟨0x2⟩ ⟨0x200000000⟩) = some st4 := by
    have h := execSymOps_merkleRoundN env st3 ⟨0x2⟩ ⟨0x200000000⟩ b1 (p + ⟨0x12⟩) p ⟨0x12⟩ e base
      (⟨0x500000000⟩ :: retPc :: rest) rfl (by simp; omega) (by omega) (by dsimp [st3]; omega) hAw
    rw [h]; apply congrArg some; dsimp only [st3, st4]
    exact congrArg₂ (fun s m => SymState.mk s m aw 0x2348 284)
      (by rw [hh2def, hadd18]) (by rw [hmem2c, hadd18])
  have hM2 : execSymOps env st4 (path5MidN ⟨0x24⟩) = some st5 :=
    execSymOps_midN env st4 ⟨0x24⟩ h2 b2 ⟨0x12⟩ p e base (⟨0x500000000⟩ :: retPc :: rest)
      rfl (by simp; omega) hb2Range.2 hAw
  have hR3 : execSymOps env st5 (merkleRoundN ⟨0x3⟩ ⟨0x300000000⟩) = some st6 := by
    have h := execSymOps_merkleRoundN env st5 ⟨0x3⟩ ⟨0x300000000⟩ b2 (p + ⟨0x24⟩) p ⟨0x12⟩ e base
      (⟨0x500000000⟩ :: retPc :: rest) rfl (by simp; omega) (by omega) (by dsimp [st5]; omega) hAw
    rw [h]; apply congrArg some; dsimp only [st5, st6]
    exact congrArg₂ (fun s m => SymState.mk s m aw 0x238e 412)
      (by rw [hh3def, hadd36]) (by rw [hmem3c, hadd36])
  have hM3 : execSymOps env st6 (path5MidN ⟨0x36⟩) = some st7 :=
    execSymOps_midN env st6 ⟨0x36⟩ h3 b3 ⟨0x12⟩ p e base (⟨0x500000000⟩ :: retPc :: rest)
      rfl (by simp; omega) hb3Range.2 hAw
  have hR4 : execSymOps env st7 path5Round4 = some st8 := by
    have h := execSymOps_round4 env st7 b3 (p + ⟨0x36⟩) p ⟨0x12⟩ e base
      (⟨0x500000000⟩ :: retPc :: rest) rfl (by simp; omega) (by omega) (by dsimp [st7]; omega) hAw
    rw [h]; apply congrArg some; dsimp only [st7, st8]
    exact congrArg₂ (fun s m => SymState.mk s m aw 0x23d6 543)
      (by rw [hh4def, hadd54]) (by rw [hmem4c, hadd54])
  have hR5 : execSymOps env st8 path5Round5 = some st9 := by
    have h := execSymOps_round5 env st8 h4 p b4 e base retPc rest rfl hStackLen hb4Range.2
      (by dsimp [st8]; omega) hAw
    rw [h]; apply congrArg some; dsimp only [st8, st9]
    exact congrArg₂ (fun s m => SymState.mk s m aw 0x23eb 641)
      (by rw [hh5def, hadd72]) (by rw [hmem5c, hadd72])
  have hExecAll : execSymOps env st0 (bbPath5A ++ bbPath5B) = some st9 := by
    rw [path5_ops_split,
      execSymOps_append, execSymOps_append, execSymOps_append, execSymOps_append,
      execSymOps_append, execSymOps_append, execSymOps_append, execSymOps_append,
      hProl, Option.bind_some, hR1, Option.bind_some, hM1, Option.bind_some,
      hR2, Option.bind_some, hM2, Option.bind_some, hR3, Option.bind_some,
      hM3, Option.bind_some, hR4, Option.bind_some, hR5]
  -- Step 3: Lift to XReaches and execute final JUMP at 0x23eb
  have hpcNat : s.pc.toNat = 0x228e := by rw [hpc]; decide
  have hcode' : checkCode s.executionEnv.code s.pc.toNat (bbPath5A ++ bbPath5B) = true := by
    rw [hcode, hpcNat]; exact checkCode_path5_all
  have hrun' : execSymOps s.executionEnv
      { stack := s.stack, mem := s.memory, aw := s.activeWords.toNat, pc := s.pc.toNat, gas := 0 }
      (bbPath5A ++ bbPath5B) = some st9 := by
    simpa [st0, env, aw, hpcNat] using hExecAll
  have hRBlock := XReaches_of_execSymOps (validJumps := Bridge.Statement.deployedValidJumps) (fuel := 1)
    hcode' hrun' (by dsimp [st9]; unfold path5Budget at hGas; omega) (by dsimp [st9]; decide)
    (by dsimp [st9, aw]; exact s.activeWords.toBitVec.isLt)
  set sMid : EVM.State :=
    { s with
      stack := st9.stack
      memory := st9.mem
      activeWords := UInt256.ofNat st9.aw
      pc := UInt256.ofNat st9.pc
      gasAvailable := s.gasAvailable - UInt256.ofNat st9.gas
      execLength := s.execLength + (bbPath5A ++ bbPath5B).length }
  have hGasMid : 8 ≤ sMid.gasAvailable.toNat := by
    have hgEq : s.gasAvailable.toBitVec.toNat = s.gasAvailable.toNat := rfl
    have hle : (UInt256.ofNat 641).toBitVec ≤ s.gasAvailable.toBitVec := by
      rw [BitVec.le_def]
      show (BitVec.ofNat 256 641).toNat ≤ s.gasAvailable.toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
      unfold path5Budget at hGas; omega
    show (s.gasAvailable.toBitVec - (UInt256.ofNat 641).toBitVec).toNat ≥ 8
    rw [BitVec.toNat_sub_of_le hle, hgEq]
    have h641 : (UInt256.ofNat 641).toBitVec.toNat = 641 := by decide
    rw [h641]; unfold path5Budget at hGas; omega
  have hDecJump : decodeAt sMid = (.JUMP, none) := by
    unfold decodeAt; dsimp only [sMid, st9]; rw [hcode]
    have hpc2 : UInt256.ofNat 0x23eb = (⟨0x23eb⟩ : UInt256) := rfl
    rw [hpc2, decode_path5_jump]; rfl
  have hJump := XReaches.of_stepAt (xStepAt_JUMP (validJumps := Bridge.Statement.deployedValidJumps)
    (fuel := 0) hDecJump (dest := retPc) (rest := h5 :: rest) rfl hJ (by simp; omega) hGasMid)
  set sEnd : EVM.State := { stepPre 8 sMid with stack := h5 :: rest, pc := retPc }
  have hReach : XReaches Bridge.Statement.deployedValidJumps 138 s 1 sEnd := by
    have h1 := XReaches.trans hRBlock hJump
    rwa [path5_ops_len] at h1
  -- Step 4: Functional equivalence h5 = Model.path5 and memory framing
  have hshr1 : shr1.toNat = e.toNat / 2 := shiftRight_toNat e 1 (by decide)
  have hshr2 : shr2.toNat = e.toNat / 2 / 2 := by
    change (UInt256.shiftRight e (UInt256.ofNat 2)).toNat = _
    rw [shiftRight_toNat e 2 (by decide), Nat.div_div_eq_div_mul]; rfl
  have hshr3 : shr3.toNat = e.toNat / 2 / 2 / 2 := by
    change (UInt256.shiftRight e (UInt256.ofNat 3)).toNat = _
    rw [shiftRight_toNat e 3 (by decide), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
  have hshr4 : shr4.toNat = e.toNat / 2 / 2 / 2 / 2 := by
    change (UInt256.shiftRight e (UInt256.ofNat 4)).toNat = _
    rw [shiftRight_toNat e 4 (by decide), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
  have hshr5 : shr5.toNat = e.toNat / 2 / 2 / 2 / 2 / 2 := by
    change (UInt256.shiftRight e (UInt256.ofNat 5)).toNat = _
    rw [shiftRight_toNat e 5 (by decide), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]; rfl
  have hadrs1 : adrs1.toNat = pathAdrsWord base.toNat 1 (e.toNat / 2) := by
    change (UInt256.lor (UInt256.lor base shr1) (UInt256.ofNat (1 * 2 ^ 32))).toNat = _
    rw [lor_adrs_toNat base shr1 1 (by decide), hshr1]
  have hadrs2 : adrs2.toNat = pathAdrsWord base.toNat 2 (e.toNat / 2 / 2) := by
    change (UInt256.lor (UInt256.lor base shr2) (UInt256.ofNat (2 * 2 ^ 32))).toNat = _
    rw [lor_adrs_toNat base shr2 2 (by decide), hshr2]
  have hadrs3 : adrs3.toNat = pathAdrsWord base.toNat 3 (e.toNat / 2 / 2 / 2) := by
    change (UInt256.lor (UInt256.lor base shr3) (UInt256.ofNat (3 * 2 ^ 32))).toNat = _
    rw [lor_adrs_toNat base shr3 3 (by decide), hshr3]
  have hadrs4 : adrs4.toNat = pathAdrsWord base.toNat 4 (e.toNat / 2 / 2 / 2 / 2) := by
    change (UInt256.lor (UInt256.lor base shr4) (UInt256.ofNat (4 * 2 ^ 32))).toNat = _
    rw [lor_adrs_toNat base shr4 4 (by decide), hshr4]
  have hadrs5 : adrs5.toNat = pathAdrsWord base.toNat 5 (e.toNat / 2 / 2 / 2 / 2 / 2) := by
    rw [lor_adrs5_toNat base shr5, hshr5]
  have h5Eq : h5.toNat = Model.path5 p8 base.toNat e.toNat h0.toNat p.toNat src := by
    unfold Model.path5
    simp only [sibList, iterMerkleWord, Nat.add_zero]
    rw [hh5Val, hadrs5, hshr4, hh4Val, hadrs4, hshr3, hh3Val, hadrs3, hshr2,
      hh2Val, hadrs2, hshr1, hh1Val, hadrs1]
  have h5Word : h5 = ⟨Model.path5 p8 base.toNat e.toNat h0.toNat p.toNat src⟩ := by
    apply UInt256.ext; apply BitVec.eq_of_toNat_eq
    rw [← h5Eq]
    show h5.toNat = (BitVec.ofNat 256 h5.toNat).toNat
    have h5Lt : h5.toNat < 2 ^ 256 := h5.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h5Lt]
  have hMemPres : ∀ i, i < 8 ∨ 0x5a ≤ i → mem5c.data.getD i 0 = s.memory.data.getD i 0 := by
    intro i hi
    rw [hpres5 i hi, hpres4 i hi, hpres3 i hi, hpres2 i hi, hpres1 i hi]
  have hGasSpent : GasSpent s sEnd = path5Budget.2 := by
    unfold GasSpent path5Budget
    have hgEq : s.gasAvailable.toBitVec.toNat = s.gasAvailable.toNat := rfl
    have hsub : sEnd.gasAvailable = s.gasAvailable - UInt256.ofNat 649 := by
      simp only [sEnd, stepPre, sMid, st9]
      apply UInt256.ext
      change (s.gasAvailable.toBitVec - BitVec.ofNat 256 641) - BitVec.ofNat 256 8 =
        s.gasAvailable.toBitVec - BitVec.ofNat 256 649
      rw [BitVec.sub_sub, ← BitVec.ofNat_add]
    rw [hsub]
    have hle : (UInt256.ofNat 649).toBitVec ≤ s.gasAvailable.toBitVec := by
      rw [BitVec.le_def]
      show (BitVec.ofNat 256 649).toNat ≤ s.gasAvailable.toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
      unfold path5Budget at hGas; exact hGas
    show s.gasAvailable.toNat - (s.gasAvailable.toBitVec - (UInt256.ofNat 649).toBitVec).toNat = 649
    rw [BitVec.toNat_sub_of_le hle, hgEq]
    have h649 : (UInt256.ofNat 649).toBitVec.toNat = 649 := by decide
    rw [h649]; unfold path5Budget at hGas; omega
  have hAwPres : PreservesActiveWords s sEnd := by
    unfold PreservesActiveWords
    simp only [sEnd, stepPre, sMid, st9, aw]
    apply UInt256.ext; apply BitVec.eq_of_toNat_eq
    change (BitVec.ofNat 256 s.activeWords.toNat).toNat = s.activeWords.toNat
    have hawLt : s.activeWords.toNat < 2 ^ 256 := s.activeWords.toBitVec.isLt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hawLt]
  refine ⟨138, 1, sEnd, hReach, rfl, by decide, hGasSpent, ?_, ?_, hAwPres, ⟨rfl, rfl, rfl⟩, ?_⟩
  · intro off n hoff hend
    exact readWithPadding_eq_of_getD mem5c s.memory off n
      (by unfold wideBufEnd at hend; omega)
      (fun i _ => hMemPres (off + i) (Or.inr (by unfold wideBufStart at hoff; omega)))
  · exact readWithPadding_eq_of_getD mem5c s.memory 0 8 (by decide)
      (fun i hi => by simpa using hMemPres i (Or.inl hi))
  · unfold ReturnsWord; simp [sEnd, h5Word]

end Bridge.Subroutines.XReachesPath5
