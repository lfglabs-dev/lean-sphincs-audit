import Bridge.Subroutines.SymBBMemHelpers

namespace Bridge.Subroutines.SymBBStepLemmas

open EvmYul Bridge.Subroutines.SymBB Bridge.Subroutines.SymBBMemHelpers

@[simp] theorem execSymOps_cons (env : ExecutionEnv .EVM) (st : SymState) (op : SymOp) (ops : List SymOp) :
    execSymOps env st (op :: ops) = (SymOp.step env st op).bind (fun st' => execSymOps env st' ops) := by
  simp only [execSymOps]
  cases SymOp.step env st op <;> rfl

theorem swapStack_1 (a b : UInt256) (rest : List UInt256) :
    swapStack 1 (a :: b :: rest) = some (b :: a :: rest) := by
  simp [swapStack]

theorem swapStack_2 (a b c : UInt256) (rest : List UInt256) :
    swapStack 2 (a :: b :: c :: rest) = some (c :: b :: a :: rest) := by
  simp [swapStack, List.set]

theorem swapStack_4 (a b c d e : UInt256) (rest : List UInt256) :
    swapStack 4 (a :: b :: c :: d :: e :: rest) = some (e :: b :: c :: d :: a :: rest) := by
  simp [swapStack, List.set]

theorem swapStack_5 (a b c d e f : UInt256) (rest : List UInt256) :
    swapStack 5 (a :: b :: c :: d :: e :: f :: rest) =
      some (f :: b :: c :: d :: e :: a :: rest) := by
  simp [swapStack, List.set]

theorem swapStack_6 (a b c d e f g : UInt256) (rest : List UInt256) :
    swapStack 6 (a :: b :: c :: d :: e :: f :: g :: rest) =
      some (g :: b :: c :: d :: e :: f :: a :: rest) := by
  simp [swapStack, List.set]

theorem step_mstore_noexp (env : ExecutionEnv .EVM) (st : SymState)
    (off val : UInt256) (rest : List UInt256)
    (hlen : (off :: val :: rest).length ≤ 1024)
    (hfit : off.toNat + 32 ≤ st.aw * 32) :
    SymOp.step env { st with stack := off :: val :: rest } .mstore =
      some { st with
        stack := rest
        mem := val.toByteArray.write 0 st.mem off.toNat 32
        aw := st.aw
        pc := st.pc + 1
        gas := st.gas + 3 } := by
  have hM : MachineState.M st.aw off.toNat 32 = st.aw :=
    machineState_M_eq_self st.aw off.toNat 32 (Or.inr hfit)
  simp only [SymOp.step, hlen, ite_true, hM, memExpGas_self]

theorem step_calldatacopy_noexp (env : ExecutionEnv .EVM) (st : SymState)
    (dst src sz : UInt256) (rest : List UInt256)
    (hlen : (dst :: src :: sz :: rest).length ≤ 1024)
    (_hsz : sz.toNat > 0)
    (hfit : dst.toNat + sz.toNat ≤ st.aw * 32) :
    SymOp.step env { st with stack := dst :: src :: sz :: rest } .calldatacopy =
      some { st with
        stack := rest
        mem := env.calldata.write src.toNat st.mem dst.toNat sz.toNat
        aw := st.aw
        pc := st.pc + 1
        gas := st.gas + (3 + 3 * ((sz.toNat + 31) / 32)) } := by
  have hM : MachineState.M st.aw dst.toNat sz.toNat = st.aw :=
    machineState_M_eq_self st.aw dst.toNat sz.toNat (Or.inr hfit)
  simp only [SymOp.step, hlen, ite_true]
  rw [hM, memExpGas_self]
  rfl

theorem step_keccak256_noexp (env : ExecutionEnv .EVM) (st : SymState)
    (off sz : UInt256) (rest : List UInt256)
    (hlen : (off :: sz :: rest).length ≤ 1024)
    (_hsz : sz.toNat > 0)
    (hfit : off.toNat + sz.toNat ≤ st.aw * 32) :
    SymOp.step env { st with stack := off :: sz :: rest } .keccak256 =
      some { st with
        stack :=
          UInt256.ofNat (fromByteArrayBigEndian
            (EvmYul.SpongeHash.Keccak256.keccak256 (st.mem.readWithPadding off.toNat sz.toNat))) :: rest
        aw := st.aw
        pc := st.pc + 1
        gas := st.gas + (30 + 6 * ((sz.toNat + 31) / 32)) } := by
  have hM : MachineState.M st.aw off.toNat sz.toNat = st.aw :=
    machineState_M_eq_self st.aw off.toNat sz.toNat (Or.inr hfit)
  simp only [SymOp.step, hlen, ite_true]
  rw [hM, memExpGas_self]
  rfl

end Bridge.Subroutines.SymBBStepLemmas

