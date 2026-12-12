import Bridge.Statement
import Bridge.Subroutines.XReachesDispatcherGlue
import Bridge.Subroutines.XReachesVerify

namespace Bridge.Theorem

open EvmYul EvmYul.EVM EvmYul.EVM.Proof
open Bridge.Statement

/-- Unconditional end-to-end correctness of the deployed `LeanSphincs.sol` bytecode
    (`artifacts/LeanSphincs.deployed.hex`, `solc 0.8.33`, Cancun) against the literal
    upstream `ethereum/lean-sphincs` Lean specification `leanSphincs.Spec.verify`.

    Zero `Hyp_*` arguments, zero `sorry`, axioms ⊆ `{propext, Classical.choice, Quot.sound}`. -/
theorem leanSphincs_deployed_bytecode_correct_unconditional :
    ∀ (s0 : EVM.State),
      s0.executionEnv.code = Bridge.Artifact.deployedBytecode →
      s0.pc = ⟨0⟩ →
      s0.stack = [] →
      s0.activeWords = ⟨0⟩ →
      s0.memory = ByteArray.empty →
      s0.executionEnv.calldata.size < 2 ^ 63 →
      cancunGasCeiling ≤ s0.gasAvailable.toNat →
      match s0.executionEnv.weiValue == ⟨0⟩, decodeVerifyCalldata s0.executionEnv.calldata with
      | true, some d =>
          ∃ (fuel : Nat) (sEnd : EVM.State),
            EVM.X fuel deployedValidJumps s0 =
              .ok (.success sEnd (abiEncodeBool (expectedVerdict d))) ∧
            sEnd.accountMap = s0.accountMap ∧
            sEnd.substate.logSeries = s0.substate.logSeries ∧
            s0.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeiling ∧
            (expectedVerdict d = true →
              s0.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeilingValid)
      | _, _ =>
          ∃ (fuel : Nat) (g : UInt256),
            EVM.X fuel deployedValidJumps s0 = .ok (.revert g ByteArray.empty) ∧
            s0.gasAvailable.toNat - g.toNat ≤ cancunGasCeiling :=
  by
    intro initial code pc stack active memory size gas
    have result := leanSphincs_deployed_bytecode_correct
      Bridge.Subroutines.XReachesDispatcherGlue.hyp_dispatcher
      Bridge.Subroutines.XReachesVerify.verifier_correct
      initial code pc stack active memory size gas
    cases value : (initial.executionEnv.weiValue == ⟨0⟩) <;>
      cases decoded : decodeVerifyCalldata initial.executionEnv.calldata <;>
      simp only [value, decoded] at result ⊢
    all_goals
      obtain ⟨fuel, final, execution, rest⟩ := result
      exact ⟨fuel, final, execution, by tauto⟩

#print axioms leanSphincs_deployed_bytecode_correct_unconditional

end Bridge.Theorem
