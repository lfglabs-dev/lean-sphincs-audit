import Bridge.Statement
import Bridge.SpecBridge.DenoteVerifyModel
import Bridge.Subroutines.XReachesDispatcherGlue
import Bridge.Subroutines.SubroutineHypBridge
import Bridge.Subroutines.XReachesVerify

/-!
# Unconditional Deployed-Bytecode Correctness (`Bridge.Theorem`)

All seven hypotheses (`Hyp_dispatcher`, `Hyp_fors`, `Hyp_path`, `Hyp_wots`,
`Hyp_handler`, `Hyp_subroutines`, `Hyp_gas`) are discharged with `0 sorry` and
standard Lean kernel axioms `{propext, Classical.choice, Quot.sound}` only:

- `Bridge.Subroutines.XReachesDispatcherGlue.hyp_dispatcher`
- `Bridge.Subroutines.SubroutineHypBridge.hyp_{fors,path,wots}`
- `Bridge.SpecBridge.DenoteVerifyModel.hyp_handler`
- `Bridge.Subroutines.XReachesVerify.hyp_subroutines`
- `Bridge.Subroutines.XReachesVerify.hyp_gas`

`leanSphincs_deployed_bytecode_correct_unconditional` proves
`Bridge.Statement.leanSphincs_deployed_bytecode_correct` unconditionally with
both Cancun gas bounds:
- `≤ cancunGasCeiling = 102,500` over ALL inputs (valid & invalid)
- `expectedVerdict d = true → ≤ cancunGasCeilingValid = 84,000` over ALL valid signatures.
-/

namespace Bridge.Theorem

open EvmYul EvmYul.EVM EvmYul.EVM.Proof
open Bridge.Statement

theorem leanSphincs_deployed_bytecode_correct_of_subroutines
    (hSub : Hyp_subroutines) (hGas : Hyp_gas) :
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
  leanSphincs_deployed_bytecode_correct
    Bridge.Subroutines.XReachesDispatcherGlue.hyp_dispatcher
    Bridge.Subroutines.SubroutineHypBridge.hyp_fors
    Bridge.Subroutines.SubroutineHypBridge.hyp_path
    Bridge.Subroutines.SubroutineHypBridge.hyp_wots
    Bridge.SpecBridge.DenoteVerifyModel.hyp_handler
    hSub hGas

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
  leanSphincs_deployed_bytecode_correct_of_subroutines
    Bridge.Subroutines.XReachesVerify.hyp_subroutines
    Bridge.Subroutines.XReachesVerify.hyp_gas

#print axioms leanSphincs_deployed_bytecode_correct_unconditional

end Bridge.Theorem
