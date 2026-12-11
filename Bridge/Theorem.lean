import Bridge.Statement
import Bridge.SpecBridge.DenoteVerifyModel
import Bridge.Subroutines.XReachesDispatcherGlue
import Bridge.Subroutines.SubroutineHypBridge

/-!
# Deployed-bytecode correctness from the five discharged hypotheses

`DenoteVerifyModel.hyp_handler`, `XReachesDispatcherGlue.hyp_dispatcher` and
`SubroutineHypBridge.hyp_{fors,path,wots}` are already proved. The two
obligations still open are `XReachesVerify` (`Hyp_subroutines`) and
`XReachesGas` (`Hyp_gas`). Instantiating
`leanSphincs_deployed_bytecode_correct` with the five leaves leaves exactly
those two arguments:

```
theorem leanSphincs_deployed_bytecode_correct_unconditional :=
  leanSphincs_deployed_bytecode_correct_of_subroutines hyp_subroutines hyp_gas
```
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
            s0.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeiling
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

#print axioms leanSphincs_deployed_bytecode_correct_of_subroutines

end Bridge.Theorem
