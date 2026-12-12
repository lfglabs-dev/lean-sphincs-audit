import Lean
import Bridge.Keccak.Equivalence
import Bridge.Frames.BitVecArithmetic
import Bridge.Frames.ScratchWindow
import Bridge.Model.ImportedLeanSphincs
import Bridge.SpecBridge.DenoteMemoryLemmas
import Bridge.SpecBridge.DenoteStepLemmas
import Bridge.SpecBridge.DenoteChainEquiv
import Bridge.SpecBridge.DenoteChainFull
import Bridge.SpecBridge.DenotePathEquiv
import Bridge.SpecBridge.DenotePathFull
import Bridge.SpecBridge.DenotePathLoop
import Bridge.SpecBridge.DenoteChainModel
import Bridge.SpecBridge.DenotePathModel
import Bridge.SpecBridge.DenoteForsModel
import Bridge.SpecBridge.DenoteWotsEquiv
import Bridge.SpecBridge.DenoteWotsModel
import Bridge.SpecBridge.DenoteVerifyEquiv
import Bridge.SpecBridge.DenoteVerifyModel
import Bridge.Subroutines.SubroutineHypBridge
import Bridge.Subroutines.BytecodeJumpdestCert
import Bridge.Subroutines.PureBytecodeFrame
import Bridge.Subroutines.PureExecutionFrame
import Bridge.Subroutines.AbiDispatcher
import Bridge.Subroutines.XReachesDispatcher
import Bridge.Statement
import Bridge.Theorem

/-!
# Kernel & Axiom Audit (`Bridge.AxiomsCheck`)

Enforces:
1. `Lean.debug.skipKernelTC = false` in this audit module.
2. The listed declarations' transitive axiom dependencies are a subset of
   `{propext, Classical.choice, Quot.sound}` (`0 sorryAx`, `0 Lean.ofReduceBool`,
   `0 Lean.trustCompiler`, `0` custom axioms).
-/

namespace Bridge.AxiomsCheck

open Lean

/-- Allowed standard Lean 4 kernel axioms only. -/
def allowedAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

/-- Fail elaboration if `declName` depends on any axiom outside `allowedAxioms`. -/
def assertCleanAxioms (declName : Name) : CoreM Unit := do
  let axioms ← collectAxioms declName
  for ax in axioms do
    unless allowedAxioms.contains ax do
      throwError s!"[AxiomsCheck] Forbidden axiom `{ax}` used by `{declName}`!"

#eval show CoreM Unit from do
  if Lean.debug.skipKernelTC.get (← getOptions) then
    throwError "[AxiomsCheck] Kernel type checking is disabled"
  assertCleanAxioms ``Bridge.Keccak.keccakF1600_eq
  assertCleanAxioms ``Bridge.Keccak.keccak256List_eq
  assertCleanAxioms ``Bridge.Keccak.pureKeccak256_eq_leanSphincs
  assertCleanAxioms ``Bridge.Keccak.ffi_KEC_eq_leanSphincs
  assertCleanAxioms ``Bridge.Frames.BitVecArithmetic.offsetSelect_eq
  assertCleanAxioms ``Bridge.Frames.BitVecArithmetic.offsetSelect_complement_eq
  assertCleanAxioms ``Bridge.Frames.BitVecArithmetic.offsetSelect_pair
  assertCleanAxioms ``Bridge.Frames.BitVecArithmetic.nibbleSum_le
  assertCleanAxioms ``Bridge.Frames.BitVecArithmetic.isCanonical18_iff_shl_eq
  assertCleanAxioms ``Bridge.Frames.BitVecArithmetic.isCanonical22_iff_shl_eq
  assertCleanAxioms ``Bridge.Frames.ScratchWindow.scratch_disjoint_wideBuf
  assertCleanAxioms ``Bridge.Frames.ScratchWindow.mstore_scratch_preserves_wideBuf
  assertCleanAxioms ``Bridge.Frames.ScratchWindow.mstore_wideBuf_preserves_scratch
  assertCleanAxioms ``Bridge.Frames.ScratchWindow.mstore_preserves_P
  assertCleanAxioms ``Bridge.Model.model_covered
  assertCleanAxioms ``Bridge.Model.import_covered
  assertCleanAxioms ``Bridge.SpecBridge.bridgeOracle_keccakMemorySlice_eq_spec
  assertCleanAxioms ``Bridge.SpecBridge.slice_writeWord_disjoint
  assertCleanAxioms ``Bridge.SpecBridge.slice_copyFrom_disjoint
  assertCleanAxioms ``Bridge.SpecBridge.execStmtList_append
  assertCleanAxioms ``Bridge.SpecBridge.execStmt_internalCallAssign_returned
  assertCleanAxioms ``Bridge.SpecBridge.model_has_internal_helpers
  assertCleanAxioms ``Bridge.SpecBridge.DenoteChainEquiv.bridgeOracle_keccak_of_coherent
  assertCleanAxioms ``Bridge.SpecBridge.DenoteChainEquiv.exec_chainStepStmts
  assertCleanAxioms ``Bridge.SpecBridge.DenoteChainFull.topBytes_toNat_digestBytes
  assertCleanAxioms ``Bridge.SpecBridge.DenoteChainFull.topBytes_chainStepWord_eq_evalTh
  assertCleanAxioms ``Bridge.SpecBridge.DenoteChainFull.chainStep_slice58_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenoteChainFull.evalChain_eq_iter
  assertCleanAxioms ``Bridge.SpecBridge.DenoteChainFull.exec_chainLoopStmts
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathEquiv.eval_offsetSel
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathEquiv.exec_merkleStepStmts
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathFull.merkleStep_world_preserves_P0_8
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathFull.merkleStep_world_preserves_wideBuf
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathFull.merkleStep_slice76_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathLoop.topBytes_merkleStepWord_eq_evalTh
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathLoop.evalClimb_eq_iter
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathLoop.eval_keccak76_after_merkleStep
  assertCleanAxioms ``Bridge.SpecBridge.DenoteChainModel.importedChainBody_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenoteChainModel.exec_exactChainBody
  assertCleanAxioms ``Bridge.SpecBridge.DenoteChainModel.exec_exactChainBody_eq_evalChain
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathModel.importedPath5Body_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathModel.importedPath18Body_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenotePathModel.exec_merklePathBody
  assertCleanAxioms ``Bridge.SpecBridge.DenoteForsModel.importedForsBody_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenoteForsModel.exec_exactForsBody
  assertCleanAxioms ``Bridge.SpecBridge.DenoteWotsEquiv.evalDigits_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenoteWotsEquiv.swarNibbleSum36_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenoteWotsModel.importedWotsBody_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenoteWotsModel.exec_wotsSwarStmts
  assertCleanAxioms ``Bridge.SpecBridge.DenoteWotsModel.exec_wotsChainStep
  assertCleanAxioms ``Bridge.SpecBridge.DenoteVerifyEquiv.specFRAME_eq_frameByteList
  assertCleanAxioms ``Bridge.SpecBridge.DenoteVerifyEquiv.frameWords_eq_specFRAME
  assertCleanAxioms ``Bridge.SpecBridge.DenoteVerifyEquiv.evalDigest_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenoteVerifyEquiv.finalCheck_iff
  assertCleanAxioms ``Bridge.Subroutines.deployedCodeList_length
  assertCleanAxioms ``Bridge.Subroutines.PureBytecodeFrame.isPureOpcodeByte_not_state_mutating
  assertCleanAxioms ``Bridge.Subroutines.PureExecutionFrame.step_pure_frame
  assertCleanAxioms ``Bridge.Subroutines.PureExecutionFrame.X_pure_preserves_accountMap_logSeries
  assertCleanAxioms ``Bridge.Subroutines.AbiDispatcher.decodeVerifyCalldata_isSome_iff
  assertCleanAxioms ``Bridge.Subroutines.XReachesDispatcher.xStepAt_PUSH1
  assertCleanAxioms ``Bridge.Subroutines.XReachesDispatcher.xStepAt_PUSH2
  assertCleanAxioms ``Bridge.Subroutines.XReachesDispatcher.xStepAt_PUSH0
  assertCleanAxioms ``Bridge.Subroutines.XReachesDispatcher.xStepAt_DUP1
  assertCleanAxioms ``Bridge.Subroutines.XReachesDispatcher.X_REVERT_zero_zero
  assertCleanAxioms ``Bridge.Subroutines.XReachesDispatcher.X_push0_dup1_revert
  assertCleanAxioms ``Bridge.Theorem.leanSphincs_deployed_bytecode_correct_unconditional
  assertCleanAxioms ``Bridge.Subroutines.XReachesVerify.hyp_gas
  assertCleanAxioms ``Bridge.Subroutines.XReachesPureMeta.X_pure_fuel_unique
  assertCleanAxioms ``Bridge.Subroutines.SubroutineHypBridge.hyp_fors
  assertCleanAxioms ``Bridge.Subroutines.SubroutineHypBridge.hyp_path
  assertCleanAxioms ``Bridge.Subroutines.SubroutineHypBridge.hyp_wots
  assertCleanAxioms ``Bridge.SpecBridge.DenoteVerifyModel.importedVerifyBody_eq
  assertCleanAxioms ``Bridge.SpecBridge.DenoteVerifyModel.exec_verifyForsStep
  assertCleanAxioms ``Bridge.SpecBridge.DenoteVerifyModel.exec_verifyForsLoop
  assertCleanAxioms ``Bridge.SpecBridge.DenoteVerifyModel.model_functions_length
  assertCleanAxioms ``Bridge.SpecBridge.DenoteVerifyModel.expectedVerdict_iff
  IO.println "[AxiomsCheck] PASS: all checked theorems use only {propext, Classical.choice, Quot.sound}."

#print axioms Bridge.Theorem.leanSphincs_deployed_bytecode_correct_unconditional

end Bridge.AxiomsCheck
