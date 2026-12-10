import Bridge.SpecBridge.DenoteMemoryLemmas
import Bridge.Frames.BitVecArithmetic
import Bridge.Model.ImportedLeanSphincs

/-!
# Compositional `Denote` Stepping Lemmas (`Bridge.SpecBridge.DenoteStepLemmas`)

Provides clean, `rfl`-based symbolic execution lemmas for `Denote.execStmt` and
`Denote.execStmtList` over `bridgeOracle` and `Bridge.Model.model`:
- Sequential composition (`execStmtList_append`)
- `letVar`, `assignVar`, `mstore`, `calldatacopy`, `ite`, `returnValues`, `internalCallAssign`
- `buildInternalCallHandler` dispatch lemma for any `isInternal := true` helper in `Bridge.Model.model`.
-/

namespace Bridge.SpecBridge

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory

/-- Sequential composition of `Denote.execStmtList`. -/
theorem execStmtList_append
    (oracle : DenoteOracle) (fields : List Field) (st st₁ : DenoteState)
    (s₁ s₂ : List Stmt)
    (h₁ : execStmtList oracle fields st s₁ = .continue st₁) :
    execStmtList oracle fields st (s₁ ++ s₂) = execStmtList oracle fields st₁ s₂ := by
  induction s₁ generalizing st with
  | nil =>
      simp only [execStmtList, StmtOutcome.continue.injEq] at h₁
      subst h₁
      rfl
  | cons hd tl ih =>
      simp only [List.cons_append, execStmtList] at h₁ ⊢
      cases hhd : execStmt oracle fields st hd with
      | «continue» next =>
          rw [hhd] at h₁
          exact ih next h₁
      | stop _ => rw [hhd] at h₁; cases h₁
      | «return» _ _ => rw [hhd] at h₁; cases h₁
      | revert => rw [hhd] at h₁; cases h₁
      | revertWithData _ => rw [hhd] at h₁; cases h₁

/-- `execStmt` on `.letVar` when `evalExpr` succeeds. -/
theorem execStmt_letVar_of_eval
    (oracle : DenoteOracle) (fields : List Field) (st : DenoteState)
    (name : String) (e : Expr) (v : Nat)
    (he : evalExpr oracle fields st e = some v) :
    execStmt oracle fields st (.letVar name e) =
      .continue { st with bindings := bindValue st.bindings name v } := by
  simp [execStmt, he]

/-- `execStmt` on `.assignVar` when `evalExpr` succeeds. -/
theorem execStmt_assignVar_of_eval
    (oracle : DenoteOracle) (fields : List Field) (st : DenoteState)
    (name : String) (e : Expr) (v : Nat)
    (he : evalExpr oracle fields st e = some v) :
    execStmt oracle fields st (.assignVar name e) =
      .continue { st with bindings := bindValue st.bindings name v } := by
  simp [execStmt, he]

/-- `execStmt` on `.mstore` when both offset and value evaluate. -/
theorem execStmt_mstore_of_eval
    (oracle : DenoteOracle) (fields : List Field) (st : DenoteState)
    (offExpr valExpr : Expr) (off val : Nat)
    (hoff : evalExpr oracle fields st offExpr = some off)
    (hval : evalExpr oracle fields st valExpr = some val) :
    execStmt oracle fields st (.mstore offExpr valExpr) =
      .continue { st with world := st.world.writePhysicalMemoryValue off val } := by
  simp [execStmt, hoff, hval]

/-- `execStmt` on `.calldatacopy` when all three operands evaluate. -/
theorem execStmt_calldatacopy_of_eval
    (oracle : DenoteOracle) (fields : List Field) (st : DenoteState)
    (dstExpr srcExpr szExpr : Expr) (dst src sz : Nat)
    (hdst : evalExpr oracle fields st dstExpr = some dst)
    (hsrc : evalExpr oracle fields st srcExpr = some src)
    (hsz : evalExpr oracle fields st szExpr = some sz) :
    execStmt oracle fields st (.calldatacopy dstExpr srcExpr szExpr) =
      .continue { st with
        world := st.world.copyPhysicalMemory
          (DynamicAbi.calldataPhysicalByte st.selector st.world.calldata) dst src sz } := by
  simp [execStmt, hdst, hsrc, hsz]

/-- `execStmt` on `.ite` when `cond` evaluates to a nonzero value. -/
theorem execStmt_ite_true
    (oracle : DenoteOracle) (fields : List Field) (st : DenoteState)
    (cond : Expr) (thenB elseB : List Stmt) (v : Nat)
    (hc : evalExpr oracle fields st cond = some v) (hne : v ≠ 0) :
    execStmt oracle fields st (.ite cond thenB elseB) =
      execStmtList oracle fields st thenB := by
  simp [execStmt, hc, hne]

/-- `execStmt` on `.ite` when `cond` evaluates to `0`. -/
theorem execStmt_ite_false
    (oracle : DenoteOracle) (fields : List Field) (st : DenoteState)
    (cond : Expr) (thenB elseB : List Stmt)
    (hc : evalExpr oracle fields st cond = some 0) :
    execStmt oracle fields st (.ite cond thenB elseB) =
      execStmtList oracle fields st elseB := by
  simp [execStmt, hc]

/-- `execStmt` on `.returnValues` when all return expressions evaluate. -/
theorem execStmt_returnValues_of_eval
    (oracle : DenoteOracle) (fields : List Field) (st : DenoteState)
    (vals : List Expr) (resolved : List Nat)
    (hvals : evalExprList oracle fields st vals = some resolved) :
    execStmt oracle fields st (.returnValues vals) =
      .stop { st with
        observedReturnWords := some (resolved.map wordNormalize)
        observedStop := false } := by
  simp [execStmt, hvals]

/-- `execStmt` on `.internalCallAssign` when the handler returns the expected number of words. -/
theorem execStmt_internalCallAssign_returned
    (oracle : DenoteOracle) (fields : List Field) (st : DenoteState)
    (handler : InternalCallHandler)
    (names : List String) (fnName : String) (args : List Expr)
    (resolved vals : List Nat) (nextWorld : Verity.ContractState)
    (hhandler : st.internalCall = some handler)
    (hargs : evalExprList oracle fields st args = some resolved)
    (hcall : handler fnName resolved st.world = .returned nextWorld vals)
    (hlen : vals.length = names.length) :
    execStmt oracle fields st (.internalCallAssign names fnName args) =
      .continue { st with
        world := nextWorld
        bindings := bindValues st.bindings names vals } := by
  simp [execStmt, hhandler, hargs, hcall, hlen]

/-- Lookup of any of the 5 outlined internal helpers in `Bridge.Model.model`. -/
theorem model_has_internal_helpers :
    (Bridge.Model.model.functions.find? (fun f => f.isInternal && f.name == "__yul_verify_fors")).isSome = true ∧
    (Bridge.Model.model.functions.find? (fun f => f.isInternal && f.name == "__yul_verify_chain")).isSome = true ∧
    (Bridge.Model.model.functions.find? (fun f => f.isInternal && f.name == "__yul_verify_wots")).isSome = true ∧
    (Bridge.Model.model.functions.find? (fun f => f.isInternal && f.name == "__yul_verify_path5")).isSome = true ∧
    (Bridge.Model.model.functions.find? (fun f => f.isInternal && f.name == "__yul_verify_path18")).isSome = true := by
  decide

end Bridge.SpecBridge
