import Bridge.SpecBridge.DenoteForsModel
import Bridge.SpecBridge.DenoteWotsModel

/-!
# Literal `buildInternalCallHandler` Contracts for `Bridge.Model.model` (`Bridge.SpecBridge.DenoteHandlerContracts`)

Connects Verity's literal `Denote.buildInternalCallHandler bridgeOracle Bridge.Model.model`
directly to the 5 outlined Yul helpers imported from unmodified `LeanSphincs.sol`:
1. `handler_chain_spec` (`__yul_verify_chain`, any `fuel ≥ 1`)
2. `handler_path5_spec` (`__yul_verify_path5`, any `fuel ≥ 1`)
3. `handler_path18_spec` (`__yul_verify_path18`, any `fuel ≥ 1`)
4. `handler_fors_spec` (`__yul_verify_fors`, any `fuel ≥ 1`)
5. `handler_wots_spec` (`__yul_verify_wots`, any `fuel ≥ 2`, wiring `handler_chain_spec` internally!)
-/

namespace Bridge.SpecBridge.DenoteHandlerContracts

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.DenoteChainFull Bridge.SpecBridge.DenoteChainModel
open Bridge.SpecBridge.DenotePathEquiv Bridge.SpecBridge.DenotePathFull
open Bridge.SpecBridge.DenotePathLoop Bridge.SpecBridge.DenotePathModel
open Bridge.SpecBridge.DenoteForsModel Bridge.SpecBridge.DenoteWotsEquiv
open Bridge.SpecBridge.DenoteWotsModel Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model

mutual
/-- Predicate: a statement has no `.ecm`, `.internalCall`, or `.internalCallAssign`,
    so it preserves `observedReturnBytes` and `world.calldata`. -/
def isPureLocalStmt : Stmt → Bool
  | .letVar _ _ => true
  | .assignVar _ _ => true
  | .mstore _ _ => true
  | .calldatacopy _ _ _ => true
  | .returnValues _ => true
  | .ite _ t e => isPureLocalStmtList t && isPureLocalStmtList e
  | _ => false

def isPureLocalStmtList : List Stmt → Bool
  | [] => true
  | s :: rest => isPureLocalStmt s && isPureLocalStmtList rest
end

private theorem isPureLocalStmtList_cons (s : Stmt) (rest : List Stmt) :
    isPureLocalStmtList (s :: rest) = (isPureLocalStmt s && isPureLocalStmtList rest) := rfl

private theorem isPureLocalStmtList_eq_all (l : List Stmt) :
    isPureLocalStmtList l = l.all isPureLocalStmt := by
  induction l with
  | nil => rfl
  | cons hd tl ih => simp [isPureLocalStmtList, ih]

mutual
/-- Any pure-local statement preserves `observedReturnBytes` and `world.calldata` on both
    `.continue` and `.stop` outcomes. -/
theorem execStmt_pureLocal_preserves
    (oracle : DenoteOracle) (fields : List Field) :
    ∀ (s : Stmt), isPureLocalStmt s = true →
    ∀ (st st' : DenoteState),
      (execStmt oracle fields st s = .continue st' ∨ execStmt oracle fields st s = .stop st') →
      st'.observedReturnBytes = st.observedReturnBytes ∧ st'.world.calldata = st.world.calldata
  | s, hpure, st, st', h => by
    cases s with
    | letVar _ e =>
      simp only [execStmt] at h
      cases he : evalExpr oracle fields st e with
      | none => rw [he] at h; simp at h
      | some v => rw [he] at h; simp only [StmtOutcome.continue.injEq, reduceCtorEq, or_false] at h; subst h; exact ⟨rfl, rfl⟩
    | assignVar _ e =>
      simp only [execStmt] at h
      cases he : evalExpr oracle fields st e with
      | none => rw [he] at h; simp at h
      | some v => rw [he] at h; simp only [StmtOutcome.continue.injEq, reduceCtorEq, or_false] at h; subst h; exact ⟨rfl, rfl⟩
    | mstore off val =>
      simp only [execStmt] at h
      cases ho : evalExpr oracle fields st off with
      | none => rw [ho] at h; simp at h
      | some o =>
        rw [ho] at h
        cases hv : evalExpr oracle fields st val with
        | none => rw [hv] at h; simp at h
        | some v => rw [hv] at h; simp only [StmtOutcome.continue.injEq, reduceCtorEq, or_false] at h; subst h; exact ⟨rfl, rfl⟩
    | calldatacopy dst src sz =>
      simp only [execStmt] at h
      cases hd : evalExpr oracle fields st dst with
      | none => rw [hd] at h; simp at h
      | some d =>
        rw [hd] at h
        cases hs : evalExpr oracle fields st src with
        | none => rw [hs] at h; simp at h
        | some s =>
          rw [hs] at h
          cases hz : evalExpr oracle fields st sz with
          | none => rw [hz] at h; simp at h
          | some z => rw [hz] at h; simp only [StmtOutcome.continue.injEq, reduceCtorEq, or_false] at h; subst h; exact ⟨rfl, rfl⟩
    | returnValues vals =>
      simp only [execStmt] at h
      cases hv : evalExprList oracle fields st vals with
      | none => rw [hv] at h; simp at h
      | some vs => rw [hv] at h; simp only [reduceCtorEq, false_or, StmtOutcome.stop.injEq] at h; subst h; exact ⟨rfl, rfl⟩
    | ite cond thenB elseB =>
      simp only [isPureLocalStmt, Bool.and_eq_true] at hpure
      simp only [execStmt] at h
      cases hc : evalExpr oracle fields st cond with
      | none => rw [hc] at h; simp at h
      | some v =>
        rw [hc] at h
        dsimp only at h
        by_cases hv : (v != 0) = true
        · rw [ite_eq_left hv] at h
          exact execStmtList_pureLocal_preserves oracle fields thenB hpure.1 st st' h
        · rw [ite_eq_right hv] at h
          exact execStmtList_pureLocal_preserves oracle fields elseB hpure.2 st st' h
    | _ => simp [isPureLocalStmt] at hpure

theorem execStmtList_pureLocal_preserves
    (oracle : DenoteOracle) (fields : List Field) :
    ∀ (stmts : List Stmt), isPureLocalStmtList stmts = true →
    ∀ (st st' : DenoteState),
      (execStmtList oracle fields st stmts = .continue st' ∨ execStmtList oracle fields st stmts = .stop st') →
      st'.observedReturnBytes = st.observedReturnBytes ∧ st'.world.calldata = st.world.calldata
  | [], _, st, st', h => by
    simp only [execStmtList, reduceCtorEq, or_false] at h
    cases h; exact ⟨rfl, rfl⟩
  | hd :: tl, hpure, st, st', h => by
    rw [isPureLocalStmtList_cons, Bool.and_eq_true] at hpure
    simp only [execStmtList] at h
    cases hhd : execStmt oracle fields st hd with
    | «continue» mid =>
      rw [hhd] at h
      have h1 := execStmt_pureLocal_preserves oracle fields hd hpure.1 st mid (Or.inl hhd)
      have h2 := execStmtList_pureLocal_preserves oracle fields tl hpure.2 mid st' h
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    | stop mid =>
      rw [hhd] at h
      simp only [reduceCtorEq, false_or, StmtOutcome.stop.injEq] at h
      subst h
      exact execStmt_pureLocal_preserves oracle fields hd hpure.1 st mid (Or.inr hhd)
    | «return» _ _ => rw [hhd] at h; simp at h
    | revert => rw [hhd] at h; simp at h
    | revertWithData _ => rw [hhd] at h; simp at h
end

private theorem pure_exactChainBody : isPureLocalStmtList exactChainBody = true := by decide
private theorem pure_path5Body : isPureLocalStmtList (merklePathBody "h_39" "b_10" path5BRest) = true := by decide
private theorem pure_path18Body : isPureLocalStmtList (merklePathBody "h_40" "b_15" path18BRest) = true := by decide
private theorem pure_exactForsBody : isPureLocalStmtList exactForsBody = true := by decide

-- Exact function lookup lemmas in `Bridge.Model.model` (kernel `rfl`).
private theorem effectiveFields_model : effectiveFields Bridge.Model.model = [] := rfl

private theorem find_chain_eq :
    Bridge.Model.model.functions.find? (fun f => f.isInternal && f.name == "__yul_verify_chain") =
      importedChainFn := rfl

private theorem find_path5_eq :
    Bridge.Model.model.functions.find? (fun f => f.isInternal && f.name == "__yul_verify_path5") =
      importedPath5Fn := rfl

private theorem find_path18_eq :
    Bridge.Model.model.functions.find? (fun f => f.isInternal && f.name == "__yul_verify_path18") =
      importedPath18Fn := rfl

private theorem find_fors_eq :
    Bridge.Model.model.functions.find? (fun f => f.isInternal && f.name == "__yul_verify_fors") =
      importedForsFn := rfl

private theorem find_wots_eq :
    Bridge.Model.model.functions.find? (fun f => f.isInternal && f.name == "__yul_verify_wots") =
      importedWotsFn := rfl

private theorem chain_params_names :
    importedChainFn.map (fun f => f.params.map (·.name)) = some ["d", "v"] := rfl

private theorem path5_params_names :
    importedPath5Fn.map (fun f => f.params.map (·.name)) = some ["h0", "e", "p", "base"] := rfl

private theorem path18_params_names :
    importedPath18Fn.map (fun f => f.params.map (·.name)) = some ["h0", "e", "p", "base"] := rfl

private theorem fors_params_names :
    importedForsFn.map (fun f => f.params.map (·.name)) = some ["t", "base", "p"] := rfl

private theorem wots_params_names :
    importedWotsFn.map (fun f => f.params.map (·.name)) = some ["M", "p", "base"] := rfl

/-- Helper: `iterChainWord` is always `< 2^256` when `v < 2^256` (or `steps > 0`). -/
private theorem wordNormalize_iterChainWord (prefix39 : Bytes) (v start steps : Nat)
    (hv : v < Verity.Core.Uint256.modulus) :
    wordNormalize (iterChainWord prefix39 v start steps) = iterChainWord prefix39 v start steps := by
  cases steps with
  | zero => exact Nat.mod_eq_of_lt hv
  | succ k =>
    have hlt : iterChainWord prefix39 v start (k + 1) < Verity.Core.Uint256.modulus := by
      have hstep : ∀ s w, iterChainWord prefix39 w s (k + 1) < Verity.Core.Uint256.modulus := by
        induction k with
        | zero =>
          intro s w
          unfold iterChainWord chainStepWord
          have hwordLen : ∀ x : UInt64, (leanSphincs.Keccak.wordBytes x).length = 8 := by
            intro x; simp [leanSphincs.Keccak.wordBytes]
          have hlen : (leanSphincs.Keccak.digestBytes
              (leanSphincs.Keccak.keccak256 (prefix39 ++ [UInt8.ofNat s] ++ topBytes w 18))).length = 32 := by
            unfold leanSphincs.Keccak.digestBytes
            rw [List.length_flatMap]
            have hm : (leanSphincs.Keccak.keccak256 (prefix39 ++ [UInt8.ofNat s] ++ topBytes w 18)).toList.map
                (fun x => (leanSphincs.Keccak.wordBytes x).length) =
                List.replicate (leanSphincs.Keccak.keccak256 (prefix39 ++ [UInt8.ofNat s] ++ topBytes w 18)).toList.length 8 := by
              rw [List.map_congr_left (fun x _ => hwordLen x), List.map_const']
            rw [hm, List.sum_replicate, Vector.length_toList]; rfl
          have hfold : ∀ (l : Bytes) (acc : Nat),
              l.foldl (fun n byte => 256 * n + byte.toNat) acc < (acc + 1) * 256 ^ l.length := by
            intro l; induction l with
            | nil => intro acc; simp
            | cons b rest ih =>
              intro acc; simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
              have hb : b.toNat < 256 := UInt8.toNat_lt b
              have h1 : 256 * acc + b.toNat + 1 ≤ (acc + 1) * 256 := by omega
              exact Nat.lt_of_lt_of_le (ih (256 * acc + b.toNat))
                (by calc (256 * acc + b.toNat + 1) * 256 ^ rest.length
                      ≤ ((acc + 1) * 256) * 256 ^ rest.length := Nat.mul_le_mul_right _ h1
                    _ = (acc + 1) * (256 ^ rest.length * 256) := by ring)
          have hpow : (256 ^ 32 : Nat) = Verity.Core.Uint256.modulus := by
            change (256 ^ 32 : Nat) = 2 ^ 256
            have h8 : (256 : Nat) = 2 ^ 8 := rfl
            calc (256 ^ 32 : Nat) = (2 ^ 8) ^ 32 := by rw [h8]
              _ = 2 ^ (8 * 32) := (Nat.pow_mul 2 8 32).symm
              _ = 2 ^ 256 := rfl
          rw [← hpow, ← hlen]
          dsimp only [iterChainWord]
          simpa [leanSphincs.Spec.toNat] using hfold _ 0
        | succ m ihm =>
          intro s w
          change iterChainWord prefix39 (chainStepWord prefix39 s w) (s + 1) (m + 1) <
            Verity.Core.Uint256.modulus
          exact ihm (s + 1) (chainStepWord prefix39 s w)
      exact hstep start v
    exact Nat.mod_eq_of_lt hlt

/-- **Handler Contract 1 (`__yul_verify_chain`)**:
    For any `fuel ≥ 1`, `buildInternalCallHandler bridgeOracle Bridge.Model.model` on
    `"__yul_verify_chain"` returns `iterChainWord prefix39 v (d / 2^252) (15 - d / 2^252)`
    while preserving `[0, 39)`, `[0x60, ∞)`, and `calldata`. -/
theorem handler_chain_spec
    (sel fuel : Nat) (imm : String → Verity.Core.Uint256) (bc : ByteCallEnvironment)
    (w0 : Verity.ContractState) (prefix39 : Bytes) (d v : Nat)
    (hdLt : d < Verity.Core.Uint256.modulus)
    (hvLt : v < Verity.Core.Uint256.modulus)
    (hpref : (w0.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = prefix39) :
    ∃ w1 : Verity.ContractState,
      buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc (fuel + 1)
        "__yul_verify_chain" [d, v] w0 =
        .returned w1 [iterChainWord prefix39 v (d / 2 ^ 252) (15 - d / 2 ^ 252)] ∧
      (w1.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = prefix39 ∧
      (∀ off n, 0x60 ≤ off → w1.byteMemory.slice off n = w0.byteMemory.slice off n) ∧
      w1.calldata = w0.calldata := by
  unfold buildInternalCallHandler
  rw [find_chain_eq, effectiveFields_model]
  cases hfn : importedChainFn with
  | none =>
    have h := importedChainBody_eq
    rw [hfn] at h
    cases h
  | some fn =>
    have hbody : fn.body = exactChainBody := by
      simpa [hfn] using importedChainBody_eq
    have hparams : fn.params.map (·.name) = ["d", "v"] := by
      simpa [hfn] using chain_params_names
    have hlen : fn.params.length = 2 := by
      have := congrArg List.length hparams; simpa using this
    simp only [List.length_cons, List.length_nil, hlen, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hparams, hbody]
    set callee : DenoteState :=
      { world := w0, immutable := imm,
        bindings := ["d", "v"].zip ([d, v].map wordNormalize),
        selector := sel, errors := Bridge.Model.model.errors,
        byteCallAdversary := bc.adversary, byteCallGas := bc.gas,
        selfDelegate := bc.selfDelegate,
        internalCall := some (buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc fuel) }
    have hdBind : lookupValue callee.bindings "d" = d := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hdLt]
    have hvBind : lookupValue callee.bindings "v" = v := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hvLt]
    obtain ⟨stFinal, hexec, hret, _, hprefF, hhiF⟩ :=
      exec_exactChainBody prefix39 d v callee hdLt hdBind hvBind hpref
    have hpres := execStmtList_pureLocal_preserves bridgeOracle [] exactChainBody pure_exactChainBody
      callee stFinal (Or.inr hexec)
    have hobs : stFinal.observedReturnBytes = none := hpres.1
    rw [hexec]; dsimp only
    rw [hobs]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hret,
      wordNormalize_iterChainWord prefix39 v (d / 2 ^ 252) (15 - d / 2 ^ 252) hvLt]
    exact ⟨stFinal.world, rfl, hprefF, hhiF, hpres.2⟩

/-- **Handler Contract 2 (`__yul_verify_path5`)**:
    For any `fuel ≥ 1`, `buildInternalCallHandler bridgeOracle Bridge.Model.model` on
    `"__yul_verify_path5"` returns `wordNormalize (iterMerkleWord ...)` over 5 siblings
    while preserving `[0, 8)`, `[0x60, ∞)`, and `calldata`. -/
theorem handler_path5_spec
    (sel fuel : Nat) (imm : String → Verity.Core.Uint256) (bc : ByteCallEnvironment)
    (w0 : Verity.ContractState) (p8 : Bytes) (h0 e p base : Nat)
    (hh0Lt : h0 < Verity.Core.Uint256.modulus)
    (heLt : e < Verity.Core.Uint256.modulus)
    (hpLt : p < Verity.Core.Uint256.modulus)
    (hbaseLt : base < Verity.Core.Uint256.modulus)
    (hpBound : p + 18 * 5 < Verity.Core.Uint256.modulus)
    (hp8 : (w0.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8) :
    let sibs := sibList (DynamicAbi.calldataPhysicalByte sel w0.calldata) p 0 5
    let res := iterMerkleWord p8 (pathAdrsWord base) 0 e h0 sibs
    ∃ w1 : Verity.ContractState,
      buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc (fuel + 1)
        "__yul_verify_path5" [h0, e, p, base] w0 = .returned w1 [wordNormalize res] ∧
      (w1.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
      (∀ off len, 0x60 ≤ off → w1.byteMemory.slice off len = w0.byteMemory.slice off len) ∧
      w1.calldata = w0.calldata := by
  intro sibs res
  unfold buildInternalCallHandler
  rw [find_path5_eq, effectiveFields_model]
  cases hfn : importedPath5Fn with
  | none =>
    have h := importedPath5Body_eq
    rw [hfn] at h
    cases h
  | some fn =>
    have hbody : fn.body = merklePathBody "h_39" "b_10" path5BRest := by
      simpa [hfn] using importedPath5Body_eq
    have hparams : fn.params.map (·.name) = ["h0", "e", "p", "base"] := by
      simpa [hfn] using path5_params_names
    have hlen : fn.params.length = 4 := by
      have := congrArg List.length hparams; simpa using this
    simp only [List.length_cons, List.length_nil, hlen, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hparams, hbody]
    set callee : DenoteState :=
      { world := w0, immutable := imm,
        bindings := ["h0", "e", "p", "base"].zip ([h0, e, p, base].map wordNormalize),
        selector := sel, errors := Bridge.Model.model.errors,
        byteCallAdversary := bc.adversary, byteCallGas := bc.gas,
        selfDelegate := bc.selfDelegate,
        internalCall := some (buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc fuel) }
    have hh0B : lookupValue callee.bindings "h0" = h0 := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hh0Lt]
    have heB : lookupValue callee.bindings "e" = e := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt heLt]
    have hpB : lookupValue callee.bindings "p" = p := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hpLt]
    have hbaseB : lookupValue callee.bindings "base" = base := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hbaseLt]
    have hhNe : "h_39" ≠ "e" ∧ "h_39" ≠ "p" ∧ "h_39" ≠ "base" ∧ "h_39" ≠ "h0" := by decide
    have hbFirstNe : "b_10" ≠ "e" ∧ "b_10" ≠ "p" ∧ "b_10" ≠ "base" ∧ "b_10" ≠ "h0" := by decide
    have hne : ∀ b ∈ path5BRest, b ≠ "e" ∧ b ≠ "p" ∧ b ≠ "base" := by decide
    have hzBound : (path5BRest.length + 1) * 2 ^ 32 < Verity.Core.Uint256.modulus := by decide
    obtain ⟨stFinal, hexec, hret, _, hp8F, hhiF⟩ :=
      exec_merklePathBody "h_39" "b_10" path5BRest p8 h0 e p base callee
        hhNe hbFirstNe hne hh0B heB hpB hbaseB heLt hpBound hzBound hp8
    have hpres := execStmtList_pureLocal_preserves bridgeOracle []
      (merklePathBody "h_39" "b_10" path5BRest) pure_path5Body callee stFinal (Or.inr hexec)
    have hobs : stFinal.observedReturnBytes = none := hpres.1
    rw [hexec]; dsimp only
    rw [hobs]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hret]
    exact ⟨stFinal.world, rfl, hp8F, hhiF, hpres.2⟩

/-- **Handler Contract 3 (`__yul_verify_path18`)**:
    For any `fuel ≥ 1`, `buildInternalCallHandler bridgeOracle Bridge.Model.model` on
    `"__yul_verify_path18"` returns `wordNormalize (iterMerkleWord ...)` over 18 siblings
    while preserving `[0, 8)`, `[0x60, ∞)`, and `calldata`. -/
theorem handler_path18_spec
    (sel fuel : Nat) (imm : String → Verity.Core.Uint256) (bc : ByteCallEnvironment)
    (w0 : Verity.ContractState) (p8 : Bytes) (h0 e p base : Nat)
    (hh0Lt : h0 < Verity.Core.Uint256.modulus)
    (heLt : e < Verity.Core.Uint256.modulus)
    (hpLt : p < Verity.Core.Uint256.modulus)
    (hbaseLt : base < Verity.Core.Uint256.modulus)
    (hpBound : p + 18 * 18 < Verity.Core.Uint256.modulus)
    (hp8 : (w0.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8) :
    let sibs := sibList (DynamicAbi.calldataPhysicalByte sel w0.calldata) p 0 18
    let res := iterMerkleWord p8 (pathAdrsWord base) 0 e h0 sibs
    ∃ w1 : Verity.ContractState,
      buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc (fuel + 1)
        "__yul_verify_path18" [h0, e, p, base] w0 = .returned w1 [wordNormalize res] ∧
      (w1.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
      (∀ off len, 0x60 ≤ off → w1.byteMemory.slice off len = w0.byteMemory.slice off len) ∧
      w1.calldata = w0.calldata := by
  intro sibs res
  unfold buildInternalCallHandler
  rw [find_path18_eq, effectiveFields_model]
  cases hfn : importedPath18Fn with
  | none =>
    have h := importedPath18Body_eq
    rw [hfn] at h
    cases h
  | some fn =>
    have hbody : fn.body = merklePathBody "h_40" "b_15" path18BRest := by
      simpa [hfn] using importedPath18Body_eq
    have hparams : fn.params.map (·.name) = ["h0", "e", "p", "base"] := by
      simpa [hfn] using path18_params_names
    have hlen : fn.params.length = 4 := by
      have := congrArg List.length hparams; simpa using this
    simp only [List.length_cons, List.length_nil, hlen, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hparams, hbody]
    set callee : DenoteState :=
      { world := w0, immutable := imm,
        bindings := ["h0", "e", "p", "base"].zip ([h0, e, p, base].map wordNormalize),
        selector := sel, errors := Bridge.Model.model.errors,
        byteCallAdversary := bc.adversary, byteCallGas := bc.gas,
        selfDelegate := bc.selfDelegate,
        internalCall := some (buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc fuel) }
    have hh0B : lookupValue callee.bindings "h0" = h0 := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hh0Lt]
    have heB : lookupValue callee.bindings "e" = e := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt heLt]
    have hpB : lookupValue callee.bindings "p" = p := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hpLt]
    have hbaseB : lookupValue callee.bindings "base" = base := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hbaseLt]
    have hhNe : "h_40" ≠ "e" ∧ "h_40" ≠ "p" ∧ "h_40" ≠ "base" ∧ "h_40" ≠ "h0" := by decide
    have hbFirstNe : "b_15" ≠ "e" ∧ "b_15" ≠ "p" ∧ "b_15" ≠ "base" ∧ "b_15" ≠ "h0" := by decide
    have hne : ∀ b ∈ path18BRest, b ≠ "e" ∧ b ≠ "p" ∧ b ≠ "base" := by decide
    have hzBound : (path18BRest.length + 1) * 2 ^ 32 < Verity.Core.Uint256.modulus := by decide
    obtain ⟨stFinal, hexec, hret, _, hp8F, hhiF⟩ :=
      exec_merklePathBody "h_40" "b_15" path18BRest p8 h0 e p base callee
        hhNe hbFirstNe hne hh0B heB hpB hbaseB heLt hpBound hzBound hp8
    have hpres := execStmtList_pureLocal_preserves bridgeOracle []
      (merklePathBody "h_40" "b_15" path18BRest) pure_path18Body callee stFinal (Or.inr hexec)
    have hobs : stFinal.observedReturnBytes = none := hpres.1
    rw [hexec]; dsimp only
    rw [hobs]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hret]
    exact ⟨stFinal.world, rfl, hp8F, hhiF, hpres.2⟩

/-- **Handler Contract 4 (`__yul_verify_fors`)**:
    For any `fuel ≥ 1`, `buildInternalCallHandler bridgeOracle Bridge.Model.model` on
    `"__yul_verify_fors"` returns the height-10 FORS root while preserving `[0, 8)`, `[0x60, ∞)`,
    and `calldata`. -/
theorem handler_fors_spec
    (sel fuel : Nat) (imm : String → Verity.Core.Uint256) (bc : ByteCallEnvironment)
    (w0 : Verity.ContractState) (p8 : Bytes) (t base p : Nat)
    (htLt : t < Verity.Core.Uint256.modulus)
    (hbaseLt : base < Verity.Core.Uint256.modulus)
    (hpGe4 : 4 ≤ p)
    (hpBound : p + 198 < Verity.Core.Uint256.modulus)
    (hp8 : (w0.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8) :
    let leafWord := calldataloadWord sel w0.calldata p
    let leafAdrs := (Verity.Core.Uint256.or (Verity.Core.Uint256.ofNat base) (Verity.Core.Uint256.ofNat t)).val
    let leafHash := forsLeafWord p8 leafAdrs leafWord
    let sibs := sibList (DynamicAbi.calldataPhysicalByte sel w0.calldata) p 18 10
    let res := iterMerkleWord p8 (pathAdrsWord base) 0 t leafHash sibs
    ∃ w1 : Verity.ContractState,
      buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc (fuel + 1)
        "__yul_verify_fors" [t, base, p] w0 = .returned w1 [wordNormalize res] ∧
      (w1.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
      (∀ off len, 0x60 ≤ off → w1.byteMemory.slice off len = w0.byteMemory.slice off len) ∧
      w1.calldata = w0.calldata := by
  intro leafWord leafAdrs leafHash sibs res
  unfold buildInternalCallHandler
  rw [find_fors_eq, effectiveFields_model]
  cases hfn : importedForsFn with
  | none =>
    have h := importedForsBody_eq
    rw [hfn] at h
    cases h
  | some fn =>
    have hbody : fn.body = exactForsBody := by
      simpa [hfn] using importedForsBody_eq
    have hparams : fn.params.map (·.name) = ["t", "base", "p"] := by
      simpa [hfn] using fors_params_names
    have hlen : fn.params.length = 3 := by
      have := congrArg List.length hparams; simpa using this
    have hpLt : p < Verity.Core.Uint256.modulus := by omega
    simp only [List.length_cons, List.length_nil, hlen, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hparams, hbody]
    set callee : DenoteState :=
      { world := w0, immutable := imm,
        bindings := ["t", "base", "p"].zip ([t, base, p].map wordNormalize),
        selector := sel, errors := Bridge.Model.model.errors,
        byteCallAdversary := bc.adversary, byteCallGas := bc.gas,
        selfDelegate := bc.selfDelegate,
        internalCall := some (buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc fuel) }
    have htB : lookupValue callee.bindings "t" = t := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt htLt]
    have hbaseB : lookupValue callee.bindings "base" = base := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hbaseLt]
    have hpB : lookupValue callee.bindings "p" = p := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hpLt]
    obtain ⟨stFinal, hexec, hret, _, hp8F, hhiF⟩ :=
      exec_exactForsBody p8 t base p callee htB hbaseB hpB hpGe4 htLt hpBound hp8
    have hpres := execStmtList_pureLocal_preserves bridgeOracle [] exactForsBody pure_exactForsBody
      callee stFinal (Or.inr hexec)
    have hobs : stFinal.observedReturnBytes = none := hpres.1
    rw [hexec]; dsimp only
    rw [hobs]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hret]
    exact ⟨stFinal.world, rfl, hp8F, hhiF, hpres.2⟩

/-- Helper: `fun x : Fin 256 => UInt8.ofNat x.val` is injective. -/
private theorem uint8_ofNat_fin_inj : Function.Injective (fun x : Fin 256 => UInt8.ofNat x.val) := by
  intro a b h
  apply Fin.ext
  have h1 := congrArg UInt8.toNat h
  simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h1
  exact h1

/-- **Handler Contract 5 (`__yul_verify_wots`)**:
    For any `fuel ≥ 2` (`fuel + 2`), `buildInternalCallHandler bridgeOracle Bridge.Model.model`
    on `"__yul_verify_wots"` wires `handler_chain_spec` (at `fuel + 1`) internally and returns
    `[h2Val, okVal]` while preserving `[0, 8)`, `[96, 104)`, and `calldata`! -/
theorem handler_wots_spec
    (sel fuel : Nat) (imm : String → Verity.Core.Uint256) (bc : ByteCallEnvironment)
    (w0 : Verity.ContractState) (p8 : Bytes) (M p base : Nat)
    (hMLt : M < Verity.Core.Uint256.modulus)
    (hpGe4 : 4 ≤ p)
    (hpBound : p + 4 + 18 * 35 < Verity.Core.Uint256.modulus)
    (hbaseLt : base < Verity.Core.Uint256.modulus)
    (hp8_0 : (w0.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8)
    (hp8_96 : (w0.byteMemory.slice 96 8).map (fun x => UInt8.ofNat x.val) = p8) :
    let cdSrc := DynamicAbi.calldataPhysicalByte sel w0.calldata
    let adrsEnc := base ||| (7 * 2 ^ 96)
    let adrsPk := base ||| (1 * 2 ^ 96)
    let digits := leanSphincs.Spec.toNat
      (leanSphincs.Keccak.digestBytes
        (leanSphincs.Keccak.keccak256 (p8 ++ topBytes adrsEnc 32 ++ topBytes M 18 ++ srcBytes cdSrc p 4)))
    let okVal := boolWord (decide (specNibbleSum36 digits = 340))
    let wotsPkBytes := p8 ++ topBytes adrsPk 32 ++
      (List.range 36).flatMap (fun i =>
        let dArg := if i = 0 then digits else (digits * 2 ^ (4 * i)) % Verity.Core.Uint256.modulus
        let vArg := calldataloadWord sel w0.calldata (p + (4 + 18 * i))
        topBytes (iterChainWord ((p8 ++ topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0]) vArg
          (dArg / 2 ^ 252) (15 - dArg / 2 ^ 252)) 18)
    let h2Val := leanSphincs.Spec.toNat
      (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 wotsPkBytes))
    ∃ w1 : Verity.ContractState,
      buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc (fuel + 2)
        "__yul_verify_wots" [M, p, base] w0 = .returned w1 [h2Val, okVal] ∧
      (w1.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
      (w1.byteMemory.slice 96 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
      w1.calldata = w0.calldata := by
  intro cdSrc adrsEnc adrsPk digits okVal wotsPkBytes h2Val
  unfold buildInternalCallHandler
  rw [find_wots_eq, effectiveFields_model]
  cases hfn : importedWotsFn with
  | none =>
    have h := importedWotsBody_eq
    rw [hfn] at h
    cases h
  | some fn =>
    have hbody : fn.body = exactWotsBody := by
      simpa [hfn] using importedWotsBody_eq
    have hparams : fn.params.map (·.name) = ["M", "p", "base"] := by
      simpa [hfn] using wots_params_names
    have hlen : fn.params.length = 3 := by
      have := congrArg List.length hparams; simpa using this
    have hpLt : p < Verity.Core.Uint256.modulus := by omega
    simp only [List.length_cons, List.length_nil, hlen, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, hparams, hbody]
    set innerHandler := buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc (fuel + 1)
    set callee : DenoteState :=
      { world := w0, immutable := imm,
        bindings := ["M", "p", "base"].zip ([M, p, base].map wordNormalize),
        selector := sel, errors := Bridge.Model.model.errors,
        byteCallAdversary := bc.adversary, byteCallGas := bc.gas,
        selfDelegate := bc.selfDelegate,
        internalCall := some innerHandler }
    have hMB : lookupValue callee.bindings "M" = M := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hMLt]
    have hpB : lookupValue callee.bindings "p" = p := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hpLt]
    have hbaseB : lookupValue callee.bindings "base" = base := by
      simp [callee, lookupValue, wordNormalize, Nat.mod_eq_of_lt hbaseLt]
    -- Wire `handler_chain_spec` (at `fuel + 1`) into `exec_exactWotsBody`!
    have hChainSpec : ∀ (wC : Verity.ContractState) (i dArg vArg : Nat),
        i < 36 →
        dArg < Verity.Core.Uint256.modulus →
        vArg < Verity.Core.Uint256.modulus →
        (wC.byteMemory.slice 0 39).map (fun x => UInt8.ofNat x.val) =
          (p8 ++ topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0] →
        ∃ w1 : Verity.ContractState,
          innerHandler "__yul_verify_chain" [dArg, vArg] wC =
            .returned w1 [iterChainWord ((p8 ++ topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0]) vArg
              (dArg / 2 ^ 252) (15 - dArg / 2 ^ 252)] ∧
          w1.byteMemory.slice 0 35 = wC.byteMemory.slice 0 35 ∧
          (∀ off len, 96 ≤ off → w1.byteMemory.slice off len = wC.byteMemory.slice off len) ∧
          w1.calldata = wC.calldata := by
      intro wC i dArg vArg _ hdArgLt hvArgLt hpre39
      obtain ⟨w1, hcall, hpre1, hhi1, hcd1⟩ :=
        handler_chain_spec sel fuel imm bc wC ((p8 ++ topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0])
          dArg vArg hdArgLt hvArgLt hpre39
      have h39Eq : w1.byteMemory.slice 0 39 = wC.byteMemory.slice 0 39 :=
        List.map_injective_iff.mpr uint8_ofNat_fin_inj (hpre1.trans hpre39.symm)
      have h35Eq : w1.byteMemory.slice 0 35 = wC.byteMemory.slice 0 35 := by
        have h := congrArg (List.take 35) h39Eq
        simp only [Memory.slice, ← List.map_take, List.take_range, show min 35 39 = 35 by rfl] at h
        exact h
      exact ⟨w1, hcall, h35Eq, hhi1, hcd1⟩
    obtain ⟨stEnd, hexec, hret, hobs, hp8E0, hp8E96, hcdE⟩ :=
      exec_exactWotsBody innerHandler p8 M p base callee rfl hMB hpB hbaseB hMLt hpGe4 hpBound hbaseLt
        hp8_0 hp8_96 hChainSpec
    rw [hexec]; dsimp only
    rw [hobs, hret]
    exact ⟨stEnd.world, rfl, hp8E0, hp8E96, hcdE⟩

end Bridge.SpecBridge.DenoteHandlerContracts
