import Bridge.Model.ImportedLeanSphincs
import Bridge.SpecBridge.DenoteChainFull
import Bridge.SpecBridge.DenotePathEquiv

/-!
# Literal Imported `__yul_verify_chain` `Denote` Equivalence (`Bridge.SpecBridge.DenoteChainModel`)

Connects the **literal** `__yul_verify_chain` `FunctionSpec` imported from unmodified
`LeanSphincs.sol` (`Bridge.Model.model`) directly to `leanSphincs.Spec.chain` over
`keccakFOracle`:
1. `importedChainBody_eq`: kernel `rfl` proof that `__yul_verify_chain.body` equals the exact
   16-leaf binary decision tree `exactChainBody` over `chainLoopStmts` and `chainStepStmts`.
2. `exec_chainLeaf`: proves every leaf `digit < 15` computes `iterChainWord prefix39 v digit (15 - digit)`
   in `"h_1"` and sets `"_verity_slice_tmp_9" = 1`, while preserving `[0, 39)` and `[0x60, ∞)`.
3. `exec_importedChainBody`: proves executing the literal `__yul_verify_chain.body` on ANY
   256-bit `d` (`digit = d / 2^252 < 16`) and `v` returns `iterChainWord prefix39 v digit (15 - digit)`,
   whose top 18 bytes equal `evalChain P layer tree leaf i (topBytes v 18) digit 15`!
-/

namespace Bridge.SpecBridge.DenoteChainModel

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.DenoteChainFull Bridge.SpecBridge.DenotePathEquiv Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- One leaf of `__yul_verify_chain` for `digit < 15`: runs `14 - digit` steps into `"v"`,
    one final step at `j = 14` into `"h_1"`, and sets `_verity_slice_tmp_9 := 1`. -/
def chainLeaf (digit : Nat) : List Stmt :=
  chainLoopStmts digit (14 - digit) ++
    chainStepStmts 14 "h_1" ++
    [.assignVar "_verity_slice_tmp_9" (.literal 1)]

/-- Helper: binary branch on `!(d < k * 2^252 == 0)` followed by `if (_verity_slice_tmp_9 == 0)`. -/
def chainBranch (k : Nat) (thenBranch elseBranch : List Stmt) : List Stmt :=
  [ .ite (.logicalNot (.eq (.lt (.localVar "d") (.literal (k * 2 ^ 252))) (.literal 0)))
      thenBranch []
  , .ite (.eq (.localVar "_verity_slice_tmp_9") (.literal 0))
      elseBranch []
  ]

/-- Exact 16-leaf binary decision tree matching `Bridge.Model.model`'s `__yul_verify_chain.body`. -/
def exactChainBody : List Stmt :=
  [ .letVar "h_1" (.literal 0)
  , .letVar "_verity_slice_tmp_9" (.literal 0)
  ] ++
  chainBranch 11
    (chainBranch 7
      (chainBranch 4
        (chainBranch 2
          (chainBranch 1 (chainLeaf 0) (chainLeaf 1))
          (chainBranch 3 (chainLeaf 2) (chainLeaf 3)))
        (chainBranch 6
          (chainBranch 5 (chainLeaf 4) (chainLeaf 5))
          (chainLeaf 6)))
      (chainBranch 9
        (chainBranch 8 (chainLeaf 7) (chainLeaf 8))
        (chainBranch 10 (chainLeaf 9) (chainLeaf 10))))
    (chainBranch 14
      (chainBranch 13
        (chainBranch 12 (chainLeaf 11) (chainLeaf 12))
        (chainLeaf 13))
      (chainBranch 15
        (chainLeaf 14)
        [.assignVar "h_1" (.localVar "v")])) ++
  [.returnValues [.localVar "h_1"]]

/-- Lookup `__yul_verify_chain` in `Bridge.Model.model`. -/
def importedChainFn : Option FunctionSpec :=
  Bridge.Model.model.functions.find? (fun f => f.name == "__yul_verify_chain")

/-- Kernel-verified `rfl` proof that the literal `__yul_verify_chain` imported from unmodified
    `LeanSphincs.sol` has body equal to `exactChainBody`. -/
theorem importedChainBody_eq :
    importedChainFn.map (·.body) = some exactChainBody := by
  rfl

/-- Helper: `iterChainWord` for `steps + 1` peels the last step at `start + steps`. -/
private theorem iterChainWord_add_one (prefix39 : Bytes) :
    ∀ (steps start v : Nat),
      iterChainWord prefix39 v start (steps + 1) =
        chainStepWord prefix39 (start + steps) (iterChainWord prefix39 v start steps)
  | 0, start, v => by simp [iterChainWord]
  | steps + 1, start, v => by
      simp only [iterChainWord]
      have ih := iterChainWord_add_one prefix39 steps (start + 1) (chainStepWord prefix39 start v)
      rw [show start + (steps + 1) = (start + 1) + steps by omega]
      exact ih

/-- Executing `chainLeaf digit` (`digit < 15`) computes `iterChainWord prefix39 v digit (15 - digit)`
    in `"h_1"`, sets `"_verity_slice_tmp_9" = 1`, preserves `[0, 39)` and `[0x60, ∞)`, and leaves `"d"` untouched. -/
theorem exec_chainLeaf
    (prefix39 : Bytes) (digit v : Nat) (st : DenoteState)
    (hdigit : digit < 15)
    (hv : lookupValue st.bindings "v" = v)
    (hpref : (st.world.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = prefix39) :
    ∃ (wFinal : Verity.ContractState) (bFinal : List (String × Nat)),
      execStmtList bridgeOracle [] st (chainLeaf digit) =
        .continue { st with world := wFinal, bindings := bFinal } ∧
      lookupValue bFinal "h_1" = iterChainWord prefix39 v digit (15 - digit) ∧
      lookupValue bFinal "_verity_slice_tmp_9" = 1 ∧
      (wFinal.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = prefix39 ∧
      (∀ off n, 0x60 ≤ off → wFinal.byteMemory.slice off n = st.world.byteMemory.slice off n) := by
  obtain ⟨wMid, hloop, hprefMid, hwideMid⟩ :=
    exec_chainLoopStmts prefix39 (14 - digit) digit v st (by omega) hv hpref
  set bMid :=
    if 14 - digit = 0 then st.bindings
    else bindValue st.bindings "v" (iterChainWord prefix39 v digit (14 - digit))
  set stMid : DenoteState := { st with world := wMid, bindings := bMid }
  have hvMid : lookupValue stMid.bindings "v" = iterChainWord prefix39 v digit (14 - digit) := by
    dsimp only [stMid, bMid]
    split
    · rename_i h0
      have : digit = 14 := by omega
      subst this
      simpa [iterChainWord] using hv
    · exact lookupValue_bindValue_eq st.bindings "v" _
  have h14Pow : 14 * 2 ^ 248 < 2 ^ 256 := by decide
  have hstep14 := exec_chainStepStmts stMid 14 (iterChainWord prefix39 v digit (14 - digit)) "h_1" hvMid h14Pow
  dsimp only at hstep14
  set w1 := wMid.writePhysicalMemoryValue 39 (Verity.Core.Uint256.ofNat (14 * 2 ^ 248))
  set w2 := w1.writePhysicalMemoryValue 40 (Verity.Core.Uint256.ofNat (iterChainWord prefix39 v digit (14 - digit)))
  have hslice58 : (w2.byteMemory.slice 0 58).map (fun b => UInt8.ofNat b.val) =
      prefix39 ++ [UInt8.ofNat 14] ++ topBytes (iterChainWord prefix39 v digit (14 - digit)) 18 := by
    have hs := chainStep_slice58_eq wMid 14 (iterChainWord prefix39 v digit (14 - digit)) (by omega)
    dsimp only at hs
    rwa [hprefMid] at hs
  have hresEq :
      leanSphincs.Spec.toNat (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256
        ((w2.byteMemory.slice 0 58).map (fun b => UInt8.ofNat b.val)))) =
      iterChainWord prefix39 v digit (15 - digit) := by
    rw [hslice58, show 15 - digit = (14 - digit) + 1 by omega, iterChainWord_add_one,
      show digit + (14 - digit) = 14 by omega]
    rfl
  rw [hresEq] at hstep14
  set st2 : DenoteState :=
    { stMid with world := w2, bindings := bindValue stMid.bindings "h_1" (iterChainWord prefix39 v digit (15 - digit)) }
  have hflag : execStmtList bridgeOracle [] st2 [.assignVar "_verity_slice_tmp_9" (.literal 1)] =
      .continue { st2 with bindings := bindValue st2.bindings "_verity_slice_tmp_9" 1 } := by
    have hev : evalExpr bridgeOracle [] st2 (.literal 1) = some 1 := rfl
    have hs := execStmt_assignVar_of_eval bridgeOracle [] st2 "_verity_slice_tmp_9" (.literal 1) 1 hev
    rw [execStmtList, hs]; rfl
  have hpref2 : (w2.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = prefix39 := by
    have hp := chainStep_preserves_prefix39 wMid.byteMemory
      (valueWord (Verity.Core.Uint256.ofNat (14 * 2 ^ 248)))
      (valueWord (Verity.Core.Uint256.ofNat (iterChainWord prefix39 v digit (14 - digit))))
    change (((wMid.byteMemory.writeWord 39 _).writeWord 40 _).slice 0 39).map _ = prefix39
    rw [hp, hprefMid]
  have hwide2 : ∀ off n, 0x60 ≤ off → w2.byteMemory.slice off n = st.world.byteMemory.slice off n := by
    intro off n hwide
    have hw := chainStep_preserves_wideBuf wMid.byteMemory
      (valueWord (Verity.Core.Uint256.ofNat (14 * 2 ^ 248)))
      (valueWord (Verity.Core.Uint256.ofNat (iterChainWord prefix39 v digit (14 - digit)))) off n hwide
    exact hw.trans (hwideMid off n hwide)
  refine ⟨w2, bindValue st2.bindings "_verity_slice_tmp_9" 1, ?_, ?_, ?_, hpref2, hwide2⟩
  · unfold chainLeaf
    rw [List.append_assoc, execStmtList_append bridgeOracle [] st stMid _ _ hloop]
    rw [execStmtList_append bridgeOracle [] stMid st2 _ _ hstep14]
    exact hflag
  · rw [lookupValue_bindValue_ne _ "_verity_slice_tmp_9" "h_1" 1 (by decide)]
    exact lookupValue_bindValue_eq stMid.bindings "h_1" _
  · exact lookupValue_bindValue_eq st2.bindings "_verity_slice_tmp_9" 1

/-- Stepping lemma for `chainBranch k thenBranch elseBranch` when `d < k * 2^252` and
    `thenBranch` finishes with `"_verity_slice_tmp_9" = 1`. -/
theorem exec_chainBranch_true
    (st st' : DenoteState) (k d : Nat) (thenBranch elseBranch : List Stmt)
    (hd : lookupValue st.bindings "d" = d)
    (hkLt : k * 2 ^ 252 < 2 ^ 256)
    (hcmp : d < k * 2 ^ 252)
    (hthen : execStmtList bridgeOracle [] st thenBranch = .continue st')
    (hflag : lookupValue st'.bindings "_verity_slice_tmp_9" = 1) :
    execStmtList bridgeOracle [] st (chainBranch k thenBranch elseBranch) = .continue st' := by
  have hnormK : wordNormalize (k * 2 ^ 252) = k * 2 ^ 252 := Nat.mod_eq_of_lt hkLt
  have hnorm0 : wordNormalize 0 = 0 := rfl
  have hevCond : evalExpr bridgeOracle [] st
      (.logicalNot (.eq (.lt (.localVar "d") (.literal (k * 2 ^ 252))) (.literal 0))) = some 1 := by
    simp only [evalExpr, hd]
    rw [hnormK, hnorm0]
    simp [boolWord]
    exact hcmp
  have hite1 : execStmt bridgeOracle [] st
      (.ite (.logicalNot (.eq (.lt (.localVar "d") (.literal (k * 2 ^ 252))) (.literal 0)))
        thenBranch []) = .continue st' := by
    rw [execStmt, hevCond]
    simpa using hthen
  have hevFlag : evalExpr bridgeOracle [] st'
      (.eq (.localVar "_verity_slice_tmp_9") (.literal 0)) = some 0 := by
    simp only [evalExpr, hflag]
    rw [hnorm0]
    simp [boolWord]
  have hite2 : execStmt bridgeOracle [] st'
      (.ite (.eq (.localVar "_verity_slice_tmp_9") (.literal 0)) elseBranch []) = .continue st' := by
    rw [execStmt, hevFlag]
    rfl
  unfold chainBranch
  rw [execStmtList, hite1]
  dsimp only
  rw [execStmtList, hite2]
  rfl

/-- Stepping lemma for `chainBranch k thenBranch elseBranch` when `k * 2^252 ≤ d` and
    `"_verity_slice_tmp_9" = 0`: skips `thenBranch` and runs `elseBranch`. -/
theorem exec_chainBranch_false
    (st st' : DenoteState) (k d : Nat) (thenBranch elseBranch : List Stmt)
    (hd : lookupValue st.bindings "d" = d)
    (hkLt : k * 2 ^ 252 < 2 ^ 256)
    (hcmp : k * 2 ^ 252 ≤ d)
    (hflag0 : lookupValue st.bindings "_verity_slice_tmp_9" = 0)
    (helse : execStmtList bridgeOracle [] st elseBranch = .continue st') :
    execStmtList bridgeOracle [] st (chainBranch k thenBranch elseBranch) = .continue st' := by
  have hnotlt : ¬ (d < k * 2 ^ 252) := by omega
  have hnormK : wordNormalize (k * 2 ^ 252) = k * 2 ^ 252 := Nat.mod_eq_of_lt hkLt
  have hnorm0 : wordNormalize 0 = 0 := rfl
  have hevCond : evalExpr bridgeOracle [] st
      (.logicalNot (.eq (.lt (.localVar "d") (.literal (k * 2 ^ 252))) (.literal 0))) = some 0 := by
    simp only [evalExpr, hd]
    rw [hnormK, hnorm0]
    simp [boolWord]
    exact hcmp
  have hite1 : execStmt bridgeOracle [] st
      (.ite (.logicalNot (.eq (.lt (.localVar "d") (.literal (k * 2 ^ 252))) (.literal 0)))
        thenBranch []) = .continue st := by
    rw [execStmt, hevCond]
    rfl
  have hevFlag : evalExpr bridgeOracle [] st
      (.eq (.localVar "_verity_slice_tmp_9") (.literal 0)) = some 1 := by
    simp only [evalExpr, hflag0]
    rw [hnorm0]
    simp [boolWord]
  have hite2 : execStmt bridgeOracle [] st
      (.ite (.eq (.localVar "_verity_slice_tmp_9") (.literal 0)) elseBranch []) = .continue st' := by
    rw [execStmt, hevFlag]
    simpa using helse
  unfold chainBranch
  rw [execStmtList, hite1]
  dsimp only
  rw [execStmtList, hite2]
  rfl

/-- **Main Literal-Model `__yul_verify_chain` Theorem**:
    Executing the literal `exactChainBody` (= `importedChainFn.body`) on ANY 256-bit `d`
    (`digit = d / 2^252 < 16`) and `v` returns `[iterChainWord prefix39 v digit (15 - digit)]`
    while preserving `[0, 39)` and `[0x60, ∞)`. -/
theorem exec_exactChainBody
    (prefix39 : Bytes) (d v : Nat) (st : DenoteState)
    (hdLt : d < 2 ^ 256)
    (hd : lookupValue st.bindings "d" = d)
    (hv : lookupValue st.bindings "v" = v)
    (hpref : (st.world.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = prefix39) :
    ∃ stFinal : DenoteState,
      execStmtList bridgeOracle [] st exactChainBody = .stop stFinal ∧
      stFinal.observedReturnWords =
        some [wordNormalize (iterChainWord prefix39 v (d / 2 ^ 252) (15 - d / 2 ^ 252))] ∧
      stFinal.observedStop = false ∧
      (stFinal.world.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = prefix39 ∧
      (∀ off n, 0x60 ≤ off → stFinal.world.byteMemory.slice off n = st.world.byteMemory.slice off n) := by
  set digit := d / 2 ^ 252
  have hdigitLt : digit < 16 := by
    have : 2 ^ 256 = 16 * 2 ^ 252 := by decide
    omega
  set b0 := bindValue (bindValue st.bindings "h_1" 0) "_verity_slice_tmp_9" 0
  set st0 : DenoteState := { st with bindings := b0 }
  have hinit : execStmtList bridgeOracle [] st
      [.letVar "h_1" (.literal 0), .letVar "_verity_slice_tmp_9" (.literal 0)] = .continue st0 := by
    rfl
  have hd0 : lookupValue st0.bindings "d" = d := by
    dsimp only [st0, b0]
    rw [lookupValue_bindValue_ne _ "_verity_slice_tmp_9" "d" 0 (by decide)]
    rw [lookupValue_bindValue_ne _ "h_1" "d" 0 (by decide)]
    exact hd
  have hv0 : lookupValue st0.bindings "v" = v := by
    dsimp only [st0, b0]
    rw [lookupValue_bindValue_ne _ "_verity_slice_tmp_9" "v" 0 (by decide)]
    rw [lookupValue_bindValue_ne _ "h_1" "v" 0 (by decide)]
    exact hv
  have hf0 : lookupValue st0.bindings "_verity_slice_tmp_9" = 0 :=
    lookupValue_bindValue_eq _ "_verity_slice_tmp_9" 0
  -- Helper: finish from a `.continue` state holding the final `"h_1"` value.
  have hfinish : ∀ (wFinal : Verity.ContractState) (bFinal : List (String × Nat)),
      lookupValue bFinal "h_1" = iterChainWord prefix39 v digit (15 - digit) →
      execStmtList bridgeOracle [] st0 ((exactChainBody.drop 2).take 2) =
        .continue { st0 with world := wFinal, bindings := bFinal } →
      let stEnd : DenoteState :=
        { st0 with
          world := wFinal
          bindings := bFinal
          observedReturnWords := some [wordNormalize (iterChainWord prefix39 v digit (15 - digit))]
          observedStop := false }
      execStmtList bridgeOracle [] st exactChainBody = .stop stEnd := by
    intro wFinal bFinal hh1 htree
    have hvals : evalExprList bridgeOracle [] { st0 with world := wFinal, bindings := bFinal }
        [.localVar "h_1"] = some [iterChainWord prefix39 v digit (15 - digit)] := by
      simp [evalExprList, evalExpr, hh1]
    have hret1 := execStmt_returnValues_of_eval bridgeOracle []
      { st0 with world := wFinal, bindings := bFinal } [.localVar "h_1"]
      [iterChainWord prefix39 v digit (15 - digit)] hvals
    have hret : execStmtList bridgeOracle [] { st0 with world := wFinal, bindings := bFinal }
        [.returnValues [.localVar "h_1"]] =
        .stop { st0 with
          world := wFinal
          bindings := bFinal
          observedReturnWords := some [wordNormalize (iterChainWord prefix39 v digit (15 - digit))]
          observedStop := false } := by
      simp [execStmtList, hret1]
    have hsplit : exactChainBody =
        [.letVar "h_1" (.literal 0), .letVar "_verity_slice_tmp_9" (.literal 0)] ++
        ((exactChainBody.drop 2).take 2 ++ [.returnValues [.localVar "h_1"]]) := rfl
    rw [hsplit, execStmtList_append bridgeOracle [] st st0 _ _ hinit,
      execStmtList_append bridgeOracle [] st0 { st0 with world := wFinal, bindings := bFinal } _ _ htree]
    exact hret
  -- Helper for any leaf `digit < 15`
  have hltBound : ∀ k, k < 16 → k * 2 ^ 252 < 2 ^ 256 := by
    intro k hk
    have h16 : 2 ^ 256 = 16 * 2 ^ 252 := by decide
    rw [h16]
    exact Nat.mul_lt_mul_of_pos_right hk (by positivity)
  have hltOf : ∀ k, digit < k → d < k * 2 ^ 252 := by
    intro k hk; omega
  have hgeOf : ∀ k, k ≤ digit → k * 2 ^ 252 ≤ d := by
    intro k hk; omega
  by_cases h15 : digit = 15
  · -- Leaf 15: `h_1 := v`
    have hassign : execStmtList bridgeOracle [] st0 [.assignVar "h_1" (.localVar "v")] =
        .continue { st0 with bindings := bindValue st0.bindings "h_1" v } := by
      have hev : evalExpr bridgeOracle [] st0 (.localVar "v") = some v := by simp [evalExpr, hv0]
      have hs := execStmt_assignVar_of_eval bridgeOracle [] st0 "h_1" (.localVar "v") v hev
      rw [execStmtList, hs]; rfl
    have htree : execStmtList bridgeOracle [] st0 ((exactChainBody.drop 2).take 2) =
        .continue { st0 with bindings := bindValue st0.bindings "h_1" v } := by
      change execStmtList bridgeOracle [] st0 (chainBranch 11 _ _) = _
      exact exec_chainBranch_false st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hgeOf 11 (by omega)) hf0 <|
        exec_chainBranch_false st0 _ 14 d _ _ hd0 (hltBound 14 (by omega)) (hgeOf 14 (by omega)) hf0 <|
          exec_chainBranch_false st0 _ 15 d _ _ hd0 (hltBound 15 (by omega)) (hgeOf 15 (by omega)) hf0 hassign
    have hh1 : lookupValue (bindValue st0.bindings "h_1" v) "h_1" = iterChainWord prefix39 v digit (15 - digit) := by
      rw [lookupValue_bindValue_eq, h15]; simp [iterChainWord]
    exact ⟨_, hfinish st.world (bindValue st0.bindings "h_1" v) hh1 htree, rfl, rfl, hpref, fun _ _ _ => rfl⟩
  · -- Leaves `0..14`: obtain leaf result once, then dispatch along the binary tree!
    obtain ⟨wFinal, bFinal, hleaf, hh1, hfl, hprefF, hwideF⟩ :=
      exec_chainLeaf prefix39 digit v st0 (by omega) hv0 hpref
    refine ⟨_, hfinish wFinal bFinal hh1 ?_, rfl, rfl, hprefF, hwideF⟩
    change execStmtList bridgeOracle [] st0 (chainBranch 11 _ _) = _
    have hd_cases : digit = 0 ∨ digit = 1 ∨ digit = 2 ∨ digit = 3 ∨ digit = 4 ∨ digit = 5 ∨ digit = 6 ∨
        digit = 7 ∨ digit = 8 ∨ digit = 9 ∨ digit = 10 ∨ digit = 11 ∨ digit = 12 ∨ digit = 13 ∨ digit = 14 := by
      omega
    rcases hd_cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_true st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hltOf 7 (by omega))
          (exec_chainBranch_true st0 _ 4 d _ _ hd0 (hltBound 4 (by omega)) (hltOf 4 (by omega))
            (exec_chainBranch_true st0 _ 2 d _ _ hd0 (hltBound 2 (by omega)) (hltOf 2 (by omega))
              (exec_chainBranch_true st0 _ 1 d _ _ hd0 (hltBound 1 (by omega)) (hltOf 1 (by omega)) hleaf hfl) hfl) hfl) hfl) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_true st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hltOf 7 (by omega))
          (exec_chainBranch_true st0 _ 4 d _ _ hd0 (hltBound 4 (by omega)) (hltOf 4 (by omega))
            (exec_chainBranch_true st0 _ 2 d _ _ hd0 (hltBound 2 (by omega)) (hltOf 2 (by omega))
              (exec_chainBranch_false st0 _ 1 d _ _ hd0 (hltBound 1 (by omega)) (hgeOf 1 (by omega)) hf0 hleaf) hfl) hfl) hfl) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_true st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hltOf 7 (by omega))
          (exec_chainBranch_true st0 _ 4 d _ _ hd0 (hltBound 4 (by omega)) (hltOf 4 (by omega))
            (exec_chainBranch_false st0 _ 2 d _ _ hd0 (hltBound 2 (by omega)) (hgeOf 2 (by omega)) hf0
              (exec_chainBranch_true st0 _ 3 d _ _ hd0 (hltBound 3 (by omega)) (hltOf 3 (by omega)) hleaf hfl)) hfl) hfl) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_true st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hltOf 7 (by omega))
          (exec_chainBranch_true st0 _ 4 d _ _ hd0 (hltBound 4 (by omega)) (hltOf 4 (by omega))
            (exec_chainBranch_false st0 _ 2 d _ _ hd0 (hltBound 2 (by omega)) (hgeOf 2 (by omega)) hf0
              (exec_chainBranch_false st0 _ 3 d _ _ hd0 (hltBound 3 (by omega)) (hgeOf 3 (by omega)) hf0 hleaf)) hfl) hfl) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_true st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hltOf 7 (by omega))
          (exec_chainBranch_false st0 _ 4 d _ _ hd0 (hltBound 4 (by omega)) (hgeOf 4 (by omega)) hf0
            (exec_chainBranch_true st0 _ 6 d _ _ hd0 (hltBound 6 (by omega)) (hltOf 6 (by omega))
              (exec_chainBranch_true st0 _ 5 d _ _ hd0 (hltBound 5 (by omega)) (hltOf 5 (by omega)) hleaf hfl) hfl)) hfl) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_true st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hltOf 7 (by omega))
          (exec_chainBranch_false st0 _ 4 d _ _ hd0 (hltBound 4 (by omega)) (hgeOf 4 (by omega)) hf0
            (exec_chainBranch_true st0 _ 6 d _ _ hd0 (hltBound 6 (by omega)) (hltOf 6 (by omega))
              (exec_chainBranch_false st0 _ 5 d _ _ hd0 (hltBound 5 (by omega)) (hgeOf 5 (by omega)) hf0 hleaf) hfl)) hfl) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_true st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hltOf 7 (by omega))
          (exec_chainBranch_false st0 _ 4 d _ _ hd0 (hltBound 4 (by omega)) (hgeOf 4 (by omega)) hf0
            (exec_chainBranch_false st0 _ 6 d _ _ hd0 (hltBound 6 (by omega)) (hgeOf 6 (by omega)) hf0 hleaf)) hfl) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_false st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hgeOf 7 (by omega)) hf0
          (exec_chainBranch_true st0 _ 9 d _ _ hd0 (hltBound 9 (by omega)) (hltOf 9 (by omega))
            (exec_chainBranch_true st0 _ 8 d _ _ hd0 (hltBound 8 (by omega)) (hltOf 8 (by omega)) hleaf hfl) hfl)) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_false st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hgeOf 7 (by omega)) hf0
          (exec_chainBranch_true st0 _ 9 d _ _ hd0 (hltBound 9 (by omega)) (hltOf 9 (by omega))
            (exec_chainBranch_false st0 _ 8 d _ _ hd0 (hltBound 8 (by omega)) (hgeOf 8 (by omega)) hf0 hleaf) hfl)) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_false st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hgeOf 7 (by omega)) hf0
          (exec_chainBranch_false st0 _ 9 d _ _ hd0 (hltBound 9 (by omega)) (hgeOf 9 (by omega)) hf0
            (exec_chainBranch_true st0 _ 10 d _ _ hd0 (hltBound 10 (by omega)) (hltOf 10 (by omega)) hleaf hfl))) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_true st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hltOf 11 (by omega))
        (exec_chainBranch_false st0 _ 7 d _ _ hd0 (hltBound 7 (by omega)) (hgeOf 7 (by omega)) hf0
          (exec_chainBranch_false st0 _ 9 d _ _ hd0 (hltBound 9 (by omega)) (hgeOf 9 (by omega)) hf0
            (exec_chainBranch_false st0 _ 10 d _ _ hd0 (hltBound 10 (by omega)) (hgeOf 10 (by omega)) hf0 hleaf))) hfl
    · rw [h] at hleaf
      exact exec_chainBranch_false st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hgeOf 11 (by omega)) hf0
        (exec_chainBranch_true st0 _ 14 d _ _ hd0 (hltBound 14 (by omega)) (hltOf 14 (by omega))
          (exec_chainBranch_true st0 _ 13 d _ _ hd0 (hltBound 13 (by omega)) (hltOf 13 (by omega))
            (exec_chainBranch_true st0 _ 12 d _ _ hd0 (hltBound 12 (by omega)) (hltOf 12 (by omega)) hleaf hfl) hfl) hfl)
    · rw [h] at hleaf
      exact exec_chainBranch_false st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hgeOf 11 (by omega)) hf0
        (exec_chainBranch_true st0 _ 14 d _ _ hd0 (hltBound 14 (by omega)) (hltOf 14 (by omega))
          (exec_chainBranch_true st0 _ 13 d _ _ hd0 (hltBound 13 (by omega)) (hltOf 13 (by omega))
            (exec_chainBranch_false st0 _ 12 d _ _ hd0 (hltBound 12 (by omega)) (hgeOf 12 (by omega)) hf0 hleaf) hfl) hfl)
    · rw [h] at hleaf
      exact exec_chainBranch_false st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hgeOf 11 (by omega)) hf0
        (exec_chainBranch_true st0 _ 14 d _ _ hd0 (hltBound 14 (by omega)) (hltOf 14 (by omega))
          (exec_chainBranch_false st0 _ 13 d _ _ hd0 (hltBound 13 (by omega)) (hgeOf 13 (by omega)) hf0 hleaf) hfl)
    · rw [h] at hleaf
      exact exec_chainBranch_false st0 _ 11 d _ _ hd0 (hltBound 11 (by omega)) (hgeOf 11 (by omega)) hf0
        (exec_chainBranch_false st0 _ 14 d _ _ hd0 (hltBound 14 (by omega)) (hgeOf 14 (by omega)) hf0
          (exec_chainBranch_true st0 _ 15 d _ _ hd0 (hltBound 15 (by omega)) (hltOf 15 (by omega)) hleaf hfl))

/-- **Spec Corollary**: The top 18 bytes returned by the literal imported `__yul_verify_chain`
    equal `leanSphincs.Spec.chain` evaluated over `keccakFOracle`! -/
theorem exec_exactChainBody_eq_evalChain
    (P adrsPrefix : Bytes) (layer tree leaf i d v : Nat) (st : DenoteState)
    (hadrs : ∀ j < 16, adrs layer tree CHAIN leaf i j = adrsPrefix ++ [UInt8.ofNat j])
    (hdLt : d < 2 ^ 256)
    (hvLt : v < 2 ^ 256)
    (hd : lookupValue st.bindings "d" = d)
    (hv : lookupValue st.bindings "v" = v)
    (hpref : (st.world.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = P ++ adrsPrefix) :
    ∃ (h : Nat) (stFinal : DenoteState),
      execStmtList bridgeOracle [] st exactChainBody = .stop stFinal ∧
      stFinal.observedReturnWords = some [h] ∧
      topBytes h 18 = evalChain P layer tree leaf i (topBytes v 18) (d / 2 ^ 252) 15 ∧
      (stFinal.world.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = P ++ adrsPrefix ∧
      (∀ off n, 0x60 ≤ off → stFinal.world.byteMemory.slice off n = st.world.byteMemory.slice off n) := by
  obtain ⟨stFinal, hexec, hret, _, hprefF, hwideF⟩ :=
    exec_exactChainBody (P ++ adrsPrefix) d v st hdLt hd hv hpref
  have hdigitLt : d / 2 ^ 252 < 16 := by
    have : 2 ^ 256 = 16 * 2 ^ 252 := by decide
    omega
  have hnorm : wordNormalize (iterChainWord (P ++ adrsPrefix) v (d / 2 ^ 252) (15 - d / 2 ^ 252)) =
      iterChainWord (P ++ adrsPrefix) v (d / 2 ^ 252) (15 - d / 2 ^ 252) := by
    unfold wordNormalize
    apply Nat.mod_eq_of_lt
    cases hsteps : 15 - d / 2 ^ 252 with
    | zero => exact hvLt
    | succ s =>
      rw [iterChainWord_add_one]
      unfold chainStepWord
      have hlen32 : (leanSphincs.Keccak.digestBytes
          (leanSphincs.Keccak.keccak256 ((P ++ adrsPrefix) ++ [UInt8.ofNat (d / 2 ^ 252 + s)] ++
            topBytes (iterChainWord (P ++ adrsPrefix) v (d / 2 ^ 252) s) 18))).length = 32 := by
        have hwb : ∀ w : UInt64, (leanSphincs.Keccak.wordBytes w).length = 8 := by
          intro w; simp [leanSphincs.Keccak.wordBytes]
        simp only [leanSphincs.Keccak.digestBytes, List.length_flatMap, hwb, List.map_const',
          Vector.length_toList, List.sum_replicate, smul_eq_mul]
      have hfold_lt : ∀ (bs : Bytes), leanSphincs.Spec.toNat bs < 256 ^ bs.length := by
        intro bs
        induction bs using List.reverseRecOn with
        | nil => simp [leanSphincs.Spec.toNat]
        | append_singleton xs b ih =>
          unfold leanSphincs.Spec.toNat at ih ⊢
          rw [List.foldl_append, List.length_append, List.length_singleton, Nat.pow_succ]
          simp only [List.foldl_cons, List.foldl_nil]
          have hb : b.toNat < 256 := UInt8.toNat_lt b
          omega
      have hlt := hfold_lt (leanSphincs.Keccak.digestBytes
          (leanSphincs.Keccak.keccak256 ((P ++ adrsPrefix) ++ [UInt8.ofNat (d / 2 ^ 252 + s)] ++
            topBytes (iterChainWord (P ++ adrsPrefix) v (d / 2 ^ 252) s) 18)))
      rw [hlen32] at hlt
      exact hlt
  rw [hnorm] at hret
  refine ⟨iterChainWord (P ++ adrsPrefix) v (d / 2 ^ 252) (15 - d / 2 ^ 252), stFinal, hexec, hret, ?_, hprefF, hwideF⟩
  have hspec := evalChain_eq_iter P layer tree leaf i v adrsPrefix hadrs (d / 2 ^ 252) (15 - d / 2 ^ 252) (by omega)
  rwa [show d / 2 ^ 252 + (15 - d / 2 ^ 252) = 15 by omega] at hspec

end Bridge.SpecBridge.DenoteChainModel
