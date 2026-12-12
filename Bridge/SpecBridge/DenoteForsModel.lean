import Bridge.SpecBridge.DenotePathModel

/-!
# Literal Imported `__yul_verify_fors` `Denote` Equivalence (`Bridge.SpecBridge.DenoteForsModel`)

Connects the **literal** `__yul_verify_fors` `FunctionSpec` imported from unmodified
`LeanSphincs.sol` (`Bridge.Model.model`) directly to `leanSphincs.Spec.climb` over
`keccakFOracle` for the height-10 FORS tree:
1. `importedForsBody_eq`: kernel `rfl` proof matching `__yul_verify_fors.body` against `exactForsBody`.
2. `forsLeaf_slice58_eq`: proves that `mstore(40, calldataload(p)); mstore(8, base | t)` populates
   `[0, 58)` with `p8 ++ topBytes (base | t) 32 ++ topBytes (calldataload(p)) 18` while preserving
   `[0, 8)` and `[0x60, ∞)`.
3. `exec_exactForsBody`: proves executing the literal `__yul_verify_fors.body` (for any `4 ≤ p`,
   matching every call site in `verify`) computes the leaf hash followed by the 10-step
   `iterMerkleWord` climb, while preserving `[0, 8)` and `[0x60, ∞)`.
-/

namespace Bridge.SpecBridge.DenoteForsModel

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.DenoteChainFull Bridge.SpecBridge.DenotePathEquiv
open Bridge.SpecBridge.DenotePathFull Bridge.SpecBridge.DenotePathLoop
open Bridge.SpecBridge.DenotePathModel Bridge.SpecBridge.MerkleStepSpec Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

def forsBRest : List String :=
  ["b_1", "b_2", "b_3", "b_4", "b_5", "b_6", "b_7", "b_8", "b_9"]

/-- Exact structured body of `__yul_verify_fors` in `Bridge.Model.model`. -/
def exactForsBody : List Stmt :=
  [ .letVar "h" (.literal 0)
  , .letVar "_verity_slice_tmp_8" (.literal 0)
  , .ite (.lt (.localVar "p") (.literal 4))
      [ .assignVar "_verity_slice_tmp_8"
          (.bitOr
            (.shl (.mul (.literal 8) (.localVar "p")) (.calldataload (.literal 0)))
            (.shr (.mul (.literal 8) (.sub (.literal 4) (.localVar "p"))) (.calldataload (.literal 4)))) ]
      [ .assignVar "_verity_slice_tmp_8" (.calldataload (.localVar "p")) ]
  , .mstore (.literal 40) (.localVar "_verity_slice_tmp_8")
  , .mstore (.literal 8) (.bitOr (.localVar "base") (.localVar "t"))
  ] ++
  merkleStepStmts "t" "b" (.keccak256 (.literal 0) (.literal 58)) 18 (1 * 2 ^ 32) ++
  merkleTailSteps "t" 1 36 forsBRest ++
  [ .assignVar "h" (.keccak256 (.literal 0) (.literal 76))
  , .returnValues [.localVar "h"]
  ]

def importedForsFn : Option FunctionSpec :=
  Bridge.Model.model.functions.find? (fun f => f.name == "__yul_verify_fors")

/-- Kernel-verified `rfl` proof matching the literal `__yul_verify_fors` body. -/
theorem importedForsBody_eq :
    importedForsFn.map (·.body) = some exactForsBody := by
  rfl

/-- Leaf-hash 256-bit digest word for FORS: hashes `p8 ++ topBytes adrsWord 32 ++ topBytes leafWord 18`. -/
def forsLeafWord (p8 : Bytes) (adrsWord leafWord : Nat) : Nat :=
  leanSphincs.Spec.toNat
    (leanSphincs.Keccak.digestBytes
      (leanSphincs.Keccak.keccak256 (p8 ++ topBytes adrsWord 32 ++ topBytes leafWord 18)))

/-- Writing `mstore(40, leafWord); mstore(8, adrsWord)` populates `[0, 58)` with
    `p8 ++ topBytes adrsWord 32 ++ topBytes leafWord 18`, preserving `[0, 8)` and `[0x60, ∞)`. -/
theorem forsLeaf_slice58_eq
    (world : Verity.ContractState) (leafWord adrsWord : Nat) :
    let w1 := world.writePhysicalMemoryValue 40 (Verity.Core.Uint256.ofNat leafWord)
    let w2 := w1.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat adrsWord)
    (w2.byteMemory.slice 0 58).map (fun x => UInt8.ofNat x.val) =
      (world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) ++
        topBytes adrsWord 32 ++ topBytes leafWord 18 := by
  intro w1 w2
  set p8 := (world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val)
  set a32 := topBytes adrsWord 32
  set l18 := topBytes leafWord 18
  have hp8Len : p8.length = 8 := by simp [p8, Memory.slice]
  have ha32Len : a32.length = 32 := by simp [a32, topBytes]
  have hl18Len : l18.length = 18 := by simp [l18, topBytes]
  have hlen : ((w2.byteMemory.slice 0 58).map (fun x => UInt8.ofNat x.val)).length =
      (p8 ++ a32 ++ l18).length := by
    simp [Memory.slice, hp8Len, ha32Len, hl18Len]
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have hk58 : k < 58 := by simp [Memory.slice] at hk1; exact hk1
  simp only [List.getElem_map, Memory.slice, List.getElem_range]
  have hmem2 : w2.byteMemory =
      (world.byteMemory.writeWord 40 (valueWord (Verity.Core.Uint256.ofNat leafWord))).writeWord 8
        (valueWord (Verity.Core.Uint256.ofNat adrsWord)) := rfl
  rw [hmem2]
  by_cases hlt8 : k < 8
  · rw [readByte_writeWord_outside _ 8 (0 + k) _ (by omega)]
    rw [readByte_writeWord_outside _ 40 (0 + k) _ (by omega)]
    have h1 : k < p8.length := by omega
    have h2 : k < (p8 ++ a32).length := by simp [hp8Len, ha32Len]; omega
    rw [List.getElem_append_left h2, List.getElem_append_left h1]
    simp [p8, Memory.slice]
  · by_cases hlt40 : k < 40
    · rw [readByte_writeWord_inside _ 8 (0 + k) _ (by omega) (by omega)]
      rw [valueWord_byte_eq adrsWord (0 + k - 8) (by omega)]
      have h2 : k < (p8 ++ a32).length := by simp [hp8Len, ha32Len]; omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      simp only [hp8Len, a32, topBytes, List.getElem_map, List.getElem_range, Nat.zero_add]
    · rw [readByte_writeWord_outside _ 8 (0 + k) _ (by omega)]
      rw [readByte_writeWord_inside _ 40 (0 + k) _ (by omega) (by omega)]
      rw [valueWord_byte_eq leafWord (0 + k - 40) (by omega)]
      have h40 : (p8 ++ a32).length = 40 := by simp [hp8Len, ha32Len]
      rw [List.getElem_append_right (by omega)]
      simp only [h40, l18, topBytes, List.getElem_map, List.getElem_range, Nat.zero_add]

/-- **Main Literal-Model `__yul_verify_fors` Theorem**:
    For any `4 ≤ p` (with `p + 198 < 2^256`) and coherent/valid `p8`, executing the literal
    `exactForsBody` (= `importedForsFn.body`) computes the FORS leaf hash followed by the
    10-step `iterMerkleWord` climb over `[p + 18, p + 198)`, while preserving `[0, 8)` and `[0x60, ∞)`. -/
theorem exec_exactForsBody
    (p8 : Bytes) (t base p : Nat) (st : DenoteState)
    (ht : lookupValue st.bindings "t" = t)
    (hbase : lookupValue st.bindings "base" = base)
    (hp : lookupValue st.bindings "p" = p)
    (hpGe4 : 4 ≤ p)
    (htSmall : t < Verity.Core.Uint256.modulus)
    (hpBound : p + 198 < Verity.Core.Uint256.modulus)
    (hp8 : (st.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8) :
    let leafWord := calldataloadWord st.selector st.world.calldata p
    let leafAdrs := (Verity.Core.Uint256.or (Verity.Core.Uint256.ofNat base) (Verity.Core.Uint256.ofNat t)).val
    let leafHash := forsLeafWord p8 leafAdrs leafWord
    let sibs := sibList (DynamicAbi.calldataPhysicalByte st.selector st.world.calldata) p 18 10
    let res := iterMerkleWord p8 (pathAdrsWord base) 0 t leafHash sibs
    ∃ stFinal : DenoteState,
      execStmtList bridgeOracle [] st exactForsBody = .stop stFinal ∧
      stFinal.observedReturnWords = some [wordNormalize res] ∧
      stFinal.observedStop = false ∧
      (stFinal.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
      (∀ off n, 0x60 ≤ off → stFinal.world.byteMemory.slice off n = st.world.byteMemory.slice off n) := by
  intro leafWord leafAdrs leafHash sibs res
  set b0 := bindValue (bindValue st.bindings "h" 0) "_verity_slice_tmp_8" 0
  set st0 : DenoteState := { st with bindings := b0 }
  have hinit : execStmtList bridgeOracle [] st
      [.letVar "h" (.literal 0), .letVar "_verity_slice_tmp_8" (.literal 0)] = .continue st0 := rfl
  have hp0 : lookupValue st0.bindings "p" = p := by
    dsimp only [st0, b0]
    rw [lookupValue_bindValue_ne _ "_verity_slice_tmp_8" "p" 0 (by decide)]
    rw [lookupValue_bindValue_ne _ "h" "p" 0 (by decide)]
    exact hp
  have ht0 : lookupValue st0.bindings "t" = t := by
    dsimp only [st0, b0]
    rw [lookupValue_bindValue_ne _ "_verity_slice_tmp_8" "t" 0 (by decide)]
    rw [lookupValue_bindValue_ne _ "h" "t" 0 (by decide)]
    exact ht
  have hbase0 : lookupValue st0.bindings "base" = base := by
    dsimp only [st0, b0]
    rw [lookupValue_bindValue_ne _ "_verity_slice_tmp_8" "base" 0 (by decide)]
    rw [lookupValue_bindValue_ne _ "h" "base" 0 (by decide)]
    exact hbase
  have hnotlt4 : ¬ (p < 4) := by omega
  have hevLt4 : evalExpr bridgeOracle [] st0 (.lt (.localVar "p") (.literal 4)) = some 0 := by
    simp only [evalExpr, hp0]
    rw [show wordNormalize 4 = 4 by rfl]
    simp [boolWord, hnotlt4]
  have hevCdl : evalExpr bridgeOracle [] st0 (.calldataload (.localVar "p")) = some leafWord := by
    simp [evalExpr, hp0, st0, leafWord]
  set st1 : DenoteState := { st0 with bindings := bindValue st0.bindings "_verity_slice_tmp_8" leafWord }
  have hite : execStmt bridgeOracle [] st0
      (.ite (.lt (.localVar "p") (.literal 4))
        [.assignVar "_verity_slice_tmp_8"
          (.bitOr (.shl (.mul (.literal 8) (.localVar "p")) (.calldataload (.literal 0)))
            (.shr (.mul (.literal 8) (.sub (.literal 4) (.localVar "p"))) (.calldataload (.literal 4))))]
        [.assignVar "_verity_slice_tmp_8" (.calldataload (.localVar "p"))]) = .continue st1 := by
    rw [execStmt, hevLt4]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [execStmtList, execStmt_assignVar_of_eval bridgeOracle [] st0 "_verity_slice_tmp_8"
      (.calldataload (.localVar "p")) leafWord hevCdl]
    rfl
  set wLeaf1 := st.world.writePhysicalMemoryValue 40 (Verity.Core.Uint256.ofNat leafWord)
  set wLeaf2 := wLeaf1.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat leafAdrs)
  set st2 : DenoteState := { st1 with world := wLeaf2 }
  have hmstore1 : execStmt bridgeOracle [] st1
      (.mstore (.literal 40) (.localVar "_verity_slice_tmp_8")) =
      .continue { st1 with world := wLeaf1 } := by
    have hev1 : evalExpr bridgeOracle [] st1 (.literal 40) = some 40 := rfl
    have hev2 : evalExpr bridgeOracle [] st1 (.localVar "_verity_slice_tmp_8") = some leafWord := by
      simp [evalExpr, st1, lookupValue_bindValue_eq]
    exact execStmt_mstore_of_eval bridgeOracle [] st1 (.literal 40) (.localVar "_verity_slice_tmp_8")
      40 leafWord hev1 hev2
  have ht1 : lookupValue st1.bindings "t" = t := by
    rw [lookupValue_bindValue_ne _ "_verity_slice_tmp_8" "t" _ (by decide)]; exact ht0
  have hbase1 : lookupValue st1.bindings "base" = base := by
    rw [lookupValue_bindValue_ne _ "_verity_slice_tmp_8" "base" _ (by decide)]; exact hbase0
  have hp1 : lookupValue st1.bindings "p" = p := by
    rw [lookupValue_bindValue_ne _ "_verity_slice_tmp_8" "p" _ (by decide)]; exact hp0
  have hmstore2 : execStmt bridgeOracle [] { st1 with world := wLeaf1 }
      (.mstore (.literal 8) (.bitOr (.localVar "base") (.localVar "t"))) = .continue st2 := by
    have hev1 : evalExpr bridgeOracle [] { st1 with world := wLeaf1 } (.literal 8) = some 8 := rfl
    have hev2 : evalExpr bridgeOracle [] { st1 with world := wLeaf1 }
        (.bitOr (.localVar "base") (.localVar "t")) = some leafAdrs := by
      simp [evalExpr, hbase1, ht1, leafAdrs]
    exact execStmt_mstore_of_eval bridgeOracle [] { st1 with world := wLeaf1 }
      (.literal 8) (.bitOr (.localVar "base") (.localVar "t")) 8 leafAdrs hev1 hev2
  have hpreStmts : execStmtList bridgeOracle [] st (exactForsBody.take 5) = .continue st2 := by
    have hsplit : exactForsBody.take 5 =
        [.letVar "h" (.literal 0), .letVar "_verity_slice_tmp_8" (.literal 0)] ++
        (exactForsBody.drop 2).take 3 := rfl
    rw [hsplit, execStmtList_append bridgeOracle [] st st0 _ _ hinit]
    change execStmtList bridgeOracle [] st0 [_, _, _] = _
    rw [execStmtList, hite]; dsimp only
    rw [execStmtList, hmstore1]; dsimp only
    rw [execStmtList, hmstore2]; rfl
  -- Leaf keccak256(0, 58)
  have hcohLeaf : Coherent wLeaf2 := coherent_writePhysicalMemoryValue wLeaf1 8 _
  have hleafEv : evalExpr bridgeOracle []
      { st2 with bindings := bindValue st2.bindings "b" (offsetSel t) }
      (.keccak256 (.literal 0) (.literal 58)) = some leafHash := by
    change some (bridgeOracle.keccakMemorySlice wLeaf2.memory (wordNormalize 0) (wordNormalize 58)) = _
    rw [show wordNormalize 0 = 0 by rfl, show wordNormalize 58 = 58 by rfl]
    rw [bridgeOracle_keccak_of_coherent wLeaf2 hcohLeaf 0 58]
    have hslice := forsLeaf_slice58_eq st.world leafWord leafAdrs
    dsimp only at hslice
    rw [hp8] at hslice
    dsimp only [wLeaf2, wLeaf1, leafHash, forsLeafWord]
    rw [hslice]
  -- Preserve P[0..8) and [0x60, ∞) across leaf writes
  have hp8_leaf : (wLeaf2.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 := by
    have hp := slice_writeWord_disjoint wLeaf1.byteMemory 8 0 8
      (valueWord (Verity.Core.Uint256.ofNat leafAdrs)) (by omega)
    have hp' := slice_writeWord_disjoint st.world.byteMemory 40 0 8
      (valueWord (Verity.Core.Uint256.ofNat leafWord)) (by omega)
    change ((wLeaf1.byteMemory.writeWord 8 _).slice 0 8).map _ = p8
    rw [hp]; change ((st.world.byteMemory.writeWord 40 _).slice 0 8).map _ = p8; rw [hp', hp8]
  have hwide_leaf : ∀ off n, 0x60 ≤ off → wLeaf2.byteMemory.slice off n = st.world.byteMemory.slice off n := by
    intro off n hwide
    have hw1 := slice_writeWord_disjoint wLeaf1.byteMemory 8 off n
      (valueWord (Verity.Core.Uint256.ofNat leafAdrs)) (by omega)
    have hw2 := slice_writeWord_disjoint st.world.byteMemory 40 off n
      (valueWord (Verity.Core.Uint256.ofNat leafWord)) (by omega)
    exact hw1.trans hw2
  -- First Merkle step (z = 0, pOff = 18)
  have hstep1 := exec_merkleStepStmts st2 "t" "b" (.keccak256 (.literal 0) (.literal 58))
    18 (1 * 2 ^ 32) t p base leafHash
    (by decide) (by decide) (by decide) (by decide)
    ht1 hp1 hbase1 htSmall (by omega) (by decide) (by decide) hleafEv
  dsimp only at hstep1
  set src := DynamicAbi.calldataPhysicalByte st.selector st.world.calldata
  set b := offsetSel t
  set w1 := wLeaf2.writePhysicalMemoryValue b (Verity.Core.Uint256.ofNat leafHash)
  set w2 := w1.copyPhysicalMemory src (98 - b) (p + 18) 18
  set adrs1 := pathAdrsWord base 1 (t / 2)
  set w3 := w2.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat adrs1)
  set st3 : DenoteState :=
    { st2 with
      world := w3
      bindings := bindValue (bindValue st2.bindings "b" b) "t" (t / 2) }
  have hp8_1 : (w3.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 := by
    have h := merkleStep_world_preserves_P0_8 wLeaf2 src t leafHash (p + 18) adrs1
    dsimp only at h; change (w3.byteMemory.slice 0 8).map _ = p8; rw [h, hp8_leaf]
  have hwide_1 : ∀ off n, 0x60 ≤ off → w3.byteMemory.slice off n = st.world.byteMemory.slice off n := by
    intro off n hwide
    exact (merkleStep_world_preserves_wideBuf wLeaf2 src t leafHash (p + 18) adrs1 off n hwide).trans
      (hwide_leaf off n hwide)
  have hcur1 : evalExpr bridgeOracle [] st3 (.keccak256 (.literal 0) (.literal 76)) =
      some (merkleStepWord p8 adrs1 t leafHash (srcBytes src (p + 18) 18)) :=
    eval_keccak76_after_merkleStep st2 src p8 t leafHash (p + 18) adrs1 hp8_leaf
  have ht3 : lookupValue st3.bindings "t" = t / 2 := lookupValue_bindValue_eq _ "t" _
  have hp3 : lookupValue st3.bindings "p" = p := by
    dsimp only [st3]
    rw [lookupValue_bindValue_ne _ "t" "p" _ (by decide)]
    rw [lookupValue_bindValue_ne _ "b" "p" _ (by decide)]
    exact hp1
  have hbase3 : lookupValue st3.bindings "base" = base := by
    dsimp only [st3]
    rw [lookupValue_bindValue_ne _ "t" "base" _ (by decide)]
    rw [lookupValue_bindValue_ne _ "b" "base" _ (by decide)]
    exact hbase1
  have hforsBNe : ∀ bn ∈ forsBRest, bn ≠ "t" ∧ bn ≠ "p" ∧ bn ≠ "base" := by decide
  obtain ⟨stTail, htail, hkeccakTail, hp8Tail, hwideTail, _, _⟩ :=
    exec_merkleTailSteps "t" p8 p base (by decide) (by decide) forsBRest 1 36 (t / 2)
      (merkleStepWord p8 adrs1 t leafHash (srcBytes src (p + 18) 18)) st3
      hforsBNe ht3 hp3 hbase3 (by omega)
      (by simp only [forsBRest, List.length_cons, List.length_nil]; omega)
      (by simp only [forsBRest, List.length_cons, List.length_nil]; decide)
      hp8_1 hcur1
  have hresEq :
      iterMerkleWord p8 (pathAdrsWord base) 1 (t / 2)
        (merkleStepWord p8 adrs1 t leafHash (srcBytes src (p + 18) 18))
        (sibList (DynamicAbi.calldataPhysicalByte st3.selector st3.world.calldata) p 36 forsBRest.length) =
      res := rfl
  rw [hresEq] at hkeccakTail
  have hassign := execStmt_assignVar_of_eval bridgeOracle [] stTail "h"
    (.keccak256 (.literal 0) (.literal 76)) res hkeccakTail
  set st4 : DenoteState := { stTail with bindings := bindValue stTail.bindings "h" res }
  have hvals : evalExprList bridgeOracle [] st4 [.localVar "h"] = some [res] := by
    simp [evalExprList, evalExpr, st4, lookupValue_bindValue_eq]
  have hret := execStmt_returnValues_of_eval bridgeOracle [] st4 [.localVar "h"] [res] hvals
  set stEnd : DenoteState :=
    { st4 with observedReturnWords := some [wordNormalize res], observedStop := false }
  refine ⟨stEnd, ?_, rfl, rfl, hp8Tail, fun off n hwide => (hwideTail off n hwide).trans (hwide_1 off n hwide)⟩
  have hsplitBody : exactForsBody =
      exactForsBody.take 5 ++
      (merkleStepStmts "t" "b" (.keccak256 (.literal 0) (.literal 58)) 18 (1 * 2 ^ 32) ++
        (merkleTailSteps "t" 1 36 forsBRest ++
          [.assignVar "h" (.keccak256 (.literal 0) (.literal 76)), .returnValues [.localVar "h"]])) := rfl
  rw [hsplitBody,
    execStmtList_append bridgeOracle [] st st2 _ _ hpreStmts,
    execStmtList_append bridgeOracle [] st2 st3 _ _ hstep1,
    execStmtList_append bridgeOracle [] st3 stTail _ _ htail]
  rw [execStmtList, hassign]
  dsimp only
  simp [execStmtList, hret, stEnd, st4]

end Bridge.SpecBridge.DenoteForsModel
