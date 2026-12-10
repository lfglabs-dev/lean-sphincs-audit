import Bridge.Model.ImportedLeanSphincs
import Bridge.SpecBridge.DenotePathLoop

/-!
# Literal Imported `__yul_verify_path5` & `__yul_verify_path18` `Denote` Equivalence (`Bridge.SpecBridge.DenotePathModel`)

Connects the **literal** `__yul_verify_path5` and `__yul_verify_path18` `FunctionSpec`s imported
from unmodified `LeanSphincs.sol` (`Bridge.Model.model`) directly to `leanSphincs.Spec.climb`
over `keccakFOracle`:
1. `importedPath5Body_eq` & `importedPath18Body_eq`: kernel `rfl` proofs matching both literal
   imported function bodies against `merklePathBody`.
2. `exec_merkleTailSteps`: unified inductive stepping theorem over any number of chained
   `merkleStepStmts` using `Expr.keccak256 (.literal 0) (.literal 76)`.
3. `exec_merklePathBody` & `exec_merklePathBody_eq_evalClimb`: full end-to-end `Denote`
   equivalence for both `__yul_verify_path5` (height 5) and `__yul_verify_path18` (height 18),
   preserving `[0, 8)` and `[0x60, ∞)`.
-/

namespace Bridge.SpecBridge.DenotePathModel

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.DenoteChainFull Bridge.SpecBridge.DenotePathEquiv
open Bridge.SpecBridge.DenotePathFull Bridge.SpecBridge.DenotePathLoop
open Bridge.SpecBridge.MerkleStepSpec Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- Chained Merkle climb statements starting at step `z` (for `bName :: rest`), where each step
    reads the previous 76-byte Keccak digest from `[0, 76)`. -/
def merkleTailSteps (idxVar : String) : Nat → Nat → List String → List Stmt
  | _, _, [] => []
  | z, pOff, bName :: rest =>
      merkleStepStmts idxVar bName (.keccak256 (.literal 0) (.literal 76)) pOff ((z + 1) * 2 ^ 32) ++
        merkleTailSteps idxVar (z + 1) (pOff + 18) rest

/-- Full structured body of `__yul_verify_path5` / `__yul_verify_path18`. -/
def merklePathBody (hVar : String) (bFirst : String) (bRest : List String) : List Stmt :=
  [ .letVar hVar (.literal 0) ] ++
  merkleStepStmts "e" bFirst (.localVar "h0") 0 (1 * 2 ^ 32) ++
  merkleTailSteps "e" 1 18 bRest ++
  [ .assignVar hVar (.keccak256 (.literal 0) (.literal 76))
  , .returnValues [.localVar hVar]
  ]

def path5BRest : List String := ["b_11", "b_12", "b_13", "b_14"]

def path18BRest : List String :=
  [ "b_16", "b_17", "b_18", "b_19", "b_20", "b_21", "b_22", "b_23", "b_24"
  , "b_25", "b_26", "b_27", "b_28", "b_29", "b_30", "b_31", "b_32" ]

def importedPath5Fn : Option FunctionSpec :=
  Bridge.Model.model.functions.find? (fun f => f.name == "__yul_verify_path5")

def importedPath18Fn : Option FunctionSpec :=
  Bridge.Model.model.functions.find? (fun f => f.name == "__yul_verify_path18")

/-- Kernel-verified `rfl` proof matching the literal `__yul_verify_path5` body. -/
theorem importedPath5Body_eq :
    importedPath5Fn.map (·.body) = some (merklePathBody "h_39" "b_10" path5BRest) := by
  rfl

/-- Kernel-verified `rfl` proof matching the literal `__yul_verify_path18` body. -/
theorem importedPath18Body_eq :
    importedPath18Fn.map (·.body) = some (merklePathBody "h_40" "b_15" path18BRest) := by
  rfl

/-- ADRS word computed by `(base | (h * 2^32)) | idx` in `Uint256`. -/
def pathAdrsWord (base h idx : Nat) : Nat :=
  (Verity.Core.Uint256.or
    (Verity.Core.Uint256.ofNat
      (Verity.Core.Uint256.or (Verity.Core.Uint256.ofNat base)
        (Verity.Core.Uint256.ofNat (h * 2 ^ 32))).val)
    (Verity.Core.Uint256.ofNat idx)).val

/-- Extract `n` consecutive 18-byte siblings from `src` starting at `p + pOff`. -/
def sibList (src : Nat → Byte) (p : Nat) : Nat → Nat → List Bytes
  | _, 0 => []
  | pOff, n + 1 => srcBytes src (p + pOff) 18 :: sibList src p (pOff + 18) n

/-- Unified inductive stepping theorem for `merkleTailSteps`: starting from a state whose
    `keccak256(0, 76)` evaluates to `curVal`, executing `merkleTailSteps` produces a final state
    whose `keccak256(0, 76)` evaluates to `iterMerkleWord p8 (pathAdrsWord base) z e curVal sibs`,
    while preserving `[0, 8)` and `[0x60, ∞)`. -/
theorem exec_merkleTailSteps
    (idxVar : String) (p8 : Bytes) (p base : Nat)
    (hneIdxBase : idxVar ≠ "base")
    (hneIdxP : idxVar ≠ "p") :
    ∀ (bNames : List String) (z pOff e curVal : Nat) (st : DenoteState),
      (∀ b ∈ bNames, b ≠ idxVar ∧ b ≠ "p" ∧ b ≠ "base") →
      lookupValue st.bindings idxVar = e →
      lookupValue st.bindings "p" = p →
      lookupValue st.bindings "base" = base →
      e < Verity.Core.Uint256.modulus →
      p + pOff + 18 * bNames.length < Verity.Core.Uint256.modulus →
      (z + bNames.length) * 2 ^ 32 < Verity.Core.Uint256.modulus →
      (st.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 →
      evalExpr bridgeOracle [] st (.keccak256 (.literal 0) (.literal 76)) = some curVal →
      ∃ stFinal : DenoteState,
        execStmtList bridgeOracle [] st (merkleTailSteps idxVar z pOff bNames) = .continue stFinal ∧
        evalExpr bridgeOracle [] stFinal (.keccak256 (.literal 0) (.literal 76)) =
          some (iterMerkleWord p8 (pathAdrsWord base) z e curVal
            (sibList (DynamicAbi.calldataPhysicalByte st.selector st.world.calldata) p pOff bNames.length)) ∧
        (stFinal.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
        (∀ off n, 0x60 ≤ off → stFinal.world.byteMemory.slice off n = st.world.byteMemory.slice off n) ∧
        stFinal.selector = st.selector ∧
        stFinal.world.calldata = st.world.calldata
  | [], z, pOff, e, curVal, st, _, _, _, _, _, _, _, hp8, hcur =>
      ⟨st, by simp [merkleTailSteps, execStmtList], by simpa [sibList, iterMerkleWord] using hcur,
        hp8, fun _ _ _ => rfl, rfl, rfl⟩
  | bName :: rest, z, pOff, e, curVal, st, hbNames, he, hp, hbase, heSmall, hpBound, hzBound, hp8, hcur => by
      have hb0 := hbNames bName (List.mem_cons_self ..)
      have hbRest : ∀ b ∈ rest, b ≠ idxVar ∧ b ≠ "p" ∧ b ≠ "base" :=
        fun b hb => hbNames b (List.mem_cons_of_mem _ hb)
      have hcur1 : evalExpr bridgeOracle []
          { st with bindings := bindValue st.bindings bName (offsetSel e) }
          (.keccak256 (.literal 0) (.literal 76)) = some curVal := hcur
      have hstep := exec_merkleStepStmts st idxVar bName (.keccak256 (.literal 0) (.literal 76))
        pOff ((z + 1) * 2 ^ 32) e p base curVal
        hb0.1 hb0.2.1 hb0.2.2 hneIdxBase he hp hbase heSmall
        (by simp only [List.length_cons] at hpBound; omega)
        (by simp only [List.length_cons] at hpBound; omega)
        (by simp only [List.length_cons] at hzBound
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hzBound)
        hcur1
      dsimp only at hstep
      set src := DynamicAbi.calldataPhysicalByte st.selector st.world.calldata
      set b := offsetSel e
      set w1 := st.world.writePhysicalMemoryValue b (Verity.Core.Uint256.ofNat curVal)
      set w2 := w1.copyPhysicalMemory src (98 - b) (p + pOff) 18
      set adrsW := pathAdrsWord base (z + 1) (e / 2)
      set w3 := w2.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat adrsW)
      set stNext : DenoteState :=
        { st with
          world := w3
          bindings := bindValue (bindValue st.bindings bName b) idxVar (e / 2) }
      have hp8Next : (w3.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 := by
        have hp := merkleStep_world_preserves_P0_8 st.world src e curVal (p + pOff) adrsW
        dsimp only at hp
        change (w3.byteMemory.slice 0 8).map _ = p8
        rw [hp, hp8]
      have hwideNext : ∀ off n, 0x60 ≤ off → w3.byteMemory.slice off n = st.world.byteMemory.slice off n := by
        intro off n hwide
        exact merkleStep_world_preserves_wideBuf st.world src e curVal (p + pOff) adrsW off n hwide
      have hcurNext : evalExpr bridgeOracle [] stNext (.keccak256 (.literal 0) (.literal 76)) =
          some (merkleStepWord p8 adrsW e curVal (srcBytes src (p + pOff) 18)) := by
        exact eval_keccak76_after_merkleStep st src p8 e curVal (p + pOff) adrsW hp8
      have heNext : lookupValue stNext.bindings idxVar = e / 2 :=
        lookupValue_bindValue_eq _ idxVar (e / 2)
      have hpNext : lookupValue stNext.bindings "p" = p := by
        dsimp only [stNext]
        rw [lookupValue_bindValue_ne _ idxVar "p" _ hneIdxP]
        rw [lookupValue_bindValue_ne _ bName "p" _ hb0.2.1]
        exact hp
      have hbaseNext : lookupValue stNext.bindings "base" = base := by
        dsimp only [stNext]
        rw [lookupValue_bindValue_ne _ idxVar "base" _ hneIdxBase]
        rw [lookupValue_bindValue_ne _ bName "base" _ hb0.2.2]
        exact hbase
      have hcdEq : stNext.world.calldata = st.world.calldata := rfl
      have hselEq : stNext.selector = st.selector := rfl
      obtain ⟨stFinal, hrest, hkeccakFinal, hp8Final, hwideFinal, hselFinal, hcdFinal⟩ :=
        exec_merkleTailSteps idxVar p8 p base hneIdxBase hneIdxP rest (z + 1) (pOff + 18) (e / 2)
          (merkleStepWord p8 adrsW e curVal (srcBytes src (p + pOff) 18)) stNext
          hbRest heNext hpNext hbaseNext
          (by omega)
          (by simp only [List.length_cons] at hpBound; omega)
          (by simp only [List.length_cons] at hzBound; rwa [show z + 1 + rest.length = z + (rest.length + 1) by omega])
          hp8Next hcurNext
      refine ⟨stFinal, ?_, ?_, hp8Final, fun off n hwide => (hwideFinal off n hwide).trans (hwideNext off n hwide),
        hselFinal.trans hselEq, hcdFinal.trans hcdEq⟩
      · unfold merkleTailSteps
        rw [execStmtList_append bridgeOracle [] st stNext _ _ hstep]
        exact hrest
      · simp only [List.length_cons, sibList, iterMerkleWord]
        simpa only [hselEq, hcdEq, src, adrsW] using hkeccakFinal

/-- **Unified Literal-Model Path Theorem** (applies directly to both `__yul_verify_path5` and
    `__yul_verify_path18`): executing `merklePathBody hVar bFirst bRest` returns
    `iterMerkleWord p8 (pathAdrsWord base) 0 e h0 sibs` while preserving `[0, 8)` and `[0x60, ∞)`. -/
theorem exec_merklePathBody
    (hVar bFirst : String) (bRest : List String)
    (p8 : Bytes) (h0 e p base : Nat) (st : DenoteState)
    (hVarNe : hVar ≠ "e" ∧ hVar ≠ "p" ∧ hVar ≠ "base" ∧ hVar ≠ "h0")
    (hbFirstNe : bFirst ≠ "e" ∧ bFirst ≠ "p" ∧ bFirst ≠ "base" ∧ bFirst ≠ "h0")
    (hbRestNe : ∀ b ∈ bRest, b ≠ "e" ∧ b ≠ "p" ∧ b ≠ "base")
    (hh0 : lookupValue st.bindings "h0" = h0)
    (he : lookupValue st.bindings "e" = e)
    (hp : lookupValue st.bindings "p" = p)
    (hbase : lookupValue st.bindings "base" = base)
    (heSmall : e < Verity.Core.Uint256.modulus)
    (hpBound : p + 18 * (bRest.length + 1) < Verity.Core.Uint256.modulus)
    (hzBound : (bRest.length + 1) * 2 ^ 32 < Verity.Core.Uint256.modulus)
    (hp8 : (st.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8) :
    let sibs := sibList (DynamicAbi.calldataPhysicalByte st.selector st.world.calldata) p 0 (bRest.length + 1)
    let res := iterMerkleWord p8 (pathAdrsWord base) 0 e h0 sibs
    ∃ stFinal : DenoteState,
      execStmtList bridgeOracle [] st (merklePathBody hVar bFirst bRest) = .stop stFinal ∧
      stFinal.observedReturnWords = some [wordNormalize res] ∧
      stFinal.observedStop = false ∧
      (stFinal.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
      (∀ off n, 0x60 ≤ off → stFinal.world.byteMemory.slice off n = st.world.byteMemory.slice off n) := by
  intro sibs res
  set st0 : DenoteState := { st with bindings := bindValue st.bindings hVar 0 }
  have hinit : execStmtList bridgeOracle [] st [.letVar hVar (.literal 0)] = .continue st0 := rfl
  have he0 : lookupValue st0.bindings "e" = e := by
    rw [lookupValue_bindValue_ne _ hVar "e" 0 hVarNe.1]; exact he
  have hp0 : lookupValue st0.bindings "p" = p := by
    rw [lookupValue_bindValue_ne _ hVar "p" 0 hVarNe.2.1]; exact hp
  have hbase0 : lookupValue st0.bindings "base" = base := by
    rw [lookupValue_bindValue_ne _ hVar "base" 0 hVarNe.2.2.1]; exact hbase
  have hh0_1 : evalExpr bridgeOracle []
      { st0 with bindings := bindValue st0.bindings bFirst (offsetSel e) } (.localVar "h0") = some h0 := by
    simp only [evalExpr]
    rw [lookupValue_bindValue_ne _ bFirst "h0" _ hbFirstNe.2.2.2]
    rw [lookupValue_bindValue_ne _ hVar "h0" _ hVarNe.2.2.2]
    rw [hh0]
  have hstep1 := exec_merkleStepStmts st0 "e" bFirst (.localVar "h0") 0 (1 * 2 ^ 32)
    e p base h0 hbFirstNe.1 hbFirstNe.2.1 hbFirstNe.2.2.1 (by decide)
    he0 hp0 hbase0 heSmall (by omega) (by decide) (by decide) hh0_1
  dsimp only at hstep1
  set src := DynamicAbi.calldataPhysicalByte st.selector st.world.calldata
  set b := offsetSel e
  set w1 := st.world.writePhysicalMemoryValue b (Verity.Core.Uint256.ofNat h0)
  set w2 := w1.copyPhysicalMemory src (98 - b) (p + 0) 18
  set adrs1 := pathAdrsWord base 1 (e / 2)
  set w3 := w2.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat adrs1)
  set st1 : DenoteState :=
    { st0 with
      world := w3
      bindings := bindValue (bindValue st0.bindings bFirst b) "e" (e / 2) }
  have hp8_1 : (w3.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 := by
    have hp := merkleStep_world_preserves_P0_8 st.world src e h0 (p + 0) adrs1
    dsimp only at hp
    change (w3.byteMemory.slice 0 8).map _ = p8
    rw [hp, hp8]
  have hwide_1 : ∀ off n, 0x60 ≤ off → w3.byteMemory.slice off n = st.world.byteMemory.slice off n := by
    intro off n hwide
    exact merkleStep_world_preserves_wideBuf st.world src e h0 (p + 0) adrs1 off n hwide
  have hcur1 : evalExpr bridgeOracle [] st1 (.keccak256 (.literal 0) (.literal 76)) =
      some (merkleStepWord p8 adrs1 e h0 (srcBytes src (p + 0) 18)) :=
    eval_keccak76_after_merkleStep st0 src p8 e h0 (p + 0) adrs1 hp8
  have he1 : lookupValue st1.bindings "e" = e / 2 := lookupValue_bindValue_eq _ "e" _
  have hp1 : lookupValue st1.bindings "p" = p := by
    dsimp only [st1]
    rw [lookupValue_bindValue_ne _ "e" "p" _ (by decide)]
    rw [lookupValue_bindValue_ne _ bFirst "p" _ hbFirstNe.2.1]
    exact hp0
  have hbase1 : lookupValue st1.bindings "base" = base := by
    dsimp only [st1]
    rw [lookupValue_bindValue_ne _ "e" "base" _ (by decide)]
    rw [lookupValue_bindValue_ne _ bFirst "base" _ hbFirstNe.2.2.1]
    exact hbase0
  obtain ⟨stTail, htail, hkeccakTail, hp8Tail, hwideTail, _, _⟩ :=
    exec_merkleTailSteps "e" p8 p base (by decide) (by decide) bRest 1 18 (e / 2)
      (merkleStepWord p8 adrs1 e h0 (srcBytes src (p + 0) 18)) st1
      hbRestNe he1 hp1 hbase1 (by omega)
      (by omega)
      (by rwa [show 1 + bRest.length = bRest.length + 1 by omega])
      hp8_1 hcur1
  have hresEq :
      iterMerkleWord p8 (pathAdrsWord base) 1 (e / 2)
        (merkleStepWord p8 adrs1 e h0 (srcBytes src (p + 0) 18))
        (sibList (DynamicAbi.calldataPhysicalByte st1.selector st1.world.calldata) p 18 bRest.length) =
      res := rfl
  rw [hresEq] at hkeccakTail
  have hassign := execStmt_assignVar_of_eval bridgeOracle [] stTail hVar
    (.keccak256 (.literal 0) (.literal 76)) res hkeccakTail
  set st2 : DenoteState := { stTail with bindings := bindValue stTail.bindings hVar res }
  have hvals : evalExprList bridgeOracle [] st2 [.localVar hVar] = some [res] := by
    simp [evalExprList, evalExpr, st2, lookupValue_bindValue_eq]
  have hret := execStmt_returnValues_of_eval bridgeOracle [] st2 [.localVar hVar] [res] hvals
  set stEnd : DenoteState :=
    { st2 with observedReturnWords := some [wordNormalize res], observedStop := false }
  refine ⟨stEnd, ?_, rfl, rfl, hp8Tail, fun off n hwide => (hwideTail off n hwide).trans (hwide_1 off n hwide)⟩
  unfold merklePathBody
  rw [List.append_assoc, List.append_assoc,
    execStmtList_append bridgeOracle [] st st0 _ _ hinit,
    execStmtList_append bridgeOracle [] st0 st1 _ _ hstep1,
    execStmtList_append bridgeOracle [] st1 stTail _ _ htail]
  rw [execStmtList, hassign]
  dsimp only
  simp [execStmtList, hret, stEnd, st2]

end Bridge.SpecBridge.DenotePathModel
