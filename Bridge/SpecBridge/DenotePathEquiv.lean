import Bridge.SpecBridge.DenoteChainEquiv
import Bridge.SpecBridge.MerkleStepSpec

/-!
# Compositional `Denote` Merkle Climb Equivalence (`Bridge.SpecBridge.DenotePathEquiv`)

Proves the exact `Denote.execStmtList` stepping lemma for the shared 5-statement Merkle climb
block used in `LeanSphincs.sol`'s `__yul_verify_path5`, `__yul_verify_path18`, and
`__yul_verify_fors`, together with `evalClimb` unfolding over `keccakFOracle`.
-/

namespace Bridge.SpecBridge.DenotePathEquiv

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.MerkleStepSpec Bridge.Frames.BitVecArithmetic Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- `0x28` if `e` is even, `0x3a` if `e` is odd. -/
def offsetSel (e : Nat) : Nat :=
  if e % 2 = 0 then 0x28 else 0x3a

theorem offsetSel_le (e : Nat) : offsetSel e ≤ 0x3a := by
  unfold offsetSel
  split <;> omega

/-- Evaluating `Uint256.byte (Uint256.and e 1) offsetTableWord` yields `offsetSel e`. -/
theorem eval_offsetSel (e : Nat) :
    (Verity.Core.Uint256.byte
      (Verity.Core.Uint256.ofNat (Verity.Core.Uint256.and (Verity.Core.Uint256.ofNat e) (Verity.Core.Uint256.ofNat 1)).val)
      (Verity.Core.Uint256.ofNat offsetTableWord)).val = offsetSel e := by
  have hand : (Verity.Core.Uint256.and (Verity.Core.Uint256.ofNat e) (Verity.Core.Uint256.ofNat 1)).val = e % 2 := by
    unfold Verity.Core.Uint256.and Verity.Core.Uint256.ofNat
    dsimp only
    have h1 : (1 : Nat) % Verity.Core.Uint256.modulus = 1 := by decide
    rw [h1]
    change ((e % Verity.Core.Uint256.modulus) &&& 1) % Verity.Core.Uint256.modulus = e % 2
    rw [Nat.and_one_is_mod]
    have hlt2 : (e % Verity.Core.Uint256.modulus) % 2 < Verity.Core.Uint256.modulus := by
      have : 2 < Verity.Core.Uint256.modulus := by decide
      omega
    rw [Nat.mod_eq_of_lt hlt2]
    have hmod : Verity.Core.Uint256.modulus = 2 * (2 ^ 255) := by decide
    rw [hmod]
    omega
  rw [hand]
  rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
  · simp only [offsetSel, h0, ↓reduceIte]; decide
  · simp only [offsetSel, h1, show (1 : Nat) ≠ 0 by omega, ↓reduceIte]; decide

/-- Lookup in `bindValue` for the same key returns the bound value. -/
theorem lookupValue_bindValue_eq (bindings : List (String × Nat)) (k : String) (v : Nat) :
    lookupValue (bindValue bindings k v) k = v := by
  simp [lookupValue, bindValue]

/-- Lookup in `bindValue` for a distinct key delegates to the underlying bindings. -/
theorem lookupValue_bindValue_ne (bindings : List (String × Nat)) (k1 k2 : String) (v : Nat)
    (hne : k1 ≠ k2) :
    lookupValue (bindValue bindings k1 v) k2 = lookupValue bindings k2 := by
  have hbeq : (k1 == k2) = false := beq_false_of_ne hne
  simp only [lookupValue, bindValue, List.find?_cons, hbeq, List.find?_filter]
  congr 1
  congr 1
  congr 1
  funext entry
  by_cases heq : entry.1 = k2
  · simp [heq, hne.symm]
  · simp [heq]

/-- The shared 5-statement Merkle climb block used in `path5`, `path18`, and `fors`. -/
def merkleStepStmts (idxVar bName : String) (valExpr : Expr) (pOff heightWord : Nat) : List Stmt :=
  [ .letVar bName (.byte (.bitAnd (.localVar idxVar) (.literal 1)) (.literal offsetTableWord))
  , .mstore (.localVar bName) valExpr
  , .calldatacopy (.sub (.literal 98) (.localVar bName)) (.add (.localVar "p") (.literal pOff)) (.literal 18)
  , .assignVar idxVar (.shr (.literal 1) (.localVar idxVar))
  , .mstore (.literal 8) (.bitOr (.bitOr (.localVar "base") (.literal heightWord)) (.localVar idxVar))
  ]

/-- Pure `Denote` stepping lemma for one 5-statement Merkle climb block. -/
theorem exec_merkleStepStmts
    (st : DenoteState) (idxVar bName : String) (valExpr : Expr)
    (pOff heightWord e p base val : Nat)
    (hneIdx : bName ≠ idxVar)
    (hneP : bName ≠ "p")
    (hneBase : bName ≠ "base")
    (hneIdxBase : idxVar ≠ "base")
    (he : lookupValue st.bindings idxVar = e)
    (hp : lookupValue st.bindings "p" = p)
    (hbase : lookupValue st.bindings "base" = base)
    (heSmall : e < Verity.Core.Uint256.modulus)
    (hpSum : p + pOff < Verity.Core.Uint256.modulus)
    (hpOffSmall : pOff < Verity.Core.Uint256.modulus)
    (hHeightSmall : heightWord < Verity.Core.Uint256.modulus)
    (hval : evalExpr bridgeOracle []
      { st with bindings := bindValue st.bindings bName (offsetSel e) } valExpr = some val) :
    let b := offsetSel e
    let st1 := { st with bindings := bindValue st.bindings bName b }
    let w1 := st.world.writePhysicalMemoryValue b (Verity.Core.Uint256.ofNat val)
    let w2 := w1.copyPhysicalMemory
      (DynamicAbi.calldataPhysicalByte st.selector st.world.calldata) (98 - b) (p + pOff) 18
    let eNext := e / 2
    let adrsWord := (Verity.Core.Uint256.or
      (Verity.Core.Uint256.ofNat (Verity.Core.Uint256.or (Verity.Core.Uint256.ofNat base) (Verity.Core.Uint256.ofNat heightWord)).val)
      (Verity.Core.Uint256.ofNat eNext)).val
    let w3 := w2.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat adrsWord)
    execStmtList bridgeOracle [] st (merkleStepStmts idxVar bName valExpr pOff heightWord) =
      .continue { st with
        world := w3
        bindings := bindValue st1.bindings idxVar eNext } := by
  intro b st1 w1 w2 eNext adrsWord w3
  have hTableNorm : wordNormalize offsetTableWord = offsetTableWord := by decide
  have hOneNorm : wordNormalize 1 = 1 := rfl
  have h98Norm : wordNormalize 98 = 98 := rfl
  have h18Norm : wordNormalize 18 = 18 := rfl
  have h8Norm : wordNormalize 8 = 8 := rfl
  have hpOffNorm : wordNormalize pOff = pOff := Nat.mod_eq_of_lt hpOffSmall
  have hHeightNorm : wordNormalize heightWord = heightWord := Nat.mod_eq_of_lt hHeightSmall
  have hev1 : evalExpr bridgeOracle [] st
      (.byte (.bitAnd (.localVar idxVar) (.literal 1)) (.literal offsetTableWord)) = some b := by
    simp only [evalExpr, he, hOneNorm, hTableNorm, Option.bind_eq_bind, Option.bind_some]
    exact congrArg some (eval_offsetSel e)
  have hstep1 := execStmt_letVar_of_eval bridgeOracle [] st bName
    (.byte (.bitAnd (.localVar idxVar) (.literal 1)) (.literal offsetTableWord)) b hev1
  have hbLookup : lookupValue st1.bindings bName = b := lookupValue_bindValue_eq st.bindings bName b
  have hev2a : evalExpr bridgeOracle [] st1 (.localVar bName) = some b := by
    simp [evalExpr, hbLookup]
  have hstep2 := execStmt_mstore_of_eval bridgeOracle [] st1 (.localVar bName) valExpr b val hev2a hval
  have hpLookup1 : lookupValue st1.bindings "p" = p := by
    rw [lookupValue_bindValue_ne st.bindings bName "p" b hneP, hp]
  have hev3a : evalExpr bridgeOracle [] { st1 with world := w1 } (.sub (.literal 98) (.localVar bName)) =
      some (98 - b) := by
    simp only [evalExpr, h98Norm, hbLookup, Option.bind_eq_bind, Option.bind_some]
    have hsub : (Verity.Core.Uint256.ofNat 98 - Verity.Core.Uint256.ofNat b).val = 98 - b := by
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · simp [b, offsetSel, h0]; decide
      · simp [b, offsetSel, h1]; decide
    exact congrArg some hsub
  have hev3b : evalExpr bridgeOracle [] { st1 with world := w1 } (.add (.localVar "p") (.literal pOff)) =
      some (p + pOff) := by
    simp only [evalExpr, hpLookup1, hpOffNorm, Option.bind_eq_bind, Option.bind_some]
    have hadd : (Verity.Core.Uint256.ofNat p + Verity.Core.Uint256.ofNat pOff).val = p + pOff := by
      change (Verity.Core.Uint256.add (Verity.Core.Uint256.ofNat p) (Verity.Core.Uint256.ofNat pOff)).val = p + pOff
      unfold Verity.Core.Uint256.add Verity.Core.Uint256.ofNat
      dsimp only
      have hpSmall : p < Verity.Core.Uint256.modulus := by omega
      rw [Nat.mod_eq_of_lt hpSmall, Nat.mod_eq_of_lt hpOffSmall, Nat.mod_eq_of_lt hpSum]
    exact congrArg some hadd
  have hev3c : evalExpr bridgeOracle [] { st1 with world := w1 } (.literal 18) = some 18 := rfl
  have hstep3 := execStmt_calldatacopy_of_eval bridgeOracle [] { st1 with world := w1 }
    (.sub (.literal 98) (.localVar bName)) (.add (.localVar "p") (.literal pOff)) (.literal 18)
    (98 - b) (p + pOff) 18 hev3a hev3b hev3c
  have heLookup1 : lookupValue st1.bindings idxVar = e := by
    rw [lookupValue_bindValue_ne st.bindings bName idxVar b hneIdx, he]
  have hev4 : evalExpr bridgeOracle [] { st1 with world := w2 } (.shr (.literal 1) (.localVar idxVar)) =
      some eNext := by
    simp only [evalExpr, hOneNorm, heLookup1, Option.bind_eq_bind, Option.bind_some]
    have hshr : (Verity.Core.Uint256.shr (Verity.Core.Uint256.ofNat 1) (Verity.Core.Uint256.ofNat e)).val = e / 2 := by
      unfold Verity.Core.Uint256.shr Verity.Core.Uint256.ofNat
      dsimp only
      have h1lt : 1 < Verity.Core.Uint256.modulus := by decide
      rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt heSmall]
      simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : e / 2 < Verity.Core.Uint256.modulus)]
    exact congrArg some hshr
  have hstep4 := execStmt_assignVar_of_eval bridgeOracle [] { st1 with world := w2 }
    idxVar (.shr (.literal 1) (.localVar idxVar)) eNext hev4
  let st4 := { st1 with world := w2, bindings := bindValue st1.bindings idxVar eNext }
  have hbaseLookup4 : lookupValue st4.bindings "base" = base := by
    rw [lookupValue_bindValue_ne st1.bindings idxVar "base" eNext hneIdxBase]
    rw [lookupValue_bindValue_ne st.bindings bName "base" b hneBase, hbase]
  have heLookup4 : lookupValue st4.bindings idxVar = eNext :=
    lookupValue_bindValue_eq st1.bindings idxVar eNext
  have hev5a : evalExpr bridgeOracle [] st4 (.literal 8) = some 8 := rfl
  have hev5b : evalExpr bridgeOracle [] st4
      (.bitOr (.bitOr (.localVar "base") (.literal heightWord)) (.localVar idxVar)) = some adrsWord := by
    simp only [evalExpr, hbaseLookup4, hHeightNorm, heLookup4, Option.bind_eq_bind, Option.bind_some]
    rfl
  have hstep5 := execStmt_mstore_of_eval bridgeOracle [] st4
    (.literal 8) (.bitOr (.bitOr (.localVar "base") (.literal heightWord)) (.localVar idxVar))
    8 adrsWord hev5a hev5b
  unfold merkleStepStmts
  rw [execStmtList, hstep1]; dsimp only
  rw [execStmtList, hstep2]; dsimp only
  rw [execStmtList, hstep3]; dsimp only
  have hst3eq :
      { st1 with
        world := w1.copyPhysicalMemory (DynamicAbi.calldataPhysicalByte st1.selector w1.calldata) (98 - b) (p + pOff) 18 } =
      { st1 with world := w2 } := rfl
  rw [hst3eq, execStmtList, hstep4]; dsimp only
  rw [execStmtList, hstep5]; rfl

/-- Pure unfolding of `evalClimb` on an empty path. -/
theorem evalClimb_nil (node : Nat → Nat → Bytes → Perm Bytes) (val : Bytes) (index : Nat) :
    evalClimb node val index [] = val := rfl

end Bridge.SpecBridge.DenotePathEquiv
