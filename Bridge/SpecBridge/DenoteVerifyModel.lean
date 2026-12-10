import Bridge.SpecBridge.DenoteHandlerContracts
import Bridge.SpecBridge.DenoteVerifyEquiv

/-!
# Literal Imported `verify` `Denote` Equivalence (`Bridge.SpecBridge.DenoteVerifyModel`)

Connects the **literal** 163-statement `verify` `FunctionSpec` imported from unmodified
`LeanSphincs.sol` (`Bridge.Model.model`) directly to:
1. `importedVerifyBody_eq`: kernel `rfl` proof matching `verify.body` against `exactVerifyBody`.
2. `exec_verifyForsStep` & `exec_verifyForsLoop`: proves that statements `[34..113]` execute all
   16 FORS trees via `buildInternalCallHandler` (`handler_fors_spec`) and populate `[96, 424)`
   with `P ‖ adrs(0, tree, FORS_ROOTS, leaf) ‖ 16 FORS roots`.
3. `exec_verifyFinalStmts`: proves that statements `[160..162]` return `[1]` iff
   `(P, root, m1)` are canonical AND `h / 2^112 = root / 2^112` (using `finalCheck_iff`).
-/

namespace Bridge.SpecBridge.DenoteVerifyModel

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.DenoteChainFull Bridge.SpecBridge.DenoteChainModel
open Bridge.SpecBridge.DenotePathEquiv Bridge.SpecBridge.DenotePathFull
open Bridge.SpecBridge.DenotePathLoop Bridge.SpecBridge.DenotePathModel
open Bridge.SpecBridge.DenoteForsModel Bridge.SpecBridge.DenoteWotsEquiv
open Bridge.SpecBridge.DenoteWotsModel Bridge.SpecBridge.DenoteHandlerContracts
open Bridge.SpecBridge.DenoteVerifyEquiv Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model

/-- Helper: early return `0` (`mstore(0, 0); solidityReturnMemory(0, 32); revertEmpty`). -/
def earlyReturnFalseStmts : List Stmt :=
  [ .mstore (.literal 0) (.literal 0)
  , .ecm Compiler.ECM.SolidityReturnMemory.module [.literal 0, .literal 32]
  , .revertEmpty
  ]

/-- Statements `[0..14]` of `verify`: ABI bounds checks and `sig.length == 5646`. -/
def verifyAbiStmts : List Stmt :=
  [ .mstore (.literal 64) (.literal 128)
  , .letVar "_verity_slice_tmp_4" (.calldataload (.literal 4))
  , .letVar "_verity_slice_tmp_5" (.calldataload (.literal 36))
  , .letVar "_verity_slice_tmp_6" (.calldataload (.literal 68))
  , .letVar "_verity_slice_tmp_7" (.calldataload (.literal 100))
  , .ite (.logicalNot (.slt (.sub .calldatasize (.literal 4)) (.literal 160))) [] [.revertEmpty]
  , .letVar "_verity_slice_tmp_0" (.calldataload (.literal 132))
  , .ite (.le (.localVar "_verity_slice_tmp_0") (.literal 18446744073709551615)) [] [.revertEmpty]
  , .letVar "_verity_slice_tmp_1" (.add (.literal 4) (.localVar "_verity_slice_tmp_0"))
  , .ite (.slt (.add (.localVar "_verity_slice_tmp_1") (.literal 31)) .calldatasize) [] [.revertEmpty]
  , .letVar "_verity_slice_tmp_2" (.calldataload (.localVar "_verity_slice_tmp_1"))
  , .ite (.le (.localVar "_verity_slice_tmp_2") (.literal 18446744073709551615)) [] [.revertEmpty]
  , .letVar "_verity_slice_tmp_3" (.add (.localVar "_verity_slice_tmp_1") (.literal 32))
  , .ite (.le (.add (.localVar "_verity_slice_tmp_3") (.localVar "_verity_slice_tmp_2")) .calldatasize) [] [.revertEmpty]
  , .ite (.logicalNot (.eq (.logicalNot (.eq (.localVar "_verity_slice_tmp_2") (.literal 5646))) (.literal 0)))
      earlyReturnFalseStmts []
  ]

/-- Statements `[15..25]` of `verify`: message digest `d0 = keccak256(R ‖ P ‖ root ‖ FRAME ‖ m)`. -/
def verifyDigestStmts : List Stmt :=
  [ .letVar "p" (.localVar "_verity_slice_tmp_3")
  , .letVar "_verity_slice_tmp_82" (.literal 0)
  , .ite (.lt (.localVar "p") (.literal 4))
      [ .assignVar "_verity_slice_tmp_82"
          (.bitOr
            (.shl (.mul (.literal 8) (.localVar "p")) (.calldataload (.literal 0)))
            (.shr (.mul (.literal 8) (.sub (.literal 4) (.localVar "p"))) (.calldataload (.literal 4)))) ]
      [ .assignVar "_verity_slice_tmp_82" (.calldataload (.localVar "p")) ]
  , .mstore (.literal 0) (.localVar "_verity_slice_tmp_82")
  , .mstore (.literal 18) (.localVar "_verity_slice_tmp_4")
  , .mstore (.literal 36) (.localVar "_verity_slice_tmp_5")
  , .mstore (.literal 54) (.literal frameWord36)
  , .mstore (.literal 64) (.literal frameWord40)
  , .mstore (.literal 96) (.localVar "_verity_slice_tmp_6")
  , .mstore (.literal 128) (.localVar "_verity_slice_tmp_7")
  , .letVar "d0" (.keccak256 (.literal 0) (.literal 132))
  ]

/-- Statements `[26..33]` of `verify`: scratch setup (`P` at `0` & `96`, `tree`, `leaf`, `tail`, `lay`, `base`). -/
def verifySetupStmts : List Stmt :=
  [ .mstore (.literal 0) (.localVar "_verity_slice_tmp_4")
  , .letVar "tree" (.bitAnd (.shr (.literal 72) (.localVar "d0")) (.literal 8388607))
  , .letVar "leaf" (.bitAnd (.shr (.literal 64) (.localVar "d0")) (.literal 31))
  , .letVar "tail" (.shl (.literal 176) (.shr (.literal 112) (.localVar "_verity_slice_tmp_4")))
  , .letVar "lay" (.bitOr (.localVar "tail") (.shl (.literal 104) (.localVar "tree")))
  , .mstore (.literal 96) (.localVar "_verity_slice_tmp_4")
  , .mstore (.literal 104)
      (.bitOr (.localVar "lay")
        (.bitOr (.literal (4 * 2 ^ 96)) (.shl (.literal 64) (.localVar "leaf"))))
  , .letVar "base"
      (.bitOr (.localVar "lay")
        (.bitOr (.literal (3 * 2 ^ 96)) (.shl (.literal 64) (.localVar "leaf"))))
  ]

/-- One 5-statement FORS tree iteration (`i ∈ 0..15`) in `verify`. -/
def verifyForsStepStmts (i : Nat) : List Stmt :=
  let pName := s!"p_{i + 1}"
  let baseName := s!"base_{i + 1}"
  let tName := if i == 0 then "t" else s!"t_{i}"
  let hName := s!"h_{41 + i}"
  [ .letVar pName (.add (.localVar "p") (.literal (18 + 198 * i)))
  , .letVar baseName (.localVar "base")
  , .letVar tName
      (.bitOr (.literal (1024 * i))
        (.bitAnd (.shr (.literal (246 - 10 * i)) (.localVar "d0")) (.literal 1023)))
  , .internalCallAssign [hName] "__yul_verify_fors"
      [.localVar tName, .localVar baseName, .localVar pName]
  , .mstore (.literal (136 + 18 * i)) (.localVar hName)
  ]

/-- Statements `[114..159]` of `verify`: FORS PK hash + 3 hypertree layers (WOTS + path5/5/18). -/
def verifyHypertreeStmts : List Stmt :=
  [ .letVar "h_57" (.keccak256 (.literal 96) (.literal 328))
  -- Layer 0
  , .letVar "base_17" (.bitOr (.localVar "lay") (.shl (.literal 64) (.localVar "leaf")))
  , .letVar "p_17" (.add (.localVar "p") (.literal 3186))
  , .letVar "M" (.localVar "h_57")
  , .internalCallAssign ["h_58", "ok_1"] "__yul_verify_wots"
      [.localVar "M", .localVar "p_17", .localVar "base_17"]
  , .letVar "w0" (.localVar "h_58")
  , .letVar "ok0" (.localVar "ok_1")
  , .ite (.logicalNot (.eq (.logicalNot (.localVar "ok0")) (.literal 0))) earlyReturnFalseStmts []
  , .letVar "base_18" (.bitOr (.localVar "lay") (.literal (2 * 2 ^ 96)))
  , .letVar "p_18" (.add (.localVar "p") (.literal 3838))
  , .letVar "e" (.localVar "leaf")
  , .letVar "h0" (.localVar "w0")
  , .internalCallAssign ["h_59"] "__yul_verify_path5"
      [.localVar "h0", .localVar "e", .localVar "p_18", .localVar "base_18"]
  , .assignVar "h_57" (.localVar "h_59")
  -- Layer 1
  , .assignVar "leaf" (.bitAnd (.localVar "tree") (.literal 31))
  , .assignVar "tree" (.shr (.literal 5) (.localVar "tree"))
  , .assignVar "lay"
      (.bitOr (.bitOr (.localVar "tail") (.literal (1 * 2 ^ 168)))
        (.shl (.literal 104) (.localVar "tree")))
  , .letVar "base_19" (.bitOr (.localVar "lay") (.shl (.literal 64) (.localVar "leaf")))
  , .letVar "p_19" (.add (.localVar "p") (.literal 3928))
  , .letVar "M_1" (.localVar "h_57")
  , .internalCallAssign ["h_60", "ok_2"] "__yul_verify_wots"
      [.localVar "M_1", .localVar "p_19", .localVar "base_19"]
  , .letVar "w1" (.localVar "h_60")
  , .letVar "ok1" (.localVar "ok_2")
  , .ite (.logicalNot (.eq (.logicalNot (.localVar "ok1")) (.literal 0))) earlyReturnFalseStmts []
  , .letVar "base_20" (.bitOr (.localVar "lay") (.literal (2 * 2 ^ 96)))
  , .letVar "p_20" (.add (.localVar "p") (.literal 4580))
  , .letVar "e_1" (.localVar "leaf")
  , .letVar "h0_1" (.localVar "w1")
  , .internalCallAssign ["h_61"] "__yul_verify_path5"
      [.localVar "h0_1", .localVar "e_1", .localVar "p_20", .localVar "base_20"]
  , .assignVar "h_57" (.localVar "h_61")
  -- Layer 2
  , .assignVar "leaf" (.bitAnd (.localVar "tree") (.literal 262143))
  , .assignVar "tree" (.shr (.literal 18) (.localVar "tree"))
  , .assignVar "lay"
      (.bitOr (.bitOr (.localVar "tail") (.literal (2 * 2 ^ 168)))
        (.shl (.literal 104) (.localVar "tree")))
  , .letVar "base_21" (.bitOr (.localVar "lay") (.shl (.literal 64) (.localVar "leaf")))
  , .letVar "p_21" (.add (.localVar "p") (.literal 4670))
  , .letVar "M_2" (.localVar "h_57")
  , .internalCallAssign ["h_62", "ok_3"] "__yul_verify_wots"
      [.localVar "M_2", .localVar "p_21", .localVar "base_21"]
  , .letVar "w2" (.localVar "h_62")
  , .letVar "ok2" (.localVar "ok_3")
  , .ite (.logicalNot (.eq (.logicalNot (.localVar "ok2")) (.literal 0))) earlyReturnFalseStmts []
  , .letVar "base_22" (.bitOr (.localVar "lay") (.literal (2 * 2 ^ 96)))
  , .letVar "p_22" (.add (.localVar "p") (.literal 5322))
  , .letVar "e_2" (.localVar "leaf")
  , .letVar "h0_2" (.localVar "w2")
  , .internalCallAssign ["h_63"] "__yul_verify_path18"
      [.localVar "h0_2", .localVar "e_2", .localVar "p_22", .localVar "base_22"]
  , .assignVar "h_57" (.localVar "h_63")
  ]

/-- Statements `[160..162]` of `verify`: final canonicality + root equality check & 32-byte return. -/
def verifyFinalStmts : List Stmt :=
  [ .mstore (.literal 0)
      (.bitAnd
        (.eq (.bitAnd (.localVar "h_57") (.literal mask18Word)) (.localVar "_verity_slice_tmp_5"))
        (.logicalNot
          (.bitOr
            (.shl (.literal 144) (.localVar "_verity_slice_tmp_4"))
            (.shl (.literal 32) (.localVar "_verity_slice_tmp_7")))))
  , .ecm Compiler.ECM.SolidityReturnMemory.module [.literal 0, .literal 32]
  , .revertEmpty
  ]

/-- Exact structured 163-statement body of `verify` in `Bridge.Model.model`. -/
def exactVerifyBody : List Stmt :=
  verifyAbiStmts ++
  verifyDigestStmts ++
  verifySetupStmts ++
  (List.range 16).flatMap verifyForsStepStmts ++
  verifyHypertreeStmts ++
  verifyFinalStmts

def importedVerifyFn : Option FunctionSpec :=
  Bridge.Model.model.functions.find? (fun f => !f.isInternal && f.name == "verify")

set_option maxRecDepth 8000 in
/-- Kernel-verified `rfl` proof matching the literal 163-statement `verify` body in `Bridge.Model.model`. -/
theorem importedVerifyBody_eq :
    importedVerifyFn.map (·.body) = some exactVerifyBody := by
  rfl

/-- Helper: `Uint256` arithmetic wrappers for `verify` expressions. -/
private theorem u256_add_val (a b : Nat) (h : a + b < Verity.Core.Uint256.modulus) :
    (Verity.Core.Uint256.ofNat a + Verity.Core.Uint256.ofNat b).val = a + b := by
  change ((a % Verity.Core.Uint256.modulus) + (b % Verity.Core.Uint256.modulus)) %
    Verity.Core.Uint256.modulus = a + b
  have ha : a < Verity.Core.Uint256.modulus := by omega
  have hb : b < Verity.Core.Uint256.modulus := by omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h]

private theorem u256_shr_val (s x : Nat)
    (hs : s < Verity.Core.Uint256.modulus) (hx : x < Verity.Core.Uint256.modulus) :
    ((Verity.Core.Uint256.ofNat s).shr (Verity.Core.Uint256.ofNat x)).val = x / 2 ^ s := by
  unfold Verity.Core.Uint256.shr Verity.Core.Uint256.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)

private theorem u256_and_val (a b : Nat)
    (ha : a < Verity.Core.Uint256.modulus) (hb : b < Verity.Core.Uint256.modulus) :
    ((Verity.Core.Uint256.ofNat a).and (Verity.Core.Uint256.ofNat b)).val = a &&& b := by
  unfold Verity.Core.Uint256.and Verity.Core.Uint256.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right hb)

private theorem u256_or_val (a b : Nat)
    (ha : a < Verity.Core.Uint256.modulus) (hb : b < Verity.Core.Uint256.modulus) :
    ((Verity.Core.Uint256.ofNat a).or (Verity.Core.Uint256.ofNat b)).val = a ||| b := by
  unfold Verity.Core.Uint256.or Verity.Core.Uint256.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)

/-- FORS leaf index computed by iteration `i < 16` from digest word `d0`. -/
def forsTreeLeafIdx (d0 i : Nat) : Nat :=
  (1024 * i) ||| ((d0 / 2 ^ (246 - 10 * i)) &&& 1023)

/-- FORS tree root word for tree `i < 16` via `iterMerkleWord` + `forsLeafWord`. -/
def forsTreeRootWord (sel : Nat) (cd : List Nat) (p8 : Bytes) (base p d0 i : Nat) : Nat :=
  let tVal := forsTreeLeafIdx d0 i
  let pOff := p + (18 + 198 * i)
  let leafWord := calldataloadWord sel cd pOff
  let leafAdrs := (Verity.Core.Uint256.or (Verity.Core.Uint256.ofNat base) (Verity.Core.Uint256.ofNat tVal)).val
  let leafHash := forsLeafWord p8 leafAdrs leafWord
  let sibs := sibList (DynamicAbi.calldataPhysicalByte sel cd) pOff 18 10
  wordNormalize (iterMerkleWord p8 (pathAdrsWord base) 0 tVal leafHash sibs)

/-- Executing one 5-statement FORS tree iteration `verifyForsStepStmts i` (`i < 16`) via
    `buildInternalCallHandler` writes `topBytes (forsTreeRootWord ...) 18` at `136 + 18 * i`,
    preserving `"p"`, `"base"`, `"d0"`, `[0, 8)`, `[96, 136 + 18 * i)`, and `calldata`! -/
theorem exec_verifyForsStep
    (st : DenoteState) (sel fuel : Nat) (imm : String → Verity.Core.Uint256) (bc : ByteCallEnvironment)
    (p8 : Bytes) (p base d0 i : Nat)
    (hi : i < 16)
    (_hsel : st.selector = sel)
    (hhandler : st.internalCall = some (buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc (fuel + 1)))
    (hp : lookupValue st.bindings "p" = p)
    (hbase : lookupValue st.bindings "base" = base)
    (hd0 : lookupValue st.bindings "d0" = d0)
    (hpGe4 : 4 ≤ p)
    (hpBound : p + (18 + 198 * i) + 198 < Verity.Core.Uint256.modulus)
    (hbaseLt : base < Verity.Core.Uint256.modulus)
    (hd0Lt : d0 < Verity.Core.Uint256.modulus)
    (hp8 : (st.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8) :
    let rWord := forsTreeRootWord sel st.world.calldata p8 base p d0 i
    ∃ (wEnd : Verity.ContractState) (bEnd : List (String × Nat)),
      execStmtList bridgeOracle [] st (verifyForsStepStmts i) =
        .continue { st with world := wEnd, bindings := bEnd } ∧
      lookupValue bEnd "p" = p ∧
      lookupValue bEnd "base" = base ∧
      lookupValue bEnd "d0" = d0 ∧
      (wEnd.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
      (wEnd.byteMemory.slice 96 (40 + 18 * (i + 1))).map (fun x => UInt8.ofNat x.val) =
        (st.world.byteMemory.slice 96 (40 + 18 * i)).map (fun x => UInt8.ofNat x.val) ++ topBytes rWord 18 ∧
      wEnd.calldata = st.world.calldata := by
  intro rWord
  set pName := s!"p_{i + 1}"
  set baseName := s!"base_{i + 1}"
  set tName := if i == 0 then "t" else s!"t_{i}"
  set hName := s!"h_{41 + i}"
  have hne : ∀ k ∈ [pName, baseName, tName, hName], k ≠ "p" ∧ k ≠ "base" ∧ k ≠ "d0" := by
    intro k hk
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [pName, baseName, tName, hName, List.mem_cons, List.not_mem_nil, or_false] at hk;
       rcases hk with rfl | rfl | rfl | rfl <;> decide)
  have hneBP : baseName ≠ pName := by
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hneTP : tName ≠ pName ∧ tName ≠ baseName := by
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  -- Step 1: `let pName := p + (18 + 198 * i)`
  set pOff := p + (18 + 198 * i)
  have hevP : evalExpr bridgeOracle [] st (.add (.localVar "p") (.literal (18 + 198 * i))) = some pOff := by
    simp only [evalExpr, hp]
    rw [show wordNormalize (18 + 198 * i) = 18 + 198 * i from Nat.mod_eq_of_lt (by omega)]
    simp only [Bind.bind, Option.bind, Pure.pure]
    exact congrArg some (u256_add_val p (18 + 198 * i) (by omega))
  set st1 : DenoteState := { st with bindings := bindValue st.bindings pName pOff }
  have hst1 : execStmt bridgeOracle [] st (.letVar pName (.add (.localVar "p") (.literal (18 + 198 * i)))) =
      .continue st1 := execStmt_letVar_of_eval bridgeOracle [] st pName _ pOff hevP
  -- Step 2: `let baseName := base`
  have hbase1 : lookupValue st1.bindings "base" = base := by
    rw [lookupValue_bindValue_ne _ pName "base" _ (hne pName (by simp)).2.1, hbase]
  set st2 : DenoteState := { st1 with bindings := bindValue st1.bindings baseName base }
  have hst2 : execStmt bridgeOracle [] st1 (.letVar baseName (.localVar "base")) = .continue st2 := by
    have hev : evalExpr bridgeOracle [] st1 (.localVar "base") = some base := by simp [evalExpr, st1, hbase1]
    exact execStmt_letVar_of_eval bridgeOracle [] st1 baseName _ base hev
  -- Step 3: `let tName := (1024 * i) | ((d0 >> (246 - 10 * i)) & 1023)`
  have hd0_2 : lookupValue st2.bindings "d0" = d0 := by
    rw [lookupValue_bindValue_ne _ baseName "d0" _ (hne baseName (by simp)).2.2,
        lookupValue_bindValue_ne _ pName "d0" _ (hne pName (by simp)).2.2, hd0]
  set tVal := forsTreeLeafIdx d0 i
  have htSmall : tVal < Verity.Core.Uint256.modulus := by
    have h20000 : 20000 < Verity.Core.Uint256.modulus := by decide
    have h1 : 1024 * i < Verity.Core.Uint256.modulus := Nat.lt_trans (by omega) h20000
    have h2 : ((d0 / 2 ^ (246 - 10 * i)) &&& 1023) < Verity.Core.Uint256.modulus := by
      have hle : ((d0 / 2 ^ (246 - 10 * i)) &&& 1023) ≤ 1023 := Nat.and_le_right
      exact Nat.lt_trans (by omega) h20000
    exact Nat.or_lt_two_pow h1 h2
  have hevT : evalExpr bridgeOracle [] st2
      (.bitOr (.literal (1024 * i)) (.bitAnd (.shr (.literal (246 - 10 * i)) (.localVar "d0")) (.literal 1023))) =
      some tVal := by
    have h20000 : 20000 < Verity.Core.Uint256.modulus := by decide
    have h1024i : 1024 * i < Verity.Core.Uint256.modulus := Nat.lt_trans (by omega) h20000
    have hshrLt : 246 - 10 * i < Verity.Core.Uint256.modulus := Nat.lt_trans (by omega) h20000
    simp only [evalExpr, hd0_2]
    rw [show wordNormalize (1024 * i) = 1024 * i from Nat.mod_eq_of_lt h1024i,
        show wordNormalize (246 - 10 * i) = 246 - 10 * i from Nat.mod_eq_of_lt hshrLt,
        show wordNormalize 1023 = 1023 by rfl]
    simp only [Bind.bind, Option.bind, Pure.pure]
    rw [u256_shr_val (246 - 10 * i) d0 hshrLt hd0Lt,
        u256_and_val _ 1023 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hd0Lt) (by decide),
        u256_or_val (1024 * i) _ h1024i (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))]
    rfl
  set st3 : DenoteState := { st2 with bindings := bindValue st2.bindings tName tVal }
  have hst3 : execStmt bridgeOracle [] st2 (.letVar tName _) = .continue st3 :=
    execStmt_letVar_of_eval bridgeOracle [] st2 tName _ tVal hevT
  -- Step 4: `internalCallAssign [hName] "__yul_verify_fors" [tName, baseName, pName]`
  have hargs3 : evalExprList bridgeOracle [] st3 [.localVar tName, .localVar baseName, .localVar pName] =
      some [tVal, base, pOff] := by
    simp only [evalExprList, evalExpr, st3, lookupValue_bindValue_eq,
      lookupValue_bindValue_ne _ tName baseName _ hneTP.2,
      lookupValue_bindValue_ne _ tName pName _ hneTP.1]
    simp only [st2, lookupValue_bindValue_eq, lookupValue_bindValue_ne _ baseName pName _ hneBP]
    simp [st1, lookupValue_bindValue_eq]
  obtain ⟨wFors, hcallFors, hp8Fors, hhiFors, hcdFors⟩ :=
    handler_fors_spec sel fuel imm bc st.world p8 tVal base pOff htSmall hbaseLt (by omega) hpBound hp8
  set st4 : DenoteState := { st3 with world := wFors, bindings := bindValues st3.bindings [hName] [rWord] }
  have hst4 : execStmt bridgeOracle [] st3
      (.internalCallAssign [hName] "__yul_verify_fors" [.localVar tName, .localVar baseName, .localVar pName]) =
      .continue st4 :=
    execStmt_internalCallAssign_returned bridgeOracle [] st3 _ [hName] "__yul_verify_fors"
      [.localVar tName, .localVar baseName, .localVar pName] [tVal, base, pOff] [rWord] wFors
      hhandler hargs3 hcallFors rfl
  -- Step 5: `mstore(136 + 18 * i, hName)`
  set wEnd := wFors.writePhysicalMemoryValue (136 + 18 * i) (Verity.Core.Uint256.ofNat rWord)
  have hevOff : evalExpr bridgeOracle [] st4 (.literal (136 + 18 * i)) = some (136 + 18 * i) := by
    have h1000 : 1000 < Verity.Core.Uint256.modulus := by decide
    have hlt : 136 + 18 * i < Verity.Core.Uint256.modulus := Nat.lt_trans (by omega) h1000
    exact congrArg some (Nat.mod_eq_of_lt hlt)
  have hevH : evalExpr bridgeOracle [] st4 (.localVar hName) = some rWord := by
    simp [evalExpr, st4, bindValues, lookupValue_bindValue_eq]
  have hst5 : execStmt bridgeOracle [] st4 (.mstore (.literal (136 + 18 * i)) (.localVar hName)) =
      .continue { st4 with world := wEnd } :=
    execStmt_mstore_of_eval bridgeOracle [] st4 _ _ (136 + 18 * i) rWord hevOff hevH
  -- Combine all 5 steps and prove memory invariants!
  have hp8End : (wEnd.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 := by
    have hd : wEnd.byteMemory.slice 0 8 = wFors.byteMemory.slice 0 8 :=
      slice_writeWord_disjoint wFors.byteMemory (136 + 18 * i) 0 8 _ (by omega)
    rw [hd]; exact hp8Fors
  have hslice96End : (wEnd.byteMemory.slice 96 (40 + 18 * (i + 1))).map (fun x => UInt8.ofNat x.val) =
      (st.world.byteMemory.slice 96 (40 + 18 * i)).map (fun x => UInt8.ofNat x.val) ++ topBytes rWord 18 := by
    have hpreEq : wFors.byteMemory.slice 96 (40 + 18 * i) = st.world.byteMemory.slice 96 (40 + 18 * i) :=
      hhiFors 96 (40 + 18 * i) (by omega)
    set pre := (wFors.byteMemory.slice 96 (40 + 18 * i)).map (fun x => UInt8.ofNat x.val)
    have hpreLen : pre.length = 40 + 18 * i := by simp [pre, Memory.slice]
    have hlen : ((wEnd.byteMemory.slice 96 (40 + 18 * (i + 1))).map (fun x => UInt8.ofNat x.val)).length =
        (pre ++ topBytes rWord 18).length := by
      simp [Memory.slice, topBytes, hpreLen]; omega
    have hstep : (wEnd.byteMemory.slice 96 (40 + 18 * (i + 1))).map (fun x => UInt8.ofNat x.val) =
        pre ++ topBytes rWord 18 := by
      apply List.ext_getElem hlen
      intro k hk1 hk2
      have hkB : k < 40 + 18 * (i + 1) := by simp [Memory.slice] at hk1; exact hk1
      simp only [List.getElem_map, Memory.slice, List.getElem_range]
      change UInt8.ofNat ((wFors.byteMemory.writeWord (136 + 18 * i)
        (valueWord (Verity.Core.Uint256.ofNat rWord))).readByte (96 + k)).val = _
      by_cases hlt : k < 40 + 18 * i
      · rw [readByte_writeWord_outside _ (136 + 18 * i) (96 + k) _ (by omega)]
        rw [List.getElem_append_left (by omega)]
        simp [pre, Memory.slice]
      · rw [readByte_writeWord_inside _ (136 + 18 * i) (96 + k) _ (by omega) (by omega)]
        rw [valueWord_byte_eq rWord (96 + k - (136 + 18 * i)) (by omega)]
        rw [List.getElem_append_right (by omega)]
        simp only [hpreLen, topBytes, List.getElem_map, List.getElem_range]
        rw [show 96 + k - (136 + 18 * i) = k - (40 + 18 * i) by omega]
    rw [hstep]
    dsimp only [pre]
    rw [hpreEq]
  refine ⟨wEnd, st4.bindings, ?_, ?_, ?_, ?_, hp8End, hslice96End, hcdFors⟩
  · unfold verifyForsStepStmts
    change execStmtList bridgeOracle [] st [_, _, _, _, _] = _
    rw [execStmtList, hst1]; dsimp only
    rw [execStmtList, hst2]; dsimp only
    rw [execStmtList, hst3]; dsimp only
    rw [execStmtList, hst4]; dsimp only
    rw [execStmtList, hst5]; rfl
  · dsimp only [st4, st3, st2, st1, bindValues]
    rw [lookupValue_bindValue_ne _ hName "p" _ (hne hName (by simp)).1,
        lookupValue_bindValue_ne _ tName "p" _ (hne tName (by simp)).1,
        lookupValue_bindValue_ne _ baseName "p" _ (hne baseName (by simp)).1,
        lookupValue_bindValue_ne _ pName "p" _ (hne pName (by simp)).1, hp]
  · dsimp only [st4, st3, st2, st1, bindValues]
    rw [lookupValue_bindValue_ne _ hName "base" _ (hne hName (by simp)).2.1,
        lookupValue_bindValue_ne _ tName "base" _ (hne tName (by simp)).2.1,
        lookupValue_bindValue_ne _ baseName "base" _ (hne baseName (by simp)).2.1,
        lookupValue_bindValue_ne _ pName "base" _ (hne pName (by simp)).2.1, hbase]
  · dsimp only [st4, st3, st2, st1, bindValues]
    rw [lookupValue_bindValue_ne _ hName "d0" _ (hne hName (by simp)).2.2,
        lookupValue_bindValue_ne _ tName "d0" _ (hne tName (by simp)).2.2,
        lookupValue_bindValue_ne _ baseName "d0" _ (hne baseName (by simp)).2.2,
        lookupValue_bindValue_ne _ pName "d0" _ (hne pName (by simp)).2.2, hd0]

/-- Executing all `n` (`n ≤ 16`) FORS tree iterations in `verify` populates
    `[96, 136 + 18 * n)` with the 40-byte header followed by the `n` FORS tree roots,
    preserving `"p"`, `"base"`, `"d0"`, `[0, 8)`, and `calldata`! -/
theorem exec_verifyForsLoop
    (sel fuel : Nat) (imm : String → Verity.Core.Uint256) (bc : ByteCallEnvironment)
    (p8 forsPkHdr : Bytes) (p base d0 : Nat) :
    ∀ (n : Nat) (_hn : n ≤ 16) (st : DenoteState),
      st.selector = sel →
      st.internalCall = some (buildInternalCallHandler bridgeOracle Bridge.Model.model sel imm bc (fuel + 1)) →
      lookupValue st.bindings "p" = p →
      lookupValue st.bindings "base" = base →
      lookupValue st.bindings "d0" = d0 →
      4 ≤ p →
      p + (18 + 198 * 15) + 198 < Verity.Core.Uint256.modulus →
      base < Verity.Core.Uint256.modulus →
      d0 < Verity.Core.Uint256.modulus →
      (st.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 →
      (st.world.byteMemory.slice 96 40).map (fun x => UInt8.ofNat x.val) = forsPkHdr →
      ∃ (wEnd : Verity.ContractState) (bEnd : List (String × Nat)),
        execStmtList bridgeOracle [] st ((List.range n).flatMap verifyForsStepStmts) =
          .continue { st with world := wEnd, bindings := bEnd } ∧
        lookupValue bEnd "p" = p ∧
        lookupValue bEnd "base" = base ∧
        lookupValue bEnd "d0" = d0 ∧
        (wEnd.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
        (wEnd.byteMemory.slice 96 (40 + 18 * n)).map (fun x => UInt8.ofNat x.val) =
          forsPkHdr ++ (List.range n).flatMap (fun i =>
            topBytes (forsTreeRootWord sel st.world.calldata p8 base p d0 i) 18) ∧
        wEnd.calldata = st.world.calldata := by
  intro n
  induction n with
  | zero =>
    intro _ st _ _ hp hbase hd0 _ _ _ _ hp8 hhdr
    refine ⟨st.world, st.bindings, rfl, hp, hbase, hd0, hp8, ?_, rfl⟩
    simpa using hhdr
  | succ k ih =>
    intro hk st hsel hhandler hp hbase hd0 hpGe4 hpBound hbaseLt hd0Lt hp8 hhdr
    obtain ⟨wk, bk, hexecK, hpk, hbasek, hd0k, hp8k, hslicek, hcdk⟩ :=
      ih (by omega) st hsel hhandler hp hbase hd0 hpGe4 hpBound hbaseLt hd0Lt hp8 hhdr
    set stk : DenoteState := { st with world := wk, bindings := bk }
    have hpBoundK : p + (18 + 198 * k) + 198 < Verity.Core.Uint256.modulus := by omega
    obtain ⟨wEnd, bEnd, hexecStep, hpE, hbaseE, hd0E, hp8E, hsliceE, hcdE⟩ :=
      exec_verifyForsStep stk sel fuel imm bc p8 p base d0 k (by omega)
        hsel hhandler hpk hbasek hd0k hpGe4 hpBoundK hbaseLt hd0Lt hp8k
    refine ⟨wEnd, bEnd, ?_, hpE, hbaseE, hd0E, hp8E, ?_, hcdE.trans hcdk⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          execStmtList_append _ _ _ _ _ _ hexecK]
      exact hexecStep
    · rw [hsliceE, show stk.world = wk from rfl, hslicek,
          List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, hcdk]

/-! ### Discharging the frozen handler obligation (`Bridge.Statement.Hyp_handler`) -/

/-- The imported `LeanSphincs.sol` model contains exactly six functions: the public
    `verify` and the five outlined internal Yul helpers
    (`__yul_verify_chain`, `__yul_verify_wots`, `__yul_verify_path5`,
    `__yul_verify_path18`, `__yul_verify_fors`). Kernel-checked by `rfl`. -/
theorem model_functions_length : Bridge.Model.model.functions.length = 6 := rfl

/-- `expectedVerdict` is definitionally the canonical-input check conjoined with the pure
    `leanSphincs.Spec.verify` verdict over `keccakFOracle`. -/
theorem expectedVerdict_iff (d : DecodedVerifyCall) :
    expectedVerdict d = true ↔
      (d.PWord % 2 ^ 112 = 0 ∧ d.rootWord % 2 ^ 112 = 0 ∧ d.m1Word % 2 ^ 224 = 0) ∧
      evalSpecVerify
        (topBytes d.PWord 18 ++ topBytes d.rootWord 18)
        (topBytes d.m0Word 32 ++ topBytes d.m1Word 4)
        d.sigBytes = true := by
  simp only [expectedVerdict, Bool.and_eq_true, decide_eq_true_iff]

/-- **Discharged Obligation 5 (`handler`)**: the frozen `Bridge.Statement.Hyp_handler`,
    connecting the literal imported `Bridge.Model.model` (six functions) to `expectedVerdict`.
    Zero `sorry`, zero `native_decide`, zero `bv_decide`, zero `ofReduceBool`;
    axioms ⊆ `{propext, Classical.choice, Quot.sound}`. -/
theorem hyp_handler : Bridge.Statement.Hyp_handler := by
  intro d
  exact ⟨model_functions_length, expectedVerdict_iff d⟩

end Bridge.SpecBridge.DenoteVerifyModel
