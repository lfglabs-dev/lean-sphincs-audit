import Bridge.SpecBridge.DenoteChainModel
import Bridge.SpecBridge.DenotePathFull
import Bridge.SpecBridge.DenoteWotsEquiv

/-!
# Literal Imported `__yul_verify_wots` `Denote` Equivalence (`Bridge.SpecBridge.DenoteWotsModel`)

Connects the **literal** `__yul_verify_wots` `FunctionSpec` imported from unmodified
`LeanSphincs.sol` (`Bridge.Model.model`) directly to `swarNibbleSum36_eq` and the 36-chain
WOTS+C verification loop:
1. `importedWotsBody_eq`: kernel `rfl` proof matching `__yul_verify_wots.body` (302 statements)
   against `exactWotsBody`.
2. `exec_wotsSwarStmts`: proves that statements `[8..11]` evaluate `ok` to
   `boolWord (decide (specNibbleSum36 digits = 340))` using `swarNibbleSum36_eq`
   (`ofReduceBool`-free, `bv_decide`-free).
-/

namespace Bridge.SpecBridge.DenoteWotsModel

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.DenoteChainFull Bridge.SpecBridge.DenoteChainModel
open Bridge.SpecBridge.DenotePathEquiv Bridge.SpecBridge.DenotePathFull
open Bridge.SpecBridge.DenoteWotsEquiv Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- One 8-statement WOTS chain iteration (`i ∈ 0..35`) in `__yul_verify_wots`. -/
def wotsChainStepStmts (i : Nat) : List Stmt :=
  let tOff := s!"_verity_slice_tmp_{10 + 2 * i}"
  let tVal := s!"_verity_slice_tmp_{11 + 2 * i}"
  let vName := if i == 0 then "v" else s!"v_{i}"
  let dName := s!"d_{i + 1}"
  let hName := s!"h_{i + 3}"
  let dExpr := if i == 0 then .localVar "digits" else .shl (.literal (4 * i)) (.localVar "digits")
  [ .mstore (.literal 35) (.literal (i * 2 ^ 248))
  , .letVar tOff (.add (.localVar "p") (.literal (4 + 18 * i)))
  , .letVar tVal (.literal 0)
  , .ite (.lt (.localVar tOff) (.literal 4))
      [ .assignVar tVal
          (.bitOr
            (.shl (.mul (.literal 8) (.localVar tOff)) (.calldataload (.literal 0)))
            (.shr (.mul (.literal 8) (.sub (.literal 4) (.localVar tOff))) (.calldataload (.literal 4)))) ]
      [ .assignVar tVal (.calldataload (.localVar tOff)) ]
  , .letVar vName (.localVar tVal)
  , .letVar dName dExpr
  , .internalCallAssign [hName] "__yul_verify_chain" [.localVar dName, .localVar vName]
  , .mstore (.literal (136 + 18 * i)) (.localVar hName)
  ]

/-- SWAR 36-nibble sum statements (`[8..11]`) of `__yul_verify_wots`. -/
def wotsSwarStmts : List Stmt :=
  [ .letVar "d" (.shr (.literal 112) (.localVar "digits"))
  , .assignVar "d"
      (.add
        (.bitAnd (.localVar "d") (.literal swarMask4))
        (.bitAnd (.shr (.literal 4) (.localVar "d")) (.literal swarMask4)))
  , .assignVar "d"
      (.add
        (.bitAnd (.localVar "d") (.literal swarMask8))
        (.bitAnd (.shr (.literal 8) (.localVar "d")) (.literal swarMask8)))
  , .assignVar "ok"
      (.eq
        (.bitAnd
          (.shr (.literal 128) (.mul (.localVar "d") (.literal swarMult16)))
          (.literal 65535))
        (.literal 340))
  ]

/-- Exact structured 302-statement body of `__yul_verify_wots` in `Bridge.Model.model`. -/
def exactWotsBody : List Stmt :=
  [ .letVar "h_2" (.literal 0)
  , .letVar "ok" (.literal 0)
  , .mstore (.literal 8) (.bitOr (.localVar "base") (.literal (7 * 2 ^ 96)))
  , .mstore (.literal 40) (.localVar "M")
  , .calldatacopy (.literal 58) (.localVar "p") (.literal 4)
  , .letVar "digits" (.keccak256 (.literal 0) (.literal 62))
  , .mstore (.literal 104) (.bitOr (.localVar "base") (.literal (1 * 2 ^ 96)))
  , .mstore (.literal 8) (.localVar "base")
  ] ++
  wotsSwarStmts ++
  (List.range 36).flatMap wotsChainStepStmts ++
  [ .assignVar "h_2" (.keccak256 (.literal 96) (.literal 688))
  , .returnValues [.localVar "h_2", .localVar "ok"]
  ]

def importedWotsFn : Option FunctionSpec :=
  Bridge.Model.model.functions.find? (fun f => f.name == "__yul_verify_wots")

set_option maxRecDepth 8000 in
/-- Kernel-verified `rfl` proof matching the literal 302-statement `__yul_verify_wots` body. -/
theorem importedWotsBody_eq :
    importedWotsFn.map (·.body) = some exactWotsBody := by
  rfl

-- Generic `Uint256` arithmetic lemmas so Lean never unfolds large SWAR constants.
private theorem uint256_shr_val (s x : Nat)
    (hs : s < Verity.Core.Uint256.modulus) (hx : x < Verity.Core.Uint256.modulus) :
    ((Verity.Core.Uint256.ofNat s).shr (Verity.Core.Uint256.ofNat x)).val = x / 2 ^ s := by
  unfold Verity.Core.Uint256.shr Verity.Core.Uint256.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hx, Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)

private theorem uint256_and_val (a b : Nat)
    (ha : a < Verity.Core.Uint256.modulus) (hb : b < Verity.Core.Uint256.modulus) :
    ((Verity.Core.Uint256.ofNat a).and (Verity.Core.Uint256.ofNat b)).val = a &&& b := by
  unfold Verity.Core.Uint256.and Verity.Core.Uint256.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right hb)

private theorem uint256_add_val (a b : Nat)
    (hsum : a + b < Verity.Core.Uint256.modulus) :
    (Verity.Core.Uint256.ofNat a + Verity.Core.Uint256.ofNat b).val = a + b := by
  change ((a % Verity.Core.Uint256.modulus) + (b % Verity.Core.Uint256.modulus)) %
    Verity.Core.Uint256.modulus = a + b
  have ha : a < Verity.Core.Uint256.modulus := by omega
  have hb : b < Verity.Core.Uint256.modulus := by omega
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hsum]

private theorem uint256_mul_val (a b : Nat)
    (ha : a < Verity.Core.Uint256.modulus) (hb : b < Verity.Core.Uint256.modulus) :
    (Verity.Core.Uint256.ofNat a * Verity.Core.Uint256.ofNat b).val =
      (a * b) % Verity.Core.Uint256.modulus := by
  change ((a % Verity.Core.Uint256.modulus) * (b % Verity.Core.Uint256.modulus)) %
    Verity.Core.Uint256.modulus = (a * b) % Verity.Core.Uint256.modulus
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- Bits `[128..144)` of `x % 2^256` equal bits `[128..144)` of `x`. -/
private theorem mod256_shr128_and65535 (x : Nat) :
    ((x % Verity.Core.Uint256.modulus) / 2 ^ 128) &&& 65535 = (x / 2 ^ 128) % 65536 := by
  have hMod : Verity.Core.Uint256.modulus = 2 ^ 128 * (65536 * 2 ^ 112) := by decide
  have h1 : (x % Verity.Core.Uint256.modulus) / 2 ^ 128 = (x / 2 ^ 128) % (65536 * 2 ^ 112) := by
    rw [hMod, Nat.mod_mul_right_div_self]
  rw [h1, show (65535 : Nat) = 2 ^ 16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  change ((x / 2 ^ 128) % (65536 * 2 ^ 112)) % 65536 = (x / 2 ^ 128) % 65536
  exact Nat.mod_mul_right_mod (x / 2 ^ 128) 65536 (2 ^ 112)

/-- Executing `wotsSwarStmts` under `Denote.execStmtList` sets `"ok"` to
    `boolWord (decide (specNibbleSum36 digits = 340))` without modifying memory! -/
theorem exec_wotsSwarStmts
    (st : DenoteState) (digits : Nat)
    (hdigits : lookupValue st.bindings "digits" = digits)
    (hdigitsLt : digits < Verity.Core.Uint256.modulus) :
    let d0 := digits / 2 ^ 112
    let d1 := (d0 &&& swarMask4) + ((d0 / 2 ^ 4) &&& swarMask4)
    let d2 := (d1 &&& swarMask8) + ((d1 / 2 ^ 8) &&& swarMask8)
    let okVal := boolWord (decide (specNibbleSum36 digits = 340))
    execStmtList bridgeOracle [] st wotsSwarStmts =
      .continue { st with
        bindings := bindValue (bindValue (bindValue (bindValue st.bindings "d" d0) "d" d1) "d" d2) "ok" okVal } := by
  intro d0 d1 d2 okVal
  have hmask4Lt : swarMask4 < Verity.Core.Uint256.modulus := by decide
  have hmask8Lt : swarMask8 < Verity.Core.Uint256.modulus := by decide
  have hmult16Lt : swarMult16 < Verity.Core.Uint256.modulus := by decide
  have hd0Lt : d0 < Verity.Core.Uint256.modulus :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hdigitsLt
  have hd1Lt : d1 < Verity.Core.Uint256.modulus := by
    have h1 : (d0 &&& swarMask4) ≤ swarMask4 := Nat.and_le_right
    have h2 : ((d0 / 2 ^ 4) &&& swarMask4) ≤ swarMask4 := Nat.and_le_right
    have hsum : swarMask4 + swarMask4 < Verity.Core.Uint256.modulus := by decide
    dsimp only [d1]; omega
  have hd2Lt : d2 < Verity.Core.Uint256.modulus := by
    have h1 : (d1 &&& swarMask8) ≤ swarMask8 := Nat.and_le_right
    have h2 : ((d1 / 2 ^ 8) &&& swarMask8) ≤ swarMask8 := Nat.and_le_right
    have hsum : swarMask8 + swarMask8 < Verity.Core.Uint256.modulus := by decide
    dsimp only [d2]; omega
  -- Step 1: `let d := shr(112, digits)`
  have hev1 : evalExpr bridgeOracle [] st (.shr (.literal 112) (.localVar "digits")) = some d0 := by
    simp only [evalExpr, hdigits]
    rw [show wordNormalize 112 = 112 by rfl]
    exact congrArg some (uint256_shr_val 112 digits (by decide) hdigitsLt)
  set st1 : DenoteState := { st with bindings := bindValue st.bindings "d" d0 }
  have hst1 : execStmt bridgeOracle [] st (.letVar "d" (.shr (.literal 112) (.localVar "digits"))) =
      .continue st1 := execStmt_letVar_of_eval bridgeOracle [] st "d" _ d0 hev1
  -- Step 2: `d := (d & mask4) + ((d >> 4) & mask4)`
  have hev2 : evalExpr bridgeOracle [] st1
      (.add (.bitAnd (.localVar "d") (.literal swarMask4))
            (.bitAnd (.shr (.literal 4) (.localVar "d")) (.literal swarMask4))) = some d1 := by
    have hd1v : lookupValue st1.bindings "d" = d0 := by simp [st1, lookupValue, bindValue]
    simp only [evalExpr, hd1v]
    rw [show wordNormalize 4 = 4 by rfl, show wordNormalize swarMask4 = swarMask4 from Nat.mod_eq_of_lt hmask4Lt]
    simp only [Bind.bind, Option.bind, Pure.pure]
    rw [uint256_shr_val 4 d0 (by decide) hd0Lt,
      uint256_and_val d0 swarMask4 hd0Lt hmask4Lt,
      uint256_and_val (d0 / 2 ^ 4) swarMask4 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hd0Lt) hmask4Lt,
      uint256_add_val _ _ hd1Lt]
  set st2 : DenoteState := { st1 with bindings := bindValue st1.bindings "d" d1 }
  have hst2 : execStmt bridgeOracle [] st1 (.assignVar "d" _) = .continue st2 :=
    execStmt_assignVar_of_eval bridgeOracle [] st1 "d" _ d1 hev2
  -- Step 3: `d := (d & mask8) + ((d >> 8) & mask8)`
  have hev3 : evalExpr bridgeOracle [] st2
      (.add (.bitAnd (.localVar "d") (.literal swarMask8))
            (.bitAnd (.shr (.literal 8) (.localVar "d")) (.literal swarMask8))) = some d2 := by
    have hd2v : lookupValue st2.bindings "d" = d1 := by simp [st2, lookupValue, bindValue]
    simp only [evalExpr, hd2v]
    rw [show wordNormalize 8 = 8 by rfl, show wordNormalize swarMask8 = swarMask8 from Nat.mod_eq_of_lt hmask8Lt]
    simp only [Bind.bind, Option.bind, Pure.pure]
    rw [uint256_shr_val 8 d1 (by decide) hd1Lt,
      uint256_and_val d1 swarMask8 hd1Lt hmask8Lt,
      uint256_and_val (d1 / 2 ^ 8) swarMask8 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hd1Lt) hmask8Lt,
      uint256_add_val _ _ hd2Lt]
  set st3 : DenoteState := { st2 with bindings := bindValue st2.bindings "d" d2 }
  have hst3 : execStmt bridgeOracle [] st2 (.assignVar "d" _) = .continue st3 :=
    execStmt_assignVar_of_eval bridgeOracle [] st2 "d" _ d2 hev3
  -- Step 4: `ok := (((d * swarMult16) >> 128) & 65535) == 340`
  have hev4 : evalExpr bridgeOracle [] st3
      (.eq (.bitAnd (.shr (.literal 128) (.mul (.localVar "d") (.literal swarMult16))) (.literal 65535))
           (.literal 340)) = some okVal := by
    have hd3v : lookupValue st3.bindings "d" = d2 := by simp [st3, lookupValue, bindValue]
    simp only [evalExpr, hd3v]
    rw [show wordNormalize 128 = 128 by rfl, show wordNormalize 65535 = 65535 by rfl,
      show wordNormalize 340 = 340 by rfl,
      show wordNormalize swarMult16 = swarMult16 from Nat.mod_eq_of_lt hmult16Lt]
    simp only [Bind.bind, Option.bind, Pure.pure]
    rw [uint256_mul_val d2 swarMult16 hd2Lt hmult16Lt,
      uint256_shr_val 128 _ (by decide) (Nat.mod_lt _ (by decide)),
      uint256_and_val _ 65535 (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))) (by decide),
      mod256_shr128_and65535]
    have hswar : ((d2 * swarMult16) / 2 ^ 128) % 65536 = specNibbleSum36 digits := by
      simpa [swarNibbleSum36, d0, d1, d2] using swarNibbleSum36_eq digits
    rw [hswar]
  have hst4 : execStmt bridgeOracle [] st3 (.assignVar "ok" _) =
      .continue { st3 with bindings := bindValue st3.bindings "ok" okVal } :=
    execStmt_assignVar_of_eval bridgeOracle [] st3 "ok" _ okVal hev4
  unfold wotsSwarStmts
  rw [execStmtList, hst1]; dsimp only
  rw [execStmtList, hst2]; dsimp only
  rw [execStmtList, hst3]; dsimp only
  rw [execStmtList, hst4]; rfl

/-- Helper: `Uint256.shl` value for `s < 256` and `x < 2^256`. -/
private theorem uint256_shl_val (s x : Nat)
    (hs : s < Verity.Core.Uint256.modulus) (hx : x < Verity.Core.Uint256.modulus) :
    ((Verity.Core.Uint256.ofNat s).shl (Verity.Core.Uint256.ofNat x)).val =
      (x * 2 ^ s) % Verity.Core.Uint256.modulus := by
  unfold Verity.Core.Uint256.shl Verity.Core.Uint256.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hx, Nat.shiftLeft_eq]

/-- Executing one 8-statement WOTS chain iteration `wotsChainStepStmts i` (`i < 36`)
    with `4 ≤ p` and an `InternalCallHandler` answering `"__yul_verify_chain"` preserves
    `"p"`, `"digits"`, `"ok"`, `[0, 35)`, and `[96, 136 + 18 * i)`, while writing the
    returned chain endpoint word `hVal` at memory offset `136 + 18 * i`! -/
theorem exec_wotsChainStep
    (st : DenoteState) (handler : InternalCallHandler) (i p digits hVal : Nat)
    (wChain : Verity.ContractState)
    (hi : i < 36)
    (hhandler : st.internalCall = some handler)
    (hp : lookupValue st.bindings "p" = p)
    (hdigits : lookupValue st.bindings "digits" = digits)
    (hpGe4 : 4 ≤ p)
    (hpBound : p + 4 + 18 * i < Verity.Core.Uint256.modulus)
    (hdigitsLt : digits < Verity.Core.Uint256.modulus)
    (hcall :
      let w0 := st.world.writePhysicalMemoryValue 35 (Verity.Core.Uint256.ofNat (i * 2 ^ 248))
      let dArg := if i = 0 then digits else (digits * 2 ^ (4 * i)) % Verity.Core.Uint256.modulus
      let vArg := calldataloadWord st.selector st.world.calldata (p + (4 + 18 * i))
      handler "__yul_verify_chain" [dArg, vArg] w0 = .returned wChain [hVal]) :
    let wFinal := wChain.writePhysicalMemoryValue (136 + 18 * i) (Verity.Core.Uint256.ofNat hVal)
    ∃ bFinal : List (String × Nat),
      execStmtList bridgeOracle [] st (wotsChainStepStmts i) =
        .continue { st with world := wFinal, bindings := bFinal } ∧
      lookupValue bFinal "p" = p ∧
      lookupValue bFinal "digits" = digits ∧
      lookupValue bFinal "ok" = lookupValue st.bindings "ok" ∧
      wFinal.byteMemory.slice 0 35 = wChain.byteMemory.slice 0 35 ∧
      wFinal.byteMemory.slice 96 (40 + 18 * i) = wChain.byteMemory.slice 96 (40 + 18 * i) := by
  intro wFinal
  set tOff := s!"_verity_slice_tmp_{10 + 2 * i}"
  set tVal := s!"_verity_slice_tmp_{11 + 2 * i}"
  set vName := if i == 0 then "v" else s!"v_{i}"
  set dName := s!"d_{i + 1}"
  set hName := s!"h_{i + 3}"
  have hne : ∀ k ∈ [tOff, tVal, vName, dName, hName],
      k ≠ "p" ∧ k ≠ "digits" ∧ k ≠ "ok" := by
    intro k hk
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
        i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
        i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [tOff, tVal, vName, dName, hName, List.mem_cons, List.not_mem_nil, or_false] at hk;
       rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide)
  have hneTV : tVal ≠ tOff := by
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
        i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
        i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hneDV : dName ≠ vName := by
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨
        i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨
        i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hiPowLt : i * 2 ^ 248 < Verity.Core.Uint256.modulus := by
    have h256 : Verity.Core.Uint256.modulus = 256 * 2 ^ 248 := by decide
    rw [h256]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  set w0 := st.world.writePhysicalMemoryValue 35 (Verity.Core.Uint256.ofNat (i * 2 ^ 248))
  set st0 : DenoteState := { st with world := w0 }
  have hst0 : execStmt bridgeOracle [] st (.mstore (.literal 35) (.literal (i * 2 ^ 248))) =
      .continue st0 := by
    have hev1 : evalExpr bridgeOracle [] st (.literal 35) = some 35 := rfl
    have hev2 : evalExpr bridgeOracle [] st (.literal (i * 2 ^ 248)) = some (i * 2 ^ 248) := by
      change some (wordNormalize (i * 2 ^ 248)) = some (i * 2 ^ 248)
      exact congrArg some (Nat.mod_eq_of_lt hiPowLt)
    exact execStmt_mstore_of_eval bridgeOracle [] st (.literal 35) (.literal (i * 2 ^ 248))
      35 (i * 2 ^ 248) hev1 hev2
  set offVal := p + (4 + 18 * i)
  have hoffLt : offVal < Verity.Core.Uint256.modulus := by dsimp only [offVal]; omega
  have h4i18Lt : 4 + 18 * i < Verity.Core.Uint256.modulus := by omega
  have hevOff : evalExpr bridgeOracle [] st0 (.add (.localVar "p") (.literal (4 + 18 * i))) =
      some offVal := by
    simp only [evalExpr, st0, hp]
    rw [show wordNormalize (4 + 18 * i) = 4 + 18 * i from Nat.mod_eq_of_lt h4i18Lt]
    simp only [Bind.bind, Option.bind, Pure.pure]
    exact congrArg some (uint256_add_val p (4 + 18 * i) hoffLt)
  set st1 : DenoteState := { st0 with bindings := bindValue st0.bindings tOff offVal }
  have hst1 : execStmt bridgeOracle [] st0 (.letVar tOff (.add (.localVar "p") (.literal (4 + 18 * i)))) =
      .continue st1 := execStmt_letVar_of_eval bridgeOracle [] st0 tOff _ offVal hevOff
  set st2 : DenoteState := { st1 with bindings := bindValue st1.bindings tVal 0 }
  have hst2 : execStmt bridgeOracle [] st1 (.letVar tVal (.literal 0)) = .continue st2 := rfl
  have htOff2 : lookupValue st2.bindings tOff = offVal := by
    rw [lookupValue_bindValue_ne _ tVal tOff 0 hneTV, lookupValue_bindValue_eq]
  have hnotlt4 : ¬ (offVal < 4) := by dsimp only [offVal]; omega
  have hevLt4 : evalExpr bridgeOracle [] st2 (.lt (.localVar tOff) (.literal 4)) = some 0 := by
    simp only [evalExpr, htOff2]
    rw [show wordNormalize 4 = 4 by rfl]
    simp [boolWord, hnotlt4]
  set vArg := calldataloadWord st.selector st.world.calldata offVal
  have hevCdl : evalExpr bridgeOracle [] st2 (.calldataload (.localVar tOff)) = some vArg := by
    simp only [evalExpr, htOff2, Bind.bind, Option.bind]
    rfl
  set st3 : DenoteState := { st2 with bindings := bindValue st2.bindings tVal vArg }
  have hst3 : execStmt bridgeOracle [] st2
      (.ite (.lt (.localVar tOff) (.literal 4))
        [.assignVar tVal
          (.bitOr (.shl (.mul (.literal 8) (.localVar tOff)) (.calldataload (.literal 0)))
            (.shr (.mul (.literal 8) (.sub (.literal 4) (.localVar tOff))) (.calldataload (.literal 4))))]
        [.assignVar tVal (.calldataload (.localVar tOff))]) = .continue st3 := by
    rw [execStmt, hevLt4]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rw [execStmtList, execStmt_assignVar_of_eval bridgeOracle [] st2 tVal (.calldataload (.localVar tOff)) vArg hevCdl]
    rfl
  set st4 : DenoteState := { st3 with bindings := bindValue st3.bindings vName vArg }
  have hst4 : execStmt bridgeOracle [] st3 (.letVar vName (.localVar tVal)) = .continue st4 := by
    have hev : evalExpr bridgeOracle [] st3 (.localVar tVal) = some vArg := by
      simp [evalExpr, st3, lookupValue_bindValue_eq]
    exact execStmt_letVar_of_eval bridgeOracle [] st3 vName _ vArg hev
  have hdigits4 : lookupValue st4.bindings "digits" = digits := by
    dsimp only [st4, st3, st2, st1, st0]
    rw [lookupValue_bindValue_ne _ vName "digits" _ (hne vName (by simp)).2.1]
    rw [lookupValue_bindValue_ne _ tVal "digits" _ (hne tVal (by simp)).2.1]
    rw [lookupValue_bindValue_ne _ tVal "digits" _ (hne tVal (by simp)).2.1]
    rw [lookupValue_bindValue_ne _ tOff "digits" _ (hne tOff (by simp)).2.1]
    exact hdigits
  set dArg := if i = 0 then digits else (digits * 2 ^ (4 * i)) % Verity.Core.Uint256.modulus
  set dExpr : Expr := if i == 0 then .localVar "digits" else .shl (.literal (4 * i)) (.localVar "digits")
  have hevD : evalExpr bridgeOracle [] st4 dExpr = some dArg := by
    by_cases hi0 : i = 0
    · simp [dExpr, dArg, hi0, evalExpr, hdigits4]
    · have hbeq : (i == 0) = false := beq_false_of_ne hi0
      simp only [dExpr, dArg, hi0, hbeq, Bool.false_eq_true, ↓reduceIte, evalExpr, hdigits4]
      have h4iLt : 4 * i < Verity.Core.Uint256.modulus := by
        have : 144 < Verity.Core.Uint256.modulus := by decide
        omega
      rw [show wordNormalize (4 * i) = 4 * i from Nat.mod_eq_of_lt h4iLt]
      simp only [Bind.bind, Option.bind, Pure.pure]
      exact congrArg some (uint256_shl_val (4 * i) digits h4iLt hdigitsLt)
  set st5 : DenoteState := { st4 with bindings := bindValue st4.bindings dName dArg }
  have hst5 : execStmt bridgeOracle [] st4 (.letVar dName dExpr) = .continue st5 :=
    execStmt_letVar_of_eval bridgeOracle [] st4 dName dExpr dArg hevD
  have hargs5 : evalExprList bridgeOracle [] st5 [.localVar dName, .localVar vName] = some [dArg, vArg] := by
    simp only [evalExprList, evalExpr, st5, lookupValue_bindValue_eq,
      lookupValue_bindValue_ne _ dName vName _ hneDV]
    simp [st4, lookupValue_bindValue_eq]
  set st6 : DenoteState := { st5 with world := wChain, bindings := bindValues st5.bindings [hName] [hVal] }
  have hst6 : execStmt bridgeOracle [] st5
      (.internalCallAssign [hName] "__yul_verify_chain" [.localVar dName, .localVar vName]) =
      .continue st6 :=
    execStmt_internalCallAssign_returned bridgeOracle [] st5 handler [hName] "__yul_verify_chain"
      [.localVar dName, .localVar vName] [dArg, vArg] [hVal] wChain hhandler hargs5 hcall rfl
  have h136Lt : 136 + 18 * i < Verity.Core.Uint256.modulus := by
    have : 1000 < Verity.Core.Uint256.modulus := by decide
    omega
  have hevOffMem : evalExpr bridgeOracle [] st6 (.literal (136 + 18 * i)) = some (136 + 18 * i) := by
    change some (wordNormalize (136 + 18 * i)) = some (136 + 18 * i)
    exact congrArg some (Nat.mod_eq_of_lt h136Lt)
  have hevH : evalExpr bridgeOracle [] st6 (.localVar hName) = some hVal := by
    simp [evalExpr, st6, bindValues, lookupValue_bindValue_eq]
  have hst7 : execStmt bridgeOracle [] st6 (.mstore (.literal (136 + 18 * i)) (.localVar hName)) =
      .continue { st6 with world := wFinal } :=
    execStmt_mstore_of_eval bridgeOracle [] st6 (.literal (136 + 18 * i)) (.localVar hName)
      (136 + 18 * i) hVal hevOffMem hevH
  refine ⟨st6.bindings, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold wotsChainStepStmts
    change execStmtList bridgeOracle [] st [_, _, _, _, _, _, _, _] = _
    rw [execStmtList, hst0]; dsimp only
    rw [execStmtList, hst1]; dsimp only
    rw [execStmtList, hst2]; dsimp only
    rw [execStmtList, hst3]; dsimp only
    rw [execStmtList, hst4]; dsimp only
    rw [execStmtList, hst5]; dsimp only
    rw [execStmtList, hst6]; dsimp only
    rw [execStmtList, hst7]; rfl
  · dsimp only [st6, st5, st4, st3, st2, st1, st0, bindValues]
    rw [lookupValue_bindValue_ne _ hName "p" _ (hne hName (by simp)).1]
    rw [lookupValue_bindValue_ne _ dName "p" _ (hne dName (by simp)).1]
    rw [lookupValue_bindValue_ne _ vName "p" _ (hne vName (by simp)).1]
    rw [lookupValue_bindValue_ne _ tVal "p" _ (hne tVal (by simp)).1]
    rw [lookupValue_bindValue_ne _ tVal "p" _ (hne tVal (by simp)).1]
    rw [lookupValue_bindValue_ne _ tOff "p" _ (hne tOff (by simp)).1]
    exact hp
  · dsimp only [st6, st5, st4, st3, st2, st1, st0, bindValues]
    rw [lookupValue_bindValue_ne _ hName "digits" _ (hne hName (by simp)).2.1]
    rw [lookupValue_bindValue_ne _ dName "digits" _ (hne dName (by simp)).2.1]
    exact hdigits4
  · dsimp only [st6, st5, st4, st3, st2, st1, st0, bindValues]
    rw [lookupValue_bindValue_ne _ hName "ok" _ (hne hName (by simp)).2.2]
    rw [lookupValue_bindValue_ne _ dName "ok" _ (hne dName (by simp)).2.2]
    rw [lookupValue_bindValue_ne _ vName "ok" _ (hne vName (by simp)).2.2]
    rw [lookupValue_bindValue_ne _ tVal "ok" _ (hne tVal (by simp)).2.2]
    rw [lookupValue_bindValue_ne _ tVal "ok" _ (hne tVal (by simp)).2.2]
    rw [lookupValue_bindValue_ne _ tOff "ok" _ (hne tOff (by simp)).2.2]
  · exact slice_writeWord_disjoint wChain.byteMemory (136 + 18 * i) 0 35 _ (by omega)
  · exact slice_writeWord_disjoint wChain.byteMemory (136 + 18 * i) 96 (40 + 18 * i) _ (by omega)

/-- The top nibble of `(digits * 2^(4*i)) % 2^256` equals `digits / 2^(256 - 4*(i+1)) % 16`. -/
theorem wotsChainDigit_eq (digits i : Nat) (hi : i < 36) (hdigitsLt : digits < 2 ^ 256) :
    ((if i = 0 then digits else (digits * 2 ^ (4 * i)) % Verity.Core.Uint256.modulus) / 2 ^ 252) =
      digits / 2 ^ (256 - 4 * (i + 1)) % 16 := by
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, Nat.zero_add, Nat.mul_one]
    have hlt16 : digits / 2 ^ 252 < 16 := by
      have h256 : (2 ^ 256 : Nat) = 16 * 2 ^ 252 := by decide
      omega
    exact (Nat.mod_eq_of_lt hlt16).symm
  · simp only [hi0, ↓reduceIte]
    have hmodEq : Verity.Core.Uint256.modulus = 2 ^ 256 := rfl
    rw [hmodEq]
    have hpow : (2 ^ 256 : Nat) = 2 ^ (256 - 4 * i) * 2 ^ (4 * i) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow2 : (2 ^ 252 : Nat) = 2 ^ (256 - 4 * (i + 1)) * 2 ^ (4 * i) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow3 : 2 ^ (256 - 4 * i) = 16 * 2 ^ (256 - 4 * (i + 1)) := by
      have h16 : (16 : Nat) = 2 ^ 4 := rfl
      rw [h16, ← Nat.pow_add]; congr 1; omega
    rw [hpow, Nat.mul_mod_mul_right, hpow2, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos (4 * i))]
    rw [hpow3, Nat.mod_mul_left_div_self]

/-- Helper: writing `hVal` at `136 + 18 * i` appends `topBytes hVal 18` to `[96, 136 + 18 * i)`. -/
private theorem slice96_writeWord_append (mem : Memory) (i hVal : Nat) :
    ((mem.writeWord (136 + 18 * i) (valueWord (Verity.Core.Uint256.ofNat hVal))).slice 96 (40 + 18 * (i + 1))).map
        (fun x => UInt8.ofNat x.val) =
      (mem.slice 96 (40 + 18 * i)).map (fun x => UInt8.ofNat x.val) ++ topBytes hVal 18 := by
  set pre := (mem.slice 96 (40 + 18 * i)).map (fun x => UInt8.ofNat x.val)
  have hpreLen : pre.length = 40 + 18 * i := by simp [pre, Memory.slice]
  have hlen : (((mem.writeWord (136 + 18 * i) (valueWord (Verity.Core.Uint256.ofNat hVal))).slice 96
      (40 + 18 * (i + 1))).map (fun x => UInt8.ofNat x.val)).length =
      (pre ++ topBytes hVal 18).length := by
    simp [Memory.slice, topBytes, hpreLen]; omega
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have hkBound : k < 40 + 18 * (i + 1) := by simp [Memory.slice] at hk1; exact hk1
  simp only [List.getElem_map, Memory.slice, List.getElem_range]
  by_cases hlt : k < 40 + 18 * i
  · rw [readByte_writeWord_outside mem (136 + 18 * i) (96 + k) _ (by omega)]
    rw [List.getElem_append_left (by omega)]
    simp [pre, Memory.slice]
  · rw [readByte_writeWord_inside mem (136 + 18 * i) (96 + k) _ (by omega) (by omega)]
    rw [valueWord_byte_eq hVal (96 + k - (136 + 18 * i)) (by omega)]
    rw [List.getElem_append_right (by omega)]
    simp only [hpreLen, topBytes, List.getElem_map, List.getElem_range]
    rw [show 96 + k - (136 + 18 * i) = k - (40 + 18 * i) by omega]

/-- Helper: `mstore(35, i * 2^248)` sets `[0, 39)` to `prefix35 ++ [UInt8.ofNat i, 0, 0, 0]`
    while preserving `[96, ∞)`. -/
private theorem slice39_after_mstore35 (mem : Memory) (i : Nat) (hi : i < 256) :
    ((mem.writeWord 35 (valueWord (Verity.Core.Uint256.ofNat (i * 2 ^ 248)))).slice 0 39).map
        (fun x => UInt8.ofNat x.val) =
      (mem.slice 0 35).map (fun x => UInt8.ofNat x.val) ++ [UInt8.ofNat i, 0, 0, 0] := by
  set pre := (mem.slice 0 35).map (fun x => UInt8.ofNat x.val)
  have hpreLen : pre.length = 35 := by simp [pre, Memory.slice]
  have hlen : (((mem.writeWord 35 (valueWord (Verity.Core.Uint256.ofNat (i * 2 ^ 248)))).slice 0 39).map
      (fun x => UInt8.ofNat x.val)).length =
      (pre ++ [UInt8.ofNat i, 0, 0, 0]).length := by
    simp [Memory.slice, hpreLen]
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have hk39 : k < 39 := by simp [Memory.slice] at hk1; exact hk1
  simp only [List.getElem_map, Memory.slice, List.getElem_range]
  by_cases hlt : k < 35
  · rw [readByte_writeWord_outside mem 35 (0 + k) _ (by omega)]
    rw [List.getElem_append_left (by omega)]
    simp [pre, Memory.slice]
  · rw [readByte_writeWord_inside mem 35 (0 + k) _ (by omega) (by omega)]
    rw [valueWord_byte_eq (i * 2 ^ 248) (0 + k - 35) (by omega)]
    rw [List.getElem_append_right (by omega)]
    simp only [hpreLen]
    have hcases : k = 35 ∨ k = 36 ∨ k = 37 ∨ k = 38 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp only [Nat.zero_add, Nat.sub_self, Nat.sub_zero,
        Nat.mul_div_left i (Nat.two_pow_pos 248), Nat.mod_eq_of_lt hi]
      rfl
    · simp only [Nat.zero_add, show 36 - 35 = 1 by rfl, show 31 - 1 = 30 by rfl,
        show i * 2 ^ 248 = (i * 256) * 2 ^ 240 by ring,
        Nat.mul_div_left (i * 256) (Nat.two_pow_pos 240), Nat.mul_mod_left]
      rfl
    · simp only [Nat.zero_add, show 37 - 35 = 2 by rfl, show 31 - 2 = 29 by rfl,
        show i * 2 ^ 248 = (i * 256 * 256) * 2 ^ 232 by ring,
        Nat.mul_div_left (i * 256 * 256) (Nat.two_pow_pos 232), Nat.mul_mod_left]
      rfl
    · simp only [Nat.zero_add, show 38 - 35 = 3 by rfl, show 31 - 3 = 28 by rfl,
        show i * 2 ^ 248 = (i * 256 * 256 * 256) * 2 ^ 224 by ring,
        Nat.mul_div_left (i * 256 * 256 * 256) (Nat.two_pow_pos 224), Nat.mul_mod_left]
      rfl

/-- Helper: `calldataloadWord` is always `< 2^256` whenever `4 ≤ off`. -/
private theorem calldataloadWord_lt_modulus (sel : Nat) (cd : List Nat) (off : Nat) (hoff : 4 ≤ off) :
    calldataloadWord sel cd off < Verity.Core.Uint256.modulus := by
  unfold calldataloadWord
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only
  split <;> exact Nat.mod_lt _ (by decide)

/-- Helper: executing the first `n` (`n ≤ 36`) iterations of `wotsChainStepStmts` via `handler`
    populates `[96, 136 + 18 * n)` with the prefix `[96, 136)` followed by the `n` chain endpoints. -/
theorem exec_wotsChainLoop
    (handler : InternalCallHandler) (p digits : Nat)
    (prefix35 wotsPkHeader : Bytes)
    (hChainSpec : ∀ (w0 : Verity.ContractState) (i dArg vArg : Nat),
      i < 36 →
      dArg < Verity.Core.Uint256.modulus →
      vArg < Verity.Core.Uint256.modulus →
      (w0.byteMemory.slice 0 39).map (fun x => UInt8.ofNat x.val) =
        prefix35 ++ [UInt8.ofNat i, 0, 0, 0] →
      ∃ w1 : Verity.ContractState,
        handler "__yul_verify_chain" [dArg, vArg] w0 =
          .returned w1 [iterChainWord (prefix35 ++ [UInt8.ofNat i, 0, 0, 0]) vArg
            (dArg / 2 ^ 252) (15 - dArg / 2 ^ 252)] ∧
        w1.byteMemory.slice 0 35 = w0.byteMemory.slice 0 35 ∧
        (∀ off len, 96 ≤ off → w1.byteMemory.slice off len = w0.byteMemory.slice off len) ∧
        w1.calldata = w0.calldata) :
    ∀ (n : Nat) (_hn : n ≤ 36) (st : DenoteState),
      st.internalCall = some handler →
      lookupValue st.bindings "p" = p →
      lookupValue st.bindings "digits" = digits →
      4 ≤ p →
      p + 4 + 18 * 35 < Verity.Core.Uint256.modulus →
      digits < Verity.Core.Uint256.modulus →
      (st.world.byteMemory.slice 0 35).map (fun x => UInt8.ofNat x.val) = prefix35 →
      (st.world.byteMemory.slice 96 40).map (fun x => UInt8.ofNat x.val) = wotsPkHeader →
      Coherent st.world →
      ∃ (wEnd : Verity.ContractState) (bEnd : List (String × Nat)),
        execStmtList bridgeOracle [] st ((List.range n).flatMap wotsChainStepStmts) =
          .continue { st with world := wEnd, bindings := bEnd } ∧
        lookupValue bEnd "p" = p ∧
        lookupValue bEnd "digits" = digits ∧
        lookupValue bEnd "ok" = lookupValue st.bindings "ok" ∧
        (wEnd.byteMemory.slice 0 35).map (fun x => UInt8.ofNat x.val) = prefix35 ∧
        (wEnd.byteMemory.slice 96 (40 + 18 * n)).map (fun x => UInt8.ofNat x.val) =
          wotsPkHeader ++ (List.range n).flatMap (fun i =>
            let dArg := if i = 0 then digits else (digits * 2 ^ (4 * i)) % Verity.Core.Uint256.modulus
            let vArg := calldataloadWord st.selector st.world.calldata (p + (4 + 18 * i))
            topBytes (iterChainWord (prefix35 ++ [UInt8.ofNat i, 0, 0, 0]) vArg
              (dArg / 2 ^ 252) (15 - dArg / 2 ^ 252)) 18) ∧
        wEnd.calldata = st.world.calldata ∧
        Coherent wEnd := by
  intro n
  induction n with
  | zero =>
    intro _ st _ hp hdigits _ _ _ hpre35 hhdr hcoh
    refine ⟨st.world, st.bindings, rfl, hp, hdigits, rfl, hpre35, ?_, rfl, hcoh⟩
    simpa using hhdr
  | succ k ih =>
    intro hk st hhandler hp hdigits hpGe4 hpBound hdigitsLt hpre35 hhdr hcoh
    have hkLe : k ≤ 36 := by omega
    obtain ⟨wk, bk, hexecK, hpk, hdigk, hokk, hpreK, hsliceK, hcdK, _⟩ :=
      ih hkLe st hhandler hp hdigits hpGe4 hpBound hdigitsLt hpre35 hhdr hcoh
    set stk : DenoteState := { st with world := wk, bindings := bk }
    set w0 := wk.writePhysicalMemoryValue 35 (Verity.Core.Uint256.ofNat (k * 2 ^ 248))
    have hpre0 : (w0.byteMemory.slice 0 39).map (fun x => UInt8.ofNat x.val) =
        prefix35 ++ [UInt8.ofNat k, 0, 0, 0] := by
      have h := slice39_after_mstore35 wk.byteMemory k (by omega)
      rw [hpreK] at h
      exact h
    set dArg := if k = 0 then digits else (digits * 2 ^ (4 * k)) % Verity.Core.Uint256.modulus
    have hdArgLt : dArg < Verity.Core.Uint256.modulus := by
      dsimp only [dArg]; split
      · exact hdigitsLt
      · exact Nat.mod_lt _ (by decide)
    set vArg := calldataloadWord stk.selector stk.world.calldata (p + (4 + 18 * k))
    have hvArgLt : vArg < Verity.Core.Uint256.modulus := calldataloadWord_lt_modulus _ _ _ (by omega)
    obtain ⟨wChain, hcall, hwChain35, hwChain96, hwChainCd⟩ :=
      hChainSpec w0 k dArg vArg (by omega) hdArgLt hvArgLt hpre0
    set hVal := iterChainWord (prefix35 ++ [UInt8.ofNat k, 0, 0, 0]) vArg
      (dArg / 2 ^ 252) (15 - dArg / 2 ^ 252)
    obtain ⟨bFinal, hexecStep, hpF, hdigF, hokF, h35F, h96F⟩ :=
      exec_wotsChainStep stk handler k p digits hVal wChain (by omega)
        hhandler hpk hdigk hpGe4 (by omega) hdigitsLt hcall
    set wFinal := wChain.writePhysicalMemoryValue (136 + 18 * k) (Verity.Core.Uint256.ofNat hVal)
    refine ⟨wFinal, bFinal, ?_, hpF, hdigF, hokF.trans hokk, ?_, ?_, ?_, coherent_writePhysicalMemoryValue _ _ _⟩
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          execStmtList_append _ _ _ _ _ _ hexecK]
      exact hexecStep
    · have h035 : w0.byteMemory.slice 0 35 = wk.byteMemory.slice 0 35 :=
        slice_writeWord_disjoint wk.byteMemory 35 0 35 _ (by omega)
      rw [h35F, hwChain35, h035]
      exact hpreK
    · have h096 : w0.byteMemory.slice 96 (40 + 18 * k) = wk.byteMemory.slice 96 (40 + 18 * k) :=
        slice_writeWord_disjoint wk.byteMemory 35 96 (40 + 18 * k) _ (by omega)
      have hC96 : wChain.byteMemory.slice 96 (40 + 18 * k) = wk.byteMemory.slice 96 (40 + 18 * k) :=
        (hwChain96 96 (40 + 18 * k) (by omega)).trans h096
      have hApp := slice96_writeWord_append wChain.byteMemory k hVal
      have hFinMem : wFinal.byteMemory =
          wChain.byteMemory.writeWord (136 + 18 * k) (valueWord (Verity.Core.Uint256.ofNat hVal)) := rfl
      rw [hFinMem, hApp, hC96, hsliceK, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        List.append_assoc]
      have hvEq : vArg = calldataloadWord st.selector st.world.calldata (p + (4 + 18 * k)) := by
        simp [vArg, stk, hcdK]
      dsimp only [hVal, dArg]
      rw [hvEq]
    · exact hwChainCd.trans hcdK

/-- Helper: `mstore(8, base | 7*2^96); mstore(40, M); calldatacopy(58, p, 4)` sets `[0, 62)` to
    `p8 ++ topBytes (base | 7*2^96) 32 ++ topBytes M 18 ++ srcBytes cdSrc p 4`. -/
private theorem slice62_wotsDigits
    (world : Verity.ContractState) (adrsEnc M p : Nat) (cdSrc : Nat → Byte)
    (w3 : Verity.ContractState)
    (hw3 : w3.byteMemory =
      ((world.byteMemory.writeWord 8 (valueWord (Verity.Core.Uint256.ofNat adrsEnc))).writeWord
        40 (valueWord (Verity.Core.Uint256.ofNat M))).copyFrom cdSrc 58 p 4) :
    (w3.byteMemory.slice 0 62).map (fun x => UInt8.ofNat x.val) =
      (world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) ++
        topBytes adrsEnc 32 ++ topBytes M 18 ++ srcBytes cdSrc p 4 := by
  set p8 := (world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val)
  set a32 := topBytes adrsEnc 32
  set m18 := topBytes M 18
  set c4 := srcBytes cdSrc p 4
  have hp8Len : p8.length = 8 := by simp [p8, Memory.slice]
  have ha32Len : a32.length = 32 := by simp [a32, topBytes]
  have hm18Len : m18.length = 18 := by simp [m18, topBytes]
  have hc4Len : c4.length = 4 := by simp [c4, srcBytes]
  have hlen : ((w3.byteMemory.slice 0 62).map (fun x => UInt8.ofNat x.val)).length =
      (p8 ++ a32 ++ m18 ++ c4).length := by
    simp [Memory.slice, hp8Len, ha32Len, hm18Len, hc4Len]
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have hk62 : k < 62 := by simp [Memory.slice] at hk1; exact hk1
  simp only [List.getElem_map, Memory.slice, List.getElem_range]
  rw [hw3]
  by_cases hlt58 : k < 58
  · rw [readByte_copyFrom_outside _ cdSrc 58 p 4 (0 + k) (by omega)]
    have hL58 : k < (p8 ++ a32 ++ m18).length := by simp [hp8Len, ha32Len, hm18Len]; omega
    rw [List.getElem_append_left hL58]
    by_cases hlt40 : k < 40
    · rw [readByte_writeWord_outside _ 40 (0 + k) _ (by omega)]
      have hL40 : k < (p8 ++ a32).length := by simp [hp8Len, ha32Len]; omega
      rw [List.getElem_append_left hL40]
      by_cases hlt8 : k < 8
      · rw [readByte_writeWord_outside _ 8 (0 + k) _ (by omega)]
        rw [List.getElem_append_left (by omega)]
        simp [p8, Memory.slice]
      · rw [readByte_writeWord_inside _ 8 (0 + k) _ (by omega) (by omega)]
        rw [valueWord_byte_eq adrsEnc (0 + k - 8) (by omega)]
        rw [List.getElem_append_right (by omega)]
        simp only [hp8Len, a32, topBytes, List.getElem_map, List.getElem_range, Nat.zero_add]
    · rw [readByte_writeWord_inside _ 40 (0 + k) _ (by omega) (by omega)]
      rw [valueWord_byte_eq M (0 + k - 40) (by omega)]
      have h40 : (p8 ++ a32).length = 40 := by simp [hp8Len, ha32Len]
      rw [List.getElem_append_right (by omega)]
      simp only [h40, m18, topBytes, List.getElem_map, List.getElem_range, Nat.zero_add]
  · rw [readByte_copyFrom_inside _ cdSrc 58 p 4 (0 + k) (by omega) (by omega)]
    have h58 : (p8 ++ a32 ++ m18).length = 58 := by simp [hp8Len, ha32Len, hm18Len]
    rw [List.getElem_append_right (by omega)]
    simp only [h58, c4, srcBytes, List.getElem_map, List.getElem_range, Nat.zero_add]

/-- Helper: `mstore(off + 8, w)` sets `[off, off + 8 + k)` (`k ≤ 32`) to `prefix8 ++ topBytes w k`. -/
private theorem slice_after_mstore_plus8 (mem : Memory) (off k w : Nat) (hk : k ≤ 32) :
    ((mem.writeWord (off + 8) (valueWord (Verity.Core.Uint256.ofNat w))).slice off (8 + k)).map
        (fun x => UInt8.ofNat x.val) =
      (mem.slice off 8).map (fun x => UInt8.ofNat x.val) ++ topBytes w k := by
  set p8 := (mem.slice off 8).map (fun x => UInt8.ofNat x.val)
  have hp8Len : p8.length = 8 := by simp [p8, Memory.slice]
  have hlen : (((mem.writeWord (off + 8) (valueWord (Verity.Core.Uint256.ofNat w))).slice off (8 + k)).map
      (fun x => UInt8.ofNat x.val)).length = (p8 ++ topBytes w k).length := by
    simp [Memory.slice, topBytes, hp8Len]
  apply List.ext_getElem hlen
  intro j hj1 hj2
  have hjBound : j < 8 + k := by simp [Memory.slice] at hj1; exact hj1
  simp only [List.getElem_map, Memory.slice, List.getElem_range]
  by_cases hlt8 : j < 8
  · rw [readByte_writeWord_outside mem (off + 8) (off + j) _ (by omega)]
    rw [List.getElem_append_left (by omega)]
    simp [p8, Memory.slice]
  · rw [readByte_writeWord_inside mem (off + 8) (off + j) _ (by omega) (by omega)]
    rw [valueWord_byte_eq w (off + j - (off + 8)) (by omega)]
    rw [List.getElem_append_right (by omega)]
    simp only [hp8Len, topBytes, List.getElem_map, List.getElem_range]
    rw [show off + j - (off + 8) = j - 8 by omega]

/-- Helper: `Uint256.or` of two words `< 2^256` equals `a ||| b`. -/
private theorem uint256_or_val (a b : Nat)
    (ha : a < Verity.Core.Uint256.modulus) (hb : b < Verity.Core.Uint256.modulus) :
    ((Verity.Core.Uint256.ofNat a).or (Verity.Core.Uint256.ofNat b)).val = a ||| b := by
  unfold Verity.Core.Uint256.or Verity.Core.Uint256.ofNat
  dsimp only
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hlt : a ||| b < Verity.Core.Uint256.modulus := by
    have : a ||| b < 2 ^ 256 := Nat.or_lt_two_pow ha hb
    exact this
  exact Nat.mod_eq_of_lt hlt

private theorem toNat_digestBytes_lt_mod (d : Vector UInt64 4) :
    leanSphincs.Spec.toNat (leanSphincs.Keccak.digestBytes d) < Verity.Core.Uint256.modulus := by
  have hwordLen : ∀ x : UInt64, (leanSphincs.Keccak.wordBytes x).length = 8 := by
    intro x; simp [leanSphincs.Keccak.wordBytes]
  have hlen : (leanSphincs.Keccak.digestBytes d).length = 32 := by
    unfold leanSphincs.Keccak.digestBytes
    rw [List.length_flatMap]
    have hmap : d.toList.map (fun x => (leanSphincs.Keccak.wordBytes x).length) =
        List.replicate d.toList.length 8 := by
      rw [List.map_congr_left (fun x _ => hwordLen x), List.map_const']
    rw [hmap, List.sum_replicate, d.length_toList]
    rfl
  have hlt : ∀ (bs : Bytes), leanSphincs.Spec.toNat bs < 256 ^ bs.length := by
    intro bs
    have hfold : ∀ (l : Bytes) (acc : Nat),
        l.foldl (fun n byte => 256 * n + byte.toNat) acc < (acc + 1) * 256 ^ l.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons b rest ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, Nat.pow_succ]
        have hb : b.toNat < 256 := UInt8.toNat_lt b
        have hstep := ih (256 * acc + b.toNat)
        have hle : (256 * acc + b.toNat + 1) * 256 ^ rest.length ≤
            (acc + 1) * (256 ^ rest.length * 256) := by
          have h1 : 256 * acc + b.toNat + 1 ≤ (acc + 1) * 256 := by omega
          calc (256 * acc + b.toNat + 1) * 256 ^ rest.length
              ≤ ((acc + 1) * 256) * 256 ^ rest.length := Nat.mul_le_mul_right _ h1
            _ = (acc + 1) * (256 ^ rest.length * 256) := by ring
        exact Nat.lt_of_lt_of_le hstep hle
    simpa [leanSphincs.Spec.toNat] using hfold bs 0
  have hpow : (256 ^ 32 : Nat) = Verity.Core.Uint256.modulus := by decide
  rw [← hpow, ← hlen]
  exact hlt _

/-- **Main Literal-Model `__yul_verify_wots` Theorem**:
    Executing the literal 302-statement `exactWotsBody` (= `importedWotsFn.body`) computes:
    - `digits = keccak256(p8 ++ topBytes (base ||| 7*2^96) 32 ++ topBytes M 18 ++ counter4)`
    - `okVal = boolWord (decide (specNibbleSum36 digits = 340))`
    - `h2Val = keccak256(p8 ++ topBytes (base ||| 1*2^96) 32 ++ 36 chain endpoints)`
    and returns `.stop wEnd [h2Val, okVal]` while preserving `[0, 8)` and `[96, 104)` (`p8`)! -/
theorem exec_exactWotsBody
    (handler : InternalCallHandler) (p8 : Bytes) (M p base : Nat) (st : DenoteState)
    (hhandler : st.internalCall = some handler)
    (hM : lookupValue st.bindings "M" = M)
    (hp : lookupValue st.bindings "p" = p)
    (hbase : lookupValue st.bindings "base" = base)
    (_hMLt : M < Verity.Core.Uint256.modulus)
    (hpGe4 : 4 ≤ p)
    (hpBound : p + 4 + 18 * 35 < Verity.Core.Uint256.modulus)
    (hbaseLt : base < Verity.Core.Uint256.modulus)
    (hp8_0 : (st.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8)
    (hp8_96 : (st.world.byteMemory.slice 96 8).map (fun x => UInt8.ofNat x.val) = p8)
    (hChainSpec : ∀ (w0 : Verity.ContractState) (i dArg vArg : Nat),
      i < 36 →
      dArg < Verity.Core.Uint256.modulus →
      vArg < Verity.Core.Uint256.modulus →
      (w0.byteMemory.slice 0 39).map (fun x => UInt8.ofNat x.val) =
        (p8 ++ topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0] →
      ∃ w1 : Verity.ContractState,
        handler "__yul_verify_chain" [dArg, vArg] w0 =
          .returned w1 [iterChainWord ((p8 ++ topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0]) vArg
            (dArg / 2 ^ 252) (15 - dArg / 2 ^ 252)] ∧
        w1.byteMemory.slice 0 35 = w0.byteMemory.slice 0 35 ∧
        (∀ off len, 96 ≤ off → w1.byteMemory.slice off len = w0.byteMemory.slice off len) ∧
        w1.calldata = w0.calldata) :
    let cdSrc := DynamicAbi.calldataPhysicalByte st.selector st.world.calldata
    let adrsEnc := base ||| (7 * 2 ^ 96)
    let adrsPk := base ||| (1 * 2 ^ 96)
    let digits := leanSphincs.Spec.toNat
      (leanSphincs.Keccak.digestBytes
        (leanSphincs.Keccak.keccak256 (p8 ++ topBytes adrsEnc 32 ++ topBytes M 18 ++ srcBytes cdSrc p 4)))
    let okVal := boolWord (decide (specNibbleSum36 digits = 340))
    let wotsPkBytes := p8 ++ topBytes adrsPk 32 ++
      (List.range 36).flatMap (fun i =>
        let dArg := if i = 0 then digits else (digits * 2 ^ (4 * i)) % Verity.Core.Uint256.modulus
        let vArg := calldataloadWord st.selector st.world.calldata (p + (4 + 18 * i))
        topBytes (iterChainWord ((p8 ++ topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0]) vArg
          (dArg / 2 ^ 252) (15 - dArg / 2 ^ 252)) 18)
    let h2Val := leanSphincs.Spec.toNat
      (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 wotsPkBytes))
    ∃ stEnd : DenoteState,
      execStmtList bridgeOracle [] st exactWotsBody = .stop stEnd ∧
      stEnd.observedReturnWords = some [h2Val, okVal] ∧
      stEnd.observedReturnBytes = st.observedReturnBytes ∧
      (stEnd.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
      (stEnd.world.byteMemory.slice 96 8).map (fun x => UInt8.ofNat x.val) = p8 ∧
      stEnd.world.calldata = st.world.calldata := by
  intro cdSrc adrsEnc adrsPk digits okVal wotsPkBytes h2Val
  have h7Lt : 7 * 2 ^ 96 < Verity.Core.Uint256.modulus := by
    have h256 : Verity.Core.Uint256.modulus = 2 ^ 160 * 2 ^ 96 := by decide
    rw [h256]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  have h1Lt : 1 * 2 ^ 96 < Verity.Core.Uint256.modulus := by
    have h256 : Verity.Core.Uint256.modulus = 2 ^ 160 * 2 ^ 96 := by decide
    rw [h256]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  -- Prologue statements [0..7]
  set st0 : DenoteState := { st with bindings := bindValue st.bindings "h_2" 0 }
  have hst0 : execStmt bridgeOracle [] st (.letVar "h_2" (.literal 0)) = .continue st0 := rfl
  set st1 : DenoteState := { st0 with bindings := bindValue st0.bindings "ok" 0 }
  have hst1 : execStmt bridgeOracle [] st0 (.letVar "ok" (.literal 0)) = .continue st1 := rfl
  have hbase1 : lookupValue st1.bindings "base" = base := by
    simp [st1, st0, lookupValue_bindValue_ne, hbase]
  have hM1 : lookupValue st1.bindings "M" = M := by
    simp [st1, st0, lookupValue_bindValue_ne, hM]
  have hp1 : lookupValue st1.bindings "p" = p := by
    simp [st1, st0, lookupValue_bindValue_ne, hp]
  have hevEnc : evalExpr bridgeOracle [] st1 (.bitOr (.localVar "base") (.literal (7 * 2 ^ 96))) =
      some adrsEnc := by
    simp only [evalExpr, hbase1]
    rw [show wordNormalize (7 * 2 ^ 96) = 7 * 2 ^ 96 from Nat.mod_eq_of_lt h7Lt]
    simp only [Bind.bind, Option.bind, Pure.pure]
    exact congrArg some (uint256_or_val base (7 * 2 ^ 96) hbaseLt h7Lt)
  set w2 := st1.world.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat adrsEnc)
  set st2 : DenoteState := { st1 with world := w2 }
  have hst2 : execStmt bridgeOracle [] st1
      (.mstore (.literal 8) (.bitOr (.localVar "base") (.literal (7 * 2 ^ 96)))) = .continue st2 :=
    execStmt_mstore_of_eval bridgeOracle [] st1 _ _ 8 adrsEnc rfl hevEnc
  set w3 := w2.writePhysicalMemoryValue 40 (Verity.Core.Uint256.ofNat M)
  set st3 : DenoteState := { st2 with world := w3 }
  have hst3 : execStmt bridgeOracle [] st2 (.mstore (.literal 40) (.localVar "M")) = .continue st3 := by
    have hevM : evalExpr bridgeOracle [] st2 (.localVar "M") = some M := by simp [evalExpr, st2, hM1]
    exact execStmt_mstore_of_eval bridgeOracle [] st2 _ _ 40 M rfl hevM
  set w4 := w3.copyPhysicalMemory (DynamicAbi.calldataPhysicalByte st3.selector st3.world.calldata) 58 p 4
  set st4 : DenoteState := { st3 with world := w4 }
  have hst4 : execStmt bridgeOracle [] st3 (.calldatacopy (.literal 58) (.localVar "p") (.literal 4)) =
      .continue st4 := by
    have hevp : evalExpr bridgeOracle [] st3 (.localVar "p") = some p := by simp [evalExpr, st3, st2, hp1]
    exact execStmt_calldatacopy_of_eval bridgeOracle [] st3 (.literal 58) (.localVar "p") (.literal 4)
      58 p 4 rfl hevp rfl
  have hslice62 : (w4.byteMemory.slice 0 62).map (fun x => UInt8.ofNat x.val) =
      p8 ++ topBytes adrsEnc 32 ++ topBytes M 18 ++ srcBytes cdSrc p 4 := by
    have h := slice62_wotsDigits st.world adrsEnc M p cdSrc w4 rfl
    rw [hp8_0] at h
    exact h
  have hevDig : evalExpr bridgeOracle [] st4 (.keccak256 (.literal 0) (.literal 62)) = some digits := by
    have hcoh4 : Coherent w4 := coherent_copyPhysicalMemory _ _ _ _ _
    simp only [evalExpr, Bind.bind, Option.bind, wordNormalize]
    rw [show (Verity.Core.Uint256.ofNat 0).val = 0 by rfl,
        show (Verity.Core.Uint256.ofNat 62).val = 62 by rfl]
    change some (bridgeOracle.keccakMemorySlice w4.memory 0 62) = some digits
    rw [bridgeOracle_keccak_of_coherent w4 hcoh4 0 62, hslice62]
  set st5 : DenoteState := { st4 with bindings := bindValue st4.bindings "digits" digits }
  have hst5 : execStmt bridgeOracle [] st4 (.letVar "digits" (.keccak256 (.literal 0) (.literal 62))) =
      .continue st5 := execStmt_letVar_of_eval bridgeOracle [] st4 "digits" _ digits hevDig
  have hbase5 : lookupValue st5.bindings "base" = base := by
    simp [st5, st4, st3, st2, lookupValue_bindValue_ne, hbase1]
  have hevPk : evalExpr bridgeOracle [] st5 (.bitOr (.localVar "base") (.literal (1 * 2 ^ 96))) =
      some adrsPk := by
    simp only [evalExpr, hbase5]
    rw [show wordNormalize (1 * 2 ^ 96) = 1 * 2 ^ 96 from Nat.mod_eq_of_lt h1Lt]
    simp only [Bind.bind, Option.bind, Pure.pure]
    exact congrArg some (uint256_or_val base (1 * 2 ^ 96) hbaseLt h1Lt)
  set w6 := w4.writePhysicalMemoryValue 104 (Verity.Core.Uint256.ofNat adrsPk)
  set st6 : DenoteState := { st5 with world := w6 }
  have hst6 : execStmt bridgeOracle [] st5
      (.mstore (.literal 104) (.bitOr (.localVar "base") (.literal (1 * 2 ^ 96)))) = .continue st6 :=
    execStmt_mstore_of_eval bridgeOracle [] st5 _ _ 104 adrsPk rfl hevPk
  set w7 := w6.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat base)
  set st7 : DenoteState := { st6 with world := w7 }
  have hst7 : execStmt bridgeOracle [] st6 (.mstore (.literal 8) (.localVar "base")) = .continue st7 := by
    have hevb : evalExpr bridgeOracle [] st6 (.localVar "base") = some base := by simp [evalExpr, st6, hbase5]
    exact execStmt_mstore_of_eval bridgeOracle [] st6 _ _ 8 base rfl hevb
  -- SWAR statements [8..11]
  have hdig7 : lookupValue st7.bindings "digits" = digits := by
    simp [st7, st6, st5, lookupValue_bindValue_eq]
  have hdigLt : digits < Verity.Core.Uint256.modulus := toNat_digestBytes_lt_mod _
  have hswar := exec_wotsSwarStmts st7 digits hdig7 hdigLt
  set d0 := digits / 2 ^ 112
  set d1 := (d0 &&& swarMask4) + ((d0 / 2 ^ 4) &&& swarMask4)
  set d2 := (d1 &&& swarMask8) + ((d1 / 2 ^ 8) &&& swarMask8)
  set stSwar : DenoteState :=
    { st7 with bindings := bindValue (bindValue (bindValue (bindValue st7.bindings "d" d0) "d" d1) "d" d2) "ok" okVal }
  -- Check memory invariants before loop: `[0, 35)` and `[96, 136)`
  have hpre0_w6 : w6.byteMemory.slice 0 8 = st.world.byteMemory.slice 0 8 := by
    have h6 := slice_writeWord_disjoint w4.byteMemory 104 0 8 (valueWord (Verity.Core.Uint256.ofNat adrsPk)) (by omega)
    have h4 := slice_copyFrom_disjoint w3.byteMemory cdSrc 58 p 4 0 8 (by omega)
    have h3 := slice_writeWord_disjoint w2.byteMemory 40 0 8 (valueWord (Verity.Core.Uint256.ofNat M)) (by omega)
    have h2 := slice_writeWord_disjoint st.world.byteMemory 8 0 8 (valueWord (Verity.Core.Uint256.ofNat adrsEnc)) (by omega)
    exact h6.trans (h4.trans (h3.trans h2))
  have hpre96_w4 : w4.byteMemory.slice 96 8 = st.world.byteMemory.slice 96 8 := by
    have h4 := slice_copyFrom_disjoint w3.byteMemory cdSrc 58 p 4 96 8 (by omega)
    have h3 := slice_writeWord_disjoint w2.byteMemory 40 96 8 (valueWord (Verity.Core.Uint256.ofNat M)) (by omega)
    have h2 := slice_writeWord_disjoint st.world.byteMemory 8 96 8 (valueWord (Verity.Core.Uint256.ofNat adrsEnc)) (by omega)
    exact h4.trans (h3.trans h2)
  have hpre35_w7 : (w7.byteMemory.slice 0 35).map (fun x => UInt8.ofNat x.val) = p8 ++ topBytes base 27 := by
    have h := slice_after_mstore_plus8 w6.byteMemory 0 27 base (by omega)
    rw [hpre0_w6, hp8_0] at h
    exact h
  have hhdr96_w7 : (w7.byteMemory.slice 96 40).map (fun x => UInt8.ofNat x.val) = p8 ++ topBytes adrsPk 32 := by
    have h7disj : w7.byteMemory.slice 96 40 = w6.byteMemory.slice 96 40 :=
      slice_writeWord_disjoint w6.byteMemory 8 96 40 _ (by omega)
    rw [h7disj]
    have h := slice_after_mstore_plus8 w4.byteMemory 96 32 adrsPk (by omega)
    rw [hpre96_w4, hp8_96] at h
    exact h
  -- 36-iteration WOTS chain loop
  have hpSwar : lookupValue stSwar.bindings "p" = p := by
    simp [stSwar, st7, st6, st5, st4, st3, st2, lookupValue_bindValue_ne, hp1]
  have hdigSwar : lookupValue stSwar.bindings "digits" = digits := by
    simp [stSwar, lookupValue_bindValue_ne, hdig7]
  have hokSwar : lookupValue stSwar.bindings "ok" = okVal := by
    simp [stSwar, lookupValue_bindValue_eq]
  have hcohSwar : Coherent stSwar.world :=
    coherent_writePhysicalMemoryValue w6 8 (Verity.Core.Uint256.ofNat base)
  obtain ⟨wEnd, bEnd, hexecLoop, _, _, hokEnd, hpre35End, hslice96End, hcdEnd, hcohEnd⟩ :=
    exec_wotsChainLoop handler p digits (p8 ++ topBytes base 27) (p8 ++ topBytes adrsPk 32)
      hChainSpec 36 (le_refl 36) stSwar hhandler hpSwar hdigSwar hpGe4 hpBound hdigLt
      hpre35_w7 hhdr96_w7 hcohSwar
  -- Epilogue: `h_2 := keccak256(96, 688); returnValues [h_2, ok]`
  set stLoop : DenoteState := { stSwar with world := wEnd, bindings := bEnd }
  have hslice688 : (wEnd.byteMemory.slice 96 688).map (fun x => UInt8.ofNat x.val) = wotsPkBytes := by
    have hEq := hslice96End
    have hcd7 : stSwar.world.calldata = st.world.calldata := rfl
    have hsel7 : stSwar.selector = st.selector := rfl
    simpa [wotsPkBytes, hcd7, hsel7] using hEq
  have hevH2 : evalExpr bridgeOracle [] stLoop (.keccak256 (.literal 96) (.literal 688)) = some h2Val := by
    simp only [evalExpr, Bind.bind, Option.bind, wordNormalize]
    rw [show (Verity.Core.Uint256.ofNat 96).val = 96 by rfl,
        show (Verity.Core.Uint256.ofNat 688).val = 688 by rfl]
    change some (bridgeOracle.keccakMemorySlice wEnd.memory 96 688) = some h2Val
    rw [bridgeOracle_keccak_of_coherent wEnd hcohEnd 96 688, hslice688]
  set stFin : DenoteState := { stLoop with bindings := bindValue bEnd "h_2" h2Val }
  have hstAssign : execStmt bridgeOracle [] stLoop (.assignVar "h_2" (.keccak256 (.literal 96) (.literal 688))) =
      .continue stFin := execStmt_assignVar_of_eval bridgeOracle [] stLoop "h_2" _ h2Val hevH2
  have hretEval : evalExprList bridgeOracle [] stFin [.localVar "h_2", .localVar "ok"] = some [h2Val, okVal] := by
    simp only [evalExprList, evalExpr, stFin, lookupValue_bindValue_eq]
    have hne : ("h_2" : String) ≠ "ok" := by decide
    rw [lookupValue_bindValue_ne _ "h_2" "ok" h2Val hne, hokEnd, hokSwar]
    rfl
  have hh2Norm : wordNormalize h2Val = h2Val :=
    Nat.mod_eq_of_lt (toNat_digestBytes_lt_mod _)
  have hokNorm : wordNormalize okVal = okVal := by
    dsimp only [okVal, boolWord]
    split <;> rfl
  set stEnd : DenoteState :=
    { stFin with observedReturnWords := some [h2Val, okVal], observedStop := false }
  have hstRet : execStmt bridgeOracle [] stFin (.returnValues [.localVar "h_2", .localVar "ok"]) =
      .stop stEnd := by
    have h := execStmt_returnValues_of_eval bridgeOracle [] stFin [.localVar "h_2", .localVar "ok"]
      [h2Val, okVal] hretEval
    simpa [stEnd, hh2Norm, hokNorm] using h
  have htakeSlice : ∀ (mem : Memory) (off k n : Nat), k ≤ n →
      (mem.slice off n).take k = mem.slice off k := by
    intro mem off k n hkn
    simp only [Memory.slice, ← List.map_take, List.take_range, Nat.min_eq_left hkn]
  have hp8Len : p8.length = 8 := by rw [← hp8_0]; simp [Memory.slice]
  have hp8End0 : (wEnd.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8 := by
    have h := congrArg (List.take 8) hpre35End
    rw [← List.map_take, htakeSlice _ 0 8 35 (by omega),
        List.take_append_of_le_length (Nat.le_of_eq hp8Len.symm),
        List.take_of_length_le (Nat.le_of_eq hp8Len)] at h
    exact h
  have hp8End96 : (wEnd.byteMemory.slice 96 8).map (fun x => UInt8.ofNat x.val) = p8 := by
    have h := congrArg (List.take 8) hslice688
    dsimp only [wotsPkBytes] at h
    rw [← List.map_take, htakeSlice _ 96 8 688 (by omega), List.append_assoc,
        List.take_append_of_le_length (Nat.le_of_eq hp8Len.symm),
        List.take_of_length_le (Nat.le_of_eq hp8Len)] at h
    exact h
  refine ⟨stEnd, ?_, rfl, rfl, hp8End0, hp8End96, hcdEnd⟩
  have hPrologue : execStmtList bridgeOracle [] st
      [ .letVar "h_2" (.literal 0)
      , .letVar "ok" (.literal 0)
      , .mstore (.literal 8) (.bitOr (.localVar "base") (.literal (7 * 2 ^ 96)))
      , .mstore (.literal 40) (.localVar "M")
      , .calldatacopy (.literal 58) (.localVar "p") (.literal 4)
      , .letVar "digits" (.keccak256 (.literal 0) (.literal 62))
      , .mstore (.literal 104) (.bitOr (.localVar "base") (.literal (1 * 2 ^ 96)))
      , .mstore (.literal 8) (.localVar "base")
      ] = .continue st7 := by
    rw [execStmtList, hst0]; dsimp only
    rw [execStmtList, hst1]; dsimp only
    rw [execStmtList, hst2]; dsimp only
    rw [execStmtList, hst3]; dsimp only
    rw [execStmtList, hst4]; dsimp only
    rw [execStmtList, hst5]; dsimp only
    rw [execStmtList, hst6]; dsimp only
    rw [execStmtList, hst7]; rfl
  unfold exactWotsBody
  rw [List.append_assoc, List.append_assoc]
  rw [execStmtList_append _ _ _ _ _ _ hPrologue]
  rw [execStmtList_append _ _ _ _ _ _ hswar]
  rw [execStmtList_append _ _ _ _ _ _ hexecLoop]
  rw [execStmtList, hstAssign]; dsimp only
  rw [execStmtList, hstRet]

end Bridge.SpecBridge.DenoteWotsModel
