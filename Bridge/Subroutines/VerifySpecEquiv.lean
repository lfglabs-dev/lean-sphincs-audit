import Bridge.Subroutines.SubroutineContracts
import Bridge.SpecBridge.DenoteVerifyEquiv
import Bridge.Subroutines.XReachesFors
import Bridge.Subroutines.ToChunksLemmas

/-!
# Functional Equivalence: `Model.*` ↔ `leanSphincs.Spec.verify` (`Bridge.Subroutines.VerifySpecEquiv`)

Proves the pure mathematical equivalence between the `Model.*` functional specifications
returned by `XReachesFors`, `XReachesWots`, `XReachesPath5`, and `XReachesPath18` and
`Bridge.Statement.evalSpecVerify` / `Bridge.Statement.expectedVerdict`:
1. `topBytes_toNat_eq_take`: `topBytes (Spec.toNat bs) k = bs.take k` for `bs.length = 32`, `k ≤ 32`.
2. `adrs_word_eq`: `topBytes P 8 ++ topBytes adrsWord 32 = topBytes P 18 ++ Spec.adrs ...`.
3. `iterChainWord_eq_evalChain`: `Model.chain` matches `Spec.chain`.
4. `model_path5_eq_evalClimb`, `model_path18_eq_evalClimb`, `forsWord_eq_evalForsTree`.
5. `model_wots_eq_evalWots`: `Model.wots` matches `Spec.wotsPkFromSig`.
6. `evalSpecVerify_eq_of_len`: unfolds `evalSpecVerify` cleanly to digest + FORS + 3 layers.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`.
-/

open Bridge.Statement
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec
open Bridge.SpecBridge.DenotePathEquiv
open Bridge.SpecBridge.DenotePathModel Bridge.SpecBridge.DenotePathLoop
open Bridge.SpecBridge.DenotePathFull Bridge.SpecBridge.DenoteChainFull
open Bridge.SpecBridge.DenoteWotsEquiv Bridge.SpecBridge.DenoteVerifyEquiv
open Bridge.SpecBridge.DenoteVerifyModel
open Bridge.Subroutines.SubroutineContracts
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

set_option maxHeartbeats 800000

namespace Bridge.Subroutines.VerifySpecEquiv

/-! ### Part 1: `topBytes`, `Spec.toNat`, `Spec.be`, and `Spec.chunks` Helpers -/

private theorem toNat_append (a b : Bytes) :
    leanSphincs.Spec.toNat (a ++ b) = leanSphincs.Spec.toNat a * 256 ^ b.length + leanSphincs.Spec.toNat b := by
  induction b using List.reverseRecOn with
  | nil => simp [leanSphincs.Spec.toNat]
  | append_singleton bs x ih =>
    have h1 : leanSphincs.Spec.toNat (a ++ (bs ++ [x])) = 256 * leanSphincs.Spec.toNat (a ++ bs) + x.toNat := by
      simp [leanSphincs.Spec.toNat, ← List.append_assoc, List.foldl_append]
    have h2 : leanSphincs.Spec.toNat (bs ++ [x]) = 256 * leanSphincs.Spec.toNat bs + x.toNat := by
      simp [leanSphincs.Spec.toNat, List.foldl_append]
    rw [h1, h2, ih, List.length_append, List.length_singleton, Nat.pow_succ]
    ring

private theorem toNat_lt_pow (bs : Bytes) :
    leanSphincs.Spec.toNat bs < 256 ^ bs.length := by
  induction bs using List.reverseRecOn with
  | nil => simp [leanSphincs.Spec.toNat]
  | append_singleton bs x ih =>
    have h2 : leanSphincs.Spec.toNat (bs ++ [x]) = 256 * leanSphincs.Spec.toNat bs + x.toNat := by
      simp [leanSphincs.Spec.toNat, List.foldl_append]
    rw [h2, List.length_append, List.length_singleton, Nat.pow_succ]
    have hx : x.toNat < 256 := x.toBitVec.isLt
    omega

theorem topBytes_toNat_eq_take (bs : Bytes) (k : Nat) (hlen : bs.length = 32) (hk : k ≤ 32) :
    topBytes (leanSphincs.Spec.toNat bs) k = bs.take k := by
  apply List.ext_getElem (by simp [topBytes, hlen]; omega)
  intro i hi1 hi2
  have hik : i < k := by simp [topBytes] at hi1; exact hi1
  simp only [topBytes, List.getElem_map, List.getElem_range, List.getElem_take]
  have hsplit : bs = bs.take i ++ [bs[i]] ++ bs.drop (i + 1) := by
    have hiLt : i < bs.length := by omega
    conv_lhs => rw [← List.take_append_drop i bs]
    rw [List.drop_eq_getElem_cons hiLt]
    simp
  have hlen2 : (bs.drop (i + 1)).length = 31 - i := by simp [hlen]
  have hpow : 2 ^ (8 * (31 - i)) = 256 ^ (31 - i) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [hpow]
  have hval : leanSphincs.Spec.toNat bs =
      (leanSphincs.Spec.toNat (bs.take i) * 256 + bs[i].toNat) * 256 ^ (31 - i) +
      leanSphincs.Spec.toNat (bs.drop (i + 1)) := by
    conv_lhs => rw [hsplit]
    rw [toNat_append, toNat_append, hlen2]
    simp [leanSphincs.Spec.toNat]
  have hremLt : leanSphincs.Spec.toNat (bs.drop (i + 1)) < 256 ^ (31 - i) := by
    rw [← hlen2]; exact toNat_lt_pow _
  have hpos : 0 < 256 ^ (31 - i) := Nat.pow_pos (by decide)
  rw [hval, Nat.mul_comm _ (256 ^ (31 - i)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hremLt, Nat.add_zero]
  have hbiLt : bs[i].toNat < 256 := bs[i].toBitVec.isLt
  have hmod : (leanSphincs.Spec.toNat (bs.take i) * 256 + bs[i].toNat) % 256 = bs[i].toNat := by
    rw [Nat.mul_comm _ 256, Nat.mul_add_mod, Nat.mod_eq_of_lt hbiLt]
  rw [hmod]
  exact UInt8.ofNat_toNat

theorem digestBytes_length (v : Vector UInt64 4) :
    (leanSphincs.Keccak.digestBytes v).length = 32 := by
  unfold leanSphincs.Keccak.digestBytes
  have hlen : v.toList.length = 4 := v.length_toList
  have hwb : ∀ w : UInt64, (leanSphincs.Keccak.wordBytes w).length = 8 := by
    intro w; simp [leanSphincs.Keccak.wordBytes]
  rw [List.length_flatMap]
  have hmap : v.toList.map (fun w => (leanSphincs.Keccak.wordBytes w).length) =
      List.replicate 4 8 := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp [hwb]
  rw [hmap]; rfl

theorem topBytes_keccak_eq_take (bs : Bytes) (k : Nat) (hk : k ≤ 32) :
    topBytes (leanSphincs.Spec.toNat (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 bs))) k =
      (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 bs)).take k :=
  topBytes_toNat_eq_take _ k (digestBytes_length _) hk

theorem topBytes_eq_take_topBytes (w k1 k2 : Nat) (h : k1 ≤ k2) :
    (topBytes w k2).take k1 = topBytes w k1 := by
  apply List.ext_getElem (by simp [topBytes]; omega)
  intro i hi1 hi2
  simp [topBytes]

theorem topBytes_mod_256_pow (w k : Nat) (hk : k ≤ 32) :
    topBytes (w % 2 ^ 256) k = topBytes w k := by
  apply List.ext_getElem (by simp [topBytes])
  intro i hi1 hi2
  have hik : i < k := by simp [topBytes] at hi1; exact hi1
  simp only [topBytes, List.getElem_map, List.getElem_range]
  congr 1
  apply Nat.eq_of_testBit_eq; intro b
  have h256 : (256 : Nat) = 2 ^ 8 := by decide
  rw [Nat.testBit_mod_two_pow (x := w % 2 ^ 256 / 2 ^ (8 * (31 - i))) (j := 8),
      Nat.testBit_mod_two_pow (x := w / 2 ^ (8 * (31 - i))) (j := 8)]
  by_cases hb : b < 8
  · simp only [hb, decide_true, Bool.true_and]
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
    rw [decide_eq_true (by omega : b + 8 * (31 - i) < 256), Bool.true_and]
  · simp [hb]

theorem be_getElem (width x i : Nat) (hi : i < width) :
    (leanSphincs.Spec.be width x)[i]'(by simp [leanSphincs.Spec.be]; exact hi) =
      UInt8.ofNat ((x / 2 ^ (8 * (width - 1 - i))) % 256) := by
  simp only [leanSphincs.Spec.be, List.getElem_map, List.getElem_reverse, List.getElem_range,
    List.length_range]
  have hpow : 256 ^ (width - 1 - i) = 2 ^ (8 * (width - 1 - i)) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  rw [hpow]
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  simp [Nat.toUInt8, UInt8.ofNat]

theorem be_4_of_lt_256 (x : Nat) (hx : x < 256) :
    leanSphincs.Spec.be 4 x = [0, 0, 0, UInt8.ofNat x] := by
  apply List.ext_getElem (by simp [leanSphincs.Spec.be])
  intro i hi1 hi2
  have hi4 : i < 4 := by simp [leanSphincs.Spec.be] at hi1; exact hi1
  rw [be_getElem 4 x i hi4]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [Nat.div_eq_of_lt (by omega : x < 2 ^ (8 * (4 - 1 - 0)))]; rfl
  · rw [Nat.div_eq_of_lt (by omega : x < 2 ^ (8 * (4 - 1 - 1)))]; rfl
  · rw [Nat.div_eq_of_lt (by omega : x < 2 ^ (8 * (4 - 1 - 2)))]; rfl
  · simp [Nat.mod_eq_of_lt hx]

theorem chunks_eq_map_range (bs : Bytes) (sz n : Nat) (hsz : 0 < sz) (hlen : bs.length = n * sz) :
    leanSphincs.Spec.chunks bs sz =
      (List.range n).map (fun i => (bs.drop (i * sz)).take sz) :=
  Bridge.Subroutines.ToChunksLemmas.toChunks_mul sz hsz n bs hlen

/-! ### Part 2: Address Packing Equivalence (`adrs_word_eq`) -/

def pTailWord (P : Nat) : Nat :=
  ((P * 2 ^ 64) % 2 ^ 256) &&& 0xffffffffffffffffffff00000000000000000000000000000000000000000000

theorem pTailWord_eq (P : Nat) :
    pTailWord P = ((P / 2 ^ 112) % 2 ^ 80) * 2 ^ 176 := by
  unfold pTailWord
  have hmask : (0xffffffffffffffffffff00000000000000000000000000000000000000000000 : Nat) =
      (2 ^ 80 - 1) <<< 176 := by
    rw [Nat.shiftLeft_eq]; decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hmask, show ((P / 2 ^ 112) % 2 ^ 80) * 2 ^ 176 = ((P / 2 ^ 112) % 2 ^ 80) <<< 176 by rw [Nat.shiftLeft_eq]]
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hi : i < 176
  · have hge : ¬ 176 ≤ i := by omega
    simp [hge]
  · have hge : 176 ≤ i := by omega
    simp only [hge, decide_true, Bool.true_and]
    by_cases hi256 : i < 256
    · have hsub : i - 176 < 80 := by omega
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true hsub, Bool.and_true]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi256, Bool.true_and]
      rw [Nat.testBit_mod_two_pow, decide_eq_true hsub, Bool.true_and]
      rw [show P * 2 ^ 64 = P <<< 64 by rw [Nat.shiftLeft_eq], Nat.testBit_shiftLeft]
      have hge64 : 64 ≤ i := by omega
      simp only [hge64, decide_true, Bool.true_and]
      rw [Nat.testBit_div_two_pow, show i - 176 + 112 = i - 64 by omega]
    · have hsub : ¬ i - 176 < 80 := by omega
      rw [Nat.testBit_two_pow_sub_one, decide_eq_false hsub, Bool.and_false]
      rw [Nat.testBit_mod_two_pow, decide_eq_false hsub, Bool.false_and]

private theorem lor_disjoint_eq_add (a b s : Nat) (hb : b < 2 ^ s) :
    (a * 2 ^ s) ||| b = a * 2 ^ s + b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, show a * 2 ^ s + b = 2 ^ s * a + b by ring,
      Nat.testBit_two_pow_mul_add _ hb,
      show a * 2 ^ s = a <<< s by rw [Nat.shiftLeft_eq],
      Nat.testBit_shiftLeft]
  by_cases hi : i < s
  · have hge : ¬ s ≤ i := by omega
    simp [hi, hge]
  · have hge : s ≤ i := by omega
    have hbi : b.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    simp [hi, hge, hbi]

private theorem byte_of_packed (hi lo s k : Nat) (hlo : lo < 2 ^ (8 * s)) :
    ((hi * 2 ^ (8 * s) + lo) / 2 ^ (8 * k)) % 256 =
      if k < s then (lo / 2 ^ (8 * k)) % 256
      else (hi / 2 ^ (8 * (k - s))) % 256 := by
  by_cases hk : k < s
  · simp only [hk, ↓reduceIte]
    have hpow : 2 ^ (8 * s) = 2 ^ (8 * (s - k)) * 2 ^ (8 * k) := by
      rw [← Nat.pow_add, show 8 * (s - k) + 8 * k = 8 * s by omega]
    have hpos : 0 < 2 ^ (8 * k) := Nat.two_pow_pos _
    rw [hpow, show hi * (2 ^ (8 * (s - k)) * 2 ^ (8 * k)) + lo =
        2 ^ (8 * k) * (hi * 2 ^ (8 * (s - k))) + lo by ring]
    rw [Nat.mul_add_div hpos]
    have h256 : 2 ^ (8 * (s - k)) = 256 * 2 ^ (8 * (s - k - 1)) := by
      have : 8 * (s - k) = 8 + 8 * (s - k - 1) := by omega
      rw [this, Nat.pow_add]
    rw [h256, show hi * (256 * 2 ^ (8 * (s - k - 1))) = 256 * (hi * 2 ^ (8 * (s - k - 1))) by ring]
    rw [Nat.mul_add_mod]
  · simp only [hk, ↓reduceIte]
    have hge : s ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ (8 * k) = 2 ^ (8 * s) * 2 ^ (8 * (k - s)) := by
      rw [← Nat.pow_add, show 8 * s + 8 * (k - s) = 8 * k by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    have hpos : 0 < 2 ^ (8 * s) := Nat.two_pow_pos _
    rw [Nat.mul_comm hi (2 ^ (8 * s)), Nat.mul_add_div hpos, Nat.div_eq_of_lt hlo, Nat.add_zero]

private theorem lor_shift_mul (a b s : Nat) :
    (a * 2 ^ s) ||| (b * 2 ^ s) = (a ||| b) * 2 ^ s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_or, show ∀ x, x * 2 ^ s = x <<< s from fun x => by rw [Nat.shiftLeft_eq],
    Nat.testBit_shiftLeft]
  by_cases hi : s ≤ i <;> simp [hi]

/-- Master address packing theorem: `topBytes P 8 ++ topBytes adrsWord 32 = topBytes P 18 ++ Spec.adrs ...`. -/
theorem adrs_word_eq
    (P layer tree typ keypair word2 word3 : Nat)
    (hL : layer < 2 ^ 8) (hT : tree < 2 ^ 64) (hTy : typ < 2 ^ 8)
    (hK : keypair < 2 ^ 32) (hW2 : word2 < 2 ^ 32) (hW3 : word3 < 2 ^ 32) :
    let adrsW :=
      pTailWord P ||| (layer * 2 ^ 168) ||| (tree * 2 ^ 104) |||
        (typ * 2 ^ 96) ||| (keypair * 2 ^ 64) ||| (word2 * 2 ^ 32) ||| word3
    topBytes P 8 ++ topBytes adrsW 32 =
      topBytes P 18 ++ leanSphincs.Spec.adrs layer tree typ keypair word2 word3 := by
  intro adrsW
  set q := pTailWord P / 2 ^ 176
  have hadrs_add : adrsW =
      (((((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8 + typ) * 2 ^ 32 + keypair) * 2 ^ 64) +
      (word2 * 2 ^ 32 + word3) := by
    have hpt : pTailWord P = q * 2 ^ 176 := by
      dsimp only [q]; rw [pTailWord_eq, Nat.mul_div_left _ (Nat.two_pow_pos 176)]
    have h1 : pTailWord P ||| (layer * 2 ^ 168) = (q * 2 ^ 8 + layer) * 2 ^ 168 := by
      rw [hpt, show q * 2 ^ 176 = (q * 2 ^ 8) * 2 ^ 168 by rw [Nat.mul_assoc, ← Nat.pow_add],
          lor_shift_mul, lor_disjoint_eq_add _ _ 8 hL]
    have h2 : ((q * 2 ^ 8 + layer) * 2 ^ 168) ||| (tree * 2 ^ 104) =
        ((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 104 := by
      rw [show (q * 2 ^ 8 + layer) * 2 ^ 168 = ((q * 2 ^ 8 + layer) * 2 ^ 64) * 2 ^ 104 by
            rw [Nat.mul_assoc, ← Nat.pow_add], lor_shift_mul, lor_disjoint_eq_add _ _ 64 hT]
    have h3 : (((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 104) ||| (typ * 2 ^ 96) =
        (((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8 + typ) * 2 ^ 96 := by
      rw [show ((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 104 =
            (((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8) * 2 ^ 96 by
            rw [Nat.mul_assoc, ← Nat.pow_add], lor_shift_mul, lor_disjoint_eq_add _ _ 8 hTy]
    have h4 : ((((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8 + typ) * 2 ^ 96) ||| (keypair * 2 ^ 64) =
        ((((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8 + typ) * 2 ^ 32 + keypair) * 2 ^ 64 := by
      rw [show (((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8 + typ) * 2 ^ 96 =
            ((((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8 + typ) * 2 ^ 32) * 2 ^ 64 by
            rw [Nat.mul_assoc, ← Nat.pow_add], lor_shift_mul, lor_disjoint_eq_add _ _ 32 hK]
    have h5 : (((((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8 + typ) * 2 ^ 32 + keypair) * 2 ^ 64) ||| (word2 * 2 ^ 32) =
        (((((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8 + typ) * 2 ^ 32 + keypair) * 2 ^ 32 + word2) * 2 ^ 32 := by
      rw [show ((((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8 + typ) * 2 ^ 32 + keypair) * 2 ^ 64 =
            (((((q * 2 ^ 8 + layer) * 2 ^ 64 + tree) * 2 ^ 8 + typ) * 2 ^ 32 + keypair) * 2 ^ 32) * 2 ^ 32 by
            rw [Nat.mul_assoc, ← Nat.pow_add], lor_shift_mul, lor_disjoint_eq_add _ _ 32 hW2]
    dsimp only [adrsW]
    rw [h1, h2, h3, h4, h5, lor_disjoint_eq_add _ _ 32 hW3]
    ring
  have hlenL : (topBytes P 8 ++ topBytes adrsW 32).length = 40 := by simp [topBytes]
  have hlenR : (topBytes P 18 ++ leanSphincs.Spec.adrs layer tree typ keypair word2 word3).length = 40 := by
    simp [topBytes, leanSphincs.Spec.adrs, leanSphincs.Spec.be]
  have hbeLen : ∀ w x, (leanSphincs.Spec.be w x).length = w := fun w x => by simp [leanSphincs.Spec.be]
  apply List.ext_getElem (hlenL.trans hlenR.symm)
  intro i hi1 hi2
  have hi40 : i < 40 := by omega
  by_cases h8 : i < 8
  · rw [List.getElem_append_left (by simp [topBytes]; omega),
        List.getElem_append_left (by simp [topBytes]; omega)]
    simp [topBytes]
  · rw [List.getElem_append_right (by simp [topBytes]; omega)]
    simp only [topBytes, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    rw [hadrs_add]
    have hptDiv : q = (P / 2 ^ 112) % 2 ^ 80 := by
      dsimp only [q]; rw [pTailWord_eq, Nat.mul_div_left _ (Nat.two_pow_pos 176)]
    rw [hptDiv]
    set k := 31 - (i - 8)
    have hk : k = 39 - i := by omega
    have hlo64 : word2 * 2 ^ 32 + word3 < 2 ^ (8 * 8) := by omega
    have hlo32 : word3 < 2 ^ (8 * 4) := hW3
    have hloK : keypair < 2 ^ (8 * 4) := hK
    have hloTy : typ < 2 ^ (8 * 1) := hTy
    have hloT : tree < 2 ^ (8 * 8) := hT
    have hloL : layer < 2 ^ (8 * 1) := hL
    rw [byte_of_packed _ _ 8 k hlo64]
    by_cases h18 : i < 18
    · rw [List.getElem_append_left (by simp [topBytes]; omega)]
      simp only [topBytes, List.getElem_map, List.getElem_range]
      rw [ite_eq_right (by omega : ¬ k < 8), byte_of_packed _ _ 4 (k - 8) hloK,
          ite_eq_right (by omega : ¬ k - 8 < 4), byte_of_packed _ _ 1 (k - 8 - 4) hloTy,
          ite_eq_right (by omega : ¬ k - 8 - 4 < 1), byte_of_packed _ _ 8 (k - 8 - 4 - 1) hloT,
          ite_eq_right (by omega : ¬ k - 8 - 4 - 1 < 8), byte_of_packed _ _ 1 (k - 8 - 4 - 1 - 8) hloL,
          ite_eq_right (by omega : ¬ k - 8 - 4 - 1 - 8 < 1)]
      congr 1
      have hidx : k - 8 - 4 - 1 - 8 - 1 = 17 - i := by omega
      rw [hidx]
      apply Nat.eq_of_testBit_eq; intro b
      rw [show (256 : Nat) = 2 ^ 8 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hb : b < 8
      · simp only [hb, decide_true, Bool.true_and]
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
        have hblt : 8 * (17 - i) + b < 80 := by omega
        rw [decide_eq_true (by omega : b + 8 * (17 - i) < 80), Bool.true_and, Nat.testBit_div_two_pow]
        congr 1; omega
      · simp [hb]
    · rw [List.getElem_append_right (by simp [topBytes]; omega)]
      simp only [topBytes, List.length_map, List.length_range, leanSphincs.Spec.adrs, List.append_assoc]
      by_cases h19 : i < 19
      · rw [List.getElem_append_left (by simp [hbeLen]; omega)]
        rw [be_getElem 1 layer (i - 18) (by omega)]
        rw [ite_eq_right (by omega : ¬ k < 8), byte_of_packed _ _ 4 (k - 8) hloK,
            ite_eq_right (by omega : ¬ k - 8 < 4), byte_of_packed _ _ 1 (k - 8 - 4) hloTy,
            ite_eq_right (by omega : ¬ k - 8 - 4 < 1), byte_of_packed _ _ 8 (k - 8 - 4 - 1) hloT,
            ite_eq_right (by omega : ¬ k - 8 - 4 - 1 < 8), byte_of_packed _ _ 1 (k - 8 - 4 - 1 - 8) hloL,
            ite_eq_left (by omega : k - 8 - 4 - 1 - 8 < 1)]
        congr 1; congr 1; congr 1; congr 1; omega
      · rw [List.getElem_append_right (by simp [hbeLen]; omega)]
        simp only [hbeLen]
        by_cases h27 : i < 27
        · rw [List.getElem_append_left (by simp [hbeLen]; omega)]
          rw [be_getElem 8 tree (i - 18 - 1) (by omega)]
          rw [ite_eq_right (by omega : ¬ k < 8), byte_of_packed _ _ 4 (k - 8) hloK,
              ite_eq_right (by omega : ¬ k - 8 < 4), byte_of_packed _ _ 1 (k - 8 - 4) hloTy,
              ite_eq_right (by omega : ¬ k - 8 - 4 < 1), byte_of_packed _ _ 8 (k - 8 - 4 - 1) hloT,
              ite_eq_left (by omega : k - 8 - 4 - 1 < 8)]
          congr 1; congr 1; congr 1; congr 1; omega
        · rw [List.getElem_append_right (by simp [hbeLen]; omega)]
          simp only [hbeLen]
          by_cases h28 : i < 28
          · rw [List.getElem_append_left (by simp [hbeLen]; omega)]
            rw [be_getElem 1 typ (i - 18 - 1 - 8) (by omega)]
            rw [ite_eq_right (by omega : ¬ k < 8), byte_of_packed _ _ 4 (k - 8) hloK,
                ite_eq_right (by omega : ¬ k - 8 < 4), byte_of_packed _ _ 1 (k - 8 - 4) hloTy,
                ite_eq_left (by omega : k - 8 - 4 < 1)]
            congr 1; congr 1; congr 1; congr 1; omega
          · rw [List.getElem_append_right (by simp [hbeLen]; omega)]
            simp only [hbeLen]
            by_cases h32 : i < 32
            · rw [List.getElem_append_left (by simp [hbeLen]; omega)]
              rw [be_getElem 4 keypair (i - 18 - 1 - 8 - 1) (by omega)]
              rw [ite_eq_right (by omega : ¬ k < 8), byte_of_packed _ _ 4 (k - 8) hloK,
                  ite_eq_left (by omega : k - 8 < 4)]
              congr 1; congr 1; congr 1; congr 1; omega
            · rw [List.getElem_append_right (by simp [hbeLen]; omega)]
              simp only [hbeLen]
              rw [ite_eq_left (by omega : k < 8), byte_of_packed _ _ 4 k hlo32]
              by_cases h36 : i < 36
              · rw [List.getElem_append_left (by simp [hbeLen]; omega)]
                rw [be_getElem 4 word2 (i - 18 - 1 - 8 - 1 - 4) (by omega)]
                rw [ite_eq_right (by omega : ¬ k < 4)]
                congr 1; congr 1; congr 1; congr 1; omega
              · rw [List.getElem_append_right (by simp [hbeLen]; omega)]
                simp only [hbeLen]
                rw [be_getElem 4 word3 (i - 18 - 1 - 8 - 1 - 4 - 4) (by omega)]
                rw [ite_eq_left (by omega : k < 4)]
                congr 1; congr 1; congr 1; congr 1; omega

/-! ### Part 3: `Model.chain` ↔ `Spec.chain` and `Model.wots` ↔ `Spec.wotsPkFromSig` -/

theorem evalChain_step_eq (P : Bytes) (layer tree leaf i : Nat) (v : Bytes) (start stop : Nat) :
    evalChain P layer tree leaf i v start stop =
      (List.range' start (stop - start)).foldl
        (fun acc j => evalTh P (leanSphincs.Spec.adrs layer tree CHAIN leaf i j) acc) v := by
  unfold evalChain leanSphincs.Spec.chain
  generalize hxs : List.range' start (stop - start) = xs
  clear hxs
  induction xs generalizing v with
  | nil => simp
  | cons j rest ih =>
    simp only [List.foldlM_cons, simulateQ_bind, List.foldl_cons]
    exact ih _

theorem iterChainWord_eq_evalChain
    (P layer tree leaf i v start : Nat)
    (hL : layer < 2 ^ 8) (hT : tree < 2 ^ 64) (hK : leaf < 2 ^ 32)
    (hi : i < 256) (hstart : start ≤ 15) :
    let base := pTailWord P ||| (layer * 2 ^ 168) ||| (tree * 2 ^ 104) ||| (leaf * 2 ^ 64)
    let prefix39 := (topBytes P 8 ++ topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0]
    topBytes (iterChainWord prefix39 v start (15 - start)) 18 =
      evalChain (topBytes P 18) layer tree leaf i (topBytes v 18) start 15 := by
  intro base prefix39
  have hprefix : ∀ j < 16, prefix39 ++ [UInt8.ofNat j] =
      topBytes P 18 ++ leanSphincs.Spec.adrs layer tree CHAIN leaf i j := by
    intro j hj
    have h0 := adrs_word_eq P layer tree 0 leaf 0 0 hL hT (Nat.two_pow_pos 8) hK (Nat.two_pow_pos 32) (Nat.two_pow_pos 32)
    dsimp only at h0
    simp only [Nat.zero_mul, Nat.or_zero] at h0
    have htake := congrArg (List.take 35) h0
    have hL35 : (topBytes P 8 ++ topBytes base 32).take 35 = topBytes P 8 ++ topBytes base 27 := by
      rw [List.take_append, List.take_of_length_le (by simp [topBytes]),
          show 35 - (topBytes P 8).length = 27 by simp [topBytes],
          topBytes_eq_take_topBytes _ 27 32 (by decide)]
    have hR35 : (topBytes P 18 ++ leanSphincs.Spec.adrs layer tree 0 leaf 0 0).take 35 =
        topBytes P 18 ++ leanSphincs.Spec.be 1 layer ++ leanSphincs.Spec.be 8 tree ++
          leanSphincs.Spec.be 1 0 ++ leanSphincs.Spec.be 4 leaf ++ [0, 0, 0] := by
      unfold leanSphincs.Spec.adrs
      rw [be_4_of_lt_256 0 (by decide)]
      set pre32 := topBytes P 18 ++ leanSphincs.Spec.be 1 layer ++ leanSphincs.Spec.be 8 tree ++
          leanSphincs.Spec.be 1 0 ++ leanSphincs.Spec.be 4 leaf
      have hlen32 : pre32.length = 32 := by simp [pre32, topBytes, leanSphincs.Spec.be]
      have hassoc : topBytes P 18 ++ (leanSphincs.Spec.be 1 layer ++ leanSphincs.Spec.be 8 tree ++
          leanSphincs.Spec.be 1 0 ++ leanSphincs.Spec.be 4 leaf ++ [0, 0, 0, UInt8.ofNat 0] ++
          [0, 0, 0, UInt8.ofNat 0]) =
          pre32 ++ [0, 0, 0, UInt8.ofNat 0, 0, 0, 0, UInt8.ofNat 0] := by
        simp [pre32, List.append_assoc]
      rw [hassoc, List.take_append, List.take_of_length_le (by omega), hlen32]
      rfl
    rw [hL35, hR35] at htake
    dsimp only [prefix39]
    rw [htake]
    unfold leanSphincs.Spec.adrs CHAIN
    rw [be_4_of_lt_256 i hi, be_4_of_lt_256 j (by omega)]
    simp [List.append_assoc]
  rw [evalChain_step_eq]
  suffices ∀ (steps start v : Nat), start + steps = 15 →
      topBytes (iterChainWord prefix39 v start steps) 18 =
        (List.range' start steps).foldl
          (fun acc j => evalTh (topBytes P 18) (leanSphincs.Spec.adrs layer tree CHAIN leaf i j) acc)
          (topBytes v 18) by
    exact this (15 - start) start v (by omega)
  intro steps
  induction steps with
  | zero => intro start v _; simp [iterChainWord]
  | succ steps ih =>
    intro start v hsum
    rw [List.range'_succ, List.foldl_cons, iterChainWord]
    rw [ih (start + 1) _ (by omega)]
    congr 1
    unfold chainStepWord
    rw [topBytes_keccak_eq_take _ 18 (by decide), evalTh_eq, ← hprefix start (by omega), List.append_assoc]

def evalWotsPkFromSig (P : Bytes) (layer tree leaf : Nat) (M sig : Bytes) : Option Bytes :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.wotsPkFromSig P layer tree leaf M sig))

private theorem mapM_eval {α β : Type} (xs : List α) (f : α → Perm β) :
    Id.run (simulateQ keccakFOracle (xs.mapM f)) =
      xs.map (fun a => Id.run (simulateQ keccakFOracle (f a))) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, simulateQ_bind, simulateQ_pure, List.map_cons]
    change (let b := Id.run (simulateQ keccakFOracle (f a));
            let bs := Id.run (simulateQ keccakFOracle (rest.mapM f));
            b :: bs) = _
    rw [ih]

private theorem nibble_extract_eq (digits i : Nat) (hdig : digits < 2 ^ 256) (hi : i < 36) :
    (if i = 0 then digits else (digits * 2 ^ (4 * i)) % 2 ^ 256) / 2 ^ 252 =
      digits / 2 ^ (256 - 4 * (i + 1)) % 16 := by
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, Nat.zero_add, Nat.mul_one]
    have hlt : digits / 2 ^ 252 < 16 := by omega
    exact (Nat.mod_eq_of_lt hlt).symm
  · simp only [hi0, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro b
    rw [Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow,
        show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow]
    by_cases hb : b < 4
    · simp only [hb, decide_true, Bool.true_and]
      have hlt256 : 252 + b < 256 := by omega
      rw [decide_eq_true (by omega : b + 252 < 256), Bool.true_and]
      rw [show digits * 2 ^ (4 * i) = digits <<< (4 * i) by rw [Nat.shiftLeft_eq],
          Nat.testBit_shiftLeft, Nat.testBit_div_two_pow]
      have hge : 4 * i ≤ b + 252 := by omega
      rw [decide_eq_true hge, Bool.true_and]
      congr 1; omega
    · simp only [hb, decide_false, Bool.false_and]
      have hge256 : ¬ b + 252 < 256 := by omega
      rw [decide_eq_false hge256, Bool.false_and]

private theorem id_run_bind {α β : Type} (a : Id α) (f : α → Id β) :
    Id.run (a >>= f) = Id.run (f (Id.run a)) := rfl

private theorem id_run_map {α β : Type} (f : α → β) (a : Id α) :
    Id.run (f <$> a) = f (Id.run a) := rfl

theorem evalWotsPkFromSig_eq (P : Bytes) (layer tree leaf : Nat) (M sig : Bytes) :
    evalWotsPkFromSig P layer tree leaf M sig =
      let x := evalDigits P layer tree leaf M (sig.take 4)
      if x.sum ≠ T then none
      else
        let ends := (chunks (sig.drop 4) N).zipIdx.map fun (value, i) =>
          evalChain P layer tree leaf i value (x.getD i 0) (W - 1)
        some (evalTh P (adrs layer tree WOTS_PK leaf) ends.flatten) := by
  unfold evalWotsPkFromSig leanSphincs.Spec.wotsPkFromSig
  rw [simulateQ_bind, id_run_bind]
  change Id.run (simulateQ keccakFOracle
    (if (evalDigits P layer tree leaf M (sig.take 4)).sum ≠ T then pure none
     else do
       let ends ← (chunks (sig.drop 4) N).zipIdx.mapM fun (value, i) ↦
         leanSphincs.Spec.chain P layer tree leaf i value ((evalDigits P layer tree leaf M (sig.take 4)).getD i 0) (W - 1)
       some <$> th P (adrs layer tree WOTS_PK leaf) ends.flatten)) = _
  dsimp only
  set x := evalDigits P layer tree leaf M (sig.take 4)
  by_cases hsum : x.sum ≠ T
  · rw [ite_eq_left hsum, ite_eq_left hsum]; rfl
  · rw [ite_eq_right hsum, ite_eq_right hsum]
    rw [simulateQ_bind, id_run_bind, simulateQ_map, id_run_map, mapM_eval]
    rfl

private theorem wots_pk_body_eq
    (P layer tree leaf p : Nat) (cdWord : Nat → Nat) (sig : Bytes) (digits : Nat)
    (hL : layer < 2 ^ 8) (hT : tree < 2 ^ 64) (hK : leaf < 2 ^ 32)
    (hdigLt : digits < 2 ^ 256)
    (hsigLen : sig.length = 4 + 36 * 18)
    (hchunks : ∀ i < 36, topBytes (cdWord (p + (4 + 18 * i))) 18 = ((sig.drop 4).drop (i * 18)).take 18) :
    let base := pTailWord P ||| (layer * 2 ^ 168) ||| (tree * 2 ^ 104) ||| (leaf * 2 ^ 64)
    let x := (List.range 36).map (fun i => digits / 2 ^ (256 - 4 * (i + 1)) % 16)
    ((chunks (sig.drop 4) N).zipIdx.map fun (value, i) =>
      evalChain (topBytes P 18) layer tree leaf i value (x.getD i 0) (W - 1)).flatten =
    (List.range 36).flatMap (fun i =>
      let dArg := if i = 0 then digits else (digits * 2 ^ (4 * i)) % Verity.Core.Uint256.modulus
      let vArg := cdWord (p + (4 + 18 * i))
      topBytes (iterChainWord ((topBytes P 8 ++ topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0])
        vArg (dArg / 2 ^ 252) (15 - dArg / 2 ^ 252)) 18) := by
  intro base x
  have hch : chunks (sig.drop 4) N = (List.range 36).map (fun i => ((sig.drop 4).drop (i * 18)).take 18) :=
    chunks_eq_map_range (sig.drop 4) 18 36 (by decide) (by simp [hsigLen])
  rw [hch, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp [List.length_zipIdx])
  intro i hi1 hi2
  have hi36 : i < 36 := by simp at hi2; exact hi2
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]
  have hdget : x.getD i 0 = digits / 2 ^ (256 - 4 * (i + 1)) % 16 := by
    simp only [x, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi36]
    rfl
  rw [hdget, ← hchunks i hi36]
  have hnib := nibble_extract_eq digits i hdigLt hi36
  have hmodEq : Verity.Core.Uint256.modulus = 2 ^ 256 := rfl
  rw [hmodEq, hnib, show W - 1 = 15 by decide]
  have hstartLe : digits / 2 ^ (256 - 4 * (i + 1)) % 16 ≤ 15 := by omega
  exact (iterChainWord_eq_evalChain P layer tree leaf i (cdWord (p + (4 + 18 * i)))
    (digits / 2 ^ (256 - 4 * (i + 1)) % 16) hL hT hK (by omega) hstartLe).symm

theorem model_wots_eq_evalWots
    (P layer tree leaf M p : Nat) (cdSrc : Nat → PhysByte) (cdWord : Nat → Nat) (sig : Bytes)
    (hL : layer < 2 ^ 8) (hT : tree < 2 ^ 64) (hK : leaf < 2 ^ 32)
    (hsigLen : sig.length = 4 + 36 * 18)
    (hcounter : srcBytes cdSrc p 4 = sig.take 4)
    (hchunks : ∀ i < 36, topBytes (cdWord (p + (4 + 18 * i))) 18 = ((sig.drop 4).drop (i * 18)).take 18) :
    let base := pTailWord P ||| (layer * 2 ^ 168) ||| (tree * 2 ^ 104) ||| (leaf * 2 ^ 64)
    let res := Model.wots (topBytes P 8) M p base cdSrc cdWord
    evalWotsPkFromSig (topBytes P 18) layer tree leaf (topBytes M 18) sig =
      if res.1 then some (topBytes res.2 18) else none := by
  intro base res
  have hadrsEnc : topBytes P 8 ++ topBytes (base ||| 7 * 2 ^ 96) 32 =
      topBytes P 18 ++ leanSphincs.Spec.adrs layer tree ENCODING leaf := by
    have h := adrs_word_eq P layer tree 7 leaf 0 0 hL hT (by decide) hK (Nat.two_pow_pos 32) (Nat.two_pow_pos 32)
    dsimp only at h
    simp only [Nat.zero_mul, Nat.or_zero] at h
    have hcomm : base ||| 7 * 2 ^ 96 =
        pTailWord P ||| layer * 2 ^ 168 ||| tree * 2 ^ 104 ||| 7 * 2 ^ 96 ||| leaf * 2 ^ 64 := by
      dsimp only [base]
      rw [Nat.or_assoc, Nat.or_comm (leaf * 2 ^ 64) (7 * 2 ^ 96), ← Nat.or_assoc]
    rw [hcomm]; exact h
  have hadrsPk : topBytes P 8 ++ topBytes (base ||| 1 * 2 ^ 96) 32 =
      topBytes P 18 ++ leanSphincs.Spec.adrs layer tree WOTS_PK leaf := by
    have h := adrs_word_eq P layer tree 1 leaf 0 0 hL hT (by decide) hK (Nat.two_pow_pos 32) (Nat.two_pow_pos 32)
    dsimp only at h
    simp only [Nat.zero_mul, Nat.or_zero] at h
    have hcomm : base ||| 1 * 2 ^ 96 =
        pTailWord P ||| layer * 2 ^ 168 ||| tree * 2 ^ 104 ||| 1 * 2 ^ 96 ||| leaf * 2 ^ 64 := by
      dsimp only [base]
      rw [Nat.or_assoc, Nat.or_comm (leaf * 2 ^ 64) (1 * 2 ^ 96), ← Nat.or_assoc]
    rw [hcomm]; exact h
  rw [evalWotsPkFromSig_eq]
  set encInput := topBytes P 8 ++ topBytes (base ||| 7 * 2 ^ 96) 32 ++ topBytes M 18 ++ srcBytes cdSrc p 4
  set digits := leanSphincs.Spec.toNat (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 encInput))
  have hdigLt : digits < 2 ^ 256 := by
    have hlt := toNat_lt_pow (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 encInput))
    rw [digestBytes_length] at hlt
    have hpow : 256 ^ 32 = 2 ^ 256 := by
      conv_lhs => rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    exact lt_of_lt_of_eq hlt hpow
  have hxEq : evalDigits (topBytes P 18) layer tree leaf (topBytes M 18) (sig.take 4) =
      (List.range 36).map (fun i => digits / 2 ^ (256 - 4 * (i + 1)) % 16) := by
    rw [evalDigits_eq, ← hcounter]
    simp only [digits, encInput, ← hadrsEnc, List.append_assoc]
  rw [hxEq]
  have hsumEq : ((List.range 36).map (fun i => digits / 2 ^ (256 - 4 * (i + 1)) % 16)).sum =
      specNibbleSum36 digits := rfl
  have hresEq : res =
      (decide (specNibbleSum36 digits = 340),
       leanSphincs.Spec.toNat (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256
        (topBytes P 8 ++ topBytes (base ||| 1 * 2 ^ 96) 32 ++
          (List.range 36).flatMap (fun i =>
            let dArg := if i = 0 then digits else (digits * 2 ^ (4 * i)) % Verity.Core.Uint256.modulus
            let vArg := cdWord (p + (4 + 18 * i))
            topBytes (iterChainWord ((topBytes P 8 ++ topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0])
              vArg (dArg / 2 ^ 252) (15 - dArg / 2 ^ 252)) 18))))) := rfl
  rw [hresEq]
  dsimp only
  by_cases hsum : specNibbleSum36 digits = 340
  · have hne : ¬ ((List.range 36).map (fun i => digits / 2 ^ (256 - 4 * (i + 1)) % 16)).sum ≠ T := by
      rw [hsumEq]; unfold T; omega
    rw [decide_eq_true hsum, ite_eq_left rfl, ite_eq_right hne]
    apply congrArg some
    have hbody := wots_pk_body_eq P layer tree leaf p cdWord sig digits hL hT hK hdigLt hsigLen hchunks
    dsimp only at hbody
    rw [evalTh_eq, hbody, topBytes_keccak_eq_take _ 18 (by decide), ← hadrsPk]
  · have hne : ((List.range 36).map (fun i => digits / 2 ^ (256 - 4 * (i + 1)) % 16)).sum ≠ T := by
      rw [hsumEq]; unfold T; omega
    rw [ite_eq_left hne, decide_eq_false hsum, ite_eq_right (by decide)]

/-! ### Part 4: `iterMerkleWord` ↔ `Spec.climb` (FORS, `path5`, `path18`) -/

def evalClimbSpec (node : Nat → Nat → Bytes → Perm Bytes) (val : Bytes) (index : Nat) (path : List Bytes) : Bytes :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.climb node val index path))

private theorem pathAdrsWord_eq_or (base h idx : Nat)
    (hb : base < 2 ^ 256) (hh : h * 2 ^ 32 < 2 ^ 256) (hi : idx < 2 ^ 256) :
    pathAdrsWord base h idx = base ||| (h * 2 ^ 32) ||| idx := by
  have h1 : base ||| (h * 2 ^ 32) < 2 ^ 256 := Nat.or_lt_two_pow hb hh
  have h2 : (base ||| (h * 2 ^ 32)) ||| idx < 2 ^ 256 := Nat.or_lt_two_pow h1 hi
  change ((base % 2 ^ 256 ||| (h * 2 ^ 32) % 2 ^ 256) % 2 ^ 256 % 2 ^ 256 ||| idx % 2 ^ 256) % 2 ^ 256 = _
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt h2]

private theorem pTailWord_lt_256 (P : Nat) : pTailWord P < 2 ^ 256 := by
  rw [pTailWord_eq]
  have hmod : (P / 2 ^ 112) % 2 ^ 80 < 2 ^ 80 := Nat.mod_lt _ (Nat.two_pow_pos 80)
  have hmul : (P / 2 ^ 112) % 2 ^ 80 * 2 ^ 176 < 2 ^ 80 * 2 ^ 176 :=
    Nat.mul_lt_mul_of_pos_right hmod (Nat.two_pow_pos 176)
  exact lt_of_lt_of_eq hmul (by rw [← Nat.pow_add])

private theorem evalClimbSpec_foldl (node : Nat → Nat → Bytes → Perm Bytes) (val : Bytes) (index : Nat) (path : List Bytes) :
    evalClimbSpec node val index path =
      path.zipIdx.foldl (fun v (sib, z) =>
        Id.run (simulateQ keccakFOracle
          (node (z + 1) (index / 2 ^ (z + 1))
            (if index / 2 ^ z % 2 = 0 then v ++ sib else sib ++ v)))) val := by
  unfold evalClimbSpec leanSphincs.Spec.climb
  generalize hxs : path.zipIdx = xs
  clear hxs
  induction xs generalizing val with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨sib, z⟩
    simp only [List.foldlM_cons, simulateQ_bind, List.foldl_cons]
    exact ih _

private theorem iterMerkleWord_eq_foldl
    (p8 : Bytes) (adrsFn : Nat → Nat → Nat) (z0 : Nat)
    (node : Nat → Nat → Bytes → Perm Bytes)
    (hnode : ∀ z i x,
      Id.run (simulateQ keccakFOracle (node z i x)) =
        (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256
          (p8 ++ topBytes (adrsFn z i) 32 ++ x))).take 18)
    (e val : Nat) (sibs : List Bytes) :
    topBytes (iterMerkleWord p8 adrsFn z0 e val sibs) 18 =
      (sibs.zipIdx z0).foldl (fun v (sib, z) =>
        Id.run (simulateQ keccakFOracle
          (node (z + 1) (e / 2 ^ (z - z0 + 1))
            (if e / 2 ^ (z - z0) % 2 = 0 then v ++ sib else sib ++ v)))) (topBytes val 18) := by
  induction sibs generalizing z0 e val with
  | nil => rfl
  | cons sib rest ih =>
    simp only [iterMerkleWord, List.zipIdx_cons, List.foldl_cons]
    rw [Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one]
    rw [ih (z0 + 1) (e / 2) _]
    unfold merkleStepWord
    rw [topBytes_keccak_eq_take _ 18 (by decide), ← hnode (z0 + 1) (e / 2)]
    have hmem : ∀ p ∈ rest.zipIdx (z0 + 1), z0 + 1 ≤ p.2 := by
      intro p hp
      have := List.mem_zipIdx hp
      omega
    generalize hxs : rest.zipIdx (z0 + 1) = xs at hmem ⊢
    generalize hv1 : Id.run (simulateQ keccakFOracle
      (node (z0 + 1) (e / 2) (if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18))) = v1
    clear hxs hv1
    induction xs generalizing v1 with
    | nil => rfl
    | cons p tl ih2 =>
      rcases p with ⟨s', z'⟩
      have hz' : z0 + 1 ≤ z' := hmem (s', z') (by simp)
      simp only [List.foldl_cons]
      have hdiv1 : e / 2 / 2 ^ (z' - (z0 + 1) + 1) = e / 2 ^ (z' - z0 + 1) := by
        rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ (z' - (z0 + 1) + 1) = 2 ^ (z' - z0 + 1) by
          rw [← Nat.pow_succ']; congr 1; omega]
      have hdiv2 : e / 2 / 2 ^ (z' - (z0 + 1)) = e / 2 ^ (z' - z0) := by
        rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ (z' - (z0 + 1)) = 2 ^ (z' - z0) by
          rw [← Nat.pow_succ']; congr 1; omega]
      rw [hdiv1, hdiv2]
      exact ih2 (fun q hq => hmem q (by simp [hq])) _

private theorem sibList_eq_chunks (src : Nat → PhysByte) (p off n : Nat) (sibs : Bytes)
    (hsibsLen : sibs.length = n * 18)
    (hsrc : ∀ k < n * 18, UInt8.ofNat (src (p + off + k)).val = sibs.getD k 0) :
    sibList src p off n = chunks sibs 18 := by
  rw [chunks_eq_map_range sibs 18 n (by decide) hsibsLen]
  induction n generalizing off sibs with
  | zero => simp [sibList]
  | succ n ih =>
    have hcons : sibList src p off (n + 1) = srcBytes src (p + off) 18 :: sibList src p (off + 18) n := rfl
    rw [hcons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · apply List.ext_getElem (by simp [srcBytes, hsibsLen, Nat.succ_mul])
      intro j hj1 hj2
      have hj18 : j < 18 := by simp [srcBytes] at hj1; exact hj1
      simp only [srcBytes, List.getElem_map, List.getElem_range, Nat.zero_mul, List.drop_zero, List.getElem_take]
      have h1 := hsrc j (by omega)
      rw [h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < sibs.length)]
      rfl
    · have ih' := ih (off + 18) (sibs.drop 18) (by simp [hsibsLen, Nat.succ_mul])
        (fun k hk => by
          have h1 := hsrc (18 + k) (by omega)
          rw [show p + (off + 18) + k = p + off + (18 + k) by omega, h1]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by omega : 18 + k < sibs.length),
              List.getElem?_eq_getElem (by simp [hsibsLen, Nat.succ_mul]; omega)]
          simp)
      rw [ih']
      apply List.map_congr_left
      intro i _
      simp [Function.comp_def, List.drop_drop, Nat.succ_mul, Nat.add_comm]

theorem model_path5_eq_evalClimb
    (P layer tree e h0 p : Nat) (src : Nat → PhysByte) (sibs : Bytes)
    (hL : layer < 2 ^ 8) (hT : tree < 2 ^ 64) (he : e < 2 ^ 32)
    (hsibsLen : sibs.length = 5 * 18)
    (hsrc : ∀ k < 90, UInt8.ofNat (src (p + k)).val = sibs.getD k 0) :
    let base := pTailWord P ||| (layer * 2 ^ 168) ||| (tree * 2 ^ 104) ||| (TREE * 2 ^ 96)
    topBytes (Model.path5 (topBytes P 8) base e h0 p src) 18 =
      evalClimbSpec (treeNode (topBytes P 18) layer tree) (topBytes h0 18) e (chunks sibs 18) := by
  intro base
  have hbaseLt : base < 2 ^ 256 := by
    dsimp only [base]
    have h1 := pTailWord_lt_256 P
    have h2 : layer * 2 ^ 168 < 2 ^ 256 := by
      have hm := Nat.mul_lt_mul_of_pos_right hL (Nat.two_pow_pos 168)
      exact lt_of_lt_of_le hm (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : tree * 2 ^ 104 < 2 ^ 256 := by
      have hm := Nat.mul_lt_mul_of_pos_right hT (Nat.two_pow_pos 104)
      exact lt_of_lt_of_le hm (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
    have h4 : TREE * 2 ^ 96 < 2 ^ 256 := by
      have hm := Nat.mul_lt_mul_of_pos_right (by unfold TREE; decide : TREE < 2 ^ 8) (Nat.two_pow_pos 96)
      exact lt_of_lt_of_le hm (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h1 h2) h3) h4
  have hnode : ∀ z i x,
      z < 2 ^ 32 → i < 2 ^ 32 →
      Id.run (simulateQ keccakFOracle (treeNode (topBytes P 18) layer tree z i x)) =
        (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256
          (topBytes P 8 ++ topBytes (pathAdrsWord base z i) 32 ++ x))).take 18 := by
    intro z i x hz hi
    unfold treeNode
    rw [show Id.run (simulateQ keccakFOracle (th _ _ _)) = evalTh _ _ _ from rfl, evalTh_eq]
    have h := adrs_word_eq P layer tree TREE 0 z i hL hT (by decide) (Nat.two_pow_pos 32) hz hi
    dsimp only at h
    simp only [Nat.zero_mul, Nat.or_zero] at h
    have hzLt : z * 2 ^ 32 < 2 ^ 256 := by
      have hm := Nat.mul_lt_mul_of_pos_right hz (Nat.two_pow_pos 32)
      exact lt_of_lt_of_le hm (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
    have hiLt : i < 2 ^ 256 := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pathAdrsWord_eq_or base z i hbaseLt hzLt hiLt, h]
  have hsibEq : sibList src p 0 5 = chunks sibs 18 :=
    sibList_eq_chunks src p 0 5 sibs hsibsLen (fun k hk => by simpa using hsrc k hk)
  unfold Model.path5
  rw [hsibEq, evalClimbSpec_foldl]
  have hlen : (chunks sibs 18).length = 5 := by
    rw [chunks_eq_map_range sibs 18 5 (by decide) hsibsLen]; simp
  have h1 := iterMerkleWord_eq_foldl (topBytes P 8) (pathAdrsWord base) 0
    (fun z i x => if z < 2 ^ 32 ∧ i < 2 ^ 32 then treeNode (topBytes P 18) layer tree z i x
                  else (·.take 18) <$> leanSphincs.Spec.keccak256 (topBytes P 8 ++ topBytes (pathAdrsWord base z i) 32 ++ x))
    (fun z i x => by
      split
      · next h => exact hnode z i x h.1 h.2
      · unfold leanSphincs.Spec.keccak256 leanSphincs.Keccak.keccak256 leanSphincs.Keccak.keccak256With
        simp only [simulateQ_map, simulateQ_bind, simulateQ_pure, simulateQ_absorbWith]; rfl)
    e h0 (chunks sibs 18)
  rw [h1]
  have hmem : ∀ q ∈ (chunks sibs 18).zipIdx, q.2 < 5 := by
    intro q hq
    have := List.mem_zipIdx hq; omega
  generalize hxs : (chunks sibs 18).zipIdx = xs at hmem ⊢
  generalize hv : topBytes h0 18 = v0
  clear hxs hv
  induction xs generalizing v0 with
  | nil => rfl
  | cons q tl ih =>
    rcases q with ⟨sib, z⟩
    have hz : z < 5 := hmem (sib, z) (by simp)
    simp only [List.foldl_cons, Nat.sub_zero]
    have hcond : z + 1 < 2 ^ 32 ∧ e / 2 ^ (z + 1) < 2 ^ 32 := ⟨by omega, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) he⟩
    rw [ite_eq_left hcond]
    exact ih (fun r hr => hmem r (by simp [hr])) _

theorem model_path18_eq_evalClimb
    (P e h0 p : Nat) (src : Nat → PhysByte) (sibs : Bytes)
    (he : e < 2 ^ 32)
    (hsibsLen : sibs.length = 18 * 18)
    (hsrc : ∀ k < 324, UInt8.ofNat (src (p + k)).val = sibs.getD k 0) :
    let base := pTailWord P ||| (2 * 2 ^ 168) ||| (TREE * 2 ^ 96)
    topBytes (Model.path18 (topBytes P 8) base e h0 p src) 18 =
      evalClimbSpec (treeNode (topBytes P 18) 2 0) (topBytes h0 18) e (chunks sibs 18) := by
  intro base
  have hbaseLt : base < 2 ^ 256 := by
    dsimp only [base]
    have h2 : 2 * 2 ^ 168 < 2 ^ 256 := by
      have hm := Nat.mul_lt_mul_of_pos_right (by decide : 2 < 2 ^ 8) (Nat.two_pow_pos 168)
      exact lt_of_lt_of_le hm (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
    have h3 : TREE * 2 ^ 96 < 2 ^ 256 := by
      have hm := Nat.mul_lt_mul_of_pos_right (by unfold TREE; decide : TREE < 2 ^ 8) (Nat.two_pow_pos 96)
      exact lt_of_lt_of_le hm (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
    exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (pTailWord_lt_256 P) h2) h3
  have hnode : ∀ z i x,
      z < 2 ^ 32 → i < 2 ^ 32 →
      Id.run (simulateQ keccakFOracle (treeNode (topBytes P 18) 2 0 z i x)) =
        (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256
          (topBytes P 8 ++ topBytes (pathAdrsWord base z i) 32 ++ x))).take 18 := by
    intro z i x hz hi
    unfold treeNode
    rw [show Id.run (simulateQ keccakFOracle (th _ _ _)) = evalTh _ _ _ from rfl, evalTh_eq]
    have h := adrs_word_eq P 2 0 TREE 0 z i (by decide) (Nat.two_pow_pos 64) (by decide) (Nat.two_pow_pos 32) hz hi
    dsimp only at h
    simp only [Nat.zero_mul, Nat.or_zero] at h
    have hzLt : z * 2 ^ 32 < 2 ^ 256 := by
      have hm := Nat.mul_lt_mul_of_pos_right hz (Nat.two_pow_pos 32)
      exact lt_of_lt_of_le hm (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega))
    have hiLt : i < 2 ^ 256 := lt_of_lt_of_le hi (Nat.pow_le_pow_right (by omega) (by omega))
    rw [pathAdrsWord_eq_or base z i hbaseLt hzLt hiLt, h]
  have hsibEq : sibList src p 0 18 = chunks sibs 18 :=
    sibList_eq_chunks src p 0 18 sibs hsibsLen (fun k hk => by simpa using hsrc k hk)
  unfold Model.path18
  rw [hsibEq, evalClimbSpec_foldl]
  have hlen : (chunks sibs 18).length = 18 := by
    rw [chunks_eq_map_range sibs 18 18 (by decide) hsibsLen]; simp
  have h1 := iterMerkleWord_eq_foldl (topBytes P 8) (pathAdrsWord base) 0
    (fun z i x => if z < 2 ^ 32 ∧ i < 2 ^ 32 then treeNode (topBytes P 18) 2 0 z i x
                  else (·.take 18) <$> leanSphincs.Spec.keccak256 (topBytes P 8 ++ topBytes (pathAdrsWord base z i) 32 ++ x))
    (fun z i x => by
      split
      · next h => exact hnode z i x h.1 h.2
      · unfold leanSphincs.Spec.keccak256 leanSphincs.Keccak.keccak256 leanSphincs.Keccak.keccak256With
        simp only [simulateQ_map, simulateQ_bind, simulateQ_pure, simulateQ_absorbWith]; rfl)
    e h0 (chunks sibs 18)
  rw [h1]
  have hmem : ∀ q ∈ (chunks sibs 18).zipIdx, q.2 < 18 := by
    intro q hq
    have := List.mem_zipIdx hq; omega
  generalize hxs : (chunks sibs 18).zipIdx = xs at hmem ⊢
  generalize hv : topBytes h0 18 = v0
  clear hxs hv
  induction xs generalizing v0 with
  | nil => rfl
  | cons q tl ih =>
    rcases q with ⟨sib, z⟩
    have hz : z < 18 := hmem (sib, z) (by simp)
    simp only [List.foldl_cons, Nat.sub_zero]
    have hcond : z + 1 < 2 ^ 32 ∧ e / 2 ^ (z + 1) < 2 ^ 32 := ⟨by omega, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) he⟩
    rw [ite_eq_left hcond]
    exact ih (fun r hr => hmem r (by simp [hr])) _

private theorem eval_take18_keccak (bs : Bytes) :
    Id.run (simulateQ keccakFOracle ((·.take 18) <$> leanSphincs.Spec.keccak256 bs)) =
      (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 bs)).take 18 := by
  unfold leanSphincs.Spec.keccak256 leanSphincs.Keccak.keccak256 leanSphincs.Keccak.keccak256With
  simp only [simulateQ_map, simulateQ_bind, simulateQ_pure, simulateQ_absorbWith]
  rfl

private theorem u256_or_val_of_lt (a b : Nat) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    (Verity.Core.Uint256.or (Verity.Core.Uint256.ofNat a) (Verity.Core.Uint256.ofNat b)).val = a ||| b := by
  have hab := Nat.or_lt_two_pow ha hb
  change (a % 2 ^ 256 ||| b % 2 ^ 256) % 2 ^ 256 = a ||| b
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]

private theorem fors_base_lt_256 (P tree leaf : Nat) (hT : tree < 2 ^ 64) (hK : leaf < 2 ^ 32) :
    pTailWord P ||| (tree * 2 ^ 104) ||| (FORS_TREE * 2 ^ 96) ||| (leaf * 2 ^ 64) < 2 ^ 256 := by
  have h1 := pTailWord_lt_256 P
  have h2 : tree * 2 ^ 104 < 2 ^ 256 := by
    have hmul : tree * 2 ^ 104 < 2 ^ 64 * 2 ^ 104 := Nat.mul_lt_mul_of_pos_right hT (Nat.two_pow_pos 104)
    exact lt_of_lt_of_le hmul (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
  have h3 : FORS_TREE * 2 ^ 96 < 2 ^ 256 := by
    have hmul : FORS_TREE * 2 ^ 96 < 2 ^ 8 * 2 ^ 96 := Nat.mul_lt_mul_of_pos_right (by unfold FORS_TREE; decide) (Nat.two_pow_pos 96)
    exact lt_of_lt_of_le hmul (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
  have h4 : leaf * 2 ^ 64 < 2 ^ 256 := by
    have hmul : leaf * 2 ^ 64 < 2 ^ 32 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hK (Nat.two_pow_pos 64)
    exact lt_of_lt_of_le hmul (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h1 h2) h3) h4

private theorem fors_step_eq
    (P tree leaf c s z : Nat) (v0 sib : Bytes)
    (hT : tree < 2 ^ 64) (hK : leaf < 2 ^ 32) (hc : c < 16) (hs : s < 1024) (hz : z < 10) :
    let base := pTailWord P ||| (tree * 2 ^ 104) ||| (FORS_TREE * 2 ^ 96) ||| (leaf * 2 ^ 64)
    let t := c * 2 ^ 10 + s
    Id.run (simulateQ keccakFOracle
      ((·.take 18) <$> leanSphincs.Spec.keccak256
        (topBytes P 8 ++ topBytes (pathAdrsWord base (z + 1) (t / 2 ^ (z + 1))) 32 ++
          (if t / 2 ^ z % 2 = 0 then v0 ++ sib else sib ++ v0)))) =
    Id.run (simulateQ keccakFOracle
      (forsNode (topBytes P 18) tree leaf c (z + 1) (s / 2 ^ (z + 1))
        (if s / 2 ^ z % 2 = 0 then v0 ++ sib else sib ++ v0))) := by
  intro base t
  have hbaseLt := fors_base_lt_256 P tree leaf hT hK
  have hdiv1 : t / 2 ^ (z + 1) = c * 2 ^ (10 - (z + 1)) + s / 2 ^ (z + 1) := by
    dsimp only [t]
    rw [show 2 ^ 10 = 2 ^ (10 - (z + 1)) * 2 ^ (z + 1) by rw [← Nat.pow_add]; congr 1; omega]
    rw [show c * (2 ^ (10 - (z + 1)) * 2 ^ (z + 1)) + s = 2 ^ (z + 1) * (c * 2 ^ (10 - (z + 1))) + s by ring]
    rw [Nat.mul_add_div (Nat.two_pow_pos _)]
  have hpar : t / 2 ^ z % 2 = s / 2 ^ z % 2 := by
    dsimp only [t]
    rw [show 2 ^ 10 = (2 ^ (10 - z - 1) * 2) * 2 ^ z by
      rw [Nat.mul_assoc, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega]
    rw [show c * ((2 ^ (10 - z - 1) * 2) * 2 ^ z) + s = 2 ^ z * (2 * (c * 2 ^ (10 - z - 1))) + s by ring]
    rw [Nat.mul_add_div (Nat.two_pow_pos _), Nat.mul_add_mod]
  rw [hpar, hdiv1]
  unfold forsNode
  rw [show Id.run (simulateQ keccakFOracle (th _ _ _)) = evalTh _ _ _ from rfl, evalTh_eq]
  have hidxLt32 : c * 2 ^ (10 - (z + 1)) + s / 2 ^ (z + 1) < 2 ^ 32 := by
    have hs' : s / 2 ^ (z + 1) ≤ s := Nat.div_le_self _ _
    have hp' : 2 ^ (10 - (z + 1)) ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    have hcm : c * 2 ^ (10 - (z + 1)) ≤ 15 * 2 ^ 10 := Nat.mul_le_mul (by omega) hp'
    omega
  have h := adrs_word_eq P 0 tree FORS_TREE leaf (z + 1) (c * 2 ^ (10 - (z + 1)) + s / 2 ^ (z + 1))
    (by decide) hT (by decide) hK (by omega) hidxLt32
  dsimp only at h
  simp only [Nat.zero_mul, Nat.or_zero] at h
  have hzLt : (z + 1) * 2 ^ 32 < 2 ^ 256 := by
    have hm := Nat.mul_lt_mul_of_pos_right (show z + 1 < 2 ^ 32 by omega) (Nat.two_pow_pos 32)
    exact lt_of_lt_of_le hm (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by decide))
  have hiLt : c * 2 ^ (10 - (z + 1)) + s / 2 ^ (z + 1) < 2 ^ 256 :=
    lt_of_lt_of_le hidxLt32 (Nat.pow_le_pow_right (by decide) (by decide))
  rw [eval_take18_keccak, pathAdrsWord_eq_or base (z + 1) _ hbaseLt hzLt hiLt, show A = 10 by decide, h]

private theorem foldl_congr_mem {α β : Type} (xs : List β) (f1 f2 : α → β → α) (init : α)
    (h : ∀ a x, x ∈ xs → f1 a x = f2 a x) :
    xs.foldl f1 init = xs.foldl f2 init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.foldl_cons]
    rw [h init x (by simp)]
    exact ih _ (fun a y hy => h a y (by simp [hy]))

theorem forsWord_eq_evalForsTree
    (P tree leaf c s leafWord p : Nat) (src : Nat → PhysByte) (opening : Bytes)
    (hT : tree < 2 ^ 64) (hK : leaf < 2 ^ 32) (hc : c < 16) (hs : s < 1024)
    (hopenLen : opening.length = 11 * 18)
    (hleaf : topBytes leafWord 18 = opening.take 18)
    (hsrc : ∀ k < 180, UInt8.ofNat (src (p + 18 + k)).val = (opening.drop 18).getD k 0) :
    let base := pTailWord P ||| (tree * 2 ^ 104) ||| (FORS_TREE * 2 ^ 96) ||| (leaf * 2 ^ 64)
    let t := (1024 * c) ||| s
    topBytes (Bridge.Subroutines.XReachesFors.forsWord (topBytes P 8) t base p leafWord src) 18 =
      let node := forsNode (topBytes P 18) tree leaf c
      let lh := Id.run (simulateQ keccakFOracle (node 0 s (opening.take 18)))
      evalClimbSpec node lh s (chunks (opening.drop 18) 18) := by
  intro base t
  have htEq : t = c * 2 ^ 10 + s := by
    dsimp only [t]
    rw [show 1024 * c = c * 2 ^ 10 by omega]
    exact lor_disjoint_eq_add c s 10 hs
  have hleafEq : topBytes (Bridge.SpecBridge.DenoteForsModel.forsLeafWord (topBytes P 8) (base ||| t) leafWord) 18 =
      Id.run (simulateQ keccakFOracle (forsNode (topBytes P 18) tree leaf c 0 s (opening.take 18))) := by
    unfold forsNode
    rw [show Id.run (simulateQ keccakFOracle (th _ _ _)) = evalTh _ _ _ from rfl, evalTh_eq,
        Bridge.SpecBridge.DenoteForsModel.forsLeafWord, topBytes_keccak_eq_take _ 18 (by decide)]
    have h := adrs_word_eq P 0 tree FORS_TREE leaf 0 (c * 2 ^ 10 + s)
      (by decide) hT (by decide) hK (Nat.two_pow_pos 32) (by omega)
    dsimp only at h
    simp only [Nat.zero_mul, Nat.or_zero] at h
    have hA0 : A - 0 = 10 := by decide
    rw [hA0, ← hleaf, htEq]
    have hbaseT : base ||| (c * 2 ^ 10 + s) = pTailWord P ||| tree * 2 ^ 104 ||| FORS_TREE * 2 ^ 96 ||| leaf * 2 ^ 64 ||| (c * 2 ^ 10 + s) := rfl
    rw [hbaseT, h]
  have hsibEq : sibList src p 18 10 = chunks (opening.drop 18) 18 :=
    sibList_eq_chunks src p 18 10 (opening.drop 18) (by simp [hopenLen]) hsrc
  unfold Bridge.Subroutines.XReachesFors.forsWord
  dsimp only
  have hbaseLt := fors_base_lt_256 P tree leaf hT hK
  have htLt : t < 2 ^ 256 := by
    rw [htEq]
    have h1 : c * 2 ^ 10 + s < 2 ^ 15 := by omega
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by decide))
  have hOrVal : (Verity.Core.Uint256.or (Verity.Core.Uint256.ofNat base) (Verity.Core.Uint256.ofNat t)).val = base ||| t :=
    u256_or_val_of_lt base t hbaseLt htLt
  rw [hOrVal, hsibEq, evalClimbSpec_foldl]
  have h1 := iterMerkleWord_eq_foldl (topBytes P 8) (pathAdrsWord base) 0
    (fun z i x => (·.take 18) <$> leanSphincs.Spec.keccak256 (topBytes P 8 ++ topBytes (pathAdrsWord base z i) 32 ++ x))
    (fun z i x => eval_take18_keccak _)
    t (Bridge.SpecBridge.DenoteForsModel.forsLeafWord (topBytes P 8) (base ||| t) leafWord)
    (chunks (opening.drop 18) 18)
  rw [h1, hleafEq]
  have hlen : (chunks (opening.drop 18) 18).length = 10 := by
    rw [chunks_eq_map_range (opening.drop 18) 18 10 (by decide) (by simp [hopenLen])]; simp
  apply foldl_congr_mem
  intro v q hq
  rcases q with ⟨sib, z⟩
  have hz : z < 10 := by
    have := List.mem_zipIdx hq; omega
  dsimp only
  simp only [Nat.sub_zero, htEq]
  exact fors_step_eq P tree leaf c s z v sib hT hK hc hs hz

/-! ### Part 5: Unfolding `evalSpecVerify` -/

def evalForsPkFromSig (P : Bytes) (tree leaf : Nat) (indices : List Nat) (sig : Bytes) : Bytes :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.forsPkFromSig P tree leaf indices sig))

theorem evalForsPkFromSig_eq (P : Bytes) (tree leaf : Nat) (indices : List Nat) (sig : Bytes) :
    evalForsPkFromSig P tree leaf indices sig =
      let roots := (indices.zip (chunks sig 198)).zipIdx.map fun ((s, opening), c) =>
        let node := forsNode P tree leaf c
        let lh := Id.run (simulateQ keccakFOracle (node 0 s (opening.take 18)))
        evalClimbSpec node lh s (chunks (opening.drop 18) 18)
      evalTh P (adrs 0 tree FORS_ROOTS leaf) roots.flatten := by
  unfold evalForsPkFromSig leanSphincs.Spec.forsPkFromSig
  rw [simulateQ_bind, id_run_bind, mapM_eval]
  dsimp only [evalTh, evalClimbSpec, A, N]
  have hmap : List.map (fun x => Id.run (simulateQ keccakFOracle
      (do let leafHash ← forsNode P tree leaf x.2 0 x.1.1 (List.take 18 x.1.2)
          climb (forsNode P tree leaf x.2) leafHash x.1.1 (chunks (List.drop 18 x.1.2) 18))))
      ((indices.zip (chunks sig ((10 + 1) * 18))).zipIdx) =
      List.map (fun ((s, opening), c) =>
        Id.run (simulateQ keccakFOracle
          (climb (forsNode P tree leaf c)
            (Id.run (simulateQ keccakFOracle (forsNode P tree leaf c 0 s (List.take 18 opening))))
            s (chunks (List.drop 18 opening) 18))))
      ((indices.zip (chunks sig 198)).zipIdx) := by
    apply List.map_congr_left
    intro item _
    rcases item with ⟨⟨s, opening⟩, c⟩
    rw [simulateQ_bind, id_run_bind]
  rw [hmap]

def evalVerifyLayer (P : Bytes) (index layer : Nat) (M sig : Bytes) : Option Bytes :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.verifyLayer P index layer M sig))

theorem evalVerifyLayer_eq (P : Bytes) (index layer : Nat) (M sig : Bytes) :
    evalVerifyLayer P index layer M sig =
      let (tree, leaf) := position index layer
      match evalWotsPkFromSig P layer tree leaf M (sig.take 652) with
      | none => none
      | some pk => some (evalClimbSpec (treeNode P layer tree) pk leaf (chunks (sig.drop 652) 18)) := by
  unfold evalVerifyLayer leanSphincs.Spec.verifyLayer
  rw [simulateQ_bind, id_run_bind]
  dsimp only [evalWotsPkFromSig, evalClimbSpec, V, N]
  cases Id.run (simulateQ keccakFOracle (wotsPkFromSig P layer (position index layer).1 (position index layer).2 M (sig.take (4 + 36 * 18)))) with
  | none => rfl
  | some pk => rw [simulateQ_map, id_run_map]

theorem evalSpecVerify_eq_of_len (P root m sig : Bytes)
    (hP : P.length = 18) (hR : root.length = 18) (hm : m.length = 36) (hsig : sig.length = 5646) :
    evalSpecVerify (P ++ root) m sig =
      let (index, indices) := evalDigest (sig.take 18) P root m
      let (tree, leaf) := position index 0
      let M := evalForsPkFromSig P tree leaf indices ((sig.drop 18).take 3168)
      let s0 := sig.drop 3186
      match evalVerifyLayer P index 0 M (s0.take 742) with
      | none => false
      | some M1 =>
        let s1 := s0.drop 742
        match evalVerifyLayer P index 1 M1 (s1.take 742) with
        | none => false
        | some M2 =>
          let s2 := s1.drop 742
          match evalVerifyLayer P index 2 M2 s2 with
          | none => false
          | some M3 => M3 == root := by
  unfold evalSpecVerify leanSphincs.Spec.verify
  have hcond : ¬ ((P ++ root).length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG) := by
    simp [N, MSG_LEN, SIG, K, A, V, LAYERS, hP, hR, hm, hsig]
  rw [ite_eq_right hcond]
  have htakeP : (P ++ root).take N = P := by
    rw [show N = P.length by rw [hP]; rfl, List.take_left]
  have hdropR : (P ++ root).drop N = root := by
    rw [show N = P.length by rw [hP]; rfl, List.drop_left]
  rw [htakeP, hdropR]
  simp only [N, K, A, V]
  rw [show 16 * (10 + 1) * 18 = 3168 by decide,
      show 18 + 3168 = 3186 by decide,
      show 4 + 36 * 18 + 5 * 18 = 742 by decide]
  rw [simulateQ_bind, id_run_bind, simulateQ_bind, id_run_bind, simulateQ_bind, id_run_bind]
  dsimp only [evalDigest, evalForsPkFromSig, evalVerifyLayer]
  cases Id.run (simulateQ keccakFOracle (verifyLayer P (Id.run (simulateQ keccakFOracle (digest (sig.take 18) P root m))).1 0
      (Id.run (simulateQ keccakFOracle (forsPkFromSig P
        (position (Id.run (simulateQ keccakFOracle (digest (sig.take 18) P root m))).1 0).1
        (position (Id.run (simulateQ keccakFOracle (digest (sig.take 18) P root m))).1 0).2
        (Id.run (simulateQ keccakFOracle (digest (sig.take 18) P root m))).2
        ((sig.drop 18).take 3168))))
      ((sig.drop 3186).take 742))) with
  | none => rfl
  | some M1 =>
    dsimp only
    rw [simulateQ_bind, id_run_bind]
    cases Id.run (simulateQ keccakFOracle (verifyLayer P (Id.run (simulateQ keccakFOracle (digest (sig.take 18) P root m))).1 1 M1
        (((sig.drop 3186).drop 742).take 742))) with
    | none => rfl
    | some M2 =>
      dsimp only
      rw [simulateQ_bind, id_run_bind]
      cases Id.run (simulateQ keccakFOracle (verifyLayer P (Id.run (simulateQ keccakFOracle (digest (sig.take 18) P root m))).1 2 M2
          (((sig.drop 3186).drop 742).drop 742))) with
      | none => rfl
      | some M3 => rfl

end Bridge.Subroutines.VerifySpecEquiv
