import Bridge.SpecBridge.DenotePathEquiv

/-!
# Compositional `Denote` WOTS+C Equivalence (`Bridge.SpecBridge.DenoteWotsEquiv`)

Proves:
1. `evalDigits_eq`: `Id.run (simulateQ keccakFOracle (leanSphincs.Spec.digits ...))` unfolds
   directly to extracting the 36 top 4-bit nibbles of `leanSphincs.Keccak.keccak256`.
2. `swarNibbleSum36_eq`: `ofReduceBool`-free, `bv_decide`-free pure `Nat` proof that
   `LeanSphincs.sol`'s 4-line SWAR formula (`wots` lines 276-279) computes the exact sum
   of the 36 top 4-bit nibbles of any 256-bit word `digits`.
3. `wotsWriteChainEnd_preserves`: memory frame lemmas showing that writing each WOTS chain
   endpoint at `0x88 + 18*i` preserves `[0x00, 0x23)` (`P ‖ ADRSc`) and `[0x60, 0x88 + 18*i)`.
-/

namespace Bridge.SpecBridge.DenoteWotsEquiv

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.DenotePathEquiv Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- Pure evaluation of `leanSphincs.Spec.digits` over `keccakFOracle`. -/
def evalDigits (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) : List Nat :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.digits P layer tree leaf M counter))

/-- `evalDigits` extracts the 36 top 4-bit nibbles of `leanSphincs.Keccak.keccak256`. -/
theorem evalDigits_eq (P : Bytes) (layer tree leaf : Nat) (M counter : Bytes) :
    evalDigits P layer tree leaf M counter =
      let h := leanSphincs.Spec.toNat
        (leanSphincs.Keccak.digestBytes
          (leanSphincs.Keccak.keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter)))
      (List.range 36).map (fun i => h / 2 ^ (256 - 4 * (i + 1)) % 16) := by
  unfold evalDigits leanSphincs.Spec.digits leanSphincs.Spec.keccak256 leanSphincs.Spec.V
    leanSphincs.Keccak.keccak256 leanSphincs.Keccak.keccak256With
  simp only [simulateQ_bind, simulateQ_map, simulateQ_pure, simulateQ_absorbWith]
  rfl

/-- Constant masks used by `LeanSphincs.sol`'s SWAR 36-nibble sum (`wots` lines 277-279). -/
def swarMask4 : Nat := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def swarMask8 : Nat := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff
def swarMult16 : Nat := 0x100010001000100010001000100010001

/-- The exact SWAR computation from `LeanSphincs.sol` (`wots` lines 276-279). -/
def swarNibbleSum36 (digits : Nat) : Nat :=
  let d0 := digits / 2 ^ 112
  let d1 := (d0 &&& swarMask4) + ((d0 / 2 ^ 4) &&& swarMask4)
  let d2 := (d1 &&& swarMask8) + ((d1 / 2 ^ 8) &&& swarMask8)
  ((d2 * swarMult16) / 2 ^ 128) % 2 ^ 16

/-- Exact sum of the 36 top 4-bit nibbles of `digits` (matching `Spec.digits`). -/
def specNibbleSum36 (digits : Nat) : Nat :=
  ((List.range 36).map (fun i => digits / 2 ^ (256 - 4 * (i + 1)) % 16)).sum

/-- Sum of the 4 nibbles of a 16-bit lane `x`. -/
private def laneSum16 (x : Nat) : Nat :=
  (x % 16) + ((x / 16) % 16) + ((x / 256) % 16) + ((x / 4096) % 16)

private theorem laneSum16_le (x : Nat) : laneSum16 x ≤ 60 := by
  unfold laneSum16
  omega

/-- Generic bitwise AND split at bit width `w`:
    `x &&& (a + 2^w * b) = (x % 2^w &&& a) + 2^w * ((x / 2^w) &&& b)` for `a < 2^w`. -/
private theorem land_split (w x a b : Nat) (ha : a < 2 ^ w) :
    x &&& (2 ^ w * b + a) = 2 ^ w * ((x / 2 ^ w) &&& b) + (x % 2 ^ w &&& a) := by
  have hx : x = 2 ^ w * (x / 2 ^ w) + x % 2 ^ w := (Nat.div_add_mod x (2 ^ w)).symm
  have hmodLt : x % 2 ^ w < 2 ^ w := Nat.mod_lt x (Nat.two_pow_pos w)
  have hlowLt : (x % 2 ^ w &&& a) < 2 ^ w := Nat.lt_of_le_of_lt Nat.and_le_right ha
  conv_lhs => rw [hx]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,
      Nat.testBit_two_pow_mul_add _ hmodLt,
      Nat.testBit_two_pow_mul_add _ ha,
      Nat.testBit_two_pow_mul_add _ hlowLt]
  by_cases hi : i < w <;> simp [hi]

/-- Step 1+2 on a single 16-bit lane: computes `laneSum16 x` cleanly without carry. -/
private theorem swar_lane16 (x : Nat) :
    let d1 := (x &&& 0x0f0f) + ((x / 16) &&& 0x0f0f)
    (d1 &&& 0x00ff) + ((d1 / 256) &&& 0x00ff) = laneSum16 x := by
  have h0f0f : (0x0f0f : Nat) = 2 ^ 8 * 0x0f + 0x0f := by decide
  have h0f : (0x0f : Nat) = 2 ^ 4 - 1 := rfl
  have h00ff : (0x00ff : Nat) = 2 ^ 8 - 1 := rfl
  have hlo : x &&& 0x0f0f = 256 * ((x / 256) % 16) + (x % 16) := by
    rw [h0f0f, land_split 8 x 0x0f 0x0f (by decide), h0f,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    have h256 : (2 ^ 8 : Nat) = 256 := rfl
    rw [h256]
    omega
  have hhi : (x / 16) &&& 0x0f0f = 256 * ((x / 4096) % 16) + ((x / 16) % 16) := by
    rw [h0f0f, land_split 8 (x / 16) 0x0f 0x0f (by decide), h0f,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    have h256 : (2 ^ 8 : Nat) = 256 := rfl
    rw [h256]
    omega
  dsimp only
  rw [hlo, hhi, h00ff, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
  have h256 : (2 ^ 8 : Nat) = 256 := rfl
  rw [h256]
  have hre : 256 * (x / 256 % 16) + x % 16 + (256 * (x / 4096 % 16) + x / 16 % 16) =
      (x % 16 + x / 16 % 16) + 256 * (x / 256 % 16 + x / 4096 % 16) := by omega
  rw [hre, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega)]
  have hlow : x % 16 + x / 16 % 16 < 256 := by omega
  have hhiLt : x / 256 % 16 + x / 4096 % 16 < 256 := by omega
  rw [Nat.mod_eq_of_lt hlow, Nat.div_eq_of_lt hlow, Nat.zero_add, Nat.mod_eq_of_lt hhiLt]
  unfold laneSum16
  omega

/-- Repeating 16-bit SWAR masks for `k` 16-bit lanes. -/
private def repMask (laneVal : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 ^ 16 * repMask laneVal k + laneVal

private theorem swarMask4_eq : swarMask4 = repMask 0x0f0f 9 := by decide
private theorem swarMask8_eq : swarMask8 = repMask 0x00ff 9 := by decide

/-- Recursive SWAR lane sum over `k` 16-bit lanes (each lane holds `laneSum16`). -/
private def lanesPacked (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 ^ 16 * lanesPacked (x / 2 ^ 16) k + laneSum16 (x % 2 ^ 16)

private theorem swar_d2_eq_lanesPacked :
    ∀ (k x : Nat),
      let d1 := (x &&& repMask 0x0f0f k) + ((x / 16) &&& repMask 0x0f0f k)
      (d1 &&& repMask 0x00ff k) + ((d1 / 256) &&& repMask 0x00ff k) = lanesPacked x k
  | 0, _ => by simp [repMask, lanesPacked]
  | k + 1, x => by
      have ih := swar_d2_eq_lanesPacked k (x / 2 ^ 16)
      dsimp only at ih ⊢
      have hdiv4 : (x / 16) / 2 ^ 16 = (x / 2 ^ 16) / 16 := by omega
      have hmod4 : (x / 16) % 2 ^ 16 &&& 0x0f0f = ((x % 2 ^ 16) / 16) &&& 0x0f0f := by
        have h1 : (x / 16) % 2 ^ 16 = 2 ^ 12 * ((x / 2 ^ 16) % 16) + (x % 2 ^ 16) / 16 := by omega
        have hlt : (x % 2 ^ 16) / 16 < 2 ^ 12 := by omega
        rw [h1]
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hlt]
        by_cases hi : i < 12
        · simp [hi]
        · have h0f : (0x0f0f : Nat).testBit i = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : (0x0f0f : Nat) < 2 ^ 12)
              (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hi, h0f]
      have h1a := land_split 16 x 0x0f0f (repMask 0x0f0f k) (by decide)
      have h1b := land_split 16 (x / 16) 0x0f0f (repMask 0x0f0f k) (by decide)
      simp only [repMask] at *
      rw [h1a, h1b, hdiv4, hmod4]
      set a1 := (x % 2 ^ 16 &&& 0x0f0f) + ((x % 2 ^ 16) / 16 &&& 0x0f0f)
      set b1 := (x / 2 ^ 16 &&& repMask 0x0f0f k) + ((x / 2 ^ 16) / 16 &&& repMask 0x0f0f k)
      have ha1Lt : a1 < 2 ^ 16 := by
        have h1 : (x % 2 ^ 16 &&& 0x0f0f) ≤ 0x0f0f := Nat.and_le_right
        have h2 : ((x % 2 ^ 16) / 16 &&& 0x0f0f) ≤ 0x0f0f := Nat.and_le_right
        omega
      have hd1eq :
          2 ^ 16 * (x / 2 ^ 16 &&& repMask 0x0f0f k) + (x % 2 ^ 16 &&& 0x0f0f) +
            (2 ^ 16 * ((x / 2 ^ 16) / 16 &&& repMask 0x0f0f k) + ((x % 2 ^ 16) / 16 &&& 0x0f0f)) =
          2 ^ 16 * b1 + a1 := by omega
      rw [hd1eq]
      have h2a := land_split 16 (2 ^ 16 * b1 + a1) 0x00ff (repMask 0x00ff k) (by decide)
      have h2b := land_split 16 ((2 ^ 16 * b1 + a1) / 256) 0x00ff (repMask 0x00ff k) (by decide)
      have hmodA : (2 ^ 16 * b1 + a1) % 2 ^ 16 = a1 := by omega
      have hdivA : (2 ^ 16 * b1 + a1) / 2 ^ 16 = b1 := by omega
      have hdiv256 : (2 ^ 16 * b1 + a1) / 256 / 2 ^ 16 = b1 / 256 := by omega
      have hmod256 : ((2 ^ 16 * b1 + a1) / 256) % 2 ^ 16 &&& 0x00ff = (a1 / 256) &&& 0x00ff := by
        have hrew : ((2 ^ 16 * b1 + a1) / 256) % 2 ^ 16 = 256 * (b1 % 256) + a1 / 256 := by omega
        rw [hrew]
        have hff : (0x00ff : Nat) = 2 ^ 8 - 1 := rfl
        rw [hff, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
        omega
      rw [h2a, h2b, hmodA, hdivA, hdiv256, hmod256]
      have hlane : (a1 &&& 0x00ff) + (a1 / 256 &&& 0x00ff) = laneSum16 (x % 2 ^ 16) :=
        swar_lane16 (x % 2 ^ 16)
      unfold lanesPacked
      have hcombine :
          2 ^ 16 * (b1 &&& repMask 0x00ff k) + (a1 &&& 0x00ff) +
            (2 ^ 16 * (b1 / 256 &&& repMask 0x00ff k) + (a1 / 256 &&& 0x00ff)) =
          2 ^ 16 * ((b1 &&& repMask 0x00ff k) + (b1 / 256 &&& repMask 0x00ff k)) +
            ((a1 &&& 0x00ff) + (a1 / 256 &&& 0x00ff)) := by omega
      rw [hcombine, hlane, ih]

/-- Exact sum of `laneSum16` across the 9 16-bit lanes of `d0 = digits / 2^112`. -/
private def totalLaneSum (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => laneSum16 (x % 2 ^ 16) + totalLaneSum (x / 2 ^ 16) k

/-- Polynomial identity for the 9-lane SWAR multiplier (`B = 2^16`). -/
private theorem swarMult16_poly :
    swarMult16 = 1 + (2 ^ 16) + (2 ^ 16) ^ 2 + (2 ^ 16) ^ 3 + (2 ^ 16) ^ 4 +
      (2 ^ 16) ^ 5 + (2 ^ 16) ^ 6 + (2 ^ 16) ^ 7 + (2 ^ 16) ^ 8 := by decide

/-- Polynomial identity for multiplying 9 lanes by `1 + B + ... + B^8`. -/
private theorem poly9_mul_identity (B l0 l1 l2 l3 l4 l5 l6 l7 l8 : Nat) :
    (l0 + B * (l1 + B * (l2 + B * (l3 + B * (l4 + B * (l5 + B * (l6 + B * (l7 + B * l8)))))))) *
      (1 + B + B ^ 2 + B ^ 3 + B ^ 4 + B ^ 5 + B ^ 6 + B ^ 7 + B ^ 8) =
    (l0 + (l0 + l1) * B + (l0 + l1 + l2) * B ^ 2 + (l0 + l1 + l2 + l3) * B ^ 3 +
      (l0 + l1 + l2 + l3 + l4) * B ^ 4 + (l0 + l1 + l2 + l3 + l4 + l5) * B ^ 5 +
      (l0 + l1 + l2 + l3 + l4 + l5 + l6) * B ^ 6 +
      (l0 + l1 + l2 + l3 + l4 + l5 + l6 + l7) * B ^ 7) +
    ((l0 + l1 + l2 + l3 + l4 + l5 + l6 + l7 + l8) +
      ((l1 + l2 + l3 + l4 + l5 + l6 + l7 + l8) +
        (l2 + l3 + l4 + l5 + l6 + l7 + l8) * B +
        (l3 + l4 + l5 + l6 + l7 + l8) * B ^ 2 +
        (l4 + l5 + l6 + l7 + l8) * B ^ 3 +
        (l5 + l6 + l7 + l8) * B ^ 4 +
        (l6 + l7 + l8) * B ^ 5 +
        (l7 + l8) * B ^ 6 +
        l8 * B ^ 7) * B) * B ^ 8 := by
  ring

/-- Multiplying `lanesPacked d0 9` by `swarMult16` and taking lane 8 (`>>> 128 &&& 0xffff`)
    yields `totalLaneSum d0 9`. -/
private theorem lanesPacked_mul_swarMult16 (d0 : Nat) :
    ((lanesPacked d0 9 * swarMult16) / 2 ^ 128) % 2 ^ 16 = totalLaneSum d0 9 := by
  rw [swarMult16_poly]
  simp only [lanesPacked, totalLaneSum, Nat.mul_zero, Nat.zero_add]
  set l0 := laneSum16 (d0 % 2 ^ 16)
  set l1 := laneSum16 ((d0 / 2 ^ 16) % 2 ^ 16)
  set l2 := laneSum16 ((d0 / 2 ^ 16 / 2 ^ 16) % 2 ^ 16)
  set l3 := laneSum16 ((d0 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16) % 2 ^ 16)
  set l4 := laneSum16 ((d0 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16) % 2 ^ 16)
  set l5 := laneSum16 ((d0 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16) % 2 ^ 16)
  set l6 := laneSum16 ((d0 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16) % 2 ^ 16)
  set l7 := laneSum16 ((d0 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16) % 2 ^ 16)
  set l8 := laneSum16 ((d0 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16 / 2 ^ 16) % 2 ^ 16)
  have h0 : l0 ≤ 60 := laneSum16_le _
  have h1 : l1 ≤ 60 := laneSum16_le _
  have h2 : l2 ≤ 60 := laneSum16_le _
  have h3 : l3 ≤ 60 := laneSum16_le _
  have h4 : l4 ≤ 60 := laneSum16_le _
  have h5 : l5 ≤ 60 := laneSum16_le _
  have h6 : l6 ≤ 60 := laneSum16_le _
  have h7 : l7 ≤ 60 := laneSum16_le _
  have h8 : l8 ≤ 60 := laneSum16_le _
  have hcomm :
      2 ^ 16 * (2 ^ 16 * (2 ^ 16 * (2 ^ 16 * (2 ^ 16 * (2 ^ 16 * (2 ^ 16 * (2 ^ 16 * l8 + l7) + l6) + l5) + l4) + l3) + l2) + l1) + l0 =
      l0 + 2 ^ 16 * (l1 + 2 ^ 16 * (l2 + 2 ^ 16 * (l3 + 2 ^ 16 * (l4 + 2 ^ 16 * (l5 + 2 ^ 16 * (l6 + 2 ^ 16 * (l7 + 2 ^ 16 * l8))))))) := by
    omega
  rw [hcomm, poly9_mul_identity (2 ^ 16) l0 l1 l2 l3 l4 l5 l6 l7 l8]
  have hB8 : ((2 ^ 16 : Nat) ^ 8) = 2 ^ 128 := by decide
  rw [hB8]
  set low :=
    l0 + (l0 + l1) * 2 ^ 16 + (l0 + l1 + l2) * (2 ^ 16) ^ 2 + (l0 + l1 + l2 + l3) * (2 ^ 16) ^ 3 +
    (l0 + l1 + l2 + l3 + l4) * (2 ^ 16) ^ 4 + (l0 + l1 + l2 + l3 + l4 + l5) * (2 ^ 16) ^ 5 +
    (l0 + l1 + l2 + l3 + l4 + l5 + l6) * (2 ^ 16) ^ 6 +
    (l0 + l1 + l2 + l3 + l4 + l5 + l6 + l7) * (2 ^ 16) ^ 7
  have hlowLt : low < 2 ^ 128 := by
    dsimp only [low]
    omega
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlowLt, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Helper: splitting `List.range (4 + n)` into `[0, 1, 2, 3]` and shifted `List.range n`. -/
private theorem range_four_add (n : Nat) :
    List.range (4 + n) = [0, 1, 2, 3] ++ (List.range n).map (· + 4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 4 + (n + 1) = (4 + n) + 1 by omega, List.range_succ, ih, List.range_succ,
        List.map_append, List.map_singleton, List.append_assoc, Nat.add_comm 4 n]

/-- Inductive equivalence: `totalLaneSum (digits / 2 ^ s) k` sums the `4 * k` nibbles
    above bit `s`. -/
private theorem totalLaneSum_eq_nibbles (digits : Nat) :
    ∀ (k s : Nat),
      totalLaneSum (digits / 2 ^ s) k =
        ((List.range (4 * k)).map (fun i => digits / 2 ^ (s + 4 * i) % 16)).sum
  | 0, _ => by simp [totalLaneSum]
  | k + 1, s => by
      have ih := totalLaneSum_eq_nibbles digits k (s + 16)
      have hdiv : (digits / 2 ^ s) / 2 ^ 16 = digits / 2 ^ (s + 16) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
      have h4k : 4 * (k + 1) = 4 + 4 * k := by omega
      rw [h4k, range_four_add (4 * k), List.map_append, List.sum_append, List.map_map]
      have htail :
          ((List.range (4 * k)).map ((fun i => digits / 2 ^ (s + 4 * i) % 16) ∘ (· + 4))).sum =
          ((List.range (4 * k)).map (fun i => digits / 2 ^ (s + 16 + 4 * i) % 16)).sum := by
        apply congrArg List.sum
        apply List.map_congr_left
        intro i _
        simp only [Function.comp_apply]
        have : s + 4 * (i + 4) = s + 16 + 4 * i := by omega
        rw [this]
      rw [htail, ← ih]
      change laneSum16 (digits / 2 ^ s % 2 ^ 16) + totalLaneSum (digits / 2 ^ s / 2 ^ 16) k = _
      rw [hdiv]
      suffices hhead : laneSum16 ((digits / 2 ^ s) % 2 ^ 16) =
          ([0, 1, 2, 3].map (fun i => digits / 2 ^ (s + 4 * i) % 16)).sum by
        omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, laneSum16]
      set q := digits / 2 ^ s
      have hd0 : q % 2 ^ 16 % 16 = digits / 2 ^ (s + 4 * 0) % 16 := by
        simp only [Nat.mul_zero, Nat.add_zero]
        dsimp only [q]; omega
      have hd1 : q % 2 ^ 16 / 16 % 16 = digits / 2 ^ (s + 4 * 1) % 16 := by
        have hpow : 2 ^ (s + 4 * 1) = 2 ^ s * 16 := by rw [Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        dsimp only [q]; omega
      have hd2 : q % 2 ^ 16 / 256 % 16 = digits / 2 ^ (s + 4 * 2) % 16 := by
        have hpow : 2 ^ (s + 4 * 2) = 2 ^ s * 256 := by rw [Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        dsimp only [q]; omega
      have hd3 : q % 2 ^ 16 / 4096 % 16 = digits / 2 ^ (s + 4 * 3) % 16 := by
        have hpow : 2 ^ (s + 4 * 3) = 2 ^ s * 4096 := by rw [Nat.pow_add]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        dsimp only [q]; omega
      rw [hd0, hd1, hd2, hd3]
      omega

/-- The 9 16-bit lanes of `digits / 2^112` sum to the exact 36-nibble `specNibbleSum36 digits`. -/
private theorem totalLaneSum_eq_specNibbleSum36 (digits : Nat) :
    totalLaneSum (digits / 2 ^ 112) 9 = specNibbleSum36 digits := by
  rw [totalLaneSum_eq_nibbles digits 9 112]
  unfold specNibbleSum36
  have hrev :
      ((List.range 36).map (fun i => digits / 2 ^ (112 + 4 * i) % 16)).reverse =
      (List.range 36).map (fun i => digits / 2 ^ (256 - 4 * (i + 1)) % 16) := by
    rw [← List.map_reverse]
    have hlen : ((List.range 36).reverse.map (fun i => digits / 2 ^ (112 + 4 * i) % 16)).length =
        ((List.range 36).map (fun i => digits / 2 ^ (256 - 4 * (i + 1)) % 16)).length := by
      simp
    apply List.ext_getElem hlen
    intro j hj1 hj2
    have hj36 : j < 36 := by
      simp only [List.length_map, List.length_range] at hj2
      exact hj2
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
    have hexp : 112 + 4 * (36 - 1 - j) = 256 - 4 * (j + 1) := by omega
    rw [hexp]
  rw [← hrev, List.sum_reverse]

/-- **Main SWAR Theorem (`ofReduceBool`-free, `bv_decide`-free):**
    `LeanSphincs.sol`'s SWAR formula computes the exact sum of the 36 top 4-bit nibbles of `digits`. -/
theorem swarNibbleSum36_eq (digits : Nat) :
    swarNibbleSum36 digits = specNibbleSum36 digits := by
  unfold swarNibbleSum36
  rw [swarMask4_eq, swarMask8_eq]
  have hd2 := swar_d2_eq_lanesPacked 9 (digits / 2 ^ 112)
  dsimp only at hd2 ⊢
  have h4 : (2 ^ 4 : Nat) = 16 := rfl
  have h8 : (2 ^ 8 : Nat) = 256 := rfl
  rw [h4, h8, hd2, lanesPacked_mul_swarMult16, totalLaneSum_eq_specNibbleSum36]

/-- Writing a WOTS chain endpoint at `0x88 + 18 * i` preserves `[0, 0x23)` (`P ‖ ADRSc[0..17)`). -/
theorem wotsWriteChainEnd_preserves_scratch (mem : Memory) (i : Nat) (w : Word) :
    (mem.writeWord (0x88 + 18 * i) w).slice 0 0x23 = mem.slice 0 0x23 :=
  slice_writeWord_disjoint mem (0x88 + 18 * i) 0 0x23 w (by omega)

/-- Writing a WOTS chain endpoint at `0x88 + 18 * i` preserves all earlier wide-buffer bytes `[0x60, 0x88 + 18 * i)`. -/
theorem wotsWriteChainEnd_preserves_prefix (mem : Memory) (i : Nat) (w : Word) :
    (mem.writeWord (0x88 + 18 * i) w).slice 0x60 (0x28 + 18 * i) =
      mem.slice 0x60 (0x28 + 18 * i) :=
  slice_writeWord_disjoint mem (0x88 + 18 * i) 0x60 (0x28 + 18 * i) w (by omega)

end Bridge.SpecBridge.DenoteWotsEquiv
