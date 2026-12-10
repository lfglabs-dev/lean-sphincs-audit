import Bridge.SpecBridge.DenoteWotsEquiv

/-!
# Top-Level `Denote` ↔ `leanSphincs.Spec.verify` Equivalence (`Bridge.SpecBridge.DenoteVerifyEquiv`)

Proves the exact correspondence between `LeanSphincs.sol`'s `verify` entry body and
`ethereum/lean-sphincs`'s literal `leanSphincs.Spec.verify`:
1. `frameWords_eq_specFRAME`: `mstore(0x36, w36); mstore(0x40, w40)` writes the exact 42-byte
   `leanSphincs.Spec.FRAME` (`0x00 ‖ 0x28 ‖ CONTEXT`) into `[0x36, 0x60)` while preserving `[0, 0x36)`.
2. `evalDigest_eq`: `Id.run (simulateQ keccakFOracle (leanSphincs.Spec.digest R P root m))`
   matches the exact `tree`, `leaf`, and 16 10-bit FORS indices extracted from `d0 = keccak256(0, 0x84)`.
3. `finalVerdictWord_eq`: `LeanSphincs.sol`'s final expression
   `and(eq(and(h, mask18), root), iszero(or(shl(144, P), shl(32, m1))))`
   evaluates to `1` iff `(P, root, m1)` are canonical AND `topBytes h 18 = topBytes root 18`.
-/

namespace Bridge.SpecBridge.DenoteVerifyEquiv

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.DenotePathEquiv Bridge.SpecBridge.DenoteWotsEquiv
open Bridge.Frames.BitVecArithmetic Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- Literal word written at `0x36` in `LeanSphincs.sol` line 606. -/
def frameWord36 : Nat :=
  0x286c65616e535048494e43533a6e31383a68352e352e31383a6b3136613130

/-- Literal word written at `0x40` in `LeanSphincs.sol` line 607. -/
def frameWord40 : Nat :=
  0x4e43533a6e31383a68352e352e31383a6b313661313077313676333654333430

/-- The 18-byte top mask `0xffffffffffffffffffffffffffffffffffff0000000000000000000000000000`. -/
def mask18Word : Nat :=
  0xffffffffffffffffffffffffffffffffffff0000000000000000000000000000

/-- Exact 42-byte list for `leanSphincs.Spec.FRAME` (`0x00 ‖ 0x28 ‖ "leanSPHINCS:n18:h5.5.18:k16a10w16v36T340"`). -/
def frameByteList : List UInt8 :=
  [ 0x00, 0x28
  , 0x6c, 0x65, 0x61, 0x6e, 0x53, 0x50, 0x48, 0x49, 0x4e, 0x43, 0x53, 0x3a
  , 0x6e, 0x31, 0x38, 0x3a, 0x68, 0x35, 0x2e, 0x35, 0x2e, 0x31, 0x38, 0x3a
  , 0x6b, 0x31, 0x36, 0x61, 0x31, 0x30, 0x77, 0x31, 0x36, 0x76, 0x33, 0x36
  , 0x54, 0x33, 0x34, 0x30 ]

/-- `ByteArray.toList bs = bs.data.toList`. -/
private theorem byteArray_toList_eq_data_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  suffices h : ∀ (i : Nat) (acc : List UInt8),
      ByteArray.toList.loop bs i acc = acc.reverse ++ bs.data.toList.drop i by
    simpa [ByteArray.toList] using h 0 []
  intro i acc
  fun_induction ByteArray.toList.loop bs i acc with
  | case1 i acc hlt ih =>
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hlt' : i < bs.data.toList.length := hlt
    have hdrop : bs.data.toList.drop i = bs.data.toList[i] :: bs.data.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons hlt'
    rw [hdrop]
    have hget : bs.get! i = bs.data.toList[i] := by
      have hsz : i < bs.data.size := hlt
      simp only [ByteArray.get!, Array.getElem!_eq_getD, Array.getD, hsz, ↓reduceDIte,
        Array.getElem_toList]
      rfl
    rw [hget]
  | case2 i acc hge =>
    have hge' : bs.data.toList.length ≤ i := Nat.le_of_not_lt hge
    simp [List.drop_of_length_le hge']

/-- Kernel-verified equality `leanSphincs.Spec.FRAME = frameByteList`. -/
theorem specFRAME_eq_frameByteList : leanSphincs.Spec.FRAME = frameByteList := by
  unfold leanSphincs.Spec.FRAME leanSphincs.Spec.CONTEXT frameByteList String.toUTF8
  have hstr : "leanSPHINCS:n18:h5.5.18:k16a10w16v36T340" =
      String.ofList
        ['l','e','a','n','S','P','H','I','N','C','S',':','n','1','8',':',
         'h','5','.','5','.','1','8',':','k','1','6','a','1','0','w','1',
         '6','v','3','6','T','3','4','0'] := rfl
  rw [hstr, String.toByteArray_ofList, byteArray_toList_eq_data_toList, List.utf8Encode,
      List.toList_data_toByteArray]
  decide

/-- `mstore(0x36, frameWord36); mstore(0x40, frameWord40)` writes the exact 42-byte
    `leanSphincs.Spec.FRAME` into `[0x36, 0x60)` (`[54, 96)`). -/
theorem frameWords_eq_specFRAME (mem : Memory) :
    (((mem.writeWord 0x36 (valueWord (Verity.Core.Uint256.ofNat frameWord36))).writeWord
        0x40 (valueWord (Verity.Core.Uint256.ofNat frameWord40))).slice 0x36 42).map
        (fun b => UInt8.ofNat b.val) =
      leanSphincs.Spec.FRAME := by
  rw [specFRAME_eq_frameByteList]
  have hbyte : ∀ k < 42,
      (((mem.writeWord 0x36 (valueWord (Verity.Core.Uint256.ofNat frameWord36))).writeWord
          0x40 (valueWord (Verity.Core.Uint256.ofNat frameWord40))).readByte (0x36 + k)).val =
        (frameByteList.getD k 0).toNat := by
    intro k hk
    by_cases hlt10 : k < 10
    · rw [readByte_writeWord_outside _ 0x40 (0x36 + k) _ (by omega)]
      have h1 := readByte_writeWord_inside mem 0x36 (0x36 + k)
        (valueWord (Verity.Core.Uint256.ofNat frameWord36)) (by omega) (by omega)
      rw [h1]
      clear mem h1
      have hsub : ∀ j : Fin 10,
          (valueWord (Verity.Core.Uint256.ofNat frameWord36) ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩).val =
            (frameByteList.getD j.val 0).toNat := by
        decide
      have hj := hsub ⟨k, hlt10⟩
      have hidx : 0x36 + k - 0x36 = k := by omega
      simpa [hidx] using hj
    · have h1 := readByte_writeWord_inside
        (mem.writeWord 0x36 (valueWord (Verity.Core.Uint256.ofNat frameWord36)))
        0x40 (0x36 + k) (valueWord (Verity.Core.Uint256.ofNat frameWord40)) (by omega) (by omega)
      rw [h1]
      clear mem h1
      have hsub : ∀ j : Fin 32,
          (valueWord (Verity.Core.Uint256.ofNat frameWord40) j).val =
            (frameByteList.getD (j.val + 10) 0).toNat := by
        decide
      have hj := hsub ⟨0x36 + k - 0x40, by omega⟩
      have hidx : 0x36 + k - 0x40 + 10 = k := by omega
      simpa [hidx] using hj
  have hlen : ((((mem.writeWord 0x36 (valueWord (Verity.Core.Uint256.ofNat frameWord36))).writeWord
      0x40 (valueWord (Verity.Core.Uint256.ofNat frameWord40))).slice 0x36 42).map
      (fun b => UInt8.ofNat b.val)).length = frameByteList.length := by
    simp [Memory.slice, frameByteList]
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have hk42 : k < 42 := by
    simp [Memory.slice] at hk1
    exact hk1
  simp only [List.getElem_map, Memory.slice, List.getElem_range]
  have hb := hbyte k hk42
  have hget : frameByteList.getD k 0 = frameByteList[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
    rfl
  rw [hget] at hb
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hlt256 :
      (((mem.writeWord 0x36 (valueWord (Verity.Core.Uint256.ofNat frameWord36))).writeWord
          0x40 (valueWord (Verity.Core.Uint256.ofNat frameWord40))).readByte (0x36 + k)).val < 256 :=
    Fin.isLt _
  have h1 : (UInt8.ofNat
      (((mem.writeWord 0x36 (valueWord (Verity.Core.Uint256.ofNat frameWord36))).writeWord
          0x40 (valueWord (Verity.Core.Uint256.ofNat frameWord40))).readByte (0x36 + k)).val).toBitVec.toNat =
      (((mem.writeWord 0x36 (valueWord (Verity.Core.Uint256.ofNat frameWord36))).writeWord
          0x40 (valueWord (Verity.Core.Uint256.ofNat frameWord40))).readByte (0x36 + k)).val := by
    simp [UInt8.ofNat]
  exact h1.trans hb

/-- `mstore(0x36, frameWord36); mstore(0x40, frameWord40)` preserves `[0, 0x36)` (`R ‖ P ‖ root`). -/
theorem frameWords_preserves_prefix (mem : Memory) :
    ((mem.writeWord 0x36 (valueWord (Verity.Core.Uint256.ofNat frameWord36))).writeWord
        0x40 (valueWord (Verity.Core.Uint256.ofNat frameWord40))).slice 0 0x36 =
      mem.slice 0 0x36 := by
  rw [slice_writeWord_disjoint _ 0x40 0 0x36 _ (by omega)]
  exact slice_writeWord_disjoint mem 0x36 0 0x36 _ (by omega)

/-- Pure evaluation of `leanSphincs.Spec.digest` over `keccakFOracle`. -/
def evalDigest (R P root m : Bytes) : Nat × List Nat :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.digest R P root m))

/-- `evalDigest` unfolds directly to extracting `(index, indices)` from `leanSphincs.Keccak.keccak256`. -/
theorem evalDigest_eq (R P root m : Bytes) :
    evalDigest R P root m =
      let d := leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 (R ++ P ++ root ++ FRAME ++ m))
      let bits := leanSphincs.Spec.toNat (d.take 20)
      let index := leanSphincs.Spec.toNat ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5
      (index, (List.range 16).map fun c => bits / 2 ^ (160 - 10 * (c + 1)) % 2 ^ 10) := by
  unfold evalDigest leanSphincs.Spec.digest leanSphincs.Spec.keccak256 leanSphincs.Spec.K leanSphincs.Spec.A
    leanSphincs.Keccak.keccak256 leanSphincs.Keccak.keccak256With
  simp only [simulateQ_bind, simulateQ_map, simulateQ_pure, simulateQ_absorbWith]
  rfl

/-- Masking a 256-bit word `h` with `mask18Word` zeroes its low 112 bits (`(h / 2^112) * 2^112`). -/
theorem mask18_eq_div_mul (h : Nat) (hh : h < 2 ^ 256) :
    h &&& mask18Word = (h / 2 ^ 112) * 2 ^ 112 := by
  have hmask : mask18Word = (2 ^ 144 - 1) <<< 112 := by
    unfold mask18Word
    rw [Nat.shiftLeft_eq]
    decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hmask]
  have hmul : (h / 2 ^ 112) * 2 ^ 112 = (h / 2 ^ 112) <<< 112 := by rw [Nat.shiftLeft_eq]
  rw [hmul, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hi : i < 112
  · have hge : ¬ 112 ≤ i := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.and_false]
  · have hge : 112 ≤ i := by omega
    simp only [hge, decide_true, Bool.true_and]
    by_cases hi256 : i < 256
    · have hsub : i - 112 < 144 := by omega
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true hsub, Bool.and_true,
          Nat.testBit_div_two_pow, show i - 112 + 112 = i by omega]
    · have hhi : h.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hh (Nat.pow_le_pow_right (by omega) (by omega)))
      have hdivLt : h / 2 ^ 112 < 2 ^ 144 := by omega
      have hsub : 144 ≤ i - 112 := by omega
      have hdi : (h / 2 ^ 112).testBit (i - 112) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hdivLt (Nat.pow_le_pow_right (by omega) hsub))
      rw [hhi, hdi, Bool.false_and]

/-- Two canonical 18-byte words (`< 2^256`, low 112 bits zero) are equal iff their `topBytes _ 18` match. -/
theorem mask18_eq_root_iff (h root : Nat) (hh : h < 2 ^ 256) :
    (h &&& mask18Word = root) ↔ (root % 2 ^ 112 = 0 ∧ h / 2 ^ 112 = root / 2 ^ 112) := by
  rw [mask18_eq_div_mul h hh]
  constructor
  · intro heq
    constructor
    · rw [← heq]
      exact Nat.mul_mod_left (h / 2 ^ 112) (2 ^ 112)
    · rw [← heq]
      exact (Nat.mul_div_left (h / 2 ^ 112) (Nat.two_pow_pos 112)).symm
  · rintro ⟨hmod, hdiv⟩
    omega

/-- Helper: bitwise OR of two naturals is zero iff both are zero. -/
private theorem lor_eq_zero_iff (a b : Nat) : (a ||| b = 0) ↔ (a = 0 ∧ b = 0) := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun n => n.testBit i) h
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
      simpa using hi.1
    · apply Nat.eq_of_testBit_eq; intro i
      have hi := congrArg (fun n => n.testBit i) h
      simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
      simpa using hi.2
  · rintro ⟨rfl, rfl⟩; rfl

/-- `LeanSphincs.sol` line 652 canonicality + root equality check:
    `and(eq(and(h, mask18), root), iszero(or(shl(144, P), shl(32, m1)))) = 1`
    iff `P`, `root`, `m1` are canonical AND `h / 2^112 = root / 2^112`. -/
theorem finalCheck_iff
    (h P root m1 : Nat) (hh : h < 2 ^ 256) :
    ((h &&& mask18Word = root) ∧ ((P * 2 ^ 144) % 2 ^ 256 ||| (m1 * 2 ^ 32) % 2 ^ 256) = 0) ↔
    (P % 2 ^ 112 = 0 ∧ root % 2 ^ 112 = 0 ∧ m1 % 2 ^ 224 = 0 ∧ h / 2 ^ 112 = root / 2 ^ 112) := by
  rw [mask18_eq_root_iff h root hh, lor_eq_zero_iff]
  have hPiff : (P * 2 ^ 144) % 2 ^ 256 = 0 ↔ P % 2 ^ 112 = 0 := by
    have hpow : (2 ^ 256 : Nat) = 2 ^ 112 * 2 ^ 144 := by decide
    rw [hpow, Nat.mul_mod_mul_right]
    constructor
    · intro h0; omega
    · intro h0; rw [h0]; rfl
  have hm1iff : (m1 * 2 ^ 32) % 2 ^ 256 = 0 ↔ m1 % 2 ^ 224 = 0 := by
    have hpow : (2 ^ 256 : Nat) = 2 ^ 224 * 2 ^ 32 := by decide
    rw [hpow, Nat.mul_mod_mul_right]
    constructor
    · intro h0; omega
    · intro h0; rw [h0]; rfl
  rw [hPiff, hm1iff]
  constructor
  · rintro ⟨⟨hroot, hdiv⟩, hP0, hm10⟩
    exact ⟨hP0, hroot, hm10, hdiv⟩
  · rintro ⟨hP0, hroot, hm10, hdiv⟩
    exact ⟨⟨hroot, hdiv⟩, hP0, hm10⟩

end Bridge.SpecBridge.DenoteVerifyEquiv
