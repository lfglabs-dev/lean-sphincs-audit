import Bridge.Statement
import EvmYul.UInt256
import EvmYul.Wheels
import EvmYul.EVM.Proof.Memory

set_option maxHeartbeats 800000

namespace Bridge.Subroutines.ReadBeNatEquiv

open EvmYul

private def beFold (f : Nat → UInt8) : Nat → Nat :=
  fun n => (List.range n).foldl (fun acc i => acc * 256 + (f i).toNat) 0

private theorem beFold_succ (f : Nat → UInt8) (n : Nat) :
    beFold f (n + 1) = beFold f n * 256 + (f n).toNat := by
  simp [beFold, List.range_succ, List.foldl_append]

private theorem fromBytes'_cons (b : UInt8) (bs : List UInt8) :
    EvmYul.fromBytes' (b :: bs) = b.toFin.val + 2 ^ 8 * EvmYul.fromBytes' bs := by
  change (match (b :: bs) with
    | [] => 0
    | c :: cs => c.toFin.val + 2 ^ 8 * EvmYul.fromBytes' cs) = _
  rfl

private theorem fromBytes'_reverse_eq_beFold (f : Nat → UInt8) :
    ∀ n, EvmYul.fromBytes' ((List.range n).map f).reverse = beFold f n := by
  intro n
  induction n with
  | zero =>
    unfold beFold EvmYul.fromBytes'
    simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
      List.reverse_singleton, List.singleton_append, fromBytes'_cons, ih, beFold_succ]
    change (f n).toBitVec.toNat + 2 ^ 8 * beFold f n = beFold f n * 256 + (f n).toBitVec.toNat
    omega

private theorem usizeSub_toNat (a k : Nat) (ha : a ≤ 32) (hk : k ≤ a) :
    ({ toBitVec := (a : BitVec System.Platform.numBits) -
        (k : BitVec System.Platform.numBits) } : USize).toNat = a - k := by
  have ha32 : a < 2 ^ 32 := Nat.lt_of_le_of_lt ha (by decide)
  have hpow : 2 ^ 32 ≤ 2 ^ System.Platform.numBits :=
    Nat.pow_le_pow_right (by decide : 0 < 2) System.Platform.le_numBits
  have ha' : a < 2 ^ System.Platform.numBits := Nat.lt_of_lt_of_le ha32 hpow
  have hk' : k < 2 ^ System.Platform.numBits := Nat.lt_of_le_of_lt hk ha'
  simp only [USize.toNat, BitVec.toNat_sub, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hk']
  rw [show 2 ^ System.Platform.numBits - k + a =
        2 ^ System.Platform.numBits + (a - k) from by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem copySlice_data (bs : ByteArray) (off n : Nat) (hn32 : n ≤ 32) :
    (bs.copySlice off ByteArray.empty 0 n ++
        ffi.ByteArray.zeroes
          ({ toBitVec := (n : BitVec System.Platform.numBits) -
              ((bs.copySlice off ByteArray.empty 0 n).size : BitVec System.Platform.numBits) }
              : USize)).data =
      bs.data.extract off (off + n) ++
        Array.replicate (n - (min (off + n) bs.data.size - off)) 0 := by
  set read := bs.copySlice off ByteArray.empty 0 n
  have hempty : ByteArray.empty.data.extract 0 0 = #[] :=
    Array.extract_empty_of_stop_le_start (Nat.le_refl 0)
  have htail : ByteArray.empty.data.extract (0 + min n (bs.data.size - off))
      ByteArray.empty.data.size = #[] :=
    Array.extract_empty_of_size_le_start (by simp)
  have hlen : read.size = min (off + n) bs.data.size - off := by
    rw [ByteArray.size, ByteArray.data_copySlice, hempty, htail, Array.append_empty,
      Array.empty_append, Array.size_extract]
  have hk : read.size ≤ n := by
    rw [hlen, show off + n = n + off from Nat.add_comm _ _]
    have h1 : min (n + off) bs.data.size - off ≤ (n + off) - off :=
      Nat.sub_le_sub_right (Nat.min_le_left _ _) _
    rwa [Nat.add_sub_cancel] at h1
  have hdata : read.data = bs.data.extract off (off + n) := by
    rw [ByteArray.data_copySlice, hempty, htail, Array.append_empty, Array.empty_append]
  have hpad := usizeSub_toNat n read.size hn32 hk
  change (read ++ ffi.ByteArray.zeroes
    ({ toBitVec := (n : BitVec System.Platform.numBits) -
        (read.size : BitVec System.Platform.numBits) } : USize)).data = _
  rw [ByteArray.data_append, ffi.ByteArray.zeroes, hdata, hpad, hlen]

private theorem read_data (bs : ByteArray) (off n : Nat) (h : off + n < 2 ^ 64) (hn32 : n ≤ 32) :
    (bs.readBytes off n).data =
      bs.data.extract off (off + n) ++
        Array.replicate (n - (min (off + n) bs.data.size - off)) 0 := by
  have hOff : off < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have hN : n < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  unfold ByteArray.readBytes
  rw [show decide (off < 2 ^ 64) = true from by simpa using hOff,
      show decide (n < 2 ^ 64) = true from by simpa using hN, Bool.and_true]
  show (bs.copySlice off ByteArray.empty 0 n ++
      ffi.ByteArray.zeroes
        ({ toBitVec := (n : BitVec System.Platform.numBits) -
            ((bs.copySlice off ByteArray.empty 0 n).size : BitVec System.Platform.numBits) }
            : USize)).data = _
  exact copySlice_data bs off n hn32

private theorem read_size (bs : ByteArray) (off n : Nat) (h : off + n < 2 ^ 64) (hn32 : n ≤ 32) :
    (bs.readBytes off n).size = n := by
  have hdata := read_data bs off n h hn32
  have hsrc : (bs.data.extract off (off + n)).size = min (off + n) bs.data.size - off := by
    rw [Array.size_extract]
  have hle : min (off + n) bs.data.size - off ≤ n := by
    rw [show off + n = n + off from Nat.add_comm _ _]
    have h1 : min (n + off) bs.data.size - off ≤ (n + off) - off :=
      Nat.sub_le_sub_right (Nat.min_le_left _ _) _
    rwa [Nat.add_sub_cancel] at h1
  have hpad : n - (min (off + n) bs.data.size - off) + (min (off + n) bs.data.size - off) = n :=
    Nat.sub_add_cancel hle
  have hsz : (bs.readBytes off n).data.size = n := by
    rw [hdata, Array.size_append, Array.size_replicate, hsrc, Nat.add_comm, hpad]
  rw [ByteArray.size, hsz]

private theorem getD_pad (bs : ByteArray) (off n i : Nat) :
    (bs.data.extract off (off + n) ++
        Array.replicate (n - (min (off + n) bs.data.size - off)) 0).getD i 0 =
      if i < n then bs.data.getD (off + i) 0 else 0 := by
  set src := bs.data.extract off (off + n)
  set pad := n - (min (off + n) bs.data.size - off)
  have hsrc : src.size = min (off + n) bs.data.size - off := by
    simp [src, Array.size_extract]
  have htot : (src ++ Array.replicate pad 0).size = n := by
    rw [Array.size_append, Array.size_replicate, hsrc]
    change min (off + n) bs.data.size - off + (n - (min (off + n) bs.data.size - off)) = n
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel (by
      rw [show off + n = n + off from Nat.add_comm _ _]
      have h1 : min (n + off) bs.data.size - off ≤ (n + off) - off :=
        Nat.sub_le_sub_right (Nat.min_le_left _ _) _
      rwa [Nat.add_sub_cancel] at h1)
  by_cases hi : i < n
  · rw [ite_eq_left hi]
    have hlt : i < (src ++ Array.replicate pad 0).size := by rw [htot]; exact hi
    rw [← Array.getElem_eq_getD (fallback := (0 : UInt8)) (h := hlt)]
    by_cases hin : i < src.size
    · rw [Array.getElem_append_left hin]
      have hsrcLt : off + i < bs.data.size := by
        rw [hsrc] at hin
        omega
      have hidx : src[i] = bs.data[off + i] := by
        simp [src, Array.getElem_extract]
      rw [hidx, ← Array.getElem_eq_getD (fallback := (0 : UInt8)) (h := hsrcLt)]
    · rw [Array.getElem_append_right (Nat.le_of_not_gt hin), Array.getElem_replicate]
      have hmiss : bs.data.size ≤ off + i := by
        rw [hsrc] at hin
        omega
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hmiss]
      rfl
  · rw [ite_eq_right hi, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [htot]; exact Nat.le_of_not_gt hi)]
    rfl

private theorem readBytes_toList (bs : ByteArray) (off n : Nat) (h : off + n < 2 ^ 64)
    (hn32 : n ≤ 32) :
    (bs.readBytes off n).data.toList = (List.range n).map fun i => bs.data.getD (off + i) 0 := by
  have hdata := read_data bs off n h hn32
  have hsize := read_size bs off n h hn32
  apply List.ext_getElem
  · rw [Array.length_toList, ← ByteArray.size, hsize, List.length_map, List.length_range]
  intro i hi hi2
  have hi' : i < n := by
    rw [List.length_map, List.length_range] at hi2
    exact hi2
  have hlt : i < (bs.readBytes off n).data.size := by
    rw [ByteArray.size] at hsize
    rwa [hsize]
  rw [Array.getElem_toList, List.getElem_map, List.getElem_range,
    Array.getElem_eq_getD (fallback := (0 : UInt8)) (h := hlt), hdata]
  have hpad := getD_pad bs off n i
  rw [ite_eq_left hi'] at hpad
  exact hpad

theorem readBeNat_eq_uInt256OfByteArray_readBytes (bs : ByteArray) (off : Nat)
    (h_u64 : off + 32 < 2 ^ 64) :
    Bridge.Statement.readBeNat bs off 32 =
      (EvmYul.uInt256OfByteArray (bs.readBytes off 32)).toNat := by
  have hlist := readBytes_toList bs off 32 h_u64 (by decide)
  have hlen : ((bs.readBytes off 32).data.toList.reverse).length = 32 := by
    rw [hlist]; simp
  have hlt : EvmYul.fromBytes' (bs.readBytes off 32).data.toList.reverse < 2 ^ 256 :=
    EvmYul.fromBytes'_UInt256_le hlen
  rw [Bridge.Statement.readBeNat, EvmYul.uInt256OfByteArray]
  have hmod : (UInt256.ofNat (EvmYul.fromBytes' (bs.readBytes off 32).data.toList.reverse)).toNat =
      EvmYul.fromBytes' (bs.readBytes off 32).data.toList.reverse % (2 ^ 256) := by
    simp [UInt256.ofNat, UInt256.toNat, BitVec.toNat_ofNat]
  rw [hmod, Nat.mod_eq_of_lt hlt, hlist]
  change beFold (fun i => bs.data.getD (off + i) 0) 32 =
    EvmYul.fromBytes' ((List.range 32).map fun i => bs.data.getD (off + i) 0).reverse
  exact (fromBytes'_reverse_eq_beFold (fun i => bs.data.getD (off + i) 0) 32).symm


end Bridge.Subroutines.ReadBeNatEquiv
