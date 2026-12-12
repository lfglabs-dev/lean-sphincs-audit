import Bridge.Statement
import Bridge.Artifact.JumpDests
import Bridge.Artifact.JumpDestsFull
import Bridge.Subroutines.XReachesDispatcherFull
import Bridge.Subroutines.XReachesDispatcherReverts
import Bridge.Subroutines.ReadBeNatEquiv
import Bridge.Subroutines.AbiDispatcher

namespace Bridge.Subroutines.XReachesDispatcherGlue

open EvmYul EvmYul.EVM EvmYul.EVM.Proof
open Bridge.Statement
open Bridge.Subroutines.XReachesDispatcherProof
open Bridge.Subroutines.XReachesDispatcherFull
open Bridge.Subroutines.XReachesDispatcherReverts
open Bridge.Subroutines.ReadBeNatEquiv
open Bridge.Subroutines.AbiDispatcher

private theorem contains_of_mem {a : Array UInt256} {x : UInt256} (h : x ∈ a) :
    a.contains x = true := by
  show a.any (fun y => x == y) = true
  rw [Array.any_eq_true']
  exact ⟨x, h, BEq.rfl⟩

private theorem ofNat_toNat_small (n : Nat) (h : n < 2 ^ 256) :
    (UInt256.ofNat n).toNat = n := by
  show (BitVec.ofNat 256 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem word_toNat_lt (w : UInt256) : w.toNat < 2 ^ 256 := w.toBitVec.isLt

private theorem shiftRight_toNat (a b : UInt256) (hb : b.toNat < 256) :
    (UInt256.shiftRight a b).toNat = a.toNat >>> b.toNat := by
  unfold UInt256.shiftRight
  have hnot : ¬ (b.val ≥ 256) := by
    change ¬ (b.toNat ≥ 256)
    omega
  simp only [hnot, ite_false]
  change (BitVec.ofFin (Fin.shiftRight a.val b.val)).toNat = _
  rw [BitVec.toNat_ofFin]
  unfold Fin.shiftRight
  show (a.toNat >>> b.toNat) % (2 ^ 256) = a.toNat >>> b.toNat
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (Nat.shiftRight_le a.toNat b.toNat) (word_toNat_lt a)

private def beFold (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => beFold f n * 256 + f n

private theorem beFold_eq_foldl (f : Nat → Nat) (n : Nat) :
    beFold f n = (List.range n).foldl (fun acc i => acc * 256 + f i) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [beFold, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private theorem beFold_split (f : Nat → Nat) (a b : Nat) :
    beFold f (a + b) = beFold f a * 256 ^ b + beFold (fun i => f (a + i)) b := by
  induction b with
  | zero => simp [beFold]
  | succ b ih =>
    rw [Nat.add_succ, beFold, ih, beFold, Nat.pow_succ]
    ring

private theorem beFold_lt (f : Nat → Nat) (n : Nat) (hf : ∀ i, i < n → f i < 256) :
    beFold f n < 256 ^ n := by
  induction n with
  | zero => simp [beFold]
  | succ n ih =>
    rw [beFold, Nat.pow_succ]
    have hf' : ∀ i, i < n → f i < 256 := fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have := ih hf'
    have hfn : f n < 256 := hf n (Nat.lt_succ_self n)
    omega

private theorem read4_eq_shr (bs : ByteArray) (h : 4 ≤ bs.size) :
    readBeNat bs 0 4 =
      (UInt256.shiftRight (uInt256OfByteArray (bs.readBytes 0 32)) (⟨0xe0⟩ : UInt256)).toNat := by
  have h32 : 0 + 32 < 2 ^ 64 := by decide
  have heq := readBeNat_eq_uInt256OfByteArray_readBytes bs 0 h32
  rw [shiftRight_toNat (uInt256OfByteArray (bs.readBytes 0 32)) ⟨0xe0⟩ (by decide)]
  have he0 : (⟨0xe0⟩ : UInt256).toNat = 224 := by decide
  rw [he0, heq.symm]
  have hf : ∀ i, (bs.data.getD i 0).toNat < 256 := fun i => by
    simpa using (bs.data.getD i 0).toNat_lt
  have h4 : readBeNat bs 0 4 = beFold (fun i => (bs.data.getD i 0).toNat) 4 := by
    simp only [readBeNat, beFold_eq_foldl]
    rfl
  have h32b : readBeNat bs 0 32 = beFold (fun i => (bs.data.getD i 0).toNat) 32 := by
    simp only [readBeNat, beFold_eq_foldl]
    rfl
  rw [h4, h32b, show (32 : Nat) = 4 + 28 from rfl, beFold_split]
  symm
  have hpow : 256 ^ 28 = 2 ^ 224 := by
    rw [show (256 : Nat) = 2 ^ 8 from by decide, ← Nat.pow_mul]
  rw [hpow, Nat.shiftRight_eq_div_pow]
  have hlo : beFold (fun i => (bs.data.getD (4 + i) 0).toNat) 28 < 2 ^ 224 := by
    have := beFold_lt (fun i => (bs.data.getD (4 + i) 0).toNat) 28 (fun i _ => hf (4 + i))
    simpa [hpow] using this
  set A := beFold (fun i => (bs.data.getD i 0).toNat) 4
  set B := beFold (fun i => (bs.data.getD (4 + i) 0).toNat) 28
  change (A * 2 ^ 224 + B) / 2 ^ 224 = A
  have hpos : 0 < 2 ^ 224 := by decide
  have hcomm : A * 2 ^ 224 = 2 ^ 224 * A := Nat.mul_comm _ _
  rw [hcomm, Nat.add_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo]
  simp

private theorem read32_toNat (bs : ByteArray) (off : Nat) (h : off + 32 < 2 ^ 64) :
    (uInt256OfByteArray (bs.readBytes off 32)).toNat = readBeNat bs off 32 :=
  (readBeNat_eq_uInt256OfByteArray_readBytes bs off h).symm

private theorem rel_add4 (bs : ByteArray) (h : readBeNat bs 132 32 ≤ 0xffffffffffffffff) :
    (uInt256OfByteArray (bs.readBytes 0x84 32) + ⟨4⟩).toNat = readBeNat bs 132 32 + 4 := by
  have hw := read32_toNat bs 0x84 (by decide)
  have h4 : (⟨4⟩ : UInt256).toNat = 4 := by decide
  change ((uInt256OfByteArray (bs.readBytes 0x84 32)).toBitVec + (⟨4⟩ : UInt256).toBitVec).toNat = _
  rw [BitVec.toNat_add]
  have hlt : (uInt256OfByteArray (bs.readBytes 0x84 32)).toNat + (⟨4⟩ : UInt256).toNat < 2 ^ 256 := by
    rw [hw, h4]; omega
  have hcast :
      (uInt256OfByteArray (bs.readBytes 0x84 32)).toBitVec.toNat =
        (uInt256OfByteArray (bs.readBytes 0x84 32)).toNat := rfl
  have hcast4 : (⟨4⟩ : UInt256).toBitVec.toNat = (⟨4⟩ : UInt256).toNat := rfl
  rw [hcast, hcast4, Nat.mod_eq_of_lt hlt, hw, h4]

private theorem lenOff_lt (bs : ByteArray)
    (h1 : readBeNat bs 132 32 ≤ 0xffffffffffffffff)
    (h2 : 4 + readBeNat bs 132 32 + 32 ≤ bs.size)
    (h3 : bs.size < 2 ^ 63) :
    readBeNat bs 132 32 + 4 + 32 < 2 ^ 64 := by omega

private theorem uint_eq_of_toNat (a b : UInt256) (h : a.toNat = b.toNat) : a = b := by
  apply UInt256.ext
  apply BitVec.eq_of_toNat_eq
  exact h

private theorem pad64 :
    (⟨0x40⟩ : UInt256).toNat - ByteArray.empty.size < 2 ^ System.Platform.numBits := by
  have h64 : (⟨0x40⟩ : UInt256).toNat = 64 := by decide
  rw [h64, ByteArray.size_empty]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

private theorem byteArray_toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  suffices h : ∀ (i : Nat) (acc : List UInt8),
      ByteArray.toList.loop bs i acc = acc.reverse ++ bs.data.toList.drop i by
    simpa [ByteArray.toList] using h 0 []
  intro i acc
  fun_induction ByteArray.toList.loop bs i acc with
  | case1 i acc hlt ih =>
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
    have hdrop : bs.data.toList.drop i = bs.data.toList[i] :: bs.data.toList.drop (i + 1) :=
      List.drop_eq_getElem_cons hlt
    rw [hdrop]
    have hsz : i < bs.data.size := hlt
    have hget : bs.get! i = bs.data.toList[i] := by
      show bs.data[i]! = bs.data.toList[i]
      rw [getElem!_pos, Array.getElem_toList]
    rw [hget]
  | case2 i acc hge =>
    simp [List.drop_of_length_le (Nat.le_of_not_lt hge)]

private theorem fromBytes'_replicate_zero (n : Nat) : EvmYul.fromBytes' (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, EvmYul.fromBytes']
    simpa using ih

private theorem fromBytes'_cons_zero (bs : List UInt8) :
    EvmYul.fromBytes' (0 :: bs) = 256 * EvmYul.fromBytes' bs := by
  simp [EvmYul.fromBytes']

private theorem be80 : EvmYul.fromByteArrayBigEndian ((⟨0x80⟩ : UInt256).toByteArray) = 0x80 := by
  have hlist : ((⟨0x80⟩ : UInt256).toByteArray).data.toList =
      EvmYul.toBeBytesFixed (⟨0x80⟩ : UInt256).toNat 32 :=
    EvmYul.UInt256.toList_data_toByteArray _
  have h80 : (⟨0x80⟩ : UInt256).toNat = 128 := by decide
  rw [h80] at hlist
  unfold EvmYul.fromByteArrayBigEndian EvmYul.fromBytesBigEndian
  rw [byteArray_toList_eq_data, hlist, EvmYul.toBeBytesFixed]
  change EvmYul.fromBytes' (EvmYul.toLeBytesFixed 128 32) = 128
  have hle : EvmYul.toLeBytesFixed 128 32 = 128 :: List.replicate 31 0 := by
    unfold EvmYul.toLeBytesFixed
    have hdiv : 128 / 256 = 0 := by decide
    have hmod : 128 % 256 = 128 := by decide
    rw [hdiv, hmod, EvmYul.toLeBytesFixed_zero]
    rfl
  rw [hle, EvmYul.fromBytes', fromBytes'_replicate_zero]
  decide

private theorem dispatcherMemory_scratch :
    Bridge.Statement.scratchPrefix Bridge.Statement.dispatcherMemory =
      ffi.ByteArray.zeroes ⟨0x40⟩ := by
  unfold Bridge.Statement.scratchPrefix Bridge.Statement.dispatcherMemory
  have hwr := ByteArray.write_eq_of_grows ((⟨0x80⟩ : UInt256).toByteArray) ByteArray.empty
    (⟨0x40⟩ : UInt256).toNat 32 (by decide) (UInt256.size_toByteArray _)
    (by simp [ByteArray.size_empty]) pad64
  have hsz := ByteArray.size_write ((⟨0x80⟩ : UInt256).toByteArray) ByteArray.empty
    (⟨0x40⟩ : UInt256).toNat 32 (by decide) (UInt256.size_toByteArray _) pad64
  rw [ByteArray.readWithPadding_eq_extract _ _ _ (by decide) (by decide)
    (by rw [hsz, ByteArray.size_empty]; decide), hwr]
  ext1
  have h64 : (⟨0x40⟩ : UInt256).toNat = 64 := by decide
  rw [h64, ByteArray.size_empty, Nat.sub_zero]
  simp only [ByteArray.data_extract]
  have hempty : ByteArray.empty.data.extract 0 64 = (#[] : Array UInt8) := by
    simp [ByteArray.size_empty]
  rw [hempty, Array.empty_append]
  rw [show (0 + 64 : Nat) = 64 from rfl]
  have hpre :
      (Array.replicate 64 (0 : UInt8) ++ ((⟨0x80⟩ : UInt256).toByteArray).data).extract 0 64 =
        (Array.replicate 64 (0 : UInt8)).extract 0 64 := by
    simpa using
      (Array.extract_append_left (A := Array.replicate 64 (0 : UInt8))
        (B := ((⟨0x80⟩ : UInt256).toByteArray).data))
  rw [hpre, Array.extract_replicate]
  change Array.replicate 64 (0 : UInt8) = (ffi.ByteArray.zeroes (USize.ofNat 0x40)).data
  unfold ffi.ByteArray.zeroes
  show Array.replicate 64 (0 : UInt8) = Array.replicate (USize.ofNat 0x40).toNat 0
  have hu : (USize.ofNat 0x40).toNat = 64 :=
    ffi.ByteArray.toNat_natCast_of_lt 64 (by
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega)
  rw [hu]

private theorem dispatcherMemory_freeWord (s : EVM.State)
    (hmem : s.memory = Bridge.Statement.dispatcherMemory) (haw : s.activeWords = ⟨3⟩) :
    s.toMachineState.lookupMemory ⟨0x40⟩ = ⟨0x80⟩ := by
  unfold EvmYul.MachineState.lookupMemory
  rw [hmem, haw]
  unfold Bridge.Statement.dispatcherMemory
  have hszW := ByteArray.size_write ((⟨0x80⟩ : UInt256).toByteArray) ByteArray.empty
    (⟨0x40⟩ : UInt256).toNat 32 (by decide) (UInt256.size_toByteArray _) pad64
  have hsz : (⟨0x40⟩ : UInt256).toNat <
      ((⟨0x80⟩ : UInt256).toByteArray.write 0 ByteArray.empty (⟨0x40⟩ : UInt256).toNat 32).size := by
    rw [hszW, ByteArray.size_empty]; decide
  have haw' : ¬ ((⟨0x40⟩ : UInt256) ≥ ⟨3⟩ * ⟨32⟩) := by decide
  rw [ite_eq_right (by simpa using And.intro hsz haw')]
  have hread := ByteArray.readWithPadding_write_self_of_grows
    ((⟨0x80⟩ : UInt256).toByteArray) ByteArray.empty
    (⟨0x40⟩ : UInt256).toNat 32 (by decide) (by decide) (UInt256.size_toByteArray _)
    (by simp [ByteArray.size_empty]) pad64
  rw [hread]
  change UInt256.ofNat (EvmYul.fromByteArrayBigEndian ((⟨0x80⟩ : UInt256).toByteArray)) = ⟨0x80⟩
  rw [be80]
  rfl

theorem hyp_dispatcher : Bridge.Statement.Hyp_dispatcher := by
  intro s0 hcode hpc hstack haw hmem hszLt hgas
  have hjd11 : deployedValidJumps.contains ⟨0x0011⟩ = true :=
    contains_of_mem Bridge.Artifact.JumpDests.dispatcher_jumpdest_0011
  have hjd24 : deployedValidJumps.contains ⟨0x0024⟩ = true :=
    contains_of_mem Bridge.Artifact.JumpDests.dispatcher_jumpdest_0024
  have hjda6 : deployedValidJumps.contains ⟨0x00a6⟩ = true :=
    contains_of_mem Bridge.Artifact.JumpDests.dispatcher_jumpdest_00a6
  have hjd28 : deployedValidJumps.contains ⟨0x28db⟩ = true :=
    contains_of_mem Bridge.Artifact.JumpDestsFull.jumpdest_28db
  by_cases hval0 : s0.executionEnv.weiValue == ⟨0⟩
  · simp only [hval0]
    by_cases hsome : (decodeVerifyCalldata s0.executionEnv.calldata).isSome
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
      simp only [hd]
      have hvalid : validAbiCalldata s0.executionEnv.calldata :=
        (decodeVerifyCalldata_isSome_iff s0.executionEnv.calldata).mp (by simp [hd])
      unfold validAbiCalldata at hvalid
      obtain ⟨hsz4, hsel, hsz164, hRelB, hRelF, hLenB, hLenF⟩ := hvalid
      have hval : s0.executionEnv.weiValue = ⟨0⟩ := by simpa using hval0
      have hselW :
          UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ =
            ⟨0xf2fd7e98⟩ := by
        have h4 := read4_eq_shr s0.executionEnv.calldata hsz4
        have hselN : readBeNat s0.executionEnv.calldata 0 4 = 0xf2fd7e98 := by
          simpa [verifySelector] using hsel
        exact uint_eq_of_toNat _ _ (((h4.symm.trans hselN).trans (by decide)))
      have hRelB' :
          (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff := by
        rw [read32_toNat _ _ (by decide)]; exact hRelB
      have hRelF' :
          (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 ≤
            s0.executionEnv.calldata.size := by
        rw [read32_toNat _ _ (by decide)]; omega
      have hLenOff :
          (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat =
            readBeNat s0.executionEnv.calldata 132 32 + 4 :=
        rel_add4 _ hRelB
      have hLenU64 : readBeNat s0.executionEnv.calldata 132 32 + 4 + 32 < 2 ^ 64 :=
        lenOff_lt _ hRelB hRelF hszLt
      have hLenB' :
          (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
            ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤
            0xffffffffffffffff := by
        rw [show (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat =
              readBeNat s0.executionEnv.calldata 132 32 + 4 from hLenOff]
        rw [read32_toNat _ _ hLenU64]
        have hidx :
            readBeNat s0.executionEnv.calldata 132 32 + 4 =
              4 + readBeNat s0.executionEnv.calldata 132 32 := by omega
        simpa [hidx] using hLenB
      have hLenF' :
          (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 +
            (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
              ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤
            s0.executionEnv.calldata.size := by
        rw [read32_toNat _ _ (by decide)]
        rw [show (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat =
              readBeNat s0.executionEnv.calldata 132 32 + 4 from hLenOff]
        rw [read32_toNat _ _ hLenU64]
        have hidx :
            readBeNat s0.executionEnv.calldata 132 32 + 4 =
              4 + readBeNat s0.executionEnv.calldata 132 32 := by omega
        have hLF := hLenF
        rw [← hidx] at hLF
        omega
      obtain ⟨sEnd, hreach, henv, hacc, hsub, hret, hpcE, hst, hawE, hmemE, hgE⟩ :=
        X_valid_abi_reaches_fun_verify_uniform (validJumps := deployedValidJumps)
          hcode hpc hstack haw hmem hval (by omega) hszLt hselW hRelB' hRelF' hLenB' hLenF'
          hjd11 hjd24 hjd28 (by unfold cancunGasCeiling at hgas; omega)
      refine ⟨sEnd, 76, ?_, henv, hacc, congrArg (fun st => st.logSeries) hsub, ?_, hgE⟩
      · intro fuelRem
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hreach fuelRem
      · refine ⟨hcode ▸ henv ▸ rfl, hval ▸ henv ▸ rfl, ?_, ?_, hpcE, hawE, ?_, ?_, hmemE, ?_, ?_, ?_⟩
        · rw [henv]; exact hszLt
        · rw [henv]; exact hd
        · rw [hst, henv]; rfl
        · simp [hst]
        · rw [hmemE]; exact dispatcherMemory_scratch
        · unfold freeMemWord
          exact dispatcherMemory_freeWord sEnd hmemE hawE
        · rw [hgE]; unfold cancunGasCeiling dispatcherValidGas at *; omega
    · have hnone : decodeVerifyCalldata s0.executionEnv.calldata = none :=
        Option.not_isSome_iff_eq_none.mp hsome
      simp only [hnone]
      have hval : s0.executionEnv.weiValue = ⟨0⟩ := by simpa using hval0
      by_cases h4 : s0.executionEnv.calldata.size < 4
      · obtain ⟨g, hgX, hgV⟩ :=
          X_short_calldata_reverts (validJumps := deployedValidJumps) (fuel := 0)
            hcode hpc hstack haw h4 (by unfold cancunGasCeiling at hgas; omega)
        exact ⟨14, g, by simpa using hgX, by rw [hgV]; omega, by rw [hgV]; unfold dispatcherValidGas; omega⟩
      · have hsz4 : 4 ≤ s0.executionEnv.calldata.size := by omega
        by_cases hsel : readBeNat s0.executionEnv.calldata 0 4 = verifySelector
        · by_cases h164 : 164 ≤ s0.executionEnv.calldata.size
          · have h164sz : 4 + 160 ≤ s0.executionEnv.calldata.size := by omega
            by_cases hRB : readBeNat s0.executionEnv.calldata 132 32 ≤ 0xffffffffffffffff
            · by_cases hRF : 4 + readBeNat s0.executionEnv.calldata 132 32 + 32 ≤ s0.executionEnv.calldata.size
              · by_cases hLB : readBeNat s0.executionEnv.calldata (4 + readBeNat s0.executionEnv.calldata 132 32) 32 ≤ 0xffffffffffffffff
                · by_cases hLF : 4 + readBeNat s0.executionEnv.calldata 132 32 + 32 +
                      readBeNat s0.executionEnv.calldata (4 + readBeNat s0.executionEnv.calldata 132 32) 32 ≤
                      s0.executionEnv.calldata.size
                  · exact absurd ((decodeVerifyCalldata_isSome_iff _).mpr
                      ⟨hsz4, hsel, h164sz, hRB, hRF, hLB, hLF⟩) (by simp [hnone])
                  · have hRelB' :
                        (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff := by
                      rw [read32_toNat _ _ (by decide)]; exact hRB
                    have hRelF' :
                        (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 ≤
                          s0.executionEnv.calldata.size := by
                      rw [read32_toNat _ _ (by decide)]; omega
                    have hLenOff := rel_add4 s0.executionEnv.calldata hRB
                    have hLenU64 := lenOff_lt s0.executionEnv.calldata hRB hRF hszLt
                    have hLenB' :
                        (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
                          ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat ≤
                          0xffffffffffffffff := by
                      rw [show (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat =
                            readBeNat s0.executionEnv.calldata 132 32 + 4 from hLenOff]
                      rw [read32_toNat _ _ hLenU64]
                      have hidx :
                          readBeNat s0.executionEnv.calldata 132 32 + 4 =
                            4 + readBeNat s0.executionEnv.calldata 132 32 := by omega
                      simpa [hidx] using hLB
                    have hLenNo :
                        s0.executionEnv.calldata.size <
                          (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 +
                          (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
                            ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat := by
                      rw [read32_toNat _ _ (by decide)]
                      rw [show (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat =
                            readBeNat s0.executionEnv.calldata 132 32 + 4 from hLenOff]
                      rw [read32_toNat _ _ hLenU64]
                      have hidx :
                          readBeNat s0.executionEnv.calldata 132 32 + 4 =
                            4 + readBeNat s0.executionEnv.calldata 132 32 := by omega
                      have hno := hLF
                      rw [← hidx] at hno
                      omega
                    have hselW :
                        UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ =
                          ⟨0xf2fd7e98⟩ := by
                      have h4e := read4_eq_shr s0.executionEnv.calldata hsz4
                      exact uint_eq_of_toNat _ _ ((h4e.symm.trans (by simpa [verifySelector] using hsel)).trans (by decide))
                    obtain ⟨g, hgX, hgV⟩ :=
                      X_bad_sigLen_fit_reverts (validJumps := deployedValidJumps) (fuel := 0)
                        hcode hpc hstack haw hmem hval (by unfold cancunGasCeiling at hgas; omega) hszLt hselW hRelB' hRelF' hLenB' hLenNo
                        hjd11 hjd24 hjda6 (by unfold cancunGasCeiling at hgas; omega)
                    exact ⟨77, g, by simpa using hgX, by rw [hgV]; omega, by rw [hgV]; unfold dispatcherValidGas; omega⟩
                · have hRelB' :
                      (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff := by
                    rw [read32_toNat _ _ (by decide)]; exact hRB
                  have hRelF' :
                      (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 ≤
                        s0.executionEnv.calldata.size := by
                    rw [read32_toNat _ _ (by decide)]; omega
                  have hLenOff := rel_add4 s0.executionEnv.calldata hRB
                  have hLenU64 := lenOff_lt s0.executionEnv.calldata hRB hRF hszLt
                  have hLenOver :
                      0xffffffffffffffff <
                        (uInt256OfByteArray (s0.executionEnv.calldata.readBytes
                          ((uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat) 32)).toNat := by
                    rw [show (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat =
                          readBeNat s0.executionEnv.calldata 132 32 + 4 from hLenOff]
                    rw [read32_toNat _ _ hLenU64]
                    have hidx :
                        readBeNat s0.executionEnv.calldata 132 32 + 4 =
                          4 + readBeNat s0.executionEnv.calldata 132 32 := by omega
                    simpa [hidx] using hLB
                  have hselW :
                      UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ =
                        ⟨0xf2fd7e98⟩ := by
                    have h4e := read4_eq_shr s0.executionEnv.calldata hsz4
                    exact uint_eq_of_toNat _ _ ((h4e.symm.trans (by simpa [verifySelector] using hsel)).trans (by decide))
                  obtain ⟨g, hgX, hgV⟩ :=
                    X_bad_sigLen_bound_reverts (validJumps := deployedValidJumps) (fuel := 0)
                      hcode hpc hstack haw hmem hval (by unfold cancunGasCeiling at hgas; omega) hszLt hselW hRelB' hRelF' hLenOver
                      hjd11 hjd24 hjda6 (by unfold cancunGasCeiling at hgas; omega)
                  exact ⟨67, g, by simpa using hgX, by rw [hgV]; omega, by rw [hgV]; unfold dispatcherValidGas; omega⟩
              · have hRelB' :
                    (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat ≤ 0xffffffffffffffff := by
                  rw [read32_toNat _ _ (by decide)]; exact hRB
                have hRelNo :
                    s0.executionEnv.calldata.size <
                      (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat + 36 := by
                  rw [read32_toNat _ _ (by decide)]; omega
                have hselW :
                    UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ =
                      ⟨0xf2fd7e98⟩ := by
                  have h4e := read4_eq_shr s0.executionEnv.calldata hsz4
                  exact uint_eq_of_toNat _ _ ((h4e.symm.trans (by simpa [verifySelector] using hsel)).trans (by decide))
                obtain ⟨g, hgX, hgV⟩ :=
                  X_bad_relOff_fit_reverts (validJumps := deployedValidJumps) (fuel := 0)
                    hcode hpc hstack haw hmem hval h164 hszLt hselW hRelB' hRelNo
                    hjd11 hjd24 hjda6 (by unfold cancunGasCeiling at hgas; omega)
                exact ⟨57, g, by simpa using hgX, by rw [hgV]; omega, by rw [hgV]; unfold dispatcherValidGas; omega⟩
            · have hRelOver :
                  0xffffffffffffffff <
                    (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0x84 32)).toNat := by
                rw [read32_toNat _ _ (by decide)]; omega
              have hselW :
                  UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ =
                    ⟨0xf2fd7e98⟩ := by
                have h4e := read4_eq_shr s0.executionEnv.calldata hsz4
                exact uint_eq_of_toNat _ _ ((h4e.symm.trans (by simpa [verifySelector] using hsel)).trans (by decide))
              obtain ⟨g, hgX, hgV⟩ :=
                X_bad_relOff_bound_reverts (validJumps := deployedValidJumps) (fuel := 0)
                  hcode hpc hstack haw hmem hval (by unfold cancunGasCeiling at hgas; omega) hszLt hselW hRelOver
                  hjd11 hjd24 hjda6 (by unfold cancunGasCeiling at hgas; omega)
              exact ⟨49, g, by simpa using hgX, by rw [hgV]; omega, by rw [hgV]; unfold dispatcherValidGas; omega⟩
          · have hselW :
                UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ =
                  ⟨0xf2fd7e98⟩ := by
              have h4e := read4_eq_shr s0.executionEnv.calldata hsz4
              exact uint_eq_of_toNat _ _ ((h4e.symm.trans (by simpa [verifySelector] using hsel)).trans (by decide))
            have hshort : s0.executionEnv.calldata.size < 164 := by omega
            obtain ⟨g, hgX, hgV⟩ :=
              X_short_abi_reverts (validJumps := deployedValidJumps) (fuel := 0)
                hcode hpc hstack haw hmem hval hsz4 hshort hselW hjd11 hjd24 hjda6 (by unfold cancunGasCeiling at hgas; omega)
            exact ⟨34, g, by simpa using hgX, by rw [hgV]; omega, by rw [hgV]; unfold dispatcherValidGas; omega⟩
        · have hbad :
              UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ ≠
                ⟨0xf2fd7e98⟩ := by
            intro heq
            have h4e := read4_eq_shr s0.executionEnv.calldata hsz4
            have hto : readBeNat s0.executionEnv.calldata 0 4 = 0xf2fd7e98 := by
              rw [h4e]; exact (congrArg UInt256.toNat heq).trans (by decide)
            exact hsel (by simpa [verifySelector] using hto)
          obtain ⟨g, hgX, hgV⟩ :=
            X_bad_selector_reverts (validJumps := deployedValidJumps) (fuel := 0)
              hcode hpc hstack haw hsz4 (by unfold cancunGasCeiling at hgas; omega) hbad hjd11 (by unfold cancunGasCeiling at hgas; omega)
          exact ⟨24, g, by simpa using hgX, by rw [hgV]; omega, by rw [hgV]; unfold dispatcherValidGas; omega⟩
  · have hvalNe : s0.executionEnv.weiValue ≠ ⟨0⟩ := by
      intro h; apply hval0; simpa [h]
    simp only [show (s0.executionEnv.weiValue == ⟨0⟩) = false from by simpa using hval0]
    by_cases h4 : s0.executionEnv.calldata.size < 4
    · obtain ⟨g, hgX, hgV⟩ :=
        X_short_calldata_reverts (validJumps := deployedValidJumps) (fuel := 0)
          hcode hpc hstack haw h4 (by unfold cancunGasCeiling at hgas; omega)
      exact ⟨14, g, by simpa using hgX, by rw [hgV]; omega, by rw [hgV]; unfold dispatcherValidGas; omega⟩
    · have hsz4 : 4 ≤ s0.executionEnv.calldata.size := by omega
      by_cases hsel : readBeNat s0.executionEnv.calldata 0 4 = verifySelector
      · have hselW :
            UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ =
              ⟨0xf2fd7e98⟩ := by
          have h4e := read4_eq_shr s0.executionEnv.calldata hsz4
          exact uint_eq_of_toNat _ _ ((h4e.symm.trans (by simpa [verifySelector] using hsel)).trans (by decide))
        obtain ⟨g, hgX, hgV⟩ :=
          X_nonzero_weiValue_reverts (validJumps := deployedValidJumps) (fuel := 0)
            hcode hpc hstack haw hmem hsz4 (by omega) hselW hvalNe hjd11 hjd24 hjda6
            (by unfold cancunGasCeiling at hgas; omega)
        exact ⟨27, g, by simpa using hgX, by rw [hgV]; omega, by rw [hgV]; unfold dispatcherValidGas; omega⟩
      · have hbad :
            UInt256.shiftRight (uInt256OfByteArray (s0.executionEnv.calldata.readBytes 0 32)) ⟨0xe0⟩ ≠
              ⟨0xf2fd7e98⟩ := by
          intro heq
          have h4e := read4_eq_shr s0.executionEnv.calldata hsz4
          have hto : readBeNat s0.executionEnv.calldata 0 4 = 0xf2fd7e98 := by
            rw [h4e]; exact (congrArg UInt256.toNat heq).trans (by decide)
          exact hsel (by simpa [verifySelector] using hto)
        obtain ⟨g, hgX, hgV⟩ :=
          X_bad_selector_reverts (validJumps := deployedValidJumps) (fuel := 0)
            hcode hpc hstack haw hsz4 (by unfold cancunGasCeiling at hgas; omega) hbad hjd11 (by unfold cancunGasCeiling at hgas; omega)
        exact ⟨24, g, by simpa using hgX, by rw [hgV]; omega, by rw [hgV]; unfold dispatcherValidGas; omega⟩

end Bridge.Subroutines.XReachesDispatcherGlue

