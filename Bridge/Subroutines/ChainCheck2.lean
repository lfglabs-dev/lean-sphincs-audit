import Bridge.Artifact.ChainSliceLo
import Bridge.Artifact.ChainSliceHi
import Bridge.Artifact.WotsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.ChainCheck2

theorem blockWidth_append (l1 l2 : List SymOp) :
    blockWidth (l1 ++ l2) = blockWidth l1 + blockWidth l2 := by
  induction l1 generalizing l2 with
  | nil => simp [blockWidth]
  | cons op rest ih => simp [blockWidth, ih]; omega

theorem blockWidth_take_le (l : List SymOp) : ∀ j, blockWidth (l.take j) ≤ blockWidth l := by
  induction l with
  | nil => intro j; simp [blockWidth]
  | cons a as ih =>
    intro j
    cases j with
    | zero => simp [blockWidth]
    | succ k =>
      have h : (a :: as).take k.succ = a :: as.take k := by rfl
      rw [h]
      simp [blockWidth]
      have := ih k
      omega

theorem decode_append_left_tight (a b : ByteArray) (pc : UInt256)
    (hlt : pc.toNat < a.size) (ha : a.size < 2 ^ 64)
    (hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      a.get? pc.toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨ pc.toNat + 1 + argOnNBytesOfInstr instr ≤ a.size) :
    decode (a ++ b) pc = decode a pc := by
  unfold decode
  rw [byteArray_get?_append_left a b pc.toNat hlt]
  cases hget : a.get? pc.toNat with
  | none => simp [ByteArray.get?, hlt] at hget
  | some byte =>
    cases hparse : parseInstr byte with
    | none => simp only [hparse, Bind.bind, Option.bind]
    | some instr =>
      simp only [hparse, Bind.bind, Option.bind]
      have hw := argOnNBytesOfInstr_le instr
      split
      · rfl
      · have hrng : pc.toNat.succ + argOnNBytesOfInstr instr ≤ a.size := by
          rcases hbyte byte instr hget hparse with hz | hr
          · omega
          · omega
        congr 2
        unfold ByteArray.extract'
        have hb1 : pc.toNat.succ < 2 ^ 64 := by omega
        have hb2 : pc.toNat.succ + argOnNBytesOfInstr instr < 2 ^ 64 := by omega
        simp only [hb1, hb2, decide_true, Bool.and_self, ite_true]
        rw [byteArray_extract_append_left a b _ _ hrng]

theorem checkCode_append_split (code : ByteArray) (pc : Nat) (xs ys : List SymOp) :
    checkCode code pc (xs ++ ys) =
      (checkCode code pc xs && checkCode code (pc + blockWidth xs) ys) := by
  induction xs generalizing pc with
  | nil => simp [checkCode, blockWidth]
  | cons op rest ih =>
    simp only [checkCode, blockWidth, List.cons_append]
    rw [ih (pc + op.pcDelta)]
    ac_rfl

theorem checkCode_append_left_tight (a b : ByteArray) (ha : a.size < 2 ^ 64) :
    ∀ (pc : Nat) (ops : List SymOp),
      (∀ (i : Nat), i < ops.length →
        pc + blockWidth (ops.take (i + 1)) ≤ a.size) →
      (∀ (i : Nat), i < ops.length →
        ∀ (byte : UInt8) (instr : Operation .EVM),
          a.get? (pc + blockWidth (ops.take i)) = some byte →
          parseInstr byte = some instr →
          argOnNBytesOfInstr instr = 0 ∨
            pc + blockWidth (ops.take i) + 1 + argOnNBytesOfInstr instr ≤ a.size) →
      checkCode (a ++ b) pc ops = checkCode a pc ops := by
  intro pc ops
  induction ops generalizing pc with
  | nil => intro _ _; rfl
  | cons op rest ih =>
    intro hfit hbyte
    simp only [checkCode] at ⊢
    have hlt : pc < a.size := by
      have h0 := hfit 0 (by simp)
      simp [blockWidth, List.take] at h0
      have hpos : 0 < op.pcDelta := by cases op <;> simp [SymOp.pcDelta]
      omega
    have hpcToNat : (UInt256.ofNat pc).toNat = pc := by
      change (BitVec.ofNat 256 pc).toNat = pc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbr : decode (a ++ b) (UInt256.ofNat pc) = decode a (UInt256.ofNat pc) := by
      refine decode_append_left_tight a b (UInt256.ofNat pc) ?_ ha ?_
      · rwa [hpcToNat]
      · intro byte instr hget hparse
        have hget' : a.get? pc = some byte := by rwa [← hpcToNat]
        have hpos : pc + blockWidth ((op :: rest).take 0) = pc := by simp [blockWidth]
        have hb := hbyte 0 (by simp) byte instr (by rwa [hpos]) hparse
        rw [hpos] at hb
        simpa [hpcToNat] using hb
    rw [hbr]
    rw [ih (pc + op.pcDelta)
      (fun i hi => by
        have := hfit (i + 1) (by simp at hi ⊢; omega)
        rw [show (i + 1 : Nat) = i.succ from (Nat.succ_eq_add_one i).symm] at this
        simp [blockWidth, List.take] at this
        omega)
      (fun i hi byte instr hget hparse => by
        have hpos : pc + blockWidth ((op :: rest).take (i + 1)) =
            (pc + op.pcDelta) + blockWidth (rest.take i) := by
          rw [show (i + 1 : Nat) = i.succ from (Nat.succ_eq_add_one i).symm]
          simp [blockWidth, List.take]
          omega
        have hb := hbyte (i + 1) (by simp at hi ⊢; omega) byte instr
          (by rw [hpos]; exact hget) hparse
        rw [hpos] at hb
        exact hb)]

theorem byteArray_extract_split (ba : ByteArray) (s m e : Nat)
    (h1 : s ≤ m) (h2 : m ≤ e) (h3 : e ≤ ba.size) :
    ba.extract s e = ba.extract s m ++ ba.extract m e := by
  apply ByteArray.ext
  apply Array.ext
  · change (ba.extract s e).size = (ba.extract s m ++ ba.extract m e).size
    simp [ByteArray.size_extract]; omega
  · intro i hi1 hi2
    have hsz1 : i < (ba.extract s e).size := hi1
    have hsz2 : i < (ba.extract s m ++ ba.extract m e).size := hi2
    have hszL : (ba.extract s m).size = m - s := by simp [ByteArray.size_extract]; omega
    have hszR : (ba.extract m e).size = e - m := by simp [ByteArray.size_extract]; omega
    change (ba.extract s e)[i]'hsz1 = (ba.extract s m ++ ba.extract m e)[i]'hsz2
    rw [ByteArray.getElem_extract]
    by_cases hlt : i < m - s
    · rw [ByteArray.getElem_append_left (by omega)]
      rw [ByteArray.getElem_extract]
    · rw [ByteArray.getElem_append_right (by omega)]
      rw [ByteArray.getElem_extract]
      congr 1; omega

theorem deployedBytecode_extract_chain_bridge (s e : Nat)
    (hs1 : 880 ≤ s) (hs2 : s ≤ 3760) (he1 : 3760 ≤ e) (he2 : e ≤ 3760 + 2880) :
    deployedBytecode.extract s e =
      chainLoSliceLit.extract (s - 880) 2880 ++
        chainHiSliceLit.extract 0 (e - 3760) := by
  have hloSplit := ChainSliceLo.deployedBytecode_chainLo_split
  have hhiSplit := ChainSliceHi.deployedBytecode_chainHi_split
  have hloSz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hhiSz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hdbSz : e ≤ deployedBytecode.size := by
    rw [hhiSplit.1, ByteArray.size_append, ByteArray.size_append, hhiSplit.2, hhiSz]; omega
  rw [byteArray_extract_split deployedBytecode s 3760 e hs2 he1 hdbSz]
  congr 1
  · rw [hloSplit.1]
    rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost =
          chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by simp only [ByteArray.append_assoc]]
    rw [byteArray_extract_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) s 3760
          (by rw [hloSplit.2]; omega)]
    rw [hloSplit.2]
    rw [byteArray_extract_append_left chainLoSliceLit chainLoPost (s - 880) (3760 - 880)
          (by omega)]
  · rw [hhiSplit.1]
    rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost =
          chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by simp only [ByteArray.append_assoc]]
    rw [byteArray_extract_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) 3760 e
          (by rw [hhiSplit.2])]
    rw [hhiSplit.2]
    rw [show 3760 - 3760 = 0 by rfl]
    rw [byteArray_extract_append_left chainHiSliceLit chainHiPost 0 (e - 3760)
          (by omega)]

theorem decode_chain_099d :
    decode deployedBytecode ⟨0x99d⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x99d⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x99d⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x99d⟩ : UInt256).toNat - chainLoPre.size = 1581 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1581 : UInt256).toNat = 1581 := by
    change (BitVec.ofNat 256 1581).toNat = 1581
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1581 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 1581).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1581).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 1581 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 1581) hlt hlt64 hbyte]
  decide

def chainChunk17 : List SymOp :=
  [ .jumpdest, .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
  .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk17_s0 : checkCode chainLoSliceLit 1582 [ .jumpdest, .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk17_s1 : checkCode chainLoSliceLit 1626 [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk17_s2 : checkCode chainLoSliceLit 1669 [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk17_s3 : checkCode chainLoSliceLit 1712 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk17_s4 : checkCode chainLoSliceLit 1755 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk17_s5 : checkCode chainLoSliceLit 1798 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk17_s6 : checkCode chainLoSliceLit 1841 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk17_s7 : checkCode chainLoSliceLit 1884 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk17 : checkCode deployedBytecode 2462 chainChunk17 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 2462 chainChunk17
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 2462 - chainLoPre.size = 1582 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 1582 chainChunk17
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk17 = ([ .jumpdest, .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]))))))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk17_s0, Bool.true_and]
  rw [show 1582 + blockWidth [ .jumpdest, .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1626 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk17_s1, Bool.true_and]
  rw [show 1626 + blockWidth [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1669 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk17_s2, Bool.true_and]
  rw [show 1669 + blockWidth [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1712 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk17_s3, Bool.true_and]
  rw [show 1712 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1755 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk17_s4, Bool.true_and]
  rw [show 1755 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1798 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk17_s5, Bool.true_and]
  rw [show 1798 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1841 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk17_s6, Bool.true_and]
  rw [show 1841 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1884 by rfl]
  exact checkCode_chainChunk17_s7

theorem decode_chain_0af8 :
    decode deployedBytecode ⟨0xaf8⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0xaf8⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0xaf8⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0xaf8⟩ : UInt256).toNat - chainLoPre.size = 1928 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1928 : UInt256).toNat = 1928 := by
    change (BitVec.ofNat 256 1928).toNat = 1928
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1928 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 1928).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1928).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 1928 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 1928) hlt hlt64 hbyte]
  decide

def chainChunk18 : List SymOp :=
  [ .jumpdest, .push32 ⟨0x4000000000000000000000000000000000000000000000000000000000000000⟩, .dup 2, .lt,
  .push2 ⟨0x1081⟩ ]

theorem checkCode_chainChunk18 : checkCode deployedBytecode 2809 chainChunk18 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 2809 chainChunk18
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 2809 - chainLoPre.size = 1929 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 1929 chainChunk18
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_0b20 :
    decode deployedBytecode ⟨0xb20⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0xb20⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0xb20⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0xb20⟩ : UInt256).toNat - chainLoPre.size = 1968 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1968 : UInt256).toNat = 1968 := by
    change (BitVec.ofNat 256 1968).toNat = 1968
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1968 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 1968).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1968).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 1968 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 1968) hlt hlt64 hbyte]
  decide

def chainChunk19 : List SymOp :=
  [ .push32 ⟨0x6000000000000000000000000000000000000000000000000000000000000000⟩, .dup 2, .lt, .push2 ⟨0xcce⟩ ]

theorem checkCode_chainChunk19 : checkCode deployedBytecode 2849 chainChunk19 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 2849 chainChunk19
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 2849 - chainLoPre.size = 1969 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 1969 chainChunk19
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_0b47 :
    decode deployedBytecode ⟨0xb47⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0xb47⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0xb47⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0xb47⟩ : UInt256).toNat - chainLoPre.size = 2007 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 2007 : UInt256).toNat = 2007 := by
    change (BitVec.ofNat 256 2007).toNat = 2007
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 2007 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 2007).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 2007).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 2007 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 2007) hlt hlt64 hbyte]
  decide

def chainChunk20 : List SymOp :=
  [ .pop, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
  .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk20_s0 : checkCode chainLoSliceLit 2008 [ .pop, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk20_s1 : checkCode chainLoSliceLit 2052 [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk20_s2 : checkCode chainLoSliceLit 2095 [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk20_s3 : checkCode chainLoSliceLit 2138 [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk20_s4 : checkCode chainLoSliceLit 2181 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk20_s5 : checkCode chainLoSliceLit 2224 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk20_s6 : checkCode chainLoSliceLit 2267 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk20_s7 : checkCode chainLoSliceLit 2310 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk20_s8 : checkCode chainLoSliceLit 2353 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk20 : checkCode deployedBytecode 2888 chainChunk20 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 2888 chainChunk20
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 2888 - chainLoPre.size = 2008 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 2008 chainChunk20
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk20 = ([ .pop, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ])))))))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk20_s0, Bool.true_and]
  rw [show 2008 + blockWidth [ .pop, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2052 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk20_s1, Bool.true_and]
  rw [show 2052 + blockWidth [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2095 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk20_s2, Bool.true_and]
  rw [show 2095 + blockWidth [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2138 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk20_s3, Bool.true_and]
  rw [show 2138 + blockWidth [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2181 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk20_s4, Bool.true_and]
  rw [show 2181 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2224 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk20_s5, Bool.true_and]
  rw [show 2224 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2267 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk20_s6, Bool.true_and]
  rw [show 2267 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2310 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk20_s7, Bool.true_and]
  rw [show 2310 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2353 by rfl]
  exact checkCode_chainChunk20_s8

theorem decode_chain_0ccd :
    decode deployedBytecode ⟨0xccd⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0xccd⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0xccd⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0xccd⟩ : UInt256).toNat - chainLoPre.size = 2397 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 2397 : UInt256).toNat = 2397 := by
    change (BitVec.ofNat 256 2397).toNat = 2397
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 2397 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 2397).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 2397).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 2397 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 2397) hlt hlt64 hbyte]
  decide

def chainChunk21 : List SymOp :=
  [ .jumpdest, .push32 ⟨0x5000000000000000000000000000000000000000000000000000000000000000⟩, .gt, .push2 ⟨0xea5⟩ ]

theorem checkCode_chainChunk21 : checkCode deployedBytecode 3278 chainChunk21 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 3278 chainChunk21
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 3278 - chainLoPre.size = 2398 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 2398 chainChunk21
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_0cf4 :
    decode deployedBytecode ⟨0xcf4⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0xcf4⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0xcf4⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0xcf4⟩ : UInt256).toNat - chainLoPre.size = 2436 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 2436 : UInt256).toNat = 2436 := by
    change (BitVec.ofNat 256 2436).toNat = 2436
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 2436 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 2436).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 2436).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 2436 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 2436) hlt hlt64 hbyte]
  decide

def chainChunk22 : List SymOp :=
  [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
  .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk22_s0 : checkCode chainLoSliceLit 2437 [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk22_s1 : checkCode chainLoSliceLit 2480 [ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk22_s2 : checkCode chainLoSliceLit 2523 [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk22_s3 : checkCode chainLoSliceLit 2566 [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk22_s4 : checkCode chainLoSliceLit 2609 [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk22_s5 : checkCode chainLoSliceLit 2652 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk22_s6 : checkCode chainLoSliceLit 2695 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk22_s7 : checkCode chainLoSliceLit 2738 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk22_s8 : checkCode chainLoSliceLit 2781 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk22_s9 : checkCode chainLoSliceLit 2824 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk22 : checkCode deployedBytecode 3317 chainChunk22 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 3317 chainChunk22
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 3317 - chainLoPre.size = 2437 := by rw [chainLoPre_size]
  rw [hpc]
  have hfit : ∀ i, i < chainChunk22.length → 2437 + blockWidth (chainChunk22.take (i + 1)) ≤ chainLoSliceLit.size := by
    intro i hi
    have hbw := blockWidth_take_le chainChunk22 (i + 1)
    have hb : blockWidth chainChunk22 = 431 := by decide
    omega
  have hbyte : ∀ i, i < chainChunk22.length → ∀ byte instr,
      chainLoSliceLit.get? (2437 + blockWidth (chainChunk22.take i)) = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        2437 + blockWidth (chainChunk22.take i) + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro i hi byte instr hget hparse
    have hlen : chainChunk22.length = 81 := by decide
    rw [hlen] at hi
    by_cases hlt_i : i < 73
    · have hle : blockWidth (chainChunk22.take i) ≤ blockWidth (chainChunk22.take 72) := by
        have : chainChunk22.take i = (chainChunk22.take 72).take i := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this]; exact blockWidth_take_le _ i
      have hbwc : blockWidth (chainChunk22.take 72) = 387 := by decide
      have hw := argOnNBytesOfInstr_le instr
      exact Or.inr (by omega)
    · have hge_i : 73 ≤ i := by omega
      interval_cases i
      · have hpos : 2437 + blockWidth (chainChunk22.take 73) = 2857 := by decide
        rw [hpos] at hget
        have hb : chainLoSliceLit.get? 2857 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by rw [hsz]; decide)
      · have hpos : 2437 + blockWidth (chainChunk22.take 74) = 2859 := by decide
        rw [hpos] at hget
        have hb : chainLoSliceLit.get? 2859 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2437 + blockWidth (chainChunk22.take 75) = 2860 := by decide
        rw [hpos] at hget
        have hb : chainLoSliceLit.get? 2860 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by rw [hsz]; decide)
      · have hpos : 2437 + blockWidth (chainChunk22.take 76) = 2862 := by decide
        rw [hpos] at hget
        have hb : chainLoSliceLit.get? 2862 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2437 + blockWidth (chainChunk22.take 77) = 2863 := by decide
        rw [hpos] at hget
        have hb : chainLoSliceLit.get? 2863 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by rw [hsz]; decide)
      · have hpos : 2437 + blockWidth (chainChunk22.take 78) = 2865 := by decide
        rw [hpos] at hget
        have hb : chainLoSliceLit.get? 2865 = some 0x5f := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2437 + blockWidth (chainChunk22.take 79) = 2866 := by decide
        rw [hpos] at hget
        have hb : chainLoSliceLit.get? 2866 = some 0x20 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2437 + blockWidth (chainChunk22.take 80) = 2867 := by decide
        rw [hpos] at hget
        have hb : chainLoSliceLit.get? 2867 = some 0x90 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
  rw [checkCode_append_left_tight chainLoSliceLit chainLoPost hlt64 2437 chainChunk22 hfit hbyte]
  have hsplit_ops : chainChunk22 = ([ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]))))))))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk22_s0, Bool.true_and]
  rw [show 2437 + blockWidth [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2480 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk22_s1, Bool.true_and]
  rw [show 2480 + blockWidth [ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2523 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk22_s2, Bool.true_and]
  rw [show 2523 + blockWidth [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2566 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk22_s3, Bool.true_and]
  rw [show 2566 + blockWidth [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2609 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk22_s4, Bool.true_and]
  rw [show 2609 + blockWidth [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2652 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk22_s5, Bool.true_and]
  rw [show 2652 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2695 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk22_s6, Bool.true_and]
  rw [show 2695 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2738 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk22_s7, Bool.true_and]
  rw [show 2738 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2781 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk22_s8, Bool.true_and]
  rw [show 2781 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2824 by rfl]
  exact checkCode_chainChunk22_s9

theorem decode_chain_0ea4 :
    decode deployedBytecode ⟨0xea4⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0xea4⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0xea4⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0xea4⟩ : UInt256).toNat - chainLoPre.size = 2868 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 2868 : UInt256).toNat = 2868 := by
    change (BitVec.ofNat 256 2868).toNat = 2868
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 2868 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 2868).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 2868).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 2868 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 2868) hlt hlt64 hbyte]
  decide

def chainChunk23 : List SymOp :=
  [ .jumpdest, .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
  .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

def chainChunk23_pre : List SymOp :=
  [ .jumpdest ]

def chainChunk23_suf : List SymOp :=
  [ .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk23_pre : checkCode deployedBytecode 3749 chainChunk23_pre = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 3749 chainChunk23_pre
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 3749 - chainLoPre.size = 2869 := by rw [chainLoPre_size]
  rw [hpc]
  have hfit : ∀ i, i < chainChunk23_pre.length → 2869 + blockWidth (chainChunk23_pre.take (i + 1)) ≤ chainLoSliceLit.size := by
    intro i hi
    have hbw := blockWidth_take_le chainChunk23_pre (i + 1)
    have hb : blockWidth chainChunk23_pre = 1 := by decide
    omega
  have hbyte : ∀ i, i < chainChunk23_pre.length → ∀ byte instr,
      chainLoSliceLit.get? (2869 + blockWidth (chainChunk23_pre.take i)) = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        2869 + blockWidth (chainChunk23_pre.take i) + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro i hi byte instr hget hparse
    have hlen : chainChunk23_pre.length = 1 := by decide
    rw [hlen] at hi
    interval_cases i
    · have hpos : 2869 + blockWidth (chainChunk23_pre.take 0) = 2869 := by decide
      rw [hpos] at hget
      have hb : chainLoSliceLit.get? 2869 = some 0x5b := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inl (by decide)
  rw [checkCode_append_left_tight chainLoSliceLit chainLoPost hlt64 2869 chainChunk23_pre hfit hbyte]
  decide

theorem checkCode_chainChunk23_cross : checkCode deployedBytecode 3750 [.push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩] = true := by
  have hloSplit := ChainSliceLo.deployedBytecode_chainLo_split
  have hloSz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hpcNat : (UInt256.ofNat 3750 : UInt256).toNat = 3750 := by decide
  have hget : deployedBytecode.get? (UInt256.ofNat 3750).toNat = some 0x7f := by
    rw [hpcNat, hloSplit.1]
    rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost =
          chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by simp only [ByteArray.append_assoc]]
    rw [byteArray_get?_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 3750 (by rw [hloSplit.2]; omega)]
    rw [hloSplit.2]
    rw [byteArray_get?_append_left chainLoSliceLit chainLoPost (3750 - 880) (by rw [hloSz]; omega)]
    decide
  have hextract : deployedBytecode.extract' 3751 (3751 + 32) =
      chainLoSliceLit.extract (3751 - 880) 2880 ++ chainHiSliceLit.extract 0 (3783 - 3760) := by
    unfold ByteArray.extract'
    have hcond : (decide (3751 < 2 ^ 64) && decide (3751 + 32 < 2 ^ 64)) = true := by decide
    rw [hcond]
    simp only [↓reduceIte]
    exact deployedBytecode_extract_chain_bridge 3751 (3751 + 32) (by omega) (by omega) (by omega) (by omega)
  have hdec : decode deployedBytecode (UInt256.ofNat 3750) =
      some (.PUSH32, some (EvmYul.uInt256OfByteArray (chainLoSliceLit.extract (3751 - 880) 2880 ++ chainHiSliceLit.extract 0 (3783 - 3760)), 32)) := by
    unfold decode
    rw [hget]
    have hparse : parseInstr 0x7f = some .PUSH32 := by decide
    simp only [Bind.bind, Option.bind, hparse, argOnNBytesOfInstr]
    rw [hpcNat]
    change some (Operation.PUSH32, if (32 == 0) = true then none else some (EvmYul.uInt256OfByteArray (deployedBytecode.extract' 3751 (3751 + 32)), 32)) = _
    rw [show ((32 : Nat) == 0) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte, hextract]
  have hval : EvmYul.uInt256OfByteArray (chainLoSliceLit.extract (3751 - 880) 2880 ++ chainHiSliceLit.extract 0 (3783 - 3760)) = ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩ := by decide
  rw [hval] at hdec
  unfold checkCode
  rw [SymOp.toDecoded, hdec]
  rfl

theorem checkCode_chainChunk23_suf_s0 : checkCode chainHiSliceLit 23 [ .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore ] = true := by
  decide

theorem checkCode_chainChunk23_suf_s1 : checkCode chainHiSliceLit 72 [ .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk23_suf_s2 : checkCode chainHiSliceLit 119 [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk23_suf_s3 : checkCode chainHiSliceLit 162 [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk23_suf_s4 : checkCode chainHiSliceLit 205 [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk23_suf_s5 : checkCode chainHiSliceLit 248 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk23_suf_s6 : checkCode chainHiSliceLit 291 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk23_suf_s7 : checkCode chainHiSliceLit 334 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk23_suf_s8 : checkCode chainHiSliceLit 377 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk23_suf_s9 : checkCode chainHiSliceLit 420 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk23_suf : checkCode deployedBytecode 3783 chainChunk23_suf = true := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) 3783 chainChunk23_suf
        (by have := chainHiPre_size; omega) (by decide)]
  have hpc : 3783 - chainHiPre.size = 23 := by rw [chainHiPre_size]
  rw [hpc]
  rw [checkCode_append_left chainHiSliceLit chainHiPost 23 chainChunk23_suf
        (by rw [ChainSliceHi.chainHiSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk23_suf = ([ .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore ] ++ ([ .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]))))))))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk23_suf_s0, Bool.true_and]
  rw [show 23 + blockWidth [ .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore ] = 72 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk23_suf_s1, Bool.true_and]
  rw [show 72 + blockWidth [ .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 119 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk23_suf_s2, Bool.true_and]
  rw [show 119 + blockWidth [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 162 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk23_suf_s3, Bool.true_and]
  rw [show 162 + blockWidth [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 205 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk23_suf_s4, Bool.true_and]
  rw [show 205 + blockWidth [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 248 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk23_suf_s5, Bool.true_and]
  rw [show 248 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 291 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk23_suf_s6, Bool.true_and]
  rw [show 291 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 334 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk23_suf_s7, Bool.true_and]
  rw [show 334 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 377 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk23_suf_s8, Bool.true_and]
  rw [show 377 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 420 by rfl]
  exact checkCode_chainChunk23_suf_s9

theorem checkCode_chainChunk23 : checkCode deployedBytecode 3749 chainChunk23 = true := by
  have hsplit : chainChunk23 = chainChunk23_pre ++ ([.push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩] ++ chainChunk23_suf) := by rfl
  rw [hsplit, checkCode_append_split]
  rw [checkCode_chainChunk23_pre, Bool.true_and]
  rw [show 3749 + blockWidth chainChunk23_pre = 3750 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk23_cross, Bool.true_and]
  rw [show 3750 + blockWidth [.push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩] = 3783 by rfl]
  exact checkCode_chainChunk23_suf

end Bridge.Subroutines.ChainCheck2

#print axioms Bridge.Subroutines.ChainCheck2.blockWidth_append
#print axioms Bridge.Subroutines.ChainCheck2.blockWidth_take_le
#print axioms Bridge.Subroutines.ChainCheck2.decode_append_left_tight
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_append_split
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_append_left_tight
#print axioms Bridge.Subroutines.ChainCheck2.byteArray_extract_split
#print axioms Bridge.Subroutines.ChainCheck2.deployedBytecode_extract_chain_bridge
#print axioms Bridge.Subroutines.ChainCheck2.decode_chain_099d
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk17_s0
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk17_s1
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk17_s2
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk17_s3
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk17_s4
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk17_s5
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk17_s6
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk17_s7
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk17
#print axioms Bridge.Subroutines.ChainCheck2.decode_chain_0af8
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk18
#print axioms Bridge.Subroutines.ChainCheck2.decode_chain_0b20
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk19
#print axioms Bridge.Subroutines.ChainCheck2.decode_chain_0b47
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk20_s0
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk20_s1
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk20_s2
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk20_s3
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk20_s4
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk20_s5
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk20_s6
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk20_s7
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk20_s8
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk20
#print axioms Bridge.Subroutines.ChainCheck2.decode_chain_0ccd
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk21
#print axioms Bridge.Subroutines.ChainCheck2.decode_chain_0cf4
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22_s0
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22_s1
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22_s2
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22_s3
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22_s4
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22_s5
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22_s6
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22_s7
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22_s8
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22_s9
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk22
#print axioms Bridge.Subroutines.ChainCheck2.decode_chain_0ea4
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_pre
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_cross
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf_s0
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf_s1
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf_s2
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf_s3
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf_s4
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf_s5
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf_s6
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf_s7
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf_s8
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf_s9
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23_suf
#print axioms Bridge.Subroutines.ChainCheck2.checkCode_chainChunk23
