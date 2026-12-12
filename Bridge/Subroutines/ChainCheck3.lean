import Bridge.Artifact.ChainSliceLo
import Bridge.Artifact.ChainSliceHi
import Bridge.Artifact.WotsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.ChainCheck3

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

theorem decode_chain_1080 :
    decode deployedBytecode ⟨0x1080⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1080⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) ⟨0x1080⟩
        (by rw [chainHiPre_size]; decide) hsmall]
  have hpc : (⟨0x1080⟩ : UInt256).toNat - chainHiPre.size = 464 := by rw [chainHiPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 464 : UInt256).toNat = 464 := by
    change (BitVec.ofNat 256 464).toNat = 464
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 464 : UInt256).toNat < chainHiSliceLit.size := by
    rw [hpos, ChainSliceHi.chainHiSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainHiSliceLit.get? (UInt256.ofNat 464).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 464).toNat + 1 + argOnNBytesOfInstr instr ≤ chainHiSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainHiSliceLit.get? 464 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainHiSliceLit chainHiPost (UInt256.ofNat 464) hlt hlt64 hbyte]
  decide

def chainChunk24 : List SymOp :=
  [ .jumpdest, .push32 ⟨0x2000000000000000000000000000000000000000000000000000000000000000⟩, .dup 2, .lt,
  .push2 ⟨0x1507⟩ ]

theorem checkCode_chainChunk24 : checkCode deployedBytecode 4225 chainChunk24 = true := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) 4225 chainChunk24
        (by have := chainHiPre_size; omega) (by decide)]
  have hpc : 4225 - chainHiPre.size = 465 := by rw [chainHiPre_size]
  rw [hpc]
  rw [checkCode_append_left chainHiSliceLit chainHiPost 465 chainChunk24
        (by rw [ChainSliceHi.chainHiSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_10a8 :
    decode deployedBytecode ⟨0x10a8⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x10a8⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) ⟨0x10a8⟩
        (by rw [chainHiPre_size]; decide) hsmall]
  have hpc : (⟨0x10a8⟩ : UInt256).toNat - chainHiPre.size = 504 := by rw [chainHiPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 504 : UInt256).toNat = 504 := by
    change (BitVec.ofNat 256 504).toNat = 504
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 504 : UInt256).toNat < chainHiSliceLit.size := by
    rw [hpos, ChainSliceHi.chainHiSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainHiSliceLit.get? (UInt256.ofNat 504).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 504).toNat + 1 + argOnNBytesOfInstr instr ≤ chainHiSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainHiSliceLit.get? 504 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainHiSliceLit chainHiPost (UInt256.ofNat 504) hlt hlt64 hbyte]
  decide

def chainChunk25 : List SymOp :=
  [ .push32 ⟨0x3000000000000000000000000000000000000000000000000000000000000000⟩, .gt, .push2 ⟨0x12d5⟩ ]

theorem checkCode_chainChunk25 : checkCode deployedBytecode 4265 chainChunk25 = true := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) 4265 chainChunk25
        (by have := chainHiPre_size; omega) (by decide)]
  have hpc : 4265 - chainHiPre.size = 505 := by rw [chainHiPre_size]
  rw [hpc]
  rw [checkCode_append_left chainHiSliceLit chainHiPost 505 chainChunk25
        (by rw [ChainSliceHi.chainHiSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_10ce :
    decode deployedBytecode ⟨0x10ce⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x10ce⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) ⟨0x10ce⟩
        (by rw [chainHiPre_size]; decide) hsmall]
  have hpc : (⟨0x10ce⟩ : UInt256).toNat - chainHiPre.size = 542 := by rw [chainHiPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 542 : UInt256).toNat = 542 := by
    change (BitVec.ofNat 256 542).toNat = 542
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 542 : UInt256).toNat < chainHiSliceLit.size := by
    rw [hpos, ChainSliceHi.chainHiSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainHiSliceLit.get? (UInt256.ofNat 542).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 542).toNat + 1 + argOnNBytesOfInstr instr ≤ chainHiSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainHiSliceLit.get? 542 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainHiSliceLit chainHiPost (UInt256.ofNat 542) hlt hlt64 hbyte]
  decide

def chainChunk26 : List SymOp :=
  [ .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
  .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩,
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

theorem checkCode_chainChunk26_s0 : checkCode chainHiSliceLit 543 [ .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s1 : checkCode chainHiSliceLit 586 [ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s2 : checkCode chainHiSliceLit 629 [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s3 : checkCode chainHiSliceLit 672 [ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s4 : checkCode chainHiSliceLit 715 [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s5 : checkCode chainHiSliceLit 758 [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s6 : checkCode chainHiSliceLit 801 [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s7 : checkCode chainHiSliceLit 844 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s8 : checkCode chainHiSliceLit 887 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s9 : checkCode chainHiSliceLit 930 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s10 : checkCode chainHiSliceLit 973 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk26_s11 : checkCode chainHiSliceLit 1016 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk26 : checkCode deployedBytecode 4303 chainChunk26 = true := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) 4303 chainChunk26
        (by have := chainHiPre_size; omega) (by decide)]
  have hpc : 4303 - chainHiPre.size = 543 := by rw [chainHiPre_size]
  rw [hpc]
  rw [checkCode_append_left chainHiSliceLit chainHiPost 543 chainChunk26
        (by rw [ChainSliceHi.chainHiSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk26 = ([ .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]))))))))))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s0, Bool.true_and]
  rw [show 543 + blockWidth [ .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 586 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s1, Bool.true_and]
  rw [show 586 + blockWidth [ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 629 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s2, Bool.true_and]
  rw [show 629 + blockWidth [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 672 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s3, Bool.true_and]
  rw [show 672 + blockWidth [ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 715 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s4, Bool.true_and]
  rw [show 715 + blockWidth [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 758 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s5, Bool.true_and]
  rw [show 758 + blockWidth [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 801 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s6, Bool.true_and]
  rw [show 801 + blockWidth [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 844 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s7, Bool.true_and]
  rw [show 844 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 887 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s8, Bool.true_and]
  rw [show 887 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 930 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s9, Bool.true_and]
  rw [show 930 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 973 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk26_s10, Bool.true_and]
  rw [show 973 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1016 by rfl]
  exact checkCode_chainChunk26_s11

theorem decode_chain_12d4 :
    decode deployedBytecode ⟨0x12d4⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x12d4⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) ⟨0x12d4⟩
        (by rw [chainHiPre_size]; decide) hsmall]
  have hpc : (⟨0x12d4⟩ : UInt256).toNat - chainHiPre.size = 1060 := by rw [chainHiPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1060 : UInt256).toNat = 1060 := by
    change (BitVec.ofNat 256 1060).toNat = 1060
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1060 : UInt256).toNat < chainHiSliceLit.size := by
    rw [hpos, ChainSliceHi.chainHiSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainHiSliceLit.get? (UInt256.ofNat 1060).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1060).toNat + 1 + argOnNBytesOfInstr instr ≤ chainHiSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainHiSliceLit.get? 1060 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainHiSliceLit chainHiPost (UInt256.ofNat 1060) hlt hlt64 hbyte]
  decide

def chainChunk27 : List SymOp :=
  [ .jumpdest, .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
  .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩,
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

theorem checkCode_chainChunk27_s0 : checkCode chainHiSliceLit 1061 [ .jumpdest, .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s1 : checkCode chainHiSliceLit 1105 [ .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s2 : checkCode chainHiSliceLit 1148 [ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s3 : checkCode chainHiSliceLit 1191 [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s4 : checkCode chainHiSliceLit 1234 [ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s5 : checkCode chainHiSliceLit 1277 [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s6 : checkCode chainHiSliceLit 1320 [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s7 : checkCode chainHiSliceLit 1363 [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s8 : checkCode chainHiSliceLit 1406 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s9 : checkCode chainHiSliceLit 1449 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s10 : checkCode chainHiSliceLit 1492 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s11 : checkCode chainHiSliceLit 1535 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk27_s12 : checkCode chainHiSliceLit 1578 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk27 : checkCode deployedBytecode 4821 chainChunk27 = true := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) 4821 chainChunk27
        (by have := chainHiPre_size; omega) (by decide)]
  have hpc : 4821 - chainHiPre.size = 1061 := by rw [chainHiPre_size]
  rw [hpc]
  rw [checkCode_append_left chainHiSliceLit chainHiPost 1061 chainChunk27
        (by rw [ChainSliceHi.chainHiSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk27 = ([ .jumpdest, .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ])))))))))))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s0, Bool.true_and]
  rw [show 1061 + blockWidth [ .jumpdest, .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1105 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s1, Bool.true_and]
  rw [show 1105 + blockWidth [ .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1148 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s2, Bool.true_and]
  rw [show 1148 + blockWidth [ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1191 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s3, Bool.true_and]
  rw [show 1191 + blockWidth [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1234 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s4, Bool.true_and]
  rw [show 1234 + blockWidth [ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1277 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s5, Bool.true_and]
  rw [show 1277 + blockWidth [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1320 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s6, Bool.true_and]
  rw [show 1320 + blockWidth [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1363 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s7, Bool.true_and]
  rw [show 1363 + blockWidth [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1406 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s8, Bool.true_and]
  rw [show 1406 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1449 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s9, Bool.true_and]
  rw [show 1449 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1492 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s10, Bool.true_and]
  rw [show 1492 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1535 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk27_s11, Bool.true_and]
  rw [show 1535 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1578 by rfl]
  exact checkCode_chainChunk27_s12

theorem decode_chain_1506 :
    decode deployedBytecode ⟨0x1506⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1506⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) ⟨0x1506⟩
        (by rw [chainHiPre_size]; decide) hsmall]
  have hpc : (⟨0x1506⟩ : UInt256).toNat - chainHiPre.size = 1622 := by rw [chainHiPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1622 : UInt256).toNat = 1622 := by
    change (BitVec.ofNat 256 1622).toNat = 1622
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1622 : UInt256).toNat < chainHiSliceLit.size := by
    rw [hpos, ChainSliceHi.chainHiSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainHiSliceLit.get? (UInt256.ofNat 1622).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1622).toNat + 1 + argOnNBytesOfInstr instr ≤ chainHiSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainHiSliceLit.get? 1622 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainHiSliceLit chainHiPost (UInt256.ofNat 1622) hlt hlt64 hbyte]
  decide

def chainChunk28 : List SymOp :=
  [ .jumpdest, .push32 ⟨0x1000000000000000000000000000000000000000000000000000000000000000⟩, .gt, .push2 ⟨0x178a⟩ ]

theorem checkCode_chainChunk28 : checkCode deployedBytecode 5383 chainChunk28 = true := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) 5383 chainChunk28
        (by have := chainHiPre_size; omega) (by decide)]
  have hpc : 5383 - chainHiPre.size = 1623 := by rw [chainHiPre_size]
  rw [hpc]
  rw [checkCode_append_left chainHiSliceLit chainHiPost 1623 chainChunk28
        (by rw [ChainSliceHi.chainHiSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_152d :
    decode deployedBytecode ⟨0x152d⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x152d⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) ⟨0x152d⟩
        (by rw [chainHiPre_size]; decide) hsmall]
  have hpc : (⟨0x152d⟩ : UInt256).toNat - chainHiPre.size = 1661 := by rw [chainHiPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1661 : UInt256).toNat = 1661 := by
    change (BitVec.ofNat 256 1661).toNat = 1661
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1661 : UInt256).toNat < chainHiSliceLit.size := by
    rw [hpos, ChainSliceHi.chainHiSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainHiSliceLit.get? (UInt256.ofNat 1661).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1661).toNat + 1 + argOnNBytesOfInstr instr ≤ chainHiSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainHiSliceLit.get? 1661 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainHiSliceLit chainHiPost (UInt256.ofNat 1661) hlt hlt64 hbyte]
  decide

def chainChunk29 : List SymOp :=
  [ .push32 ⟨0x100000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
  .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩,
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

theorem checkCode_chainChunk29_s0 : checkCode chainHiSliceLit 1662 [ .push32 ⟨0x100000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s1 : checkCode chainHiSliceLit 1705 [ .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s2 : checkCode chainHiSliceLit 1748 [ .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s3 : checkCode chainHiSliceLit 1791 [ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s4 : checkCode chainHiSliceLit 1834 [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s5 : checkCode chainHiSliceLit 1877 [ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s6 : checkCode chainHiSliceLit 1920 [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s7 : checkCode chainHiSliceLit 1963 [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s8 : checkCode chainHiSliceLit 2006 [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s9 : checkCode chainHiSliceLit 2049 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s10 : checkCode chainHiSliceLit 2092 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s11 : checkCode chainHiSliceLit 2135 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s12 : checkCode chainHiSliceLit 2178 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk29_s13 : checkCode chainHiSliceLit 2221 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk29 : checkCode deployedBytecode 5422 chainChunk29 = true := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) 5422 chainChunk29
        (by have := chainHiPre_size; omega) (by decide)]
  have hpc : 5422 - chainHiPre.size = 1662 := by rw [chainHiPre_size]
  rw [hpc]
  rw [checkCode_append_left chainHiSliceLit chainHiPost 1662 chainChunk29
        (by rw [ChainSliceHi.chainHiSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk29 = ([ .push32 ⟨0x100000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]))))))))))))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s0, Bool.true_and]
  rw [show 1662 + blockWidth [ .push32 ⟨0x100000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1705 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s1, Bool.true_and]
  rw [show 1705 + blockWidth [ .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1748 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s2, Bool.true_and]
  rw [show 1748 + blockWidth [ .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1791 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s3, Bool.true_and]
  rw [show 1791 + blockWidth [ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1834 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s4, Bool.true_and]
  rw [show 1834 + blockWidth [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1877 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s5, Bool.true_and]
  rw [show 1877 + blockWidth [ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1920 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s6, Bool.true_and]
  rw [show 1920 + blockWidth [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1963 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s7, Bool.true_and]
  rw [show 1963 + blockWidth [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2006 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s8, Bool.true_and]
  rw [show 2006 + blockWidth [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2049 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s9, Bool.true_and]
  rw [show 2049 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2092 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s10, Bool.true_and]
  rw [show 2092 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2135 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s11, Bool.true_and]
  rw [show 2135 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2178 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk29_s12, Bool.true_and]
  rw [show 2178 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2221 by rfl]
  exact checkCode_chainChunk29_s13

end Bridge.Subroutines.ChainCheck3

#print axioms Bridge.Subroutines.ChainCheck3.blockWidth_append
#print axioms Bridge.Subroutines.ChainCheck3.blockWidth_take_le
#print axioms Bridge.Subroutines.ChainCheck3.decode_append_left_tight
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_append_split
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_append_left_tight
#print axioms Bridge.Subroutines.ChainCheck3.decode_chain_1080
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk24
#print axioms Bridge.Subroutines.ChainCheck3.decode_chain_10a8
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk25
#print axioms Bridge.Subroutines.ChainCheck3.decode_chain_10ce
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s0
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s1
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s2
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s3
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s4
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s5
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s6
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s7
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s8
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s9
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s10
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26_s11
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk26
#print axioms Bridge.Subroutines.ChainCheck3.decode_chain_12d4
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s0
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s1
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s2
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s3
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s4
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s5
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s6
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s7
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s8
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s9
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s10
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s11
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27_s12
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk27
#print axioms Bridge.Subroutines.ChainCheck3.decode_chain_1506
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk28
#print axioms Bridge.Subroutines.ChainCheck3.decode_chain_152d
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s0
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s1
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s2
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s3
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s4
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s5
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s6
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s7
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s8
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s9
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s10
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s11
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s12
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29_s13
#print axioms Bridge.Subroutines.ChainCheck3.checkCode_chainChunk29
