import Bridge.Artifact.ChainSliceLo
import Bridge.Artifact.ChainSliceHi
import Bridge.Artifact.WotsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.ChainCheck4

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

theorem decode_chain_1789 :
    decode deployedBytecode ⟨0x1789⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1789⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) ⟨0x1789⟩
        (by rw [chainHiPre_size]; decide) hsmall]
  have hpc : (⟨0x1789⟩ : UInt256).toNat - chainHiPre.size = 2265 := by rw [chainHiPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 2265 : UInt256).toNat = 2265 := by
    change (BitVec.ofNat 256 2265).toNat = 2265
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 2265 : UInt256).toNat < chainHiSliceLit.size := by
    rw [hpos, ChainSliceHi.chainHiSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainHiSliceLit.get? (UInt256.ofNat 2265).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 2265).toNat + 1 + argOnNBytesOfInstr instr ≤ chainHiSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainHiSliceLit.get? 2265 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainHiSliceLit chainHiPost (UInt256.ofNat 2265) hlt hlt64 hbyte]
  decide

def chainChunk30 : List SymOp :=
  [ .jumpdest, .push0, .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256,
  .push32 ⟨0x100000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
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

def chainChunk30_pre : List SymOp :=
  [ .jumpdest, .push0, .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256,
  .push32 ⟨0x100000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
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
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ]

def chainChunk30_suf : List SymOp :=
  [ .swap 1 ]

theorem checkCode_chainChunk30_pre_s0 : checkCode chainHiSliceLit 2266 [ .jumpdest, .push0, .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256,
    .push32 ⟨0x100000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s1 : checkCode chainHiSliceLit 2314 [ .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s2 : checkCode chainHiSliceLit 2363 [ .keccak256, .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s3 : checkCode chainHiSliceLit 2407 [ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s4 : checkCode chainHiSliceLit 2450 [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s5 : checkCode chainHiSliceLit 2493 [ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s6 : checkCode chainHiSliceLit 2536 [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s7 : checkCode chainHiSliceLit 2579 [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s8 : checkCode chainHiSliceLit 2622 [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s9 : checkCode chainHiSliceLit 2665 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s10 : checkCode chainHiSliceLit 2708 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s11 : checkCode chainHiSliceLit 2751 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s12 : checkCode chainHiSliceLit 2794 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre_s13 : checkCode chainHiSliceLit 2837 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk30_pre : checkCode deployedBytecode 6026 chainChunk30_pre = true := by
  have hsz : chainHiSliceLit.size = 2880 := ChainSliceHi.chainHiSliceLit_size
  have hlt64 : chainHiSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceHi.deployedBytecode_chainHi_split
  rw [hsplit.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost = chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) 6026 chainChunk30_pre
        (by have := chainHiPre_size; omega) (by decide)]
  have hpc : 6026 - chainHiPre.size = 2266 := by rw [chainHiPre_size]
  rw [hpc]
  have hfit : ∀ i, i < chainChunk30_pre.length → 2266 + blockWidth (chainChunk30_pre.take (i + 1)) ≤ chainHiSliceLit.size := by
    intro i hi
    have hbw := blockWidth_take_le chainChunk30_pre (i + 1)
    have hb : blockWidth chainChunk30_pre = 614 := by decide
    omega
  have hbyte : ∀ i, i < chainChunk30_pre.length → ∀ byte instr,
      chainHiSliceLit.get? (2266 + blockWidth (chainChunk30_pre.take i)) = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        2266 + blockWidth (chainChunk30_pre.take i) + 1 + argOnNBytesOfInstr instr ≤ chainHiSliceLit.size := by
    intro i hi byte instr hget hparse
    have hlen : chainChunk30_pre.length = 121 := by decide
    rw [hlen] at hi
    by_cases hlt_i : i < 114
    · have hle : blockWidth (chainChunk30_pre.take i) ≤ blockWidth (chainChunk30_pre.take 113) := by
        have : chainChunk30_pre.take i = (chainChunk30_pre.take 113).take i := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [this]; exact blockWidth_take_le _ i
      have hbwc : blockWidth (chainChunk30_pre.take 113) = 571 := by decide
      have hw := argOnNBytesOfInstr_le instr
      exact Or.inr (by omega)
    · have hge_i : 114 ≤ i := by omega
      interval_cases i
      · have hpos : 2266 + blockWidth (chainChunk30_pre.take 114) = 2870 := by decide
        rw [hpos] at hget
        have hb : chainHiSliceLit.get? 2870 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by rw [hsz]; decide)
      · have hpos : 2266 + blockWidth (chainChunk30_pre.take 115) = 2872 := by decide
        rw [hpos] at hget
        have hb : chainHiSliceLit.get? 2872 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2266 + blockWidth (chainChunk30_pre.take 116) = 2873 := by decide
        rw [hpos] at hget
        have hb : chainHiSliceLit.get? 2873 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by rw [hsz]; decide)
      · have hpos : 2266 + blockWidth (chainChunk30_pre.take 117) = 2875 := by decide
        rw [hpos] at hget
        have hb : chainHiSliceLit.get? 2875 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2266 + blockWidth (chainChunk30_pre.take 118) = 2876 := by decide
        rw [hpos] at hget
        have hb : chainHiSliceLit.get? 2876 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by rw [hsz]; decide)
      · have hpos : 2266 + blockWidth (chainChunk30_pre.take 119) = 2878 := by decide
        rw [hpos] at hget
        have hb : chainHiSliceLit.get? 2878 = some 0x5f := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2266 + blockWidth (chainChunk30_pre.take 120) = 2879 := by decide
        rw [hpos] at hget
        have hb : chainHiSliceLit.get? 2879 = some 0x20 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
  rw [checkCode_append_left_tight chainHiSliceLit chainHiPost hlt64 2266 chainChunk30_pre hfit hbyte]
  have hsplit_ops : chainChunk30_pre = ([ .jumpdest, .push0, .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256,
    .push32 ⟨0x100000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore ] ++ ([ .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0 ] ++ ([ .keccak256, .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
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
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ]))))))))))))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s0, Bool.true_and]
  rw [show 2266 + blockWidth [ .jumpdest, .push0, .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256,
    .push32 ⟨0x100000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore ] = 2314 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s1, Bool.true_and]
  rw [show 2314 + blockWidth [ .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0 ] = 2363 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s2, Bool.true_and]
  rw [show 2363 + blockWidth [ .keccak256, .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2407 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s3, Bool.true_and]
  rw [show 2407 + blockWidth [ .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2450 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s4, Bool.true_and]
  rw [show 2450 + blockWidth [ .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2493 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s5, Bool.true_and]
  rw [show 2493 + blockWidth [ .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2536 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s6, Bool.true_and]
  rw [show 2536 + blockWidth [ .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2579 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s7, Bool.true_and]
  rw [show 2579 + blockWidth [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2622 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s8, Bool.true_and]
  rw [show 2622 + blockWidth [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2665 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s9, Bool.true_and]
  rw [show 2665 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2708 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s10, Bool.true_and]
  rw [show 2708 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2751 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s11, Bool.true_and]
  rw [show 2751 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2794 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk30_pre_s12, Bool.true_and]
  rw [show 2794 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 2837 by rfl]
  exact checkCode_chainChunk30_pre_s13

theorem checkCode_chainChunk30_suf : checkCode deployedBytecode 6640 chainChunk30_suf = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 6640 chainChunk30_suf
        (by have := wotsPre_size; omega) (by decide)]
  have hpc : 6640 - wotsPre.size = 0 := by rw [wotsPre_size]
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 0 chainChunk30_suf
        (by rw [WotsSlice.wotsSliceLit_size]; decide) hlt64]
  decide

theorem checkCode_chainChunk30 : checkCode deployedBytecode 6026 chainChunk30 = true := by
  have hsplit : chainChunk30 = chainChunk30_pre ++ chainChunk30_suf := by rfl
  rw [hsplit, checkCode_append_split]
  rw [checkCode_chainChunk30_pre, Bool.true_and]
  rw [show 6026 + blockWidth chainChunk30_pre = 6640 by rfl]
  exact checkCode_chainChunk30_suf

theorem decode_chain_19f1 :
    decode deployedBytecode ⟨0x19f1⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x19f1⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x19f1⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x19f1⟩ : UInt256).toNat - wotsPre.size = 1 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1 : UInt256).toNat = 1 := by
    change (BitVec.ofNat 256 1).toNat = 1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1) hlt hlt64 hbyte]
  decide

end Bridge.Subroutines.ChainCheck4

#print axioms Bridge.Subroutines.ChainCheck4.blockWidth_append
#print axioms Bridge.Subroutines.ChainCheck4.blockWidth_take_le
#print axioms Bridge.Subroutines.ChainCheck4.decode_append_left_tight
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_append_split
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_append_left_tight
#print axioms Bridge.Subroutines.ChainCheck4.decode_chain_1789
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s0
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s1
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s2
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s3
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s4
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s5
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s6
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s7
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s8
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s9
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s10
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s11
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s12
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre_s13
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_pre
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30_suf
#print axioms Bridge.Subroutines.ChainCheck4.checkCode_chainChunk30
#print axioms Bridge.Subroutines.ChainCheck4.decode_chain_19f1
