import Bridge.Artifact.ChainSliceLo
import Bridge.Artifact.ChainSliceHi
import Bridge.Artifact.WotsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.ChainCheck1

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

def chainChunk0 : List SymOp :=
  [ .jumpdest, .push32 ⟨0xb000000000000000000000000000000000000000000000000000000000000000⟩, .dup 2, .lt,
  .push2 ⟨0x5f5⟩ ]

theorem checkCode_chainChunk0 : checkCode deployedBytecode 886 chainChunk0 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 886 chainChunk0
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 886 - chainLoPre.size = 6 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 6 chainChunk0
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_039d :
    decode deployedBytecode ⟨0x39d⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x39d⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x39d⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x39d⟩ : UInt256).toNat - chainLoPre.size = 45 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 45 : UInt256).toNat = 45 := by
    change (BitVec.ofNat 256 45).toNat = 45
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 45 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 45).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 45).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 45 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 45) hlt hlt64 hbyte]
  decide

def chainChunk1 : List SymOp :=
  [ .push32 ⟨0xe000000000000000000000000000000000000000000000000000000000000000⟩, .dup 2, .lt, .push2 ⟨0x41b⟩ ]

theorem checkCode_chainChunk1 : checkCode deployedBytecode 926 chainChunk1 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 926 chainChunk1
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 926 - chainLoPre.size = 46 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 46 chainChunk1
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_03c4 :
    decode deployedBytecode ⟨0x3c4⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x3c4⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x3c4⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x3c4⟩ : UInt256).toNat - chainLoPre.size = 84 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 84 : UInt256).toNat = 84 := by
    change (BitVec.ofNat 256 84).toNat = 84
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 84 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 84).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 84).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 84 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 84) hlt hlt64 hbyte]
  decide

def chainChunk2 : List SymOp :=
  [ .push32 ⟨0xf000000000000000000000000000000000000000000000000000000000000000⟩, .gt, .push2 ⟨0x3ed⟩ ]

theorem checkCode_chainChunk2 : checkCode deployedBytecode 965 chainChunk2 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 965 chainChunk2
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 965 - chainLoPre.size = 85 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 85 chainChunk2
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_03ea :
    decode deployedBytecode ⟨0x3ea⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x3ea⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x3ea⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x3ea⟩ : UInt256).toNat - chainLoPre.size = 122 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 122 : UInt256).toNat = 122 := by
    change (BitVec.ofNat 256 122).toNat = 122
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 122 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 122).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 122).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 122 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 122) hlt hlt64 hbyte]
  decide

def chainChunk3 : List SymOp :=
  [ .swap 1 ]

theorem checkCode_chainChunk3 : checkCode deployedBytecode 1003 chainChunk3 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1003 chainChunk3
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1003 - chainLoPre.size = 123 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 123 chainChunk3
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_03ec :
    decode deployedBytecode ⟨0x3ec⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x3ec⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x3ec⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x3ec⟩ : UInt256).toNat - chainLoPre.size = 124 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 124 : UInt256).toNat = 124 := by
    change (BitVec.ofNat 256 124).toNat = 124
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 124 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 124).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 124).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 124 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 124) hlt hlt64 hbyte]
  decide

def chainChunk4 : List SymOp :=
  [ .jumpdest, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
  .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk4 : checkCode deployedBytecode 1005 chainChunk4 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1005 chainChunk4
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1005 - chainLoPre.size = 125 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 125 chainChunk4
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_041a :
    decode deployedBytecode ⟨0x41a⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x41a⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x41a⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x41a⟩ : UInt256).toNat - chainLoPre.size = 170 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 170 : UInt256).toNat = 170 := by
    change (BitVec.ofNat 256 170).toNat = 170
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 170 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 170).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 170).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 170 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 170) hlt hlt64 hbyte]
  decide

def chainChunk5 : List SymOp :=
  [ .jumpdest, .push32 ⟨0xd000000000000000000000000000000000000000000000000000000000000000⟩, .dup 2, .lt,
  .push2 ⟨0x49c⟩ ]

theorem checkCode_chainChunk5 : checkCode deployedBytecode 1051 chainChunk5 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1051 chainChunk5
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1051 - chainLoPre.size = 171 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 171 chainChunk5
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_0442 :
    decode deployedBytecode ⟨0x442⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x442⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x442⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x442⟩ : UInt256).toNat - chainLoPre.size = 210 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 210 : UInt256).toNat = 210 := by
    change (BitVec.ofNat 256 210).toNat = 210
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 210 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 210).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 210).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 210 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 210) hlt hlt64 hbyte]
  decide

def chainChunk6 : List SymOp :=
  [ .pop, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
  .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk6_s0 : checkCode chainLoSliceLit 211 [ .pop, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk6_s1 : checkCode chainLoSliceLit 255 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk6 : checkCode deployedBytecode 1091 chainChunk6 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1091 chainChunk6
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1091 - chainLoPre.size = 211 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 211 chainChunk6
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk6 = ([ .pop, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk6_s0, Bool.true_and]
  rw [show 211 + blockWidth [ .pop, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 255 by rfl]
  exact checkCode_chainChunk6_s1

theorem decode_chain_049b :
    decode deployedBytecode ⟨0x49b⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x49b⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x49b⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x49b⟩ : UInt256).toNat - chainLoPre.size = 299 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 299 : UInt256).toNat = 299 := by
    change (BitVec.ofNat 256 299).toNat = 299
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 299 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 299).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 299).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 299 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 299) hlt hlt64 hbyte]
  decide

def chainChunk7 : List SymOp :=
  [ .jumpdest, .push32 ⟨0xc000000000000000000000000000000000000000000000000000000000000000⟩, .gt, .push2 ⟨0x546⟩ ]

theorem checkCode_chainChunk7 : checkCode deployedBytecode 1180 chainChunk7 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1180 chainChunk7
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1180 - chainLoPre.size = 300 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 300 chainChunk7
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_04c2 :
    decode deployedBytecode ⟨0x4c2⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x4c2⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x4c2⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x4c2⟩ : UInt256).toNat - chainLoPre.size = 338 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 338 : UInt256).toNat = 338 := by
    change (BitVec.ofNat 256 338).toNat = 338
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 338 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 338).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 338).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 338 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 338) hlt hlt64 hbyte]
  decide

def chainChunk8 : List SymOp :=
  [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
  .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk8_s0 : checkCode chainLoSliceLit 339 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk8_s1 : checkCode chainLoSliceLit 382 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk8_s2 : checkCode chainLoSliceLit 425 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk8 : checkCode deployedBytecode 1219 chainChunk8 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1219 chainChunk8
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1219 - chainLoPre.size = 339 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 339 chainChunk8
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk8 = ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ])) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk8_s0, Bool.true_and]
  rw [show 339 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 382 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk8_s1, Bool.true_and]
  rw [show 382 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 425 by rfl]
  exact checkCode_chainChunk8_s2

theorem decode_chain_0545 :
    decode deployedBytecode ⟨0x545⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x545⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x545⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x545⟩ : UInt256).toNat - chainLoPre.size = 469 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 469 : UInt256).toNat = 469 := by
    change (BitVec.ofNat 256 469).toNat = 469
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 469 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 469).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 469).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 469 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 469) hlt hlt64 hbyte]
  decide

def chainChunk9 : List SymOp :=
  [ .jumpdest, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
  .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk9_s0 : checkCode chainLoSliceLit 470 [ .jumpdest, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk9_s1 : checkCode chainLoSliceLit 514 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk9_s2 : checkCode chainLoSliceLit 557 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk9_s3 : checkCode chainLoSliceLit 600 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk9 : checkCode deployedBytecode 1350 chainChunk9 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1350 chainChunk9
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1350 - chainLoPre.size = 470 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 470 chainChunk9
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk9 = ([ .jumpdest, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk9_s0, Bool.true_and]
  rw [show 470 + blockWidth [ .jumpdest, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 514 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk9_s1, Bool.true_and]
  rw [show 514 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 557 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk9_s2, Bool.true_and]
  rw [show 557 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 600 by rfl]
  exact checkCode_chainChunk9_s3

theorem decode_chain_05f4 :
    decode deployedBytecode ⟨0x5f4⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x5f4⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x5f4⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x5f4⟩ : UInt256).toNat - chainLoPre.size = 644 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 644 : UInt256).toNat = 644 := by
    change (BitVec.ofNat 256 644).toNat = 644
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 644 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 644).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 644).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 644 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 644) hlt hlt64 hbyte]
  decide

def chainChunk10 : List SymOp :=
  [ .jumpdest, .push32 ⟨0x7000000000000000000000000000000000000000000000000000000000000000⟩, .dup 2, .lt,
  .push2 ⟨0xaf9⟩ ]

theorem checkCode_chainChunk10 : checkCode deployedBytecode 1525 chainChunk10 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1525 chainChunk10
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1525 - chainLoPre.size = 645 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 645 chainChunk10
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_061c :
    decode deployedBytecode ⟨0x61c⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x61c⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x61c⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x61c⟩ : UInt256).toNat - chainLoPre.size = 684 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 684 : UInt256).toNat = 684 := by
    change (BitVec.ofNat 256 684).toNat = 684
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 684 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 684).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 684).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 684 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 684) hlt hlt64 hbyte]
  decide

def chainChunk11 : List SymOp :=
  [ .push32 ⟨0x9000000000000000000000000000000000000000000000000000000000000000⟩, .dup 2, .lt, .push2 ⟨0x848⟩ ]

theorem checkCode_chainChunk11 : checkCode deployedBytecode 1565 chainChunk11 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1565 chainChunk11
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1565 - chainLoPre.size = 685 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 685 chainChunk11
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_0643 :
    decode deployedBytecode ⟨0x643⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x643⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x643⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x643⟩ : UInt256).toNat - chainLoPre.size = 723 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 723 : UInt256).toNat = 723 := by
    change (BitVec.ofNat 256 723).toNat = 723
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 723 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 723).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 723).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 723 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 723) hlt hlt64 hbyte]
  decide

def chainChunk12 : List SymOp :=
  [ .push32 ⟨0xa000000000000000000000000000000000000000000000000000000000000000⟩, .gt, .push2 ⟨0x743⟩ ]

theorem checkCode_chainChunk12 : checkCode deployedBytecode 1604 chainChunk12 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1604 chainChunk12
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1604 - chainLoPre.size = 724 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 724 chainChunk12
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_0669 :
    decode deployedBytecode ⟨0x669⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x669⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x669⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x669⟩ : UInt256).toNat - chainLoPre.size = 761 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 761 : UInt256).toNat = 761 := by
    change (BitVec.ofNat 256 761).toNat = 761
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 761 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 761).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 761).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 761 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 761) hlt hlt64 hbyte]
  decide

def chainChunk13 : List SymOp :=
  [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
  .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk13_s0 : checkCode chainLoSliceLit 762 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk13_s1 : checkCode chainLoSliceLit 805 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk13_s2 : checkCode chainLoSliceLit 848 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk13_s3 : checkCode chainLoSliceLit 891 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk13_s4 : checkCode chainLoSliceLit 934 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk13 : checkCode deployedBytecode 1642 chainChunk13 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1642 chainChunk13
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1642 - chainLoPre.size = 762 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 762 chainChunk13
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk13 = ([ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ])))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk13_s0, Bool.true_and]
  rw [show 762 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 805 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk13_s1, Bool.true_and]
  rw [show 805 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 848 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk13_s2, Bool.true_and]
  rw [show 848 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 891 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk13_s3, Bool.true_and]
  rw [show 891 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 934 by rfl]
  exact checkCode_chainChunk13_s4

theorem decode_chain_0742 :
    decode deployedBytecode ⟨0x742⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x742⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x742⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x742⟩ : UInt256).toNat - chainLoPre.size = 978 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 978 : UInt256).toNat = 978 := by
    change (BitVec.ofNat 256 978).toNat = 978
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 978 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 978).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 978).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 978 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 978) hlt hlt64 hbyte]
  decide

def chainChunk14 : List SymOp :=
  [ .jumpdest, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
  .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk14_s0 : checkCode chainLoSliceLit 979 [ .jumpdest, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk14_s1 : checkCode chainLoSliceLit 1023 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk14_s2 : checkCode chainLoSliceLit 1066 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk14_s3 : checkCode chainLoSliceLit 1109 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk14_s4 : checkCode chainLoSliceLit 1152 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk14_s5 : checkCode chainLoSliceLit 1195 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk14 : checkCode deployedBytecode 1859 chainChunk14 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 1859 chainChunk14
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 1859 - chainLoPre.size = 979 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 979 chainChunk14
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk14 = ([ .jumpdest, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]))))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk14_s0, Bool.true_and]
  rw [show 979 + blockWidth [ .jumpdest, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩,
    .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1023 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk14_s1, Bool.true_and]
  rw [show 1023 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1066 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk14_s2, Bool.true_and]
  rw [show 1066 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1109 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk14_s3, Bool.true_and]
  rw [show 1109 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1152 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk14_s4, Bool.true_and]
  rw [show 1152 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1195 by rfl]
  exact checkCode_chainChunk14_s5

theorem decode_chain_0847 :
    decode deployedBytecode ⟨0x847⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x847⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x847⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x847⟩ : UInt256).toNat - chainLoPre.size = 1239 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1239 : UInt256).toNat = 1239 := by
    change (BitVec.ofNat 256 1239).toNat = 1239
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1239 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 1239).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1239).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 1239 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 1239) hlt hlt64 hbyte]
  decide

def chainChunk15 : List SymOp :=
  [ .jumpdest, .push32 ⟨0x8000000000000000000000000000000000000000000000000000000000000000⟩, .gt, .push2 ⟨0x99e⟩ ]

theorem checkCode_chainChunk15 : checkCode deployedBytecode 2120 chainChunk15 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 2120 chainChunk15
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 2120 - chainLoPre.size = 1240 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 1240 chainChunk15
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  decide

theorem decode_chain_086e :
    decode deployedBytecode ⟨0x86e⟩ = some (.StackMemFlow .JUMPI, .none) := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x86e⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) ⟨0x86e⟩
        (by rw [chainLoPre_size]; decide) hsmall]
  have hpc : (⟨0x86e⟩ : UInt256).toNat - chainLoPre.size = 1278 := by rw [chainLoPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1278 : UInt256).toNat = 1278 := by
    change (BitVec.ofNat 256 1278).toNat = 1278
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1278 : UInt256).toNat < chainLoSliceLit.size := by
    rw [hpos, ChainSliceLo.chainLoSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      chainLoSliceLit.get? (UInt256.ofNat 1278).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1278).toNat + 1 + argOnNBytesOfInstr instr ≤ chainLoSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : chainLoSliceLit.get? 1278 = some 0x57 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight chainLoSliceLit chainLoPost (UInt256.ofNat 1278) hlt hlt64 hbyte]
  decide

def chainChunk16 : List SymOp :=
  [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
  .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x27⟩, .mstore, .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ]

theorem checkCode_chainChunk16_s0 : checkCode chainLoSliceLit 1279 [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk16_s1 : checkCode chainLoSliceLit 1322 [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk16_s2 : checkCode chainLoSliceLit 1365 [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk16_s3 : checkCode chainLoSliceLit 1408 [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk16_s4 : checkCode chainLoSliceLit 1451 [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk16_s5 : checkCode chainLoSliceLit 1494 [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = true := by
  decide

theorem checkCode_chainChunk16_s6 : checkCode chainLoSliceLit 1537 [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ] = true := by
  decide

theorem checkCode_chainChunk16 : checkCode deployedBytecode 2159 chainChunk16 = true := by
  have hsz : chainLoSliceLit.size = 2880 := ChainSliceLo.chainLoSliceLit_size
  have hlt64 : chainLoSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ChainSliceLo.deployedBytecode_chainLo_split
  rw [hsplit.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost = chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) 2159 chainChunk16
        (by have := chainLoPre_size; omega) (by decide)]
  have hpc : 2159 - chainLoPre.size = 1279 := by rw [chainLoPre_size]
  rw [hpc]
  rw [checkCode_append_left chainLoSliceLit chainLoPost 1279 chainChunk16
        (by rw [ChainSliceLo.chainLoSliceLit_size]; decide) hlt64]
  have hsplit_ops : chainChunk16 = ([ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ ([ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] ++ [ .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256, .swap 1 ])))))) := by rfl
  rw [hsplit_ops]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk16_s0, Bool.true_and]
  rw [show 1279 + blockWidth [ .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1322 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk16_s1, Bool.true_and]
  rw [show 1322 + blockWidth [ .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1365 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk16_s2, Bool.true_and]
  rw [show 1365 + blockWidth [ .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1408 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk16_s3, Bool.true_and]
  rw [show 1408 + blockWidth [ .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1451 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk16_s4, Bool.true_and]
  rw [show 1451 + blockWidth [ .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1494 by rfl]
  rw [checkCode_append_split]
  rw [checkCode_chainChunk16_s5, Bool.true_and]
  rw [show 1494 + blockWidth [ .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x27⟩, .mstore,
    .push1 ⟨0x28⟩, .mstore, .push1 ⟨0x3a⟩, .push0, .keccak256 ] = 1537 by rfl]
  exact checkCode_chainChunk16_s6

end Bridge.Subroutines.ChainCheck1

#print axioms Bridge.Subroutines.ChainCheck1.blockWidth_append
#print axioms Bridge.Subroutines.ChainCheck1.blockWidth_take_le
#print axioms Bridge.Subroutines.ChainCheck1.decode_append_left_tight
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_append_split
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_append_left_tight
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk0
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_039d
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk1
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_03c4
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk2
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_03ea
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk3
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_03ec
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk4
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_041a
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk5
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_0442
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk6_s0
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk6_s1
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk6
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_049b
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk7
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_04c2
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk8_s0
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk8_s1
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk8_s2
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk8
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_0545
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk9_s0
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk9_s1
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk9_s2
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk9_s3
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk9
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_05f4
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk10
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_061c
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk11
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_0643
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk12
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_0669
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk13_s0
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk13_s1
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk13_s2
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk13_s3
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk13_s4
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk13
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_0742
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk14_s0
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk14_s1
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk14_s2
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk14_s3
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk14_s4
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk14_s5
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk14
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_0847
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk15
#print axioms Bridge.Subroutines.ChainCheck1.decode_chain_086e
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk16_s0
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk16_s1
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk16_s2
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk16_s3
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk16_s4
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk16_s5
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk16_s6
#print axioms Bridge.Subroutines.ChainCheck1.checkCode_chainChunk16
