import Bridge.Artifact.WotsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.WotsCheck2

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

theorem decode_wots_1ca7 :
    decode deployedBytecode ⟨0x1ca7⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1ca7⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1ca7⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1ca7⟩ : UInt256).toNat - wotsPre.size = 695 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 695 : UInt256).toNat = 695 := by
    change (BitVec.ofNat 256 695).toNat = 695
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 695 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 695).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 695).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 695 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 695) hlt hlt64 hbyte]
  decide

def wotsChunk10 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x12a⟩, .mstore, .push32 ⟨0xa00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1ce1⟩, .push1 ⟨0xb8⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x28⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk10 : checkCode deployedBytecode 7336 wotsChunk10 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7336 wotsChunk10
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7336 - wotsPre.size = 696 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 696 wotsChunk10
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1ce0 :
    decode deployedBytecode ⟨0x1ce0⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1ce0⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1ce0⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1ce0⟩ : UInt256).toNat - wotsPre.size = 752 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 752 : UInt256).toNat = 752 := by
    change (BitVec.ofNat 256 752).toNat = 752
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 752 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 752).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 752).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 752 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 752) hlt hlt64 hbyte]
  decide

def wotsChunk11 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x13c⟩, .mstore, .push32 ⟨0xb00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1d1a⟩, .push1 ⟨0xca⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x2c⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk11 : checkCode deployedBytecode 7393 wotsChunk11 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7393 wotsChunk11
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7393 - wotsPre.size = 753 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 753 wotsChunk11
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1d19 :
    decode deployedBytecode ⟨0x1d19⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1d19⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1d19⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1d19⟩ : UInt256).toNat - wotsPre.size = 809 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 809 : UInt256).toNat = 809 := by
    change (BitVec.ofNat 256 809).toNat = 809
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 809 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 809).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 809).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 809 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 809) hlt hlt64 hbyte]
  decide

def wotsChunk12 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x14e⟩, .mstore, .push32 ⟨0xc00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1d53⟩, .push1 ⟨0xdc⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x30⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk12 : checkCode deployedBytecode 7450 wotsChunk12 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7450 wotsChunk12
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7450 - wotsPre.size = 810 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 810 wotsChunk12
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1d52 :
    decode deployedBytecode ⟨0x1d52⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1d52⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1d52⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1d52⟩ : UInt256).toNat - wotsPre.size = 866 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 866 : UInt256).toNat = 866 := by
    change (BitVec.ofNat 256 866).toNat = 866
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 866 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 866).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 866).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 866 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 866) hlt hlt64 hbyte]
  decide

def wotsChunk13 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x160⟩, .mstore, .push32 ⟨0xd00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1d8c⟩, .push1 ⟨0xee⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x34⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk13 : checkCode deployedBytecode 7507 wotsChunk13 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7507 wotsChunk13
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7507 - wotsPre.size = 867 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 867 wotsChunk13
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1d8b :
    decode deployedBytecode ⟨0x1d8b⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1d8b⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1d8b⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1d8b⟩ : UInt256).toNat - wotsPre.size = 923 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 923 : UInt256).toNat = 923 := by
    change (BitVec.ofNat 256 923).toNat = 923
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 923 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 923).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 923).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 923 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 923) hlt hlt64 hbyte]
  decide

def wotsChunk14 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x172⟩, .mstore, .push32 ⟨0xe00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1dc6⟩, .push2 ⟨0x100⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x38⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk14 : checkCode deployedBytecode 7564 wotsChunk14 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7564 wotsChunk14
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7564 - wotsPre.size = 924 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 924 wotsChunk14
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1dc5 :
    decode deployedBytecode ⟨0x1dc5⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1dc5⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1dc5⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1dc5⟩ : UInt256).toNat - wotsPre.size = 981 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 981 : UInt256).toNat = 981 := by
    change (BitVec.ofNat 256 981).toNat = 981
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 981 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 981).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 981).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 981 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 981) hlt hlt64 hbyte]
  decide

def wotsChunk15 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x184⟩, .mstore, .push32 ⟨0xf00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1e00⟩, .push2 ⟨0x112⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x3c⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk15 : checkCode deployedBytecode 7622 wotsChunk15 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7622 wotsChunk15
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7622 - wotsPre.size = 982 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 982 wotsChunk15
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1dff :
    decode deployedBytecode ⟨0x1dff⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1dff⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1dff⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1dff⟩ : UInt256).toNat - wotsPre.size = 1039 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1039 : UInt256).toNat = 1039 := by
    change (BitVec.ofNat 256 1039).toNat = 1039
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1039 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1039).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1039).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1039 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1039) hlt hlt64 hbyte]
  decide

def wotsChunk16 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x196⟩, .mstore, .push32 ⟨0x1000000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1e3a⟩, .push2 ⟨0x124⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x40⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk16 : checkCode deployedBytecode 7680 wotsChunk16 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7680 wotsChunk16
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7680 - wotsPre.size = 1040 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 1040 wotsChunk16
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1e39 :
    decode deployedBytecode ⟨0x1e39⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1e39⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1e39⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1e39⟩ : UInt256).toNat - wotsPre.size = 1097 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1097 : UInt256).toNat = 1097 := by
    change (BitVec.ofNat 256 1097).toNat = 1097
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1097 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1097).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1097).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1097 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1097) hlt hlt64 hbyte]
  decide

def wotsChunk17 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x1a8⟩, .mstore, .push32 ⟨0x1100000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1e74⟩, .push2 ⟨0x136⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x44⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk17 : checkCode deployedBytecode 7738 wotsChunk17 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7738 wotsChunk17
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7738 - wotsPre.size = 1098 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 1098 wotsChunk17
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1e73 :
    decode deployedBytecode ⟨0x1e73⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1e73⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1e73⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1e73⟩ : UInt256).toNat - wotsPre.size = 1155 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1155 : UInt256).toNat = 1155 := by
    change (BitVec.ofNat 256 1155).toNat = 1155
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1155 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1155).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1155).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1155 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1155) hlt hlt64 hbyte]
  decide

def wotsChunk18 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x1ba⟩, .mstore, .push32 ⟨0x1200000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1eae⟩, .push2 ⟨0x148⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x48⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk18 : checkCode deployedBytecode 7796 wotsChunk18 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7796 wotsChunk18
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7796 - wotsPre.size = 1156 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 1156 wotsChunk18
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1ead :
    decode deployedBytecode ⟨0x1ead⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1ead⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1ead⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1ead⟩ : UInt256).toNat - wotsPre.size = 1213 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1213 : UInt256).toNat = 1213 := by
    change (BitVec.ofNat 256 1213).toNat = 1213
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1213 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1213).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1213).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1213 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1213) hlt hlt64 hbyte]
  decide

end Bridge.Subroutines.WotsCheck2

#print axioms Bridge.Subroutines.WotsCheck2.blockWidth_append
#print axioms Bridge.Subroutines.WotsCheck2.blockWidth_take_le
#print axioms Bridge.Subroutines.WotsCheck2.decode_append_left_tight
#print axioms Bridge.Subroutines.WotsCheck2.checkCode_append_left_tight
#print axioms Bridge.Subroutines.WotsCheck2.decode_wots_1ca7
#print axioms Bridge.Subroutines.WotsCheck2.checkCode_wotsChunk10
#print axioms Bridge.Subroutines.WotsCheck2.decode_wots_1ce0
#print axioms Bridge.Subroutines.WotsCheck2.checkCode_wotsChunk11
#print axioms Bridge.Subroutines.WotsCheck2.decode_wots_1d19
#print axioms Bridge.Subroutines.WotsCheck2.checkCode_wotsChunk12
#print axioms Bridge.Subroutines.WotsCheck2.decode_wots_1d52
#print axioms Bridge.Subroutines.WotsCheck2.checkCode_wotsChunk13
#print axioms Bridge.Subroutines.WotsCheck2.decode_wots_1d8b
#print axioms Bridge.Subroutines.WotsCheck2.checkCode_wotsChunk14
#print axioms Bridge.Subroutines.WotsCheck2.decode_wots_1dc5
#print axioms Bridge.Subroutines.WotsCheck2.checkCode_wotsChunk15
#print axioms Bridge.Subroutines.WotsCheck2.decode_wots_1dff
#print axioms Bridge.Subroutines.WotsCheck2.checkCode_wotsChunk16
#print axioms Bridge.Subroutines.WotsCheck2.decode_wots_1e39
#print axioms Bridge.Subroutines.WotsCheck2.checkCode_wotsChunk17
#print axioms Bridge.Subroutines.WotsCheck2.decode_wots_1e73
#print axioms Bridge.Subroutines.WotsCheck2.checkCode_wotsChunk18
#print axioms Bridge.Subroutines.WotsCheck2.decode_wots_1ead
