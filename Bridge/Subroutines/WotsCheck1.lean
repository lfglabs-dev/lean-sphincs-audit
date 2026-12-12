import Bridge.Artifact.WotsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.WotsCheck1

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

def wotsChunk0 : List SymOp :=
  [ .jumpdest, .push13 ⟨0x7000000000000000000000000⟩, .dup 4, .or, .push1 ⟨0x8⟩, .mstore, .push1 ⟨0x28⟩,
  .mstore, .swap 1, .push2 ⟨0x2281⟩, .swap 1, .push1 ⟨0x4⟩, .dup 4, .push1 ⟨0x3a⟩, .calldatacopy, .push1 ⟨0x3e⟩,
  .push0, .keccak256, .swap 1, .push13 ⟨0x1000000000000000000000000⟩, .dup 2, .or, .push1 ⟨0x68⟩, .mstore,
  .push1 ⟨0x8⟩, .mstore, .push2 ⟨0x27a⟩, .push2 ⟨0x154⟩, .push2 ⟨0xffff⟩, .push17 ⟨0x100010001000100010001000100010001⟩,
  .push18 ⟨0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f⟩, .dup 6, .push1 ⟨0x74⟩, .shr, .and, .push18 ⟨0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f⟩,
  .dup 7, .push1 ⟨0x70⟩, .shr, .and, .add, .push17 ⟨0xff00ff00ff00ff00ff00ff00ff00ff00ff⟩, .dup 1, .dup 3,
  .push1 ⟨0x8⟩, .shr, .and, .swap 2, .and, .add, .mul, .push1 ⟨0x80⟩, .shr, .and, .eq, .swap 4, .push0,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1aae⟩, .push1 ⟨0x4⟩, .dup 3, .add, .calldataload, .dup 5, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk0 : checkCode deployedBytecode 6642 wotsChunk0 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 6642 wotsChunk0
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 6642 - wotsPre.size = 2 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 2 wotsChunk0
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1aad :
    decode deployedBytecode ⟨0x1aad⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1aad⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1aad⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1aad⟩ : UInt256).toNat - wotsPre.size = 189 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 189 : UInt256).toNat = 189 := by
    change (BitVec.ofNat 256 189).toNat = 189
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 189 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 189).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 189).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 189 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 189) hlt hlt64 hbyte]
  decide

def wotsChunk1 : List SymOp :=
  [ .jumpdest, .push1 ⟨0x88⟩, .mstore, .push32 ⟨0x100000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1ae6⟩, .push1 ⟨0x16⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x4⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk1 : checkCode deployedBytecode 6830 wotsChunk1 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 6830 wotsChunk1
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 6830 - wotsPre.size = 190 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 190 wotsChunk1
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1ae5 :
    decode deployedBytecode ⟨0x1ae5⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1ae5⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1ae5⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1ae5⟩ : UInt256).toNat - wotsPre.size = 245 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 245 : UInt256).toNat = 245 := by
    change (BitVec.ofNat 256 245).toNat = 245
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 245 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 245).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 245).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 245 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 245) hlt hlt64 hbyte]
  decide

def wotsChunk2 : List SymOp :=
  [ .jumpdest, .push1 ⟨0x9a⟩, .mstore, .push32 ⟨0x200000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1b1e⟩, .push1 ⟨0x28⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x8⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk2 : checkCode deployedBytecode 6886 wotsChunk2 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 6886 wotsChunk2
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 6886 - wotsPre.size = 246 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 246 wotsChunk2
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1b1d :
    decode deployedBytecode ⟨0x1b1d⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1b1d⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1b1d⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1b1d⟩ : UInt256).toNat - wotsPre.size = 301 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 301 : UInt256).toNat = 301 := by
    change (BitVec.ofNat 256 301).toNat = 301
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 301 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 301).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 301).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 301 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 301) hlt hlt64 hbyte]
  decide

def wotsChunk3 : List SymOp :=
  [ .jumpdest, .push1 ⟨0xac⟩, .mstore, .push32 ⟨0x300000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1b56⟩, .push1 ⟨0x3a⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0xc⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk3 : checkCode deployedBytecode 6942 wotsChunk3 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 6942 wotsChunk3
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 6942 - wotsPre.size = 302 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 302 wotsChunk3
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1b55 :
    decode deployedBytecode ⟨0x1b55⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1b55⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1b55⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1b55⟩ : UInt256).toNat - wotsPre.size = 357 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 357 : UInt256).toNat = 357 := by
    change (BitVec.ofNat 256 357).toNat = 357
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 357 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 357).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 357).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 357 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 357) hlt hlt64 hbyte]
  decide

def wotsChunk4 : List SymOp :=
  [ .jumpdest, .push1 ⟨0xbe⟩, .mstore, .push32 ⟨0x400000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1b8e⟩, .push1 ⟨0x4c⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x10⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk4 : checkCode deployedBytecode 6998 wotsChunk4 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 6998 wotsChunk4
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 6998 - wotsPre.size = 358 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 358 wotsChunk4
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1b8d :
    decode deployedBytecode ⟨0x1b8d⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1b8d⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1b8d⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1b8d⟩ : UInt256).toNat - wotsPre.size = 413 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 413 : UInt256).toNat = 413 := by
    change (BitVec.ofNat 256 413).toNat = 413
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 413 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 413).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 413).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 413 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 413) hlt hlt64 hbyte]
  decide

def wotsChunk5 : List SymOp :=
  [ .jumpdest, .push1 ⟨0xd0⟩, .mstore, .push32 ⟨0x500000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1bc6⟩, .push1 ⟨0x5e⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x14⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk5 : checkCode deployedBytecode 7054 wotsChunk5 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7054 wotsChunk5
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7054 - wotsPre.size = 414 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 414 wotsChunk5
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1bc5 :
    decode deployedBytecode ⟨0x1bc5⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1bc5⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1bc5⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1bc5⟩ : UInt256).toNat - wotsPre.size = 469 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 469 : UInt256).toNat = 469 := by
    change (BitVec.ofNat 256 469).toNat = 469
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 469 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 469).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 469).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 469 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 469) hlt hlt64 hbyte]
  decide

def wotsChunk6 : List SymOp :=
  [ .jumpdest, .push1 ⟨0xe2⟩, .mstore, .push32 ⟨0x600000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1bfe⟩, .push1 ⟨0x70⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x18⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk6 : checkCode deployedBytecode 7110 wotsChunk6 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7110 wotsChunk6
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7110 - wotsPre.size = 470 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 470 wotsChunk6
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1bfd :
    decode deployedBytecode ⟨0x1bfd⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1bfd⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1bfd⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1bfd⟩ : UInt256).toNat - wotsPre.size = 525 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 525 : UInt256).toNat = 525 := by
    change (BitVec.ofNat 256 525).toNat = 525
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 525 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 525).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 525).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 525 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 525) hlt hlt64 hbyte]
  decide

def wotsChunk7 : List SymOp :=
  [ .jumpdest, .push1 ⟨0xf4⟩, .mstore, .push32 ⟨0x700000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1c36⟩, .push1 ⟨0x82⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x1c⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk7 : checkCode deployedBytecode 7166 wotsChunk7 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7166 wotsChunk7
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7166 - wotsPre.size = 526 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 526 wotsChunk7
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1c35 :
    decode deployedBytecode ⟨0x1c35⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1c35⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1c35⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1c35⟩ : UInt256).toNat - wotsPre.size = 581 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 581 : UInt256).toNat = 581 := by
    change (BitVec.ofNat 256 581).toNat = 581
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 581 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 581).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 581).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 581 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 581) hlt hlt64 hbyte]
  decide

def wotsChunk8 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x106⟩, .mstore, .push32 ⟨0x800000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1c6f⟩, .push1 ⟨0x94⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x20⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk8 : checkCode deployedBytecode 7222 wotsChunk8 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7222 wotsChunk8
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7222 - wotsPre.size = 582 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 582 wotsChunk8
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

theorem decode_wots_1c6e :
    decode deployedBytecode ⟨0x1c6e⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1c6e⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1c6e⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1c6e⟩ : UInt256).toNat - wotsPre.size = 638 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 638 : UInt256).toNat = 638 := by
    change (BitVec.ofNat 256 638).toNat = 638
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 638 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 638).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 638).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 638 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 638) hlt hlt64 hbyte]
  decide

def wotsChunk9 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x118⟩, .mstore, .push32 ⟨0x900000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1ca8⟩, .push1 ⟨0xa6⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x24⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk9 : checkCode deployedBytecode 7279 wotsChunk9 = true := by
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7279 wotsChunk9
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7279 - wotsPre.size = 639 := by decide
  rw [hpc]
  rw [checkCode_append_left wotsSliceLit wotsPost 639 wotsChunk9
        (by rw [WotsSlice.wotsSliceLit_size]; decide)
        (by rw [WotsSlice.wotsSliceLit_size]; decide)]
  decide

end Bridge.Subroutines.WotsCheck1

#print axioms Bridge.Subroutines.WotsCheck1.blockWidth_append
#print axioms Bridge.Subroutines.WotsCheck1.blockWidth_take_le
#print axioms Bridge.Subroutines.WotsCheck1.decode_append_left_tight
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_append_left_tight
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_wotsChunk0
#print axioms Bridge.Subroutines.WotsCheck1.decode_wots_1aad
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_wotsChunk1
#print axioms Bridge.Subroutines.WotsCheck1.decode_wots_1ae5
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_wotsChunk2
#print axioms Bridge.Subroutines.WotsCheck1.decode_wots_1b1d
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_wotsChunk3
#print axioms Bridge.Subroutines.WotsCheck1.decode_wots_1b55
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_wotsChunk4
#print axioms Bridge.Subroutines.WotsCheck1.decode_wots_1b8d
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_wotsChunk5
#print axioms Bridge.Subroutines.WotsCheck1.decode_wots_1bc5
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_wotsChunk6
#print axioms Bridge.Subroutines.WotsCheck1.decode_wots_1bfd
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_wotsChunk7
#print axioms Bridge.Subroutines.WotsCheck1.decode_wots_1c35
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_wotsChunk8
#print axioms Bridge.Subroutines.WotsCheck1.decode_wots_1c6e
#print axioms Bridge.Subroutines.WotsCheck1.checkCode_wotsChunk9
