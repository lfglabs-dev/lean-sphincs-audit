import Bridge.Artifact.WotsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.WotsCheck4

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

theorem decode_wots_20f1 :
    decode deployedBytecode ⟨0x20f1⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x20f1⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x20f1⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x20f1⟩ : UInt256).toNat - wotsPre.size = 1793 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1793 : UInt256).toNat = 1793 := by
    change (BitVec.ofNat 256 1793).toNat = 1793
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1793 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1793).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1793).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1793 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1793) hlt hlt64 hbyte]
  decide

def wotsChunk29 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x280⟩, .mstore, .push32 ⟨0x1d00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x212c⟩, .push2 ⟨0x20e⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x74⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk29_h0 : checkCode wotsSliceLit 1794 (List.take 7 (wotsChunk29.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk29.drop 0) =
      [ .jumpdest, .push2 ⟨0x280⟩, .mstore, .push32 ⟨0x1d00000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x212c⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk29_h1 : checkCode wotsSliceLit 1838 (List.take 8 (wotsChunk29.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk29.drop 7) =
      [ .push2 ⟨0x20e⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x74⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk29 : checkCode deployedBytecode 8434 wotsChunk29 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8434 wotsChunk29
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8434 - wotsPre.size = 1794 := by decide
  rw [hpc]
  have hjoin : wotsChunk29 = List.take 7 wotsChunk29 ++ List.drop 7 wotsChunk29 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1794 (List.take 7 wotsChunk29 ++ List.drop 7 wotsChunk29)
      = checkCode wotsSliceLit 1794 (List.take 7 wotsChunk29 ++ List.drop 7 wotsChunk29) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1794
      (List.take 7 wotsChunk29 ++ List.drop 7 wotsChunk29) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk29 ++ List.drop 7 wotsChunk29) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1794 (List.take 7 wotsChunk29) (List.drop 7 wotsChunk29)]
  have h0 := checkCode_wotsChunk29_h0
  have h1 := checkCode_wotsChunk29_h1
  have htake : List.take 7 (wotsChunk29.drop 0) = List.take 7 wotsChunk29 := by decide
  rw [htake] at h0
  have hpc2 : 1794 + blockWidth (List.take 7 wotsChunk29) = 1838 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk29.drop 7) = List.drop 7 wotsChunk29 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_212b :
    decode deployedBytecode ⟨0x212b⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x212b⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x212b⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x212b⟩ : UInt256).toNat - wotsPre.size = 1851 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1851 : UInt256).toNat = 1851 := by
    change (BitVec.ofNat 256 1851).toNat = 1851
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1851 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1851).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1851).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1851 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1851) hlt hlt64 hbyte]
  decide

def wotsChunk30 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x292⟩, .mstore, .push32 ⟨0x1e00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x2166⟩, .push2 ⟨0x220⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x78⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk30_h0 : checkCode wotsSliceLit 1852 (List.take 7 (wotsChunk30.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk30.drop 0) =
      [ .jumpdest, .push2 ⟨0x292⟩, .mstore, .push32 ⟨0x1e00000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x2166⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk30_h1 : checkCode wotsSliceLit 1896 (List.take 8 (wotsChunk30.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk30.drop 7) =
      [ .push2 ⟨0x220⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x78⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk30 : checkCode deployedBytecode 8492 wotsChunk30 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8492 wotsChunk30
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8492 - wotsPre.size = 1852 := by decide
  rw [hpc]
  have hjoin : wotsChunk30 = List.take 7 wotsChunk30 ++ List.drop 7 wotsChunk30 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1852 (List.take 7 wotsChunk30 ++ List.drop 7 wotsChunk30)
      = checkCode wotsSliceLit 1852 (List.take 7 wotsChunk30 ++ List.drop 7 wotsChunk30) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1852
      (List.take 7 wotsChunk30 ++ List.drop 7 wotsChunk30) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk30 ++ List.drop 7 wotsChunk30) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1852 (List.take 7 wotsChunk30) (List.drop 7 wotsChunk30)]
  have h0 := checkCode_wotsChunk30_h0
  have h1 := checkCode_wotsChunk30_h1
  have htake : List.take 7 (wotsChunk30.drop 0) = List.take 7 wotsChunk30 := by decide
  rw [htake] at h0
  have hpc2 : 1852 + blockWidth (List.take 7 wotsChunk30) = 1896 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk30.drop 7) = List.drop 7 wotsChunk30 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_2165 :
    decode deployedBytecode ⟨0x2165⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x2165⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x2165⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x2165⟩ : UInt256).toNat - wotsPre.size = 1909 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1909 : UInt256).toNat = 1909 := by
    change (BitVec.ofNat 256 1909).toNat = 1909
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1909 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1909).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1909).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1909 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1909) hlt hlt64 hbyte]
  decide

def wotsChunk31 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x2a4⟩, .mstore, .push32 ⟨0x1f00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x21a0⟩, .push2 ⟨0x232⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x7c⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk31_h0 : checkCode wotsSliceLit 1910 (List.take 7 (wotsChunk31.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk31.drop 0) =
      [ .jumpdest, .push2 ⟨0x2a4⟩, .mstore, .push32 ⟨0x1f00000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x21a0⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk31_h1 : checkCode wotsSliceLit 1954 (List.take 8 (wotsChunk31.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk31.drop 7) =
      [ .push2 ⟨0x232⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x7c⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk31 : checkCode deployedBytecode 8550 wotsChunk31 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8550 wotsChunk31
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8550 - wotsPre.size = 1910 := by decide
  rw [hpc]
  have hjoin : wotsChunk31 = List.take 7 wotsChunk31 ++ List.drop 7 wotsChunk31 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1910 (List.take 7 wotsChunk31 ++ List.drop 7 wotsChunk31)
      = checkCode wotsSliceLit 1910 (List.take 7 wotsChunk31 ++ List.drop 7 wotsChunk31) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1910
      (List.take 7 wotsChunk31 ++ List.drop 7 wotsChunk31) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk31 ++ List.drop 7 wotsChunk31) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1910 (List.take 7 wotsChunk31) (List.drop 7 wotsChunk31)]
  have h0 := checkCode_wotsChunk31_h0
  have h1 := checkCode_wotsChunk31_h1
  have htake : List.take 7 (wotsChunk31.drop 0) = List.take 7 wotsChunk31 := by decide
  rw [htake] at h0
  have hpc2 : 1910 + blockWidth (List.take 7 wotsChunk31) = 1954 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk31.drop 7) = List.drop 7 wotsChunk31 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_219f :
    decode deployedBytecode ⟨0x219f⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x219f⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x219f⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x219f⟩ : UInt256).toNat - wotsPre.size = 1967 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1967 : UInt256).toNat = 1967 := by
    change (BitVec.ofNat 256 1967).toNat = 1967
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1967 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1967).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1967).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1967 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1967) hlt hlt64 hbyte]
  decide

def wotsChunk32 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x2b6⟩, .mstore, .push32 ⟨0x2000000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x21da⟩, .push2 ⟨0x244⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x80⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk32_h0 : checkCode wotsSliceLit 1968 (List.take 7 (wotsChunk32.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk32.drop 0) =
      [ .jumpdest, .push2 ⟨0x2b6⟩, .mstore, .push32 ⟨0x2000000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x21da⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk32_h1 : checkCode wotsSliceLit 2012 (List.take 8 (wotsChunk32.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk32.drop 7) =
      [ .push2 ⟨0x244⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x80⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk32 : checkCode deployedBytecode 8608 wotsChunk32 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8608 wotsChunk32
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8608 - wotsPre.size = 1968 := by decide
  rw [hpc]
  have hjoin : wotsChunk32 = List.take 7 wotsChunk32 ++ List.drop 7 wotsChunk32 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1968 (List.take 7 wotsChunk32 ++ List.drop 7 wotsChunk32)
      = checkCode wotsSliceLit 1968 (List.take 7 wotsChunk32 ++ List.drop 7 wotsChunk32) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1968
      (List.take 7 wotsChunk32 ++ List.drop 7 wotsChunk32) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk32 ++ List.drop 7 wotsChunk32) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1968 (List.take 7 wotsChunk32) (List.drop 7 wotsChunk32)]
  have h0 := checkCode_wotsChunk32_h0
  have h1 := checkCode_wotsChunk32_h1
  have htake : List.take 7 (wotsChunk32.drop 0) = List.take 7 wotsChunk32 := by decide
  rw [htake] at h0
  have hpc2 : 1968 + blockWidth (List.take 7 wotsChunk32) = 2012 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk32.drop 7) = List.drop 7 wotsChunk32 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_21d9 :
    decode deployedBytecode ⟨0x21d9⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x21d9⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x21d9⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x21d9⟩ : UInt256).toNat - wotsPre.size = 2025 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 2025 : UInt256).toNat = 2025 := by
    change (BitVec.ofNat 256 2025).toNat = 2025
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 2025 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 2025).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 2025).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 2025 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 2025) hlt hlt64 hbyte]
  decide

def wotsChunk33 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x2c8⟩, .mstore, .push32 ⟨0x2100000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x2214⟩, .push2 ⟨0x256⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x84⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk33_h0 : checkCode wotsSliceLit 2026 (List.take 7 (wotsChunk33.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk33.drop 0) =
      [ .jumpdest, .push2 ⟨0x2c8⟩, .mstore, .push32 ⟨0x2100000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x2214⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk33_h1 : checkCode wotsSliceLit 2070 (List.take 8 (wotsChunk33.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk33.drop 7) =
      [ .push2 ⟨0x256⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x84⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk33 : checkCode deployedBytecode 8666 wotsChunk33 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8666 wotsChunk33
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8666 - wotsPre.size = 2026 := by decide
  rw [hpc]
  have hjoin : wotsChunk33 = List.take 7 wotsChunk33 ++ List.drop 7 wotsChunk33 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 2026 (List.take 7 wotsChunk33 ++ List.drop 7 wotsChunk33)
      = checkCode wotsSliceLit 2026 (List.take 7 wotsChunk33 ++ List.drop 7 wotsChunk33) := by
    refine checkCode_append_left wotsSliceLit wotsPost 2026
      (List.take 7 wotsChunk33 ++ List.drop 7 wotsChunk33) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk33 ++ List.drop 7 wotsChunk33) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 2026 (List.take 7 wotsChunk33) (List.drop 7 wotsChunk33)]
  have h0 := checkCode_wotsChunk33_h0
  have h1 := checkCode_wotsChunk33_h1
  have htake : List.take 7 (wotsChunk33.drop 0) = List.take 7 wotsChunk33 := by decide
  rw [htake] at h0
  have hpc2 : 2026 + blockWidth (List.take 7 wotsChunk33) = 2070 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk33.drop 7) = List.drop 7 wotsChunk33 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_2213 :
    decode deployedBytecode ⟨0x2213⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x2213⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x2213⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x2213⟩ : UInt256).toNat - wotsPre.size = 2083 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 2083 : UInt256).toNat = 2083 := by
    change (BitVec.ofNat 256 2083).toNat = 2083
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 2083 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 2083).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 2083).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 2083 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 2083) hlt hlt64 hbyte]
  decide

def wotsChunk34 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x2da⟩, .mstore, .push32 ⟨0x2200000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x224e⟩, .push2 ⟨0x268⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x88⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk34_h0 : checkCode wotsSliceLit 2084 (List.take 7 (wotsChunk34.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk34.drop 0) =
      [ .jumpdest, .push2 ⟨0x2da⟩, .mstore, .push32 ⟨0x2200000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x224e⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk34_h1 : checkCode wotsSliceLit 2128 (List.take 8 (wotsChunk34.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk34.drop 7) =
      [ .push2 ⟨0x268⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x88⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk34 : checkCode deployedBytecode 8724 wotsChunk34 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8724 wotsChunk34
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8724 - wotsPre.size = 2084 := by decide
  rw [hpc]
  have hjoin : wotsChunk34 = List.take 7 wotsChunk34 ++ List.drop 7 wotsChunk34 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 2084 (List.take 7 wotsChunk34 ++ List.drop 7 wotsChunk34)
      = checkCode wotsSliceLit 2084 (List.take 7 wotsChunk34 ++ List.drop 7 wotsChunk34) := by
    refine checkCode_append_left wotsSliceLit wotsPost 2084
      (List.take 7 wotsChunk34 ++ List.drop 7 wotsChunk34) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk34 ++ List.drop 7 wotsChunk34) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 2084 (List.take 7 wotsChunk34) (List.drop 7 wotsChunk34)]
  have h0 := checkCode_wotsChunk34_h0
  have h1 := checkCode_wotsChunk34_h1
  have htake : List.take 7 (wotsChunk34.drop 0) = List.take 7 wotsChunk34 := by decide
  rw [htake] at h0
  have hpc2 : 2084 + blockWidth (List.take 7 wotsChunk34) = 2128 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk34.drop 7) = List.drop 7 wotsChunk34 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_224d :
    decode deployedBytecode ⟨0x224d⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x224d⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x224d⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x224d⟩ : UInt256).toNat - wotsPre.size = 2141 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 2141 : UInt256).toNat = 2141 := by
    change (BitVec.ofNat 256 2141).toNat = 2141
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 2141 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 2141).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 2141).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 2141 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 2141) hlt hlt64 hbyte]
  decide

def wotsChunk35 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x2ec⟩, .mstore, .push32 ⟨0x2300000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .add, .calldataload, .swap 1, .push1 ⟨0x8c⟩, .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk35_h0 : checkCode wotsSliceLit 2142 (List.take 6 (wotsChunk35.drop 0)) = true := by
  have hdrop : List.take 6 (wotsChunk35.drop 0) =
      [ .jumpdest, .push2 ⟨0x2ec⟩, .mstore, .push32 ⟨0x2300000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk35_h1 : checkCode wotsSliceLit 2183 (List.take 6 (wotsChunk35.drop 6)) = true := by
  have hdrop : List.take 6 (wotsChunk35.drop 6) =
      [ .add, .calldataload, .swap 1, .push1 ⟨0x8c⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk35 : checkCode deployedBytecode 8782 wotsChunk35 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8782 wotsChunk35
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8782 - wotsPre.size = 2142 := by decide
  rw [hpc]
  have hjoin : wotsChunk35 = List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 2142 (List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35)
      = checkCode wotsSliceLit 2142 (List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35) := by
    refine checkCode_append_left_tight wotsSliceLit wotsPost hlt64 2142
      (List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35) ?_ ?_
    · intro i hi
      have hbw : blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take (i + 1)) ≤ 50 := by
        have := blockWidth_take_le (List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35) (i + 1)
        have hb : blockWidth (List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35) = 50 := by decide
        omega
      rw [hsz]; omega
    · intro i hi byte instr hget hparse
      have hlen : (List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).length = 12 := by decide
      rw [hlen] at hi
      interval_cases i
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 0) = 2142 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2142 = some 0x5b := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 1) = 2143 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2143 = some 0x61 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 2) = 2146 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2146 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 3) = 2147 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2147 = some 0x7f := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 4) = 2180 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2180 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 5) = 2182 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2182 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 6) = 2183 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2183 = some 0x1 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 7) = 2184 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2184 = some 0x35 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 8) = 2185 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2185 = some 0x90 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 9) = 2186 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2186 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 10) = 2188 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2188 = some 0x1b := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · have hpos : 2142 + blockWidth ((List.take 6 wotsChunk35 ++ List.drop 6 wotsChunk35).take 11) = 2189 := by decide
        rw [hpos] at hget
        have hb : wotsSliceLit.get? 2189 = some 0x61 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 2142 (List.take 6 wotsChunk35) (List.drop 6 wotsChunk35)]
  have h0 := checkCode_wotsChunk35_h0
  have h1 := checkCode_wotsChunk35_h1
  have htake : List.take 6 (wotsChunk35.drop 0) = List.take 6 wotsChunk35 := by decide
  rw [htake] at h0
  have hpc2 : 2142 + blockWidth (List.take 6 wotsChunk35) = 2183 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 6 (wotsChunk35.drop 6) = List.drop 6 wotsChunk35 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_2280 :
    decode deployedBytecode ⟨0x2280⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x2280⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x2280⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x2280⟩ : UInt256).toNat - wotsPre.size = 2192 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 2192 : UInt256).toNat = 2192 := by
    change (BitVec.ofNat 256 2192).toNat = 2192
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 2192 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 2192).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 2192).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 2192 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 2192) hlt hlt64 hbyte]
  decide

def wotsChunk36 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x2fe⟩, .mstore, .push2 ⟨0x2b0⟩, .push1 ⟨0x60⟩, .keccak256, .swap 2 ]

theorem checkCode_wotsChunk36 : checkCode deployedBytecode 8833 wotsChunk36 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hfit : ∀ (i : Nat), i < wotsChunk36.length →
      2193 + blockWidth (wotsChunk36.take (i + 1)) ≤ wotsSliceLit.size := by
    intro i hi
    have hbw : blockWidth (wotsChunk36.take (i + 1)) ≤ blockWidth wotsChunk36 :=
      blockWidth_take_le wotsChunk36 (i + 1)
    have hbwc : blockWidth wotsChunk36 = 12 := by decide
    omega
  have hbyte : ∀ (i : Nat), i < wotsChunk36.length →
      ∀ (byte : UInt8) (instr : Operation .EVM),
        wotsSliceLit.get? (2193 + blockWidth (wotsChunk36.take i)) = some byte →
        parseInstr byte = some instr →
        argOnNBytesOfInstr instr = 0 ∨
          2193 + blockWidth (wotsChunk36.take i) + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro i hi
    have hlen : wotsChunk36.length = 7 := by decide
    rw [hlen] at hi
    interval_cases i
    · intro byte instr hget hparse
      have hpos : 2193 + blockWidth (wotsChunk36.take 0) = 2193 := by decide
      rw [hpos] at hget
      have hb : wotsSliceLit.get? 2193 = some 0x5b := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inl (by decide)
    · intro byte instr hget hparse
      have hpos : 2193 + blockWidth (wotsChunk36.take 1) = 2194 := by decide
      rw [hpos] at hget
      have hb : wotsSliceLit.get? 2194 = some 0x61 := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inr (by decide)
    · intro byte instr hget hparse
      have hpos : 2193 + blockWidth (wotsChunk36.take 2) = 2197 := by decide
      rw [hpos] at hget
      have hb : wotsSliceLit.get? 2197 = some 0x52 := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inl (by decide)
    · intro byte instr hget hparse
      have hpos : 2193 + blockWidth (wotsChunk36.take 3) = 2198 := by decide
      rw [hpos] at hget
      have hb : wotsSliceLit.get? 2198 = some 0x61 := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inr (by decide)
    · intro byte instr hget hparse
      have hpos : 2193 + blockWidth (wotsChunk36.take 4) = 2201 := by decide
      rw [hpos] at hget
      have hb : wotsSliceLit.get? 2201 = some 0x60 := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inr (by decide)
    · intro byte instr hget hparse
      have hpos : 2193 + blockWidth (wotsChunk36.take 5) = 2203 := by decide
      rw [hpos] at hget
      have hb : wotsSliceLit.get? 2203 = some 0x20 := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inl (by decide)
    · intro byte instr hget hparse
      have hpos : 2193 + blockWidth (wotsChunk36.take 6) = 2204 := by decide
      rw [hpos] at hget
      have hb : wotsSliceLit.get? 2204 = some 0x91 := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inl (by decide)
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8833 wotsChunk36
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8833 - wotsPre.size = 2193 := by decide
  rw [hpc]
  rw [checkCode_append_left_tight wotsSliceLit wotsPost hlt64 2193 wotsChunk36 hfit hbyte]
  decide

theorem decode_wots_228d :
    decode deployedBytecode ⟨0x228d⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x228d⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x228d⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x228d⟩ : UInt256).toNat - wotsPre.size = 2205 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 2205 : UInt256).toNat = 2205 := by
    change (BitVec.ofNat 256 2205).toNat = 2205
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 2205 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 2205).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 2205).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 2205 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 2205) hlt hlt64 hbyte]
  decide

end Bridge.Subroutines.WotsCheck4

#print axioms Bridge.Subroutines.WotsCheck4.blockWidth_append
#print axioms Bridge.Subroutines.WotsCheck4.blockWidth_take_le
#print axioms Bridge.Subroutines.WotsCheck4.decode_append_left_tight
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_append_left_tight
#print axioms Bridge.Subroutines.WotsCheck4.decode_wots_20f1
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk29
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk29_h0
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk29_h1
#print axioms Bridge.Subroutines.WotsCheck4.decode_wots_212b
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk30
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk30_h0
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk30_h1
#print axioms Bridge.Subroutines.WotsCheck4.decode_wots_2165
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk31
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk31_h0
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk31_h1
#print axioms Bridge.Subroutines.WotsCheck4.decode_wots_219f
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk32
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk32_h0
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk32_h1
#print axioms Bridge.Subroutines.WotsCheck4.decode_wots_21d9
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk33
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk33_h0
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk33_h1
#print axioms Bridge.Subroutines.WotsCheck4.decode_wots_2213
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk34
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk34_h0
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk34_h1
#print axioms Bridge.Subroutines.WotsCheck4.decode_wots_224d
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk35
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk35_h0
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk35_h1
#print axioms Bridge.Subroutines.WotsCheck4.decode_wots_2280
#print axioms Bridge.Subroutines.WotsCheck4.checkCode_wotsChunk36
#print axioms Bridge.Subroutines.WotsCheck4.decode_wots_228d
