import Bridge.Artifact.ForsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.ForsCheck

def forsChunk0 : List SymOp := [.jumpdest, .push1 ⟨0x12⟩, .push5 ⟨0xa00000000⟩, .swap 4, .dup 1, .calldataload, .push1 ⟨0x28⟩, .mstore, .dup 3, .dup 5, .or, .push1 ⟨0x8⟩, .mstore, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .and, .byte, .push1 ⟨0x3a⟩, .push0, .keccak256, .dup 2, .mstore, .dup 2, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .dup 2, .shr, .push5 ⟨0x100000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0]
def forsChunk1 : List SymOp := [.keccak256, .dup 2, .mstore, .push1 ⟨0x24⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x2⟩, .shr, .push5 ⟨0x200000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x36⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x3⟩, .shr, .push5 ⟨0x300000000⟩, .dup 2, .dup 10, .or, .or]
def forsChunk2 : List SymOp := [.push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x48⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x4⟩, .shr, .push5 ⟨0x400000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x5a⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x5⟩]
def forsChunk3 : List SymOp := [.shr, .push5 ⟨0x500000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x6c⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x6⟩, .shr, .push5 ⟨0x600000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x7e⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub]
def forsChunk4 : List SymOp := [.calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x7⟩, .shr, .push5 ⟨0x700000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x90⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x8⟩, .shr, .push5 ⟨0x800000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore]
def forsChunk5 : List SymOp := [.push1 ⟨0xa2⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .push1 ⟨0xb4⟩, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x9⟩, .shr, .push5 ⟨0x900000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .swap 2, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 4, .mstore, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .push1 ⟨0xa⟩, .shr, .or, .or, .push1 ⟨0x8⟩, .mstore, .push1 ⟨0x4c⟩, .push0, .keccak256, .swap 1]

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

theorem checkCode_forsChunk0 : checkCode deployedBytecode 170 forsChunk0 = true := by
  have hsplit := ForsSlice.deployedBytecode_fors_split
  rw [hsplit.1]
  rw [show forsPre ++ forsSliceLit ++ forsPost = forsPre ++ (forsSliceLit ++ forsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right forsPre (forsSliceLit ++ forsPost) 170 forsChunk0
        (by rw [forsPre_size]; omega) (by decide)]
  have hpc : 170 - forsPre.size = 10 := by decide
  rw [hpc]
  rw [checkCode_append_left forsSliceLit forsPost 10 forsChunk0
        (by rw [ForsSlice.forsSliceLit_size]; decide) (by rw [ForsSlice.forsSliceLit_size]; decide)]
  decide

theorem checkCode_forsChunk1 : checkCode deployedBytecode 301 forsChunk1 = true := by
  have hsplit := ForsSlice.deployedBytecode_fors_split
  rw [hsplit.1]
  rw [show forsPre ++ forsSliceLit ++ forsPost = forsPre ++ (forsSliceLit ++ forsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right forsPre (forsSliceLit ++ forsPost) 301 forsChunk1
        (by rw [forsPre_size]; omega) (by decide)]
  have hpc : 301 - forsPre.size = 141 := by decide
  rw [hpc]
  rw [checkCode_append_left forsSliceLit forsPost 141 forsChunk1
        (by rw [ForsSlice.forsSliceLit_size]; decide) (by rw [ForsSlice.forsSliceLit_size]; decide)]
  decide

theorem checkCode_forsChunk2 : checkCode deployedBytecode 433 forsChunk2 = true := by
  have hsplit := ForsSlice.deployedBytecode_fors_split
  rw [hsplit.1]
  rw [show forsPre ++ forsSliceLit ++ forsPost = forsPre ++ (forsSliceLit ++ forsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right forsPre (forsSliceLit ++ forsPost) 433 forsChunk2
        (by rw [forsPre_size]; omega) (by decide)]
  have hpc : 433 - forsPre.size = 273 := by decide
  rw [hpc]
  rw [checkCode_append_left forsSliceLit forsPost 273 forsChunk2
        (by rw [ForsSlice.forsSliceLit_size]; decide) (by rw [ForsSlice.forsSliceLit_size]; decide)]
  decide

theorem checkCode_forsChunk3 : checkCode deployedBytecode 562 forsChunk3 = true := by
  have hsplit := ForsSlice.deployedBytecode_fors_split
  rw [hsplit.1]
  rw [show forsPre ++ forsSliceLit ++ forsPost = forsPre ++ (forsSliceLit ++ forsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right forsPre (forsSliceLit ++ forsPost) 562 forsChunk3
        (by rw [forsPre_size]; omega) (by decide)]
  have hpc : 562 - forsPre.size = 402 := by decide
  rw [hpc]
  rw [checkCode_append_left forsSliceLit forsPost 402 forsChunk3
        (by rw [ForsSlice.forsSliceLit_size]; decide) (by rw [ForsSlice.forsSliceLit_size]; decide)]
  decide

theorem checkCode_forsChunk4 : checkCode deployedBytecode 662 forsChunk4 = true := by
  have hsplit := ForsSlice.deployedBytecode_fors_split
  rw [hsplit.1]
  rw [show forsPre ++ forsSliceLit ++ forsPost = forsPre ++ (forsSliceLit ++ forsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right forsPre (forsSliceLit ++ forsPost) 662 forsChunk4
        (by rw [forsPre_size]; omega) (by decide)]
  have hpc : 662 - forsPre.size = 502 := by decide
  rw [hpc]
  rw [checkCode_append_left forsSliceLit forsPost 502 forsChunk4
        (by rw [ForsSlice.forsSliceLit_size]; decide) (by rw [ForsSlice.forsSliceLit_size]; decide)]
  decide

theorem checkCode_forsChunk5 : checkCode deployedBytecode 794 forsChunk5 = true := by
  have hsz : forsSliceLit.size = 736 := ForsSlice.forsSliceLit_size
  have hlt64 : forsSliceLit.size < 2 ^ 64 := by omega
  have hfit5 : ∀ (i : Nat), i < forsChunk5.length →
      634 + blockWidth (forsChunk5.take (i + 1)) ≤ forsSliceLit.size := by
    intro i hi
    have hbw : blockWidth (forsChunk5.take (i + 1)) ≤ blockWidth forsChunk5 :=
      blockWidth_take_le forsChunk5 (i + 1)
    have hbwc : blockWidth forsChunk5 = 91 := by decide
    omega
  have hbyte5 : ∀ (i : Nat), i < forsChunk5.length →
      ∀ (byte : UInt8) (instr : Operation .EVM),
        forsSliceLit.get? (634 + blockWidth (forsChunk5.take i)) = some byte →
        parseInstr byte = some instr →
        argOnNBytesOfInstr instr = 0 ∨
          634 + blockWidth (forsChunk5.take i) + 1 + argOnNBytesOfInstr instr ≤ forsSliceLit.size := by
    intro i hi
    have hlen : forsChunk5.length = 43 := by decide
    rw [hlen] at hi
    by_cases hi25 : i ≤ 25
    · intro byte instr hget hparse
      refine Or.inr ?_
      have hp : 634 + blockWidth (forsChunk5.take i) ≤ 703 := by
        have h1 : blockWidth (forsChunk5.take i) ≤ blockWidth (forsChunk5.take 25) := by
          have h2 : forsChunk5.take i = (forsChunk5.take 25).take i := by
            rw [List.take_take]
            congr 1
            omega
          rw [h2]
          exact blockWidth_take_le (forsChunk5.take 25) i
        have h3 : blockWidth (forsChunk5.take 25) = 69 := by decide
        omega
      have hw := argOnNBytesOfInstr_le instr
      omega
    · have hi26 : 26 ≤ i := by omega
      interval_cases i
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 26) = 704 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 704 = some 0x83 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 27) = 705 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 705 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 28) = 706 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 706 = some 0x01 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 29) = 707 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 707 = some 0x90 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 30) = 708 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 708 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 31) = 710 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 710 = some 0x03 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 32) = 711 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 711 = some 0x37 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 33) = 712 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 712 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 34) = 714 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 714 = some 0x1c := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 35) = 715 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 715 = some 0x17 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 36) = 716 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 716 = some 0x17 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 37) = 717 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 717 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 38) = 719 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 719 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 39) = 720 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 720 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 40) = 722 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 722 = some 0x5f := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 41) = 723 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 723 = some 0x20 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 634 + blockWidth (forsChunk5.take 42) = 724 := by decide
        rw [hpos] at hget
        have hb : forsSliceLit.get? 724 = some 0x90 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
  have hsplit := ForsSlice.deployedBytecode_fors_split
  rw [hsplit.1]
  rw [show forsPre ++ forsSliceLit ++ forsPost = forsPre ++ (forsSliceLit ++ forsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right forsPre (forsSliceLit ++ forsPost) 794 forsChunk5
        (by rw [forsPre_size]; omega) (by decide)]
  have hpc : 794 - forsPre.size = 634 := by decide
  rw [hpc]
  rw [checkCode_append_left_tight forsSliceLit forsPost hlt64 634 forsChunk5 hfit5 hbyte5]
  decide

theorem decode_fors_final_jump : decode deployedBytecode ⟨0x0375⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : forsSliceLit.size = 736 := ForsSlice.forsSliceLit_size
  have hlt64 : forsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := ForsSlice.deployedBytecode_fors_split
  rw [hsplit.1]
  rw [show forsPre ++ forsSliceLit ++ forsPost = forsPre ++ (forsSliceLit ++ forsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x0375⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right forsPre (forsSliceLit ++ forsPost) ⟨0x0375⟩
        (by rw [forsPre_size]; decide) hsmall]
  have hpc : (⟨0x0375⟩ : UInt256).toNat - forsPre.size = 725 := by rw [forsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 725 : UInt256).toNat = 725 := by
    change (BitVec.ofNat 256 725).toNat = 725
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 725 : UInt256).toNat < forsSliceLit.size := by
    rw [hpos, ForsSlice.forsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      forsSliceLit.get? (UInt256.ofNat 725).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨ (UInt256.ofNat 725).toNat + 1 + argOnNBytesOfInstr instr ≤ forsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : forsSliceLit.get? 725 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight forsSliceLit forsPost (UInt256.ofNat 725) hlt hlt64 hbyte]
  decide

end Bridge.Subroutines.ForsCheck
