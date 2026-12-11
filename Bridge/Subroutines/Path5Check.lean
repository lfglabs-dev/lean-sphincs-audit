import Bridge.Artifact.Path5Slice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice
open Bridge.Artifact Bridge.Artifact.Path5Slice

set_option maxRecDepth 8000
set_option maxHeartbeats 800000

namespace Bridge.Subroutines.Path5Check

def bbPath5A : List SymOp :=
  [  .jumpdest, .dup 3, .push1 ⟨0x12⟩, .push5 ⟨0x500000000⟩,
  .swap 6, .swap 5, .dup 2, .swap 4,
  .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 8, .and,
  .byte, .swap 1, .dup 2, .mstore,
  .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2,
  .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .dup 2,
  .shr, .push5 ⟨0x100000000⟩, .dup 2, .dup 10,
  .or, .or, .push1 ⟨0x8⟩, .mstore,
  .and, .byte, .push1 ⟨0x4c⟩, .push0,
  .keccak256, .dup 2, .mstore, .dup 2,
  .dup 4, .add, .swap 1, .push1 ⟨0x62⟩,
  .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x2⟩, .shr,
  .push5 ⟨0x200000000⟩, .dup 2, .dup 10, .or,
  .or, .push1 ⟨0x8⟩, .mstore, .and,
  .byte, .push1 ⟨0x4c⟩, .push0, .keccak256,
  .dup 2, .mstore, .push1 ⟨0x24⟩, .dup 4]

def bbPath5B : List SymOp :=
  [  .add, .swap 1, .push1 ⟨0x62⟩, .sub,
  .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩,
  .dup 6, .push1 ⟨0x3⟩, .shr, .push5 ⟨0x300000000⟩,
  .dup 2, .dup 10, .or, .or,
  .push1 ⟨0x8⟩, .mstore, .and, .byte,
  .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2,
  .mstore, .push1 ⟨0x36⟩, .dup 4, .add,
  .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy,
  .push1 ⟨0x48⟩, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6,
  .push1 ⟨0x4⟩, .shr, .push5 ⟨0x400000000⟩, .dup 2,
  .dup 10, .or, .or, .push1 ⟨0x8⟩,
  .mstore, .and, .byte, .swap 2,
  .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 4,
  .mstore, .add, .swap 1, .push1 ⟨0x62⟩,
  .sub, .calldatacopy, .push1 ⟨0x5⟩, .shr,
  .or, .or, .push1 ⟨0x8⟩, .mstore,
  .push1 ⟨0x4c⟩, .push0, .keccak256, .swap 1]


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

theorem checkCode_append_split (code : ByteArray) (pc : Nat) (xs ys : List SymOp) :
    checkCode code pc (xs ++ ys) =
      (checkCode code pc xs && checkCode code (pc + blockWidth xs) ys) := by
  induction xs generalizing pc with
  | nil => simp [checkCode, blockWidth]
  | cons op rest ih =>
    simp only [List.cons_append, checkCode, blockWidth, Bool.and_assoc]
    rw [ih (pc + op.pcDelta)]
    ac_rfl

theorem checkCode_path5_slice {pc : Nat} {ops : List SymOp}
    (h : 8832 ≤ pc) (h2 : pc + blockWidth ops + 33 ≤ 8832 + 368) :
    checkCode deployedBytecode pc ops = checkCode path5SliceLit (pc - 8832) ops := by
  obtain ⟨happend, hpre⟩ := deployedBytecode_path5_split
  rw [happend]
  rw [show path5Pre ++ path5SliceLit ++ path5Post = path5Pre ++ (path5SliceLit ++ path5Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path5Pre (path5SliceLit ++ path5Post) pc ops
        (by rw [hpre]; omega) (by omega)]
  rw [hpre]
  rw [checkCode_append_left path5SliceLit path5Post (pc - 8832) ops
        (by rw [path5SliceLit_size]; omega)
        (by rw [path5SliceLit_size]; omega)]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8000 in
theorem checkCode_bbPath5A :
    checkCode deployedBytecode 0x228e bbPath5A = true := by
  rw [checkCode_path5_slice (ops := bbPath5A) (pc := 0x228e) (by decide) (by decide)]
  decide

theorem checkCode_bbPath5B :
    checkCode deployedBytecode 0x234d bbPath5B = true := by
  have hsz : path5SliceLit.size = 368 := path5SliceLit_size
  have hlt64 : path5SliceLit.size < 2 ^ 64 := by omega
  have hfit : ∀ i, i < bbPath5B.length →
      205 + blockWidth (bbPath5B.take (i + 1)) ≤ path5SliceLit.size := by
    intro i hi
    have hbw : blockWidth (bbPath5B.take (i + 1)) ≤ blockWidth bbPath5B :=
      blockWidth_take_le bbPath5B (i + 1)
    have hbwc : blockWidth bbPath5B = 158 := by decide
    omega
  have hbyte : ∀ i, i < bbPath5B.length →
      ∀ (byte : UInt8) (instr : Operation .EVM),
        path5SliceLit.get? (205 + blockWidth (bbPath5B.take i)) = some byte →
        parseInstr byte = some instr →
        argOnNBytesOfInstr instr = 0 ∨
          205 + blockWidth (bbPath5B.take i) + 1 + argOnNBytesOfInstr instr ≤ path5SliceLit.size := by
    intro i hi byte instr hget hparse
    have hlen : bbPath5B.length = 68 := by decide
    rw [hlen] at hi
    interval_cases i
    · have hp : 205 + blockWidth (bbPath5B.take 0) = 205 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 205 = some 0x01 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 1) = 206 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 206 = some 0x90 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 2) = 207 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 207 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 3) = 209 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 209 = some 0x03 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 4) = 210 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 210 = some 0x37 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 5) = 211 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 211 = some 0x81 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 6) = 212 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 212 = some 0x7f := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 7) = 245 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 245 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 8) = 247 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 247 = some 0x85 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 9) = 248 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 248 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 10) = 250 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 250 = some 0x1c := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 11) = 251 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 251 = some 0x64 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 12) = 257 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 257 = some 0x81 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 13) = 258 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 258 = some 0x89 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 14) = 259 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 259 = some 0x17 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 15) = 260 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 260 = some 0x17 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 16) = 261 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 261 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 17) = 263 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 263 = some 0x52 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 18) = 264 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 264 = some 0x16 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 19) = 265 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 265 = some 0x1a := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 20) = 266 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 266 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 21) = 268 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 268 = some 0x5f := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 22) = 269 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 269 = some 0x20 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 23) = 270 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 270 = some 0x81 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 24) = 271 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 271 = some 0x52 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 25) = 272 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 272 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 26) = 274 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 274 = some 0x83 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 27) = 275 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 275 = some 0x01 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 28) = 276 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 276 = some 0x90 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 29) = 277 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 277 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 30) = 279 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 279 = some 0x03 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 31) = 280 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 280 = some 0x37 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 32) = 281 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 281 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 33) = 283 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 283 = some 0x7f := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 34) = 316 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 316 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 35) = 318 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 318 = some 0x85 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 36) = 319 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 319 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 37) = 321 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 321 = some 0x1c := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 38) = 322 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 322 = some 0x64 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 39) = 328 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 328 = some 0x81 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 40) = 329 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 329 = some 0x89 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 41) = 330 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 330 = some 0x17 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 42) = 331 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 331 = some 0x17 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 43) = 332 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 332 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 44) = 334 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 334 = some 0x52 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 45) = 335 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 335 = some 0x16 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 46) = 336 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 336 = some 0x1a := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 47) = 337 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 337 = some 0x91 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 48) = 338 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 338 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 49) = 340 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 340 = some 0x5f := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 50) = 341 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 341 = some 0x20 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 51) = 342 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 342 = some 0x83 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 52) = 343 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 343 = some 0x52 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 53) = 344 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 344 = some 0x01 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 54) = 345 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 345 = some 0x90 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 55) = 346 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 346 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 56) = 348 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 348 = some 0x03 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 57) = 349 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 349 = some 0x37 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 58) = 350 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 350 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 59) = 352 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 352 = some 0x1c := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 60) = 353 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 353 = some 0x17 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 61) = 354 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 354 = some 0x17 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 62) = 355 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 355 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 63) = 357 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 357 = some 0x52 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 64) = 358 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 358 = some 0x60 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inr (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 65) = 360 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 360 = some 0x5f := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 66) = 361 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 361 = some 0x20 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
    · have hp : 205 + blockWidth (bbPath5B.take 67) = 362 := by decide
      rw [hp] at hget; have hb : path5SliceLit.get? 362 = some 0x90 := by decide
      rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
      injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
  obtain ⟨happend, hpre⟩ := deployedBytecode_path5_split
  rw [happend]
  rw [show path5Pre ++ path5SliceLit ++ path5Post = path5Pre ++ (path5SliceLit ++ path5Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path5Pre (path5SliceLit ++ path5Post) 9037 bbPath5B
        (by rw [hpre]; decide) (by decide)]
  rw [hpre]
  rw [checkCode_append_left_tight path5SliceLit path5Post hlt64 205 bbPath5B hfit hbyte]
  decide

theorem decode_path5_jump :
    decode deployedBytecode ⟨0x23eb⟩ = some (.JUMP, none) := by
  have hsz : path5SliceLit.size = 368 := path5SliceLit_size
  have hlt64 : path5SliceLit.size < 2 ^ 64 := by omega
  obtain ⟨happend, hpre⟩ := deployedBytecode_path5_split
  rw [happend]
  rw [show path5Pre ++ path5SliceLit ++ path5Post = path5Pre ++ (path5SliceLit ++ path5Post) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x23eb⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right path5Pre (path5SliceLit ++ path5Post) ⟨0x23eb⟩
        (by rw [hpre]; decide) hsmall]
  have hpc : (⟨0x23eb⟩ : UInt256).toNat - path5Pre.size = 363 := by rw [hpre]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 363 : UInt256).toNat = 363 := by
    change (BitVec.ofNat 256 363).toNat = 363
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 363).toNat < path5SliceLit.size := by rw [hpos, hsz]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      path5SliceLit.get? (UInt256.ofNat 363).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 363).toNat + 1 + argOnNBytesOfInstr instr ≤ path5SliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : path5SliceLit.get? 363 = some 0x56 := by decide
    rw [hb] at hget; injection hget with h1; rw [← h1] at hparse
    injection hparse with h2; rw [← h2]; exact Or.inl (by decide)
  rw [decode_append_left_tight path5SliceLit path5Post (UInt256.ofNat 363) hlt hlt64 hbyte]
  decide

end Bridge.Subroutines.Path5Check

