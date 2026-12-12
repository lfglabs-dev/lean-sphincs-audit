import Bridge.Artifact.WotsSlice
import Bridge.Subroutines.BytecodeSlice

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.WotsCheck3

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

def wotsChunk19 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x1cc⟩, .mstore, .push32 ⟨0x1300000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1ee8⟩, .push2 ⟨0x15a⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x4c⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk19_h0 : checkCode wotsSliceLit 1214 (List.take 7 (wotsChunk19.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk19.drop 0) =
      [ .jumpdest, .push2 ⟨0x1cc⟩, .mstore, .push32 ⟨0x1300000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1ee8⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk19_h1 : checkCode wotsSliceLit 1258 (List.take 8 (wotsChunk19.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk19.drop 7) =
      [ .push2 ⟨0x15a⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x4c⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk19 : checkCode deployedBytecode 7854 wotsChunk19 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7854 wotsChunk19
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7854 - wotsPre.size = 1214 := by decide
  rw [hpc]
  have hjoin : wotsChunk19 = List.take 7 wotsChunk19 ++ List.drop 7 wotsChunk19 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1214 (List.take 7 wotsChunk19 ++ List.drop 7 wotsChunk19)
      = checkCode wotsSliceLit 1214 (List.take 7 wotsChunk19 ++ List.drop 7 wotsChunk19) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1214
      (List.take 7 wotsChunk19 ++ List.drop 7 wotsChunk19) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk19 ++ List.drop 7 wotsChunk19) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1214 (List.take 7 wotsChunk19) (List.drop 7 wotsChunk19)]
  have h0 := checkCode_wotsChunk19_h0
  have h1 := checkCode_wotsChunk19_h1
  have htake : List.take 7 (wotsChunk19.drop 0) = List.take 7 wotsChunk19 := by decide
  rw [htake] at h0
  have hpc2 : 1214 + blockWidth (List.take 7 wotsChunk19) = 1258 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk19.drop 7) = List.drop 7 wotsChunk19 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_1ee7 :
    decode deployedBytecode ⟨0x1ee7⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1ee7⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1ee7⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1ee7⟩ : UInt256).toNat - wotsPre.size = 1271 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1271 : UInt256).toNat = 1271 := by
    change (BitVec.ofNat 256 1271).toNat = 1271
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1271 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1271).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1271).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1271 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1271) hlt hlt64 hbyte]
  decide

def wotsChunk20 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x1de⟩, .mstore, .push32 ⟨0x1400000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1f22⟩, .push2 ⟨0x16c⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x50⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk20_h0 : checkCode wotsSliceLit 1272 (List.take 7 (wotsChunk20.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk20.drop 0) =
      [ .jumpdest, .push2 ⟨0x1de⟩, .mstore, .push32 ⟨0x1400000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1f22⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk20_h1 : checkCode wotsSliceLit 1316 (List.take 8 (wotsChunk20.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk20.drop 7) =
      [ .push2 ⟨0x16c⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x50⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk20 : checkCode deployedBytecode 7912 wotsChunk20 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7912 wotsChunk20
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7912 - wotsPre.size = 1272 := by decide
  rw [hpc]
  have hjoin : wotsChunk20 = List.take 7 wotsChunk20 ++ List.drop 7 wotsChunk20 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1272 (List.take 7 wotsChunk20 ++ List.drop 7 wotsChunk20)
      = checkCode wotsSliceLit 1272 (List.take 7 wotsChunk20 ++ List.drop 7 wotsChunk20) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1272
      (List.take 7 wotsChunk20 ++ List.drop 7 wotsChunk20) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk20 ++ List.drop 7 wotsChunk20) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1272 (List.take 7 wotsChunk20) (List.drop 7 wotsChunk20)]
  have h0 := checkCode_wotsChunk20_h0
  have h1 := checkCode_wotsChunk20_h1
  have htake : List.take 7 (wotsChunk20.drop 0) = List.take 7 wotsChunk20 := by decide
  rw [htake] at h0
  have hpc2 : 1272 + blockWidth (List.take 7 wotsChunk20) = 1316 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk20.drop 7) = List.drop 7 wotsChunk20 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_1f21 :
    decode deployedBytecode ⟨0x1f21⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1f21⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1f21⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1f21⟩ : UInt256).toNat - wotsPre.size = 1329 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1329 : UInt256).toNat = 1329 := by
    change (BitVec.ofNat 256 1329).toNat = 1329
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1329 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1329).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1329).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1329 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1329) hlt hlt64 hbyte]
  decide

def wotsChunk21 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x1f0⟩, .mstore, .push32 ⟨0x1500000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1f5c⟩, .push2 ⟨0x17e⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x54⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk21_h0 : checkCode wotsSliceLit 1330 (List.take 7 (wotsChunk21.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk21.drop 0) =
      [ .jumpdest, .push2 ⟨0x1f0⟩, .mstore, .push32 ⟨0x1500000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1f5c⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk21_h1 : checkCode wotsSliceLit 1374 (List.take 8 (wotsChunk21.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk21.drop 7) =
      [ .push2 ⟨0x17e⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x54⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk21 : checkCode deployedBytecode 7970 wotsChunk21 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 7970 wotsChunk21
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 7970 - wotsPre.size = 1330 := by decide
  rw [hpc]
  have hjoin : wotsChunk21 = List.take 7 wotsChunk21 ++ List.drop 7 wotsChunk21 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1330 (List.take 7 wotsChunk21 ++ List.drop 7 wotsChunk21)
      = checkCode wotsSliceLit 1330 (List.take 7 wotsChunk21 ++ List.drop 7 wotsChunk21) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1330
      (List.take 7 wotsChunk21 ++ List.drop 7 wotsChunk21) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk21 ++ List.drop 7 wotsChunk21) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1330 (List.take 7 wotsChunk21) (List.drop 7 wotsChunk21)]
  have h0 := checkCode_wotsChunk21_h0
  have h1 := checkCode_wotsChunk21_h1
  have htake : List.take 7 (wotsChunk21.drop 0) = List.take 7 wotsChunk21 := by decide
  rw [htake] at h0
  have hpc2 : 1330 + blockWidth (List.take 7 wotsChunk21) = 1374 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk21.drop 7) = List.drop 7 wotsChunk21 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_1f5b :
    decode deployedBytecode ⟨0x1f5b⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1f5b⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1f5b⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1f5b⟩ : UInt256).toNat - wotsPre.size = 1387 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1387 : UInt256).toNat = 1387 := by
    change (BitVec.ofNat 256 1387).toNat = 1387
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1387 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1387).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1387).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1387 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1387) hlt hlt64 hbyte]
  decide

def wotsChunk22 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x202⟩, .mstore, .push32 ⟨0x1600000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1f96⟩, .push2 ⟨0x190⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x58⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk22_h0 : checkCode wotsSliceLit 1388 (List.take 7 (wotsChunk22.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk22.drop 0) =
      [ .jumpdest, .push2 ⟨0x202⟩, .mstore, .push32 ⟨0x1600000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1f96⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk22_h1 : checkCode wotsSliceLit 1432 (List.take 8 (wotsChunk22.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk22.drop 7) =
      [ .push2 ⟨0x190⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x58⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk22 : checkCode deployedBytecode 8028 wotsChunk22 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8028 wotsChunk22
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8028 - wotsPre.size = 1388 := by decide
  rw [hpc]
  have hjoin : wotsChunk22 = List.take 7 wotsChunk22 ++ List.drop 7 wotsChunk22 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1388 (List.take 7 wotsChunk22 ++ List.drop 7 wotsChunk22)
      = checkCode wotsSliceLit 1388 (List.take 7 wotsChunk22 ++ List.drop 7 wotsChunk22) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1388
      (List.take 7 wotsChunk22 ++ List.drop 7 wotsChunk22) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk22 ++ List.drop 7 wotsChunk22) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1388 (List.take 7 wotsChunk22) (List.drop 7 wotsChunk22)]
  have h0 := checkCode_wotsChunk22_h0
  have h1 := checkCode_wotsChunk22_h1
  have htake : List.take 7 (wotsChunk22.drop 0) = List.take 7 wotsChunk22 := by decide
  rw [htake] at h0
  have hpc2 : 1388 + blockWidth (List.take 7 wotsChunk22) = 1432 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk22.drop 7) = List.drop 7 wotsChunk22 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_1f95 :
    decode deployedBytecode ⟨0x1f95⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1f95⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1f95⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1f95⟩ : UInt256).toNat - wotsPre.size = 1445 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1445 : UInt256).toNat = 1445 := by
    change (BitVec.ofNat 256 1445).toNat = 1445
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1445 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1445).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1445).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1445 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1445) hlt hlt64 hbyte]
  decide

def wotsChunk23 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x214⟩, .mstore, .push32 ⟨0x1700000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1fd0⟩, .push2 ⟨0x1a2⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x5c⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk23_h0 : checkCode wotsSliceLit 1446 (List.take 7 (wotsChunk23.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk23.drop 0) =
      [ .jumpdest, .push2 ⟨0x214⟩, .mstore, .push32 ⟨0x1700000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x1fd0⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk23_h1 : checkCode wotsSliceLit 1490 (List.take 8 (wotsChunk23.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk23.drop 7) =
      [ .push2 ⟨0x1a2⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x5c⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk23 : checkCode deployedBytecode 8086 wotsChunk23 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8086 wotsChunk23
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8086 - wotsPre.size = 1446 := by decide
  rw [hpc]
  have hjoin : wotsChunk23 = List.take 7 wotsChunk23 ++ List.drop 7 wotsChunk23 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1446 (List.take 7 wotsChunk23 ++ List.drop 7 wotsChunk23)
      = checkCode wotsSliceLit 1446 (List.take 7 wotsChunk23 ++ List.drop 7 wotsChunk23) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1446
      (List.take 7 wotsChunk23 ++ List.drop 7 wotsChunk23) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk23 ++ List.drop 7 wotsChunk23) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1446 (List.take 7 wotsChunk23) (List.drop 7 wotsChunk23)]
  have h0 := checkCode_wotsChunk23_h0
  have h1 := checkCode_wotsChunk23_h1
  have htake : List.take 7 (wotsChunk23.drop 0) = List.take 7 wotsChunk23 := by decide
  rw [htake] at h0
  have hpc2 : 1446 + blockWidth (List.take 7 wotsChunk23) = 1490 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk23.drop 7) = List.drop 7 wotsChunk23 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_1fcf :
    decode deployedBytecode ⟨0x1fcf⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x1fcf⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x1fcf⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x1fcf⟩ : UInt256).toNat - wotsPre.size = 1503 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1503 : UInt256).toNat = 1503 := by
    change (BitVec.ofNat 256 1503).toNat = 1503
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1503 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1503).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1503).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1503 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1503) hlt hlt64 hbyte]
  decide

def wotsChunk24 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x226⟩, .mstore, .push32 ⟨0x1800000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x200a⟩, .push2 ⟨0x1b4⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x60⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk24_h0 : checkCode wotsSliceLit 1504 (List.take 7 (wotsChunk24.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk24.drop 0) =
      [ .jumpdest, .push2 ⟨0x226⟩, .mstore, .push32 ⟨0x1800000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x200a⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk24_h1 : checkCode wotsSliceLit 1548 (List.take 8 (wotsChunk24.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk24.drop 7) =
      [ .push2 ⟨0x1b4⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x60⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk24 : checkCode deployedBytecode 8144 wotsChunk24 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8144 wotsChunk24
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8144 - wotsPre.size = 1504 := by decide
  rw [hpc]
  have hjoin : wotsChunk24 = List.take 7 wotsChunk24 ++ List.drop 7 wotsChunk24 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1504 (List.take 7 wotsChunk24 ++ List.drop 7 wotsChunk24)
      = checkCode wotsSliceLit 1504 (List.take 7 wotsChunk24 ++ List.drop 7 wotsChunk24) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1504
      (List.take 7 wotsChunk24 ++ List.drop 7 wotsChunk24) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk24 ++ List.drop 7 wotsChunk24) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1504 (List.take 7 wotsChunk24) (List.drop 7 wotsChunk24)]
  have h0 := checkCode_wotsChunk24_h0
  have h1 := checkCode_wotsChunk24_h1
  have htake : List.take 7 (wotsChunk24.drop 0) = List.take 7 wotsChunk24 := by decide
  rw [htake] at h0
  have hpc2 : 1504 + blockWidth (List.take 7 wotsChunk24) = 1548 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk24.drop 7) = List.drop 7 wotsChunk24 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_2009 :
    decode deployedBytecode ⟨0x2009⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x2009⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x2009⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x2009⟩ : UInt256).toNat - wotsPre.size = 1561 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1561 : UInt256).toNat = 1561 := by
    change (BitVec.ofNat 256 1561).toNat = 1561
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1561 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1561).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1561).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1561 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1561) hlt hlt64 hbyte]
  decide

def wotsChunk25 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x238⟩, .mstore, .push32 ⟨0x1900000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x2044⟩, .push2 ⟨0x1c6⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x64⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk25_h0 : checkCode wotsSliceLit 1562 (List.take 7 (wotsChunk25.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk25.drop 0) =
      [ .jumpdest, .push2 ⟨0x238⟩, .mstore, .push32 ⟨0x1900000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x2044⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk25_h1 : checkCode wotsSliceLit 1606 (List.take 8 (wotsChunk25.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk25.drop 7) =
      [ .push2 ⟨0x1c6⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x64⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk25 : checkCode deployedBytecode 8202 wotsChunk25 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8202 wotsChunk25
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8202 - wotsPre.size = 1562 := by decide
  rw [hpc]
  have hjoin : wotsChunk25 = List.take 7 wotsChunk25 ++ List.drop 7 wotsChunk25 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1562 (List.take 7 wotsChunk25 ++ List.drop 7 wotsChunk25)
      = checkCode wotsSliceLit 1562 (List.take 7 wotsChunk25 ++ List.drop 7 wotsChunk25) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1562
      (List.take 7 wotsChunk25 ++ List.drop 7 wotsChunk25) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk25 ++ List.drop 7 wotsChunk25) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1562 (List.take 7 wotsChunk25) (List.drop 7 wotsChunk25)]
  have h0 := checkCode_wotsChunk25_h0
  have h1 := checkCode_wotsChunk25_h1
  have htake : List.take 7 (wotsChunk25.drop 0) = List.take 7 wotsChunk25 := by decide
  rw [htake] at h0
  have hpc2 : 1562 + blockWidth (List.take 7 wotsChunk25) = 1606 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk25.drop 7) = List.drop 7 wotsChunk25 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_2043 :
    decode deployedBytecode ⟨0x2043⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x2043⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x2043⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x2043⟩ : UInt256).toNat - wotsPre.size = 1619 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1619 : UInt256).toNat = 1619 := by
    change (BitVec.ofNat 256 1619).toNat = 1619
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1619 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1619).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1619).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1619 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1619) hlt hlt64 hbyte]
  decide

def wotsChunk26 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x24a⟩, .mstore, .push32 ⟨0x1a00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x207e⟩, .push2 ⟨0x1d8⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x68⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk26_h0 : checkCode wotsSliceLit 1620 (List.take 7 (wotsChunk26.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk26.drop 0) =
      [ .jumpdest, .push2 ⟨0x24a⟩, .mstore, .push32 ⟨0x1a00000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x207e⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk26_h1 : checkCode wotsSliceLit 1664 (List.take 8 (wotsChunk26.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk26.drop 7) =
      [ .push2 ⟨0x1d8⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x68⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk26 : checkCode deployedBytecode 8260 wotsChunk26 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8260 wotsChunk26
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8260 - wotsPre.size = 1620 := by decide
  rw [hpc]
  have hjoin : wotsChunk26 = List.take 7 wotsChunk26 ++ List.drop 7 wotsChunk26 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1620 (List.take 7 wotsChunk26 ++ List.drop 7 wotsChunk26)
      = checkCode wotsSliceLit 1620 (List.take 7 wotsChunk26 ++ List.drop 7 wotsChunk26) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1620
      (List.take 7 wotsChunk26 ++ List.drop 7 wotsChunk26) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk26 ++ List.drop 7 wotsChunk26) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1620 (List.take 7 wotsChunk26) (List.drop 7 wotsChunk26)]
  have h0 := checkCode_wotsChunk26_h0
  have h1 := checkCode_wotsChunk26_h1
  have htake : List.take 7 (wotsChunk26.drop 0) = List.take 7 wotsChunk26 := by decide
  rw [htake] at h0
  have hpc2 : 1620 + blockWidth (List.take 7 wotsChunk26) = 1664 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk26.drop 7) = List.drop 7 wotsChunk26 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_207d :
    decode deployedBytecode ⟨0x207d⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x207d⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x207d⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x207d⟩ : UInt256).toNat - wotsPre.size = 1677 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1677 : UInt256).toNat = 1677 := by
    change (BitVec.ofNat 256 1677).toNat = 1677
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1677 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1677).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1677).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1677 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1677) hlt hlt64 hbyte]
  decide

def wotsChunk27 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x25c⟩, .mstore, .push32 ⟨0x1b00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x20b8⟩, .push2 ⟨0x1ea⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x6c⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk27_h0 : checkCode wotsSliceLit 1678 (List.take 7 (wotsChunk27.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk27.drop 0) =
      [ .jumpdest, .push2 ⟨0x25c⟩, .mstore, .push32 ⟨0x1b00000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x20b8⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk27_h1 : checkCode wotsSliceLit 1722 (List.take 8 (wotsChunk27.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk27.drop 7) =
      [ .push2 ⟨0x1ea⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x6c⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk27 : checkCode deployedBytecode 8318 wotsChunk27 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8318 wotsChunk27
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8318 - wotsPre.size = 1678 := by decide
  rw [hpc]
  have hjoin : wotsChunk27 = List.take 7 wotsChunk27 ++ List.drop 7 wotsChunk27 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1678 (List.take 7 wotsChunk27 ++ List.drop 7 wotsChunk27)
      = checkCode wotsSliceLit 1678 (List.take 7 wotsChunk27 ++ List.drop 7 wotsChunk27) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1678
      (List.take 7 wotsChunk27 ++ List.drop 7 wotsChunk27) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk27 ++ List.drop 7 wotsChunk27) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1678 (List.take 7 wotsChunk27) (List.drop 7 wotsChunk27)]
  have h0 := checkCode_wotsChunk27_h0
  have h1 := checkCode_wotsChunk27_h1
  have htake : List.take 7 (wotsChunk27.drop 0) = List.take 7 wotsChunk27 := by decide
  rw [htake] at h0
  have hpc2 : 1678 + blockWidth (List.take 7 wotsChunk27) = 1722 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk27.drop 7) = List.drop 7 wotsChunk27 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

theorem decode_wots_20b7 :
    decode deployedBytecode ⟨0x20b7⟩ = some (.StackMemFlow .JUMP, .none) := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x20b7⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) ⟨0x20b7⟩
        (by rw [wotsPre_size]; decide) hsmall]
  have hpc : (⟨0x20b7⟩ : UInt256).toNat - wotsPre.size = 1735 := by rw [wotsPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1735 : UInt256).toNat = 1735 := by
    change (BitVec.ofNat 256 1735).toNat = 1735
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1735 : UInt256).toNat < wotsSliceLit.size := by
    rw [hpos, WotsSlice.wotsSliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      wotsSliceLit.get? (UInt256.ofNat 1735).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨
        (UInt256.ofNat 1735).toNat + 1 + argOnNBytesOfInstr instr ≤ wotsSliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : wotsSliceLit.get? 1735 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight wotsSliceLit wotsPost (UInt256.ofNat 1735) hlt hlt64 hbyte]
  decide

def wotsChunk28 : List SymOp :=
  [ .jumpdest, .push2 ⟨0x26e⟩, .mstore, .push32 ⟨0x1c00000000000000000000000000000000000000000000000000000000000000⟩,
  .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x20f2⟩, .push2 ⟨0x1fc⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x70⟩,
  .shl, .push2 ⟨0x376⟩ ]

theorem checkCode_wotsChunk28_h0 : checkCode wotsSliceLit 1736 (List.take 7 (wotsChunk28.drop 0)) = true := by
  have hdrop : List.take 7 (wotsChunk28.drop 0) =
      [ .jumpdest, .push2 ⟨0x26e⟩, .mstore, .push32 ⟨0x1c00000000000000000000000000000000000000000000000000000000000000⟩,
    .push1 ⟨0x23⟩, .mstore, .push2 ⟨0x20f2⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk28_h1 : checkCode wotsSliceLit 1780 (List.take 8 (wotsChunk28.drop 7)) = true := by
  have hdrop : List.take 8 (wotsChunk28.drop 7) =
      [ .push2 ⟨0x1fc⟩, .dup 3, .add, .calldataload, .dup 5, .push1 ⟨0x70⟩, .shl, .push2 ⟨0x376⟩ ] := by decide
  rw [hdrop]
  decide

theorem checkCode_wotsChunk28 : checkCode deployedBytecode 8376 wotsChunk28 = true := by
  have hsz : wotsSliceLit.size = 2208 := WotsSlice.wotsSliceLit_size
  have hlt64 : wotsSliceLit.size < 2 ^ 64 := by omega
  have hsplit := WotsSlice.deployedBytecode_wots_split
  rw [hsplit.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost = wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right wotsPre (wotsSliceLit ++ wotsPost) 8376 wotsChunk28
        (by rw [wotsPre_size]; omega) (by decide)]
  have hpc : 8376 - wotsPre.size = 1736 := by decide
  rw [hpc]
  have hjoin : wotsChunk28 = List.take 7 wotsChunk28 ++ List.drop 7 wotsChunk28 := by decide
  rw [hjoin]
  have hsuf : checkCode (wotsSliceLit ++ wotsPost) 1736 (List.take 7 wotsChunk28 ++ List.drop 7 wotsChunk28)
      = checkCode wotsSliceLit 1736 (List.take 7 wotsChunk28 ++ List.drop 7 wotsChunk28) := by
    refine checkCode_append_left wotsSliceLit wotsPost 1736
      (List.take 7 wotsChunk28 ++ List.drop 7 wotsChunk28) ?_ hlt64
    have hbw : blockWidth (List.take 7 wotsChunk28 ++ List.drop 7 wotsChunk28) = 57 := by decide
    rw [hbw, hsz]; omega
  rw [hsuf]
  rw [checkCode_append_split wotsSliceLit 1736 (List.take 7 wotsChunk28) (List.drop 7 wotsChunk28)]
  have h0 := checkCode_wotsChunk28_h0
  have h1 := checkCode_wotsChunk28_h1
  have htake : List.take 7 (wotsChunk28.drop 0) = List.take 7 wotsChunk28 := by decide
  rw [htake] at h0
  have hpc2 : 1736 + blockWidth (List.take 7 wotsChunk28) = 1780 := by decide
  rw [← hpc2] at h1
  have hdrop : List.take 8 (wotsChunk28.drop 7) = List.drop 7 wotsChunk28 := by decide
  rw [hdrop] at h1
  simp [h0, h1]

end Bridge.Subroutines.WotsCheck3

#print axioms Bridge.Subroutines.WotsCheck3.blockWidth_append
#print axioms Bridge.Subroutines.WotsCheck3.blockWidth_take_le
#print axioms Bridge.Subroutines.WotsCheck3.decode_append_left_tight
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_append_left_tight
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk19
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk19_h0
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk19_h1
#print axioms Bridge.Subroutines.WotsCheck3.decode_wots_1ee7
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk20
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk20_h0
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk20_h1
#print axioms Bridge.Subroutines.WotsCheck3.decode_wots_1f21
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk21
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk21_h0
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk21_h1
#print axioms Bridge.Subroutines.WotsCheck3.decode_wots_1f5b
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk22
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk22_h0
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk22_h1
#print axioms Bridge.Subroutines.WotsCheck3.decode_wots_1f95
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk23
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk23_h0
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk23_h1
#print axioms Bridge.Subroutines.WotsCheck3.decode_wots_1fcf
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk24
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk24_h0
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk24_h1
#print axioms Bridge.Subroutines.WotsCheck3.decode_wots_2009
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk25
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk25_h0
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk25_h1
#print axioms Bridge.Subroutines.WotsCheck3.decode_wots_2043
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk26
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk26_h0
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk26_h1
#print axioms Bridge.Subroutines.WotsCheck3.decode_wots_207d
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk27
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk27_h0
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk27_h1
#print axioms Bridge.Subroutines.WotsCheck3.decode_wots_20b7
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk28
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk28_h0
#print axioms Bridge.Subroutines.WotsCheck3.checkCode_wotsChunk28_h1
