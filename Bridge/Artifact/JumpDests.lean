import Bridge.Artifact.Bytecode
import Bridge.Subroutines.BytecodeSlice
import EvmYul.EVM.JumpdestTotal

open EvmYul EvmYul.EVM Bridge.Subroutines.BytecodeSlice

namespace Bridge.Artifact.JumpDests

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

theorem collectJumpdestsAux_mem_acc (c : ByteArray) (pc fuel : Nat) (acc : Array UInt256)
    {x : UInt256} (hx : x ∈ acc) :
    x ∈ collectJumpdestsAux c pc fuel acc := by
  induction fuel generalizing pc acc with
  | zero => simpa [collectJumpdestsAux] using hx
  | succ fuel ih =>
    unfold collectJumpdestsAux
    cases hget : c.get? pc with
    | none => simpa [hget] using hx
    | some op =>
      by_cases hop : op == 0x5b
      · have hx' : x ∈ acc.push (UInt256.ofNat pc) := by
          simpa [Array.mem_push] using Or.inl hx
        have hrec := ih (nextPcAfterOp op pc) (acc.push (UInt256.ofNat pc)) hx'
        simpa [hget, hop] using hrec
      · have hrec := ih (nextPcAfterOp op pc) acc hx
        simpa [hget, hop] using hrec

theorem collect_step_get (c : ByteArray) (pc fuel : Nat) (acc : Array UInt256) (op : UInt8)
    (h : c.get? pc = some op) :
    collectJumpdestsAux c pc (fuel + 1) acc =
      collectJumpdestsAux c (nextPcAfterOp op pc) fuel
        (if op == 0x5b then acc.push (UInt256.ofNat pc) else acc) := by
  conv_lhs => unfold collectJumpdestsAux
  rw [h]

theorem collectJumpdestsAux_continue (c : ByteArray) (pc n m : Nat) (acc : Array UInt256)
    {x : UInt256} (hx : x ∈ collectJumpdestsAux c pc n acc) :
    x ∈ collectJumpdestsAux c pc (n + m) acc := by
  induction n generalizing pc acc with
  | zero =>
    have hx' : x ∈ acc := by simpa [collectJumpdestsAux] using hx
    simpa using collectJumpdestsAux_mem_acc c pc m acc hx'
  | succ n ih =>
    unfold collectJumpdestsAux at hx
    rw [show n + 1 + m = (n + m) + 1 by omega]
    unfold collectJumpdestsAux
    cases hget : c.get? pc with
    | none => simpa [hget] using hx
    | some op =>
      exact ih (nextPcAfterOp op pc) (if op == 0x5b then acc.push (UInt256.ofNat pc) else acc)
        (by simpa [hget] using hx)

/-- Chunk composition for one aligned step: fetching inside `a` does not see `b`. -/
theorem collect_append_step (a b : ByteArray) (pc fuel : Nat) (acc : Array UInt256) (op : UInt8)
    (hpc : pc < a.size) (h : a.get? pc = some op) :
    collectJumpdestsAux (a ++ b) pc (fuel + 1) acc =
      collectJumpdestsAux (a ++ b) (nextPcAfterOp op pc) fuel
        (if op == 0x5b then acc.push (UInt256.ofNat pc) else acc) := by
  have h' : (a ++ b).get? pc = some op := by
    rw [byteArray_get?_append_left a b pc hpc, h]
  exact collect_step_get (a ++ b) pc fuel acc op h'

def dispPrefix : ByteArray := ⟨#[0x60, 0x80, 0x60, 0x40, 0x52, 0x60, 0x04, 0x36, 0x10, 0x15, 0x61, 0x00, 0x11, 0x57, 0x5f, 0x80, 0xfd, 0x5b, 0x5f, 0x35, 0x60, 0xe0, 0x1c, 0x63, 0xf2, 0xfd, 0x7e, 0x98, 0x14, 0x61, 0x00, 0x24, 0x57, 0x5f, 0x80, 0xfd, 0x5b, 0x34, 0x61, 0x00, 0xa6, 0x57, 0x60, 0xa0, 0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfc, 0x36, 0x01, 0x12, 0x61, 0x00, 0xa6, 0x57, 0x60, 0x84, 0x35, 0x60, 0x04, 0x35, 0x60, 0x64, 0x35, 0x60, 0x44, 0x35, 0x60, 0x24, 0x35, 0x67, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x85, 0x11, 0x61, 0x00, 0xa6, 0x57, 0x36, 0x60, 0x23, 0x86, 0x01, 0x12, 0x15, 0x61, 0x00, 0xa6, 0x57, 0x84, 0x60, 0x04, 0x01, 0x35, 0x94, 0x67, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x86, 0x11, 0x61, 0x00, 0xa6, 0x57, 0x36, 0x60, 0x24, 0x87, 0x83, 0x01, 0x01, 0x11, 0x61, 0x00, 0xa6, 0x57, 0x60, 0x24, 0x01, 0x93, 0x61, 0x28, 0xdb, 0x56, 0x5b, 0x5f]⟩


theorem dispGet_0 : dispPrefix.get? 0 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_2 : dispPrefix.get? 2 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_4 : dispPrefix.get? 4 = some 82 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_5 : dispPrefix.get? 5 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_7 : dispPrefix.get? 7 = some 54 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_8 : dispPrefix.get? 8 = some 16 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_9 : dispPrefix.get? 9 = some 21 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_10 : dispPrefix.get? 10 = some 97 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_13 : dispPrefix.get? 13 = some 87 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_14 : dispPrefix.get? 14 = some 95 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_15 : dispPrefix.get? 15 = some 128 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_16 : dispPrefix.get? 16 = some 253 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_17 : dispPrefix.get? 17 = some 91 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_18 : dispPrefix.get? 18 = some 95 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_19 : dispPrefix.get? 19 = some 53 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_20 : dispPrefix.get? 20 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_22 : dispPrefix.get? 22 = some 28 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_23 : dispPrefix.get? 23 = some 99 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_28 : dispPrefix.get? 28 = some 20 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_29 : dispPrefix.get? 29 = some 97 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_32 : dispPrefix.get? 32 = some 87 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_33 : dispPrefix.get? 33 = some 95 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_34 : dispPrefix.get? 34 = some 128 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_35 : dispPrefix.get? 35 = some 253 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_36 : dispPrefix.get? 36 = some 91 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_37 : dispPrefix.get? 37 = some 52 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_38 : dispPrefix.get? 38 = some 97 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_41 : dispPrefix.get? 41 = some 87 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_42 : dispPrefix.get? 42 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_44 : dispPrefix.get? 44 = some 127 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_77 : dispPrefix.get? 77 = some 54 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_78 : dispPrefix.get? 78 = some 1 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_79 : dispPrefix.get? 79 = some 18 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_80 : dispPrefix.get? 80 = some 97 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_83 : dispPrefix.get? 83 = some 87 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_84 : dispPrefix.get? 84 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_86 : dispPrefix.get? 86 = some 53 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_87 : dispPrefix.get? 87 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_89 : dispPrefix.get? 89 = some 53 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_90 : dispPrefix.get? 90 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_92 : dispPrefix.get? 92 = some 53 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_93 : dispPrefix.get? 93 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_95 : dispPrefix.get? 95 = some 53 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_96 : dispPrefix.get? 96 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_98 : dispPrefix.get? 98 = some 53 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_99 : dispPrefix.get? 99 = some 103 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_108 : dispPrefix.get? 108 = some 133 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_109 : dispPrefix.get? 109 = some 17 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_110 : dispPrefix.get? 110 = some 97 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_113 : dispPrefix.get? 113 = some 87 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_114 : dispPrefix.get? 114 = some 54 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_115 : dispPrefix.get? 115 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_117 : dispPrefix.get? 117 = some 134 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_118 : dispPrefix.get? 118 = some 1 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_119 : dispPrefix.get? 119 = some 18 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_120 : dispPrefix.get? 120 = some 21 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_121 : dispPrefix.get? 121 = some 97 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_124 : dispPrefix.get? 124 = some 87 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_125 : dispPrefix.get? 125 = some 132 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_126 : dispPrefix.get? 126 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_128 : dispPrefix.get? 128 = some 1 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_129 : dispPrefix.get? 129 = some 53 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_130 : dispPrefix.get? 130 = some 148 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_131 : dispPrefix.get? 131 = some 103 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_140 : dispPrefix.get? 140 = some 134 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_141 : dispPrefix.get? 141 = some 17 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_142 : dispPrefix.get? 142 = some 97 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_145 : dispPrefix.get? 145 = some 87 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_146 : dispPrefix.get? 146 = some 54 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_147 : dispPrefix.get? 147 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_149 : dispPrefix.get? 149 = some 135 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_150 : dispPrefix.get? 150 = some 131 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_151 : dispPrefix.get? 151 = some 1 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_152 : dispPrefix.get? 152 = some 1 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_153 : dispPrefix.get? 153 = some 17 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_154 : dispPrefix.get? 154 = some 97 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_157 : dispPrefix.get? 157 = some 87 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_158 : dispPrefix.get? 158 = some 96 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_160 : dispPrefix.get? 160 = some 1 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_161 : dispPrefix.get? 161 = some 147 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_162 : dispPrefix.get? 162 = some 97 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_165 : dispPrefix.get? 165 = some 86 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_166 : dispPrefix.get? 166 = some 91 := by
  unfold dispPrefix ByteArray.get?; rfl

theorem dispGet_167 : dispPrefix.get? 167 = some 95 := by
  unfold dispPrefix ByteArray.get?; rfl
theorem dispPrefix_scan :
    collectJumpdestsAux dispPrefix 0 84 (#[] : Array UInt256) =
      #[UInt256.ofNat 0x11, UInt256.ofNat 0x24, UInt256.ofNat 0xa6] := by
  rw [collect_step_get dispPrefix 0 83 _ 96 dispGet_0]
  change collectJumpdestsAux dispPrefix 2 83 #[] = _
  rw [collect_step_get dispPrefix 2 82 _ 96 dispGet_2]
  change collectJumpdestsAux dispPrefix 4 82 #[] = _
  rw [collect_step_get dispPrefix 4 81 _ 82 dispGet_4]
  change collectJumpdestsAux dispPrefix 5 81 #[] = _
  rw [collect_step_get dispPrefix 5 80 _ 96 dispGet_5]
  change collectJumpdestsAux dispPrefix 7 80 #[] = _
  rw [collect_step_get dispPrefix 7 79 _ 54 dispGet_7]
  change collectJumpdestsAux dispPrefix 8 79 #[] = _
  rw [collect_step_get dispPrefix 8 78 _ 16 dispGet_8]
  change collectJumpdestsAux dispPrefix 9 78 #[] = _
  rw [collect_step_get dispPrefix 9 77 _ 21 dispGet_9]
  change collectJumpdestsAux dispPrefix 10 77 #[] = _
  rw [collect_step_get dispPrefix 10 76 _ 97 dispGet_10]
  change collectJumpdestsAux dispPrefix 13 76 #[] = _
  rw [collect_step_get dispPrefix 13 75 _ 87 dispGet_13]
  change collectJumpdestsAux dispPrefix 14 75 #[] = _
  rw [collect_step_get dispPrefix 14 74 _ 95 dispGet_14]
  change collectJumpdestsAux dispPrefix 15 74 #[] = _
  rw [collect_step_get dispPrefix 15 73 _ 128 dispGet_15]
  change collectJumpdestsAux dispPrefix 16 73 #[] = _
  rw [collect_step_get dispPrefix 16 72 _ 253 dispGet_16]
  change collectJumpdestsAux dispPrefix 17 72 #[] = _
  rw [collect_step_get dispPrefix 17 71 _ 91 dispGet_17]
  change collectJumpdestsAux dispPrefix 18 71 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 18 70 _ 95 dispGet_18]
  change collectJumpdestsAux dispPrefix 19 70 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 19 69 _ 53 dispGet_19]
  change collectJumpdestsAux dispPrefix 20 69 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 20 68 _ 96 dispGet_20]
  change collectJumpdestsAux dispPrefix 22 68 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 22 67 _ 28 dispGet_22]
  change collectJumpdestsAux dispPrefix 23 67 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 23 66 _ 99 dispGet_23]
  change collectJumpdestsAux dispPrefix 28 66 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 28 65 _ 20 dispGet_28]
  change collectJumpdestsAux dispPrefix 29 65 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 29 64 _ 97 dispGet_29]
  change collectJumpdestsAux dispPrefix 32 64 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 32 63 _ 87 dispGet_32]
  change collectJumpdestsAux dispPrefix 33 63 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 33 62 _ 95 dispGet_33]
  change collectJumpdestsAux dispPrefix 34 62 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 34 61 _ 128 dispGet_34]
  change collectJumpdestsAux dispPrefix 35 61 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 35 60 _ 253 dispGet_35]
  change collectJumpdestsAux dispPrefix 36 60 #[UInt256.ofNat 0x11] = _
  rw [collect_step_get dispPrefix 36 59 _ 91 dispGet_36]
  change collectJumpdestsAux dispPrefix 37 59 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 37 58 _ 52 dispGet_37]
  change collectJumpdestsAux dispPrefix 38 58 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 38 57 _ 97 dispGet_38]
  change collectJumpdestsAux dispPrefix 41 57 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 41 56 _ 87 dispGet_41]
  change collectJumpdestsAux dispPrefix 42 56 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 42 55 _ 96 dispGet_42]
  change collectJumpdestsAux dispPrefix 44 55 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 44 54 _ 127 dispGet_44]
  change collectJumpdestsAux dispPrefix 77 54 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 77 53 _ 54 dispGet_77]
  change collectJumpdestsAux dispPrefix 78 53 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 78 52 _ 1 dispGet_78]
  change collectJumpdestsAux dispPrefix 79 52 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 79 51 _ 18 dispGet_79]
  change collectJumpdestsAux dispPrefix 80 51 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 80 50 _ 97 dispGet_80]
  change collectJumpdestsAux dispPrefix 83 50 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 83 49 _ 87 dispGet_83]
  change collectJumpdestsAux dispPrefix 84 49 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 84 48 _ 96 dispGet_84]
  change collectJumpdestsAux dispPrefix 86 48 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 86 47 _ 53 dispGet_86]
  change collectJumpdestsAux dispPrefix 87 47 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 87 46 _ 96 dispGet_87]
  change collectJumpdestsAux dispPrefix 89 46 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 89 45 _ 53 dispGet_89]
  change collectJumpdestsAux dispPrefix 90 45 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 90 44 _ 96 dispGet_90]
  change collectJumpdestsAux dispPrefix 92 44 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 92 43 _ 53 dispGet_92]
  change collectJumpdestsAux dispPrefix 93 43 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 93 42 _ 96 dispGet_93]
  change collectJumpdestsAux dispPrefix 95 42 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 95 41 _ 53 dispGet_95]
  change collectJumpdestsAux dispPrefix 96 41 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 96 40 _ 96 dispGet_96]
  change collectJumpdestsAux dispPrefix 98 40 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 98 39 _ 53 dispGet_98]
  change collectJumpdestsAux dispPrefix 99 39 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 99 38 _ 103 dispGet_99]
  change collectJumpdestsAux dispPrefix 108 38 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 108 37 _ 133 dispGet_108]
  change collectJumpdestsAux dispPrefix 109 37 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 109 36 _ 17 dispGet_109]
  change collectJumpdestsAux dispPrefix 110 36 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 110 35 _ 97 dispGet_110]
  change collectJumpdestsAux dispPrefix 113 35 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 113 34 _ 87 dispGet_113]
  change collectJumpdestsAux dispPrefix 114 34 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 114 33 _ 54 dispGet_114]
  change collectJumpdestsAux dispPrefix 115 33 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 115 32 _ 96 dispGet_115]
  change collectJumpdestsAux dispPrefix 117 32 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 117 31 _ 134 dispGet_117]
  change collectJumpdestsAux dispPrefix 118 31 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 118 30 _ 1 dispGet_118]
  change collectJumpdestsAux dispPrefix 119 30 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 119 29 _ 18 dispGet_119]
  change collectJumpdestsAux dispPrefix 120 29 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 120 28 _ 21 dispGet_120]
  change collectJumpdestsAux dispPrefix 121 28 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 121 27 _ 97 dispGet_121]
  change collectJumpdestsAux dispPrefix 124 27 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 124 26 _ 87 dispGet_124]
  change collectJumpdestsAux dispPrefix 125 26 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 125 25 _ 132 dispGet_125]
  change collectJumpdestsAux dispPrefix 126 25 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 126 24 _ 96 dispGet_126]
  change collectJumpdestsAux dispPrefix 128 24 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 128 23 _ 1 dispGet_128]
  change collectJumpdestsAux dispPrefix 129 23 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 129 22 _ 53 dispGet_129]
  change collectJumpdestsAux dispPrefix 130 22 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 130 21 _ 148 dispGet_130]
  change collectJumpdestsAux dispPrefix 131 21 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 131 20 _ 103 dispGet_131]
  change collectJumpdestsAux dispPrefix 140 20 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 140 19 _ 134 dispGet_140]
  change collectJumpdestsAux dispPrefix 141 19 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 141 18 _ 17 dispGet_141]
  change collectJumpdestsAux dispPrefix 142 18 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 142 17 _ 97 dispGet_142]
  change collectJumpdestsAux dispPrefix 145 17 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 145 16 _ 87 dispGet_145]
  change collectJumpdestsAux dispPrefix 146 16 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 146 15 _ 54 dispGet_146]
  change collectJumpdestsAux dispPrefix 147 15 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 147 14 _ 96 dispGet_147]
  change collectJumpdestsAux dispPrefix 149 14 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 149 13 _ 135 dispGet_149]
  change collectJumpdestsAux dispPrefix 150 13 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 150 12 _ 131 dispGet_150]
  change collectJumpdestsAux dispPrefix 151 12 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 151 11 _ 1 dispGet_151]
  change collectJumpdestsAux dispPrefix 152 11 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 152 10 _ 1 dispGet_152]
  change collectJumpdestsAux dispPrefix 153 10 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 153 9 _ 17 dispGet_153]
  change collectJumpdestsAux dispPrefix 154 9 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 154 8 _ 97 dispGet_154]
  change collectJumpdestsAux dispPrefix 157 8 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 157 7 _ 87 dispGet_157]
  change collectJumpdestsAux dispPrefix 158 7 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 158 6 _ 96 dispGet_158]
  change collectJumpdestsAux dispPrefix 160 6 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 160 5 _ 1 dispGet_160]
  change collectJumpdestsAux dispPrefix 161 5 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 161 4 _ 147 dispGet_161]
  change collectJumpdestsAux dispPrefix 162 4 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 162 3 _ 97 dispGet_162]
  change collectJumpdestsAux dispPrefix 165 3 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 165 2 _ 86 dispGet_165]
  change collectJumpdestsAux dispPrefix 166 2 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  rw [collect_step_get dispPrefix 166 1 _ 91 dispGet_166]
  change collectJumpdestsAux dispPrefix 167 1 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24, UInt256.ofNat 0xa6] = _
  rw [collect_step_get dispPrefix 167 0 _ 95 dispGet_167]
  change collectJumpdestsAux dispPrefix 168 0 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24, UInt256.ofNat 0xa6] = _
  rfl

theorem deployed_scan_prefix :
    collectJumpdestsAux Bridge.Artifact.deployedBytecode 0 84 (#[] : Array UInt256) =
      #[UInt256.ofNat 0x11, UInt256.ofNat 0x24, UInt256.ofNat 0xa6] := by
  obtain ⟨rest, hrest⟩ := Bridge.Artifact.deployedBytecode_eq_dispSlice_append
  rw [hrest, Bridge.Artifact.dispSlice_eq_lit]
  have hpc0 : 0 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 0 83 _ 96 hpc0 (by rw [← dispGet_0]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 2 83 #[] = _
  have hpc2 : 2 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 2 82 _ 96 hpc2 (by rw [← dispGet_2]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 4 82 #[] = _
  have hpc4 : 4 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 4 81 _ 82 hpc4 (by rw [← dispGet_4]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 5 81 #[] = _
  have hpc5 : 5 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 5 80 _ 96 hpc5 (by rw [← dispGet_5]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 7 80 #[] = _
  have hpc7 : 7 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 7 79 _ 54 hpc7 (by rw [← dispGet_7]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 8 79 #[] = _
  have hpc8 : 8 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 8 78 _ 16 hpc8 (by rw [← dispGet_8]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 9 78 #[] = _
  have hpc9 : 9 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 9 77 _ 21 hpc9 (by rw [← dispGet_9]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 10 77 #[] = _
  have hpc10 : 10 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 10 76 _ 97 hpc10 (by rw [← dispGet_10]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 13 76 #[] = _
  have hpc13 : 13 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 13 75 _ 87 hpc13 (by rw [← dispGet_13]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 14 75 #[] = _
  have hpc14 : 14 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 14 74 _ 95 hpc14 (by rw [← dispGet_14]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 15 74 #[] = _
  have hpc15 : 15 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 15 73 _ 128 hpc15 (by rw [← dispGet_15]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 16 73 #[] = _
  have hpc16 : 16 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 16 72 _ 253 hpc16 (by rw [← dispGet_16]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 17 72 #[] = _
  have hpc17 : 17 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 17 71 _ 91 hpc17 (by rw [← dispGet_17]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 18 71 #[UInt256.ofNat 0x11] = _
  have hpc18 : 18 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 18 70 _ 95 hpc18 (by rw [← dispGet_18]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 19 70 #[UInt256.ofNat 0x11] = _
  have hpc19 : 19 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 19 69 _ 53 hpc19 (by rw [← dispGet_19]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 20 69 #[UInt256.ofNat 0x11] = _
  have hpc20 : 20 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 20 68 _ 96 hpc20 (by rw [← dispGet_20]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 22 68 #[UInt256.ofNat 0x11] = _
  have hpc22 : 22 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 22 67 _ 28 hpc22 (by rw [← dispGet_22]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 23 67 #[UInt256.ofNat 0x11] = _
  have hpc23 : 23 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 23 66 _ 99 hpc23 (by rw [← dispGet_23]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 28 66 #[UInt256.ofNat 0x11] = _
  have hpc28 : 28 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 28 65 _ 20 hpc28 (by rw [← dispGet_28]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 29 65 #[UInt256.ofNat 0x11] = _
  have hpc29 : 29 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 29 64 _ 97 hpc29 (by rw [← dispGet_29]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 32 64 #[UInt256.ofNat 0x11] = _
  have hpc32 : 32 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 32 63 _ 87 hpc32 (by rw [← dispGet_32]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 33 63 #[UInt256.ofNat 0x11] = _
  have hpc33 : 33 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 33 62 _ 95 hpc33 (by rw [← dispGet_33]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 34 62 #[UInt256.ofNat 0x11] = _
  have hpc34 : 34 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 34 61 _ 128 hpc34 (by rw [← dispGet_34]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 35 61 #[UInt256.ofNat 0x11] = _
  have hpc35 : 35 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 35 60 _ 253 hpc35 (by rw [← dispGet_35]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 36 60 #[UInt256.ofNat 0x11] = _
  have hpc36 : 36 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 36 59 _ 91 hpc36 (by rw [← dispGet_36]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 37 59 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc37 : 37 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 37 58 _ 52 hpc37 (by rw [← dispGet_37]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 38 58 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc38 : 38 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 38 57 _ 97 hpc38 (by rw [← dispGet_38]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 41 57 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc41 : 41 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 41 56 _ 87 hpc41 (by rw [← dispGet_41]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 42 56 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc42 : 42 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 42 55 _ 96 hpc42 (by rw [← dispGet_42]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 44 55 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc44 : 44 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 44 54 _ 127 hpc44 (by rw [← dispGet_44]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 77 54 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc77 : 77 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 77 53 _ 54 hpc77 (by rw [← dispGet_77]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 78 53 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc78 : 78 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 78 52 _ 1 hpc78 (by rw [← dispGet_78]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 79 52 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc79 : 79 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 79 51 _ 18 hpc79 (by rw [← dispGet_79]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 80 51 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc80 : 80 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 80 50 _ 97 hpc80 (by rw [← dispGet_80]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 83 50 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc83 : 83 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 83 49 _ 87 hpc83 (by rw [← dispGet_83]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 84 49 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc84 : 84 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 84 48 _ 96 hpc84 (by rw [← dispGet_84]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 86 48 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc86 : 86 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 86 47 _ 53 hpc86 (by rw [← dispGet_86]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 87 47 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc87 : 87 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 87 46 _ 96 hpc87 (by rw [← dispGet_87]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 89 46 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc89 : 89 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 89 45 _ 53 hpc89 (by rw [← dispGet_89]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 90 45 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc90 : 90 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 90 44 _ 96 hpc90 (by rw [← dispGet_90]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 92 44 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc92 : 92 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 92 43 _ 53 hpc92 (by rw [← dispGet_92]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 93 43 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc93 : 93 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 93 42 _ 96 hpc93 (by rw [← dispGet_93]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 95 42 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc95 : 95 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 95 41 _ 53 hpc95 (by rw [← dispGet_95]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 96 41 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc96 : 96 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 96 40 _ 96 hpc96 (by rw [← dispGet_96]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 98 40 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc98 : 98 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 98 39 _ 53 hpc98 (by rw [← dispGet_98]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 99 39 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc99 : 99 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 99 38 _ 103 hpc99 (by rw [← dispGet_99]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 108 38 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc108 : 108 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 108 37 _ 133 hpc108 (by rw [← dispGet_108]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 109 37 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc109 : 109 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 109 36 _ 17 hpc109 (by rw [← dispGet_109]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 110 36 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc110 : 110 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 110 35 _ 97 hpc110 (by rw [← dispGet_110]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 113 35 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc113 : 113 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 113 34 _ 87 hpc113 (by rw [← dispGet_113]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 114 34 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc114 : 114 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 114 33 _ 54 hpc114 (by rw [← dispGet_114]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 115 33 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc115 : 115 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 115 32 _ 96 hpc115 (by rw [← dispGet_115]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 117 32 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc117 : 117 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 117 31 _ 134 hpc117 (by rw [← dispGet_117]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 118 31 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc118 : 118 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 118 30 _ 1 hpc118 (by rw [← dispGet_118]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 119 30 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc119 : 119 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 119 29 _ 18 hpc119 (by rw [← dispGet_119]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 120 29 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc120 : 120 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 120 28 _ 21 hpc120 (by rw [← dispGet_120]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 121 28 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc121 : 121 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 121 27 _ 97 hpc121 (by rw [← dispGet_121]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 124 27 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc124 : 124 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 124 26 _ 87 hpc124 (by rw [← dispGet_124]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 125 26 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc125 : 125 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 125 25 _ 132 hpc125 (by rw [← dispGet_125]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 126 25 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc126 : 126 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 126 24 _ 96 hpc126 (by rw [← dispGet_126]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 128 24 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc128 : 128 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 128 23 _ 1 hpc128 (by rw [← dispGet_128]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 129 23 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc129 : 129 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 129 22 _ 53 hpc129 (by rw [← dispGet_129]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 130 22 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc130 : 130 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 130 21 _ 148 hpc130 (by rw [← dispGet_130]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 131 21 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc131 : 131 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 131 20 _ 103 hpc131 (by rw [← dispGet_131]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 140 20 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc140 : 140 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 140 19 _ 134 hpc140 (by rw [← dispGet_140]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 141 19 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc141 : 141 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 141 18 _ 17 hpc141 (by rw [← dispGet_141]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 142 18 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc142 : 142 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 142 17 _ 97 hpc142 (by rw [← dispGet_142]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 145 17 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc145 : 145 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 145 16 _ 87 hpc145 (by rw [← dispGet_145]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 146 16 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc146 : 146 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 146 15 _ 54 hpc146 (by rw [← dispGet_146]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 147 15 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc147 : 147 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 147 14 _ 96 hpc147 (by rw [← dispGet_147]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 149 14 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc149 : 149 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 149 13 _ 135 hpc149 (by rw [← dispGet_149]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 150 13 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc150 : 150 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 150 12 _ 131 hpc150 (by rw [← dispGet_150]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 151 12 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc151 : 151 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 151 11 _ 1 hpc151 (by rw [← dispGet_151]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 152 11 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc152 : 152 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 152 10 _ 1 hpc152 (by rw [← dispGet_152]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 153 10 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc153 : 153 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 153 9 _ 17 hpc153 (by rw [← dispGet_153]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 154 9 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc154 : 154 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 154 8 _ 97 hpc154 (by rw [← dispGet_154]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 157 8 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc157 : 157 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 157 7 _ 87 hpc157 (by rw [← dispGet_157]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 158 7 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc158 : 158 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 158 6 _ 96 hpc158 (by rw [← dispGet_158]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 160 6 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc160 : 160 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 160 5 _ 1 hpc160 (by rw [← dispGet_160]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 161 5 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc161 : 161 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 161 4 _ 147 hpc161 (by rw [← dispGet_161]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 162 4 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc162 : 162 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 162 3 _ 97 hpc162 (by rw [← dispGet_162]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 165 3 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc165 : 165 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 165 2 _ 86 hpc165 (by rw [← dispGet_165]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 166 2 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24] = _
  have hpc166 : 166 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 166 1 _ 91 hpc166 (by rw [← dispGet_166]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 167 1 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24, UInt256.ofNat 0xa6] = _
  have hpc167 : 167 < Bridge.Artifact.dispSliceLit.size := by
    rw [← Bridge.Artifact.dispSlice_eq_lit, Bridge.Artifact.dispSlice_size]; omega
  rw [collect_append_step Bridge.Artifact.dispSliceLit rest 167 0 _ 95 hpc167 (by rw [← dispGet_167]; unfold dispPrefix Bridge.Artifact.dispSliceLit ByteArray.get?; rfl)]
  change collectJumpdestsAux (Bridge.Artifact.dispSliceLit ++ rest) 168 0 #[UInt256.ofNat 0x11, UInt256.ofNat 0x24, UInt256.ofNat 0xa6] = _
  unfold collectJumpdestsAux
  rfl


theorem mem_total_of_prefix {x : UInt256}
    (hx : x ∈ collectJumpdestsAux Bridge.Artifact.deployedBytecode 0 84 (#[] : Array UInt256)) :
    x ∈ EvmYul.EVM.D_J_total Bridge.Artifact.deployedBytecode := by
  unfold D_J_total collectJumpdests
  have hle : 84 ≤ Bridge.Artifact.deployedBytecode.size := by
    rw [Bridge.Artifact.deployedBytecode_size]; omega
  have hcont := collectJumpdestsAux_continue Bridge.Artifact.deployedBytecode 0 84
    (Bridge.Artifact.deployedBytecode.size - 84) (#[] : Array UInt256) hx
  rwa [Nat.add_sub_cancel' hle] at hcont

theorem dispatcher_jumpdest_0011 :
    UInt256.ofNat 0x0011 ∈ EvmYul.EVM.D_J_total Bridge.Artifact.deployedBytecode := by
  refine mem_total_of_prefix ?_
  rw [deployed_scan_prefix]
  simp [Array.mem_def, List.mem_cons]

theorem dispatcher_jumpdest_0024 :
    UInt256.ofNat 0x0024 ∈ EvmYul.EVM.D_J_total Bridge.Artifact.deployedBytecode := by
  refine mem_total_of_prefix ?_
  rw [deployed_scan_prefix]
  simp [Array.mem_def, List.mem_cons]

theorem dispatcher_jumpdest_00a6 :
    UInt256.ofNat 0x00a6 ∈ EvmYul.EVM.D_J_total Bridge.Artifact.deployedBytecode := by
  refine mem_total_of_prefix ?_
  rw [deployed_scan_prefix]
  simp [Array.mem_def, List.mem_cons]

end Bridge.Artifact.JumpDests
