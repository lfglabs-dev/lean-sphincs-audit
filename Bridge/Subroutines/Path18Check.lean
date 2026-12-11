import Bridge.Artifact.Path18Slice
import Bridge.Subroutines.ForsCheck

/-!
# `Path18Check`: certified `checkCode` disassembly of `path18` (`0x23ec..0x28db`,
# 487 `SymOp`s in 11 chunks of 40-50 ops over 1262 bytes) plus the final `JUMP` decode at
# `0x28da`, using `Path18Slice`'s 1280-byte literal window and ForsCheck's tight-append
# pattern. 0 `sorry`, 0 `native_decide`, 0 `bv_decide`, 0 `ofReduceBool`.
-/

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact Bridge.Subroutines.ForsCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.Path18Check

def path18Chunk0 : List SymOp := [.jumpdest, .dup 3, .push1 ⟨0x12⟩, .push5 ⟨0x1200000000⟩, .swap 6, .swap 5, .dup 2, .swap 4, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 8, .and, .byte, .swap 1, .dup 2, .mstore, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .dup 2, .shr, .push5 ⟨0x100000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .dup 2, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub]
def path18Chunk1 : List SymOp := [.calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x2⟩, .shr, .push5 ⟨0x200000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x24⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x3⟩, .shr, .push5 ⟨0x300000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0]
def path18Chunk2 : List SymOp := [.keccak256, .dup 2, .mstore, .push1 ⟨0x36⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x4⟩, .shr, .push5 ⟨0x400000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x48⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x5⟩, .shr, .push5 ⟨0x500000000⟩, .dup 2]
def path18Chunk3 : List SymOp := [.dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x5a⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x6⟩, .shr, .push5 ⟨0x600000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x6c⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩]
def path18Chunk4 : List SymOp := [.sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x7⟩, .shr, .push5 ⟨0x700000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x7e⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x8⟩, .shr, .push5 ⟨0x800000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte]
def path18Chunk5 : List SymOp := [.push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0x90⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x9⟩, .shr, .push5 ⟨0x900000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0xa2⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0xa⟩]
def path18Chunk6 : List SymOp := [.shr, .push5 ⟨0xa00000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0xb4⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0xb⟩, .shr, .push5 ⟨0xb00000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0xc6⟩, .dup 4]
def path18Chunk7 : List SymOp := [.add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0xc⟩, .shr, .push5 ⟨0xc00000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0xd8⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0xd⟩, .shr, .push5 ⟨0xd00000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩]
def path18Chunk8 : List SymOp := [.mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0xea⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0xe⟩, .shr, .push5 ⟨0xe00000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push1 ⟨0xfc⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩]
def path18Chunk9 : List SymOp := [.push1 ⟨0x1⟩, .dup 6, .push1 ⟨0xf⟩, .shr, .push5 ⟨0xf00000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2, .mstore, .push2 ⟨0x10e⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .dup 2, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x10⟩, .shr, .push5 ⟨0x1000000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 2]
def path18Chunk10 : List SymOp := [.mstore, .push2 ⟨0x120⟩, .dup 4, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .push2 ⟨0x132⟩, .push32 ⟨0x283a000000000000000000000000000000000000000000000000000000000000⟩, .push1 ⟨0x1⟩, .dup 6, .push1 ⟨0x11⟩, .shr, .push5 ⟨0x1100000000⟩, .dup 2, .dup 10, .or, .or, .push1 ⟨0x8⟩, .mstore, .and, .byte, .swap 2, .push1 ⟨0x4c⟩, .push0, .keccak256, .dup 4, .mstore, .add, .swap 1, .push1 ⟨0x62⟩, .sub, .calldatacopy, .push1 ⟨0x12⟩, .shr, .or, .or, .push1 ⟨0x8⟩, .mstore, .push1 ⟨0x4c⟩, .push0, .keccak256, .swap 1]

theorem checkCode_path18Chunk0 : checkCode deployedBytecode 9196 path18Chunk0 = true := by
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 9196 path18Chunk0
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 9196 - path18Pre.size = 12 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left path18SliceLit path18Post 12 path18Chunk0
        (by rw [Path18Slice.path18SliceLit_size]; decide) (by rw [Path18Slice.path18SliceLit_size]; decide)]
  decide

theorem checkCode_path18Chunk1 : checkCode deployedBytecode 9322 path18Chunk1 = true := by
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 9322 path18Chunk1
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 9322 - path18Pre.size = 138 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left path18SliceLit path18Post 138 path18Chunk1
        (by rw [Path18Slice.path18SliceLit_size]; decide) (by rw [Path18Slice.path18SliceLit_size]; decide)]
  decide

theorem checkCode_path18Chunk2 : checkCode deployedBytecode 9451 path18Chunk2 = true := by
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 9451 path18Chunk2
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 9451 - path18Pre.size = 267 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left path18SliceLit path18Post 267 path18Chunk2
        (by rw [Path18Slice.path18SliceLit_size]; decide) (by rw [Path18Slice.path18SliceLit_size]; decide)]
  decide

theorem checkCode_path18Chunk3 : checkCode deployedBytecode 9580 path18Chunk3 = true := by
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 9580 path18Chunk3
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 9580 - path18Pre.size = 396 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left path18SliceLit path18Post 396 path18Chunk3
        (by rw [Path18Slice.path18SliceLit_size]; decide) (by rw [Path18Slice.path18SliceLit_size]; decide)]
  decide

theorem checkCode_path18Chunk4 : checkCode deployedBytecode 9671 path18Chunk4 = true := by
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 9671 path18Chunk4
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 9671 - path18Pre.size = 487 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left path18SliceLit path18Post 487 path18Chunk4
        (by rw [Path18Slice.path18SliceLit_size]; decide) (by rw [Path18Slice.path18SliceLit_size]; decide)]
  decide

theorem checkCode_path18Chunk5 : checkCode deployedBytecode 9798 path18Chunk5 = true := by
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 9798 path18Chunk5
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 9798 - path18Pre.size = 614 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left path18SliceLit path18Post 614 path18Chunk5
        (by rw [Path18Slice.path18SliceLit_size]; decide) (by rw [Path18Slice.path18SliceLit_size]; decide)]
  decide

theorem checkCode_path18Chunk6 : checkCode deployedBytecode 9922 path18Chunk6 = true := by
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 9922 path18Chunk6
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 9922 - path18Pre.size = 738 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left path18SliceLit path18Post 738 path18Chunk6
        (by rw [Path18Slice.path18SliceLit_size]; decide) (by rw [Path18Slice.path18SliceLit_size]; decide)]
  decide

theorem checkCode_path18Chunk7 : checkCode deployedBytecode 10017 path18Chunk7 = true := by
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 10017 path18Chunk7
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 10017 - path18Pre.size = 833 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left path18SliceLit path18Post 833 path18Chunk7
        (by rw [Path18Slice.path18SliceLit_size]; decide) (by rw [Path18Slice.path18SliceLit_size]; decide)]
  decide

theorem checkCode_path18Chunk8 : checkCode deployedBytecode 10145 path18Chunk8 = true := by
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 10145 path18Chunk8
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 10145 - path18Pre.size = 961 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left path18SliceLit path18Post 961 path18Chunk8
        (by rw [Path18Slice.path18SliceLit_size]; decide) (by rw [Path18Slice.path18SliceLit_size]; decide)]
  decide

theorem checkCode_path18Chunk9 : checkCode deployedBytecode 10267 path18Chunk9 = true := by
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 10267 path18Chunk9
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 10267 - path18Pre.size = 1083 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left path18SliceLit path18Post 1083 path18Chunk9
        (by rw [Path18Slice.path18SliceLit_size]; decide) (by rw [Path18Slice.path18SliceLit_size]; decide)]
  decide

theorem checkCode_path18Chunk10 : checkCode deployedBytecode 10364 path18Chunk10 = true := by
  have hsz : path18SliceLit.size = 1280 := Path18Slice.path18SliceLit_size
  have hlt64 : path18SliceLit.size < 2 ^ 64 := by omega
  have hfit10 : ∀ (i : Nat), i < path18Chunk10.length →
      1180 + blockWidth (path18Chunk10.take (i + 1)) ≤ path18SliceLit.size := by
    intro i hi
    have hbw : blockWidth (path18Chunk10.take (i + 1)) ≤ blockWidth path18Chunk10 :=
      blockWidth_take_le path18Chunk10 (i + 1)
    have hbwc : blockWidth path18Chunk10 = 94 := by decide
    omega
  have hbyte10 : ∀ (i : Nat), i < path18Chunk10.length →
      ∀ (byte : UInt8) (instr : Operation .EVM),
        path18SliceLit.get? (1180 + blockWidth (path18Chunk10.take i)) = some byte →
        parseInstr byte = some instr →
        argOnNBytesOfInstr instr = 0 ∨
          1180 + blockWidth (path18Chunk10.take i) + 1 + argOnNBytesOfInstr instr ≤ path18SliceLit.size := by
    intro i hi
    have hlen : path18Chunk10.length = 44 := by decide
    rw [hlen] at hi
    by_cases hi22 : i ≤ 22
    · intro byte instr hget hparse
      refine Or.inr ?_
      have hp : 1180 + blockWidth (path18Chunk10.take i) ≤ 1247 := by
        have h1 : blockWidth (path18Chunk10.take i) ≤ blockWidth (path18Chunk10.take 22) := by
          have h2 : path18Chunk10.take i = (path18Chunk10.take 22).take i := by
            rw [List.take_take]
            congr 1
            omega
          rw [h2]
          exact blockWidth_take_le (path18Chunk10.take 22) i
        have h3 : blockWidth (path18Chunk10.take 22) = 67 := by decide
        omega
      have hw := argOnNBytesOfInstr_le instr
      omega
    · have hi23 : 23 ≤ i := by omega
      interval_cases i
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 23) = 1248 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1248 = some 0x91 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 24) = 1249 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1249 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 25) = 1251 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1251 = some 0x5f := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 26) = 1252 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1252 = some 0x20 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 27) = 1253 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1253 = some 0x83 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 28) = 1254 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1254 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 29) = 1255 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1255 = some 0x01 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 30) = 1256 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1256 = some 0x90 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 31) = 1257 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1257 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 32) = 1259 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1259 = some 0x03 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 33) = 1260 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1260 = some 0x37 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 34) = 1261 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1261 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 35) = 1263 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1263 = some 0x1c := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 36) = 1264 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1264 = some 0x17 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 37) = 1265 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1265 = some 0x17 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 38) = 1266 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1266 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 39) = 1268 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1268 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 40) = 1269 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1269 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 41) = 1271 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1271 = some 0x5f := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 42) = 1272 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1272 = some 0x20 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1180 + blockWidth (path18Chunk10.take 43) = 1273 := by decide
        rw [hpos] at hget
        have hb : path18SliceLit.get? 1273 = some 0x90 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right path18Pre (path18SliceLit ++ path18Post) 10364 path18Chunk10
        (by rw [path18Pre_size]; omega) (by decide)]
  have hpc : 10364 - path18Pre.size = 1180 := by rw [path18Pre_size]
  rw [hpc]
  rw [checkCode_append_left_tight path18SliceLit path18Post hlt64 1180 path18Chunk10 hfit10 hbyte10]
  decide

theorem decode_path18_final_jump : decode deployedBytecode ⟨0x28da⟩ = some (.JUMP, none) := by
  have hsz : path18SliceLit.size = 1280 := Path18Slice.path18SliceLit_size
  have hlt64 : path18SliceLit.size < 2 ^ 64 := by omega
  have hsplit := Path18Slice.deployedBytecode_path18_split
  rw [hsplit.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post = path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x28da⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right path18Pre (path18SliceLit ++ path18Post) ⟨0x28da⟩
        (by rw [path18Pre_size]; decide) hsmall]
  have hpc : (⟨0x28da⟩ : UInt256).toNat - path18Pre.size = 1274 := by rw [path18Pre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1274 : UInt256).toNat = 1274 := by
    change (BitVec.ofNat 256 1274).toNat = 1274
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1274 : UInt256).toNat < path18SliceLit.size := by
    rw [hpos, Path18Slice.path18SliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      path18SliceLit.get? (UInt256.ofNat 1274).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨ (UInt256.ofNat 1274).toNat + 1 + argOnNBytesOfInstr instr ≤ path18SliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : path18SliceLit.get? 1274 = some 0x56 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight path18SliceLit path18Post (UInt256.ofNat 1274) hlt hlt64 hbyte]
  decide

end Bridge.Subroutines.Path18Check
