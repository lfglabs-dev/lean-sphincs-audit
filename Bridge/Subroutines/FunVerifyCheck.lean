import Bridge.Artifact.FunVerifySlice
import Bridge.Subroutines.ForsCheck

/-!
# `FunVerifyCheck`: certified `checkCode` disassembly of `fun_verify` (`0x28db..0x2d08`,
# 484 `SymOp`s in 29 chunks of ≤50 ops over 1069 bytes,
# plus `decode` certifications of all 28 `JUMP`/`JUMPI`/`RETURN` control-flow ops, using
# `FunVerifySlice`'s 1088-byte literal window and ForsCheck's tight-append pattern.
# 0 `sorry`, 0 `native_decide`, 0 `bv_decide`, 0 `ofReduceBool`.
-/

open EvmYul EvmYul.EVM Bridge.Subroutines.SymBB Bridge.Subroutines.BytecodeSlice Bridge.Artifact Bridge.Subroutines.ForsCheck

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

namespace Bridge.Subroutines.FunVerifyCheck

def fvChunk0 : List SymOp := [.jumpdest, .swap 2, .swap 1, .swap 4, .swap 3, .swap 5, .push2 ⟨0x160e⟩, .sub, .push2 ⟨0x2d00⟩]
def fvChunk1 : List SymOp := [.dup 3, .calldataload, .push0, .mstore, .dup 2, .push1 ⟨0x12⟩, .mstore, .dup 4, .push1 ⟨0x24⟩, .mstore, .push31 ⟨0x286c65616e535048494e43533a6e31383a68352e352e31383a6b3136613130⟩, .push1 ⟨0x36⟩, .mstore, .push32 ⟨0x4e43533a6e31383a68352e352e31383a6b313661313077313676333654333430⟩, .push1 ⟨0x40⟩, .mstore, .push1 ⟨0x60⟩, .mstore, .dup 4, .push1 ⟨0x80⟩, .mstore, .push1 ⟨0x84⟩, .push0, .keccak256, .swap 2, .dup 2, .push0, .mstore, .push32 ⟨0xffffffffffffffffffff00000000000000000000000000000000000000000000⟩, .dup 3, .push1 ⟨0x40⟩, .shl, .and, .swap 1, .push16 ⟨0x7fffff00000000000000000000000000⟩, .dup 5, .push1 ⟨0x20⟩, .shl, .and, .dup 3, .or, .dup 4, .push1 ⟨0x60⟩, .mstore, .push2 ⟨0x2ba1⟩, .push9 ⟨0x1f0000000000000000⟩, .dup 7, .and, .dup 3, .or]
def fvChunk2 : List SymOp := [.push13 ⟨0x4000000000000000000000000⟩, .dup 2, .or, .push1 ⟨0x68⟩, .mstore, .push2 ⟨0x2b8c⟩, .push13 ⟨0x3000000000000000000000000⟩, .dup 3, .or, .push2 ⟨0x29d5⟩, .push1 ⟨0x12⟩, .dup 8, .add, .dup 3, .dup 12, .push1 ⟨0xf6⟩, .shr, .push2 ⟨0xaa⟩]
def fvChunk3 : List SymOp := [.jumpdest, .push1 ⟨0x88⟩, .mstore, .push2 ⟨0x29f1⟩, .push1 ⟨0xd8⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0xec⟩, .shr, .and, .push2 ⟨0x400⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk4 : List SymOp := [.jumpdest, .push1 ⟨0x9a⟩, .mstore, .push2 ⟨0x2a0e⟩, .push2 ⟨0x19e⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0xe2⟩, .shr, .and, .push2 ⟨0x800⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk5 : List SymOp := [.jumpdest, .push1 ⟨0xac⟩, .mstore, .push2 ⟨0x2a2b⟩, .push2 ⟨0x264⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0xd8⟩, .shr, .and, .push2 ⟨0xc00⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk6 : List SymOp := [.jumpdest, .push1 ⟨0xbe⟩, .mstore, .push2 ⟨0x2a48⟩, .push2 ⟨0x32a⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0xce⟩, .shr, .and, .push2 ⟨0x1000⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk7 : List SymOp := [.jumpdest, .push1 ⟨0xd0⟩, .mstore, .push2 ⟨0x2a65⟩, .push2 ⟨0x3f0⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0xc4⟩, .shr, .and, .push2 ⟨0x1400⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk8 : List SymOp := [.jumpdest, .push1 ⟨0xe2⟩, .mstore, .push2 ⟨0x2a82⟩, .push2 ⟨0x4b6⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0xba⟩, .shr, .and, .push2 ⟨0x1800⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk9 : List SymOp := [.jumpdest, .push1 ⟨0xf4⟩, .mstore, .push2 ⟨0x2a9f⟩, .push2 ⟨0x57c⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0xb0⟩, .shr, .and, .push2 ⟨0x1c00⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk10 : List SymOp := [.jumpdest, .push2 ⟨0x106⟩, .mstore, .push2 ⟨0x2abd⟩, .push2 ⟨0x642⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0xa6⟩, .shr, .and, .push2 ⟨0x2000⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk11 : List SymOp := [.jumpdest, .push2 ⟨0x118⟩, .mstore, .push2 ⟨0x2adb⟩, .push2 ⟨0x708⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0x9c⟩, .shr, .and, .push2 ⟨0x2400⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk12 : List SymOp := [.jumpdest, .push2 ⟨0x12a⟩, .mstore, .push2 ⟨0x2af9⟩, .push2 ⟨0x7ce⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0x92⟩, .shr, .and, .push2 ⟨0x2800⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk13 : List SymOp := [.jumpdest, .push2 ⟨0x13c⟩, .mstore, .push2 ⟨0x2b17⟩, .push2 ⟨0x894⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0x88⟩, .shr, .and, .push2 ⟨0x2c00⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk14 : List SymOp := [.jumpdest, .push2 ⟨0x14e⟩, .mstore, .push2 ⟨0x2b35⟩, .push2 ⟨0x95a⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0x7e⟩, .shr, .and, .push2 ⟨0x3000⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk15 : List SymOp := [.jumpdest, .push2 ⟨0x160⟩, .mstore, .push2 ⟨0x2b53⟩, .push2 ⟨0xa20⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0x74⟩, .shr, .and, .push2 ⟨0x3400⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk16 : List SymOp := [.jumpdest, .push2 ⟨0x172⟩, .mstore, .push2 ⟨0x2b71⟩, .push2 ⟨0xae6⟩, .dup 8, .add, .dup 3, .push2 ⟨0x3ff⟩, .dup 13, .push1 ⟨0x6a⟩, .shr, .and, .push2 ⟨0x3800⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk17 : List SymOp := [.jumpdest, .push2 ⟨0x184⟩, .mstore, .push2 ⟨0xbac⟩, .dup 7, .add, .swap 1, .push2 ⟨0x3ff⟩, .dup 11, .push1 ⟨0x60⟩, .shr, .and, .push2 ⟨0x3c00⟩, .or, .push2 ⟨0xaa⟩]
def fvChunk18 : List SymOp := [.jumpdest, .push2 ⟨0x196⟩, .mstore, .push2 ⟨0x148⟩, .push1 ⟨0x60⟩, .keccak256, .push2 ⟨0xc72⟩, .dup 6, .add, .swap 1, .push2 ⟨0x19f2⟩]
def fvChunk19 : List SymOp := [.jumpdest, .iszero, .push2 ⟨0x2d00⟩]
def fvChunk20 : List SymOp := [.push13 ⟨0x2000000000000000000000000⟩, .push2 ⟨0x2bcd⟩, .swap 3, .or, .swap 1, .push2 ⟨0xefe⟩, .dup 5, .add, .swap 1, .push1 ⟨0x1f⟩, .dup 9, .push1 ⟨0x40⟩, .shr, .and, .swap 1, .push2 ⟨0x228e⟩]
def fvChunk21 : List SymOp := [.jumpdest, .push2 ⟨0x2c1e⟩, .push16 ⟨0x3ffff00000000000000000000000000⟩, .dup 7, .push1 ⟨0x1b⟩, .shl, .and, .dup 5, .or, .swap 2, .push22 ⟨0x1000000000000000000000000000000000000000000⟩, .push9 ⟨0x1f0000000000000000⟩, .dup 9, .push1 ⟨0x8⟩, .shr, .and, .dup 5, .or, .or, .swap 1, .push2 ⟨0xf58⟩, .dup 6, .add, .swap 1, .push2 ⟨0x19f2⟩]
def fvChunk22 : List SymOp := [.jumpdest, .swap 2, .swap 1, .swap 2, .iszero, .push2 ⟨0x2d00⟩]
def fvChunk23 : List SymOp := [.push2 ⟨0x2c91⟩, .swap 2, .push22 ⟨0x1000000000000000002000000000000000000000000⟩, .push2 ⟨0x2c5a⟩, .swap 3, .or, .swap 1, .push2 ⟨0x11e4⟩, .dup 6, .add, .swap 1, .push1 ⟨0x1f⟩, .dup 10, .push1 ⟨0x48⟩, .shr, .and, .swap 1, .push2 ⟨0x228e⟩]
def fvChunk24 : List SymOp := [.jumpdest, .push22 ⟨0x2000000000000000000000000000000000000000000⟩, .push11 ⟨0x3ffff0000000000000000⟩, .dup 8, .push1 ⟨0xd⟩, .shr, .and, .dup 6, .or, .or, .swap 1, .push2 ⟨0x123e⟩, .dup 5, .add, .swap 1, .push2 ⟨0x19f2⟩]
def fvChunk25 : List SymOp := [.jumpdest, .swap 5, .swap 1, .swap 5, .iszero, .push2 ⟨0x2d00⟩]
def fvChunk26 : List SymOp := [.push32 ⟨0xffffffffffffffffffffffffffffffffffff0000000000000000000000000000⟩, .swap 5, .push3 ⟨0x3ffff⟩, .push2 ⟨0x14ca⟩, .push22 ⟨0x2000000000000000002000000000000000000000000⟩, .push2 ⟨0x2ceb⟩, .swap 7, .or, .swap 5, .add, .swap 3, .push1 ⟨0x4d⟩, .shr, .and, .swap 1, .push2 ⟨0x23ec⟩]
def fvChunk27 : List SymOp := [.jumpdest, .swap 4, .push1 ⟨0x20⟩, .shl, .swap 1, .push1 ⟨0x90⟩, .shl, .or, .iszero, .swap 3, .and, .eq, .and, .push0, .mstore, .push1 ⟨0x20⟩, .push0]
def fvChunk28 : List SymOp := [.jumpdest, .push0, .dup 1, .mstore, .push1 ⟨0x20⟩, .push0]

theorem checkCode_fvChunk0 : checkCode deployedBytecode 10459 fvChunk0 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10459 fvChunk0
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10459 - funVerifyPre.size = 11 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 11 fvChunk0
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk1 : checkCode deployedBytecode 10473 fvChunk1 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10473 fvChunk1
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10473 - funVerifyPre.size = 25 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 25 fvChunk1
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk2 : checkCode deployedBytecode 10655 fvChunk2 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10655 fvChunk2
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10655 - funVerifyPre.size = 207 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 207 fvChunk2
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk3 : checkCode deployedBytecode 10709 fvChunk3 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10709 fvChunk3
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10709 - funVerifyPre.size = 261 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 261 fvChunk3
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk4 : checkCode deployedBytecode 10737 fvChunk4 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10737 fvChunk4
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10737 - funVerifyPre.size = 289 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 289 fvChunk4
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk5 : checkCode deployedBytecode 10766 fvChunk5 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10766 fvChunk5
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10766 - funVerifyPre.size = 318 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 318 fvChunk5
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk6 : checkCode deployedBytecode 10795 fvChunk6 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10795 fvChunk6
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10795 - funVerifyPre.size = 347 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 347 fvChunk6
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk7 : checkCode deployedBytecode 10824 fvChunk7 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10824 fvChunk7
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10824 - funVerifyPre.size = 376 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 376 fvChunk7
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk8 : checkCode deployedBytecode 10853 fvChunk8 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10853 fvChunk8
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10853 - funVerifyPre.size = 405 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 405 fvChunk8
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk9 : checkCode deployedBytecode 10882 fvChunk9 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10882 fvChunk9
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10882 - funVerifyPre.size = 434 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 434 fvChunk9
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk10 : checkCode deployedBytecode 10911 fvChunk10 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10911 fvChunk10
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10911 - funVerifyPre.size = 463 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 463 fvChunk10
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk11 : checkCode deployedBytecode 10941 fvChunk11 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10941 fvChunk11
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10941 - funVerifyPre.size = 493 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 493 fvChunk11
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk12 : checkCode deployedBytecode 10971 fvChunk12 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 10971 fvChunk12
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 10971 - funVerifyPre.size = 523 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 523 fvChunk12
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk13 : checkCode deployedBytecode 11001 fvChunk13 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11001 fvChunk13
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11001 - funVerifyPre.size = 553 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 553 fvChunk13
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk14 : checkCode deployedBytecode 11031 fvChunk14 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11031 fvChunk14
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11031 - funVerifyPre.size = 583 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 583 fvChunk14
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk15 : checkCode deployedBytecode 11061 fvChunk15 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11061 fvChunk15
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11061 - funVerifyPre.size = 613 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 613 fvChunk15
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk16 : checkCode deployedBytecode 11091 fvChunk16 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11091 fvChunk16
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11091 - funVerifyPre.size = 643 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 643 fvChunk16
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk17 : checkCode deployedBytecode 11121 fvChunk17 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11121 fvChunk17
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11121 - funVerifyPre.size = 673 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 673 fvChunk17
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk18 : checkCode deployedBytecode 11148 fvChunk18 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11148 fvChunk18
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11148 - funVerifyPre.size = 700 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 700 fvChunk18
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk19 : checkCode deployedBytecode 11169 fvChunk19 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11169 fvChunk19
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11169 - funVerifyPre.size = 721 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 721 fvChunk19
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk20 : checkCode deployedBytecode 11175 fvChunk20 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11175 fvChunk20
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11175 - funVerifyPre.size = 727 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 727 fvChunk20
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk21 : checkCode deployedBytecode 11213 fvChunk21 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11213 fvChunk21
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11213 - funVerifyPre.size = 765 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 765 fvChunk21
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk22 : checkCode deployedBytecode 11294 fvChunk22 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11294 fvChunk22
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11294 - funVerifyPre.size = 846 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 846 fvChunk22
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk23 : checkCode deployedBytecode 11303 fvChunk23 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11303 fvChunk23
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11303 - funVerifyPre.size = 855 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 855 fvChunk23
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk24 : checkCode deployedBytecode 11354 fvChunk24 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11354 fvChunk24
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11354 - funVerifyPre.size = 906 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 906 fvChunk24
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk25 : checkCode deployedBytecode 11409 fvChunk25 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11409 fvChunk25
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11409 - funVerifyPre.size = 961 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 961 fvChunk25
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk26 : checkCode deployedBytecode 11418 fvChunk26 = true := by
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11418 fvChunk26
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11418 - funVerifyPre.size = 970 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left funVerifySliceLit funVerifyPost 970 fvChunk26
        (by rw [FunVerifySlice.funVerifySliceLit_size]; decide) (by rw [FunVerifySlice.funVerifySliceLit_size]; decide)]
  decide

theorem checkCode_fvChunk27 : checkCode deployedBytecode 11499 fvChunk27 = true := by
  have hsz : funVerifySliceLit.size = 1088 := FunVerifySlice.funVerifySliceLit_size
  have hlt64 : funVerifySliceLit.size < 2 ^ 64 := by omega
  have hfit : ∀ (i : Nat), i < fvChunk27.length →
      1051 + blockWidth (fvChunk27.take (i + 1)) ≤ funVerifySliceLit.size := by
    intro i hi
    have hbw : blockWidth (fvChunk27.take (i + 1)) ≤ blockWidth fvChunk27 :=
      blockWidth_take_le fvChunk27 (i + 1)
    have hbwc : blockWidth fvChunk27 = 20 := by decide
    omega
  have hbyte : ∀ (i : Nat), i < fvChunk27.length →
      ∀ (byte : UInt8) (instr : Operation .EVM),
        funVerifySliceLit.get? (1051 + blockWidth (fvChunk27.take i)) = some byte →
        parseInstr byte = some instr →
        argOnNBytesOfInstr instr = 0 ∨
          1051 + blockWidth (fvChunk27.take i) + 1 + argOnNBytesOfInstr instr ≤ funVerifySliceLit.size := by
    intro i hi
    have hlen : fvChunk27.length = 17 := by decide
    rw [hlen] at hi
    by_cases hiK : i ≤ 3
    · intro byte instr hget hparse
      refine Or.inr ?_
      have hp : 1051 + blockWidth (fvChunk27.take i) ≤ 1055 := by
        have h1 : blockWidth (fvChunk27.take i) ≤ blockWidth (fvChunk27.take 3) := by
          have h2 : fvChunk27.take i = (fvChunk27.take 3).take i := by
            rw [List.take_take]
            congr 1
            omega
          rw [h2]
          exact blockWidth_take_le (fvChunk27.take 3) i
        have h3 : blockWidth (fvChunk27.take 3) = 4 := by decide
        omega
      have hw := argOnNBytesOfInstr_le instr
      omega
    · have hiK1 : 4 ≤ i := by omega
      interval_cases i
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 4) = 1056 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1056 = some 0x90 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 5) = 1057 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1057 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 6) = 1059 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1059 = some 0x1b := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 7) = 1060 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1060 = some 0x17 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 8) = 1061 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1061 = some 0x15 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 9) = 1062 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1062 = some 0x92 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 10) = 1063 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1063 = some 0x16 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 11) = 1064 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1064 = some 0x14 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 12) = 1065 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1065 = some 0x16 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 13) = 1066 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1066 = some 0x5f := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 14) = 1067 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1067 = some 0x52 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 15) = 1068 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1068 = some 0x60 := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inr (by decide)
      · intro byte instr hget hparse
        have hpos : 1051 + blockWidth (fvChunk27.take 16) = 1070 := by decide
        rw [hpos] at hget
        have hb : funVerifySliceLit.get? 1070 = some 0x5f := by decide
        rw [hb] at hget
        injection hget with h1
        rw [← h1] at hparse
        injection hparse with h2
        rw [← h2]
        exact Or.inl (by decide)
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11499 fvChunk27
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11499 - funVerifyPre.size = 1051 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left_tight funVerifySliceLit funVerifyPost hlt64 1051 fvChunk27 hfit hbyte]
  decide

theorem checkCode_fvChunk28 : checkCode deployedBytecode 11520 fvChunk28 = true := by
  have hsz : funVerifySliceLit.size = 1088 := FunVerifySlice.funVerifySliceLit_size
  have hlt64 : funVerifySliceLit.size < 2 ^ 64 := by omega
  have hfit : ∀ (i : Nat), i < fvChunk28.length →
      1072 + blockWidth (fvChunk28.take (i + 1)) ≤ funVerifySliceLit.size := by
    intro i hi
    have hbw : blockWidth (fvChunk28.take (i + 1)) ≤ blockWidth fvChunk28 :=
      blockWidth_take_le fvChunk28 (i + 1)
    have hbwc : blockWidth fvChunk28 = 7 := by decide
    omega
  have hbyte : ∀ (i : Nat), i < fvChunk28.length →
      ∀ (byte : UInt8) (instr : Operation .EVM),
        funVerifySliceLit.get? (1072 + blockWidth (fvChunk28.take i)) = some byte →
        parseInstr byte = some instr →
        argOnNBytesOfInstr instr = 0 ∨
          1072 + blockWidth (fvChunk28.take i) + 1 + argOnNBytesOfInstr instr ≤ funVerifySliceLit.size := by
    intro i hi
    have hlen : fvChunk28.length = 6 := by decide
    rw [hlen] at hi
    interval_cases i
    · intro byte instr hget hparse
      have hpos : 1072 + blockWidth (fvChunk28.take 0) = 1072 := by decide
      rw [hpos] at hget
      have hb : funVerifySliceLit.get? 1072 = some 0x5b := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inl (by decide)
    · intro byte instr hget hparse
      have hpos : 1072 + blockWidth (fvChunk28.take 1) = 1073 := by decide
      rw [hpos] at hget
      have hb : funVerifySliceLit.get? 1073 = some 0x5f := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inl (by decide)
    · intro byte instr hget hparse
      have hpos : 1072 + blockWidth (fvChunk28.take 2) = 1074 := by decide
      rw [hpos] at hget
      have hb : funVerifySliceLit.get? 1074 = some 0x80 := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inl (by decide)
    · intro byte instr hget hparse
      have hpos : 1072 + blockWidth (fvChunk28.take 3) = 1075 := by decide
      rw [hpos] at hget
      have hb : funVerifySliceLit.get? 1075 = some 0x52 := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inl (by decide)
    · intro byte instr hget hparse
      have hpos : 1072 + blockWidth (fvChunk28.take 4) = 1076 := by decide
      rw [hpos] at hget
      have hb : funVerifySliceLit.get? 1076 = some 0x60 := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inr (by decide)
    · intro byte instr hget hparse
      have hpos : 1072 + blockWidth (fvChunk28.take 5) = 1078 := by decide
      rw [hpos] at hget
      have hb : funVerifySliceLit.get? 1078 = some 0x5f := by decide
      rw [hb] at hget
      injection hget with h1
      rw [← h1] at hparse
      injection hparse with h2
      rw [← h2]
      exact Or.inl (by decide)
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [checkCode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) 11520 fvChunk28
        (by rw [funVerifyPre_size]; omega) (by decide)]
  have hpc : 11520 - funVerifyPre.size = 1072 := by rw [funVerifyPre_size]
  rw [hpc]
  rw [checkCode_append_left_tight funVerifySliceLit funVerifyPost hlt64 1072 fvChunk28 hfit hbyte]
  decide

theorem decode_fv_ctl_28e8 : decode deployedBytecode ⟨0x28e8⟩ = some (.StackMemFlow .JUMPI, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_29d4 : decode deployedBytecode ⟨0x29d4⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_29f0 : decode deployedBytecode ⟨0x29f0⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2a0d : decode deployedBytecode ⟨0x2a0d⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2a2a : decode deployedBytecode ⟨0x2a2a⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2a47 : decode deployedBytecode ⟨0x2a47⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2a64 : decode deployedBytecode ⟨0x2a64⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2a81 : decode deployedBytecode ⟨0x2a81⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2a9e : decode deployedBytecode ⟨0x2a9e⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2abc : decode deployedBytecode ⟨0x2abc⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2ada : decode deployedBytecode ⟨0x2ada⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2af8 : decode deployedBytecode ⟨0x2af8⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2b16 : decode deployedBytecode ⟨0x2b16⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2b34 : decode deployedBytecode ⟨0x2b34⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2b52 : decode deployedBytecode ⟨0x2b52⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2b70 : decode deployedBytecode ⟨0x2b70⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2b8b : decode deployedBytecode ⟨0x2b8b⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2ba0 : decode deployedBytecode ⟨0x2ba0⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2ba6 : decode deployedBytecode ⟨0x2ba6⟩ = some (.StackMemFlow .JUMPI, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2bcc : decode deployedBytecode ⟨0x2bcc⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2c1d : decode deployedBytecode ⟨0x2c1d⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2c26 : decode deployedBytecode ⟨0x2c26⟩ = some (.StackMemFlow .JUMPI, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2c59 : decode deployedBytecode ⟨0x2c59⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2c90 : decode deployedBytecode ⟨0x2c90⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2c99 : decode deployedBytecode ⟨0x2c99⟩ = some (.StackMemFlow .JUMPI, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2cea : decode deployedBytecode ⟨0x2cea⟩ = some (.StackMemFlow .JUMP, .none) := by
  rw [FunVerifySlice.decode_code_funVerify (by decide) (by decide)]
  decide

theorem decode_fv_ctl_2cff : decode deployedBytecode ⟨0x2cff⟩ = some (.System .RETURN, .none) := by
  have hsz : funVerifySliceLit.size = 1088 := FunVerifySlice.funVerifySliceLit_size
  have hlt64 : funVerifySliceLit.size < 2 ^ 64 := by omega
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x2cff⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) ⟨0x2cff⟩
        (by rw [funVerifyPre_size]; decide) hsmall]
  have hpc : (⟨0x2cff⟩ : UInt256).toNat - funVerifyPre.size = 1071 := by rw [funVerifyPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1071 : UInt256).toNat = 1071 := by
    change (BitVec.ofNat 256 1071).toNat = 1071
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1071 : UInt256).toNat < funVerifySliceLit.size := by
    rw [hpos, FunVerifySlice.funVerifySliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      funVerifySliceLit.get? (UInt256.ofNat 1071).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨ (UInt256.ofNat 1071).toNat + 1 + argOnNBytesOfInstr instr ≤ funVerifySliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : funVerifySliceLit.get? 1071 = some 0xf3 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight funVerifySliceLit funVerifyPost (UInt256.ofNat 1071) hlt hlt64 hbyte]
  decide

theorem decode_fv_ctl_2d07 : decode deployedBytecode ⟨0x2d07⟩ = some (.System .RETURN, .none) := by
  have hsz : funVerifySliceLit.size = 1088 := FunVerifySlice.funVerifySliceLit_size
  have hlt64 : funVerifySliceLit.size < 2 ^ 64 := by omega
  have hsplit := FunVerifySlice.deployedBytecode_funVerify_split
  rw [hsplit.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost = funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  have hsmall : (⟨0x2d07⟩ : UInt256).toNat + 33 < 2 ^ 64 := by decide
  rw [decode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) ⟨0x2d07⟩
        (by rw [funVerifyPre_size]; decide) hsmall]
  have hpc : (⟨0x2d07⟩ : UInt256).toNat - funVerifyPre.size = 1079 := by rw [funVerifyPre_size]; decide
  rw [hpc]
  have hpos : (UInt256.ofNat 1079 : UInt256).toNat = 1079 := by
    change (BitVec.ofNat 256 1079).toNat = 1079
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlt : (UInt256.ofNat 1079 : UInt256).toNat < funVerifySliceLit.size := by
    rw [hpos, FunVerifySlice.funVerifySliceLit_size]; omega
  have hbyte : ∀ (byte : UInt8) (instr : Operation .EVM),
      funVerifySliceLit.get? (UInt256.ofNat 1079).toNat = some byte →
      parseInstr byte = some instr →
      argOnNBytesOfInstr instr = 0 ∨ (UInt256.ofNat 1079).toNat + 1 + argOnNBytesOfInstr instr ≤ funVerifySliceLit.size := by
    intro byte instr hget hparse
    rw [hpos] at hget
    have hb : funVerifySliceLit.get? 1079 = some 0xf3 := by decide
    rw [hb] at hget
    injection hget with h1
    rw [← h1] at hparse
    injection hparse with h2
    rw [← h2]
    exact Or.inl (by decide)
  rw [decode_append_left_tight funVerifySliceLit funVerifyPost (UInt256.ofNat 1079) hlt hlt64 hbyte]
  decide

end Bridge.Subroutines.FunVerifyCheck
