import Bridge.Artifact.Bytecode
import Bridge.Subroutines.BytecodeSlice

/-!
`path18` (`0x23ec..0x28db`) lives in the chunk-aligned window `baChunk574..baChunk653`
(`path18SliceLit`, 1280 bytes at byte offset `574 * 16 = 9184`). Decoding any pc in that
window reduces to `decode path18SliceLit (pc - 9184)`.
-/

open EvmYul EvmYul.EVM Bridge.Subroutines.BytecodeSlice

namespace Bridge.Artifact.Path18Slice

theorem path18SliceLit_size : path18SliceLit.size = 1280 := by
  rw [← path18Slice_eq_lit, path18Slice_size]

theorem deployedBytecode_path18_split :
    deployedBytecode = path18Pre ++ path18SliceLit ++ path18Post ∧ path18Pre.size = 9184 :=
  _root_.Bridge.Artifact.deployedBytecode_path18_split

theorem decode_code_path18 {pc : UInt256} (h : 9184 ≤ pc.toNat) (h2 : pc.toNat + 33 ≤ 9184 + 1280) :
    decode deployedBytecode pc = decode path18SliceLit (UInt256.ofNat (pc.toNat - 9184)) := by
  have hsmall : pc.toNat + 33 < 2 ^ 64 := by omega
  rw [_root_.Bridge.Artifact.deployedBytecode_path18_split.1]
  rw [show path18Pre ++ path18SliceLit ++ path18Post =
        path18Pre ++ (path18SliceLit ++ path18Post) by
        simp only [ByteArray.append_assoc]]
  rw [decode_append_right path18Pre (path18SliceLit ++ path18Post) pc
        (by rw [path18Pre_size]; omega) hsmall,
      path18Pre_size,
      decode_append_left path18SliceLit path18Post (UInt256.ofNat (pc.toNat - 9184))
        (by
          change (BitVec.ofNat 256 (pc.toNat - 9184)).toNat + 33 ≤ path18SliceLit.size
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), path18SliceLit_size]; omega)
        (by rw [path18SliceLit_size]; omega)]

end Bridge.Artifact.Path18Slice

#print axioms Bridge.Artifact.Path18Slice.decode_code_path18
#print axioms Bridge.Artifact.Path18Slice.deployedBytecode_path18_split
#print axioms Bridge.Artifact.path18Slice_eq_lit
