import Bridge.Artifact.Bytecode
import Bridge.Subroutines.BytecodeSlice

/-!
`path5` (`0x228e..0x23ec`) lives in the chunk-aligned window `baChunk552..baChunk574`
(`path5SliceLit`, 368 bytes at byte offset `552 * 16 = 8832`). Decoding any pc in that
window reduces to `decode path5SliceLit (pc - 8832)`.
-/

open EvmYul EvmYul.EVM Bridge.Subroutines.BytecodeSlice

namespace Bridge.Artifact.Path5Slice

theorem path5SliceLit_size : path5SliceLit.size = 368 := by
  rw [← path5Slice_eq_lit, path5Slice_size]

theorem deployedBytecode_path5_split :
    deployedBytecode = path5Pre ++ path5SliceLit ++ path5Post ∧ path5Pre.size = 8832 :=
  ⟨deployedBytecode_eq_path5SliceLit_append, path5Pre_size⟩

theorem decode_code_path5 {pc : UInt256} (h : 8832 ≤ pc.toNat) (h2 : pc.toNat + 33 ≤ 8832 + 368) :
    decode deployedBytecode pc = decode path5SliceLit (UInt256.ofNat (pc.toNat - 8832)) := by
  have hsmall : pc.toNat + 33 < 2 ^ 64 := by omega
  rw [deployedBytecode_eq_path5SliceLit_append]
  rw [show path5Pre ++ path5SliceLit ++ path5Post = path5Pre ++ (path5SliceLit ++ path5Post) by
        simp only [ByteArray.append_assoc]]
  rw [decode_append_right path5Pre (path5SliceLit ++ path5Post) pc (by rw [path5Pre_size]; omega) hsmall,
      path5Pre_size,
      decode_append_left path5SliceLit path5Post (UInt256.ofNat (pc.toNat - 8832))
        (by
          change (BitVec.ofNat 256 (pc.toNat - 8832)).toNat + 33 ≤ path5SliceLit.size
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), path5SliceLit_size]; omega)
        (by rw [path5SliceLit_size]; omega)]

end Bridge.Artifact.Path5Slice

#print axioms Bridge.Artifact.Path5Slice.decode_code_path5
#print axioms Bridge.Artifact.Path5Slice.deployedBytecode_path5_split
#print axioms Bridge.Artifact.path5Slice_eq_lit
