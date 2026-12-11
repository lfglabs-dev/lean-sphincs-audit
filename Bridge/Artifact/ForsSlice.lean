import Bridge.Artifact.Bytecode
import Bridge.Subroutines.BytecodeSlice

/-!
`fors` lives in the chunk-aligned window `baChunk10..baChunk55`
(`forsSliceLit`, 736 bytes at byte offset `10 * 16 = 160`). Decoding any pc in that
window reduces to `decode forsSliceLit (pc - 160)`.
-/

open EvmYul EvmYul.EVM Bridge.Subroutines.BytecodeSlice

namespace Bridge.Artifact.ForsSlice

theorem forsSliceLit_size : forsSliceLit.size = 736 := by
  rw [← forsSlice_eq_lit, forsSlice_size]

theorem deployedBytecode_fors_split :
    deployedBytecode = forsPre ++ forsSliceLit ++ forsPost ∧ forsPre.size = 160 :=
  _root_.Bridge.Artifact.deployedBytecode_fors_split

theorem decode_code_fors {pc : UInt256} (h : 160 ≤ pc.toNat) (h2 : pc.toNat + 33 ≤ 160 + 736) :
    decode deployedBytecode pc = decode forsSliceLit (UInt256.ofNat (pc.toNat - 160)) := by
  have hsmall : pc.toNat + 33 < 2 ^ 64 := by omega
  rw [_root_.Bridge.Artifact.deployedBytecode_fors_split.1]
  rw [show forsPre ++ forsSliceLit ++ forsPost = forsPre ++ (forsSliceLit ++ forsPost) by
        simp only [ByteArray.append_assoc]]
  rw [decode_append_right forsPre (forsSliceLit ++ forsPost) pc (by rw [forsPre_size]; omega) hsmall,
      forsPre_size,
      decode_append_left forsSliceLit forsPost (UInt256.ofNat (pc.toNat - 160))
        (by
          change (BitVec.ofNat 256 (pc.toNat - 160)).toNat + 33 ≤ forsSliceLit.size
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), forsSliceLit_size]; omega)
        (by rw [forsSliceLit_size]; omega)]

end Bridge.Artifact.ForsSlice

#print axioms Bridge.Artifact.ForsSlice.decode_code_fors
#print axioms Bridge.Artifact.ForsSlice.deployedBytecode_fors_split
#print axioms Bridge.Artifact.forsSlice_eq_lit
