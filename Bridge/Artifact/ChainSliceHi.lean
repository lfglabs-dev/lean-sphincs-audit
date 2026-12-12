import Bridge.Artifact.Bytecode
import Bridge.Subroutines.BytecodeSlice

/-!
`chain` (second half, `baChunk235..baChunk414`) lives in `chainHiSliceLit`
(2880 bytes at byte offset `235 * 16 = 3760`). Decoding any pc in that
window reduces to `decode chainHiSliceLit (pc - 3760)`.
-/

open EvmYul EvmYul.EVM Bridge.Subroutines.BytecodeSlice

namespace Bridge.Artifact.ChainSliceHi

theorem chainHiSliceLit_size : chainHiSliceLit.size = 2880 := by
  rw [← chainHiSlice_eq_lit, chainHiSlice_size]

theorem deployedBytecode_chainHi_split :
    deployedBytecode = chainHiPre ++ chainHiSliceLit ++ chainHiPost ∧ chainHiPre.size = 3760 :=
  _root_.Bridge.Artifact.deployedBytecode_chainHi_split

theorem decode_code_chainHi {pc : UInt256} (h : 3760 ≤ pc.toNat) (h2 : pc.toNat + 33 ≤ 3760 + 2880) :
    decode deployedBytecode pc = decode chainHiSliceLit (UInt256.ofNat (pc.toNat - 3760)) := by
  have hsmall : pc.toNat + 33 < 2 ^ 64 := by omega
  rw [_root_.Bridge.Artifact.deployedBytecode_chainHi_split.1]
  rw [show chainHiPre ++ chainHiSliceLit ++ chainHiPost =
        chainHiPre ++ (chainHiSliceLit ++ chainHiPost) by
        simp only [ByteArray.append_assoc]]
  rw [decode_append_right chainHiPre (chainHiSliceLit ++ chainHiPost) pc
        (by rw [chainHiPre_size]; omega) hsmall,
      chainHiPre_size,
      decode_append_left chainHiSliceLit chainHiPost (UInt256.ofNat (pc.toNat - 3760))
        (by
          change (BitVec.ofNat 256 (pc.toNat - 3760)).toNat + 33 ≤ chainHiSliceLit.size
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), chainHiSliceLit_size]; omega)
        (by rw [chainHiSliceLit_size]; omega)]

end Bridge.Artifact.ChainSliceHi

#print axioms Bridge.Artifact.ChainSliceHi.decode_code_chainHi
#print axioms Bridge.Artifact.ChainSliceHi.deployedBytecode_chainHi_split
#print axioms Bridge.Artifact.chainHiSlice_eq_lit
