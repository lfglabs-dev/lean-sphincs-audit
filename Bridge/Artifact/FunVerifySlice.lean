import Bridge.Artifact.Bytecode
import Bridge.Subroutines.BytecodeSlice

/-!
`fun_verify` (`0x28db..0x2d09`) lives in the chunk-aligned window `baChunk653..baChunk720`
(`funVerifySliceLit`, 1088 bytes at byte offset `653 * 16 = 10448`). Decoding any pc in that
window reduces to `decode funVerifySliceLit (pc - 10448)`.
-/

open EvmYul EvmYul.EVM Bridge.Subroutines.BytecodeSlice

namespace Bridge.Artifact.FunVerifySlice

theorem funVerifySliceLit_size : funVerifySliceLit.size = 1088 := by
  rw [← funVerifySlice_eq_lit, funVerifySlice_size]

theorem deployedBytecode_funVerify_split :
    deployedBytecode = funVerifyPre ++ funVerifySliceLit ++ funVerifyPost ∧ funVerifyPre.size = 10448 :=
  _root_.Bridge.Artifact.deployedBytecode_funVerify_split

theorem decode_code_funVerify {pc : UInt256} (h : 10448 ≤ pc.toNat) (h2 : pc.toNat + 33 ≤ 10448 + 1088) :
    decode deployedBytecode pc = decode funVerifySliceLit (UInt256.ofNat (pc.toNat - 10448)) := by
  have hsmall : pc.toNat + 33 < 2 ^ 64 := by omega
  rw [_root_.Bridge.Artifact.deployedBytecode_funVerify_split.1]
  rw [show funVerifyPre ++ funVerifySliceLit ++ funVerifyPost =
        funVerifyPre ++ (funVerifySliceLit ++ funVerifyPost) by
        simp only [ByteArray.append_assoc]]
  rw [decode_append_right funVerifyPre (funVerifySliceLit ++ funVerifyPost) pc
        (by rw [funVerifyPre_size]; omega) hsmall,
      funVerifyPre_size,
      decode_append_left funVerifySliceLit funVerifyPost (UInt256.ofNat (pc.toNat - 10448))
        (by
          change (BitVec.ofNat 256 (pc.toNat - 10448)).toNat + 33 ≤ funVerifySliceLit.size
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), funVerifySliceLit_size]; omega)
        (by rw [funVerifySliceLit_size]; omega)]

end Bridge.Artifact.FunVerifySlice

#print axioms Bridge.Artifact.FunVerifySlice.decode_code_funVerify
#print axioms Bridge.Artifact.FunVerifySlice.deployedBytecode_funVerify_split
#print axioms Bridge.Artifact.funVerifySlice_eq_lit
