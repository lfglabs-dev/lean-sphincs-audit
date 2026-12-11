import Bridge.Artifact.Bytecode
import Bridge.Subroutines.BytecodeSlice

/-!
`wots` (`0x19f2..0x228e`) lives in the chunk-aligned window `baChunk415..baChunk552`
(`wotsSliceLit`, 2208 bytes at byte offset `415 * 16 = 6640`). Decoding any pc in that
window reduces to `decode wotsSliceLit (pc - 6640)`.
-/

open EvmYul EvmYul.EVM Bridge.Subroutines.BytecodeSlice

namespace Bridge.Artifact.WotsSlice

theorem wotsSliceLit_size : wotsSliceLit.size = 2208 := by
  rw [← wotsSlice_eq_lit, wotsSlice_size]

theorem deployedBytecode_wots_split :
    deployedBytecode = wotsPre ++ wotsSliceLit ++ wotsPost ∧ wotsPre.size = 6640 :=
  _root_.Bridge.Artifact.deployedBytecode_wots_split

theorem decode_code_wots {pc : UInt256} (h : 6640 ≤ pc.toNat) (h2 : pc.toNat + 33 ≤ 6640 + 2208) :
    decode deployedBytecode pc = decode wotsSliceLit (UInt256.ofNat (pc.toNat - 6640)) := by
  have hsmall : pc.toNat + 33 < 2 ^ 64 := by omega
  rw [_root_.Bridge.Artifact.deployedBytecode_wots_split.1]
  rw [show wotsPre ++ wotsSliceLit ++ wotsPost =
        wotsPre ++ (wotsSliceLit ++ wotsPost) by
        simp only [ByteArray.append_assoc]]
  rw [decode_append_right wotsPre (wotsSliceLit ++ wotsPost) pc
        (by rw [wotsPre_size]; omega) hsmall,
      wotsPre_size,
      decode_append_left wotsSliceLit wotsPost (UInt256.ofNat (pc.toNat - 6640))
        (by
          change (BitVec.ofNat 256 (pc.toNat - 6640)).toNat + 33 ≤ wotsSliceLit.size
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), wotsSliceLit_size]; omega)
        (by rw [wotsSliceLit_size]; omega)]

end Bridge.Artifact.WotsSlice

#print axioms Bridge.Artifact.WotsSlice.decode_code_wots
#print axioms Bridge.Artifact.WotsSlice.deployedBytecode_wots_split
#print axioms Bridge.Artifact.wotsSlice_eq_lit
