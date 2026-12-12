import Bridge.Artifact.Bytecode
import Bridge.Subroutines.BytecodeSlice

/-!
`chain` (first half, `baChunk55..baChunk234`) lives in `chainLoSliceLit`
(2880 bytes at byte offset `55 * 16 = 880`). Decoding any pc in that
window reduces to `decode chainLoSliceLit (pc - 880)`.
-/

open EvmYul EvmYul.EVM Bridge.Subroutines.BytecodeSlice

namespace Bridge.Artifact.ChainSliceLo

theorem chainLoSliceLit_size : chainLoSliceLit.size = 2880 := by
  rw [← chainLoSlice_eq_lit, chainLoSlice_size]

theorem deployedBytecode_chainLo_split :
    deployedBytecode = chainLoPre ++ chainLoSliceLit ++ chainLoPost ∧ chainLoPre.size = 880 :=
  _root_.Bridge.Artifact.deployedBytecode_chainLo_split

theorem decode_code_chainLo {pc : UInt256} (h : 880 ≤ pc.toNat) (h2 : pc.toNat + 33 ≤ 880 + 2880) :
    decode deployedBytecode pc = decode chainLoSliceLit (UInt256.ofNat (pc.toNat - 880)) := by
  have hsmall : pc.toNat + 33 < 2 ^ 64 := by omega
  rw [_root_.Bridge.Artifact.deployedBytecode_chainLo_split.1]
  rw [show chainLoPre ++ chainLoSliceLit ++ chainLoPost =
        chainLoPre ++ (chainLoSliceLit ++ chainLoPost) by
        simp only [ByteArray.append_assoc]]
  rw [decode_append_right chainLoPre (chainLoSliceLit ++ chainLoPost) pc
        (by rw [chainLoPre_size]; omega) hsmall,
      chainLoPre_size,
      decode_append_left chainLoSliceLit chainLoPost (UInt256.ofNat (pc.toNat - 880))
        (by
          change (BitVec.ofNat 256 (pc.toNat - 880)).toNat + 33 ≤ chainLoSliceLit.size
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), chainLoSliceLit_size]; omega)
        (by rw [chainLoSliceLit_size]; omega)]

end Bridge.Artifact.ChainSliceLo

#print axioms Bridge.Artifact.ChainSliceLo.decode_code_chainLo
#print axioms Bridge.Artifact.ChainSliceLo.deployedBytecode_chainLo_split
#print axioms Bridge.Artifact.chainLoSlice_eq_lit
