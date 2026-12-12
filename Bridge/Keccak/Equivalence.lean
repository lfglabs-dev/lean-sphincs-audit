import EvmYul.FFI.ffi
import EvmYul.Specs.PureKeccak256
import Scheme.Keccak

/-!
# Structural Sponge Equivalence: `EvmYul.SpongeHash.Keccak256` = `leanSphincs.Keccak`

Proves exact definitional and structural equivalence between EVMYulLean's pure
25-lane `Keccak-f[1600]` Ethereum `Keccak-256` sponge (`EvmYul.SpongeHash.Keccak256` /
`EvmYul.Specs.pureKeccak256` / `ffi.KEC`) and `ethereum/lean-sphincs`'s literal
`leanSphincs.Keccak.keccakF1600` and `leanSphincs.Keccak.keccak256`.

Zero `sorry`, zero `ofReduceBool`, zero custom axioms.
-/

namespace Bridge.Keccak

open EvmYul.SpongeHash.Keccak256

theorem keccakRC_eq :
    EvmYul.SpongeHash.Keccak256.roundConstants = leanSphincs.Keccak.keccakRC := rfl

theorem keccakRho_eq :
    EvmYul.SpongeHash.Keccak256.keccakRho = leanSphincs.Keccak.keccakRho := rfl

theorem keccakPi_eq (i : Nat) :
    EvmYul.SpongeHash.Keccak256.keccakPi i = leanSphincs.Keccak.keccakPi i := rfl

theorem rot_eq (x : UInt64) (n : Nat) :
    EvmYul.SpongeHash.Keccak256.rot x n = leanSphincs.Keccak.rot x n := rfl

theorem linear_eq (a : KeccakState) :
    EvmYul.SpongeHash.Keccak256.linear a = leanSphincs.Keccak.linear a := rfl

theorem round_eq (a : KeccakState) (rc : UInt64) :
    EvmYul.SpongeHash.Keccak256.round a rc = leanSphincs.Keccak.round a rc := rfl

/-- Exact equality of the 24-round `Keccak-f[1600]` permutation. -/
theorem keccakF1600_eq (a : KeccakState) :
    EvmYul.SpongeHash.Keccak256.keccakF1600 a = leanSphincs.Keccak.keccakF1600 a := rfl

theorem littleEndianLane_eq (bytes : List UInt8) (i : Nat) :
    EvmYul.SpongeHash.Keccak256.littleEndianLane bytes i =
      leanSphincs.Keccak.littleEndianLane bytes i := rfl

theorem padBlock_eq (first : UInt8) (rem : List UInt8) :
    EvmYul.SpongeHash.Keccak256.padBlock first rem =
      leanSphincs.Keccak.padBlock first rem := rfl

theorem absorbBlock_eq (state : KeccakState) (block : List UInt8) :
    EvmYul.SpongeHash.Keccak256.absorbBlock state block =
      Id.run (leanSphincs.Keccak.absorbBlockWith (fun s => pure (leanSphincs.Keccak.keccakF1600 s))
        state block) := by
  unfold EvmYul.SpongeHash.Keccak256.absorbBlock leanSphincs.Keccak.absorbBlockWith
  exact keccakF1600_eq _

theorem absorb_eq (first : UInt8) :
    ∀ (wholeBlocks : Nat) (state : KeccakState) (data : List UInt8),
      EvmYul.SpongeHash.Keccak256.absorb first wholeBlocks state data =
        Id.run (leanSphincs.Keccak.absorbWith (fun s => pure (leanSphincs.Keccak.keccakF1600 s))
          first wholeBlocks state data)
  | 0, state, data => by
      unfold EvmYul.SpongeHash.Keccak256.absorb leanSphincs.Keccak.absorbWith
      exact absorbBlock_eq state (padBlock first data)
  | wholeBlocks + 1, state, data => by
      unfold EvmYul.SpongeHash.Keccak256.absorb leanSphincs.Keccak.absorbWith
      change EvmYul.SpongeHash.Keccak256.absorb first wholeBlocks
        (EvmYul.SpongeHash.Keccak256.absorbBlock state (data.take 136)) (data.drop 136) =
        Id.run (leanSphincs.Keccak.absorbWith (fun s => pure (leanSphincs.Keccak.keccakF1600 s))
          first wholeBlocks
          (Id.run (leanSphincs.Keccak.absorbBlockWith (fun s => pure (leanSphincs.Keccak.keccakF1600 s))
            state (data.take 136)))
          (data.drop 136))
      rw [← absorbBlock_eq]
      exact absorb_eq first wholeBlocks _ _

/-- Exact equality of the 4-lane 256-bit `Keccak-256` digest. -/
theorem keccak256Digest_eq (data : List UInt8) :
    EvmYul.SpongeHash.Keccak256.keccak256Digest data = leanSphincs.Keccak.keccak256 data := by
  unfold EvmYul.SpongeHash.Keccak256.keccak256Digest leanSphincs.Keccak.keccak256
    leanSphincs.Keccak.keccak256With
  have h := absorb_eq padFirst (data.length / 136) (Vector.replicate 25 0) data
  change #v[lane (absorb padFirst (data.length / 136) (Vector.replicate 25 0) data) 0,
            lane (absorb padFirst (data.length / 136) (Vector.replicate 25 0) data) 1,
            lane (absorb padFirst (data.length / 136) (Vector.replicate 25 0) data) 2,
            lane (absorb padFirst (data.length / 136) (Vector.replicate 25 0) data) 3] =
         #v[leanSphincs.Keccak.lane (Id.run (leanSphincs.Keccak.absorbWith (fun s => pure (leanSphincs.Keccak.keccakF1600 s))
              padFirst (data.length / 136) (Vector.replicate 25 0) data)) 0,
            leanSphincs.Keccak.lane (Id.run (leanSphincs.Keccak.absorbWith (fun s => pure (leanSphincs.Keccak.keccakF1600 s))
              padFirst (data.length / 136) (Vector.replicate 25 0) data)) 1,
            leanSphincs.Keccak.lane (Id.run (leanSphincs.Keccak.absorbWith (fun s => pure (leanSphincs.Keccak.keccakF1600 s))
              padFirst (data.length / 136) (Vector.replicate 25 0) data)) 2,
            leanSphincs.Keccak.lane (Id.run (leanSphincs.Keccak.absorbWith (fun s => pure (leanSphincs.Keccak.keccakF1600 s))
              padFirst (data.length / 136) (Vector.replicate 25 0) data)) 3]
  rw [h]
  rfl

/-- Exact byte-list equality of `EvmYul.SpongeHash.Keccak256.keccak256List` and
    `leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 data)`. -/
theorem keccak256List_eq (data : List UInt8) :
    EvmYul.SpongeHash.Keccak256.keccak256List data =
      leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 data) := by
  unfold EvmYul.SpongeHash.Keccak256.keccak256List
  rw [keccak256Digest_eq]
  rfl

/-- Exact `ByteArray` equality of `EvmYul.Specs.pureKeccak256` (`= ffi.KEC`) and
    `ethereum/lean-sphincs`'s literal `leanSphincs.Keccak.keccak256`. -/
theorem pureKeccak256_eq_leanSphincs (msg : ByteArray) :
    EvmYul.Specs.pureKeccak256 msg =
      ⟨(leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 msg.data.toList)).toArray⟩ := by
  unfold EvmYul.Specs.pureKeccak256 EvmYul.SpongeHash.Keccak256.keccak256
  rw [keccak256List_eq]

/-- `ffi.KEC` equals `leanSphincs.Keccak.keccak256` for every `ByteArray`. -/
theorem ffi_KEC_eq_leanSphincs (msg : ByteArray) :
    ffi.KEC msg =
      ⟨(leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 msg.data.toList)).toArray⟩ :=
  pureKeccak256_eq_leanSphincs msg

end Bridge.Keccak
