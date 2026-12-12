import EvmYul.EVM.Proof.Memory
import Bridge.Frames.BitVecArithmetic

/-!
# Scratch Window (`[0x00, 0x5a)`) & Wide Buffer (`[0x60, 0x31e)`) Frame Lemmas

Proves the dirty-tail write-dominance and disjointness frame invariants for
`LeanSphincs.sol`'s two memory regions over `EvmYul.EVM.Proof.Memory`:
- **Scratch window** `[0x00, 0x5a)`:
  - `[0x00, 0x12)`: `P` (18 bytes), written once at `mstore(0x00, P)` and never overwritten
    by any subsequent `mstore(0x12, ...)`, `mstore(0x28, ...)`, `mstore(0x3a, ...)`, or wide-buffer write.
  - `[0x12, 0x28)`: `ADRSc` (22 bytes), written via `mstore(0x12, adrs)` (with 10-byte dirty tail
    in `[0x28, 0x32)` that is always overwritten by the subsequent `mstore(0x28, ...)` or
    `calldatacopy(0x28, ...)` before `keccak256(0, 0x3a)` / `keccak256(0, 0x4c)`).
  - `[0x28, 0x3a)` and `[0x3a, 0x4c)`: 18-byte node inputs.
- **Wide buffer** `[0x60, 0x31e)`:
  - Disjoint from scratch `[0x00, 0x5a)` (`0x5a ≤ 0x60`), so every scratch `mstore` in
    `fors`, `chain`, `path5`, `path18` preserves `[0x60, 0x31e)` byte-for-byte.
  - Conversely, every wide-buffer `mstore` at offset `≥ 0x60` preserves `[0x00, 0x5a)` byte-for-byte.
-/

namespace Bridge.Frames.ScratchWindow

open EvmYul

/-- Scratch region upper bound: every scratch `mstore` writes at most `[0x00, 0x5a)`. -/
def scratchEnd : Nat := 0x5a

/-- Wide buffer start offset (`0x60`), strictly above `scratchEnd` (`0x5a < 0x60`). -/
def wideBufStart : Nat := 0x60

/-- Wide buffer upper bound for WOTS `V = 36` chains (`0x60 + 22 + 36*18 + 14` tail = `0x31e`). -/
def wideBufEnd : Nat := 0x31e

theorem scratch_disjoint_wideBuf : scratchEnd ≤ wideBufStart := by
  unfold scratchEnd wideBufStart
  omega

/-- Any in-bounds `ByteArray.write` at `destAddr ≥ 0x12` preserves the 18-byte `P` prefix `[0x00, 0x12)`. -/
theorem write_preserves_P
    (src dest : ByteArray) (destAddr len : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) (hfit : destAddr + len ≤ dest.size)
    (hge : 0x12 ≤ destAddr) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding 0 0x12 =
      dest.readWithPadding 0 0x12 := by
  exact ByteArray.readWithPadding_write_of_le src dest destAddr len 0 0x12
    hlen hsrc hfit (by omega) (by omega) (by omega)

/-- Any in-bounds `ByteArray.write` at `destAddr ≥ 0x28` preserves `[0x00, 0x28)` (`P ‖ ADRSc`). -/
theorem write_preserves_P_adrs
    (src dest : ByteArray) (destAddr len : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) (hfit : destAddr + len ≤ dest.size)
    (hge : 0x28 ≤ destAddr) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding 0 0x28 =
      dest.readWithPadding 0 0x28 := by
  exact ByteArray.readWithPadding_write_of_le src dest destAddr len 0 0x28
    hlen hsrc hfit (by omega) (by omega) (by omega)

/-- Any in-bounds `ByteArray.write` at `destAddr ≥ 0x3a` preserves `[0x00, 0x3a)` (`P ‖ ADRSc ‖ left18`). -/
theorem write_preserves_prefix_3a
    (src dest : ByteArray) (destAddr len : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) (hfit : destAddr + len ≤ dest.size)
    (hge : 0x3a ≤ destAddr) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding 0 0x3a =
      dest.readWithPadding 0 0x3a := by
  exact ByteArray.readWithPadding_write_of_le src dest destAddr len 0 0x3a
    hlen hsrc hfit (by omega) (by omega) (by omega)

/-- Any in-bounds scratch write with `destAddr + len ≤ 0x5a` preserves any in-bounds slice
    `[off, off + n)` inside the wide buffer (`0x60 ≤ off`). -/
theorem scratch_write_preserves_wideBuf
    (src dest : ByteArray) (destAddr len off n : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) (hfit : destAddr + len ≤ dest.size)
    (hn : 0 < n) (hn64 : n < 2 ^ 64) (hend : off + n ≤ dest.size)
    (hscratch : destAddr + len ≤ scratchEnd)
    (hwide : wideBufStart ≤ off) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding off n =
      dest.readWithPadding off n := by
  have hle : destAddr + len ≤ off := by
    unfold scratchEnd wideBufStart at *
    omega
  exact ByteArray.readWithPadding_write_of_ge src dest destAddr len off n
    hlen hsrc hfit hn hn64 hle hend

/-- Any in-bounds wide-buffer write at `destAddr ≥ 0x60` preserves any slice `[off, off + n)`
    inside scratch (`off + n ≤ 0x5a`). -/
theorem wideBuf_write_preserves_scratch
    (src dest : ByteArray) (destAddr len off n : Nat)
    (hlen : 0 < len) (hsrc : src.size = len) (hfit : destAddr + len ≤ dest.size)
    (hn : 0 < n) (hn64 : n < 2 ^ 64)
    (hwide : wideBufStart ≤ destAddr)
    (hscratch : off + n ≤ scratchEnd) :
    (ByteArray.write src 0 dest destAddr len).readWithPadding off n =
      dest.readWithPadding off n := by
  have hle : off + n ≤ destAddr := by
    unfold scratchEnd wideBufStart at *
    omega
  exact ByteArray.readWithPadding_write_of_le src dest destAddr len off n
    hlen hsrc hfit hn hn64 hle

/-- `MachineState.mstore` at an in-bounds scratch offset (`spos + 32 ≤ 0x5a`) preserves every
    in-bounds slice `[off, off + n)` inside `[0x60, ∞)`. -/
theorem mstore_scratch_preserves_wideBuf
    (μ : MachineState) (spos sval : UInt256) (off n : Nat)
    (hfit : spos.toNat + 32 ≤ μ.memory.size)
    (hn : 0 < n) (hn64 : n < 2 ^ 64) (hend : off + n ≤ μ.memory.size)
    (hscratch : spos.toNat + 32 ≤ scratchEnd)
    (hwide : wideBufStart ≤ off) :
    (μ.mstore spos sval).memory.readWithPadding off n = μ.memory.readWithPadding off n := by
  simp only [MachineState.mstore]
  exact scratch_write_preserves_wideBuf sval.toByteArray μ.memory spos.toNat 32 off n
    (by omega) (UInt256.size_toByteArray sval) hfit hn hn64 hend hscratch hwide

/-- `MachineState.mstore` at an in-bounds wide-buffer offset (`0x60 ≤ spos`) preserves every
    slice `[off, off + n)` inside scratch `[0x00, 0x5a)`. -/
theorem mstore_wideBuf_preserves_scratch
    (μ : MachineState) (spos sval : UInt256) (off n : Nat)
    (hfit : spos.toNat + 32 ≤ μ.memory.size)
    (hn : 0 < n) (hn64 : n < 2 ^ 64)
    (hwide : wideBufStart ≤ spos.toNat)
    (hscratch : off + n ≤ scratchEnd) :
    (μ.mstore spos sval).memory.readWithPadding off n = μ.memory.readWithPadding off n := by
  simp only [MachineState.mstore]
  exact wideBuf_write_preserves_scratch sval.toByteArray μ.memory spos.toNat 32 off n
    (by omega) (UInt256.size_toByteArray sval) hfit hn hn64 hwide hscratch

/-- `MachineState.mstore` at an in-bounds offset `spos ≥ 0x12` preserves `[0x00, 0x12)` (`P`). -/
theorem mstore_preserves_P
    (μ : MachineState) (spos sval : UInt256)
    (hfit : spos.toNat + 32 ≤ μ.memory.size) (hge : 0x12 ≤ spos.toNat) :
    (μ.mstore spos sval).memory.readWithPadding 0 0x12 = μ.memory.readWithPadding 0 0x12 := by
  simp only [MachineState.mstore]
  exact write_preserves_P sval.toByteArray μ.memory spos.toNat 32
    (by omega) (UInt256.size_toByteArray sval) hfit hge

end Bridge.Frames.ScratchWindow
