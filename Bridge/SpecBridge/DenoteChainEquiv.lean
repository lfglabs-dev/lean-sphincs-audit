import Bridge.SpecBridge.ChainSpec
import Verity.Core.Model.ByteMemoryRoundtrip

/-!
# Compositional `Denote` Chain Step Equivalence (`Bridge.SpecBridge.DenoteChainEquiv`)

Proves:
1. `memorySliceBytes_of_coherent`: for any `PhysicalMemory.Coherent world`,
   `memorySliceBytes world.memory off size = (world.byteMemory.slice off size).map (fun b => UInt8.ofNat b.val)`.
2. `bridgeOracle_keccak_of_coherent`: `bridgeOracle.keccakMemorySlice world.memory off size`
   equals `leanSphincs.Spec.toNat (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 ...))`
   directly over `world.byteMemory.slice off size`.
3. `exec_chainStepStmts`: executing the 3-statement chain step (`mstore(39, j * 2^248); mstore(40, v);
   target := keccak256(0, 58)`) under `Denote.execStmtList` with `bridgeOracle` computes the exact
   `Keccak-256` digest of `prefix39 ++ [j.toUInt8] ++ topBytes v 18`, while preserving `[0, 39)` and
   `[0x60, ∞)` and maintaining `PhysicalMemory.Coherent`.
-/

namespace Bridge.SpecBridge.DenoteChainEquiv

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.Statement
open leanSphincs leanSphincs.Spec

/-- Helper: big-endian fold of `width` bytes is strictly below `256 ^ width`. -/
private theorem foldl_bytes_lt {width : Nat} (f : Fin width → Byte) :
    (List.ofFn f).foldl (fun acc byte => acc * 256 + byte.val) 0 < 256 ^ width := by
  induction width with
  | zero => simp
  | succ width ih =>
      rw [List.ofFn_succ_last, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hpre := ih (fun i => f i.castSucc)
      have hlast := (f (Fin.last width)).isLt
      rw [Nat.pow_succ]
      omega

/-- Helper: extracting byte `k < width` from the big-endian fold of `f : Fin width → Byte`. -/
private theorem foldl_bytes_digit {width : Nat} (f : Fin width → Byte) (k : Nat) (hk : k < width) :
    ((List.ofFn f).foldl (fun acc byte => acc * 256 + byte.val) 0 / 256 ^ (width - 1 - k)) % 256 =
      (f ⟨k, hk⟩).val := by
  induction width generalizing k with
  | zero => omega
  | succ width ih =>
      rw [List.ofFn_succ_last, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hlast := (f (Fin.last width)).isLt
      by_cases hkeq : k = width
      · subst hkeq
        simp [Fin.last]
      · have hklt : k < width := by omega
        have hexp : width + 1 - 1 - k = (width - 1 - k) + 1 := by omega
        rw [hexp, Nat.pow_succ, Nat.mul_comm (256 ^ (width - 1 - k)) 256, ← Nat.div_div_eq_div_mul]
        have hdiv :
            ((List.ofFn fun i : Fin width => f i.castSucc).foldl (fun acc byte => acc * 256 + byte.val) 0 * 256 +
              (f (Fin.last width)).val) / 256 =
            (List.ofFn fun i : Fin width => f i.castSucc).foldl (fun acc byte => acc * 256 + byte.val) 0 := by
          omega
        rw [hdiv]
        simpa [Fin.castSucc] using ih (fun i => f i.castSucc) k hklt

/-- Helper: extracting byte `k < 32` of `wordValue w` yields `w ⟨k, hk⟩`. -/
theorem wordValue_byte (w : Word) (k : Nat) (hk : k < 32) :
    ((wordValue w).val / 2 ^ (8 * (31 - k))) % 256 = (w ⟨k, hk⟩).val := by
  have hlt := foldl_bytes_lt w
  have hmod : (wordValue w).val = (List.ofFn w).foldl (fun acc byte => acc * 256 + byte.val) 0 := by
    unfold wordValue Verity.Core.Uint256.ofNat
    have h256 : 256 ^ 32 = Verity.Core.Uint256.modulus := by decide
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  have hpow : 2 ^ (8 * (31 - k)) = 256 ^ (32 - 1 - k) := by
    have h8 : (256 : Nat) = 2 ^ 8 := by decide
    rw [h8, ← Nat.pow_mul]
  rw [hpow]
  exact foldl_bytes_digit w k hk

/-- For any `PhysicalMemory.Coherent world`, `memorySliceBytes world.memory off size`
    equals the byte-list projection of `world.byteMemory.slice off size`. -/
theorem memorySliceBytes_of_coherent
    (world : Verity.ContractState) (hcoh : Coherent world) (off size : Nat) :
    memorySliceBytes world.memory off size =
      (world.byteMemory.slice off size).map (fun b => UInt8.ofNat b.val) := by
  unfold memorySliceBytes Memory.slice
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  simp only [Function.comp_apply]
  rw [hcoh (off + i / 32 * 32)]
  have hlt : i % 32 < 32 := Nat.mod_lt i (by omega)
  rw [wordValue_byte (world.byteMemory.readWord (off + i / 32 * 32)) (i % 32) hlt]
  have hidx : off + i / 32 * 32 + i % 32 = off + i := by omega
  simp only [Memory.readWord, hidx]

/-- `bridgeOracle.keccakMemorySlice` on any `Coherent` world hashes `world.byteMemory.slice`. -/
theorem bridgeOracle_keccak_of_coherent
    (world : Verity.ContractState) (hcoh : Coherent world) (off size : Nat) :
    bridgeOracle.keccakMemorySlice world.memory off size =
      leanSphincs.Spec.toNat
        (leanSphincs.Keccak.digestBytes
          (leanSphincs.Keccak.keccak256
            ((world.byteMemory.slice off size).map (fun b => UInt8.ofNat b.val)))) := by
  rw [bridgeOracle_keccakMemorySlice_eq_spec, memorySliceBytes_of_coherent world hcoh off size]

/-- `writePhysicalMemoryValue` always yields a `PhysicalMemory.Coherent` world. -/
theorem coherent_writePhysicalMemoryValue
    (world : Verity.ContractState) (off : Nat) (v : Verity.Core.Uint256) :
    Coherent (world.writePhysicalMemoryValue off v) := by
  intro addr
  unfold Verity.ContractState.writePhysicalMemoryValue Verity.ContractState.writePhysicalMemoryWord
  rw [Verity.ContractState.installPhysicalMemory_eq]

/-- `copyPhysicalMemory` always yields a `PhysicalMemory.Coherent` world. -/
theorem coherent_copyPhysicalMemory
    (world : Verity.ContractState) (src : Nat → Byte) (dst srcOff sz : Nat) :
    Coherent (world.copyPhysicalMemory src dst srcOff sz) := by
  intro addr
  unfold Verity.ContractState.copyPhysicalMemory
  rw [Verity.ContractState.installPhysicalMemory_eq]

/-- Executing `chainStepStmts j target` under `Denote.execStmtList` with `bridgeOracle`:
    writes `j * 2^248` at `39` and `v` at `40`, preserves `[0, 39)` and `[0x60, ∞)`,
    and binds `target` to `keccak256` of the resulting 58-byte slice. -/
theorem exec_chainStepStmts
    (st : DenoteState) (j v : Nat) (target : String)
    (hv : lookupValue st.bindings "v" = v)
    (hj : j * 2 ^ 248 < 2 ^ 256) :
    let w1 := st.world.writePhysicalMemoryValue 39 (Verity.Core.Uint256.ofNat (j * 2 ^ 248))
    let w2 := w1.writePhysicalMemoryValue 40 (Verity.Core.Uint256.ofNat v)
    let digest :=
      leanSphincs.Spec.toNat
        (leanSphincs.Keccak.digestBytes
          (leanSphincs.Keccak.keccak256
            ((w2.byteMemory.slice 0 58).map (fun b => UInt8.ofNat b.val))))
    execStmtList bridgeOracle [] st (chainStepStmts j target) =
      .continue { st with
        world := w2
        bindings := bindValue st.bindings target digest } := by
  intro w1 w2 digest
  have hev1 : evalExpr bridgeOracle [] st (.literal 39) = some 39 := rfl
  have hev2 : evalExpr bridgeOracle [] st (.literal (j * 2 ^ 248)) = some (wordNormalize (j * 2 ^ 248)) := rfl
  have hnormJ : wordNormalize (j * 2 ^ 248) = j * 2 ^ 248 := by
    unfold wordNormalize
    exact Nat.mod_eq_of_lt hj
  rw [hnormJ] at hev2
  have hstep1 := execStmt_mstore_of_eval bridgeOracle [] st (.literal 39) (.literal (j * 2 ^ 248))
    39 (j * 2 ^ 248) hev1 hev2
  have hcoh2 : Coherent w2 := coherent_writePhysicalMemoryValue w1 40 (Verity.Core.Uint256.ofNat v)
  have hev3 : evalExpr bridgeOracle [] { st with world := w1 } (.literal 40) = some 40 := rfl
  have hev4 : evalExpr bridgeOracle [] { st with world := w1 } (.localVar "v") = some v := by
    simp [evalExpr, hv]
  have hstep2 := execStmt_mstore_of_eval bridgeOracle [] { st with world := w1 }
    (.literal 40) (.localVar "v") 40 v hev3 hev4
  have hev5 : evalExpr bridgeOracle [] { st with world := w2 } (.keccak256 (.literal 0) (.literal 58)) =
      some digest := by
    change some (bridgeOracle.keccakMemorySlice w2.memory 0 58) = some digest
    exact congrArg some (bridgeOracle_keccak_of_coherent w2 hcoh2 0 58)
  have hstep3 := execStmt_assignVar_of_eval bridgeOracle [] { st with world := w2 }
    target (.keccak256 (.literal 0) (.literal 58)) digest hev5
  unfold chainStepStmts
  rw [execStmtList, hstep1]
  dsimp only
  rw [execStmtList, hstep2]
  dsimp only
  rw [execStmtList, hstep3]
  rfl

end Bridge.SpecBridge.DenoteChainEquiv
