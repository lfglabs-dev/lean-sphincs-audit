import Bridge.SpecBridge.DenotePathFull

/-!
# Full Inductive Merkle Climb `Denote` Equivalence (`Bridge.SpecBridge.DenotePathLoop`)

Connects `exec_merkleStepStmts` and `merkleStep_slice76_eq` directly to `leanSphincs.Spec.climb`
over `keccakFOracle` for arbitrary tree height `H` (instantiated at `H = 5` for `path5`,
`H = 18` for `path18`, and `H = 10` for `fors`):
1. `merkleStepWord`: pure 256-bit Keccak-256 digest of the 76-byte Merkle step buffer.
2. `topBytes_merkleStepWord_eq_evalTh`: its top 18 bytes equal `evalTh P adrs children`.
3. `iterMerkleWord`: `H`-step recursive Merkle climb over 256-bit words.
4. `evalClimb_eq_iter`: `topBytes (iterMerkleWord ...) 18 = evalClimb ...` for any sibling list `sibs`.
5. `eval_keccak76_after_merkleStep`: evaluating `Expr.keccak256 (.literal 0) (.literal 76)` after
   one Merkle step on a coherent `DenoteState` returns `some (merkleStepWord ...)`.
-/

namespace Bridge.SpecBridge.DenotePathLoop

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.SpecBridge.DenoteChainFull Bridge.SpecBridge.DenotePathEquiv
open Bridge.SpecBridge.DenotePathFull Bridge.SpecBridge.MerkleStepSpec Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- One 256-bit Merkle climb hash step matching `keccak256(0, 76)` in `LeanSphincs.sol`:
    hashes `p8 ++ topBytes adrsWord 32 ++ (if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18)`. -/
def merkleStepWord (p8 : Bytes) (adrsWord e val : Nat) (sib : Bytes) : Nat :=
  leanSphincs.Spec.toNat
    (leanSphincs.Keccak.digestBytes
      (leanSphincs.Keccak.keccak256
        (p8 ++ topBytes adrsWord 32 ++
          (if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18))))

/-- The top 18 bytes of `merkleStepWord (P.take 8) adrsWord e val sib` equal `evalTh` on
    `P`, `adrs`, and the ordered 36-byte child pair. -/
theorem topBytes_merkleStepWord_eq_evalTh
    (P : Bytes) (adrsBytes : Bytes) (adrsWord e val : Nat) (sib : Bytes)
    (hP : P ++ adrsBytes = P.take 8 ++ topBytes adrsWord 32) :
    topBytes (merkleStepWord (P.take 8) adrsWord e val sib) 18 =
      evalTh P adrsBytes (if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18) := by
  unfold merkleStepWord
  rw [topBytes_toNat_digestBytes, evalTh_eq, ← hP, List.append_assoc]

/-- Pure recursive `H`-step Merkle climb over 256-bit words using a level-indexed ADRS word
    generator `mkAdrsWord (height idx : Nat) : Nat`. -/
def iterMerkleWord (p8 : Bytes) (mkAdrsWord : Nat → Nat → Nat) :
    Nat → Nat → Nat → List Bytes → Nat
  | _, _, val, [] => val
  | height, e, val, sib :: rest =>
      let eNext := e / 2
      let nextVal := merkleStepWord p8 (mkAdrsWord (height + 1) eNext) e val sib
      iterMerkleWord p8 mkAdrsWord (height + 1) eNext nextVal rest

/-- Generalised `evalClimb` starting at arbitrary zip index `z0`. -/
theorem evalClimb_zipIdx_eq_iter
    (P : Bytes) (adrsFn : Nat → Nat → Bytes) (mkAdrsWord : Nat → Nat → Nat)
    (hadrs : ∀ h i, P ++ adrsFn h i = P.take 8 ++ topBytes (mkAdrsWord h i) 32) :
    ∀ (sibs : List Bytes) (z0 index val : Nat),
      topBytes (iterMerkleWord (P.take 8) mkAdrsWord z0 (index / 2 ^ z0) val sibs) 18 =
        Id.run (simulateQ keccakFOracle
          ((sibs.zipIdx z0).foldlM (fun value (sibling, z) =>
            th P (adrsFn (z + 1) (index / 2 ^ (z + 1)))
              (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value))
            (topBytes val 18)))
  | [], z0, index, val => by
      simp [iterMerkleWord]
  | sib :: rest, z0, index, val => by
      simp only [List.zipIdx_cons, List.foldlM_cons, simulateQ_bind]
      have hdiv : index / 2 ^ (z0 + 1) = (index / 2 ^ z0) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      set e := index / 2 ^ z0
      have hth : Id.run (simulateQ keccakFOracle
          (th P (adrsFn (z0 + 1) (index / 2 ^ (z0 + 1)))
            (if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18))) =
          topBytes (merkleStepWord (P.take 8) (mkAdrsWord (z0 + 1) (e / 2)) e val sib) 18 := by
        rw [hdiv, topBytes_merkleStepWord_eq_evalTh P _ _ e val sib (hadrs (z0 + 1) (e / 2))]
        rfl
      have hbind : ∀ (a : Bytes) (f : Bytes → Id Bytes),
          Id.run ((pure a : Id Bytes) >>= f) = Id.run (f a) := fun _ _ => rfl
      have hstep : simulateQ keccakFOracle
          (th P (adrsFn (z0 + 1) (index / 2 ^ (z0 + 1)))
            (if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18)) =
          pure (topBytes (merkleStepWord (P.take 8) (mkAdrsWord (z0 + 1) (e / 2)) e val sib) 18) := hth
      change _ = Id.run (simulateQ keccakFOracle
          (th P (adrsFn (z0 + 1) (index / 2 ^ (z0 + 1)))
            (if e % 2 = 0 then topBytes val 18 ++ sib else sib ++ topBytes val 18)) >>=
          fun next => simulateQ keccakFOracle
            ((rest.zipIdx (z0 + 1)).foldlM (fun value (sibling, z) =>
              th P (adrsFn (z + 1) (index / 2 ^ (z + 1)))
                (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) next))
      rw [hstep, hbind]
      have ih := evalClimb_zipIdx_eq_iter P adrsFn mkAdrsWord hadrs rest (z0 + 1) index
        (merkleStepWord (P.take 8) (mkAdrsWord (z0 + 1) (e / 2)) e val sib)
      rw [hdiv] at ih
      simpa [iterMerkleWord, e] using ih

/-- Top-level `evalClimb` equivalence: `topBytes (iterMerkleWord (P.take 8) mkAdrsWord 0 index val sibs) 18`
    equals `evalClimb (fun h i bs => th P (adrsFn h i) bs) (topBytes val 18) index sibs`. -/
theorem evalClimb_eq_iter
    (P : Bytes) (adrsFn : Nat → Nat → Bytes) (mkAdrsWord : Nat → Nat → Nat)
    (hadrs : ∀ h i, P ++ adrsFn h i = P.take 8 ++ topBytes (mkAdrsWord h i) 32)
    (sibs : List Bytes) (index val : Nat) :
    topBytes (iterMerkleWord (P.take 8) mkAdrsWord 0 index val sibs) 18 =
      evalClimb (fun h i bs => th P (adrsFn h i) bs) (topBytes val 18) index sibs := by
  have h := evalClimb_zipIdx_eq_iter P adrsFn mkAdrsWord hadrs sibs 0 index val
  simpa [evalClimb, leanSphincs.Spec.climb] using h

/-- Evaluating `Expr.keccak256 (.literal 0) (.literal 76)` on a coherent `DenoteState` whose
    world was produced by one Merkle climb step yields `some (merkleStepWord p8 adrsWord e val sib)`. -/
theorem eval_keccak76_after_merkleStep
    (st : DenoteState) (src : Nat → Byte) (p8 : Bytes) (e val srcOff adrsWord : Nat)
    (hp8 : (st.world.byteMemory.slice 0 8).map (fun x => UInt8.ofNat x.val) = p8) :
    let b := offsetSel e
    let w1 := st.world.writePhysicalMemoryValue b (Verity.Core.Uint256.ofNat val)
    let w2 := w1.copyPhysicalMemory src (98 - b) srcOff 18
    let w3 := w2.writePhysicalMemoryValue 8 (Verity.Core.Uint256.ofNat adrsWord)
    evalExpr bridgeOracle [] { st with world := w3 }
      (.keccak256 (.literal 0) (.literal 76)) =
      some (merkleStepWord p8 adrsWord e val (srcBytes src srcOff 18)) := by
  intro b w1 w2 w3
  have hcoh3 : Coherent w3 := coherent_writePhysicalMemoryValue w2 8 _
  change some (bridgeOracle.keccakMemorySlice w3.memory (wordNormalize 0) (wordNormalize 76)) = _
  rw [show wordNormalize 0 = 0 by rfl, show wordNormalize 76 = 76 by rfl]
  rw [bridgeOracle_keccak_of_coherent w3 hcoh3 0 76]
  have hslice := merkleStep_slice76_eq st.world src e val srcOff adrsWord
  dsimp only at hslice
  rw [hp8] at hslice
  dsimp only [w3, w2, w1, b, merkleStepWord]
  rw [hslice]

end Bridge.SpecBridge.DenotePathLoop
