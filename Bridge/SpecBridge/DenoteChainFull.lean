import Bridge.SpecBridge.DenoteChainEquiv

/-!
# Full Multi-Step `Denote` WOTS Chain Equivalence (`Bridge.SpecBridge.DenoteChainFull`)

Composes `exec_chainStepStmts` inductively over any starting step `start ≤ 15` to prove:
1. `evalChain_succ`: unfolding `evalChain P layer tree leaf i v j 15` one step at a time.
2. `exec_chainRunStmts`: executing `chainStepStmts j "v"` for `j = start, ..., 13` followed by
   `chainStepStmts 14 "h_1"` under `Denote.execStmtList` with `bridgeOracle` produces a
   `PhysicalMemory.Coherent` world preserving `[0, 39)` and `[0x60, ∞)` whose final `h_1`
   has top 18 bytes equal to `evalChain P layer tree leaf i (topBytes v 18) start 15`!
-/

namespace Bridge.SpecBridge.DenoteChainFull

open Compiler.CompilationModel Compiler.CompilationModel.Denote Compiler.CompilationModel.DenoteMemory
open Compiler.CompilationModel.PhysicalMemory
open Bridge.SpecBridge Bridge.SpecBridge.ChainSpec Bridge.SpecBridge.DenoteChainEquiv
open Bridge.Statement
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- Pure step function for a single WOTS chain hash at step `j`, operating on 32-byte digest words. -/
def chainStepWord (prefix39 : Bytes) (j v : Nat) : Nat :=
  leanSphincs.Spec.toNat
    (leanSphincs.Keccak.digestBytes
      (leanSphincs.Keccak.keccak256 (prefix39 ++ [UInt8.ofNat j] ++ topBytes v 18)))

/-- Helper: top 18 bytes of `toNat (digestBytes d)` equal `(digestBytes d).take 18`. -/
theorem topBytes_toNat_digestBytes (d : Vector UInt64 4) :
    topBytes (leanSphincs.Spec.toNat (leanSphincs.Keccak.digestBytes d)) 18 =
      (leanSphincs.Keccak.digestBytes d).take 18 := by
  have hlen32 : (leanSphincs.Keccak.digestBytes d).length = 32 := by
    have hwb : ∀ w : UInt64, (leanSphincs.Keccak.wordBytes w).length = 8 := by
      intro w; simp [leanSphincs.Keccak.wordBytes]
    simp only [leanSphincs.Keccak.digestBytes, List.length_flatMap, hwb, List.map_const',
      Vector.length_toList, List.sum_replicate, smul_eq_mul]
  have hfold_lt : ∀ (bs : Bytes), leanSphincs.Spec.toNat bs < 256 ^ bs.length := by
    intro bs
    induction bs using List.reverseRecOn with
    | nil => simp [leanSphincs.Spec.toNat]
    | append_singleton xs b ih =>
      unfold leanSphincs.Spec.toNat at ih ⊢
      rw [List.foldl_append, List.length_append, List.length_singleton, Nat.pow_succ]
      simp only [List.foldl_cons, List.foldl_nil]
      have hb : b.toNat < 256 := UInt8.toNat_lt b
      omega
  have hdigit : ∀ (bs : Bytes) (k : Nat) (hk : k < bs.length),
      (leanSphincs.Spec.toNat bs / 256 ^ (bs.length - 1 - k)) % 256 = (bs[k]'hk).toNat := by
    intro bs
    induction bs using List.reverseRecOn with
    | nil => intro k hk; simp at hk
    | append_singleton xs b ih =>
      intro k hk
      rw [List.length_append, List.length_singleton] at hk
      unfold leanSphincs.Spec.toNat at ih ⊢
      rw [List.foldl_append, List.length_append, List.length_singleton]
      simp only [List.foldl_cons, List.foldl_nil]
      have hb : b.toNat < 256 := UInt8.toNat_lt b
      by_cases hkeq : k = xs.length
      · subst hkeq
        simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.div_one,
          List.getElem_append_right (Nat.le_refl _), List.getElem_singleton]
        omega
      · have hklt : k < xs.length := by omega
        have hexp : xs.length + 1 - 1 - k = (xs.length - 1 - k) + 1 := by omega
        rw [hexp, Nat.pow_succ, Nat.mul_comm (256 ^ (xs.length - 1 - k)) 256, ← Nat.div_div_eq_div_mul]
        have hdiv : (256 * xs.foldl (fun n byte => 256 * n + byte.toNat) 0 + b.toNat) / 256 =
            xs.foldl (fun n byte => 256 * n + byte.toNat) 0 := by omega
        rw [hdiv, List.getElem_append_left hklt]
        exact ih k hklt
  apply List.ext_getElem
  · simp [topBytes, hlen32]
  · intro k hk1 hk2
    have hk18 : k < 18 := by simp [topBytes] at hk1; exact hk1
    have hk32 : k < (leanSphincs.Keccak.digestBytes d).length := by omega
    simp only [topBytes, List.getElem_map, List.getElem_range, List.getElem_take]
    have hpow : 2 ^ (8 * (31 - k)) = 256 ^ ((leanSphincs.Keccak.digestBytes d).length - 1 - k) := by
      rw [hlen32]
      have h8 : (256 : Nat) = 2 ^ 8 := by decide
      rw [h8, ← Nat.pow_mul]
    rw [hpow, hdigit _ k hk32]
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp [UInt8.ofNat]

/-- `topBytes (chainStepWord prefix39 j v) 18` equals `evalTh P (adrs ...) (topBytes v 18)`
    whenever `prefix39 ++ [UInt8.ofNat j] = P ++ adrs`. -/
theorem topBytes_chainStepWord_eq_evalTh
    (P adrsPrefix : Bytes) (j v : Nat) :
    topBytes (chainStepWord (P ++ adrsPrefix) j v) 18 =
      evalTh P (adrsPrefix ++ [UInt8.ofNat j]) (topBytes v 18) := by
  unfold chainStepWord
  rw [topBytes_toNat_digestBytes, evalTh_eq]
  simp only [List.append_assoc]

/-- The 58-byte slice `[0, 58)` after `mstore(39, j * 2^248); mstore(40, v)` equals
    `prefix39 ++ [UInt8.ofNat j] ++ topBytes v 18`. -/
theorem chainStep_slice58_eq
    (world : Verity.ContractState) (j v : Nat) (hj : j < 256) :
    let w1 := world.writePhysicalMemoryValue 39 (Verity.Core.Uint256.ofNat (j * 2 ^ 248))
    let w2 := w1.writePhysicalMemoryValue 40 (Verity.Core.Uint256.ofNat v)
    (w2.byteMemory.slice 0 58).map (fun b => UInt8.ofNat b.val) =
      (world.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) ++
        [UInt8.ofNat j] ++ topBytes v 18 := by
  intro w1 w2
  have hmem2 : w2.byteMemory =
      (world.byteMemory.writeWord 39 (valueWord (Verity.Core.Uint256.ofNat (j * 2 ^ 248)))).writeWord
        40 (valueWord (Verity.Core.Uint256.ofNat v)) := rfl
  rw [hmem2]
  set p39 := (world.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val)
  have hp39Len : p39.length = 39 := by simp [p39, Memory.slice]
  have hlen :
      ((((world.byteMemory.writeWord 39 (valueWord (Verity.Core.Uint256.ofNat (j * 2 ^ 248)))).writeWord
          40 (valueWord (Verity.Core.Uint256.ofNat v))).slice 0 58).map (fun b => UInt8.ofNat b.val)).length =
      (p39 ++ [UInt8.ofNat j] ++ topBytes v 18).length := by
    simp [Memory.slice, hp39Len, topBytes]
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have hk58 : k < 58 := by simp [Memory.slice] at hk1; exact hk1
  simp only [List.getElem_map, Memory.slice, List.getElem_range]
  by_cases hlt39 : k < 39
  · have hpres := congrArg (fun l => l[k]?) (chainStep_preserves_prefix39 world.byteMemory
      (valueWord (Verity.Core.Uint256.ofNat (j * 2 ^ 248)))
      (valueWord (Verity.Core.Uint256.ofNat v)))
    simp only [Memory.slice, List.getElem?_map, List.getElem?_range hlt39, Option.map_some,
      Option.some.injEq] at hpres
    rw [hpres]
    have hlen1 : k < p39.length := by omega
    have hlen2 : k < (p39 ++ [UInt8.ofNat j]).length := by simp [hp39Len]; omega
    rw [List.getElem_append_left hlen2, List.getElem_append_left hlen1]
    simp [p39, Memory.slice]
  · by_cases heq39 : k = 39
    · subst heq39
      rw [show (0 + 39 : Nat) = 39 by rfl, chainStep_byte39]
      have hlen2 : 39 < (p39 ++ [UInt8.ofNat j]).length := by simp [hp39Len]
      rw [List.getElem_append_left hlen2, List.getElem_append_right (by omega)]
      simp only [hp39Len, Nat.sub_self, List.getElem_singleton]
      have hb0 : (valueWord (Verity.Core.Uint256.ofNat (j * 2 ^ 248)) ⟨0, by omega⟩).val = j := by
        unfold valueWord Verity.Core.Uint256.ofNat
        dsimp only
        have hlt256 : j * 2 ^ 248 < Verity.Core.Uint256.modulus := by
          have : Verity.Core.Uint256.modulus = 256 * 2 ^ 248 := by decide
          omega
        rw [Nat.mod_eq_of_lt hlt256]
        have hpow : (256 ^ (31 - 0) : Nat) = 2 ^ 248 := by decide
        rw [hpow, Nat.mul_div_cancel _ (by positivity), Nat.mod_eq_of_lt hj]
      rw [hb0]
    · have hge40 : 40 ≤ k := by omega
      have hsub18 : k - 40 < 18 := by omega
      have hidx : 0 + k = 40 + (k - 40) := by omega
      rw [hidx, chainStep_bytes40_58 _ _ _ (k - 40) hsub18]
      have hlen1 : (p39 ++ [UInt8.ofNat j]).length = 40 := by simp [hp39Len]
      rw [List.getElem_append_right (by omega)]
      simp only [hlen1, topBytes, List.getElem_map, List.getElem_range]
      have hval : (valueWord (Verity.Core.Uint256.ofNat v) ⟨k - 40, by omega⟩).val =
          (v / 2 ^ (8 * (31 - (k - 40)))) % 256 := by
        unfold valueWord Verity.Core.Uint256.ofNat
        dsimp only
        have h256pow : 256 ^ (31 - (k - 40)) = 2 ^ (8 * (31 - (k - 40))) := by
          have h8 : (256 : Nat) = 2 ^ 8 := by decide
          rw [h8, ← Nat.pow_mul]
        rw [h256pow]
        have hpow : Verity.Core.Uint256.modulus = 2 ^ (8 * (31 - (k - 40))) * 2 ^ (8 * (k - 40 + 1)) := by
          have hsum : 8 * (31 - (k - 40)) + 8 * (k - 40 + 1) = 256 := by omega
          rw [← Nat.pow_add, hsum]; rfl
        rw [hpow, Nat.mod_mul_right_div_self]
        have h256 : 2 ^ (8 * (k - 40 + 1)) = 256 * 2 ^ (8 * (k - 40)) := by
          have : 8 * (k - 40 + 1) = 8 + 8 * (k - 40) := by omega
          rw [this, Nat.pow_add]
        rw [h256, Nat.mod_mul_right_mod]
      rw [hval]

/-- Pure iterative word-level WOTS chain from `start` for `steps` iterations. -/
def iterChainWord (prefix39 : Bytes) (v : Nat) : Nat → Nat → Nat
  | _, 0 => v
  | j, steps + 1 => iterChainWord prefix39 (chainStepWord prefix39 j v) (j + 1) steps

/-- Pure byte-level unfolding of `evalChain` over `List.range' start steps`. -/
theorem evalChain_eq_iter
    (P : Bytes) (layer tree leaf i : Nat) (v : Nat)
    (adrsPrefix : Bytes)
    (hadrs : ∀ j < 16, adrs layer tree CHAIN leaf i j = adrsPrefix ++ [UInt8.ofNat j]) :
    ∀ (start steps : Nat), start + steps ≤ 15 →
      topBytes (iterChainWord (P ++ adrsPrefix) v start steps) 18 =
        evalChain P layer tree leaf i (topBytes v 18) start (start + steps)
  | start, 0, _ => by
      simp [iterChainWord, evalChain, leanSphincs.Spec.chain]
  | start, steps + 1, hle => by
      have hrange : List.range' start (start + (steps + 1) - start) =
          start :: List.range' (start + 1) steps := by
        rw [show start + (steps + 1) - start = steps + 1 by omega]
        rfl
      unfold evalChain leanSphincs.Spec.chain
      rw [hrange, List.foldlM_cons, simulateQ_bind]
      change _ = Id.run (simulateQ keccakFOracle (th P (adrs layer tree CHAIN leaf i start) (topBytes v 18)) >>=
          fun val => simulateQ keccakFOracle ((List.range' (start + 1) steps).foldlM
            (fun value j => th P (adrs layer tree CHAIN leaf i j) value) val))
      have hth : Id.run (simulateQ keccakFOracle (th P (adrs layer tree CHAIN leaf i start) (topBytes v 18))) =
          topBytes (chainStepWord (P ++ adrsPrefix) start v) 18 := by
        rw [topBytes_chainStepWord_eq_evalTh, ← hadrs start (by omega)]
        rfl
      have hbind : ∀ (a : Bytes) (f : Bytes → Id Bytes), Id.run ((pure a : Id Bytes) >>= f) = Id.run (f a) :=
        fun _ _ => rfl
      have hstep : simulateQ keccakFOracle (th P (adrs layer tree CHAIN leaf i start) (topBytes v 18)) =
          pure (topBytes (chainStepWord (P ++ adrsPrefix) start v) 18) := hth
      rw [hstep, hbind]
      have ih := evalChain_eq_iter P layer tree leaf i (chainStepWord (P ++ adrsPrefix) start v)
        adrsPrefix hadrs (start + 1) steps (by omega)
      unfold evalChain leanSphincs.Spec.chain at ih
      rw [show start + 1 + steps - (start + 1) = steps by omega] at ih
      simpa [iterChainWord] using ih

/-- Statement sequence for `steps` consecutive WOTS chain steps starting at `j` (updating `"v"`). -/
def chainLoopStmts : Nat → Nat → List Stmt
  | _, 0 => []
  | j, steps + 1 => chainStepStmts j "v" ++ chainLoopStmts (j + 1) steps

/-- Executing `chainLoopStmts start steps` under `Denote.execStmtList` with `bridgeOracle`
    computes `iterChainWord prefix39 v start steps` in `"v"`, while preserving `[0, 39)` and
    `[0x60, ∞)` and maintaining `PhysicalMemory.Coherent`. -/
theorem exec_chainLoopStmts
    (prefix39 : Bytes) :
    ∀ (steps start v : Nat) (st : DenoteState),
      start + steps ≤ 15 →
      lookupValue st.bindings "v" = v →
      (st.world.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = prefix39 →
      ∃ wFinal : Verity.ContractState,
        execStmtList bridgeOracle [] st (chainLoopStmts start steps) =
          .continue { st with
            world := wFinal
            bindings :=
              if steps = 0 then st.bindings
              else bindValue st.bindings "v" (iterChainWord prefix39 v start steps) } ∧
        (wFinal.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = prefix39 ∧
        (∀ off n, 0x60 ≤ off → wFinal.byteMemory.slice off n = st.world.byteMemory.slice off n)
  | 0, start, v, st, _, _, hpref =>
      ⟨st.world, by simp [chainLoopStmts, execStmtList], hpref, fun _ _ _ => rfl⟩
  | steps + 1, start, v, st, hle, hv, hpref => by
      have hj256 : start < 256 := by omega
      have hjPow : start * 2 ^ 248 < 2 ^ 256 := by
        have : (2 ^ 256 : Nat) = 256 * 2 ^ 248 := by decide
        omega
      have h1 := exec_chainStepStmts st start v "v" hv hjPow
      dsimp only at h1
      set w1 := st.world.writePhysicalMemoryValue 39 (Verity.Core.Uint256.ofNat (start * 2 ^ 248))
      set w2 := w1.writePhysicalMemoryValue 40 (Verity.Core.Uint256.ofNat v)
      have hslice58 : (w2.byteMemory.slice 0 58).map (fun b => UInt8.ofNat b.val) =
          prefix39 ++ [UInt8.ofNat start] ++ topBytes v 18 := by
        rw [← hpref]
        exact chainStep_slice58_eq st.world start v hj256
      have hpref2 : (w2.byteMemory.slice 0 39).map (fun b => UInt8.ofNat b.val) = prefix39 := by
        have hp := chainStep_preserves_prefix39 st.world.byteMemory
          (valueWord (Verity.Core.Uint256.ofNat (start * 2 ^ 248)))
          (valueWord (Verity.Core.Uint256.ofNat v))
        change (((st.world.byteMemory.writeWord 39 _).writeWord 40 _).slice 0 39).map _ = prefix39
        rw [hp, hpref]
      have hwide2 : ∀ off n, 0x60 ≤ off → w2.byteMemory.slice off n = st.world.byteMemory.slice off n := by
        intro off n hwide
        exact chainStep_preserves_wideBuf st.world.byteMemory
          (valueWord (Verity.Core.Uint256.ofNat (start * 2 ^ 248)))
          (valueWord (Verity.Core.Uint256.ofNat v)) off n hwide
      let vNext := chainStepWord prefix39 start v
      let stNext := { st with world := w2, bindings := bindValue st.bindings "v" vNext }
      have hstep1 : execStmtList bridgeOracle [] st (chainStepStmts start "v") = .continue stNext := by
        simpa only [stNext, vNext, chainStepWord, hslice58] using h1
      have hvNext : lookupValue stNext.bindings "v" = vNext := by
        simp [stNext, lookupValue, bindValue]
      obtain ⟨wFinal, hrest, hprefFinal, hwideFinal⟩ :=
        exec_chainLoopStmts prefix39 steps (start + 1) vNext stNext (by omega) hvNext hpref2
      refine ⟨wFinal, ?_, hprefFinal, fun off n hwide => (hwideFinal off n hwide).trans (hwide2 off n hwide)⟩
      rw [chainLoopStmts, execStmtList_append bridgeOracle [] st stNext _ _ hstep1, hrest]
      cases steps with
      | zero =>
        simp [iterChainWord, stNext, vNext]
      | succ steps' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, stNext]
        congr 2
        have hbind : ∀ (b : List (String × Nat)) (x y : Nat),
            bindValue (bindValue b "v" x) "v" y = bindValue b "v" y := by
          intro b x y
          simp [bindValue, List.filter_filter]
        rw [hbind]
        rfl

end Bridge.SpecBridge.DenoteChainFull
