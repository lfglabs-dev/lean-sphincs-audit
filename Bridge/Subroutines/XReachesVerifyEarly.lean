import Bridge.Subroutines.XReachesVerifyBlocks
import Bridge.Subroutines.SymBBStepLemmas
import Bridge.Subroutines.ReadBeNatEquiv
import Bridge.Artifact.JumpDestsFull

open EvmYul EvmYul.EVM EvmYul.EVM.Proof EvmYul.EVM.Proof.Observation
open Bridge.Statement
open Bridge.Subroutines.SymBB
open Bridge.Subroutines.SymBBStepLemmas
open Bridge.Subroutines.FunVerifyCheck
open Bridge.Subroutines.XReachesVerify

set_option maxHeartbeats 400000
set_option maxRecDepth 200000

namespace Bridge.Subroutines.XReachesVerifyEarly

private theorem swap3 (a b c d : UInt256) (rest : List UInt256) :
    swapStack 3 (a :: b :: c :: d :: rest) =
      some (d :: b :: c :: a :: rest) := by
  simp [swapStack, List.set]

private theorem sub_ne_zero (a b : UInt256) (h : a ≠ b) : a - b ≠ ⟨0⟩ := by
  intro heq
  apply h
  cases a with | mk av =>
  cases b with | mk bv =>
  apply UInt256.ext
  have hbv : av - bv = BitVec.ofNat 256 0 := congrArg UInt256.toBitVec heq
  have hadd := congrArg (· + bv) hbv
  simpa using hadd

private theorem chunk0_run (env : ExecutionEnv .EVM) (w0 w1 w2 w3 w4 sig : UInt256) :
    execSymOps env
      { stack := [w0, w1, w2, w3, w4, sig], mem := dispatcherMemory, aw := 3,
        pc := 10459, gas := 0 } fvChunk0 =
      some { stack := [⟨0x2d00⟩, ⟨0x160e⟩ - sig, w2, w0, w4, w1, w3],
             mem := dispatcherMemory, aw := 3, pc := 10472, gas := 25 } := by
  simp only [fvChunk0, execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta,
    List.length_cons, List.length_nil]
  simp [swapStack_1, swapStack_2, swap3, swapStack_4, swapStack_5]

private theorem sink_run (env : ExecutionEnv .EVM) (rest : List UInt256)
    (hlen : rest.length ≤ 1022) :
    execSymOps env
      { stack := rest, mem := dispatcherMemory, aw := 3, pc := 0x2d00, gas := 0 } fvChunk28 =
      some { stack := [⟨0⟩, ⟨32⟩] ++ rest,
             mem := (⟨0⟩ : UInt256).toByteArray.write 0 dispatcherMemory 0 32,
             aw := 3, pc := 0x2d07, gas := 14 } := by
  have h1 : rest.length ≤ 1024 := by omega
  have h2 : rest.length < 1024 := by omega
  have h3 : rest.length + 1 < 1024 := by omega
  have h4 : rest.length + 1 + 1 ≤ 1024 := by omega
  have h0 : (⟨0⟩ : UInt256).toNat = 0 := by decide
  have hM : MachineState.M 3 0 32 = 3 := by decide
  simp only [fvChunk28, execSymOps_cons, execSymOps, SymOp.step, SymOp.pcDelta,
    List.length_cons, h1, h2, h3, h4, ite_true, Option.bind_some,
    List.getElem?_cons_zero, Nat.sub_self, Nat.le_refl, true_and,
    show 1 ≤ 13 by decide, h0, hM, Bridge.Subroutines.SymBBMemHelpers.memExpGas_self]
  rfl

private theorem sig_word_toNat (cd : ByteArray) (d : DecodedVerifyCall)
    (hsize : cd.size < 2 ^ 63) (hdec : decodeVerifyCalldata cd = some d) :
    (uInt256OfByteArray (cd.readBytes
      (uInt256OfByteArray (cd.readBytes 0x84 32) + ⟨4⟩).toNat 32)).toNat =
      d.sigBytes.length := by
  unfold decodeVerifyCalldata at hdec
  split at hdec
  · simp at hdec
  split at hdec
  · simp at hdec
  split at hdec
  · simp at hdec
  dsimp only at hdec
  split at hdec
  · simp at hdec
  split at hdec
  · simp at hdec
  split at hdec
  · simp at hdec
  split at hdec
  · simp at hdec
  simp only [Option.some.injEq] at hdec
  subst hdec
  rename_i _ _ _ hrel_le hrel_sz _ _
  have hrel_lt : readBeNat cd 132 32 ≤ 0xffffffffffffffff := Nat.not_lt.mp hrel_le
  have hrel_eq : (uInt256OfByteArray (cd.readBytes 0x84 32)).toNat = readBeNat cd 132 32 := by
    exact (Bridge.Subroutines.ReadBeNatEquiv.readBeNat_eq_uInt256OfByteArray_readBytes cd 132 (by decide)).symm
  have hoff_lt : readBeNat cd 132 32 + 4 < 2 ^ 64 := by
    have : 4 + readBeNat cd 132 32 + 32 ≤ cd.size := Nat.not_lt.mp hrel_sz
    omega
  have hadd_toNat : (uInt256OfByteArray (cd.readBytes 0x84 32) + (⟨4⟩ : UInt256)).toNat =
      4 + readBeNat cd 132 32 := by
    have hlt256 : (uInt256OfByteArray (cd.readBytes 0x84 32)).toNat + 4 < 2 ^ 256 := by omega
    change ((uInt256OfByteArray (cd.readBytes 0x84 32)).toBitVec + BitVec.ofNat 256 4).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hval : (uInt256OfByteArray (cd.readBytes 0x84 32)).toBitVec.toNat = readBeNat cd 132 32 := hrel_eq
    rw [hval]
    have h4mod : 4 % 2 ^ 256 = 4 := by decide
    rw [h4mod, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hadd_toNat]
  have hsig_eq := Bridge.Subroutines.ReadBeNatEquiv.readBeNat_eq_uInt256OfByteArray_readBytes
    cd (4 + readBeNat cd 132 32) (by omega)
  rw [← hsig_eq]
  simp

private theorem mstore_zero_readWithPadding :
    ((⟨0⟩ : UInt256).toByteArray.write 0 dispatcherMemory 0 32).readWithPadding 0 32 =
      abiEncodeBool false := by
  rw [ByteArray.readWithPadding_write_self_of_pad _ _ 0 32 (by decide) (by decide)
        (UInt256.size_toByteArray _) (by simp)]
  ext1
  apply Array.ext'
  rw [EvmYul.UInt256.toList_data_toByteArray]
  have h0 : (⟨0⟩ : UInt256).toNat = 0 := by decide
  rw [h0, EvmYul.toBeBytesFixed, EvmYul.toLeBytesFixed_zero]
  rfl

private theorem uint256_sub_zero (a : UInt256) : a - ⟨0⟩ = a := by
  cases a with | mk bv =>
  apply UInt256.ext
  change bv - 0#256 = bv
  simp

private theorem uint256_sub_toNat (a : UInt256) (n : Nat) (hn : n ≤ a.toNat) :
    (a - UInt256.ofNat n).toNat = a.toNat - n := by
  cases a with | mk bv =>
  change n ≤ bv.toNat at hn
  change (bv - BitVec.ofNat 256 n).toNat = bv.toNat - n
  have hbv : bv.toNat < 2 ^ 256 := bv.isLt
  have hn256 : n < 2 ^ 256 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn256]
  have h1 : 2 ^ 256 - n + bv.toNat = (bv.toNat - n) + 2 ^ 256 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem contains_of_mem {a : Array UInt256} {x : UInt256} (h : x ∈ a) :
    a.contains x = true := by
  show a.any (fun y => x == y) = true
  rw [Array.any_eq_true']
  exact ⟨x, h, BEq.rfl⟩

private theorem collectJumpdestsAux_reach_of_mem
    (c : ByteArray) (pc fuel : Nat) (acc : Array UInt256) (target : Nat)
    (hcsz : c.size < 2 ^ 256) (ht : target < 2 ^ 256)
    (hle : c.size ≤ pc + fuel)
    (hnot : UInt256.ofNat target ∉ acc)
    (hmem : UInt256.ofNat target ∈ EvmYul.EVM.collectJumpdestsAux c pc fuel acc) :
    ∃ fuel' acc', c.size ≤ target + fuel' ∧
      EvmYul.EVM.collectJumpdestsAux c pc fuel acc =
        EvmYul.EVM.collectJumpdestsAux c target fuel' acc' := by
  induction fuel generalizing pc acc with
  | zero =>
    simp [EvmYul.EVM.collectJumpdestsAux] at hmem
    exact absurd hmem hnot
  | succ fuel ih =>
    unfold EvmYul.EVM.collectJumpdestsAux at hmem
    cases hget : c.get? pc with
    | none =>
      simp [hget] at hmem
      exact absurd hmem hnot
    | some op =>
      simp only [hget] at hmem
      have hpc_lt : pc < c.size := by
        unfold ByteArray.get? at hget
        split at hget
        · assumption
        · cases hget
      by_cases hhit : (op == 0x5b) = true ∧ pc = target
      · rcases hhit with ⟨_, rfl⟩
        exact ⟨fuel + 1, acc, hle, rfl⟩
      · have hnot' : UInt256.ofNat target ∉
            (if op == 0x5b then acc.push (UInt256.ofNat pc) else acc) := by
          by_cases hop : (op == 0x5b) = true
          · simp only [hop, ↓reduceIte, Array.mem_push, not_or]
            refine ⟨hnot, ?_⟩
            intro heq
            apply hhit
            refine ⟨hop, ?_⟩
            have hval : (UInt256.ofNat target).toNat = (UInt256.ofNat pc).toNat :=
              congrArg UInt256.toNat heq
            change (BitVec.ofNat 256 target).toNat = (BitVec.ofNat 256 pc).toNat at hval
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega)] at hval
            exact hval.symm
          · simp [hop, hnot]
        have hgt : pc < EvmYul.EVM.nextPcAfterOp op pc := EvmYul.EVM.nextPcAfterOp_gt op pc
        obtain ⟨fuel', acc', hle', hstep⟩ :=
          ih (EvmYul.EVM.nextPcAfterOp op pc) _ (by omega) hnot' hmem
        refine ⟨fuel', acc', hle', ?_⟩
        rw [Bridge.Artifact.JumpDestWalkCore.collect_step_get c pc fuel acc op hget]
        exact hstep

private def pushSkip (op : UInt8) : Nat :=
  if 0x60 ≤ op ∧ op ≤ 0x7f then op.toNat - 0x60 + 1 else 0

private def scanSliceList (pc skip target : Nat) : List UInt8 → Bool
  | [] => false
  | op :: rest =>
    match skip with
    | s + 1 => scanSliceList (pc + 1) s target rest
    | 0 =>
      if op == 0x5b && pc == target then true
      else scanSliceList (pc + 1) (pushSkip op) target rest

private theorem nextPcAfterOp_eq_pushSkip (op : UInt8) (pc : Nat) :
    EvmYul.EVM.nextPcAfterOp op pc = pc + 1 + pushSkip op := by
  unfold EvmYul.EVM.nextPcAfterOp pushSkip
  split <;> omega

private theorem scanSliceList_sound
    (c : ByteArray) (pc skip target : Nat) (xs : List UInt8)
    (hxs : ∀ k (hk : k < xs.length), c.get? (pc + k) = some xs[k])
    (hscan : scanSliceList pc skip target xs = true) :
    ∀ fuel acc,
      xs.length ≤ skip + fuel →
      UInt256.ofNat target ∈ EvmYul.EVM.collectJumpdestsAux c (pc + skip) fuel acc := by
  induction xs generalizing pc skip with
  | nil =>
    simp [scanSliceList] at hscan
  | cons op rest ih =>
    have hrest : ∀ k (hk : k < rest.length), c.get? (pc + 1 + k) = some rest[k] := by
      intro k hk
      have h := hxs (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using h
    cases skip with
    | succ s =>
      simp only [scanSliceList] at hscan
      intro fuel acc hfuel
      have hpc : pc + (s + 1) = pc + 1 + s := by omega
      rw [hpc]
      exact ih (pc + 1) s hrest hscan fuel acc (by simp at hfuel; omega)
    | zero =>
      simp only [scanSliceList] at hscan
      intro fuel acc hfuel
      cases fuel with
      | zero => simp at hfuel
      | succ fuel' =>
        have hget : c.get? pc = some op := by
          have h0 := hxs 0 (by simp)
          simpa using h0
        rw [Nat.add_zero,
            Bridge.Artifact.JumpDestWalkCore.collect_step_get c pc fuel' acc op hget]
        by_cases hhit : (op == 0x5b && pc == target) = true
        · simp only [Bool.and_eq_true, beq_iff_eq] at hhit
          rcases hhit with ⟨hop, rfl⟩
          simp only [hop, beq_self_eq_true, ↓reduceIte]
          exact Bridge.Artifact.JumpDestWalkCore.collectJumpdestsAux_mem_acc _ _ _ _ (by simp)
        · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at hscan
          rw [nextPcAfterOp_eq_pushSkip]
          exact ih (pc + 1) (pushSkip op) hrest hscan fuel' _ (by simp at hfuel; omega)

private theorem fv_scan_2d00 :
    scanSliceList 10448 11 0x2d00 Bridge.Artifact.funVerifySliceLit.data.toList = true := rfl

private theorem jd_2d00 : deployedValidJumps.contains ⟨0x2d00⟩ = true := by
  have hsplit := Bridge.Artifact.FunVerifySlice.deployedBytecode_funVerify_split
  have hsz : Bridge.Artifact.deployedBytecode.size = 11582 := Bridge.Artifact.deployedBytecode_size
  have h28db : UInt256.ofNat 0x28db ∈
      EvmYul.EVM.collectJumpdestsAux Bridge.Artifact.deployedBytecode 0 11582 #[] := by
    have h := Bridge.Artifact.JumpDestsFull.jumpdest_28db
    unfold EvmYul.EVM.D_J_total EvmYul.EVM.collectJumpdests at h
    rwa [hsz] at h
  obtain ⟨fuel', acc', hle, hreach⟩ :=
    collectJumpdestsAux_reach_of_mem Bridge.Artifact.deployedBytecode 0 11582 #[] 0x28db
      (by omega) (by decide) (by omega) (by simp) h28db
  have hxs : ∀ k (hk : k < Bridge.Artifact.funVerifySliceLit.data.toList.length),
      (Bridge.Artifact.funVerifyPre ++ Bridge.Artifact.funVerifySliceLit ++ Bridge.Artifact.funVerifyPost).get?
        (10448 + k) = some Bridge.Artifact.funVerifySliceLit.data.toList[k] := by
    intro k hk
    have hklit : k < Bridge.Artifact.funVerifySliceLit.size := hk
    have hlt : 10448 + k < (Bridge.Artifact.funVerifyPre ++ Bridge.Artifact.funVerifySliceLit).size := by
      rw [ByteArray.size_append, hsplit.2]; omega
    rw [Bridge.Subroutines.BytecodeSlice.byteArray_get?_append_left _ _ _ hlt,
        Bridge.Subroutines.BytecodeSlice.byteArray_get?_append_right _ _ _ (by omega),
        hsplit.2, show 10448 + k - 10448 = k by omega]
    unfold ByteArray.get? ByteArray.get
    simp only [hklit, dite_true]
    rfl
  have hmem : UInt256.ofNat 0x2d00 ∈ EvmYul.EVM.D_J_total Bridge.Artifact.deployedBytecode := by
    unfold EvmYul.EVM.D_J_total EvmYul.EVM.collectJumpdests
    rw [hsz, hreach, hsplit.1]
    have hlen : Bridge.Artifact.funVerifySliceLit.data.toList.length = 1088 :=
      Bridge.Artifact.FunVerifySlice.funVerifySliceLit_size
    exact scanSliceList_sound _ 10448 11 0x2d00 _ hxs fv_scan_2d00 fuel' acc' (by omega)
  exact contains_of_mem hmem

private theorem X_fun_verify_bad_sigLen_aux
    (sMid : EVM.State) (w0 w1 w2 w3 w4 sig : UInt256)
    (hcode : sMid.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpcN : sMid.pc = ⟨10459⟩)
    (haw : sMid.activeWords = ⟨3⟩)
    (hmem : sMid.memory = dispatcherMemory)
    (hst6 : sMid.stack = [w0, w1, w2, w3, w4, sig])
    (hgas : cancunGasCeiling - dispatcherValidGas ≤ sMid.gasAvailable.toNat)
    (hsig : sig ≠ ⟨5646⟩) :
    ∃ (fuel : Nat) (sEnd : EVM.State),
      EVM.X fuel deployedValidJumps sMid =
        .ok (.success sEnd (abiEncodeBool false)) ∧
      sMid.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤
        cancunGasCeiling - dispatcherValidGas ∧
      sEnd.accountMap = sMid.accountMap ∧
      sEnd.substate.logSeries = sMid.substate.logSeries := by
  have hjd := jd_2d00
  have hgas_lo : 49 ≤ sMid.gasAvailable.toNat := by
    unfold cancunGasCeiling dispatcherValidGas at hgas; omega
  have hrun := chunk0_run sMid.executionEnv w0 w1 w2 w3 w4 sig
  set rest0 : List UInt256 := [w2, w0, w4, w1, w3]
  set st1 : SymState :=
    { stack := ⟨0x2d00⟩ :: (⟨0x160e⟩ - sig) :: rest0,
      mem := dispatcherMemory, aw := 3, pc := 10472, gas := 25 }
  have hreach0 := runChunk0 (V := deployedValidJumps) (fuel := 8) (st' := st1) hcode hpcN
    (by
      have haw0 : sMid.activeWords.toNat = 3 := by rw [haw]; decide
      have hpc0 : sMid.pc.toNat = 10459 := by rw [hpcN]; decide
      rw [haw0, hmem, hst6, hpc0]
      exact hrun)
    (by dsimp [st1]; omega) (by dsimp [st1]; omega) (by dsimp [st1]; omega)
  set s1 := fvPost sMid st1 fvChunk0
  have hgas1 : s1.gasAvailable.toNat = sMid.gasAvailable.toNat - 25 :=
    uint256_sub_toNat sMid.gasAvailable 25 (by omega)
  have hreachJ := site_28e8_taken deployedValidJumps 7 s1 (⟨0x160e⟩ - sig) rest0
    hcode
    (by change UInt256.ofNat 10472 = ⟨0x28e8⟩; decide)
    rfl
    (sub_ne_zero ⟨0x160e⟩ sig (Ne.symm hsig))
    hjd
    (by simp [rest0])
    (by rw [hgas1]; omega)
  let s2 := jumpiPost s1 ⟨0x2d00⟩ rest0
  have hgas2 : s2.gasAvailable.toNat = sMid.gasAvailable.toNat - 35 := by
    have h10 : s2.gasAvailable.toNat = s1.gasAvailable.toNat - 10 :=
      uint256_sub_toNat s1.gasAvailable 10 (by rw [hgas1]; omega)
    omega
  have hrunS := sink_run s2.executionEnv rest0 (by simp [rest0])
  set st3 : SymState :=
    { stack := ⟨0⟩ :: ⟨32⟩ :: rest0,
      mem := (⟨0⟩ : UInt256).toByteArray.write 0 dispatcherMemory 0 32,
      aw := 3, pc := 0x2d07, gas := 14 }
  have hreachS := early_sink_block (fuel := 1) (s := s2) (st' := st3)
    hcode
    rfl
    (by
      have hst2 : s2.stack = rest0 := rfl
      have hmem2 : s2.memory = dispatcherMemory := rfl
      have haw2 : s2.activeWords.toNat = 3 := by
        change (UInt256.ofNat 3).toNat = 3; decide
      have hpc2 : s2.pc.toNat = 0x2d00 := by
        change (⟨0x2d00⟩ : UInt256).toNat = 0x2d00; decide
      rw [hst2, hmem2, haw2, hpc2]
      exact hrunS)
    (by dsimp [st3]; rw [hgas2]; omega) (by dsimp [st3]; omega) (by dsimp [st3]; omega)
  let s3 := fvPost s2 st3 fvChunk28
  have hgas3 : s3.gasAvailable.toNat = sMid.gasAvailable.toNat - 49 := by
    have h14 : s3.gasAvailable.toNat = s2.gasAvailable.toNat - 14 :=
      uint256_sub_toNat s2.gasAvailable 14 (by rw [hgas2]; omega)
    omega
  have hX := early_sink_return (fuel := 0) (s := s3) (rest := rest0)
    hcode
    (by change UInt256.ofNat 0x2d07 = ⟨0x2d07⟩; decide)
    rfl
    (by change 1 ≤ (UInt256.ofNat 3).toNat; decide)
    (by simp [rest0])
  let sEnd := afterMachineOp 0 s3 MachineState.evmReturn ⟨0⟩ ⟨32⟩ rest0
  have h1 : EVM.X 18 deployedValidJumps sMid = .ok (.success sEnd (abiEncodeBool false)) := by
    have h0' : XReaches deployedValidJumps 18 sMid 9 s1 := hreach0
    have hJ' : XReaches deployedValidJumps 9 s1 8 s2 := hreachJ
    have hS' : XReaches deployedValidJumps 8 s2 2 s3 := hreachS
    have h012 : EVM.X 18 deployedValidJumps sMid = EVM.X 2 deployedValidJumps s3 :=
      (XReaches.trans (XReaches.trans h0' hJ') hS').X_eq
    have hX' : EVM.X 2 deployedValidJumps s3 =
        .ok (.success sEnd (s3.memory.readWithPadding 0 32)) := hX
    have hret : s3.memory.readWithPadding 0 32 = abiEncodeBool false :=
      mstore_zero_readWithPadding
    exact h012.trans (hX'.trans (congrArg (fun out => Except.ok (ExecutionResult.success sEnd out)) hret))
  have h2 : sMid.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤
      cancunGasCeiling - dispatcherValidGas := by
    have hgasEnd : sEnd.gasAvailable = s3.gasAvailable := by
      change s3.gasAvailable - ⟨0⟩ = s3.gasAvailable
      exact uint256_sub_zero s3.gasAvailable
    rw [hgasEnd, hgas3]
    unfold cancunGasCeiling dispatcherValidGas
    omega
  have h3 : sEnd.accountMap = sMid.accountMap := rfl
  have h4 : sEnd.substate.logSeries = sMid.substate.logSeries := rfl
  exact ⟨18, sEnd, h1, h2, h3, h4⟩

theorem X_fun_verify_bad_sigLen
    (sMid : EVM.State) (d : DecodedVerifyCall)
    (h : IsFunVerifyEntry sMid d) (hbad : d.sigBytes.length ≠ 5646) :
    ∃ (fuel : Nat) (sEnd : EVM.State),
      EVM.X fuel deployedValidJumps sMid =
        .ok (.success sEnd (abiEncodeBool false)) ∧
      sMid.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤
        cancunGasCeiling - dispatcherValidGas ∧
      sEnd.accountMap = sMid.accountMap ∧
      sEnd.substate.logSeries = sMid.substate.logSeries := by
  rcases h with ⟨hcode, _, hsize, hcd, hpc, haw, hstack, _, hmem, _, _, hgas⟩
  have hsig :
      uInt256OfByteArray (sMid.executionEnv.calldata.readBytes
        (uInt256OfByteArray (sMid.executionEnv.calldata.readBytes 0x84 32) + ⟨4⟩).toNat 32) ≠
        ⟨5646⟩ := by
    intro heq
    apply hbad
    have hlen := sig_word_toNat sMid.executionEnv.calldata d hsize hcd
    have h5646 : (⟨5646⟩ : UInt256).toNat = 5646 := by decide
    rw [heq, h5646] at hlen
    exact hlen.symm
  exact X_fun_verify_bad_sigLen_aux sMid _ _ _ _ _ _ hcode hpc haw hmem hstack hgas hsig

end Bridge.Subroutines.XReachesVerifyEarly
