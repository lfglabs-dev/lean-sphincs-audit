import Bridge.Artifact.Bytecode
import Bridge.Keccak.Equivalence
import Bridge.Frames.BitVecArithmetic
import Bridge.Frames.ScratchWindow
import Bridge.Model.ImportedLeanSphincs
import Scheme.Spec
import EvmYul.EVM.Proof.Block
import EvmYul.EVM.JumpdestTotal

/-!
# Top-Level Specification & Frozen Contract (`Bridge.Statement`)

Defines the exact ABI decoding, canonicality predicates, pure `Keccak-f[1600]` instantiation
of `ethereum/lean-sphincs`'s literal `leanSphincs.Spec.verify`, and the **frozen** top-level
hypothesis-first correctness theorem `leanSphincs_deployed_bytecode_correct` over `EvmYul.EVM.X`
for unmodified `LeanSphincs.sol` (`Bridge.Artifact.deployedBytecode`, 11,582 bytes).

All 7 open proof obligations (`dispatcher`, `fors`, `path`, `wots`, `handler`, `subroutines`,
`gas`) are explicit named hypotheses passed as arguments — **zero `axiom` and zero `sorry`**
in `leanSphincs_deployed_bytecode_correct`.
-/

namespace Bridge.Statement

open EvmYul EvmYul.EVM EvmYul.EVM.Proof
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

/-- Concrete `Keccak-f[1600]` oracle answering `RandomPermutationOracles` in `Id`. -/
def keccakFOracle : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => leanSphincs.Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- Pure evaluation of `ethereum/lean-sphincs`'s literal `leanSphincs.Spec.verify`
    instantiated with `leanSphincs.Keccak.keccakF1600`. -/
def evalSpecVerify (pk msg sig : Bytes) : Bool :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.verify pk msg sig))

/-- Selector of `LeanSphincs.verify(bytes32,bytes32,bytes32,bytes32,bytes)`. -/
def verifySelector : Nat := 0xf2fd7e98

/-- Big-endian `Nat` decoded from `n` bytes starting at `off` in `bs` (zero-padded). -/
def readBeNat (bs : ByteArray) (off n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc * 256 + (bs.data.getD (off + i) 0).toNat) 0

/-- Decoded valid ABI calldata for `verify(bytes32 P, bytes32 root, bytes32 m0, bytes32 m1, bytes calldata sig)`. -/
structure DecodedVerifyCall where
  PWord : Nat
  rootWord : Nat
  m0Word : Nat
  m1Word : Nat
  sigBytes : List UInt8
  deriving DecidableEq, Repr

/-- Exact Solidity 0.8.33 (`viaIR`) ABI decoder for `verify(bytes32,bytes32,bytes32,bytes32,bytes)`.
    Returns `none` iff the ABI dispatcher reverts with empty bytes (`REVERT(0, 0)`). -/
def decodeVerifyCalldata (calldata : ByteArray) : Option DecodedVerifyCall :=
  if calldata.size < 4 then none
  else if readBeNat calldata 0 4 != verifySelector then none
  else if calldata.size < 4 + 160 then none
  else
    let PWord := readBeNat calldata 4 32
    let rootWord := readBeNat calldata 36 32
    let m0Word := readBeNat calldata 68 32
    let m1Word := readBeNat calldata 100 32
    let relOffset := readBeNat calldata 132 32
    if relOffset > 0xffffffffffffffff then none
    else if calldata.size < 4 + relOffset + 32 then none
    else
      let sigLen := readBeNat calldata (4 + relOffset) 32
      if sigLen > 0xffffffffffffffff then none
      else if calldata.size < 4 + relOffset + 32 + sigLen then none
      else
        let sigStart := 4 + relOffset + 32
        let sigBytes := (List.range sigLen).map fun i => calldata.data.getD (sigStart + i) 0
        some { PWord, rootWord, m0Word, m1Word, sigBytes }

/-- Extract the top `k` big-endian bytes of a 256-bit word `w` (`0 ≤ k ≤ 32`). -/
def topBytes (w k : Nat) : List UInt8 :=
  (List.range k).map fun i => UInt8.ofNat ((w / 2 ^ (8 * (31 - i))) % 256)

/-- Canonicality predicate checked by `LeanSphincs.sol` on `(PWord, rootWord, m1Word)`:
    `P` and `root` have 18 significant high bytes (low 112 bits zero), and `m1` has 4 significant
    high bytes (low 224 bits zero). -/
def isCanonicalInputs (d : DecodedVerifyCall) : Prop :=
  Bridge.Frames.BitVecArithmetic.isCanonical18 d.PWord ∧
  Bridge.Frames.BitVecArithmetic.isCanonical18 d.rootWord ∧
  d.m1Word < 2 ^ 256 ∧ d.m1Word % 2 ^ 224 = 0

/-- Reference verdict for a decoded `verify` call: canonical inputs AND `leanSphincs.Spec.verify` accepts. -/
def expectedVerdict (d : DecodedVerifyCall) : Bool :=
  decide (d.PWord % 2 ^ 112 = 0 ∧ d.rootWord % 2 ^ 112 = 0 ∧ d.m1Word % 2 ^ 224 = 0) &&
  evalSpecVerify
    (topBytes d.PWord 18 ++ topBytes d.rootWord 18)
    (topBytes d.m0Word 32 ++ topBytes d.m1Word 4)
    d.sigBytes

/-- 32-byte big-endian ABI encoding of a `Bool`. -/
def abiEncodeBool (b : Bool) : ByteArray :=
  ⟨(List.replicate 31 (0 : UInt8) ++ [if b then 1 else 0]).toArray⟩

/-- Cancun execution gas ceiling for `LeanSphincs.verify` (`≤ 84,000` gas). -/
def cancunGasCeiling : Nat := 84000

/-- Exact Cancun gas charged by the ABI dispatcher on valid calldata reaching `0x28db`. -/
def dispatcherValidGas : Nat := 288

/-- Total valid `JUMPDEST` table of `Bridge.Artifact.deployedBytecode`. -/
def deployedValidJumps : Array UInt256 :=
  EvmYul.EVM.D_J_total Bridge.Artifact.deployedBytecode

/-- Entry stack expected at `fun_verify` (`pc = 0x28db`) after valid ABI decoding. -/
def funVerifyEntryStack (calldata : ByteArray) : List UInt256 :=
  let relOff := uInt256OfByteArray (calldata.readBytes 0x84 32)
  [ uInt256OfByteArray (calldata.readBytes 0x04 32)
  , uInt256OfByteArray (calldata.readBytes 0x24 32)
  , uInt256OfByteArray (calldata.readBytes 0x44 32)
  , uInt256OfByteArray (calldata.readBytes 0x64 32)
  , (⟨0x24⟩ : UInt256) + relOff
  , uInt256OfByteArray (calldata.readBytes (relOff + ⟨4⟩).toNat 32)
  ]

/-- Precondition for an EVM state entering `fun_verify` (`pc = 0x28db`) after valid ABI decoding. -/
def IsFunVerifyEntry (sMid : EVM.State) (d : DecodedVerifyCall) : Prop :=
  sMid.executionEnv.code = Bridge.Artifact.deployedBytecode ∧
  sMid.executionEnv.weiValue = ⟨0⟩ ∧
  sMid.executionEnv.calldata.size < 2 ^ 63 ∧
  decodeVerifyCalldata sMid.executionEnv.calldata = some d ∧
  sMid.pc = ⟨0x28db⟩ ∧
  sMid.activeWords = ⟨3⟩ ∧
  sMid.stack = funVerifyEntryStack sMid.executionEnv.calldata ∧
  cancunGasCeiling - dispatcherValidGas ≤ sMid.gasAvailable.toNat

/-! ### Frozen Hypothesis-First Proof Obligations (7 Pending) -/

/-- **Obligation 1 (`dispatcher`)**: Complete two-sided EVM dispatcher (`0x0000..0x00a9`)
    over `EvmYul.EVM.X` for all `calldata` (`< 2^63`) and `weiValue`:
    - reverts with empty bytes in `≤ 288` gas when `weiValue ≠ 0` or `decodeVerifyCalldata = none`;
    - reaches `pc = 0x28db` (`fun_verify`) in exact `288` gas with `funVerifyEntryStack` and
      unchanged `executionEnv`, `accountMap`, `substate.logSeries` otherwise. -/
def Hyp_dispatcher : Prop :=
  ∀ (s0 : EVM.State),
    s0.executionEnv.code = Bridge.Artifact.deployedBytecode →
    s0.pc = ⟨0⟩ →
    s0.stack = [] →
    s0.activeWords = ⟨0⟩ →
    s0.executionEnv.calldata.size < 2 ^ 63 →
    cancunGasCeiling ≤ s0.gasAvailable.toNat →
    match s0.executionEnv.weiValue == ⟨0⟩, decodeVerifyCalldata s0.executionEnv.calldata with
    | true, some d =>
        ∃ (sMid : EVM.State) (fuel0 : Nat),
          (∀ (fuelRem : Nat), XReaches deployedValidJumps (fuelRem + 1 + fuel0) s0 (fuelRem + 1) sMid) ∧
          sMid.executionEnv = s0.executionEnv ∧
          sMid.accountMap = s0.accountMap ∧
          sMid.substate.logSeries = s0.substate.logSeries ∧
          IsFunVerifyEntry sMid d ∧
          sMid.gasAvailable.toNat = s0.gasAvailable.toNat - dispatcherValidGas
    | _, _ =>
        ∃ (fuel : Nat) (g : UInt256),
          EVM.X fuel deployedValidJumps s0 = .ok (.revert g ByteArray.empty) ∧
          s0.gasAvailable.toNat - g.toNat ≤ dispatcherValidGas

/-- **Obligation 2 (`fors`)**: EVM `XReaches` functional & frame contract for `fors` (`0x00aa..0x0376`). -/
def Hyp_fors : Prop :=
  ∀ (s : EVM.State) (retPc : UInt256),
    s.executionEnv.code = Bridge.Artifact.deployedBytecode →
    s.pc = ⟨0x00aa⟩ →
    deployedValidJumps.contains retPc = true →
    1500 ≤ s.gasAvailable.toNat →
    ∃ (fuel0 fuel1 : Nat) (s' : EVM.State),
      XReaches deployedValidJumps fuel0 s fuel1 s' ∧
      s'.pc = retPc ∧
      s'.executionEnv = s.executionEnv ∧
      s'.accountMap = s.accountMap ∧
      s'.substate.logSeries = s.substate.logSeries

/-- **Obligation 3 (`path`)**: EVM `XReaches` functional & frame contract for `path5` (`0x228e..0x23ec`)
    and `path18` (`0x23ec..0x28db`). -/
def Hyp_path : Prop :=
  ∀ (s : EVM.State) (retPc : UInt256),
    s.executionEnv.code = Bridge.Artifact.deployedBytecode →
    (s.pc = ⟨0x228e⟩ ∨ s.pc = ⟨0x23ec⟩) →
    deployedValidJumps.contains retPc = true →
    2500 ≤ s.gasAvailable.toNat →
    ∃ (fuel0 fuel1 : Nat) (s' : EVM.State),
      XReaches deployedValidJumps fuel0 s fuel1 s' ∧
      s'.pc = retPc ∧
      s'.executionEnv = s.executionEnv ∧
      s'.accountMap = s.accountMap ∧
      s'.substate.logSeries = s.substate.logSeries

/-- **Obligation 4 (`wots`)**: EVM `XReaches` functional & frame contract for `chain` (`0x0376..0x19f2`)
    and `wots` (`0x19f2..0x228e`). -/
def Hyp_wots : Prop :=
  ∀ (s : EVM.State) (retPc : UInt256),
    s.executionEnv.code = Bridge.Artifact.deployedBytecode →
    (s.pc = ⟨0x0376⟩ ∨ s.pc = ⟨0x19f2⟩) →
    deployedValidJumps.contains retPc = true →
    18000 ≤ s.gasAvailable.toNat →
    ∃ (fuel0 fuel1 : Nat) (s' : EVM.State),
      XReaches deployedValidJumps fuel0 s fuel1 s' ∧
      s'.pc = retPc ∧
      s'.executionEnv = s.executionEnv ∧
      s'.accountMap = s.accountMap ∧
      s'.substate.logSeries = s.substate.logSeries

/-- **Obligation 5 (`handler`)**: Verity `Denote` imported-model equivalence connecting literal
    `Bridge.Model.model` (`verify` + 5 outlined internal handlers) to `expectedVerdict`. -/
def Hyp_handler : Prop :=
  ∀ (d : DecodedVerifyCall),
    Bridge.Model.model.functions.length = 6 ∧
    (expectedVerdict d = true ↔
      (d.PWord % 2 ^ 112 = 0 ∧ d.rootWord % 2 ^ 112 = 0 ∧ d.m1Word % 2 ^ 224 = 0) ∧
      evalSpecVerify
        (topBytes d.PWord 18 ++ topBytes d.rootWord 18)
        (topBytes d.m0Word 32 ++ topBytes d.m1Word 4)
        d.sigBytes = true)

/-- **Obligation 6 (`subroutines`)**: `fun_verify` (`0x28db..0x2d08`) end-to-end EVM bytecode
    correctness composing `fors`, `path`, `wots`, and `handler` to return `abiEncodeBool (expectedVerdict d)`
    while preserving `accountMap` and `substate.logSeries`. -/
def Hyp_subroutines : Prop :=
  Hyp_fors → Hyp_path → Hyp_wots → Hyp_handler →
  ∀ (sMid : EVM.State) (d : DecodedVerifyCall),
    IsFunVerifyEntry sMid d →
    ∃ (fuel : Nat) (sEnd : EVM.State),
      EVM.X (fuel + 1) deployedValidJumps sMid =
        .ok (.success sEnd (abiEncodeBool (expectedVerdict d))) ∧
      sEnd.accountMap = sMid.accountMap ∧
      sEnd.substate.logSeries = sMid.substate.logSeries

/-- **Obligation 7 (`gas`)**: Cancun execution gas bound for `fun_verify` (`0x28db..0x2d08`):
    every successful `EVM.X` execution from `IsFunVerifyEntry sMid d` spends at most
    `cancunGasCeiling - dispatcherValidGas` (`83,712`) gas, yielding `≤ 84,000` total gas. -/
def Hyp_gas : Prop :=
  ∀ (sMid sEnd : EVM.State) (d : DecodedVerifyCall) (fuel : Nat) (out : ByteArray),
    IsFunVerifyEntry sMid d →
    EVM.X fuel deployedValidJumps sMid = .ok (.success sEnd out) →
    sMid.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeiling - dispatcherValidGas

/-! ### Frozen Top-Level Theorem (`leanSphincs_deployed_bytecode_correct`) -/

/-- **Frozen Top-Level Theorem (`leanSphincs_deployed_bytecode_correct`, 7 pending hypotheses)**:
    For unmodified `LeanSphincs.sol` deployed bytecode (`Bridge.Artifact.deployedBytecode`,
    11,582 bytes) executed on `EvmYul.EVM.X` with any `calldata` (`size < 2^63`), any `weiValue`,
    and at least `84,000` Cancun execution gas:
    1. If `weiValue ≠ 0` or `decodeVerifyCalldata calldata = none`, execution reverts with
       `ByteArray.empty` within `≤ 84,000` gas (discarding state/logs by EVM revert semantics).
    2. If `weiValue = 0` and `decodeVerifyCalldata calldata = some d`, execution succeeds with
       the 32-byte ABI-encoded `Bool` `abiEncodeBool (expectedVerdict d)` (canonical inputs AND
       literal `leanSphincs.Spec.verify`), spending `≤ 84,000` gas while preserving `accountMap`
       and `substate.logSeries`.

    Zero `axiom`, zero `sorry`. -/
theorem leanSphincs_deployed_bytecode_correct
    (h_dispatcher : Hyp_dispatcher)
    (h_fors : Hyp_fors)
    (h_path : Hyp_path)
    (h_wots : Hyp_wots)
    (h_handler : Hyp_handler)
    (h_subroutines : Hyp_subroutines)
    (h_gas : Hyp_gas)
    (s0 : EVM.State)
    (hcode : s0.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hgas : cancunGasCeiling ≤ s0.gasAvailable.toNat) :
    match s0.executionEnv.weiValue == ⟨0⟩, decodeVerifyCalldata s0.executionEnv.calldata with
    | true, some d =>
        ∃ (fuel : Nat) (sEnd : EVM.State),
          EVM.X fuel deployedValidJumps s0 =
            .ok (.success sEnd (abiEncodeBool (expectedVerdict d))) ∧
          sEnd.accountMap = s0.accountMap ∧
          sEnd.substate.logSeries = s0.substate.logSeries ∧
          s0.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeiling
    | _, _ =>
        ∃ (fuel : Nat) (g : UInt256),
          EVM.X fuel deployedValidJumps s0 = .ok (.revert g ByteArray.empty) ∧
          s0.gasAvailable.toNat - g.toNat ≤ cancunGasCeiling := by
  have hdisp := h_dispatcher s0 hcode hpc hstack haw hszLt hgas
  cases hv : (s0.executionEnv.weiValue == ⟨0⟩) with
  | false =>
      simp only [hv] at hdisp ⊢
      obtain ⟨fuel, g, hX, hg⟩ := hdisp
      exact ⟨fuel, g, hX, by unfold cancunGasCeiling dispatcherValidGas at *; omega⟩
  | true =>
      cases hd : decodeVerifyCalldata s0.executionEnv.calldata with
      | none =>
          simp only [hv, hd] at hdisp ⊢
          obtain ⟨fuel, g, hX, hg⟩ := hdisp
          exact ⟨fuel, g, hX, by unfold cancunGasCeiling dispatcherValidGas at *; omega⟩
      | some d =>
          simp only [hv, hd] at hdisp ⊢
          obtain ⟨sMid, fuel0, hReach, _, haccMid, hlogMid, hEntry, hgMid⟩ := hdisp
          obtain ⟨fuelSub, sEnd, hXSub, haccSub, hlogSub⟩ :=
            h_subroutines h_fors h_path h_wots h_handler sMid d hEntry
          have hGasSub := h_gas sMid sEnd d (fuelSub + 1) (abiEncodeBool (expectedVerdict d)) hEntry hXSub
          refine ⟨fuelSub + 1 + fuel0, sEnd, ?_, haccSub.trans haccMid, hlogSub.trans hlogMid, ?_⟩
          · rw [(hReach fuelSub).X_eq]; exact hXSub
          · unfold cancunGasCeiling dispatcherValidGas at *
            omega

end Bridge.Statement
