import Bridge.Artifact.Bytecode
import Bridge.Keccak.Equivalence
import Bridge.Frames.BitVecArithmetic
import Bridge.Frames.ScratchWindow
import Scheme.Spec
import EvmYul.EVM.Proof.Block
import EvmYul.EVM.JumpdestTotal

/-!
# Bytecode verification statement

An empty entry memory is essential: the dispatcher initializes the free-memory
word, but hash operations also read scratch bytes below it. Zero active words
alone do not constrain the backing bytes in this model.

Each WOTS layer runs all 36 chains before testing its checksum. Acceptance
implies that each layer passed, which bounds the total chain iterations more
tightly. Both ceilings bound consumption, not the minimum entry gas.
-/

namespace Bridge.Statement

open EvmYul EvmYul.EVM EvmYul.EVM.Proof
open leanSphincs leanSphincs.Spec leanSphincs.Model OracleComp OracleSpec

def keccakFOracle : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => leanSphincs.Keccak.keccakF1600 x
  | .inr (.inverse y) => y

def evalSpecVerify (pk msg sig : Bytes) : Bool :=
  Id.run (simulateQ keccakFOracle (leanSphincs.Spec.verify pk msg sig))

def verifySelector : Nat := 0xf2fd7e98

def readBeNat (bs : ByteArray) (off n : Nat) : Nat :=
  (List.range n).foldl (fun acc i => acc * 256 + (bs.data.getD (off + i) 0).toNat) 0

structure DecodedVerifyCall where
  PWord : Nat
  rootWord : Nat
  m0Word : Nat
  m1Word : Nat
  sigBytes : List UInt8
  deriving DecidableEq, Repr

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

def topBytes (w k : Nat) : List UInt8 :=
  (List.range k).map fun i => UInt8.ofNat ((w / 2 ^ (8 * (31 - i))) % 256)

def isCanonicalInputs (d : DecodedVerifyCall) : Prop :=
  Bridge.Frames.BitVecArithmetic.isCanonical18 d.PWord ∧
  Bridge.Frames.BitVecArithmetic.isCanonical18 d.rootWord ∧
  d.m1Word < 2 ^ 256 ∧ d.m1Word % 2 ^ 224 = 0

def expectedVerdict (d : DecodedVerifyCall) : Bool :=
  decide (d.PWord % 2 ^ 112 = 0 ∧ d.rootWord % 2 ^ 112 = 0 ∧ d.m1Word % 2 ^ 224 = 0) &&
  evalSpecVerify
    (topBytes d.PWord 18 ++ topBytes d.rootWord 18)
    (topBytes d.m0Word 32 ++ topBytes d.m1Word 4)
    d.sigBytes

def abiEncodeBool (b : Bool) : ByteArray :=
  ⟨(List.replicate 31 (0 : UInt8) ++ [if b then 1 else 0]).toArray⟩

/-- Universal worst-case Cancun execution gas ceiling over ALL inputs (valid & invalid). -/
def cancunGasCeiling : Nat := 102500

/-- Exact Cancun execution gas ceiling preserved for ALL valid signatures (`expectedVerdict d = true`). -/
def cancunGasCeilingValid : Nat := 84000

def dispatcherValidGas : Nat := 288

def deployedValidJumps : Array UInt256 :=
  EvmYul.EVM.D_J_total Bridge.Artifact.deployedBytecode

def funVerifyEntryStack (calldata : ByteArray) : List UInt256 :=
  let relOff := uInt256OfByteArray (calldata.readBytes 0x84 32)
  [ uInt256OfByteArray (calldata.readBytes 0x04 32)
  , uInt256OfByteArray (calldata.readBytes 0x24 32)
  , uInt256OfByteArray (calldata.readBytes 0x44 32)
  , uInt256OfByteArray (calldata.readBytes 0x64 32)
  , (⟨0x24⟩ : UInt256) + relOff
  , uInt256OfByteArray (calldata.readBytes (relOff + ⟨4⟩).toNat 32)
  ]

/-- Image of `MSTORE(0x40, 0x80)` on empty memory: 32 zero bytes, then `0x80`. -/
def dispatcherMemory : ByteArray :=
  (⟨0x80⟩ : UInt256).toByteArray.write 0 ByteArray.empty (⟨0x40⟩ : UInt256).toNat 32

/-- `KECCAK256`’s preimage prefix. `readWithPadding` returns these bytes even
when `activeWords = 0`. -/
def scratchPrefix (mem : ByteArray) : ByteArray :=
  mem.readWithPadding 0 0x40

def scratchPrefixZero (mem : ByteArray) : Prop :=
  scratchPrefix mem = ffi.ByteArray.zeroes ⟨0x40⟩

/-- Free-memory pointer left by the dispatcher, readable by `MLOAD` because
`activeWords ≥ 3`. -/
def freeMemWord (s : EVM.State) : Prop :=
  s.toMachineState.lookupMemory ⟨0x40⟩ = ⟨0x80⟩

def IsFunVerifyEntry (sMid : EVM.State) (d : DecodedVerifyCall) : Prop :=
  sMid.executionEnv.code = Bridge.Artifact.deployedBytecode ∧
  sMid.executionEnv.weiValue = ⟨0⟩ ∧
  sMid.executionEnv.calldata.size < 2 ^ 63 ∧
  decodeVerifyCalldata sMid.executionEnv.calldata = some d ∧
  sMid.pc = ⟨0x28db⟩ ∧
  sMid.activeWords = ⟨3⟩ ∧
  sMid.stack = funVerifyEntryStack sMid.executionEnv.calldata ∧
  sMid.stack.length < 1024 ∧
  sMid.memory = dispatcherMemory ∧
  scratchPrefixZero sMid.memory ∧
  freeMemWord sMid ∧
  cancunGasCeiling - dispatcherValidGas ≤ sMid.gasAvailable.toNat

/-- Entry of an internal call, aligned to the real EVM calling convention proved
by the five `X_*_contract` leaves (`args` on top of `retPc`, `aw ≥ minAw`,
and the gas floor). -/
def IsInternalEntry (s : EVM.State) (pc : UInt256) (retPc : UInt256) (args : List UInt256)
    (gasFloor : Nat) (minAw : Nat := 3) : Prop :=
  s.executionEnv.code = Bridge.Artifact.deployedBytecode ∧
  s.pc = pc ∧
  s.stack = args ++ [retPc] ∧
  deployedValidJumps.contains retPc = true ∧
  minAw ≤ s.activeWords.toNat ∧
  gasFloor ≤ s.gasAvailable.toNat

/-- Return of an internal call, aligned to what `X_*_contract` concludes:
the return pc, `PreservesWorld`, one returned word above the caller tail, and
a gas delta of at most `gasCeil`. -/
def IsInternalReturn (s s' : EVM.State) (retPc : UInt256) (top : Nat) (gasCeil : Nat) : Prop :=
  s'.pc = retPc ∧
  s'.executionEnv = s.executionEnv ∧
  s'.accountMap = s.accountMap ∧
  s'.substate.logSeries = s.substate.logSeries ∧
  s'.stack.head? = some ⟨top⟩ ∧
  s.gasAvailable.toNat - s'.gasAvailable.toNat ≤ gasCeil

def forsGas : Nat := 1363
def pathGas : Nat := 2313
def wotsGas : Nat := 40116

def Hyp_dispatcher : Prop :=
  ∀ (s0 : EVM.State),
    s0.executionEnv.code = Bridge.Artifact.deployedBytecode →
    s0.pc = ⟨0⟩ →
    s0.stack = [] →
    s0.activeWords = ⟨0⟩ →
    s0.memory = ByteArray.empty →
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
          g.toNat ≤ s0.gasAvailable.toNat ∧
          s0.gasAvailable.toNat - g.toNat ≤ dispatcherValidGas

def Hyp_fors : Prop :=
  ∀ (s : EVM.State) (retPc : UInt256) (t base p : UInt256),
    IsInternalEntry s ⟨0x00aa⟩ retPc [t, base, p] forsGas →
    p.toNat + 0xb4 < 2 ^ 256 →
    ∃ (fuel0 fuel1 : Nat) (s' : EVM.State) (word : Nat),
      XReaches deployedValidJumps fuel0 s fuel1 s' ∧
      IsInternalReturn s s' retPc word forsGas

def Hyp_path : Prop :=
  ∀ (s : EVM.State) (retPc : UInt256) (h0 e p base : UInt256),
    ((IsInternalEntry s ⟨0x228e⟩ retPc [h0, e, p, base] pathGas ∧ p.toNat + 0x48 < 2 ^ 256) ∨
      (IsInternalEntry s ⟨0x23ec⟩ retPc [h0, e, p, base] pathGas ∧ p.toNat + 0x132 < 2 ^ 256)) →
    ∃ (fuel0 fuel1 : Nat) (s' : EVM.State) (word : Nat),
      XReaches deployedValidJumps fuel0 s fuel1 s' ∧
      IsInternalReturn s s' retPc word pathGas

def Hyp_wots : Prop :=
  ∀ (s : EVM.State) (retPc : UInt256),
    ((∃ d v, IsInternalEntry s ⟨0x0376⟩ retPc [d, v] wotsGas) ∨
      (∃ M p base, IsInternalEntry s ⟨0x19f2⟩ retPc [M, p, base] wotsGas 25 ∧
        p.toNat + 0x27a < 2 ^ 256 ∧
        (s.memory.readWithPadding 0x60 8).data.toList = (s.memory.readWithPadding 0 8).data.toList)) →
    ∃ (fuel0 fuel1 : Nat) (s' : EVM.State) (word : Nat),
      XReaches deployedValidJumps fuel0 s fuel1 s' ∧
      IsInternalReturn s s' retPc word wotsGas

def VerifierCorrect : Prop :=
  ∀ (sMid : EVM.State) (d : DecodedVerifyCall),
    IsFunVerifyEntry sMid d →
    ∃ (fuel : Nat) (sEnd : EVM.State),
      EVM.X (fuel + 1) deployedValidJumps sMid =
        .ok (.success sEnd (abiEncodeBool (expectedVerdict d))) ∧
      sEnd.accountMap = sMid.accountMap ∧
      sEnd.substate.logSeries = sMid.substate.logSeries ∧
      sEnd.gasAvailable.toNat ≤ sMid.gasAvailable.toNat ∧
      sMid.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeiling - dispatcherValidGas ∧
      (expectedVerdict d = true →
        sMid.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeilingValid - dispatcherValidGas)

def Hyp_gas : Prop :=
  ∀ (sMid sEnd : EVM.State) (d : DecodedVerifyCall) (fuel : Nat) (out : ByteArray),
    IsFunVerifyEntry sMid d →
    EVM.X fuel deployedValidJumps sMid = .ok (.success sEnd out) →
    sMid.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeiling - dispatcherValidGas ∧
    (expectedVerdict d = true →
      sMid.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeilingValid - dispatcherValidGas)

/-- The six ABI words are exactly `funVerifyEntryStack`, so every legal entry
has room for the internal calls (`6 < 1024`, and `EVM.X` rejects
`length - δ + α > 1024`). -/
theorem entry_stack_height (s : EVM.State) (d : DecodedVerifyCall) (h : IsFunVerifyEntry s d) :
    s.stack.length = 6 ∧ s.stack.length < 1024 := by
  rcases h with ⟨_, _, _, _, _, _, hstack, hlt, _⟩
  refine ⟨?_, hlt⟩
  simp [hstack, funVerifyEntryStack]

theorem leanSphincs_deployed_bytecode_correct
    (h_dispatcher : Hyp_dispatcher)
    (verifier : VerifierCorrect)
    (s0 : EVM.State)
    (hcode : s0.executionEnv.code = Bridge.Artifact.deployedBytecode)
    (hpc : s0.pc = ⟨0⟩)
    (hstack : s0.stack = [])
    (haw : s0.activeWords = ⟨0⟩)
    (hmem : s0.memory = ByteArray.empty)
    (hszLt : s0.executionEnv.calldata.size < 2 ^ 63)
    (hgas : cancunGasCeiling ≤ s0.gasAvailable.toNat) :
    match s0.executionEnv.weiValue == ⟨0⟩, decodeVerifyCalldata s0.executionEnv.calldata with
    | true, some d =>
        ∃ (fuel : Nat) (sEnd : EVM.State),
          EVM.X fuel deployedValidJumps s0 =
            .ok (.success sEnd (abiEncodeBool (expectedVerdict d))) ∧
          sEnd.accountMap = s0.accountMap ∧
          sEnd.substate.logSeries = s0.substate.logSeries ∧
          sEnd.gasAvailable.toNat ≤ s0.gasAvailable.toNat ∧
          s0.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeiling ∧
          (expectedVerdict d = true →
            s0.gasAvailable.toNat - sEnd.gasAvailable.toNat ≤ cancunGasCeilingValid)
    | _, _ =>
        ∃ (fuel : Nat) (g : UInt256),
          EVM.X fuel deployedValidJumps s0 = .ok (.revert g ByteArray.empty) ∧
          g.toNat ≤ s0.gasAvailable.toNat ∧
          s0.gasAvailable.toNat - g.toNat ≤ cancunGasCeiling := by
  have hdisp := h_dispatcher s0 hcode hpc hstack haw hmem hszLt hgas
  cases hv : (s0.executionEnv.weiValue == ⟨0⟩) with
  | false =>
      simp only [hv] at hdisp ⊢
      obtain ⟨fuel, g, hX, nonincrease, hg⟩ := hdisp
      exact ⟨fuel, g, hX, nonincrease, by unfold cancunGasCeiling dispatcherValidGas at *; omega⟩
  | true =>
      cases hd : decodeVerifyCalldata s0.executionEnv.calldata with
      | none =>
          simp only [hv, hd] at hdisp ⊢
          obtain ⟨fuel, g, hX, nonincrease, hg⟩ := hdisp
          exact ⟨fuel, g, hX, nonincrease, by unfold cancunGasCeiling dispatcherValidGas at *; omega⟩
      | some d =>
          simp only [hv, hd] at hdisp ⊢
          obtain ⟨sMid, fuel0, hReach, _, haccMid, hlogMid, hEntry, hgMid⟩ := hdisp
          obtain ⟨fuelSub, sEnd, hXSub, haccSub, hlogSub, nonincrease, hGasBound, hGasValid⟩ :=
            verifier sMid d hEntry
          refine ⟨fuelSub + 1 + fuel0, sEnd, ?_, haccSub.trans haccMid, hlogSub.trans hlogMid,
            nonincrease.trans (hgMid.le.trans (Nat.sub_le _ _)), ?_, ?_⟩
          · rw [(hReach fuelSub).X_eq]; exact hXSub
          · unfold cancunGasCeiling dispatcherValidGas at *
            omega
          · intro hValid
            have hV := hGasValid hValid
            unfold cancunGasCeiling cancunGasCeilingValid dispatcherValidGas at *
            omega

end Bridge.Statement

