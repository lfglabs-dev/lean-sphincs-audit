import Bridge.SpecBridge.DenoteVerifyModel
import Bridge.Frames.ScratchWindow
import EvmYul.EVM.Proof.Block

/-!
# Shared subroutine models, frame predicates, and gas budgets (`Bridge.Subroutines.SubroutineContracts`)

Shared definitions (`Model.*`, `PreservesWideBuf`, `PreservesScratchPrefix`,
`PreservesPkRoot`, `PreservesActiveWords`, `PreservesWorld`, `GasSpent`,
`Steps`, `CallStack`, `ReturnsWord`, `ReturnsWots`, `SubroutineEntry`,
and budget constants) used by the five proved `XReaches` subroutine leaves:
- `Bridge.Subroutines.XReachesFors.X_fors_contract_general` / `X_fors_contract`
- `Bridge.Subroutines.XReachesPath5.X_path5_contract`
- `Bridge.Subroutines.XReachesPath18.X_path18_contract`
- `Bridge.Subroutines.XReachesChain.X_chain_contract`
- `Bridge.Subroutines.XReachesWotsWide.X_wots_contract_wide`

Zero `sorry`, zero `axiom`.
-/

namespace Bridge.Subroutines.SubroutineContracts

open EvmYul EvmYul.EVM EvmYul.EVM.Proof
open Bridge.Statement Bridge.Frames.ScratchWindow
open Bridge.SpecBridge.DenoteVerifyModel
open Bridge.SpecBridge.DenoteForsModel
open Bridge.SpecBridge.DenotePathModel
open Bridge.SpecBridge.DenotePathLoop
open Bridge.SpecBridge.DenotePathFull
open Bridge.SpecBridge.DenoteChainFull
open Bridge.SpecBridge.DenoteWotsEquiv
open Compiler.CompilationModel.Denote
open Compiler.CompilationModel.DynamicAbi

abbrev SpecBytes := leanSphincs.Spec.Bytes
abbrev PhysByte := Compiler.CompilationModel.DenoteMemory.Byte

/-! ### `Model.*` — the denote functional model, named for the EVM leaves -/

/-- `Model.fors`: height-10 FORS root word (`forsTreeRootWord`). -/
abbrev Model.fors (sel : Nat) (cd : List Nat) (p8 : SpecBytes) (base p d0 i : Nat) : Nat :=
  forsTreeRootWord sel cd p8 base p d0 i

/-- `Model.path5`: 5-sibling Merkle climb (`iterMerkleWord`). -/
def Model.path5 (p8 : SpecBytes) (base e h0 p : Nat) (src : Nat → PhysByte) : Nat :=
  iterMerkleWord p8 (pathAdrsWord base) 0 e h0 (sibList src p 0 5)

/-- `Model.path18`: 18-sibling Merkle climb (`iterMerkleWord`). -/
def Model.path18 (p8 : SpecBytes) (base e h0 p : Nat) (src : Nat → PhysByte) : Nat :=
  iterMerkleWord p8 (pathAdrsWord base) 0 e h0 (sibList src p 0 18)

/-- `Model.chain`: WOTS chain word after `steps ≤ 15` hashes (`iterChainWord`). -/
abbrev Model.chain (prefix39 : SpecBytes) (v start steps : Nat) : Nat :=
  iterChainWord prefix39 v start steps

/-- `Model.wots`: `(ok, wotsRoot)` from `handler_wots_spec` (`okVal`, `h2Val`). -/
def Model.wots (p8 : SpecBytes) (M p base : Nat) (cdSrc : Nat → PhysByte)
    (cdWord : Nat → Nat) : Bool × Nat :=
  let adrsEnc := base ||| (7 * 2 ^ 96)
  let adrsPk := base ||| (1 * 2 ^ 96)
  let digits := leanSphincs.Spec.toNat
    (leanSphincs.Keccak.digestBytes
      (leanSphincs.Keccak.keccak256
        (p8 ++ Bridge.Statement.topBytes adrsEnc 32 ++ Bridge.Statement.topBytes M 18
          ++ srcBytes cdSrc p 4)))
  let ok := decide (specNibbleSum36 digits = 340)
  let wotsPkBytes := p8 ++ Bridge.Statement.topBytes adrsPk 32 ++
    (List.range 36).flatMap (fun i =>
      let dArg :=
        if i = 0 then digits else (digits * 2 ^ (4 * i)) % Verity.Core.Uint256.modulus
      let vArg := cdWord (p + (4 + 18 * i))
      Bridge.Statement.topBytes
        (iterChainWord ((p8 ++ Bridge.Statement.topBytes base 27) ++ [UInt8.ofNat i, 0, 0, 0])
          vArg (dArg / 2 ^ 252) (15 - dArg / 2 ^ 252)) 18)
  let wotsRoot := leanSphincs.Spec.toNat
    (leanSphincs.Keccak.digestBytes (leanSphincs.Keccak.keccak256 wotsPkBytes))
  (ok, wotsRoot)

/-! ### Shared frame, gas, and `fun_verify` call-site stack -/

/-- Wide buffer `[0x60, 0x31e)` is unchanged. -/
def PreservesWideBuf (pre post : EVM.State) : Prop :=
  ∀ off n, wideBufStart ≤ off → off + n ≤ wideBufEnd →
    post.memory.readWithPadding off n = pre.memory.readWithPadding off n

/-- Scratch prefix `[0x00, hi)` (`hi ∈ {0x08, 0x28}`) is unchanged. -/
def PreservesScratchPrefix (hi : Nat) (pre post : EVM.State) : Prop :=
  post.memory.readWithPadding 0 hi = pre.memory.readWithPadding 0 hi

/-- Public-key window `[0x00, 0x08)` and root window `[0x08, 0x28)` are unchanged. -/
def PreservesPkRoot (pre post : EVM.State) : Prop :=
  PreservesScratchPrefix 0x08 pre post ∧ PreservesScratchPrefix 0x28 pre post

/-- `activeWords` is unchanged (entry from `fun_verify` is `⟨3⟩`). -/
def PreservesActiveWords (pre post : EVM.State) : Prop :=
  post.activeWords = pre.activeWords

/-- Environment, accounts, and logs are unchanged. -/
def PreservesWorld (pre post : EVM.State) : Prop :=
  post.executionEnv = pre.executionEnv ∧
  post.accountMap = pre.accountMap ∧
  post.substate.logSeries = pre.substate.logSeries

/-- Cancun gas actually spent, read off `gasAvailable`. -/
def GasSpent (pre post : EVM.State) : Nat :=
  pre.gasAvailable.toNat - post.gasAvailable.toNat

/-- Exact step count of an `XReaches` run (`fuel0 - fuel1`). -/
def Steps (fuel0 fuel1 : Nat) : Nat := fuel0 - fuel1

/-- 16 FORS calls: chunks 2..17 of `FunVerifyCheck`, each `JUMP 0x00aa`. -/
def forsCallRetPcs : List Nat :=
  [0x29d5, 0x29f1, 0x2a0e, 0x2a2b, 0x2a48, 0x2a65, 0x2a82, 0x2a9f,
   0x2abd, 0x2adb, 0x2af9, 0x2b17, 0x2b35, 0x2b53, 0x2b71, 0x2b8c]

/-- `fun_verify` subroutine entries (22 sites): 16×`fors`, 3×`wots`, 2×`path5`, 1×`path18`. -/
def funVerifyCall (entry : Nat) : Prop :=
  entry = 0x00aa ∨ entry = 0x19f2 ∨ entry = 0x228e ∨ entry = 0x23ec

/-- Stack at a `fun_verify` internal `JUMP`: return pc, then the handler args, then `rest`. -/
def CallStack (retPc : UInt256) (args rest : List UInt256) (s : EVM.State) : Prop :=
  s.stack = retPc :: args ++ rest

/-- Returned word sits above the preserved caller tail. -/
def ReturnsWord (w : Nat) (rest : List UInt256) (s' : EVM.State) : Prop :=
  s'.stack = ⟨w⟩ :: rest

/-- WOTS returns `(ok, wotsRoot)` above the preserved caller tail. -/
def ReturnsWots (ok : Bool) (wotsRoot : Nat) (rest : List UInt256) (s' : EVM.State) : Prop :=
  s'.stack = ⟨boolWord ok⟩ :: ⟨wotsRoot⟩ :: rest

/-- Common entry: deployed code, a certified return `JUMPDEST`, and `aw ≥ 3`. -/
def SubroutineEntry (entry : Nat) (s : EVM.State) (retPc : UInt256) : Prop :=
  s.executionEnv.code = Bridge.Artifact.deployedBytecode ∧
  s.pc = ⟨entry⟩ ∧
  Bridge.Statement.deployedValidJumps.contains retPc = true ∧
  3 ≤ s.activeWords.toNat

/-- `0x00aa → retPc` in 284 steps and 1,363 gas at `aw ≥ 3`. -/
def forsBudget : Nat × Nat := (284, 1363)

/-- `0x228e → retPc` in 137 steps and 649 gas at `aw ≥ 3`. -/
def path5Budget : Nat × Nat := (137, 649)

/-- `0x23ec → retPc` in 488 steps and 2,313 gas at `aw ≥ 3`. -/
def path18Budget : Nat × Nat := (488, 2313)

/-- `0x0376 → retPc` for `steps ≤ 15`: one 3-op hash step, plus the entry/exit. -/
def chainSteps (steps : Nat) : Nat := 3 * steps + 4

/-- Cancun gas of one chain hash step (`mstore` + `mstore` + `keccak256` of 58 bytes)
plus the entry `JUMPDEST` and the exit `JUMP`, at `aw ≥ 3` (no expansion). -/
def chainGas (steps : Nat) : Nat := 3 * steps * 39 + 9

/-- `0x19f2 → retPc`: 36 chains of at most 15 steps, plus the WOTS frame. -/
def wotsSteps : Nat := 36 * chainSteps 15 + 420

/-- `0x19f2 → retPc` Cancun gas at `aw ≥ 3` (chains dominate; checksums included). -/
def wotsGas : Nat := 36 * chainGas 15 + 2100

end Bridge.Subroutines.SubroutineContracts
