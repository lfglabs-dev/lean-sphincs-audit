# Human Spec Card — `lean-sphincs-verity-bridge` (7 Pending Hypotheses)

## 1. Provenance & Pinned Revisions
- **Bridge repo**: `lfglabs-dev/lean-sphincs-audit` (branch `feat/spec-bridge`)
- **Upstream spec & Solidity verifier**: `ethereum/lean-sphincs` @ `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67`
  - Unmodified `evm/src/LeanSphincs.sol` (SHA-256 `14f995ed9b5671a00c65781442a3e3b9907699c2b613ade9083929585a9beff0`)
  - Literal upstream imports: `leanSphincs.Spec.verify` (`Scheme/Spec.lean`), `leanSphincs.Keccak.keccakF1600` (`Scheme/Keccak.lean`) — zero vendored spec copy.
- **Compiler pin**: `solc 0.8.33+commit.64118f21` (`viaIR = true`, `optimizer.runs = 1000000`, `evmVersion = "cancun"`).
- **Deployed bytecode**: `artifacts/LeanSphincs.deployed.hex` (`11,582` bytes, `83` valid `JUMPDEST`s, `0` loops).
- **Upstream formal infrastructure**:
  - `lfglabs-dev/EVMYulLean` Draft PR `#20` (`4ff6695505a7fec41f2ea947d213d6338e6b61dc`): pure 25-lane `Keccak-f[1600]` sponge on `ffi.KEC` / `MachineState.keccak256`, `.Checkpoint` (`leave`) short-circuiting.
  - `lfglabs-dev/verity` Draft PR `#3149` (`e38db07846303c4240ec9e9bf5a3fe7faaf9fc4a`): terminal assembly root ownership (`F1–F4`), outlined `YulFunctionDefinition` lowering (`F5`), zero `trustedImporterShortcuts`, `XReaches` basic-block simulation certificates.
- **Covered files**: `Bridge/Statement.lean`, `Bridge/Artifact/Bytecode.lean`, `Bridge/Keccak/Equivalence.lean`, `Bridge/Frames/*`, `Bridge/Model/*`, `Bridge/SpecBridge/*`, `Bridge/Subroutines/*`, `Bridge/AxiomsCheck.lean`.

## 2. Frozen Top-Level Contract (`Bridge.Statement.leanSphincs_deployed_bytecode_correct`)
Universal over all `s0 : EvmYul.EVM.State` with `code = Bridge.Artifact.deployedBytecode`, `pc = 0`, `stack = []`, `activeWords = 0`, `calldata.size < 2^63`, and `84,000 ≤ gasAvailable`:
- **Exclusive outcome partition (zero overlap)**:
  1. **Revert branch** (`weiValue ≠ 0` OR `decodeVerifyCalldata calldata = none` — short `< 4` bytes, selector `≠ 0xf2fd7e98`, `< 164` bytes, `relOffset > 2^64-1`, `relOffset + 36 > calldata.size`, `sigLen > 2^64-1`, `relOffset + 36 + sigLen > calldata.size`):
     `EVM.X fuel deployedValidJumps s0 = .ok (.revert g ByteArray.empty)` with `gasUsed ≤ 84,000` (EVM revert semantics discard state/logs).
  2. **Success branch** (`weiValue = 0` AND `decodeVerifyCalldata calldata = some d`):
     `EVM.X fuel deployedValidJumps s0 = .ok (.success sEnd (abiEncodeBool (expectedVerdict d)))` with `sEnd.accountMap = s0.accountMap`, `sEnd.substate.logSeries = s0.substate.logSeries`, and `gasUsed ≤ 84,000`, where `expectedVerdict d = true` iff `P, root` are 18-byte canonical (`% 2^112 = 0`), `m1` is 4-byte canonical (`% 2^224 = 0`), and `evalSpecVerify (P₁₈ ++ root₁₈) (m₀ ++ m₁₄) sig = true`.
- **Hypothesis-first structure (7 pending named hypotheses, 0 `sorry` / 0 `axiom` in the theorem)**:
  `Hyp_dispatcher`, `Hyp_fors`, `Hyp_path`, `Hyp_wots`, `Hyp_handler`, `Hyp_subroutines`, `Hyp_gas`.

## 3. Evidence Matrix (`formal-specs` Honesty Separation)
- **Proved (kernel-checked, `{propext, Classical.choice, Quot.sound}`)**:
  - `Bridge.Statement.leanSphincs_deployed_bytecode_correct` (conditional on the 7 explicit hypotheses).
  - `Bridge.Keccak.pureKeccak256_eq_leanSphincs` (structural sponge equivalence to literal `leanSphincs.Keccak.keccakF1600`).
  - `Bridge.Model.ImportedLeanSphincs` (`denoteCovered = true`, `shortcuts = []`, 5 outlined internal helpers).
  - `Bridge.Frames.*` (`BitVecArithmetic`, `ScratchWindow`), `Bridge.Subroutines.SymBB` + `SymBBSound` (`XReaches_of_execSymOps`), `Bridge.Subroutines.BytecodeSlice`.
  - `Bridge.SpecBridge.{ChainSpec, MerkleStepSpec, DenoteChain*, DenotePath*, DenoteForsModel, DenoteWots*, DenoteHandlerContracts}` + `DenoteVerifyModel` (`importedVerifyBody_eq`, `exec_verifyForsLoop`).
  - `Bridge.Subroutines.XReachesDispatcherProof` + `XReachesDispatcherFull` + `XReachesDispatcherReverts` (all 8 dispatcher branches, modulo `dispSlice_eq_lit`).
- **Pending / Unchecked (7 hypotheses + 1 leaf `sorry`)**:
  - `Bridge.Artifact.dispSlice_eq_lit` (`sorry` leaf — replace recursive `decide` over `baChunk0..21`).
  - 7 named hypotheses in `Bridge.Statement`: `Hyp_dispatcher` (glue + `D_J_total` cert), `Hyp_fors`, `Hyp_path`, `Hyp_wots`, `Hyp_handler` (finish `DenoteVerifyModel`), `Hyp_subroutines`, `Hyp_gas`.
- **Executable Positive Trace & Differential KATs**:
  - `Bridge.Model.DifferentialKat` & `Bridge.Subroutines.EvmBytecodeKat` (real positive + malformed calldata KATs on `deployedBytecode` and `EvmYul.EVM.X`).
- **Outside Scope / TCB**:
  - `calldata.size ≥ 2^63` (EVM gas/memory impossible in practice; Solidity `SLT` signed bound).
  - Cryptographic collision/preimage hardness of Keccak-256 (proven in `ethereum/lean-sphincs` QROM reductions, orthogonal to EVM verifier equivalence).
  - EVM transaction-level intrinsic gas (`21,000 + calldata gas`); the `84,000` bound covers Cancun execution gas inside `EvmYul.EVM.X`.

## 4. Autonomous v3 audit (`statement_v3_audited`, mission `4def7714`)

**Counterexample (kernel-relevant, not a gas/functional weakening).** `EvmYul.MachineState.keccak256` hashes `memory.readWithPadding`, which ignores `activeWords`. `lookupMemory` does consult `activeWords` (`addr ≥ activeWords * 32 → 0`), so `MLOAD` is clean and `KECCAK256` is not. `ByteArray.write` (hence `MSTORE` and `CALLDATACOPY`) splices only the written span (`write_eq_of_fits` keeps `dest[0, destAddr)` and `dest[destAddr+len, size)`). The dispatcher’s only store is `MSTORE(0x40, 0x80)` (`XReachesDispatcherFull`: `(⟨0x80⟩).toByteArray.write 0 s0.memory (⟨0x40⟩).toNat 32`), so unconstrained `s0.memory` leaves dirty `[0x00, 0x40)` bytes that survive into `fun_verify`. The Yul body hashes that prefix:

- `mstore(0x28, calldataload p); keccak256(0, 0x3a)` reads `[0x00, 0x28)`;
- `mstore(8, …); keccak256(0, 0x4c)` reads `[0x00, 0x08)` and `[0x28, 0x4c)`.

`Hyp_subroutines` / `Hyp_gas` quantify over every `IsFunVerifyEntry`. The previous `IsFunVerifyEntry` fixed `activeWords = 3` and not `memory`, so both were false of the real bytecode: two states with the same stack, gas and calldata but different `memory[0]` take different `KECCAK256` branches and can spend different gas, and neither residual equals `expectedVerdict`.

**Repair (precondition only; no functional or gas conclusion weakened).** The exact minimal top-level precondition is `s0.memory = ByteArray.empty`, added to `Hyp_dispatcher` and to `leanSphincs_deployed_bytecode_correct`. With it the reached `sMid` has `memory = dispatcherMemory` (`[0x00, 0x40) = 0`, word `0x40 = 0x80`). `IsFunVerifyEntry` requires that image (`scratchPrefixZero`, `freeMemWord`, stack height `< 1024`). `Hyp_fors` / `Hyp_path` / `Hyp_wots` are the composable `IsInternalEntry` / `IsInternalReturn` frame (return pc on a stack of height `< 1024`, `activeWords ≥ 3`, free-memory word, zero scratch prefix, one returned word, gas delta ≤ the frame budget). Success still preserves `accountMap` and `substate` and spends `≤ 84,000`; the revert branch is unchanged. `Hyp_handler` is unchanged.

**Subroutine leaves (`e0857f46`).** `Bridge/Subroutines/SubroutineContracts.lean` exports `X_fors_contract`, `X_path5_contract`, `X_path18_contract`, `X_chain_contract`, `X_wots_contract`. Only those five bodies are `sorry`.
