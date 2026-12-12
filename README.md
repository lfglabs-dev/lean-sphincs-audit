# LeanSphincs verifier: from Lean 4 to EVM bytecode

**What does the theorem say?** For a correctly encoded, zero-value call, the
11,582-byte runtime compiled from [LeanSphincs.sol](https://github.com/ethereum/lean-sphincs/blob/86b9b9b59cb34ffb167fa28fb883d322c7a8bb67/evm/src/LeanSphincs.sol)
returns the same answer as [the Lean 4 verifier](https://github.com/ethereum/lean-sphincs/blob/86b9b9b59cb34ffb167fa28fb883d322c7a8bb67/formal/Scheme/Spec.lean#L278).
It uses at most **84,000 execution gas when it accepts** and **102,500 on any
covered call** under the pinned Cancun EVM model.

**Review status:** [clean CI](https://github.com/lfglabs-dev/lean-sphincs-audit/actions/runs/48969810171)
checked [the baseline proof](Bridge/Theorem.lean#L15), examples and axiom list.
Dependency updates and release approval are still in progress.

## What callers can rely on within the model

The theorem starts with **at least 102,500 gas**, even for an accepted signature.
It does not say that supplying 84,000 is enough. It assumes a fresh execution
frame and calldata shorter than 2⁶³ bytes.

| Call | Outcome |
|---|---|
| Sends ETH or fails the [decoder](Bridge/Statement.lean#L47) | Reverts with empty output |
| Decodes with no ETH but has noncanonical field padding | Returns `false` |
| Decodes with canonical fields and no ETH | Returns the Lean verifier's boolean |

In each case execution terminates. A successful return, including `false`,
preserves the account map and log series. See the [specification card](SPEC_CARD.md)
for the exact case split and the [proof and trust guide](PROOF.md) for what
must be trusted to apply the result.

## How the proof works

```text
LeanSphincs.sol ── pinned solc ──► runtime bytes ── EVM.X ──► output and gas used
                                                              │
                                         compare in Lean ─────┤
                                                              │
Lean 4 specification ── concrete Keccak ───────────────────► expected answer
```

1. [Recompile and compare](scripts/check_pins.py) the runtime byte-for-byte with
   the bytes used by the theorem. This is a reproducibility check, not a proof
   that the compiler is correct.
2. [Connect Keccak](Bridge/Keccak/Equivalence.lean) and the [verification steps](Bridge/Subroutines/VerifySpecEquiv.lean)
   to the upstream Lean definitions.
3. Follow the [dispatcher](Bridge/Subroutines/XReachesDispatcherGlue.lean) and
   [verifier](Bridge/Subroutines/XReachesVerify.lean) through the formal EVM.
   The [final theorem](Bridge/Theorem.lean#L15) combines the return, revert and
   gas results. The [Verity import](Bridge/Model/ImportedLeanSphincs.lean) is
   checked separately; the theorem's execution target is bytecode, not Yul.

## Reproduce the checks

Use the [exact runtime](artifacts/LeanSphincs.deployed.hex). The compiler input
names the source `LeanSphincs.sol`. Building it as `src/LeanSphincs.sol` in
Foundry gives the same 11,529 executable bytes but different trailing metadata.
The theorem requires **all 11,582 bytes** to match, not just the executable part.

The compiler version and settings come from the reference revision's
[Foundry profile](https://github.com/ethereum/lean-sphincs/blob/86b9b9b59cb34ffb167fa28fb883d322c7a8bb67/evm/foundry.toml):
solc **0.8.33**, via IR, optimizer enabled with 1,000,000 runs, Cancun.
Changing the upstream pin requires a new artifact comparison and proof review.

On Linux x86-64, install Git, Make, Python 3.11+, a C toolchain and Elan.
From a fresh clone with network access:

```sh
git submodule update --init
make verify
```

This checks the [pinned inputs](BASELINE.md), regenerates compiler artifacts
in a temporary directory, builds the Lean proofs and [example calls](Bridge/Subroutines/EvmBytecodeKat.lean),
and runs the [axiom audit](Bridge/AxiomsCheck.lean) and Yul round trip.
The audit allows only `propext`, `Classical.choice` and `Quot.sound` in the
final theorem's transitive axiom dependencies.

CI also runs `make foundry` with Forge 1.10.0. It runs the upstream Solidity
tests in a temporary directory and compares the executable bytes, excluding
metadata. This separate test does not replace the full runtime comparison in
`make verify`.

The result is relative to the upstream reference algorithm and formal EVM
semantics. It does **not** establish cryptographic unforgeability, include
transaction intrinsic or calldata charges, or cover another compiler output.
