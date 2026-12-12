# LeanSphincs verifier specification

**Status:** the [end-to-end theorem](Bridge/Theorem.lean#L69) is written without
proof-hypothesis arguments. [Baseline CI at `58bb69b`](https://github.com/lfglabs-dev/lean-sphincs-audit/actions/runs/48969810171)
passed the clean build, examples, transitive axiom check and compiler round-trip.
See the [frozen inputs and hashes](BASELINE.md) for the original target.

## Input domain

Start `EvmYul.EVM.X` at PC 0 with the [pinned runtime](artifacts/LeanSphincs.deployed.hex),
empty stack and memory, zero active memory words, fewer than 2^63 calldata bytes
and **at least 102,500 gas**. Jump destinations are computed from the runtime.

## Observable outcomes

For every such state there must be a finite interpreter fuel for the specified
outcome. The [decoder and verdict](Bridge/Statement.lean#L109) determine which:

| Condition | Result | Execution gas used |
|---|---|---:|
| Nonzero call value or decoder failure | Revert with empty output | ≤ 102,500 |
| Zero value, decoded, bad field padding or failed verification | ABI `false` | ≤ 102,500 |
| Zero value, decoded, canonical fields and successful verification | ABI `true` | ≤ 84,000 |

Both boolean outcomes preserve the account map and log series. The 84,000 bound
is **consumption**, not an alternative entry budget. A rejected signature can
take more work than an accepted one: the verifier runs hash chains before
checking the layer checksum that bounds their total length on acceptance.

The decoder checks the selector, head size, dynamic offset and signature length
against the calldata bounds. It does not require the unique encoding an ABI
encoder would emit. Padding is a separate verdict check. The public key consists
of two 18-byte fields, the message of 32 plus 4 bytes, and the signature is the
decoded byte string. The [reference evaluator](Bridge/Statement.lean#L88) runs
[upstream `verify`](https://github.com/ethereum/lean-sphincs/blob/86b9b9b59cb34ffb167fa28fb883d322c7a8bb67/formal/Scheme/Spec.lean#L278)
with forward permutation queries answered by upstream Keccak-f1600.

## Evidence boundaries

- [Bytecode execution](Bridge/Subroutines/XReachesVerify.lean#L908) is the
  correctness target. [Verity import](Bridge/Model/ImportedLeanSphincs.lean)
  is separate evidence, not a proof of general compiler correctness.
- [Artifact checks](scripts/check_pins.py) compare compilation outputs. The
  [example calls](Bridge/Subroutines/EvmBytecodeKat.lean) exercise selected
  inputs. Neither replaces the universal theorem or its [axiom audit](Bridge/AxiomsCheck.lean).
- The claim is relative to the pinned formal EVM semantics. It excludes other
  compiler outputs, transaction intrinsic costs and cryptographic unforgeability.
