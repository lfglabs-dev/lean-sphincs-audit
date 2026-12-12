# How to audit this proof

Start with the [release theorem](Bridge/Theorem.lean#L15), not the names of the
lemmas. Its input is a machine state. Its conclusion is an equality about
`EvmYul.EVM.X`, not a claim that two generated files have matching hashes.
The [specification card](SPEC_CARD.md) lists the preconditions and outcomes.

## Trace an input

1. **Bytes.** [The artifact](Bridge/Artifact/Bytecode.lean) defines the runtime
   used in the theorem. [The jump table](Bridge/Statement.lean#L94) is computed
   by `D_J_total` on those bytes. The separate [Verity scanner checks](Bridge/Subroutines/BytecodeJumpdestCert.lean)
   and [comparison with `D_J`](Bridge/Subroutines/EvmBytecodeKat.lean#L29)
   are executable cross-checks. The theorem is about `X` with `D_J_total`,
   not the surrounding message-call runner.
2. **Call.** [The decoder](Bridge/Statement.lean#L47) checks selector `0xf2fd7e98`,
   a five-word head, 64-bit offset and length bounds, and that the signature
   fits. It does not demand an offset of 160, disjoint ABI regions, alignment,
   or the absence of trailing bytes. [Dispatcher proofs](Bridge/Subroutines/XReachesDispatcherGlue.lean)
   relate that test and the call value to the actual instructions. Empty revert
   data and an encoded `false` are different observable results.
3. **Expected result.** [The verdict](Bridge/Statement.lean#L76) checks zero
   padding on the two 18-byte fields and the final 4-byte message fragment.
   It then calls the upstream verifier with a 36-byte key, a 36-byte message
   and the signature. [The oracle](Bridge/Statement.lean#L26) answers forward
   queries with Keccak-f1600. It returns zero for randomness and the input for
   inverse queries. These are placeholders, not a random permutation or its
   inverse. Recheck the upstream query path on any change of reference pin.
4. **Actual computation.** [Keccak equivalence](Bridge/Keccak/Equivalence.lean)
   connects the machine digest to the reference computation. The [verifier proof](Bridge/Subroutines/XReachesVerify.lean#L900)
   separates signatures of length 5,646 from the early failure path. For the
   full path it follows the bytecode through hash chains, tree reconstruction
   and root comparison. The dispatcher and verifier proofs compose directly.
   The imported model and auxiliary frame checks are audited separately.
5. **Gas and termination.** Interpreter fuel counts evaluation steps, not gas.
   The proof exhibits sufficient finite fuel and bounds gas for that execution.
   Separately, [fuel uniqueness](Bridge/Subroutines/XReachesPureMeta.lean)
   transfers the bounds to other successful runs from verifier entry. The measured quantity
   is initial minus remaining execution gas, as natural numbers. The
   [composition proof](Bridge/Statement.lean#L245) also checks that remaining
   gas never exceeds starting gas, on success and revert. The proof does
   not determine the minimum starting gas or assert that either ceiling is tight.
   The state equalities cover accounts and logs on success, not all machine
   fields. A revert result carries remaining gas and output, not a final world.

## Trust boundaries

| Question | Evidence | What remains outside that evidence |
|---|---|---|
| Does the proposition follow? | Lean kernel checking and [transitive axiom audit](Bridge/AxiomsCheck.lean) | Trust the kernel, toolchain, imported environments and allowed axioms. The audit checks its own kernel option, not the history of every dependency build. |
| Is this the intended algorithm and VM? | Review the [pinned revisions](BASELINE.md), oracle, decoder and EVM semantics | Model adequacy, fork fidelity, client behavior and cryptographic security are separate questions. |
| Which code does the result cover? | [Compiler and byte comparison](scripts/check_pins.py) and [regeneration](scripts/check_generated.py) | Trust the provenance of the inputs and the comparison tools for source attribution. Compare on-chain runtime bytes independently before applying it to an address. |
| Does the importer agree on examples? | [Import coverage](Bridge/Model/ImportedLeanSphincs.lean), [model examples](Bridge/Model/DifferentialKat.lean) and [machine examples](Bridge/Subroutines/EvmBytecodeKat.lean) | Neither coverage nor sampled execution proves Solidity-to-model equivalence. The release theorem reasons about runtime bytes directly. |

The [runtime check](Bridge/RuntimeCheck.lean) walks the types and bodies behind
the verdict, ABI decoder and encoder, runtime bytes, jump list and `ffi.KEC`.
It rejects opaque definitions and `extern`, `implemented_by` or `csimp`
substitutions outside Lean's `Init`, `Lean` and `Std` modules. This checks for
drift in the executable examples' building blocks, not compiler correctness.
The **whole interpreter** is not free of runtime hooks: its general precompile
paths reference SHA-256, BLAKE2 and `totallySafePerformIO`. The verifier does
not invoke precompiles. The kernel checks the execution proof against Lean
definitions, not results from running those external implementations.

The [regeneration check](scripts/check_generated.py) runs eleven proof generators
in a temporary tree with an initially empty `Bridge/Subroutines` directory.
It compares 18 Lean files byte-for-byte, including the chain and WOTS chunks,
the Merkle step and the generated verifier blocks. The generators are not
trusted proof rules: Lean checks their output. Other sources, including the
runtime slice definitions retained by the artifact generator, require review.

Run `make verify` from a fresh recursive checkout as described in the
[README](README.md). A successful build alone does not establish that the
generated files match the compiler, and byte equality alone does not establish
the theorem. Keep the two checks separate in release records.
