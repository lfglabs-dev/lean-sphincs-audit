# Regression baseline: solc 0.8.33

This is a frozen comparison target, not a certificate of a successful build.
Commit `a06bde4021d4cb40e4a86a462a591948b0f53efa` fixes the original
[statement and definitions](https://github.com/lfglabs-dev/lean-sphincs-audit/blob/a06bde4021d4cb40e4a86a462a591948b0f53efa/Bridge/Statement.lean)
and [public theorem](https://github.com/lfglabs-dev/lean-sphincs-audit/blob/a06bde4021d4cb40e4a86a462a591948b0f53efa/Bridge/Theorem.lean#L69).

## Contract to preserve

`Bridge.Theorem.leanSphincs_deployed_bytecode_correct_unconditional` quantifies
over EVM states with the specified runtime, PC zero, empty stack and memory,
zero active words, calldata shorter than 2^63 bytes and at least 102,500 gas.
There must exist enough interpreter fuel for `EVM.X` to produce:

- An empty revert on nonzero value or decoder failure.
- Otherwise, success with the ABI boolean for canonical field padding AND
  `leanSphincs.Spec.verify` under the specified oracle interpretation, preserving
  the account map and log series. Bad padding on a decoded call gives `false`.

The entry-to-exit gas difference is at most 102,500 in either case and at most
84,000 for `true`. The latter is not a claim that starting with 84,000 suffices.
The bounds exclude transaction intrinsic costs. Preserve the domain and meanings
of the definitions, not only the type of the theorem.

## Inputs

Lean 4.36.0; solc 0.8.33+commit.64118f21, via IR, optimizer enabled with
1,000,000 runs, Cancun. Gitlinks at the baseline:

| Repository | Commit |
|---|---|
| ethereum/lean-sphincs | `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67` |
| lfglabs-dev/EVMYulLean | `4ff6695505a7fec41f2ea947d213d6338e6b61dc` |
| lfglabs-dev/verity | `98167be3cb81b59729ddf446da6444ff56917483` |

| SHA-256 input | Digest |
|---|---|
| `Bridge/Statement.lean` | `f3b89a5511a439d11eee339a79aea4b39c7ef9376a1d9e840a1c530df6875a32` |
| `Bridge/Theorem.lean` | `538866786cd9bdf03c96795637b581e3f4a870c69e204ce720bc288ca5c322c7` |
| `lake-manifest.json` | `fa9ecbfeaef543db2cd44d590d7d0885a65dfb6001c79c11a7a244b6335e1ec1` |
| `LeanSphincs.sol` | `14f995ed9b5671a00c65781442a3e3b9907699c2b613ade9083929585a9beff0` |
| solc Linux amd64 | `1274e5c4621ae478090c5a1f48466fd3c5f658ed9e14b15a0b213dc806215468` |
| Runtime (11,582 binary bytes, including metadata) | `1060d844227330785088b971b28d86e57f47ec8e7cd468d6ed580005e8761394` |
