# Release review record

Approval is scoped to the listed revision and question. A review is not a
kernel check. In particular, the baseline votes do not approve later pins.

| Gate | Revision | Carbon | GPT-6.3 | Evidence and decision |
|---|---|---|---|---|
| Baseline and specification | `a06bde4` | No | No | Incorrect provenance, stale proof status, missing clean replay and ambiguous gas language. |
| Baseline recheck | `7e38b3e` | Yes | Yes | [CI](https://github.com/lfglabs-dev/lean-sphincs-audit/actions/runs/48969810171) on the `58bb69b` tree: 6,549 jobs, both example suites, three standard axioms and exact compiler parity. Only docs and a module comment changed through `7e38b3e`. |
| Bytecode audit and simplification design | `828ee43` | Yes | Yes | Keep the exact public type. Compose dispatcher and verifier directly, remove the unused incompatible-PC lemma, audit auxiliary results separately and regenerate proof sources. Implementation needs further review. |
| Simplification implementation | `e64fc52` | Yes | Yes | Both reviewed the unchanged public type, gas nonincrease on success and revert, explicit auxiliary axiom checks and 18 generated proofs. Source review only; integrated replay is a separate gate. |
| EVMYulLean audit and design | `56e7520` | Yes | Yes | Earlier reviews identified padding, case selection and control-flow issues. Rechecked bounded Keccak, switch and leave proofs and regression tests after fixes. |
| [EVMYulLean #20](https://github.com/lfglabs-dev/EVMYulLean/pull/20) pre-merge | `56e7520` | Yes | Yes | [Push](https://github.com/lfglabs-dev/EVMYulLean/actions/runs/48973215928), [PR](https://github.com/lfglabs-dev/EVMYulLean/actions/runs/48973220042) and [merged main](https://github.com/lfglabs-dev/EVMYulLean/actions/runs/48974374405) passed. Squash `1f547b6` has the reviewed tree. |
| Verity importer audit / architecture | `ad1c7009` (tree) | Yes / No | No / Yes | Typed calls could read stale calldata and helper-free roots omitted the memory premise. Block proofs admitted zero steps, composition duplicated the first run, and syntax coverage did not check helper resolution. |
| Verity source recheck | `056c431d` (tree) | Yes / Yes | Yes / Yes | Typed calls use transaction calldata, roots record fresh memory, and coverage checks helper resolution. Strict fuel progress, direct composition and a concrete `JUMPDEST` witness passed the standard axiom check. Not pre-merge approval. |

Outstanding: Verity execution checks and merge, bridge repin and theorem review,
compiler migration, and final release approval. The [baseline](BASELINE.md)
records the original artifacts, not the status of these later gates.
