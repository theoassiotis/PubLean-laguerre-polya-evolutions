# Verification report

The mathematical source snapshot is identified by
[verification/source.json](verification/source.json) and the source-content
inventory in [verification/lean-sources.json](verification/lean-sources.json).
The checked scope is Theorem 1.2, Corollary 1.4 and existence of the
Definition 1.3 reference ensemble in
[arXiv:2611.08073v1](https://arxiv.org/abs/2611.08073v1).
[Mathematical correspondence](CORRESPONDENCE.md)

## Preserved results · 6 December 2026

The recorded checks used Lean `v4.35.0`, compiler
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

| Check | Exit | Elapsed | Result |
|---|---:|---:|---|
| Ordinary `lake build` | 0 | 130 s | Default build completed, 6,265 jobs. |
| Comparator with Lean kernel | 0 | 424 s | All three statements, permitted axioms and solution export accepted. |
| Comparator with Lean and Nanoda | 0 | 463 s | The same three targets accepted by both checkers. |
| Principal-export axiom probe | 0 | 13 s | Only `propext`, `Classical.choice` and `Quot.sound`. |
| Scoped ordinary kernel replay | 0 | 13 s | `LaguerrePolyaEvolutions.MainTheorems` accepted. |

Both Comparator configurations used their supported sandbox. The ordinary
build began with an empty project build directory; locked dependency artifacts
were inputs. The build, axiom probe and scoped replay are separate from the
Comparator verdicts.

[Statuses](verification/evidence/status.tsv) ·
[Build result](verification/evidence/build.txt) ·
[Lean verdict](verification/evidence/default-verdict.txt) ·
[Lean and Nanoda verdict](verification/evidence/nanoda-verdict.txt) ·
[Axiom reports](verification/evidence/axioms.txt) ·
[Launcher results](verification/evidence/launchers.txt)

## Source scope

The preserved verdicts apply through the executable-source correspondence
recorded in [source-binding.json](verification/evidence/source-binding.json).
The included mathematical source retains its executable tokens, module
identities and mathematical declarations. Local companion resolution
replaces source retrieval while retaining the effective mathematical inputs
and exact public package revisions.
[Evidence hashes](verification/evidence/archival-hashes.json) ·
[Exact statement contracts](verification/statements.json)

These are preserved execution results. The adapted public package and its
reproduction scripts have not received a fresh build or Comparator execution.
The three Comparator endpoints do not certify every auxiliary statement or
contextual claim in the paper; their mathematical boundaries are recorded in
[CORRESPONDENCE.md](CORRESPONDENCE.md).

## Source-package checks

The preparation checks compared executable Lean tokens with the source inputs
for all 3,456 retained original Lean files. The complete package inventory
contains 3,457 Lean files, including the additional exact-type consumer.
The file inventory and hashes, local dependency paths, fixed public revisions,
static import closure, three full statement signatures and isolated challenge
placeholders passed the lightweight checker. The archived axiom reports passed
the configured policy. Documentation links and shell syntax were checked.
These checks establish source preservation and package consistency. They do
not establish a clean build of the adapted vendored dependency arrangement.
