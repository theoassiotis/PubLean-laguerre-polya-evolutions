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

These are preserved execution results. The adapted package has the additional fresh compilation recorded below.
The reproduction scripts have no new Comparator execution.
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
These lightweight checks establish source preservation and package consistency.
The separate fresh compilation below checks the vendored dependency arrangement.

## Fresh release compilation · 10 December 2026

The tested release source commit is `cc6512fac535c276f5e555406c2cf3077d80d375`. A fresh clone began
without root or companion build outputs. Lean 4.35.0 and its compiler revision
above were retained. Python 3.13.5 ran the inventory checks. The Linux build
container had no network access and ran within a four-CPU quota. CPU affinity
was expanded from two to four CPU IDs during compilation. Only the pinned public
dependency source and artifact caches and the toolchain were mounted as
read-only inputs. Every required companion module was compiled from the bundled source.

| Command | Exit | Elapsed |
|---|---:|---:|
| `python3 -B verification/check.py` | 0 | 25.54 s |
| `lake resolve-deps` | 0 | 7.0 s |
| `lake build` | 0 | 1942.87 s |
| `lake build ComparatorChecks.Solution` | 0 | 13.12 s |
| `lake env lean -DautoImplicit=false -DwarningAsError=true verification/Check.lean` | 0 | 7.3 s |

The default library build and explicit solution-module compilation passed.
The exact-type consumer in `verification/Check.lean` compiled and reported only
`propext`, `Classical.choice` and `Quot.sound` for the three principal targets.
Public dependencies were provisioned at their locked revisions through standard
artifact caches before `lake resolve-deps`. Companion artifacts were produced
by this compilation. Compilation establishes acceptance of these Lean sources
and interfaces; the paper correspondence remains as documented separately.

The checking image now includes the full Python standard library. Its earlier
minimal Python installation could not import `tomllib`, so the first source
check exited 1 before compilation. The image dependency was corrected, and all
stages above ran again in a new clone of the corrected uploaded commit.
The mathematical source, Lean version and dependency pins were preserved.
[Initial source-check failure](verification/evidence/clean-build-2026-12-10/initial-source-check.txt)

[Commands and source binding](verification/evidence/clean-build-2026-12-10/source.json) ·
[Statuses](verification/evidence/clean-build-2026-12-10/status.tsv) ·
[Build summary](verification/evidence/clean-build-2026-12-10/build.txt) ·
[Full build log](verification/evidence/clean-build-2026-12-10/build.log.gz) ·
[Exact-type and axiom output](verification/evidence/clean-build-2026-12-10/statement-and-axiom-check.txt)

The historical Comparator, Nanoda and kernel-replay results above remain
historical evidence. This compilation adds no new Comparator or independent
kernel verdict. The report and evidence additions do not alter the tested
Lean sources or build configuration.
