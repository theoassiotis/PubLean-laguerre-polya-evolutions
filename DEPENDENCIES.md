# Dependencies

The toolchain is Lean `v4.35.0`, selected by `lean-toolchain`. Mathlib is fixed
at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The root and companion
`lake-manifest.json` files fix the public external package revisions.

## Included companion code

The required mathematical companion libraries are local Lake dependencies:

| Package | Included path |
|---|---|
| `leanSpdeGLN` | `vendor/leanSpdeGLN` |
| `huaPickrellDiffusions` | `vendor/huaPickrellDiffusions` |
| `lean-orbital-beta` | `vendor/lean-orbital-beta` |
| `orbitalBetaRandomEntireCompat` | `vendor/lean-orbital-beta/compat/random-entire` |
| `leanInterlacingDiffusions` | `vendor/leanInterlacingDiffusions` |
| `matrixBougerol` | `vendor/matrixBougerol` |
| `laguerrePilot` | `vendor/laguerrePilot` |
| `cauchyMoments` | `vendor/cauchyMoments` |
| `leanISDE` | `vendor/leanISDE` |
| `lean-inverse-Wishart` | `vendor/lean-inverse-Wishart` |

Together they supply the enhanced particle limits, finite matrix laws,
canonical entire-function products and supporting diffusion and integral
identities used by the principal proofs. They preserve their mathematical
declarations and namespaces and use the selected Lean toolchain. No companion
source is downloaded during the build.

Each top-level companion directory contains a `SOURCE.json` identifying its
bundled mathematical source by content. The complete Lean-source inventory is
in [verification/lean-sources.json](verification/lean-sources.json).

## Public packages and lockfiles

Lean, Mathlib and the other public external packages require network access
on first setup unless the locked source and artifacts are already available.
From the project root, `lake resolve-deps` resolves the locked package
arrangement and `lake exe cache get` obtains the matching Mathlib artifacts.
The ordinary build is `lake build`.

The exact external URLs and revisions, local package identities and public
source identifier are in [verification/source.json](verification/source.json).
Local package manifests retain the same effective external versions. Source
licensing and notices are described in
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

Bundled package build directories are placed under the root `.lake/vendor-build`
directory. This keeps generated artifacts in the writable build mount used by
the sandboxed Comparator while preserving module names and imports.
