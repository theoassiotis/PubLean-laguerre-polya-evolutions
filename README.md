# Stochastic evolutions on Laguerre–Pólya functions

A Lean formalisation of the principal results of
[On some stochastic evolutions on Laguerre–Pólya functions,
arXiv:2611.08073v1](https://arxiv.org/abs/2611.08073v1).

Theorem 1.2 gives existence and uniqueness of the whole continuous
entire-function path law from every deterministic state. It covers the
positive GL and Rider–Valkó branches for every real parameter, and the signed
Hua–Pickrell branch for all real `a,b`. Weak solutions use usual filtrations;
uniqueness allows different underlying probability spaces.

Corollary 1.4 identifies the positive zeros of the GL solution started at
`exp(−z)` with Ahn's limiting line ensemble after taking negative logarithms.
The ordered zeros are continuous and count analytic multiplicities, on one
full-measure event for every positive time and every index. The formalisation
also proves existence of the reference ensemble law specified in Definition 1.3.

## Main declarations

Import `LaguerrePolyaEvolutions.MainTheorems` for:

- `LaguerrePolyaEvolutions.theorem1_2_proved`;
- `LaguerrePolyaEvolutions.corollary1_4_proved`;
- `LaguerrePolyaEvolutions.ahnEnsembleExists_proved`.

The exact propositions and defining conventions are in
[LaguerrePolyaEvolutions/Statements.lean](LaguerrePolyaEvolutions/Statements.lean).
[CORRESPONDENCE.md](CORRESPONDENCE.md) gives the paper-to-Lean map, mathematical
assumptions and scope. [CORRECTIONS.md](CORRECTIONS.md) records a proof-local
correction and normalization qualifications.

## Build

Install [Lean using elan](https://github.com/leanprover/elan).
The toolchain is selected by `lean-toolchain`; public package revisions are
fixed by `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

Required companion mathematical libraries are included as local Lake
dependencies under `vendor`. Their namespaces and executable mathematical
source are preserved. See [DEPENDENCIES.md](DEPENDENCIES.md).

## Verify

```sh
python3 verification/check.py
bash scripts/verify.sh
```

The sandboxed Comparator checks the three principal exports, with Lean's
kernel and the independent Nanoda checker. Its challenge contains three
intentional proof placeholders, is excluded from the default build, and has
matching proved solutions. [VERIFICATION.md](VERIFICATION.md) gives the
commands and requirements. [VERIFICATION_REPORT.md](VERIFICATION_REPORT.md)
records the preserved build, Comparator and kernel results and their scope.

## Licence

This project is licensed under the [Apache License 2.0](LICENSE).
Included third-party source retains its applicable licences and notices;
see [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).

[Citation](CITATION.cff) · [Mathematical references](REFERENCES.md) · [Third-party notices](THIRD_PARTY_NOTICES.md)
