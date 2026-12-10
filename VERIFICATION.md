# Verification

The source and inventory checks use Python 3.11 or later:

```sh
python3 verification/check.py
bash scripts/verify.sh
```

The source checker validates the exact file inventory, mathematical source
hashes, dependency arrangement, Comparator configuration and placement of
proof placeholders. The verification script then builds the library and
compiles `verification/Check.lean` at the exact principal statement types.
It checks the reported axiom dependencies against `propext`,
`Classical.choice` and `Quot.sound`.

## Sandboxed Comparator

Use Linux, the selected Lean release, Python 3.11 or later, Git, Docker and
Bubblewrap with working user namespaces. Lean 4.35.0 includes the Comparator
exporter, Lean kernel checker and independent Nanoda checker. First populate
the locked public dependencies and their build artifacts in the dedicated
checkout with `lake resolve-deps`, `lake exe cache get` and the ordinary
build, then build the checking image and run:

```sh
docker build --tag laguerre-polya-check:lean435 - < comparators/Dockerfile
bash scripts/verify-comparator.sh .lake/comparator-verification
```

The runner uses an unprivileged offline container and Comparator's supported
Bubblewrap sandbox. It fails if the sandbox cannot be established. It runs
the ordinary build, both Comparator configurations, the axiom probe and
scoped ordinary kernel replay on `LaguerrePolyaEvolutions.MainTheorems`.
The first configuration uses Lean's kernel; the second adds Nanoda.

Comparator compares the three challenge and solution theorem statements and
their trust-relevant definitions, checks the permitted axioms, and replays
the solution export. The only intentional proof placeholders are the three
challenge proofs. The challenge is excluded from the default library build,
and the solution imports the production proofs rather than the challenge.

Set `LEAN_HOME` to the selected toolchain installation if necessary.
`COMPARATOR_IMAGE`, `COMPARATOR_CPUS` and `COMPARATOR_TIMEOUT_SECONDS`
configure the runner. Each run writes command logs and exit statuses to its
output directory. Exact mathematical scope is in
[CORRESPONDENCE.md](CORRESPONDENCE.md), and recorded results are in
[VERIFICATION_REPORT.md](VERIFICATION_REPORT.md).
