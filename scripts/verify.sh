#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
lake build
lake build ComparatorChecks.Solution
mkdir -p .lake/verification
lake env lean -DautoImplicit=false -DwarningAsError=true verification/Check.lean > .lake/verification/axioms.log 2>&1
cat .lake/verification/axioms.log
python3 verification/check.py --axiom-log .lake/verification/axioms.log
