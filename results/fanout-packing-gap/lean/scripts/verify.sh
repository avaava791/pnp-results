#!/usr/bin/env bash
# Rebuild everything from source and check the axiom reports.
# Needs elan (Lean toolchain manager). Uses the Mathlib cache; no CI service.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check_tokens.py
lake exe cache get
rm -rf .lake/build   # rebuild this package only (Mathlib stays from the cache)
lake build Tau Dnf 2>&1 | tee build.log
python3 scripts/check_axioms.py build.log
