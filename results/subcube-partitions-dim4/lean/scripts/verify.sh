#!/usr/bin/env bash
# Check the five Lean files and their axiom reports.
# Needs elan (Lean toolchain manager). Uses the Mathlib cache; no CI service.
set -euo pipefail
cd "$(dirname "$0")/.."
(cd src && sha256sum -c --quiet ../SHA256SUMS)   # the files the paper refers to
for f in SubcubeFour Upper Exact Witness; do
  cmp -n 2056 src/Q.lean "src/$f.lean"   # every file begins with Q.lean, byte for byte
done
python3 scripts/check_tokens.py
lake exe cache get
: > build.log
for f in Q SubcubeFour Upper Exact Witness; do
  echo "== src/$f.lean" | tee -a build.log
  lake env lean "src/$f.lean" 2>&1 | tee -a build.log
done
python3 scripts/check_axioms.py build.log
