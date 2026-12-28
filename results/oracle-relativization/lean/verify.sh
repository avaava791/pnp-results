#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build 2>&1 | tee build.log
# Run all source files directly as well, even on a cached build.
{
  lake env lean Oracle.lean
  lake env lean Machine.lean
  lake env lean Padding.lean
  lake env lean Computable.lean
} 2>&1 | tee actual-axioms.txt
if grep -E 'sorryAx|declaration uses .sorry.|error:' actual-axioms.txt; then
  exit 1
fi
diff -u axioms.txt actual-axioms.txt
