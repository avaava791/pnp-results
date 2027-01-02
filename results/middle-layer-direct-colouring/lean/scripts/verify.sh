#!/bin/sh
# Rebuild the Lean proofs (Lean 4.34.1, bundled core + Std, no Mathlib, no Lake) and run the cross-checks.
# Usage: from the folder lean/, run  sh scripts/verify.sh   (needs lean 4.34.1 and python3 on the PATH)
set -eu
here=$(cd "$(dirname "$0")/.." && pwd)
if grep -nE '\bsorry\b|\badmit\b|^axiom |native_decide|implemented_by|@\[extern|unsafe' "$here"/src/*.lean | grep -v '#print axioms'; then
  echo "forbidden token found"; exit 1; fi
work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
cp "$here"/src/*.lean "$work/"
cd "$work"; export LEAN_PATH=.
lean --version
for f in Pairs15 Word15 Moment15 Balance15 Direct15 Degrees16; do
  echo "== $f"; lean -DwarningAsError=true -o "$f.olean" "$f.lean"
done
echo "== Lean paint vs. Section 2 rule: all m-sets, 2<=m<=8"
lean --run Dump.lean > dump.txt
python3 -I "$here/scripts/cmp.py" dump.txt
echo "== Lean paint vs. Section 2 rule: random/structured inputs, 9<=m<=129"
python3 -I "$here/scripts/gen_random.py" > words.txt
lean --run Rand.lean < words.txt > rand.txt
python3 -I "$here/scripts/cmp.py" rand.txt
echo "== Section 2 rule vs. Theorem 1 (m<=12)"; python3 -I "$here/scripts/rule.py" 12
echo "== Corollary 3 (m=4,8; intersecting is automatic for m=8)"; python3 -I "$here/scripts/extremal.py"
echo "== Section 5 orbit rule (m<=11)"; python3 -I "$here/scripts/orbit.py" 11
