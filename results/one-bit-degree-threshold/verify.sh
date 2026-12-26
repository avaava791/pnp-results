#!/usr/bin/env bash
# Run from a fresh checkout for a clean build. No external Lean packages.
set -euo pipefail
cd "$(dirname "$0")/lean"
export LC_ALL=C
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean --version
lake build 2>&1 | tee "$tmp/build"
if grep -Ei 'warning:|error:' "$tmp/build"; then exit 1; fi
lake env lean -DautoImplicit=false -DwarningAsError=true Axioms.lean | tee "$tmp/check"
python3 - "$tmp/check" "$tmp/modules" <<'PY'
from pathlib import Path
import re, sys
names = re.findall(r'^#print axioms (\S+)', Path('Axioms.lean').read_text(), re.M)
out = Path(sys.argv[1]).read_text()
if not names or len(names) != len(set(names)):
    sys.exit('Missing or duplicated axiom checks')
for name in names:
    s = re.search(r"^'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]$", out, re.M)
    if not s or set(s[1].split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
        sys.exit('Unexpected axiom list for ' + name)
print('Axiom lists checked', len(names))
files = sorted(Path('.').glob('*.lean'))
for f in files:
    if re.search(r'\b(sorry|admit|axiom|opaque|native_decide|implemented_by|extern)\b', f.read_text()):
        sys.exit('Check source ' + str(f))
modules = [f.stem for f in files if f.name != 'Axioms.lean']
objects = sorted(p.stem for p in Path('.lake/build/lib/lean').glob('*.olean'))
if not modules or modules != objects:
    sys.exit('Mismatch between sources and object files. Use a clean checkout.')
Path(sys.argv[2]).write_text(''.join(m+'\n' for m in modules))
print('Project modules built', len(modules))
PY
diff -u axioms.log "$tmp/check"
LEAN_PATH="$(lake env printenv LEAN_PATH)"
checker="$(lake env which leanchecker)"
export LEAN_PATH checker
xargs -n 1 -P "${REPLAY_JOBS:-1}" sh -ec '"$checker" "$1"' -- < "$tmp/modules"
echo "Modules replayed by leanchecker $(wc -l < "$tmp/modules")"
