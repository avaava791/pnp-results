"""Rebuild the Lean project and compare every public theorem audit and test log."""
from pathlib import Path
import re
import subprocess
import sys
import difflib

ROOT = Path(__file__).resolve().parent
LEAN = ROOT / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, cwd):
    return subprocess.run(args, cwd=cwd, text=True, encoding="utf-8", check=True,
                          stdout=subprocess.PIPE).stdout


def check_log(path, actual):
    expected = path.read_text(encoding="utf-8")
    if expected != actual:
        diff = difflib.unified_diff(expected.splitlines(), actual.splitlines(),
                                    fromfile=path.name, tofile="local")
        raise SystemExit("\n".join(diff))


def verify_lean():
    version = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    installed = run(["lean", "--version"], LEAN)
    if f"version {version}," not in installed:
        raise SystemExit(f"Expected Lean {version}. Got {installed}")
    print(installed.strip(), flush=True)
    files = sorted((LEAN / "Slice").glob("*.lean"))
    expected = []
    for path in [LEAN / "Slice.lean", LEAN / "Axioms.lean"] + files:
        source = path.read_text(encoding="utf-8")
        if re.search(r"\b(sorry|admit|native_decide|implemented_by|unsafe)\b|"
                     r"@\[\s*extern|^\s*(?:private\s+)?axiom\s", source, re.M):
            raise SystemExit(f"Check proof source {path.name}")
        if path in files:
            ns = set(re.findall(r"^namespace (\S+)", source, re.M))
            if len(ns) != 1:
                raise SystemExit(f"Unexpected namespaces in {path.name}")
            names = re.findall(r"^(?:@\[\w+\]\s+)?theorem (\w+)", source, re.M)
            expected += [next(iter(ns)) + "." + name for name in names]
    if len(expected) != 93 or len(set(expected)) != len(expected):
        raise SystemExit("Unexpected theorem inventory")
    # Build only this package, then invoke Lean directly on the audit file.
    subprocess.run(["lake", "build"], cwd=LEAN, check=True)
    ax = run(["lake", "env", "lean", "Axioms.lean"], LEAN)
    actual = []
    for line in ax.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|"
                         r"depends on axioms: \[([^]]*)\])", line)
        if not m or (m[2] and not set(m[2].split(", ")) <= ALLOWED):
            raise SystemExit(f"Unexpected axiom report {line!r}")
        actual.append(m[1])
    if actual != expected:
        raise SystemExit("The audit did not cover all expected names in order")
    check_log(LEAN / "axioms.log", ax)
    print(f"Lean theorem reports matched: {len(actual)}", flush=True)


def main():
    verify_lean()
    for name in ("audit_colors", "audit_small", "cross_terms", "parameters"):
        p = ROOT / "checks" / (name + ".py")
        out = run([sys.executable, "-I", p.name], p.parent)
        check_log(p.with_suffix(".log"), out)
        print(p.name, "matched")


if __name__ == "__main__":
    main()
