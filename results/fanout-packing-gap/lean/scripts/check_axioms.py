"""Check that every `#print axioms` report in a build log uses only the
standard axioms, and that every `#print axioms` command in src/ was reported."""
import pathlib, re, sys
log = pathlib.Path(sys.argv[1]).read_text()
ok = {"propext", "Classical.choice", "Quot.sound"}
rows = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
bad = [(n, a) for n, a in rows if a and not set(a.split(", ")) <= ok]
expected = sum(len(re.findall(r"^#print axioms ", f.read_text(), re.M))
               for f in pathlib.Path("src").glob("*.lean"))
print(f"axiom reports: {len(rows)} (expected {expected}), nonstandard: {len(bad)}")
if bad or len(rows) != expected:
    for n, a in bad: print("NONSTANDARD", n, a)
    sys.exit(1)
print("OK")
