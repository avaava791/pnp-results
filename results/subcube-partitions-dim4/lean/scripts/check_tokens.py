"""Reject forbidden tokens in Lean code (comments and strings are ignored)."""
import pathlib, re, sys
BAD = re.compile(r"\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe)\b")

def code_only(s):
    out, i, depth, n = [], 0, 0, len(s)
    while i < n:
        if s.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and s.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if s[i] == "\n" else " "); i += 1; continue
        if s.startswith("--", i):
            while i < n and s[i] != "\n": i += 1
            continue
        if s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            out.append(" " * (j + 1 - i)); i = j + 1; continue
        out.append(s[i]); i += 1
    return "".join(out)

found = False
for f in sorted(pathlib.Path("src").glob("*.lean")):
    for k, line in enumerate(code_only(f.read_text()).splitlines(), 1):
        if BAD.search(line):
            print(f"{f}:{k}: {line.strip()}"); found = True
sys.exit(1 if found else print("no forbidden tokens") or 0)
