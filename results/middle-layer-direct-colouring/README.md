# A linear-time rule for balanced colourings of complementary middle-layer sets

[Read the note](paper/paper.md) · avaava791 · v0.1.0 · 2 January 2027 · Research note, not peer-reviewed

## Abstract

Bárány and Lim (arXiv:2512.03273, Theorem 1.5) proved that the m-subsets of a 2m-set can be coloured red and blue so that complementary sets get different colours and every point lies in equally many red and blue sets when m ≥ 2 is not a power of two. When m is a power of two the best possible imbalance (+3 on m/2 points, −1 on the rest) is attained. Their construction is greedy, and they remark that they could not find a direct colouring. We give one explicit rule that computes the colour of a given m-set from that set alone, in O(m) time and O(log m) working space, uniformly for all m ≥ 2, powers of two included. When m is a power of two it also gives a direct membership test for a regular intersecting family of the maximum size C(2m−1, m−1) − 3 (Ihringer–Kupavskii). For m not a power of two, a polynomial-time direct rule also follows from a standard cyclic-orbit argument, recorded in the note. The contribution is therefore the uniform linear-time rule, not the mere existence of some efficient rule.

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| Theorem 1: antisymmetry, values ±1, degree differences 0, or +3/−1 for powers of two, for all m ≥ 2 | Lean-checked for `paint`, an indicator-sum formulation of the rule (standard axioms only) | `lean/src/Direct15.lean`: `Color15.direct`; `lean/src/Degrees16.lean`: `Color16.paper` |
| Remark 4: 2d_ij = d_i + d_j for any complement-antisymmetric colouring | Lean-checked (for `paint`); holds in general by the paper argument | `Color15.joint_diff` |
| `paint` equals the rule as written in §2 of the note | Term-by-term correspondence on paper; checked by computer on all m-sets for m ≤ 8 and on 11,700 further inputs up to m = 129; not proved in Lean | note, Verification; `lean/scripts/` |
| Proposition 2: O(m) time, O(log m) space (word-RAM) | Proved on paper | note, §4 |
| Corollary 3: regular intersecting family of size N − 3 for m a power of two | Proved on paper; checked by computer for m = 4, 8 | note, §4 |
| §5: orbit-based polynomial-time rule for m not a power of two | Proved on paper; checked by computer for m ≤ 11 | note, §5 |

## What is not claimed

- Nothing here bears on P vs NP.
- Existence of the colourings is not new: for m not a power of two it goes back to Brace and Daykin (1972), as cited by Ihringer and Kupavskii; for m a power of two the same degree pattern appears in the proof of Ihringer–Kupavskii, Theorem 25.
- The original text of Brace and Daykin (1972), Example 1, could not be consulted. If it contains an explicit rule, the novelty claimed here is smaller.
- No priority claim beyond the uniform linear-time rule.

## Definitions

Own definitions in Lean core (no Mathlib): a set is a `List Bool` of length 2m; `paint` returns +1, −1, or 0 off the middle layer; `diff n i` and `joint n i j` are signed sums over all words; `Color16.degree` recounts red and blue sets by filtering the list of all words. The correspondence between `paint` and the rule is explained in the note.

## Prior work and novelty check

Searched on 1–2 January 2027: arXiv (via alphaXiv) and the web for the paper title, 2512.03273, "direct coloring", regular intersecting families, Brace–Daykin; GitHub code search for 2512.03273 and the title. Closest known: Brace–Daykin 1972 (existence, m not a power of two), Ihringer–Kupavskii (arXiv:1709.10462, Theorems 24–25), and a Lean formalization of Bárány–Lim's existence theorem in google-deepmind/formal-papers-2025. We found no explicit rule answering the remark.

## Lean

- Folder `lean/`. Toolchain: `lean-toolchain` (Lean 4.34.1). Only Lean's bundled core and Std libraries; no Mathlib, no Lake.
- Build and check: `cd lean && sh scripts/verify.sh` (rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`; rebuilds the six modules with warnings as errors; runs the cross-checks). About two minutes. No CI service was used.
- Axioms: every `#print axioms` report depends at most on `propext`, `Classical.choice`, `Quot.sound`; see `lean/axioms.log`.
- `lean/PROVENANCE.md` records where the files came from, with SHA-256 sums.
- The note is in Markdown (`paper/paper.md`); `paper/paper.tex` is a pandoc conversion that has not been compiled yet.

## Use of AI

The rule and the Lean formalization were produced with OpenAI's Codex models. Anthropic's Claude (Opus 5.5) rebuilt and cross-checked the Lean development, implemented the rule independently, found the orbit-based comparison rule, did the literature search, rewrote the note, and had it refereed once by a separate Claude instance (verdict: minor revision; response in `paper/REVIEW_RESPONSE.md`). The author set the direction and decided on publication. Not reviewed by human experts.

## How to cite

See [CITATION.cff](CITATION.cff).
