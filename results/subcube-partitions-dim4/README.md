# The minimum size of tight irreducible subcube partitions of {0,…,q−1}^4

[Read the paper (PDF)](paper/main.pdf) · avaava791 · v0.1.0 · 2 January 2027 · Research paper, not peer-reviewed

## Abstract

A subcube partition of [q]^n = {0,…,q−1}^n is a partition into subcubes. It is tight if every coordinate is fixed by some part, and irreducible if no set of at least two but not all parts has a subcube as its union. Filmus, Hirsch, Kurz, Ihringer, Riazanov, Smal and Vinyals (*Irreducible subcube partitions*, arXiv:2212.14685v4, Conjecture 4; Electronic Journal of Combinatorics 30(3) (2023), P3.29, Conjecture 66) conjectured that for n ≥ 3 and q ≥ 2 the minimum size of a tight irreducible subcube partition of [q]^n is (n−1)q(q−1)+1. They proved the upper bound and the case n = 3, and verified n = 4 by computer for q ≤ 6. We prove the case n = 4 for all q ≥ 2: every tight irreducible subcube partition of [q]^4 has at least 3q(q−1)+1 parts, so the minimum is exactly 3q(q−1)+1. The proof splits into a "star" case and a "triangle" case according to how the two-dimensional parts fix coordinates. The lower bound, the upper-bound construction (for all n ≥ 3) and the exact value are checked in Lean 4 with Mathlib (standard axioms only).

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| Every tight irreducible subcube partition of [q]^4, q ≥ 2, has at least 3q(q−1)+1 parts | Lean-checked (standard axioms only) | `lean/src/SubcubeFour.lean`: `APos` |
| Upper bound of Filmus et al. (their Theorem 3.3): for all n ≥ 3, q ≥ 2 there is a tight irreducible partition with (n−1)q(q−1)+1 parts | Lean-checked (known theorem, formalized here) | `lean/src/Upper.lean`: `SubcubeFour.Upper.upper_bound_general` |
| The minimum for n = 4 is exactly 3q(q−1)+1 for every q ≥ 2 | Lean-checked | `lean/src/Exact.lean`: `min_size_eq` |
| Explicit extremal partitions for q = 2 (7 parts, star type) and q = 3 (19 parts, triangle type) | Lean-checked (kernel `decide`) | `lean/src/Witness.lean`: `QPos_sharp_at_two`, `QPos_sharp_at_three`, `F2_type`, `F3_type` |
| The Lean definitions are those of Filmus et al. (Definitions 2.2, 2.3, 3.1) | Argued in the paper (§6, Formal verification); checked by the independent AI review (Codex) | `lean/src/Q.lean` |
| Conjecture 4 for n ≥ 5 | Open in this paper | paper, §8 |

## What is not claimed

- Nothing here bears on P vs NP.
- Conjecture 4 for n ≥ 5 is not addressed; the paper lists n = 5 as an open question.
- Novelty: as far as we found, the lower bound is new for q ≥ 7. For q ≤ 6 it was verified by computer by Filmus et al.; q = 2 was settled for all n in December 2026 (arXiv:2612.42118, communicated by Yuval Filmus, and independently by Y. Niu, with a Lean formalization). The upper-bound construction is that of Filmus et al. The literature search cannot guarantee priority.
- Not reviewed by human experts.

## Definitions

Own definitions in `lean/src/Q.lean` (Mathlib has no subcube partitions): `Subcube.Cube q n := Fin n → Option (Fin q)` (`none` = free coordinate), its point set `Cube.pts`, `IsPartition` (pairwise disjoint point sets covering `Fin n → Fin q`), `Reducible` (some subfamily G with 1 < |G| < |F| has a subcube as its union), `Tight` (every coordinate is fixed by some part), and the statement `QPos`. They follow Definitions 2.2, 2.3 and 3.1 of Filmus et al. word for word. Partitions are `Finset`s of words; for q ≥ 2 every word has a nonempty point set and distinct parts of a partition are distinct words, so nothing is lost. `lean/REPRODUCE.md` §4 shows how to print the definitions and check that the main theorem refers to them.

## Prior work and novelty check

Searched on 1 January 2027 and rechecked on 2 January 2027: arXiv through alphaXiv (terms: subcube partition, irreducible subcube partition, tight irreducible, q-ary; full-text reading of 2212.14685 v1 and v4, the journal version, 2612.42118 and Niu's paper), general web search, GitHub code and repository search ("irreducible subcube partition", "tight irreducible", "SubcubePartition", "2212.14685", Lean renderings of 3q(q−1)+1), the Hexagon preprint server, the `formal-conjectures` repository, MathOverflow and Math StackExchange, and X/Twitter via web search (no results). Closest prior work: Filmus et al. (the conjecture, the upper bound, n = 3, computer checks); the binary case q = 2 (arXiv:2612.42118; Niu, with Lean); Niu's Lean proof of the minimum among expansions of binary partitions for all n, which leaves the general q-ary case open. arxiv.org, Semantic Scholar and OpenAlex were not reachable from our environment, so citing works were not listed systematically; Google Scholar was not used. Details: paper, §7.

## Lean

- Folder `lean/`. Toolchain `lean-toolchain` (Lean 4.34.1). Mathlib tag `v4.34.1` (commit `d13f23b723b8a846827a245b89c10fc7d3f11612`), pinned in `lake-manifest.json`.
- Check: `cd lean && bash scripts/verify.sh` (SHA-256 sums, common prefix `Q.lean`, forbidden tokens `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`; fetches the Mathlib cache; type-checks the five files; checks every `#print axioms` report).
- Axioms: all 63 reports depend at most on `propext`, `Classical.choice`, `Quot.sound`; see `lean/axioms.log`. One option, `set_option maxHeartbeats 2000000 in`, is used for one theorem (`SubcubeFour.Main.coreK`). About 1.5 GB of memory and a few minutes after the cache download. No CI service was used.
- Each file is self-contained (only `import Mathlib`) and begins with `Q.lean` byte for byte. `lean/REPRODUCE.md` gives the step-by-step checks and the expected output; `lean/PROVENANCE.md` records where the files came from.

## Use of AI

The problem (Conjecture 4 of Filmus et al.) was chosen by the author. The proofs were found and formalized with substantial assistance from AI systems: Anthropic's Claude found the proof, wrote the Lean development and the paper, and did the literature search; OpenAI's Codex refereed the result independently twice (the definitions against Filmus et al., a rebuild of the Lean files, the Lean tags in the paper; final verdict: survives, no mathematical error found), and its recommended corrections to the paper and the instructions were applied. The author set the direction and decided on publication. Not reviewed by human experts.

## How to cite

See [CITATION.cff](CITATION.cff).
