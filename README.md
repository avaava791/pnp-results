# pnp-results

Author: avaava791 (independent researcher). Japanese version: [README_ja.md](README_ja.md).

Public record of results from a long-term research program on the P vs NP problem: circuit lower bounds, proof complexity, and the provability of P vs NP. Each result lives in its own folder under `results/` with its manuscript, Lean 4 sources, and verification records.

**None of the results here resolves P vs NP or claims to.** Each result states exactly what is proved, in which model, and what is not proved.

## Results

| # | Date | Result | Area | Status | Where |
|---|---|---|---|---|---|
| 1 | 2026-11-29 | Exponential lower bound for tree-like Res(⊕) refutations of sparse linear systems with errors encoded by a counter (v0.1.1) | Proof complexity | Proved on paper; part formalized in Lean 4; computer-assisted part not fully independently checked; not peer-reviewed | Separate repository: [avaava791/h1-treelike-resxor](https://github.com/avaava791/h1-treelike-resxor), DOI [10.5281/zenodo.24644947](https://doi.org/10.5281/zenodo.24644947) |
| 2 | 2026-12-26 | Equality in parity certificates for XORs of Boolean functions (v0.1.0) | Boolean functions | Paper proofs, conditional matching lemma checked in Lean 4, finite tests, not peer-reviewed | [Manuscript and checks](results/xor-parity-certificates/) |
| 3 | 2026-12-26 | A Lean formalization of the Ben-David–Halevi characterization of the provability of P ≠ NP in PA + true Π₁ sentences (v0.1.1) | Provability of P vs NP | Machine verification of a known theorem in Lean 4 (250 audited statements, standard axioms only); not peer-reviewed | [Note and Lean project](results/bdh-theorem4/) |
| 4 | 2026-12-26 | Odd thresholds for parity certificates of XOR powers: $M_R(d)=2^{\Theta(d^2)}$ and PSPACE-completeness of finiteness (v0.1.1) | Boolean functions, complexity | Paper proofs; upper bound checked in Lean 4 without hypotheses, lower bound and hardness only conditionally; finite checks; not peer-reviewed | [Manuscript and checks](results/odd-thresholds-xor-powers/) |
| 5 | 2026-12-26 | Few NOT gates for monotone compositions of disjoint blocks (v0.1.1) | Negation-limited circuits | Upper bound checked in Lean 4 on CSLib Frontier (standard axioms only); asymptotic readings on paper; not peer-reviewed | [Proof and Lean project](results/t3poly-block-negations/) |
| 6 | 2026-12-26 | Few NOT gates for monotone compositions of local functions with overlapping supports (v0.1.1) | Negation-limited circuits | Paper proof, AI-reviewed, finite checks; not formalized; not peer-reviewed | [Manuscript and checks](results/local-families-negations/) |
| 7 | 2026-12-26 | One cheaper help bit saves only a vanishing fraction of circuit size: $D(H)/H\to1$ (v0.1.0) | Circuit complexity | Lower bound checked in Lean 4 (standard library only); a stronger square-root estimate is excluded as unverified; not peer-reviewed | [Manuscript and Lean project](results/one-bit-help-savings/) |
| 8 | 2026-12-26 | A Lean-checked BPP criterion from semantic circuit-checking sentences, with a paper proof of Theorem A* for PV₁ (v0.1.1) | Bounded arithmetic, complexity | Variant checked in Lean 4 on CSLib Frontier (semantic consequence from true universal sentences, not PV₁ derivability); full theorem on paper only; not peer-reviewed | [Manuscript and Lean project](results/pspace-consistency-lean/) |
| 9 | 2026-12-26 | One cheaper bit for quadratic and cubic Boolean functions. The worst-case residual fractions tend to $2/3$ and $1$ (v0.1.0) | Circuit complexity | Finite bounds and integer convergence estimates checked in Lean 4. Not peer-reviewed. | [Short note and Lean project](results/one-bit-degree-threshold/) |
| 10 | 2026-12-28 | A partial Lean formalization of Kintali, "NEXP ⊄ TC⁰ / NSUBEXP ⊄ NC¹": Lemma 2.1, the Section 3.3 inductive step and the TC⁰ → NC¹ simulation, completing two open steps of Fortnow's Lean development (v0.1.0) | Circuit lower bounds | Lean-checked on Fortnow's definitions (standard axioms only); final theorem's classical parts and the packed-label assembly not formalized; no error found in the paper; not peer-reviewed | [README and Lean project](results/kintali-lean/) |
| 11 | 2026-12-28 | Two choices per layer and a path of conflicts (v0.1.0) | Space complexity | Paper proofs for explicit permutation tables. No resolution of L vs NL. Not peer-reviewed. | [Manuscript](results/two-choices-per-layer/Path.pdf) · [Scope](results/two-choices-per-layer/) |
| 12 | 2026-12-29 | Subword reachability for words of involutions: an L / NL-complete dichotomy by the noncommutation graph (v0.1.0) | Space complexity | Paper proofs, brute-force checks, local lemmas in Lean 4; no resolution of L vs NL; novelty not established; not peer-reviewed | [Manuscript and checks](results/involution-subword-reachability/) |
| 13 | 2026-12-30 | A Z₂ lift for subword reachability: the lamplighter group in its natural action is in L (v0.1.0) | Space complexity | Reduction correctness Lean-checked (Mathlib, standard axioms only); space bounds (Reingold, Kane, composition) on paper; Cor. 2–3 conditional on result 12; novelty not established; not peer-reviewed | [Manuscript and Lean project](results/z2-lift-subword-reachability/) |
| 14 | 2027-01-02 | How many fan-out points does it take to break packing equals covering in monotone circuits? Exact values of the maximum τ given ν and the number of fan-out points in large regions, and the depth-two formula (v0.1.0) | Monotone circuits | Lower bound for all parameters, exact values for r ≤ 7, r = 9, k ≤ 3 and k, r both odd Lean-checked (Mathlib, standard axioms only); general conjecture open; 1970s fan-out literature not fully read; not peer-reviewed | [Note and Lean project](results/fanout-packing-gap/) |
| 15 | 2027-01-02 | A linear-time rule for balanced colourings of complementary middle-layer sets, answering a remark of Bárány–Lim, uniformly for all m including powers of two (v0.1.0) | Extremal combinatorics | Colouring theorem Lean-checked for an equivalent indicator-sum form (Lean core, standard axioms only); its match with the stated rule checked by computer; complexity and corollary on paper; existence already known (Brace–Daykin 1972, not read in the original); not peer-reviewed | [Note and Lean sources](results/middle-layer-direct-colouring/) |
| 16 | 2027-01-02 | The minimum size of tight irreducible subcube partitions of {0,…,q−1}^4 is exactly 3q(q−1)+1 for every q ≥ 2: the case n = 4 of Conjecture 4 of Filmus et al. (v0.1.0) | Combinatorics (subcube partitions) | Lower bound, upper-bound construction and exact minimum Lean-checked (Mathlib, standard axioms only); independently refereed by OpenAI's Codex, no error found; new for q ≥ 7 as far as we found; n ≥ 5 open; not peer-reviewed | [Paper and Lean project](results/subcube-partitions-dim4/) |

New results are added as folders `results/<name>/` (see [`results/_template/`](results/_template/)).

## Standards for what is published here

- **Lean-checked claims** come with build instructions, pinned toolchain and dependency versions, and the output of `#print axioms`. Only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are accepted. Anything stated with `sorry` is labeled "statement only".
- **Definitions matter.** Where a result uses its own definitions instead of standard library ones (Mathlib, CSLib), the difference is stated.
- **Novelty** is claimed only after a search of GitHub, arXiv, X and the literature; search terms and sources are recorded with each result.
- **Every result has a "Claims and their status" table** separating what is proved, computer-assisted, cited, and open.
- Results are published when reached, as dated and versioned records.

## Use of AI

Derivations, computations, checks, Lean formalizations and documents are produced with AI systems (mainly Anthropic's Claude, also OpenAI's models); the author sets the direction and makes the decisions. Unless a result's folder says otherwise, the work has not been reviewed by human experts.

## Citing

Each result folder says how to cite it (`CITATION.cff` in the folder, and a Zenodo DOI where one exists).

## License

Code (`*.lean`, `*.py`, `*.sh`, `*.toml`, configuration `*.json`): Apache-2.0 ([`LICENSE`](LICENSE)). Manuscripts, documentation (`*.md`), and data or logs produced by scripts: CC BY 4.0 ([`LICENSE-TEXT`](LICENSE-TEXT)).
