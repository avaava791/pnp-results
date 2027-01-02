# How many fan-out points does it take to break packing equals covering in monotone circuits?

[Read the note (PDF)](paper/main.pdf) · avaava791 · v0.1.0 · 2 January 2027 · Research note, not peer-reviewed

## Abstract

For a single-output monotone AND/OR circuit let ν be the maximum number of pairwise disjoint sets of inputs each forcing the output to 1, and τ the minimum number of inputs whose deletion forces the output to 0 (the matching and transversal numbers of the clutter of minimal true sets). For read-once circuits τ = ν. Let M(k, r) be the largest τ over circuits with ν = r and exactly k vertices (inputs included) of out-degree at least two. With p = r + 1 and H = ⌊p²/4⌋ we give an explicit candidate B(k, r), prove B(k, r) ≤ M(k, r) ≤ B(k, r) + ⌊p/4⌋ for all k ≥ 0, r ≥ 1, and prove M(k, r) = B(k, r) whenever r ≤ 7, r = 9, k ≤ 3, or k and r are both odd, plus explicit numerical regions. For depth-two circuits (monotone DNF) the exact maximum is r + max_{0≤t≤min(k,r)} (k − t − ⌊k/(t+1)⌋). All theorems stated as proven are checked in Lean 4 with Mathlib (standard axioms only). We conjecture M = B everywhere; the smallest open cases have r = 8, k ≥ 4.

B(k, r) = r if k = 0; r + ⌊k²p/(4(k+1)) + 1/2⌋ if k is even and 0 < k ≤ r; r + ⌈(k−1)H/p⌉ otherwise.

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| B(k, r) ≤ M(k, r) for all k ≥ 0, r ≥ 1 | Lean-checked (standard axioms only) | `lean/src/Uniform.lean`: `Lower.uniform` |
| Upper bounds: M ≤ r + ⌊kH/p⌋, the refinement when p divides kH, the two-column bound, and M ≤ B + ⌊p/4⌋ | Lean-checked | `Lower.cap_bound`, `Lower.error_bound` |
| M = B for r ≤ 7 or r = 9 (all k) | Lean-checked | `lean/src/Finish.lean`: `Lower.initial` |
| M = B for k ≤ 3; for k, r both odd; and in two explicit numerical regions | Lean-checked | `Lower.settled`, `Lower.resolved` |
| The finite-search definition of M equals the maximum of τ over circuits | Lean-checked | `lean/src/Complete.lean`: `Build.dagMaximum` |
| A smallest counterexample needs k ≥ 4, r = 8 or r ≥ 10, k or r even, and M(k,r) ≥ M(k,r−1)+2 | Lean-checked | `Lower.remaining` |
| Depth two (monotone DNF): exact maximum, attained by antichains | Lean-checked | `lean/src/DnfFormula.lean`: `DnfFormula.transversalNum_le_MDNF`, `DnfFormula.isGreatest_MDNF_antichain` |
| sup τ/ν = ⌊k/2⌋ + 1; M(k,r)/k → H/p for fixed r | Paper (short derivation from the Lean statements) | note, Corollary 3.4 |
| M(k,17) = B(k,17) for all k; M(4,r) = B(4,r) for 4 ≤ r ≤ 63 | Hand proof plus finite computation in project reports; not formalized, not reviewed by us | note, Remark 3.7 |
| M = B for all k, r | Open (conjecture) | note, §7 |

## What is not claimed

- Nothing here bears on P vs NP.
- The general conjecture M = B is open. In Lean, every even r ≥ 8 with k ≥ 4, and some even k for odd r ≥ 11, remain open.
- Novelty is not fully established. The full texts of Hayes (1974, 1975) and Macii (1995) on fan-out indices could not be read; from their abstracts and citing papers they minimize fan-out for a given function and do not consider ν or τ.
- The depth-two formula is elementary; it is included for completeness, not claimed as a new result on its own.

## Definitions

Own definitions (no standard library counterpart exists): a circuit `DAG.Graph` has vertices 0, …, out, a finite predecessor set `pred i ⊆ {0, …, i−1}` (no multiple edges), a gate type, and every vertex reaches the output; inputs are the vertices without predecessors; the fan-out number is the number of vertices with at least two successors. `Packed p`: p input-disjoint true assignments. `Stop b`: an assignment with at most b inputs false and output false. `Build.spectrum k r`: exact τ values over circuits with fan-out number k and ν = r. `M` (`Enumeration.M`) is defined by a finite search over local states and identified with the circuit maximum by `Build.dagMaximum`. The depth-two development uses Mathlib's `Set.PairwiseDisjoint` and `sInf`.

## Prior work and novelty check

Searched on 1 January 2027 (arXiv via alphaXiv, the web, bibliographic pages, GitHub), with generic terms only: bounds on the transversal number in terms of the matching number and the number of fan-out points; Menger/König-type theorems for fan-out-limited monotone formulas; hypergraph bounds by the number of vertices of degree at least two. Closest known: τ = ν for series–parallel (read-once) networks (Menger, Ford–Fulkerson); Gurvich's characterization of read-once functions; C = bs for read-once functions (Morizumi 2014); ν = bs(f,0), τ = C(f,0) for monotone f; resilience in databases; packing/idealness of clutters. We found no result fixing ν and the number of fan-out points. Details: note, §8.

## Lean

- Folder `lean/`. Toolchain: `lean-toolchain` (Lean 4.36.0). Mathlib tag `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), pinned in `lake-manifest.json`.
- Build and check: `cd lean && bash scripts/verify.sh` (rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`; fetches the Mathlib cache; rebuilds this package; checks every `#print axioms` report).
- Axioms: all 372 reports (359 main development, 13 depth two) depend at most on `propext`, `Classical.choice`, `Quot.sound`; see `lean/axioms.log`. Rebuild time about 1.5 minutes on 4 cores after the cache download. No CI service was used.
- `lean/PROVENANCE.md` records where each source file came from, with SHA-256 sums.

## Use of AI

The problem was posed by the author. The candidate formula, the proofs and the main Lean development were produced with OpenAI's Codex/GPT models. Anthropic's Claude (Opus 5.5 and Fable 5.2) formalized the depth-two formula, rebuilt and cross-checked the Lean development, did the literature search, wrote the note, and refereed it once (a different model family from the main development). The author set the direction and decided on publication. Not reviewed by human experts.

## How to cite

See [CITATION.cff](CITATION.cff).
