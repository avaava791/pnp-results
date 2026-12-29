# Subword reachability for words of involutions: an L / NL-complete dichotomy by the noncommutation graph

[Read the manuscript](manuscript.md) · avaava791 · v0.1.0 · 29 December 2026 · Research draft, not peer-reviewed

## Abstract

A word of involutive permutations of a finite set and two points $s,t$ are given. A token starts at $s$ and at each letter either waits or applies the letter. Can it reach $t$? Equivalently: does some subword map $s$ to $t$ (temporal-matching reachability; the orbit version of subset sum in groups). Let $\Gamma$ be the noncommutation graph on the distinct letters, restricted to the static orbit of $s$. If $\Gamma$ has maximum degree $\le1$, the problem is in deterministic logspace. Already for periodic words $(ABC)^m$ with $\Gamma=P_3$ or $\Gamma=K_3$ it is NL-complete. Hence, for every fixed hereditary graph class $\mathcal C$, under the promise $\Gamma\in\mathcal C$: L if $P_3,K_3\notin\mathcal C$, NL-complete otherwise. Counting trajectories splits the same way (FL versus #L-complete). For general permutations, one noncommuting pair already gives NL-completeness (and #L-hardness of counting).

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| Max degree $\le1$ ⇒ L (orbit bound $\lvert\Omega\rvert\ge2^k$, Kane-type abelian subset sum) | Paper proof; brute-force checks | §2; `checks/indep_threshold.py`, `checks/kstats.py` |
| $(ABC)^m$ with $\Gamma=P_3$ or $K_3$ is NL-complete (parsimonious) | Paper proof; brute-force checks; height argument and $K_3$ noncommutation lemmas checked in Lean 4 (local, core only) | §3; `checks/indep_ports.py`, `checks/indep_k3.py`, `checks/codex_ports.py`; `lean/Ports.lean` |
| Hereditary dichotomy (promise version) | Paper proof from the two above | Cor. 3 |
| General permutations: commuting ⇒ L; $\Gamma=K_2$ ⇒ NL-complete; counting #L-hard (scaled by $4^m$) | Paper proof; brute-force checks | §3.1; `checks/indep_count_and_k2.py`, `checks/indep_k2_count.py` |
| Counting: FL for max degree $\le1$, #L-complete for $P_3$/$K_3$ | Paper proof; the FL pipeline implemented literally and checked against brute force (65 instances) | §4; `checks/indep_count_fl.py` |
| Full reductions and space bounds in Lean | Not formalized | — |
| L versus NL on unrestricted inputs | Open | — |

## What is not claimed

- This does not separate or relate L and NL. It locates where the noncommutation structure stops giving a deterministic logspace algorithm.
- Novelty is not established. The ingredients (Reingold, Kane, dihedral structure) are standard.
- The recognition problem "$\Gamma\in\mathcal C$" for an arbitrary hereditary class is not addressed (promise problem).

## Definitions

Own definitions (finite permutations given as tables; types = restrictions to the orbit of $s$). The Lean file uses its own small relations (`Path`, `block`); it formalizes local lemmas, not the reductions or space classes.

## Prior work and novelty check

Closest: Lohrey–Zetzsche, knapsack in graph groups (TC⁰/LogCFL/NP by commutation graph, element version, Artin not Coxeter); Lohrey–Rosowski–Zetzsche, membership problems in finite groups (element version of subset sum in permutation groups is NP-complete); Kane, unary subset sum in L; Austin–Bose–Mazzocchi–Totzke (temporal reachability NL-complete); Casteigts–Corsini–Sarkar (proper temporal graphs); result 11 of this repository (two choices per layer). Searched 29 Dec 2026: arXiv (alphaXiv search and arXiv API), web, GitHub. Terms included: temporal reachability NL-complete / logspace, subset sum permutation groups, knapsack right-angled Coxeter, products of involutions reachability, periodic temporal graphs, nondeterministic permutation branching programs. No identical statement found; absence is not claimed.

## Checks

- Python 3.12–3.13, no external packages. Run from `checks/`: `python3 -I indep_threshold.py 1 1500`, `python3 -I kstats.py`, `python3 -I indep_ports.py 5`, `python3 -I indep_k3.py 9`, `python3 -I indep_count_and_k2.py`, `python3 -I indep_k2_count.py`, `python3 -I indep_count_fl.py 21 25`. Outputs in `logs/`. These are correctness checks of the reductions and formulas, not logspace implementations.
- `codex_counts.py`, `codex_ports.py`: independent checks by the second reviewer.

## Lean

- Toolchain: `lean/lean-toolchain` (Lean 4.34.1, core only, no Mathlib). Build: `cd lean && lean Ports.lean`.
- Axioms (recorded by the second reviewer; not rebuilt by the publisher): `Ports.avoidDead` depends on `[propext, Quot.sound]`; `Ports.triangle` depends on no axioms. The file also contains the earlier local lemmas of the $(ABC)^m$ construction.

## Use of AI

Derivations, checks and the manuscript were produced with Anthropic's Claude and OpenAI's Codex: Theorem 1 and the $P_3$ reduction come from a Codex research log; Claude reviewed them, added the $K_3$ case, the hereditary dichotomy, the general-permutation and counting results, and the prior-work search; Codex then independently refuted the draft (no fatal counterexample) and supplied fixes. The author set the direction and decided on publication. Not reviewed by human experts.

## How to cite

See [CITATION.cff](CITATION.cff).
