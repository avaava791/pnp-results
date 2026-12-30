# A Z₂ lift for subword reachability: the lamplighter group in its natural action is in L

[Read the manuscript](manuscript.md) · avaava791 · v0.1.0 · 30 December 2026 · Research note, not peer-reviewed

## Abstract

Subword reachability asks, for a word of permutations of a finite set and two points $s,t$, whether some subword maps $s$ to $t$. We show the following. Suppose the partition is given with the input. If every letter preserves a partition of the set into pairs, and the induced problem on the pairs (for all factors of the word) is in deterministic logspace, then so is the original problem. The proof restricts the layered graph to edges lying on some $s$–$t$ path and reduces to undirected reachability in a double cover. The argument relies on $\mathbb Z_2$ having two elements. Its one-step form fails for $\mathbb Z_3$ labels, where the complexity is open, and for two bits taken at once. Two bits are still handled by applying the lemma twice. As a consequence, the lamplighter group $\mathbb Z_2\wr\mathbb Z_k$ in its natural action on $\mathbb Z_k\times\mathbb Z_2$ gives a logspace problem for every $k$. The correctness of the reduction is checked in Lean 4 with Mathlib; the space bounds (Reingold, Kane, composition) are on paper. The regular action of the lamplighter group and general 2-groups remain open.

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| Directed $\mathbb Z_2$-labelled reachability equals undirected labelled reachability in the useful edges (when $u\leadsto v$) | Lean-checked (standard axioms only) | `lean/Lift/Basic.lean`: `directed_iff_useful_undirected` |
| Subword reachability of a $\mathbb Z_2$-lifted word ⇔ the above on the base layered graph; oracle questions (reachability in the base layered graph) are interval subword reachability of the base word | Lean-checked | `subword_lift_iff`, `subword_lift_base`, `dwalk_layer_iff`, `steps_base_iff`, `reach_layer_iff` |
| Lamplighter action: base problem is subset sum mod $k$; full equivalence | Lean-checked | `lamplighter_base_iff`, `lamplighter_iff` |
| The argument fails for $\mathbb Z_3$ labels | Lean-checked counterexample | `lean/Lift/Z3.lean`: `lift_fails_mod3` |
| The lifted problem is in L when the base interval problem is (partition given with the input; constant-height towers too) | Paper proof (Reingold + composition); not formalized | manuscript §2 |
| Lamplighter group $\mathbb Z_2\wr\mathbb Z_k$ on $\mathbb Z_k\times\mathbb Z_2$: in L | Lean-checked reduction + paper (Kane's unary subset sum in L) | manuscript §3 |
| Towers of constant height over a regular abelian base | Conditional on result 12, Lemma 2.5 (paper); cyclic base unconditional | manuscript §3, Cor. 2 |
| $\mathbb Z_2$-lifts of the L side of result 12 are in L | Conditional on result 12 (paper) | manuscript §3 |
| Brute-force agreement of the procedure (94,500 queries, 0 mismatches); the one-step rule fails in $\mathbb Z_3$/$\mathbb Z_2^2$ controls | Computer check | `checks/`, `logs/` |
| Regular lamplighter action ($k=\Theta(\log\lvert\Omega\rvert)$ lamps), general 2-groups | Open | — |

## What is not claimed

- This does not relate L and NL. It extends the known logspace cases of subword reachability by one structural step.
- Recognizing a suitable block system from raw permutation tables is not claimed; the partition and coordinates are part of the input.
- Membership in L is not formalized in Lean. The Lean files check that the reduction is correct, not its space usage.
- Novelty is not established. Undirected group-labelled reachability in L is known (Ramaswamy–Sarma–Sunil). We did not find the directed "useful edges" step stated, but it is short and may be folklore.

## Definitions

Subword reachability is defined with Mathlib's `List.Sublist`: `SR w s t := ∃ l, l.Sublist w ∧ l.foldl (fun x g => g x) s = t`, over `Equiv.Perm`. Own definitions:

- `DWalk`: labelled directed walks.
- `Useful`: an edge lies on a $u\to v$ walk.
- `UWalk`: undirected walks in useful edges.
- `layer`: the layered graph, with vertices (remaining suffix, point).
- `Steps`: labelled runs.

Two `example`s on `Fin 3` check that `SR` is neither trivially true nor trivially false.

## Prior work and novelty check

Searched on 30 December 2026.

- **arXiv** (via alphaXiv):
  - Terms: "lamplighter subset sum knapsack wreath product logspace"; "parity reachability logspace group-labeled graphs even path"; "subsequence of permutations product reachability L NL lamplighter"; "group-labeled directed graph logspace voltage derived graph".
  - Closest: Ramaswamy–Sarma–Sunil (LATA 2017) and Krishnakumar–Mittal–Sarma (arXiv:2606.21103). Both cover undirected or bidirected labelled reachability.
  - Ganardi–König–Lohrey–Zetzsche (arXiv:1709.09598) and Figelius–Ganardi–Lohrey–Zetzsche (arXiv:2002.08086) study knapsack in wreath products. There elements are words over generators and the problems are NP-complete, which is a different problem.
- **Web**: "directed reachability parity labels logspace useful edges".
- **GitHub Lean code**: "NL coNL", "Savitch", "Immerman Szelepcsenyi", "LogSpace NLogSpace". Hits were formalizations of known inclusions only.
- **google-deepmind/formal-conjectures**: no complexity-class conjectures found.
- **X**: not searched.

## Lean

- Toolchain: `lean/lean-toolchain` (Lean 4.34.1). Mathlib `v4.34.1`, pinned in `lean/lake-manifest.json`.
- Build: `cd lean && lake exe cache get && lake build`.
- Axioms: `lake env lean Axioms.lean` → `lean/axioms.log`. All nine theorems depend on `[propext, Classical.choice, Quot.sound]`. No `sorry`, `admit`, new `axiom` or `native_decide`.

## Use of AI

Derivations, Lean formalization, checks and documents were produced with Anthropic's Claude (Opus 5.5). The question comes from the follow-up note to result 12. A separate Claude instance (Fable 5.2) reviewed the draft as a refuter. It found no fatal error, and its corrections are included in this version: the input convention, the conditional status and group naming of Corollary 2, the wording of the $\mathbb Z_2^2$ limit, and a Lean link from layer reachability to base subword reachability. It is the same model family, so this is not a cross-model check; no Codex refutation has been run. The author set the direction and decided on publication. Not reviewed by human experts.

## How to cite

See [CITATION.cff](CITATION.cff).
