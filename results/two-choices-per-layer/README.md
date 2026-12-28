# Two choices per layer and a path of conflicts

[Read the eight-page manuscript](Path.pdf) · avaava791 · v0.1.0 · 28 December 2026 · Research draft, not peer-reviewed

Each row supplies two permutations of the same explicit state set. Choose exactly one per row, in order. Can the start point reach the target? Rows conflict if at least one of the four cross-row pairs fails to commute. The vertices count occurrences, even when a permutation recurs.

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| For two disjoint commuting fixed-point-free involutions per row, bounded conflict component size gives L. Maximum degree one is a special case. | Paper proof using undirected connectivity | Sections 1–2 |
| Under the same row conditions, an exact path of conflicts in input order already gives NL-completeness. | Paper reduction | Sections 3–4 |
| For general permutations, a commuting symmetry group with an abelian subgroup acting with a bounded number of orbits on the normalized target orbit gives an L algorithm. | Paper proof using Reingold and Linnik | Sections 5–7 |
| Application of the specific three-matching encoding | Depends on the separate unpublished construction cited as [5] in the manuscript | Section 7 |
| Auxiliary formalizations and tests | Internal checks only. This release contains the paper. | Section 8 |
| L versus NL on unrestricted inputs | Open | Throughout |

## 日本語概要

各行で二つの置換から一つを選び、指定された一点から別の一点に到達できるかを調べる。各行の二択が辺を共有しない可換な二つの完全マッチングなら、干渉グラフの各連結成分が定数サイズの場合は L に入る。入力順の一本道でも NL 完全となる。行によって第一の選択肢は変わり得る。一般の L 対 NL は未解決。今回の公開範囲は英語の未査読原稿である。

## Related work and attribution

The bibliography gives the sources for undirected connectivity, small primes and character methods. Relevant search terms include “commuting permutation branching programs”, “temporal matching reachability”, “ordered subset product” and “abelian voltage lifts”. The literature review remains incomplete. No priority claim is made.

The author set the research direction and used OpenAI models for derivations, drafting and internal checks. See [CITATION.cff](CITATION.cff) for citation metadata.
