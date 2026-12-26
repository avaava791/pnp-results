# Few NOT gates for monotone compositions of local functions with overlapping supports

**avaava791 · v0.1.1 · 26 December 2026 · Not peer-reviewed**  
[Manuscript](PROOF.md) · [日本語概要](README_ja.md) · [Checks](checks/) · [Citation](CITATION.cff)

## Abstract

Call a monotone function `f(x) = Φ(h_1(x|_{Z_1}), …, h_K(x|_{Z_K}))` on `N` inputs `m`-local if
every support `Z_v` has at most `m` variables, each `h_v` is monotone with a general circuit of
size `N^a`, `K ≤ N^a`, and `Φ` is a monotone circuit of size `N^a`. **The supports may overlap
arbitrarily.** We give a paper proof that for fixed `α > 0` and `2 ≤ m ≤ N^α` such an `f` has a
polynomial-size circuit (size `N^{2a+α+O(1)} m^{O(1)}`) with at most
`log N − log log N + log log m − log α + 2` NOT gates. The key step (Lemma L0) builds a monotone
circuit for each Hamming-weight window of `f` by selecting, for each component, the window of
`h_v` that is shifted by the weight of the variables **outside** `Z_v`; this makes overlaps
irrelevant. It generalizes the Lean-checked disjoint-block result
[`t3poly-block-negations`](../t3poly-block-negations/) to overlapping supports, at the cost of a
larger polynomial.

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| Lemma L0: the window construction `G_v` is monotone, agrees with `h_v` on the window, and gives a band function of `f` of size `N^a + N^a·[O(N log² N) + O(N+1) + (N+D+1)·m^{D+O(1)}(N^a+1)] + O(N log² N)` | **Paper proof**, independently checked by an AI reviewer | [PROOF.md §3](PROOF.md) |
| Theorem L: for fixed `α > 0` and `2 ≤ m ≤ N^α`, NOT count `≤ ⌈log⌈(N+1)/(D+1)⌉⌉ ≤ log N − log log N + log log m − log α + 2` with `D = ⌊α log N / log m⌋`, size `N^{2a+α+O(1)} m^{O(1)}`, for all large `N` | **Paper proof**, independently checked by an AI reviewer | [PROOF.md §4](PROOF.md) |
| Corollary: for `2 ≤ μ(N) ≤ N` and `m ≤ μ(N)`, a uniform saving `log log N − log log μ(N) − 2` below `⌈log N⌉` in size `N^{2a+O(1)}` | Paper proof (immediate from Theorem L) | [PROOF.md §4](PROOF.md) |
| Lemma L0 (1)–(3) on random small instances (`N ≤ 8`, mostly overlapping supports), and the counting inequality of Theorem L on a grid | **Computer-checked finite cases** (not a proof) | [checks/](checks/) |
| Band circuits (Kardeş, Lemma 5.1), threshold networks, Fischer-type inverters, the band chain of Kardeş's Theorem 5.2 | **Cited known results** | [PROOF.md §2](PROOF.md) |
| The disjoint-support case with size `N^{a+3}` (polylog `m`) and constant `+3` | Lean-checked in the companion result; **not** used to derive Theorem L | [`t3poly-block-negations`](../t3poly-block-negations/) |
| Bipartite perfect matching, and monotone P/poly in general: `⌈log N⌉ − ω(1)` NOT gates in polynomial size? | **Open** (no claim here) | — |

Nothing in this note is formalized in Lean.

## What is not claimed

- The exponent of the polynomial is `2a + α + O(1)` up to an `m^{O(1)}` factor (polynomial for
  fixed `α`). It is **not** the exponent `a + 3` of the Lean-checked disjoint case, and Theorem L
  is not obtained from that Lean theorem.
- We claim no uniform or effective fixed-parameter bound for the windows. For a fixed family (or a
  known common upper bound `μ(N) = N^{o(1)}` on `m`) there is a finite `φ` with window cost
  `≤ φ(D)·N^{c₀+1}`; this is a non-uniform existence bound. A `φ` common to all `N^{o(1)}` growth
  rates, a computable `φ`, a uniform construction, and `φ(D) = 2^{O(D)}` do not follow from this
  argument, and we do not claim them ([PROOF.md §5](PROOF.md)).
- Theorem L is a sufficient condition for functions that have some `m`-local decomposition. It does
  not apply to functions given by components that read many variables (for example the natural
  components of bipartite perfect matching); that observation does not exclude every local
  decomposition of such a function, and we make no claim about them or about general monotone
  functions in P/poly; those questions are open.
- No lower bound is proved. This work does not resolve P vs NP or any other separation.

## Definitions

Circuits have fan-in-2 AND/OR gates, NOT gates and constants; size counts all gates. A band
function of a monotone `f` on the weight window `[a, b]` is `0` below weight `a`, `f` on
`[a, b]`, and `1` above `b`. `m`-local families are defined in [PROOF.md §1](PROOF.md). Whether or
not constant gates are counted in the size does not affect the statements.

## Relation to the Lean-checked disjoint case

The companion result [`t3poly-block-negations`](../t3poly-block-negations/) proves in Lean that
monotone compositions of **disjoint** blocks of length `m` need at most
`log N − log log N + log log m + 3` NOT gates (size `N^{a+3}` for polylogarithmic `m`). There the
bands are taken inside each block and the number of negated thresholds is
`Σ_v ⌊|Z_v|/D⌋ ≤ ⌊N/D⌋`, which uses disjointness. Theorem L instead takes windows of the **global**
weight, of which there are only `⌈(N+1)/(D+1)⌉` however much the supports overlap, and uses
Lemma L0 to build each window. It is a paper generalization of the disjoint case to overlapping
supports, with the same leading terms but a larger polynomial and a different additive constant.

## Prior work and novelty check

- **Kardeş** (arXiv:2612.00464): Lemma 5.1 (band circuits of size `n^{d+O(1)}(s+1)`) and the band
  chain of Theorem 5.2 are the main tools; Theorem 5.2 gives `⌈log n⌉ − c` for each fixed `c` for
  every monotone family in P/poly. The paper has no section on local or block-structured
  functions, and we did not find Lemma L0 or Theorem L there. Kardeş's Theorem 2.3 family is
  block-composed with polylogarithmic blocks and needs `log n − (4+ε) log log n` NOT gates, so for
  local families with polylogarithmic `m` the best uniform saving lies between
  `(1 − o(1)) log log N` (Theorem L) and `(4 + ε) log log N`.
- **Dunne's pseudo-complements, Berkowitz's slice functions** and their use in Jukna's book are
  the classical background for band constructions. An independent AI review (26 December 2026)
  retrieved Jukna's online supplement "Monotone simulations of negations" (web.vu.lt) and reported
  that the pseudo-complements of its Lemma 1, the ceilings of its Lemma 2 and Berkowitz's single
  slice match what we cite, and that a composition over arbitrary overlaps using the weight of the
  complement, as in Lemma L0, does not appear in that supplement. We have not opened the supplement
  ourselves.
- **CSLib Frontier** (`SparseWindow.lean`, after Kardeş's Lemma 5.1) formalizes single-window band
  circuits; at commit `70c7c835` (main, 26 December 2026) we found no result on compositions of
  local functions.
- The construction is elementary, so it may be folklore. "New" here means only that we did not
  find it.

**Search record.** On 26 December 2026 (02:55–03:20 UTC) we searched: alphaXiv (full-text
questions to arXiv:2612.00464 and the Thompson preprint; semantic searches for negation upper
bounds for compositions of small monotone functions, for results since 1 December 2026, and for
"slice functions / pseudo-complement / negations / monotone circuits" with overlapping
supports); the web ("number of negation gates upper bound monotone function composed of
functions on disjoint blocks", "negation-limited circuits upper bound Hamming weight slices
inverter …", "monotone combination of juntas OR local functions OR small support … NOT gates …
below Fischer bound", "Jukna Monotone simulations of negations ceilings supplement", and an
`x.com`-restricted search); GitHub (pull requests of `cslib-community/cslib-frontier` with
"negation", "NOT gates", "Fischer inverter", "notCost", "SparseWindow", "Kardes", "inversion
complexity", "negation-limited", "markovFischer", "monotone band"; its `Circuit/` history up to
`70c7c835`; repository and code search for negation-limited circuits). Earlier searches on
25–26 December 2026 used alphaXiv and web queries on Kardeş, Andrades (arXiv:2611.41792), Thompson
and Sheshadri (arXiv:2608.07611). Google Scholar was not available. This search does not establish
priority.

## Reproduce the checks

With Python 3.8 or later (standard library only), from `checks/`:

```sh
python3 local_window_check.py          # about 2 seconds; compare with local_window_check.log
python3 theorem_l_arithmetic_check.py  # compare with theorem_l_arithmetic_check.log
```

## Use of AI

The author chose the research direction and approved public release. Anthropic's Claude produced
the proofs, the scripts and this text. An independent adversarial review by OpenAI's models
re-derived Lemma L0 and Theorem L, re-ran the scripts, and found the argument correct; its
corrections are included here: the full cost accounting in Lemma L0 (the `O(N+1)` AND/OR gates per
component, at most `n_v+D+1 ≤ N+D+1` nonconstant band terms, the outer thresholds and combining gates), the
exact counting with `K' = ⌈(N+1)/d⌉`, `d = D+1`, `⌈log K'⌉ ≤ log K' + 1`, the exponent
`2a+α+O(1)` (not inherited from the disjoint case), and the withdrawal of an earlier description
of local families as "fixed-parameter tractable". There has been no human peer review.

## Changes in v0.1.1

Changes made after an independent AI review of v0.1.0 (26 December 2026). The checks are unchanged.

- PROOF.md §3–§4 (and the Lemma L0 row of the table): the counting step `m + D + 1 ≤ 2N + 1` was
  wrong when `α > 1` (then `m > N` is allowed). The number of band terms is now counted as
  `n_v + D + 1 ≤ N + D + 1 ≤ 2N + 1`, and the AND/OR gates of each component as `O(N + 1)` from
  the `N − n_v + 1` terms of the OR. The size bound `N^{2a+α+O(1)} m^{O(1)}` is unchanged.
- PROOF.md §5.2 and "What is not claimed" (both languages): v0.1.0 said that the window bound is
  not of the form `φ(D) N^c`. That was too strong. For a fixed family (or a known common upper
  bound `μ`) a finite `φ` with window cost `≤ φ(D) N^{c₀+1}` exists (non-uniformly); a common,
  computable or `2^{O(D)}` bound, or a uniform construction, is not claimed.
- Claims table (both languages): the ranges `2 ≤ m ≤ N^α` (Theorem L) and `2 ≤ μ(N) ≤ N`
  (Corollary) are written out.
- Theorem L is now described as a sufficient condition; the remark on bipartite perfect matching
  does not exclude every local decomposition of it.
- Prior work: the note that we could not open Jukna's supplement is replaced by what the
  independent review reported after retrieving it.

## How to cite

See [CITATION.cff](CITATION.cff). The repository licenses are [Apache-2.0 for code](../../LICENSE)
and [CC BY 4.0 for text and logs](../../LICENSE-TEXT).
