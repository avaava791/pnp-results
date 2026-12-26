# Few NOT gates for monotone compositions of disjoint blocks (Lean-checked)

**avaava791 · v0.1.1 · 26 December 2026 · Not peer-reviewed**  
[Construction and proof](PROOF.md) · [日本語概要](README_ja.md) · [Lean project](lean/) · [Citation](CITATION.cff)

## Abstract

Let `f(x) = Φ(h_1(x|_{Z_1}), …, h_K(x|_{Z_K}))` be a monotone function on `N` inputs, where the
blocks `Z_v` are **pairwise disjoint** and have at most `m` variables, each `h_v` is monotone and
has a (general) circuit of size `N^a`, and `Φ` is given by a monotone circuit of size `N^a`. We
prove in Lean 4, on top of the circuit library CSLib Frontier, that for all sufficiently large `N`
such an `f` has a circuit of size `N^(a+3)` (when `m ≤ ⌊log N⌋^k`) or `N^(a+5)` (any `m ≥ 2`) with
at most `log N − log log N + log log m + 3` NOT gates. The construction splits the weight range of
each block into bands of width about `log N / log m` and negates all band thresholds with a single
inverter. It is an elementary refinement of Kardeş's proof that monotone functions in P/poly need
at most `⌈log N⌉ − c` NOT gates for each fixed `c`.

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| `M4bT3poly.t3poly_polylog`: block length `2 ≤ m ≤ ⌊log₂ N⌋^k`, size `≤ N^A` for `A ≥ a+3`, NOT count `≤ log₂N − log₂log₂N + log₂log₂m + 3`, for all large `N` | **Lean-checked** | [Main.lean](lean/M4bT3poly/Main.lean), statement in [Statement.lean](lean/Statement.lean) |
| `M4bT3poly.t3poly_general`: any `m ≥ 2`, size `≤ N^A` for `A ≥ a+5`, same NOT bound | **Lean-checked** | same |
| `M4bT3poly.core`: for every band width `D ≥ 1`, NOT count `≤ Nat.clog 2 (N / D + 1)` with an explicit polynomial size bound (not asymptotic) | **Lean-checked** | [Construction.lean](lean/M4bT3poly/Construction.lean) |
| `M4bT3poly.not_bound`: with `D = Nat.log (m+1) N + 1`, `Nat.clog 2 (N / D + 1) ≤ log₂N − log₂log₂N + log₂log₂m + 3` for all `N, m ≥ 2` | **Lean-checked** | [NotBound.lean](lean/M4bT3poly/NotBound.lean) |
| Asymptotic forms such as `log N − log log N + O(1)` (constant `m`) or `log N − log log N + O(log log log N)` (polylog `m`) | Paper reading of the Lean statements, not stated in Lean | [PROOF.md §6](PROOF.md) |
| Application to Kardeş's recursive-majority family (polynomial size with `log n − log log n + O(log log log n)` NOT gates) | Paper consequence; the instantiation is not formalized | [PROOF.md §6](PROOF.md) |
| Lower bounds of the form `log N − log log N − O(1)` NOT gates for polynomial-size circuits (e.g. half-clique) | **Cited known result** (CSLib Frontier), not part of this work | see [Prior work](#prior-work-and-novelty-check) |
| Overlapping blocks | Not covered here. A separate paper-only note treats local families with overlapping supports | [local-families-negations](../local-families-negations/) |
| Whether every monotone function in P/poly saves `ω(1)` (or `Ω(log log N)`) NOT gates below Fischer's bound | **Open** | — |

## What is not claimed

- No lower bound is proved here. The result is an upper bound for a restricted class of monotone
  functions (disjoint blocks, monotone outer combination).
- The Lean theorems state an explicit bound with constant 3 and fixed natural exponents `a`, `A`,
  `k`; they hold for `N` beyond a threshold depending only on `a, A, k`. The `O(·)` forms above
  are not Lean statements.
- For `m` larger than about `N^(1/8)` the bound of `t3poly_general` is weaker than Fischer's
  `⌈log(N+1)⌉` (it is still true). The threshold `N^(1/8)` is a guide obtained by comparing real
  logarithms; it ignores the rounding term `⌈log₂(N+1)⌉ − log₂N` (see [PROOF.md §6](PROOF.md)).
- This work does not resolve P vs NP or any other separation of complexity classes, and does not
  show that any natural function in NP needs many NOT gates.

## Definitions

All definitions in the statements come from CSLib Frontier `56275dc9` (which pins CSLib `b4c4db6e`
and Mathlib `3b556f81`); nothing in the statements is defined in this project.

- `Cslib.Circuits.Circuit σ n 1`: a straight-line program with one output wire (CSLib).
  `Circuit.size` is the total number of gates — constants, NOT gates and unused gates included;
  inputs and the output selection are not counted.
- `Cslib.Circuits.Boolean.signature` / `interpretation` (CSLib Frontier): constants, 1-input NOT,
  2-input AND, 2-input OR. `Circuit.eval` evaluates a circuit.
- `Program.cost Boolean.notCost` (CSLib Frontier, `Boolean/NotCost.lean`): the number of NOT gates;
  every NOT gate counts, used or not.
- `Cslib.Circuits.Monotone.signature` / `interpretation` (CSLib Frontier,
  `Monotone/Basic.lean`): constants, 2-input AND, 2-input OR.
- `Real.logb 2` (real base-2 logarithm), `Nat.log 2` (floor of `log₂`), `Nat.clog 2`
  (ceiling of `log₂`), all from Mathlib. `Monotone` is Mathlib's order-theoretic monotonicity on
  `Fin n → Bool`.

The statement of `t3poly_polylog`, verbatim:

```lean
theorem t3poly_polylog :
  ∀ (a A k : ℕ), a + 3 ≤ A →
    ∀ᶠ N in atTop, ∀ (m K : ℕ) (len : Fin K → ℕ) (emb : (v : Fin K) → Fin (len v) ↪ Fin N)
      (blk : (v : Fin K) → Circuit Boolean.signature (len v) 1)
      (outer : Circuit Circuits.Monotone.signature K 1),
      2 ≤ m → m ≤ (Nat.log 2 N) ^ k →
      (∀ v, len v ≤ m) →
      (∀ v w, v ≠ w → Disjoint (Set.range (emb v)) (Set.range (emb w))) →
      (∀ v, _root_.Monotone fun y => (blk v).eval Boolean.interpretation y 0) →
      (∀ v, (blk v).size ≤ N ^ a) →
      outer.size ≤ N ^ a →
      ∃ C : Circuit Boolean.signature N 1,
        C.size ≤ N ^ A ∧
        (C.program.cost Boolean.notCost : ℝ) ≤
          Real.logb 2 N - Real.logb 2 (Real.logb 2 N) + Real.logb 2 (Real.logb 2 m) + 3 ∧
        ∀ x, C.eval Boolean.interpretation x 0 =
          outer.eval Circuits.Monotone.interpretation
            (fun v => (blk v).eval Boolean.interpretation (fun i => x (emb v i)) 0) 0
```

`t3poly_general` is identical except that the hypothesis `a + 3 ≤ A` becomes `a + 5 ≤ A`, `k`
disappears, and the hypothesis `m ≤ (Nat.log 2 N) ^ k` is dropped. Both statements are written out
in full in [Statement.lean](lean/Statement.lean), which checks them against the proved theorems.
They were fixed in writing before the proofs were done. The block functions may use NOT gates
internally; only their functions must be monotone. Size bounds on the blocks are on their general
circuits.

## Prior work and novelty check

- **Kardeş** (arXiv:2612.00464, Theorem 1.3 = Theorem 5.2) shows that every monotone family in
  P/poly has polynomial-size circuits with `⌈log n⌉ − c` NOT gates for each fixed `c`, by cutting
  the weight range into bands of constant width (Lemma 5.1: band functions of `d` layers have
  monotone circuits of size `n^{d+O(1)}(s+1)`) and negating only the band thresholds with
  Fischer's inverter. Our construction uses the same skeleton inside each block, where wide bands
  are affordable. We regard it as an elementary refinement of Kardeş's argument; it may be known
  to experts. We did not find it stated in that paper, which has no section on block-structured or
  local functions.
- **Inverters**: Markov (1958) and Fischer (1975) for the `⌈log(n+1)⌉` count; Beals, Nishino and
  Tanaka (1998) for size `O(n log n)`. The Lean proof uses CSLib Frontier's Batcher-based inverter
  `markovFischer_inverter`.
- **Lower bounds** (not ours): CSLib Frontier proves `Cslib.Circuits.Boolean.Signed.halfClique_negations`
  (U. Artsemyeu, pull request #22091): polynomial-size circuits for half-clique need at least
  `⌊log N⌋ − ⌊log⌊log N⌋⌋ − D_A` NOT gates. Kardeş proves `log n − (4+ε) log log n` for an
  explicit family in P; Cruz (ECCC TR26-361) proves `> log N − 8 log⌈log N⌉` for an OR of
  perfect-matching instances. Kardeş's family is itself block-composed with polylogarithmic
  blocks, so by the present upper bound it can be computed in polynomial size with
  `log n − log log n + O(log log log n)` NOT gates (a paper consequence, [PROOF.md §6](PROOF.md));
  the gap to its lower bound is in the coefficient of `log log n` (1 versus 4+ε).
- **Limits of the disjoint-copies method**: Thompson (Zenodo 10.5281/zenodo.25165298,
  Proposition 3) shows that lower-bound arguments through disjoint hard copies cannot prove more
  than about `log N − log log N − O(1)`. Our result is complementary: block-composed functions do
  have circuits with that many NOT gates (up to the `log log m` term).
- **CSLib Frontier** contains the band construction (`SparseWindow.lean`, after Kardeş Lemma 5.1)
  and the inverter used here, but at commit `70c7c835` (main, 26 December 2026) we found no upper
  bound of the present type.

**Search record.** On 26 December 2026 (02:55–03:10 UTC) we searched: GitHub issues/PRs of
`cslib-community/cslib-frontier` ("negation", "NOT gates", "Fischer inverter", "notCost",
"SparseWindow", "Kardes", "inversion complexity", "negation-limited", "markovFischer", "monotone
band"), the git history of its `Circuit/` directory from the pinned commit to `70c7c835`, GitHub
repository search ("negation-limited circuits", "negation limited", "NOT gates monotone",
"inversion complexity") and GitHub code search ("notCost markovFischer_inverter", "SparseWindow
maskedWindow", "number of negations monotone block", "negations log log disjoint blocks
monotone"); arXiv via alphaXiv (full-text questions to arXiv:2612.00464 and to the Thompson
preprint; semantic search for negation upper bounds for compositions of small monotone functions,
and for results since 1 December 2026); and the web ("number of negation gates upper bound
monotone function composed of functions on disjoint blocks", "negation-limited circuits upper
bound Hamming weight slices inverter …", "monotone combination of juntas … NOT gates … below
Fischer bound", and an `x.com`-restricted search). Earlier internal searches (25–26 December 2026)
also covered Jukna's book and IPL note, Tanaka–Nishino, Sung–Tanaka, Morizumi, Amano–Maruoka and
Blais et al. We could not open Jukna's online supplement "Monotone simulations of negations"
(web.vu.lt) from our environment, and Google Scholar was not available. This search does not
establish priority.

## Lean

- Toolchain: `leanprover/lean4:v4.38.0-rc2` ([lean-toolchain](lean/lean-toolchain)). Dependencies
  pinned in [lake-manifest.json](lean/lake-manifest.json): CSLib Frontier `56275dc9`, CSLib
  `b4c4db6e`, Mathlib `3b556f81`.
- Build: `cd lean && lake exe cache get && lake build` (`cache get` fetches prebuilt Mathlib files;
  the other dependencies are compiled locally, which takes a while).
- Axioms: `lake env lean Axioms.lean` → [axioms.log](lean/axioms.log). All four audited theorems
  ([EXPECTED_THEOREMS.txt](lean/EXPECTED_THEOREMS.txt)) depend only on `propext`,
  `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `native_decide`, `implemented_by`,
  `@[extern]` or new axioms.
- Build record: [build.log](lean/build.log).
- `M4bT3poly/Shim.lean` uses `import all` to reach three non-public declarations of CSLib
  Frontier's `SparseWindow.lean` (`maskedWindow`, `recurrence`, `thr`) and re-states them with
  public names only. This changes visibility, not definitions.
- No upstream files are copied; CSLib Frontier (Apache-2.0) is a Lake dependency.

## Use of AI

The author chose the research direction and approved public release. Anthropic's Claude produced
the construction, the statement drafts, the Lean formalization and this text. An independent
adversarial check by OpenAI's models compared the statements with the construction and the CSLib
Frontier definitions, rebuilt the project and re-ran the axiom audit; it found no counterexample
and no definitional mismatch, and its notational corrections (floors in `N/D`, "at most" for the
NOT bound, the exact condition for `D = 1`) are reflected in [PROOF.md](PROOF.md). There has been
no human peer review.

## Changes in v0.1.1

Changes made after an independent AI review of v0.1.0 (26 December 2026). No Lean file changed.

- PROOF.md §6 and "What is not claimed" (both languages): the comparison with Fischer's bound now
  says that the threshold `m ≈ N^(1/8)` ignores the rounding term `⌈log₂(N+1)⌉ − log₂N` and is only
  a guide obtained by comparing real logarithms.

## How to cite

See [CITATION.cff](CITATION.cff). The repository licenses are [Apache-2.0 for code](../../LICENSE)
and [CC BY 4.0 for text and logs](../../LICENSE-TEXT).
