# A Lean formalization of the Ben-David–Halevi characterization of the provability of P ≠ NP in PA + true Π₁ sentences

**avaava791 · v0.1.1 · 26 December 2026 · Not peer-reviewed**  
[Short note (PDF)](paper/bdh_lean.pdf) · [LaTeX source](paper/bdh_lean.tex) · [日本語概要](README_ja.md) · [Lean project](lean/) · [Citation](CITATION.cff)

## Abstract

Ben-David and Halevi (Technion TR 714) characterized when Peano arithmetic extended by all true Π₁
sentences proves P ≠ NP: exactly when the rate at which polynomial-time machines fail on SAT is
bounded by a PA-provably total function, equivalently by a function F_α of the fast-growing
(Wainer) hierarchy with α < ε₀. We machine-check this characterization in Lean 4 over the
first-order Peano arithmetic of the Foundation library: parts (a)–(d) in our labelling, including
both directions of the Wainer form, without adding any external totality or domination hypothesis
(axiom) to Wainer's necessary and sufficient condition. As in the original, part (a) assumes that A is
true, and the general form assumes that the error relation is primitive recursive. The theorem is
proved for any primitive recursive error relation and instantiated for SAT with single-tape Turing machines
(clock |N|^k + k), and for SAT decided in polynomial time and space by the deterministic multi-tape
Turing machines of CSLib. 250 statements are audited; `#print axioms` reports only `propext`,
`Classical.choice` and `Quot.sound`.

Within the searches listed under [Prior work](#prior-work-and-novelty-check), this is the first
machine-checked formalization of the theorem over first-order PA. An abstract version of the
Ben-David–Halevi deduction steps, without first-order PA or the Wainer hierarchy, is
`BenDavidHaleviBridge` in [CSLib Frontier](https://github.com/cslib-community/cslib-frontier)
(added on 9 December 2026).

**This is a machine verification of a known theorem. It does not resolve P vs NP, and it makes no
claim that P vs NP is or is not independent of any theory.**

## Claims and their status

T denotes PA plus all sentences of the Π₁ class (Foundation's `Bounding.Hierarchy ℬ[<, ℒₒᵣ] 𝚷 1`)
true in ℕ (`PAall` in Lean; `PA1Provable` is the equivalent finite-list form, see `infinite_iff`).

| Claim | Status | Where |
|---|---|---|
| (a)–(c) for any primitive recursive error relation (`bdh_a_of`, `bdh_b_of`, `bdh_c_of`) | Lean-checked | [`lean/BDHTheorem4.lean`](lean/BDHTheorem4.lean) |
| (a)–(c) for single-tape SAT `ErrSAT2`; classical form of (b) with PA-provably total functions; input-length form (`bdh_a`, `bdh_b`, `bdh_c`, `bdh_b_provablyTotal`, `bdh_b_length`) | Lean-checked | [`lean/BDHMain.lean`](lean/BDHMain.lean) |
| Finite-list form equals provability in the infinite theory T (`infinite_iff`) | Lean-checked | [`lean/InfinitePA.lean`](lean/InfinitePA.lean) |
| (d), both directions, single-tape SAT (`bdh_d_iff`, `epsilon_iff`, `epsilon_decision_iff`) | Lean-checked, no hypotheses | [`lean/BDHOrdinal.lean`](lean/BDHOrdinal.lean) |
| PA proves totality of each `ONote.fastGrowing o` (`pa_total`) | Lean-checked (ported from AlphaCentauri) | [`lean/ReverseTotal.lean`](lean/ReverseTotal.lean), [`lean/PORT.md`](lean/PORT.md) |
| Multi-tape SAT over CSLib: `multi_meaning`, `positive_multi`, `negative_multi`, `decided_multi`, `independent_multi` | Lean-checked, no hypotheses | [`lean/MultiLight.lean`](lean/MultiLight.lean), [`lean/MultiFull.lean`](lean/MultiFull.lean) |
| The old input encoding `cnfOfNat` carries only log-many clauses (`cnfOfNat_length_le`) | Lean-checked; the conclusion that it makes "SAT ∈ P" trivially true is argued on paper | [`lean/BDHCore.lean`](lean/BDHCore.lean), [`lean/BDHEncoding.lean`](lean/BDHEncoding.lean) |
| Single-tape P with clock \|N\|^k + k agrees with standard definitions of P; `cnf2` is polynomial-time computable; Cook–Levin | Not formalized (standard arguments) | — |
| The right-hand sides (error bounds) hold or fail; P ≠ NP; independence | Not claimed, open | — |

The main statements, copied from the sources:

```lean
theorem bdh_b : PA1Provable sentenceD ↔ BDHCondition ErrSAT2

theorem bdh_d_iff :
    PA1Provable sentenceD ↔
    ∃ o : ONote, o.NF ∧ ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k, ∃ N ≤ fastGrowing o k, ErrSAT2 m N

theorem epsilon_iff : (PAall ⊢ ∼sentenceA) ↔
    ∃ a : WainerPA.Index, ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k,
      ∃ N, Nat.size N ≤ WainerPA.level a k ∧ ErrSAT2 m N

theorem positive_multi : (PAall ⊢ multiA) ↔ PNP.Statement

theorem negative_multi : (PAall ⊢ ∼multiA) ↔
    ∃ a : WainerPA.Index, ∃ M : ℕ, ∀ k ≥ M, ∀ m ≤ k, ∃ φ : PNP.Formula,
      (PNP.encodeCNF φ).length ≤ WainerPA.level a k ∧ fail m φ
```

In `bdh_d_iff` the bound is on the input number `N`; in `epsilon_iff` and `negative_multi` it is on the
length of the input in bits. These are related by PA-provably total changes of scale; we do not claim
that they give the same least ordinal. `WainerPA.Index` is `{α : Ordinal.{0} // α < ε₀}` and `WainerPA.level a` is `ONote.fastGrowing`
at the Cantor normal form of `a`. All 250 names and types are in
[`lean/THEOREM_TYPES.txt`](lean/THEOREM_TYPES.txt).

## What is not claimed

- This does not resolve P vs NP and does not show that P vs NP is independent of, or decided by,
  T or PA. `independent_multi` only characterizes what independence from T would mean.
- The right-hand sides of (b) and (d) (bounds on the errors of SAT machines) are neither proved nor
  refuted.
- The theory is PA plus all true Π₁ sentences, not PA alone.
- No priority of the upstream theorems we use (Wainer's classification, Parsons' theorem) is
  claimed.

## Definitions

- Arithmetic, PA, `⊢`, the standard model and completeness: Foundation (standard library).
- Π₁ / Σ₁: Foundation's `Bounding.Hierarchy ℬ[<, ℒₒᵣ]` (closed under bounded quantifiers).
- `ArithmeticTheory.ProvablyTotal` (Σ₁ graph, PA proves totality): AlphaCentauri.
- Fast-growing hierarchy: Mathlib's `ONote.fastGrowing` on Cantor normal forms.
- Single-tape SAT (own definition): `ErrSAT2 m N` says that the single-tape machine with index `m`
  does not output the satisfiability bit of the CNF `cnf2 N` within `|N|^k + k` steps. `cnf2` reads
  the input as 2-bit tokens; Lean proves a round trip and that codes have length twice the written
  size. An earlier version used Mathlib's `Denumerable` code of `List (List ℕ)`, which compresses
  exponentially; that degenerate definition was found by an independent review and replaced.
- Multi-tape SAT: `PNP.Statement` uses CSLib's `MultiTapeTM.DecidableInTimeAndSpace` with
  `Cslib.PolynomiallyBounded` time and space, for typed CNF formulas under a binary encoding
  `encCNF` following the CSLib Frontier abstracts. `fail m φ` refers to a primitive recursive
  enumeration of finite tables with polynomial clocks; `catalogue_exact` proves
  `PNP.Statement ↔ ∃ m, ∀ φ, ¬ fail m φ`.
- Arithmetization: the sentences use a Σ₁ graph, from Parsons' theorem, of the characteristic
  function of the primitive recursive error relation.

## Prior work and novelty check

- **CSLib Frontier**, `CslibFrontier/Computability/Complexity/ProofSystem/BenDavidHaleviBridge`
  (added on 9 December 2026), formalizes abstract deduction steps after Ben-David–Halevi: an abstract
  interface for deductive systems and their true-Π₁ extension, the equivalence of SAT ∉ P with the
  non-derivability of a "SAT ∈ P" sentence for any sound relation admitting existential
  introduction, and Levin-search upper bounds under explicit bridge hypotheses. By its own
  documentation it is not instantiated with first-order PA, and it does not involve the fast-growing
  hierarchy. Part (a) and `positive_multi` follow the same idea here; we found no counterpart there
  of (b), (d), `negative_multi` or `independent_multi`.
- **Wainer's classification** is already formalized in goodstein-independence (the upper bound used
  here), in T. Morris's fork (`wainer_classification`, both halves) and in AlphaCentauri (totality
  of each level, Buchholz–Wainer bound). AlphaCentauri also defines PA + true Π₁ sentences
  (`paTruePi1`) for another purpose. None of these mentions SAT or Ben-David–Halevi.
- **Searches (26 December 2026).** GitHub code, repository and pull-request search (terms included
  `BenDavidHalevi`, `Halevi`, `"Ben-David" Halevi`, `"independence of P"`, `"P vs NP" independence PA`,
  `PA1Provable`, `TruePi1`, `paTruePi1`, `wainer_classification`, `provably total fastGrowing`, also
  restricted to Lean, Coq and Isabelle); the source trees of Foundation, AlphaCentauri,
  goodstein-independence and its fork, CSLib Frontier and several public P-vs-NP Lean repositories;
  arXiv through alphaXiv (Ben-David–Halevi formalization, provably total functions / Wainer
  hierarchy in Lean, Goodstein in Lean); web search including the Lean Zulip archive. Posts on X
  could not be checked directly, and two repositories listed in the Lean package index
  (`Mintpath/p_ne_np`, `khanukov/pnp3`) could not be opened; their index descriptions concern P ≠ NP
  itself, not Ben-David–Halevi.
- Within these searches, this is the first machine-checked formalization of Theorem 4 over
  first-order PA; we found no earlier one of (b)–(d) in any setting. For (a) and `positive_multi`
  the same idea appears abstractly in CSLib Frontier. This is limited to the searches above and does
  not establish priority.

## Lean

- Toolchain: `lean/lean-toolchain` (Lean 4.34.0). Dependencies pinned in `lean/lake-manifest.json`.
  Included upstream files and their licenses: [`lean/README.md`](lean/README.md).
- Build: `cd lean && lake exe cache get && lake build`
- Axioms: `for f in Axioms*.lean; do lake env lean "$f"; done` → output in `lean/axioms.log`
  (250 theorems: 223 use `[propext, Classical.choice, Quot.sound]`, 14 `[propext, Quot.sound]`,
  9 `[propext]`, 4 no axioms).
- The Lean sources contain no `sorry`, `admit`, new `axiom`, `native_decide`, `implemented_by` or
  `@[extern]`.

## Use of AI

The author chose the research direction and decides on publication. The Lean code, checks and
documents were produced with AI systems (Anthropic's Claude; OpenAI's models for parts of the
multi-tape version and the ordinal direction). Definitions were checked for degeneracy by AI
reviewers that had not written the code. There has been no independent human review.

## Changes in v0.1.1

Changes made after an independent AI review of v0.1.0 (26 December 2026). No Lean file changed.

- Abstract (both languages) and short note: "with no hypotheses in the statements" was replaced by the
  precise statement that no external totality or domination hypothesis (axiom) is added to Wainer's
  necessary and sufficient condition. The old wording hid that part (a) assumes that A is true and
  that the general form assumes a primitive recursive error relation.
- Japanese README: the vertical bars in `|N|^k + k` in the claims table are escaped, as in the English
  version, so that they are not read as table separators.

## How to cite

See [CITATION.cff](CITATION.cff). The repository licenses are [Apache-2.0 for code](../../LICENSE)
and [CC BY 4.0 for text and logs](../../LICENSE-TEXT); included upstream Lean files keep their
Apache-2.0 headers and license files in `lean/`.
