# A Lean-checked BPP criterion from semantic circuit-checking sentences, with a paper proof of Theorem A\* for PV₁

**avaava791 · v0.1.1 · 26 December 2026 · Not peer-reviewed**  
[Manuscript](MANUSCRIPT.md) · [日本語概要](README_ja.md) · [Lean project](lean/) · [Citation](CITATION.cff)

## Abstract

Theorem A\* (PV₁ version) states that if Cook's theory PV₁ proves a particular local-check formalisation
$\mathrm{ID}^c$ of "PSPACE ⊆ P/poly", then $\mathrm{PSPACE}\subseteq\mathrm{BPP}\cap\mathrm{BH}$. This release gives
that theorem as a paper proof ([manuscript](MANUSCRIPT.md), §§2–4) and a Lean 4 formalisation of a **variant of its
BPP half**.

The Lean theorem `PspaceBridge.Stage3.pspace_bridge_final` builds on cslib-frontier. It shows that there is a
polynomial-time instance checker for a PSPACE-hard QBF-value language such that, for every $A\in\mathrm{PSPACE}$ and
every $c$:

* a checker-based sentence $\forall x\,\exists C\,\forall z\,\varphi_c$ expresses "$A$ and its complement have circuit
  codes of size $\le n^c+c$" (both directions are proved, the circuit direction relative to that language); and
* if this sentence is a semantic consequence of `pvTrue`, the set of all true universal sentences in a language with a
  symbol for every polynomial-time function, then $A\in\mathrm{BPP}$.

`pvTrue` contains every true universal theory in that language, for instance a standard interpretation of PV₁, but PV₁
itself is not formalised. The proof uses cslib-frontier's Lean proof of KPT witnessing and runs the resulting
polynomial-time student against a randomised checker. The Lean statements depend only on `propext`,
`Classical.choice` and `Quot.sound`.

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| `pspace_bridge_final`: a checker for frontier's PSPACE-hard `anchoredLanguage` exists (its completeness and soundness are stated), and for every $A\in\mathrm{PSPACE}$ there are length-regular reductions with (1) truth of $\forall x\exists C\forall z\,\varphi_c$ ⇒ circuit codes of size $\le n^c+c$ for $A$ and $A^c$, (2) small circuits for `anchoredLanguage` (e.g. `PPoly`) ⇒ the sentence is true for some $c$, (3) `pvTrue` ⊨ the sentence ⇒ $A\in\mathrm{BPP}$ | **Lean-checked** (standard axioms only), against cslib-frontier `2d2ad40` | [Stage3Sanity.lean](lean/PspaceBridge/Stage3Sanity.lean), [Stage3.lean](lean/PspaceBridge/Stage3.lean) |
| The same BPP conclusion for any sound polynomial-time checker of any language $L$ (`bpp_of_pv_proves_circuits_of_checker`) | **Lean-checked** | [Stage3.lean](lean/PspaceBridge/Stage3.lean) |
| KPT for `pvTrue` with polynomial-time student rounds; every true universal theory in `pvLang` is contained in `pvTrue` | **Lean-checked** (KPT itself is cslib-frontier's theorem) | [KPTBridge.lean](lean/PspaceBridge/KPTBridge.lean), [PVLang.lean](lean/PspaceBridge/PVLang.lean) |
| Theorem A\* (PV₁): $\mathrm{PV}_1\vdash\mathrm{ID}^c$ ⇒ $\mathrm{PSPACE}\subseteq\mathrm{BPP}\cap\mathrm{BH}$, via the Teacher-Simulation Lemma (BPP) and a chain argument (BH) | **Paper proof only**, AI-assisted audits, no human referee; not formalised | [Manuscript §§2–4](MANUSCRIPT.md) |
| Rigidity of $\mathrm{ID}^c$; in $\mathbb N$, $\exists c\,\mathrm{ID}^c$ ⇔ PSPACE ⊆ P/poly | **Paper proof only** (outline in §2; bit-level encodings not reproduced) | [Manuscript §2](MANUSCRIPT.md) |
| Corollary 1′ (PV₁): if $\mathrm{PSPACE}\not\subseteq\mathrm{BPP}\cap\mathrm{BH}$, then $\mathrm{PV}_1\cup\{\neg\mathrm{ID}^c\}_c$ is consistent | **Paper proof only**, conditional on a complexity hypothesis; about $\mathrm{ID}^c$, not about Atserias–Müller's formalisation | [Manuscript §4](MANUSCRIPT.md) |
| KPT witnessing; IP = PSPACE ⇒ MA baseline; the BH and $\mathrm P^{\mathrm{NP}}_{tt}$ templates | **Cited known results** | [Manuscript §§1, 7](MANUSCRIPT.md) |
| Translation from PV₁-provability to `pvTrue` ⊨; equivalence of $\varphi_c$ with $\mathrm{ID}^c$ or with the standard formalisation of PSPACE ⊆ P/poly; `anchoredLanguage` ∈ PSPACE | **Not done** (neither on paper nor in Lean) | — |
| Whether PV₁ or $S^1_2$ is consistent with PSPACE ⊄ P/poly (Atserias–Müller's question) | **Open**; not addressed | — |

## What is not claimed

* This does not resolve P versus PSPACE or P versus NP, and it proves no separation of complexity classes.
* It proves no consistency, independence or unprovability result. Corollary 1′ is a paper-level conditional statement
  about the specific sentence $\mathrm{ID}^c$. It does not answer the question of Atserias and Müller.
* The Lean theorem is **not** "if PV₁ proves PSPACE ⊆ P/poly then PSPACE ⊆ BPP":
  * its hypothesis is semantic consequence from `pvTrue`, not derivability in PV₁;
  * its sentence is $\varphi_c$ (circuit codes on top of two reductions $r$, $r'$ that map $A$ and $A^c$ to the same
    `anchoredLanguage`, checked by an instance checker whose coins are universally quantified), not $\mathrm{ID}^c$ and
    not a standard formalisation of PSPACE ⊆ P/poly;
  * no translation between these is formalised.
* The BH half of Theorem A\* and the Teacher-Simulation Lemma are not formalised. The Lean proof replaces the
  Teacher-Simulation Lemma by the soundness of cslib-frontier's checker.
* We do not claim that the method is new. An independent audit judged it likely that a specialist would regard the BPP
  half as implicit in Carmosino–Kabanets–Kolokolova–Oliveira (2021) together with Klivans–Kothari–Oliveira (2013).

## What the Lean theorem assumes

`pspace_bridge_final` takes no arguments and has no structure fields used as assumptions. Every hypothesis appears
inside the statement as the premise of an implication:

1. item (1): the sentence is true in the standard model `BW = List Bool`;
2. item (2): `anchoredLanguage` has circuits whose codes have length $\le m^d+d$, or `anchoredLanguage ∈ PPoly`;
3. item (3): `Theory.ModelsBoundedFormula pvTrue (∀x ∃C ∀z φ_c)`.

The following are **theorems**, not assumptions. Each is proved in Lean with only the standard axioms (see
[axioms.log](lean/axioms.log)):

* KPT witnessing for an arbitrary universal theory (`Cslib.Logic.FO.kpt_student_teacher_witnessing_iff`, cslib-frontier);
* existence of the checker with perfect completeness and soundness error $\le1/3$
  (`Cslib.Complexity.QBFProtocol.exists_checker_anchoredLanguage`, cslib-frontier);
* PSPACE-hardness of `anchoredLanguage` under polynomial-time reductions
  (`Cslib.Complexity.QBFProtocol.anchoredLanguage_pspaceHard`, cslib-frontier).

The general version `bpp_of_pv_proves_circuits_of_checker` takes as arguments a polynomial-time checker `chk` with
soundness `hsound`, polynomial-time reductions `r`, `r'` of $A$ and $A^c$ to $L$ (`hr`, `hr'`, `hred`, `hred'`), and the
hypothesis `h : pvTrue ⊨ ∀x ∃C ∀z φ_c`.

**Note on names.** Despite the word "proves" in the Lean names `bpp_of_pv_proves_circuits_of_checker`,
`bpp_of_pv_proves_circuits` and `bpp_of_pv_proves_circuits_pspace`, their hypothesis is semantic consequence from
`pvTrue` (`Theory.ModelsBoundedFormula pvTrue`), not derivability in PV₁ or in any proof system. The names are kept
unchanged so that they match the audit logs.

Two facts limit item (2). At the pinned commit, cslib-frontier does not prove `anchoredLanguage ∈ PSPACE`. So item (2)
assumes circuits for `anchoredLanguage` directly and does not derive them from "PSPACE ⊆ P/poly". Item (2) also uses
the checker's completeness, which is part of the statement.

### Main statement (verbatim)

From [lean/PspaceBridge/Stage3Sanity.lean](lean/PspaceBridge/Stage3Sanity.lean), namespace `PspaceBridge.Stage3`:

```lean
theorem pspace_bridge_final :
    ∃ (q : Polynomial ℕ) (chk : BW × BW × BW → Bool)
      (hchk : ComputableInPolyTime chk (encProd encBits (encProd encBits encBits)) encBool),
      (∀ (y : List Bool) (C : Circuit signature y.length 1),
        C.Computes interpretation (single (anchoredLanguage.slice y.length)) →
        y ∈ anchoredLanguage →
        ∀ ρ : Fin (q.eval y.length) → Bool, chk (y, evalPrefix C, List.ofFn ρ) = true) ∧
      (∀ y, y ∉ anchoredLanguage → ∀ w : List Bool,
        3 * #{ρ : Fin (q.eval y.length) → Bool | chk (y, w, List.ofFn ρ) = true} ≤
          2 ^ q.eval y.length) ∧
      ∀ A : Set BW, A ∈ PSPACE encBits →
        ∃ (r r' : BW → BW) (P P' : Polynomial ℕ) (hr : ComputableInPolyTime r encBits encBits)
          (hr' : ComputableInPolyTime r' encBits encBits),
          (∀ y, y ∈ A ↔ r y ∈ anchoredLanguage) ∧ (∀ y, y ∉ A ↔ r' y ∈ anchoredLanguage) ∧
          (∀ y, (r y).length = P.eval y.length) ∧ (∀ y, (r' y).length = P'.eval y.length) ∧
          (∀ c : ℕ, BW ⊨ closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit
              (phi q chk r r' c hchk hr hr'))) →
            ∀ n : ℕ, ∃ w₁ w₂ : BW, w₁.length ≤ n ^ c + c ∧ w₂.length ≤ n ^ c + c ∧
              (∀ y : BW, y.length = n → (y ∈ A ↔ evalCircuitWord (w₁ ++ r y) = true)) ∧
              (∀ y : BW, y.length = n → (y ∉ A ↔ evalCircuitWord (w₂ ++ r' y) = true))) ∧
          ((∃ d : ℕ, ∀ m : ℕ, ∃ C : Circuit signature m 1,
              C.Computes interpretation (single (anchoredLanguage.slice m)) ∧
              (evalPrefix C).length ≤ m ^ d + d) →
            ∃ c : ℕ, BW ⊨ closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit
              (phi q chk r r' c hchk hr hr')))) ∧
          (anchoredLanguage ∈ PPoly →
            ∃ c : ℕ, BW ⊨ closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit
              (phi q chk r r' c hchk hr hr')))) ∧
          ∀ c : ℕ, Theory.ModelsBoundedFormula.{0, 0, 0} pvTrue
            (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (phi q chk r r' c hchk hr hr')))) →
          A ∈ BPP encBits
```

### Which part of Theorem A\* this corresponds to

The Lean theorem corresponds to **Theorem A, PV₁ case (constant rounds)** in [§4 of the manuscript](MANUSCRIPT.md),
the BPP half of Theorem A\*: a KPT student is played against an efficient randomised teacher. It differs in four
places (table in [§5.5](MANUSCRIPT.md)):

| | Theorem A\* (PV₁), paper | Lean |
|---|---|---|
| theory | PV₁, derivability | `pvTrue`, semantic consequence |
| sentence | $\mathrm{ID}^c$ | $\varphi_c$ |
| teacher | Teacher-Simulation Lemma | checker soundness plus sampling of coin blocks |
| conclusion | PSPACE ⊆ BPP ∩ BH | $A\in\mathrm{BPP}$ for every $A\in\mathrm{PSPACE}$ |

## Definitions

* **From cslib-frontier** (not redefined): `ComputableInPolyTime` (multi-tape Turing machines), `PSPACE encBits`
  (one deterministic machine in polynomial space), `BPP encBits` (a polynomial-time verifier with polynomially many
  coins that is correct on at least 2/3 of them), `PPoly` (polynomially bounded circuit complexity of every slice),
  Boolean circuits and their codes (`evalPrefix`, `evalCircuitWord`), `anchoredLanguage` (bits of values of
  arithmetised QBF subformulas at points, padded by leading `true`s), and KPT student–teacher strategies.
* **From Mathlib**: first-order logic (`FirstOrder.Language`, `Theory.ModelsBoundedFormula`, `IsUniversal`).
* **Our own**:
  * `encTup`: tuples of words, encoded by cslib-frontier's framed pairs;
  * `pvLang`: the function symbols of arity $n$ are the polynomial-time functions on $n$-tuples of words, and there
    are no relation symbols;
  * `pvTrue := {φ | φ.IsUniversal ∧ BW ⊨ φ}`, which is Krajíček's $T_{\mathrm{PV}}$;
  * `psiOk` and `phi`: the sentence $\varphi_c$ ([manuscript §5.2](MANUSCRIPT.md));
  * `PspaceLean.StudentGuarantee`, `TeacherSound`, `run`.

  `pvTrue` has the standard model (instance `pvTrue_model`), so it is consistent. There is no standard Lean definition
  of PV₁ to compare with.

## Prior work and novelty check

The closest work consists of KPT witnessing (Krajíček–Pudlák–Takeuti 1991), the learning-from-proofs framework of
Carmosino–Kabanets–Kolokolova–Oliveira (ECCC TR21-095, Thm 2.16/2.17/4.7, Remark 3.23), and the route from learners to
PSPACE ⊆ BPP (Fortnow–Klivans 2009; Klivans–Kothari–Oliveira 2013; Trevisan–Vadhan 2007). The non-BPP halves are
templates from Atserias–Müller (arXiv:2604.25251, Prop. 7.2(a)) and Cook–Krajíček (2007, Thm 3.5). The theory `pvTrue` is
Krajíček's $T_{\mathrm{PV}}$ (arXiv:2004.11582). The Lean development rests on cslib-frontier's formalisation of KPT
witnessing and of a QBF instance checker. cslib-frontier also formalises the MA baseline
(`PSPACE_subset_MA_of_PSPACE_subset_PPoly`). We found no statement there that combines KPT with a BPP conclusion.

**Searches.**

* 21–22 December 2026 (earlier rounds): full or partial readings of the papers above and of KO17, BKO20, ABM,
  Thapen 2025, the Oliveira survey (arXiv:2504.04416), Chen–Li–Oliveira–Williams (arXiv:2602.09302), Pich–Santhanam,
  Arteche–Khaniki–Pich–Santhanam (arXiv:2405.02232), and Carmosino–Gupta–Volkovich (ISAAC 2026).
* 26 December 2026, 03:09–03:30 UTC, re-run:
  * GitHub code, repository and issue search with terms including "KPT BPP", "PV1 PSPACE BPP", "bounded arithmetic
    PSPACE P/poly BPP", "kpt_student_teacher_witnessing_iff", "anchoredLanguage BPP", "StudentGuarantee" and
    "KPT witnessing";
  * the current main branch of cslib-frontier;
  * arXiv through alphaXiv, with terms "PSPACE", "P/poly", "BPP", "bounded arithmetic", "PV1", "KPT witnessing",
    "S^1_2" and "consistency", including a recency-ranked search;
  * web search for "PSPACE ⊆ BPP" together with provability and KPT, and for Lean formalisations of KPT, PV and BPP.

No earlier statement of "a bounded-arithmetic proof of (a formalisation of) PSPACE ⊆ P/poly implies PSPACE ⊆ BPP" was
found, nor an earlier Lean formalisation of such a statement. ECCC was not reachable in the earlier rounds, and some
monographs (Krajíček 1995, 2019) were read only through summaries. This search does not establish priority. As stated
above, we expect specialists to regard the method as standard.

## Lean

* Toolchain: [`lean/lean-toolchain`](lean/lean-toolchain) (`leanprover/lean4:v4.38.0-rc2`).
* Dependencies, pinned in [`lean/lake-manifest.json`](lean/lake-manifest.json): cslib-frontier
  `2d2ad40aa0308ba5c722f5836084ebbb0fa905b1`, which pins CSLib `b4c4db6` and Mathlib `3b556f8` (`v4.38.0-rc2`).
* Build: `cd lean && lake exe cache get && lake build`. Then run `lake env lean Axioms.lean`; the output is in
  [`lean/axioms.log`](lean/axioms.log). The 26 theorems in [`EXPECTED_THEOREMS.txt`](lean/EXPECTED_THEOREMS.txt),
  including the three cslib-frontier theorems used, depend only on `propext`, `Classical.choice` and `Quot.sound`.
  The build log is [`lean/build.log`](lean/build.log).
* The Lean sources contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `@[extern]`.
* Files: `PspaceBridge/PVLang.lean`, `PspaceBridge/KPTBridge.lean`, `PspaceBridge/Stage3.lean`,
  `PspaceBridge/Stage3Sanity.lean`, and `PspaceLean/StudentTeacher.lean`. The last file is the student–teacher
  termination lemma (`PspaceLean.stops_within`), taken from a separate, larger development by the same author; the other
  files of that development (Shen arithmetisation, line tests, a seed-level teacher simulation) are not used by the main
  theorem and are not included.
* All `.lean` files were written for this project. No upstream files are copied. cslib-frontier (Apache-2.0) is fetched by
  Lake as a dependency.

## Use of AI

The author chose the research question and approved public release. Anthropic's Claude produced the Lean
formalisation, the paper-level proofs and this write-up, and it carried out the literature searches. Independent
AI sessions did adversarial reviews of the Lean statements and of the paper proofs. OpenAI's models refereed parts of
the paper layer. The review of the Lean statement asked for three changes before release: state the checker's
properties in the main theorem, add the converse lemma, and correct the wording. All three are applied. There has been no
human peer review.

## Changes in v0.1.1

Changes made after an independent AI review of v0.1.0 (26 December 2026). The Lean statements and proofs are unchanged.

* Title (both READMEs, CITATION.cff, manuscript): the old title, "Feasible proofs of PSPACE ⊆ P/poly give BPP
  algorithms: a Lean formalisation of the BPP half of Theorem A\* (PV₁ version)", could be read as saying that Lean
  proves the PV₁ implication itself. The new title names the Lean variant (a semantic hypothesis on a checker-based
  sentence) and the paper theorem separately.
* Lean comments only: three docstrings in `Stage3.lean` and `Stage3Sanity.lean` said that `pvTrue` (or PV₁) "proves"
  the sentence. They now say that the sentence is a semantic consequence of `pvTrue`, which is what the types state. A
  note on the Lean names containing "proves" was added above. The project was rebuilt and re-audited locally.
* "What is not claimed": $\varphi_c$ is now described precisely as circuit codes on top of two reductions that map $A$
  and $A^c$ to the same `anchoredLanguage`, instead of "circuits for one PSPACE-hard language and its complement".
* Manuscript §4 (proof of Theorem A): the stopping argument for the KPT student is stated precisely. The candidate on
  which the run stops need not pass every check; what is needed is that the run cannot receive a genuine counterexample
  in all $k$ rounds, and the error of an early stop is bounded by summing the conditional errors of the TS calls.

## How to cite

See [CITATION.cff](CITATION.cff). The repository licenses are [Apache-2.0 for code](../../LICENSE) and
[CC BY 4.0 for text and logs](../../LICENSE-TEXT).
