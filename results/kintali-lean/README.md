# A partial Lean formalization of Kintali, "NEXP ⊄ TC⁰ / NSUBEXP ⊄ NC¹"

Author: avaava791. Version 0.1.0. Date: 2026-12-28. Not peer-reviewed. Japanese version: [README_ja.md](README_ja.md).

## Abstract

S. Kintali's paper (announced 2026-12-25) claims NEXP ⊄ TC⁰ and NSUBEXP ⊄ NC¹. Lance Fortnow's Lean
development [fortnow/ai-papers](https://github.com/fortnow/ai-papers) (`nexp-nc1-lean`, commit
78c4185) follows the paper for NEXP ⊄ NC¹ but leaves two steps as hypotheses: Lemma 2.1 (short
exposing maps, `NC1.Bridge.ShortLemma`) and the inductive step of Section 3.3
(`NC1.Level.LevelStep`). This folder proves both, on Fortnow's own definitions, so that his
Proposition 7.1 and his protocol lemma for NC¹ formulas ("Lemma A") hold without hypotheses. It
also formalizes the TC⁰ → bounded fan-in simulation of Section 6 (majority by a Wallace tree of
3-to-2 compressors, a ripple-carry adder and a comparison with ⌈k/2⌉) and feeds it into Lemma A.
No error in the paper was found.

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| Lemma 2.1 in Fortnow's form (equal input lengths, γ-exposing, the o(1) as "for all ε"): `Kintali.short_lemma` | Lean-checked | `lean/Kintali/Asymp.lean` |
| Fortnow's `NC1.Bridge.ShortLemma` (exactly his `Prop`): `KBridge.shortLemma`; hence Lemma 5.1 `NC1.Level.SplitLemma`: `KBridge.splitLemma` | Lean-checked | `lean/KBridge.lean` |
| Fortnow's `NC1.Level.LevelStep` (Section 3.3): `KBridge.Step.levelStep`; hence `NC1.Level.PropLevel` and `NC1.Level.LemmaA` | Lean-checked | `lean/KBridge/LevelStep.lean` |
| TC⁰ → fan-in-two formulas: depth ≤ d·(6⌈log F⌉ + 4⌈log(F+1)⌉ + 5) for depth d and fan-in F: `KBridge.TC0.toFormula`; majority gate correctness `eval_majF` | Lean-checked | `lean/KBridge/TC0.lean` |
| Lemma A cost bound for TC⁰ circuits of depth ≤ H and fan-in ≤ (n+1)^A: `KBridge.TC0.tc0_hasCost` (a corollary, not a statement of the paper) | Lean-checked | `lean/KBridge/TC0Cost.lean` |
| Kintali's extension-field packing of labels (team sizes, viewers, projections) and the slot-wise recovery identity (4) | Lean-checked as standalone lemmas; not used in `levelStep` | `lean/Kintali/Labels.lean`, `lean/Kintali/Recover.lean` |
| Lemma 4.1 (disjoint matching identity) for small (r, D) | Checked by `decide` | `lean41-smallcases/` |

## What is not claimed

- This does not resolve P vs NP, and it does not formalize the final theorems. Fortnow's
  `NC1.Bridge.contradiction` derives NEXP ⊄ NC¹ from Lemma A plus classical hypotheses (`encode`,
  `easy`, `machine`: the nondeterministic time hierarchy, easy witnesses, machine constructions),
  which are not formalized here. Neither are Kintali's NSUBEXP form, the #SAT algorithm of
  Section 6 (Theorem 6.1), or Section 8.
- `levelStep` is proved in Fortnow's single-field version of the labels. The assembly with
  Kintali's extension-field packing is not done: Fortnow's framework compares labels coordinate
  by coordinate, while the packing compares whole slots.
- TC⁰ circuits are represented as trees (`KBridge.TC0.TC`). Unfolding a circuit into a tree keeps
  depth and fan-in, but that unfolding is not formalized.

## Definitions

All central definitions are Fortnow's, imported from his package (not copied): `Det`, `mono`,
`Poly`, `Vis`, `Low`, `Exposing`, `Good` (`NC1Referee4`), `Formula`, `Cube`, `Blocks`, `HasCost`
and the level/team machinery (`NC1Level`). `Kintali.Basic` re-exports them in the namespace
`Kintali`. Own definitions: the circuit type `TC` (literals, constants, negation, unbounded
fan-in AND/OR/majority; majority outputs 1 iff at least ⌈k/2⌉ inputs are 1, as in the paper;
`TC.depth` counts a negation as a level and fan-in 0 is allowed, which does not matter since the
theorems hold for every depth bound), and the concrete labels and teams of the Section 3.3
assembly (`KBridge/StepLabels.lean`, `KBridge/StepSecond.lean`).

## Prior work and novelty check

- Fortnow, fortnow/ai-papers `nexp-nc1-lean` (about 14k lines, Lean v4.33): Lemmas 2.2, 4.1, 5.1
  proved; Sections 2.3 and 3.2 proved from `ShortLemma`; `LevelStep` stated with its ingredients
  proved. Its files state that it has had no human review.
- A Lean formalization by @lechmazur is mentioned publicly, but its repository is not public and no
  error has been reported (https://github.com/jaredec/todayinai/issues/372, checked 2026-12-27).
- Web and GitHub searches "Kintali NEXP TC0 NC1 error", "Kintali NEXP lean" (2026-12-27): no
  reported error and no other formalization found.

## Lean

- Toolchain: `lean/lean-toolchain` (Lean v4.33.0). Dependencies pinned in `lean/lake-manifest.json`
  (Fortnow's repository at 78c4185, Mathlib v4.33.0).
- Build: `cd lean && lake exe cache get && lake build`
- Axioms: `lake env lean scripts/Axioms.lean` and `lake env lean scripts/AxiomsKintali.lean` →
  output in `lean/axioms.log` (only `propext`, `Classical.choice`, `Quot.sound`). No `sorry`,
  `admit`, new axioms or `native_decide`.
- `lean41-smallcases/Lemma41.lean`: plain Lean v4.37.1, no Mathlib.

## Use of AI

The Lean code and the documents were written by Anthropic's Claude (Opus 5.5); one review round
was done by a separate Claude session. The author chose the target and the scope (stop before the
classical parts and before the packed-label assembly) and approved publication. The work has not
been reviewed by human experts.

## How to cite

See `CITATION.cff` in this folder.
