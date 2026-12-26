# One cheaper help bit saves only a vanishing fraction of circuit size

**avaava791 · v0.1.0 · 26 December 2026 · Not peer-reviewed**  
[Manuscript](PAPER.md) · [日本語概要](README_ja.md) · [Lean project](lean/) · [Citation](CITATION.cff)

## Abstract

Give a circuit for a Boolean target $q$ one extra input bit $E(x)$, computed from the same input and chosen specifically for $q$. The only condition is that $E$ is strictly cheaper than $q$, so $C(E)<C(q)$. Let $D(H)$ be the worst case, over all targets of size $C(q)=H$, of the residual cost $d(q\mid E)$ after the best such bit. Taking $E$ constant gives the trivial upper bound $D(H)\le H$. The content of this work is the matching lower bound
$$
D(H)\ \ge\ H-(972H^3)^{1/4}\qquad(H\ge1),
$$
and more precisely $s\,(H-D(H))\le 2H$ for integers $s\ge2$ and $H\ge12s^4$. With $D(H)\le H$ this gives $\lim_{H\to\infty}D(H)/H=1$. In the worst case one strictly cheaper bit saves only $O(H^{3/4})$ of $H$ gates. By contrast, the best case over both $q$ and $E$ saves exactly $H-1$ gates. The circuit model is unrestricted fan-out circuits over all sixteen binary Boolean operations. The lower bound is formalized in Lean 4 using only Lean's standard library.

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| Lower bound $(H-D(H))^4<972H^3$ for every $H\ge1$, i.e. $D(H)>H-(972H^3)^{1/4}$ | Lean-checked (`DeltaPlain.circuits`, `DeltaResult.fourth`, `DeltaResult.witness`); paper proof | [PAPER.md §§2–7](PAPER.md), [lean/](lean/) |
| $s\,(H-D(H))\le2H$ for $s\ge2$, $H\ge12s^4$ | Lean-checked (`DeltaLimit.quantitative`); paper proof | [PAPER.md §7](PAPER.md) |
| Trivial upper bound $D(H)\le H$ (constant helper) | Immediate on paper; in Lean it appears as part of `DeltaLimit.modulus` (stated there for large $H$) | [PAPER.md §1](PAPER.md) |
| Hence $D(H)/H\to1$, and $D(H)\le(1-\varepsilon)H+b$ fails for all large $H$ | Lean-checked (`DeltaLimit.limit`, `DeltaLimit.no_gap`, `DeltaResult.direct`) | [PAPER.md §2](PAPER.md) |
| $D(H)$, defined as a max over all input lengths and targets, is attained on $H+1$ inputs and equals Lean's `rate H` | Lean-checked (`LimitRate.minimax`) | [lean/LimitRate.lean](lean/LimitRate.lean) |
| Best case: maximizing the saving over both $q$ and $E$ gives exactly $H-1$ | Lean-checked (`DeltaPlain.saving_cap`, `DeltaPlain.conjunction`) | [lean/DeltaPlain.lean](lean/DeltaPlain.lean) |
| Lemmas 1–4 of the manuscript | Lean-checked (see the table in [PAPER.md §8](PAPER.md)); paper proofs | [PAPER.md §§3–6](PAPER.md) |
| Stronger estimate $H-D(H)<2\sqrt{3(H+1)}-2$ ($H\ge12$) | **Not part of this release. Unverified.** Derived in unpublished notes from an exact $4n-1$ bound and finite computer checks. Not formalized, and not checked by the referee | — |
| Exact order of $H-D(H)$ | Open | — |
| Conditional circuit size $d(q\mid E)$ as a notion; help bits | Cited prior work (no novelty claimed for the definition) | [Prior work](#prior-work-and-novelty-check) |

## What is not claimed

- **This has essentially nothing to do with P vs NP.** All circuit sizes involved are linear in the number of inputs: the core function has $N=3n$ inputs and circuit size about $4n\approx(4/3)N$, and the final targets have size $H$ on $H+1$ inputs. This is below the frontier of explicit lower bounds for general circuits, about $3.1N$ (Li and Yang, STOC 2022), with reported improvements to $3.5N$ and $4N-O(\log N)$ (Mishra and Santhanam, 2026). Moreover, our hard targets are found by finite search and are not explicit. Nothing here gives superlinear circuit lower bounds or separates complexity classes.
- The square-root estimate in the table above is **not claimed**. It depends on an exact $4n-1$ lower bound for the core function that is proved only on paper in unpublished notes, and on finite computer checks. It is not formalized and was not examined in depth by the AI-assisted review. The main theorem does not use it.
- We make no claim that the hard target functions are explicit or efficiently constructible.
- We claim no novelty for conditional circuit size, gate elimination, the dimension bound for nonlinear gates, or parity substitution as individual techniques (see the precedents below).
- Priority has not been established by an expert. The literature search below is limited.

## Definitions

**Paper definitions.** All sixteen binary Boolean operations cost one gate. Constants, input wires and fan-out are free. A standalone negation costs one gate. $C(q)$ is the minimum gate count for $q:\{0,1\}^n\to\{0,1\}$. $d(q\mid E)$ is the minimum size of a circuit $B$ reading all of $x$ and one extra wire, with $B(x,E(x))=q(x)$ for all $x$. Its behavior when the extra wire disagrees with $E(x)$ is arbitrary. Both encoder and decoder read the whole input. Then
$$
D(H)=\max_{n,\ q:\,C(q)=H}\ \min_{E:\,C(E)<H}\ d(q\mid E).
$$

**Lean model.** The circuit model is defined from scratch in [`lean/Cone.lean`](lean/Cone.lean), using only Lean's core library (`import Std`). It does not use the circuit definitions of Mathlib or CSLib. The definitions in full:

```lean
inductive Wire where
  | input (i : Nat)
  | message (j : Nat)
  | fixed (b : Bool)
  | gate (d : Nat)

structure Gate where
  op : Bool → Bool → Bool
  left : Wire
  right : Wire

structure Circuit where
  gates : List Gate
  out : Wire

def read (x msg state : List Bool) : Wire → Bool
  | .input i => x[i]?.getD false
  | .message j => msg[j]?.getD false
  | .fixed b => b
  | .gate d => state[d]?.getD false

def run (x msg : List Bool) : List Gate → List Bool
  | [] => []
  | g :: gs =>
    let state := run x msg gs
    g.op (read x msg state g.left) (read x msg state g.right) :: state

def eval (C : Circuit) (x msg : List Bool) : Bool :=
  read x msg (run x msg C.gates) C.out
```

The newest gate is at the head of `gates`. A gate reference `.gate d` is relative, with `0` the newest earlier gate, so each gate reads only earlier gates and circuits are acyclic by construction. Any of the 16 operations `op : Bool → Bool → Bool` costs one gate, and a negation is a gate whose operation ignores one argument. Inputs, constants (`.fixed`) and fan-out are free. The list `msg` holds the help bit (`.message 0`). References outside a list read `false`.

**The Lean statement.** The main theorem mentions only these objects. It does not mention $C$, $d$ or $D$:

```lean
theorem circuits (H : Nat) (pos : 1 ≤ H) :
    ∃ C : Circuit, C.gates.length = H ∧
      (∀ A : Circuit, A.gates.length < H →
        ∃ x : List Bool, x.length = H+1 ∧ eval A x [] ≠ eval C x []) ∧
      (∀ E B : Circuit, E.gates.length < H → 972*H^3 ≤ (H-B.gates.length)^4 →
        ∃ x : List Bool, x.length = H+1 ∧ eval B x [eval E x []] ≠ eval C x [])
```

In words: for every $H\ge1$ there is an $H$-gate circuit $C$ on $H+1$ inputs such that (1) no circuit with fewer than $H$ gates computes the same function, so it has size exactly $H$; and (2) for every encoder $E$ with fewer than $H$ gates and every decoder $B$ with $b$ gates such that $(H-b)_+^4\ge972H^3$, the decoder errs on some input. Lean's natural-number subtraction is truncated, which gives the $(\cdot)_+$. The encoder is evaluated with an empty message list, so any message wire it has reads the constant `false`. Since (2) holds for every decoder below the threshold, $d(q\mid E)>H-(972H^3)^{1/4}$ for every cheaper $E$. This is the lower bound on $D(H)$.

The same result is also stated through Lean's quantity `MaxAffine.rate H`. `LimitRate.minimax` shows that `rate H` is exactly $D(H)$ as defined above, with `TailMin.solo n q` the minimum size on $n$-bit inputs and `TailMin.fee n E q` the minimum decoder size. Then `DeltaResult.fourth` states `(H - rate H)^4 < 972*H^3` and `DeltaLimit.limit` states `TendsToOne rate`, where

```lean
def TendsToOne (f : Nat → Nat) : Prop :=
  ∀ k : Nat, 0 < k → ∃ N : Nat, ∀ H ≥ N, 0 < H ∧ f H ≤ H ∧ k*(H-f H) < H
```

**What is Lean-checked and what is on paper.** Every claim marked Lean-checked in the table is a theorem of the Lean project, audited by `#print axioms`. The [manuscript](PAPER.md) is a human-readable account of the same proof. The Lean proof of Lemma 1 is organized slightly differently from the text (see PAPER.md §8). Informal statements about motivation, related work and the relation to circuit lower bounds are on paper only. The square-root estimate is neither in Lean nor in this release.

## Prior work and novelty check

**Closest notions.**
- *Help bits.* Cai (IPL 1990) proved exponential lower bounds for constant-depth circuits computing $m$ parities with $m-1$ help bits. Nisan, Rudich and Saks (FOCS 1994) proved the decision-tree analogue. Arvind and Srinivasan (arXiv:0911.4337) studied constant-depth circuits and algebraic branching programs with help functions. Those works allow arbitrary help functions and ask about several instances in restricted models. Here there is one target and one help bit, the help bit must be strictly cheaper than the target in general $B_2$ circuit size, and we ask for the worst-case saving in exact gate count.
- *Conditional circuit size.* $d(q\mid E)$ is a case of conditional circuit size, defined by Boyack (MIT PhD thesis, 1985, Ch. 2) for all sixteen binary gates. Lean definitions of relative circuit complexity exist in CSLib (`Cslib.Computability.Circuit.RelativeComplexity`, pull request #960) and in complexitylib. **We claim no novelty for the definition.**
- *Techniques.* The proof combines known ingredients: decomposition through one intermediate signal (Ashenhurst-type decomposition, e.g. Lin, Jiang and Lee, ICCAD 2008), a dimension bound for nonlinear gates (Çalık, Sönmez Turan and Peralta), gate elimination combined with such counting (Kojevnikov and Kulikov, CiE 2010), and parity substitution. The proposed contribution for review is the quantity $D(H)$ and its asymptotics. The main new step is controlling the number of replacements by a cheaper signal through strict descent in integer cost, followed by amplification with parity blocks.

**Search.** On 26 December 2026 (around 03:00 UTC) we searched arXiv and alphaXiv (semantic search over arXiv), the web (including ECCC and author pages through a web search engine), and GitHub (repository, code, issue and pull-request search). Terms: “help bits”, “helper bit”, “help functions”, “conditional circuit complexity”, “relative circuit complexity”, `RelativeComplexity`, “one bit advice circuit size”, “decomposition f(x)=h(x,g(x)) gate count”, “strictly cheaper helper”, “gate elimination inner product”. An earlier search for the AI-assisted review also covered “helper function”, “symmetry of information for circuit size”, “direct sum”, “mass production” and “parity substitution”. We found no result about the same max-min quantity or its limit. Soviet-era literature and some paywalled papers (Uhlig, Paul) were not checked in full text. X was checked only through public web indexing. This search does not establish priority.

## Lean

- Toolchain: Lean `v4.34.0` ([lean/lean-toolchain](lean/lean-toolchain)). No external packages ([lean/lake-manifest.json](lean/lake-manifest.json) is empty), so there is no `lake exe cache get` step.
- The project consists of exactly the 148 modules imported by `DeltaPlain`. No `sorry`, `admit`, `axiom` declarations, `native_decide`, `implemented_by` or `@[extern]`. Some finite case checks use `decide` or `decide +kernel`, both checked by Lean's kernel.
- Build and audit:

  ```sh
  cd lean
  lake build                     # 150 jobs, about 5 minutes on 4 cores
  lake env lean Axioms.lean      # statements and #print axioms
  ```

- The audited theorem names are listed in [lean/EXPECTED_THEOREMS.txt](lean/EXPECTED_THEOREMS.txt). The output is in [lean/axioms.log](lean/axioms.log). Every audited theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

**Local verification record (26 December 2026).** A clean build of this folder from an empty `.lake` (Lean v4.34.0, Linux x86_64, 4 cores, 16 GB), followed by a scan for forbidden constructs and the axiom audit, all passed. The build completed with 150 jobs in 4 min 39 s. The audit matched all 20 names in `EXPECTED_THEOREMS.txt`, both from `Axioms.lean` and from an independently generated file that re-imports the modules. Earlier, during the AI-assisted review, an independent clean build of the original development with the official Lean 4.34.0 release succeeded, and `leanchecker --fresh DeltaPlain` replayed the kernel check of `DeltaPlain` and all its dependencies. These are local checks, not CI runs.

## Use of AI

The author chose the research direction and approved public release. OpenAI's models (through Codex) developed the proofs, the Lean formalization and the first drafts. Anthropic's Claude wrote an AI-assisted referee report on the result, reproduced the Lean build, and prepared this release, including the revisions the report asked for (scope of the main claim, the Lemma 1 boundary argument, motivation and help-bit literature, separation of the unverified square-root estimate). There has been no independent human peer review.

## How to cite

See [CITATION.cff](CITATION.cff). The repository licenses are [Apache-2.0 for code](../../LICENSE) and [CC BY 4.0 for text and logs](../../LICENSE-TEXT).
