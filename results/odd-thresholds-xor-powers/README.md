# Odd thresholds for parity certificates of XOR powers

**avaava791 · v0.1.1 · 26 December 2026 · Not peer-reviewed**  
[Manuscript (PDF)](paper/odd-thresholds.pdf) · [TeX source](paper/) · [日本語概要](README_ja.md) · [Verification guide](VERIFICATION.md) · [Citation](CITATION.cff)

## Abstract

Take the XOR of $j$ disjoint copies of a Boolean function $f$ on $d$ bits. Let $a_f(j)$ and $C_f(j)$ be the least codimension of an affine subspace of $(\mathbb F_2^d)^j$ on which this XOR is affine, respectively constant. The parity equations may mix any of the copies. With $\alpha_f=a_f(2)$ one always has $2R_f(j)\ge j\alpha_f$ for $R\in\{a,C\}$, and $a_f(2i)=i\alpha_f$ for every $i$. Let $L_R(f)$ be the least **odd** $j$ with equality, and $M_R(d)$ the largest finite value of $L_R(f)$ over all $f$ on $d$ bits. The earlier result [xor-parity-certificates](../xor-parity-certificates/) left open whether $\log_2 M_R(d)$ grows linearly. Here we determine its order:

$$
\frac{d^2}{36}-O(d\log d)\ \le\ \log_2 M_R(d)\ <\ \left\lfloor\frac{(d+1)^2}{8}\right\rfloor+3 ,
$$

so $M_R(d)=2^{\Theta(d^2)}$ under either convention (Theorem A). For $f$ given by a Boolean circuit, deciding whether $L_R(f)<\infty$ is PSPACE-complete. Deciding $L_R(f)\le K$ is PSPACE-hard even under the promise $L_a=L_C<\infty$. Under the same promise, approximating $L_R$ within a factor $2^{n^\varepsilon}$ in polynomial time, for a fixed $\varepsilon>0$ and circuit length $n$, would imply P = PSPACE (Theorem B).

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| Lower bound $2R_f(j)\ge j\alpha_f$ and pairing of indecomposable residuals for a witness of minimum total projection dimension (Lemmas 2.1–2.2) | Restated from the earlier result, with proofs included. Lean-checked as part of the upper bound | Manuscript §2. Earlier: [SPECTRA §2](../xor-parity-certificates/SPECTRA.md), [UPPER](../xor-parity-certificates/UPPER.md) |
| **Upper bound** $\log_2 M_R(d)<\lfloor(d+1)^2/8\rfloor+3$ (Proposition 2.5) | Paper proof. **Lean-checked without hypotheses** in a self-contained finite-bit model (`Slice.Cost.maximum_upper`) | §2, [guide §2](VERIFICATION.md) |
| Finiteness iff equality at the single odd multiplicity $8\cdot2^{\lfloor(d+1)^2/8\rfloor}-1$, and the rank criterion | Paper proof. Lean-checked (`Slice.WidthTest.finite_iff`, `Slice.Extremal.finite_iff`). In `Extremal.finite_iff` the matrix comes from a catalogue chosen by `Classical.choice` (any catalogue satisfying `Slice.Bounds.Local`); the equivalence is proved for every such catalogue (`Slice.Bounds.finite`), so it applies to the matrix of §5.1 | §2, §5.1 |
| Rectangle lemma and carry tags | Paper proof. Lean-checked as standalone lemmas (`Slice.Rectangle.maximal_rectangle`, `Slice.Carry.edge_iff`). Their link to the Boolean construction is on paper | §3 |
| **Lower bound** $\log_2 M_R(d)\ge d^2/36-O(d\log d)$, with polynomial-size nonuniform circuits and $L_a=L_C$ | Paper proof (§§3–4). In Lean **only conditionally**: `Slice.Cost.growth` assumes `Slice.CounterFamily.Geometry`, and `Slice.FailureRows.growth` assumes `Construction`, both of which state the geometric core of §4. The existence of suitable tables (Lemma 4.1) is not formalized | §§3–4, [guide §2](VERIFICATION.md) |
| PSPACE membership of finiteness | Paper proof (§5). The rank criterion is Lean-checked. The polynomial-space algorithm is not formalized | §5 |
| **PSPACE-hardness** of finiteness, hardness of the cutoff $L_R\le K$, and the $2^{n^\varepsilon}$ approximation gap | Paper proof (§§6–7). In Lean **only conditionally**: `Slice.Packed.transfer`, `finite_iff`, `cutoff` and `recover` assume `Slice.Packed.Inner` (tables for accepted seeds pass the local tests with one shared labelling, and a good seed exists). Label separation across seeds (Lemma 6.1), the uniform circuit and all complexity-class conclusions are on paper | §§6–7 |
| Exact hitting time $L=2\max(N,1)+1$ in the edge-list graph | Paper proof. Lean-checked (`Slice.Distance.exact_minimum`, `Slice.MachineColour.odd_iff`) | §7.1 |
| Bent functions have $L_C\in\{1,\infty\}$ | Paper proof using Leander's thesis, Corollary 4.13 (cited) | §1.3 |
| One-copy costs for all 4-bit functions, and the edge-list minimum for 3,413 small maps | Computer check of finite cases | [checks/](checks/) |
| Even-copy diagonal, parity complexity measures, succinct-graph framework, rank computation with entry access | Cited known results and standard techniques | §1.3, §5.2 |
| Leading constant of $\log_2 M_R(d)/d^2$; complexity of the cutoff problem beyond hardness; deterministic choice of the tables | Open | §8 |

## What is not claimed

- **The upper bound in Lean is the only main bound with no hypotheses.** The lower bound of Theorem A and the hardness part of Theorem B are formalized only as implications from stated hypotheses (`Geometry`/`Construction` and `Packed.Inner`/`Design`), which contain the geometric core of §4 and §6. No concrete function or circuit has been shown in Lean to satisfy them. The axiom report does not show these hypotheses, because they are theorem arguments, not axioms.
- **Input model.** The PSPACE results are for $f$ given by a Boolean circuit. For an explicit truth table of length $T=2^d$, finiteness is decidable in time $2^{O((d+1)^2)}=T^{O(\log T)}$ (§5.1). So the truth-table version is in quasi-polynomial time, and PSPACE-hardness for it would put PSPACE inside quasi-polynomial time. We do not expect it.
- **P vs PSPACE.** These results have essentially no bearing on P vs PSPACE. Theorem B adds one PSPACE-complete problem. As for any PSPACE-complete problem, a superpolynomial time lower bound for it would be equivalent to P ≠ PSPACE, and no such lower bound is proved. Nothing here resolves P vs NP or P vs PSPACE, or proves independence.
- **Known parts.** The diagonal construction behind equality at even multiplicities ($a_f(2m)=m\alpha_f$) appears in O'Donnell, Sun, Tan, Wright and Zhao, §6. The exact identity also uses the two-flag lower bound and repetition of an optimal pair. The skeletons of the hardness proof (a succinctly described configuration graph) and of membership (rank of an exponential matrix with polynomial-space entry access, after Mulmuley and Berkowitz) are standard techniques. The proposed contribution is the encoding into optimal restrictions of one Boolean function, the count by affine sections, and the matrix-cycle lower bound.
- **Explicitness.** The functions of the lower bound come from an existence proof. No truth table or concrete coefficient list is given, even for the 1,024-bit example.
- **Cost away from equality.** The results concern the first exact equality at odd multiplicity. The cost per copy always converges to $\alpha_f/2$ with error $O(d/j)$, so the delay is about exactly zero additive excess.

## Definitions

A flat is a nonempty affine subspace over $\mathbb F_2$, possibly translated. No input point is fixed in advance. Constants count as affine. $C_f(j)$ is the parity kill number of the scalar output $f^{\oplus j}$. The benchmark is $\alpha_f=a_f(2)$ in both conventions. The Lean model defines binary words, flats and dimensions directly in Lean's standard library, with no Mathlib. [Verification guide §1](VERIFICATION.md) lists the definitions and the theorems showing that they compute these quantities.

## Prior work and novelty check

The closest work is the parity kill number and the even-copy diagonal of O'Donnell et al.; composition bounds of Iyer and Whitmeyer; direct sums for parity decision trees of Besselman et al. (CCC 2025), which use a prescribed hardest input and recover the whole tuple; normality of Boolean functions and Leander's results on normal direct sums of bent functions; and, for the complexity part, succinct graph problems (Galperin–Wigderson, Papadimitriou–Yannakakis, Balcázar–Lozano–Torán), PSPACE-completeness of succinct determinant vanishing (Grenet–Koiran–Portier; Lohrey–Schmidt-Schauß), and PSPACE-complete bipartiteness for local Hamiltonians (Karakashian–Hen). See §1.3 and the references of the manuscript. The earlier result [xor-parity-certificates](../xor-parity-certificates/) gave $2^{d/16}-1\le M_R(d)\le 4(d+1)2^{\lfloor(d+1)^2/4\rfloor}$ and left the growth rate open.

On 26 December 2026 (around 03:00–03:10 UTC) we searched arXiv (alphaXiv full-text search), the web, GitHub code and issue search, and site-filtered web results for X and Google Scholar. Terms included “parity kill number”, “first odd equality”, “odd threshold” with XOR and parity, “XOR powers” with “parity certificate”, XOR of disjoint copies with affine restrictions, “parity decision trees” with “direct sum”, and PSPACE-completeness with affine restriction, normality and Boolean circuits. Recent preprints on Boolean derivatives, nonhomomorphicity under affine restrictions and parity projections turned up. None of them states either main theorem. Coverage of X and Google Scholar through site filters is limited. This search does not establish priority.

## Lean

- Toolchain: `lean/lean-toolchain` (Lean 4.34.1). `lean/lake-manifest.json` has no external packages.
- Build: `cd lean && lake build` (83 jobs).
- Axioms: `lake env lean AxiomsSlice.lean` → [`lean/axioms.log`](lean/axioms.log). All 799 theorems in [`lean/EXPECTED_THEOREMS.txt`](lean/EXPECTED_THEOREMS.txt) use only `propext`, `Classical.choice` and `Quot.sound`.
- Hypotheses carried by the main Lean theorems are listed in the [verification guide](VERIFICATION.md).

## Use of AI

The author chose the research direction and approved public release. OpenAI's ChatGPT and Codex were used substantially to develop constructions and proofs, draft and revise the text, look for counterexamples, and write the Lean formalization. Anthropic's Claude reviewed the arguments and prepared this release, including the edits listed below. There has been no independent human peer review.

Changes made for this release, following an AI-assisted review: an explicit remark on truth-table input (§5.1), a statement of which techniques are standard (§1.3), the P vs PSPACE wording (§8), and a more precise description of the Lean hypotheses (§8).

## Changes in v0.1.1

Changes made after an independent AI review of v0.1.0 (26 December 2026). The manuscript (PDF and TeX source, which keeps its version line 0.1.0) and the Lean project are unchanged.

- VERIFICATION.md §1: the constant `Slice.dimS` does not exist; the correct name is `Slice.Block.dimS`.
- Claims table and VERIFICATION.md §2: a note that the matrix in `Slice.Extremal.finite_iff` is built from a catalogue chosen by `Classical.choice` (any catalogue satisfying `Slice.Bounds.Local`), and that the equivalence is proved for every such catalogue (`Slice.Bounds.finite`), so it applies to the matrix of §5.1.

## How to cite

See [CITATION.cff](CITATION.cff). The repository licenses are [Apache-2.0 for code](../../LICENSE) and [CC BY 4.0 for text and logs](../../LICENSE-TEXT).
