# One cheaper bit for quadratic and cubic Boolean functions

**avaava791 · v0.1.0 · 26 December 2026 · Not peer-reviewed**

[Three-page note](note.pdf) · [LaTeX](note.tex) · [日本語概要](README_ja.md) · [Lean sources](lean/) · [Verification](verification.log) · [Citation](CITATION.cff)

How much work can a circuit always save if it receives one bit computed by a smaller circuit? For targets of algebraic degree at most two, the guaranteed saving is asymptotically a third of the original size. Allowing degree three reduces that fraction to zero.

For example, at **1,021 gates**, every quadratic target admits a decoder using at most **681** gates. There is a cubic target on 1,001 essential inputs for which every allowed bit leaves at least **937** gates to compute. The second number is a lower bound from a specific construction.

## The quantity being measured

A circuit uses any of the sixteen binary Boolean operations, with one gate per operation. Inputs, constants, wires and fan-out are free. A standalone negation costs one gate. Write $C(f)$ for minimum size. The preprocessing bit $E(x)$ can depend on the whole input and be chosen separately for each target. For $H=C(f)>0$, let

$$
C(f\mid E)=\min_{B:\ \forall x,\ B(x,E(x))=f(x)} |B|,
\qquad
d(f)=\min_{C(E)<H} C(f\mid E).
$$

We ask how much work **remains** when the bit is already available. By composition, $C(E)+C(f\mid E)\ge H$. A budget of $H$ would let the encoder send the target itself. The strict inequality gives the largest integer budget that excludes this shortcut.

Let $D_j(H)$ be the maximum of $d(f)$ over all arities and targets of size exactly $H$ and algebraic degree **at most** $j$ over $\mathbb F_2$. Only the target has a degree constraint. Thus $H-D_j(H)$ is the saving guaranteed across this class.

## Claims and their status

| Claim | Status | Lean entry point |
|---|---|---|
| For $H\ge3$, $\lfloor 2H/3\rfloor\le D_2(H)\le\lfloor(2H+1)/3\rfloor$. The limiting ratio is $2/3$. | Checked, including the integer convergence estimate | [DeltaQuad.bounds and modulus](lean/DeltaQuadRate.lean) |
| For $H\ge1$, $s=H-D_3(H)$ satisfies $s(s+12)\le8H$. The limiting ratio is $1$. | Checked for every positive size | [DeltaTri.sharp_bounds](lean/DeltaCubicTheorem.lean) and [cubic_limit](lean/DeltaTriComplete.lean) |
| Fix $e=H+1-N\ge1$ where $N$ is the number of essential inputs. For $H\ge3e+1$, $H-1\le(e+2)(H-D_{3,e}(H))\le H+2e(e+1)$. The limiting ratio for this restricted maximum is $(e+1)/(e+2)$. | Checked | [DeltaTriAnchor.fixed_bounds and fixed_limit](lean/DeltaCubicTheorem.lean) |
| The cubic limit holds uniformly for every integer encoder cap $0\le b(H)<H$, including $\lfloor(1-\varepsilon)H\rfloor$ for fixed $0<\varepsilon\le1$. | Checked corollary by monotonicity. The floor example is a direct substitution. | [BudgetNote.uniform](lean/BudgetNote.lean) |
| The numerical comparison at $H=1021$ | Checked with $e=21$ for the cubic witness | [BudgetNote.example1021](lean/BudgetNote.lean) |
| With the degree restriction removed, the same square-root bound holds. | Checked corollary. This strengthens the bound in [record 7](../one-bit-help-savings/). | [DeltaTri.all_degree_bound](lean/DeltaCubicTheorem.lean) and [LimitRate.minimax](lean/LimitRate.lean) |
| Interpretations via multilinear polynomials and real limits | Explained below on paper | [Formal statements](lean/axioms.log) |
| Exact order of $H-D_3(H)$ and the choice between the two quadratic bounds when $H\equiv1\pmod 3$ | Left open here | |

The smaller-budget corollary is specific to the conclusion that the ratio tends to one. For instance, at cap zero the composition inequality gives $d_0(f)\ge H$ for every target, including quadratics. The explicit cubic witnesses have linear-size ordinary circuits. No complexity-class separation is claimed.

## How to read the proof

- [Page 2](note.pdf#page=2) compares three decoder costs using affine first differences and an elementary cut in a minimum circuit. The lower example is a product of two overlapping parities.
- [Page 3](note.pdf#page=3) starts from $(X+\sum_i u_i v_i)(Y+\sum_i u_i)$. Hiding any two inputs among $X,Y,u_1,\ldots,u_e$ from the decoder forces a sufficient bit to cost at least the full $3e+1$ gates. [The two-input omission lemma](lean/DeltaCubicTheorem.lean) and [parity substitution](lean/DeltaTriAnchorWeight.lean) convert this into a residual gate bound at every large enough size.
- The note is a proof guide. The Lean development contains the detailed counting, restrictions and [finite certificates](lean/DeltaTriShiftProof.lean). The certificates are checked by the kernel. No result from an external enumeration is assumed.

## Definitions and formal scope

This is a self-contained Lean development using the standard library. [Cone.Circuit](lean/Cone.lean) represents an acyclic circuit by a list of gates. Out-of-range wire indices read as the free constant false. [TailMin.solo and fee](lean/TailMin.lean) minimize ordinary and conditional size on the Boolean cube. In the latter, correctness is required only on the graph of $E$. [Hard](lean/DeltaCone.lean) quantifies over **all** cheaper bits. The [quadratic](lean/DeltaQuadRate.lean) and [cubic](lean/DeltaTriLift.lean) definitions of `Optimal` each state both attainment and the universal upper bound.

We count essential inputs only. Dummy inputs can be fixed in the encoder and decoder together, while any solution on the smaller cube can ignore them. The quadratic formalization takes $N\ge2$, automatic in its range $H\ge3$.

- [Quadratic](lean/DeltaDerivative.lean) means every first difference is affine. In the unique multilinear expansion, taking the difference in $x_i$ removes $x_i$ from precisely the monomials containing it. Distinct such monomials stay distinct. This proves the equivalence with degree at most two.
- [AtMost](lean/DeltaDegree.lean) is a degree certificate formed from constants and inputs by sums, products, increasing the bound and equality on the cube. Expansion and $x_i^2=x_i$ give the usual degree bound. Conversely, each monomial can be built as a product, then the terms added at a common bound.
- Limits use integer inequalities. For example, for each positive integer $j$, eventually $0\le H-D_3(H)$ and $j(H-D_3(H))<H$. Dividing by $jH$ gives the ordinary limit. The other estimates use the same argument after clearing denominators.

## Related work and search scope

Conditional size is established terminology. [Boyack, PhD thesis, Chapter 2](https://people.csail.mit.edu/rivest/student-theses/phd-1985-boyack.pdf#page=30) allows the full binary basis. [CSLib's relative circuit complexity](https://www.cslib.io/cslib-frontier/Cslib/Computability/Circuit/RelativeComplexity.html) also evaluates circuits on the graph of the supplied function. This project uses its own list representation and a single message wire.

[Nisan, Rudich and Saks](https://doi.org/10.1137/S0097539795282444) study help bits for parallel decision trees. [Arvind and Srinivasan](https://arxiv.org/abs/0911.4337) study help functions for constant-depth circuits and help polynomials for algebraic branching programs. [Uhlig's mass production bound](https://www.cslib.io/cslib-frontier/CslibFrontier/Computability/Circuit/Boolean/MassProduction/Uhlig.html) concerns joint computation of several copies. Here one target is optimized over all strictly cheaper scalar helpers, with unrestricted decoder depth.

Relevant techniques include the column criterion in [Lin, Jiang and Lee](https://cecs.uci.edu/~papers/iccad08/PDFs/Papers/01B.2.pdf), gate elimination and multiplication counts in [Kojevnikov and Kulikov](https://www.lirmm.fr/~ashen/nafit/2010-kulikov.pdf), and the dimension bound in [Çalık, Sönmez Turan and Peralta](https://doi.org/10.1007/s12095-020-00445-z). For $e=2$ the change $S=Y+u_1+u_2$ turns our six-variable product into $S(X+u_1v_1+u_2v_2)$, the second representative in [Sönmez Turan and Peralta, Proposition 3.3](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=932391). We count every gate, including XORs.

On 26 December 2026 a targeted web and arXiv search used “relative circuit complexity”, “conditional circuit complexity”, “help bits”, “quadratic cubic Boolean functions gate elimination” and “direct sum Boolean circuits Uhlig”. This was a check of context. We make no priority claim.

## Reproduce

Lean 4.34.0 is [pinned](lean/lean-toolchain) with [no external packages](lean/lake-manifest.json). From a fresh checkout of this result folder, use Bash, Python 3 and the Lean toolchain.

~~~sh
bash verify.sh
~~~

The [script](verify.sh) builds the project, checks the 39 distinct axiom lists, compares the complete query output to [axioms.log](lean/axioms.log) and runs Lean's kernel checker on all 265 project modules. Set `REPLAY_JOBS` to a positive integer to run several replays at once. The [local verification record](verification.log) summarizes this release. To build the PDF, run `pdflatex` on [note.tex](note.tex) twice.

## Authorship and citation

The author selected the direction and approved release. OpenAI models assisted with proofs, Lean code, tests and writing. Claude provided an internal AI review of the degree comparison and the model. That review did not rerun the build. The release checks were run separately. No human expert peer review has been obtained.

See [CITATION.cff](CITATION.cff). The repository licenses are [Apache-2.0 for code](../../LICENSE) and [CC BY 4.0 for text and logs](../../LICENSE-TEXT).
