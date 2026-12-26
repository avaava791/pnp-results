# Verification guide

This guide says which statements of the [manuscript](paper/odd-thresholds.pdf) have a Lean proof, which Lean theorems carry hypotheses, and how to rerun the checks. Section and theorem numbers refer to the manuscript.

## 1. The Lean model

The project in [`lean/`](lean/) uses only the standard library of Lean 4.34.1. It has no Mathlib or other packages. Binary words, XOR, subspaces and dimensions are defined directly in Lean (`Slice.Word`, `Slice.xorWord`, `Slice.Block.Sub`, `Slice.Block.dimS`). There is no proof that these agree with Mathlib's linear algebra.

A flat of dimension `m` in the product of `n` copies of `F_2^D` is given by `n` affine maps from a common parameter space `Word m`, one per copy, whose joint linear part is injective (`Slice.Sharp.ExistsDim`). Equations may couple all copies. The output condition is "all second differences of the XOR vanish" (affine output), or in addition "the XOR is constant" (`fixed = true`). The definitions to read are:

| Lean name | Meaning |
|---|---|
| `Slice.Cost.cost f fixed n` | `n*D` minus the largest such dimension, that is, $a_f(n)$ (`fixed = false`) or $C_f(n)$ (`fixed = true`). `Slice.Cost.minimum` proves that it is the least feasible codimension. |
| `Slice.Sharp.Equality f fixed n` | $2R_f(n)=n\,a_f(2)$. `Slice.Cost.equality_iff` proves this reading. |
| `Slice.Cost.First f fixed n` | $n$ is the least positive odd multiplicity with equality, that is, $n=L_R(f)$. |
| `Slice.Cost.Maximum D fixed M` | $M$ bounds every finite $L_R(f)$ for $f$ on $D$ bits and is attained, that is, $M=M_R(D)$. |

## 2. What each Lean theorem proves, and under which hypotheses

| Manuscript statement | Lean theorem | Hypotheses in the Lean statement |
|---|---|---|
| Lemma 2.1, lower bound $n\alpha_f\le 2R_f(n)$ | `Slice.Cost.lower` | None |
| Proposition 2.5 and the upper bound of Theorem A: $\log_2 M_R(d)<\lfloor(d+1)^2/8\rfloor+3$ | `Slice.Cost.maximum_upper`, `Slice.Cost.first_upper` | **None.** The proof goes through the pairing argument (Lemma 2.2), the transport of decompositions and the count of affine sections (`Slice.Frame`, `Slice.Types`, `Slice.Factor`, `Slice.Coset`, `Slice.PartChart`, `Slice.UpperIntrinsic`, `Slice.FlatCodes`). The final numerical step is `Slice.Multiplicity.width_ceiling`. |
| Corollary 2.6 (one test at $J_d$) | `Slice.WidthTest.finite_iff` | None |
| Parity criterion, rank form (Proposition 2.4, §5.1) | `Slice.Extremal.finite_iff` | None. The polynomial-space algorithm of §5 is not formalized. The matrix on the right-hand side is built from a catalogue chosen in Lean by `Classical.choice` (`Slice.Extremal.dataOf`: any catalogue satisfying `Slice.Bounds.Local`), not written out explicitly. The equivalence is proved for every such catalogue (`Slice.Bounds.finite`), so it also holds for the matrix of §5.1. |
| Lemma 3.1 (rectangles) | `Slice.Rectangle.maximal_rectangle` | None. It is a standalone file with its own word type. Its connection to the Boolean construction is a paper argument. |
| Carry tags of §3 | `Slice.Carry.edge_iff` | None. Standalone, on natural numbers. |
| Lower bound of Theorem A: $D^2/36\le\log_2 M+D(21+7\log_2(D+2))$ for $D\ge\max(65536,12m_0)$ | `Slice.Cost.growth` | **Assumes `Slice.CounterFamily.Geometry m₀`**: for every $m\ge m_0$ there exist a function on $6\cdot\mathrm{width}(m)$ bits, endpoint tables and an edge chart such that the whole input passes the exterior test (`Charts.Whole`), and every restriction of dimension at least $3q$ is exterior, lies at one tag or meets two tags with the properties used in the proof of Lemma 4.2 (`Charts.Core`), and every legal edge has a chart (`EdgeAtlas`). This is the geometric core of §4. It is not proved in Lean for any concrete function. |
| Same, with the union bound | `Slice.FailureRows.growth` | **Assumes `Construction m` for every $m\ge m_0$**: a family of candidate tables, a short description of each failure with $2^{h-3}$ independently variable parity constraints, an edge chart for every candidate, and the local tests for every candidate avoiding all failures. Lean derives `Geometry` from this by the union bound (`Slice.UnionBound.avoid`, `Slice.FailureRows.instantiate`). The concrete failure descriptions of Lemma 4.1 are not formalized. |
| Lemma 4.2, score bound from the local cases | `Slice.Charts.single_core` | Takes `Whole` and `Core` as hypotheses (see above) and derives the classification of maximum-score flats. |
| Odd balanced edge list exists iff the goal is reached (§7.1) | `Slice.MachineColour.odd_iff` | $T(g)=g$ only |
| Lemma 7.1, shortest odd balanced list has length $2\max(N,1)+1$ | `Slice.Distance.exact_minimum` | $T(g)=g$ only |
| Proposition 6.2 and Lemma 7.1 for the selector circuit of §6 | `Slice.Packed.transfer`, `Slice.Packed.threshold`, `Slice.Packed.finite_iff`, `Slice.Packed.cutoff`, `Slice.Packed.recover` | **Assume `Slice.Packed.Inner`**: every seed accepted by the verifier gives tables satisfying `Whole` and `Core` with **one labelling shared by all accepted seeds**, and some accepted seed has an edge chart for every legal edge. The shared labelling stands in for Lemma 6.1 (label separation across seeds), which is a paper argument. Also assumed: a field of characteristic two with an additive coordinate basis, and $p\ge 6q+3$. |
| Same, from a verifier design | `Slice.FailureRows.transfer`, `Slice.FailureRows.threshold` | **Assume `Slice.FailureRows.Design`**, which replaces the existence of a good seed by short failure descriptions with many independent constraints. The concrete design is not formalized. |
| Example 4.4, padding by $y_1z_1+y_2z_2$ | `Slice.Padding.strip`, `Slice.Padding.same_indicator`, `Slice.Padding.parameters` | None. `parameters` checks the integers of the 1,024-bit example. |
| `Slice.Transfer.finite_iff`, `Slice.Transfer.exact_threshold` | Interface form of the transfer | Assume `Slice.Transfer.Interface`, the two directions "odd equality gives a balanced edge list" and conversely. `Packed.transfer` proves this interface for the selector circuit under `Packed.Inner`. |

Not formalized at all: the existence of successful tables (Lemma 4.1) and of a good seed for the concrete polynomial family, Lemma 6.1, the four tests for concrete tables, the coordinates of the field tower, the polynomial-space algorithm and Lemma 5.1, the deterministic polynomial-time reduction from a space-bounded machine, the uniform circuit size, and all complexity-class conclusions of Theorem B. The Lean counter uses the orientation of §7.1 with threshold $2^{m^2+1}-1$. The manuscript's cycle in §3 gives $2^{m^2+1}+1$. The leading term is the same.

Every theorem listed in [`lean/EXPECTED_THEOREMS.txt`](lean/EXPECTED_THEOREMS.txt) (799 names) depends only on `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `extern` in the project. A hypothesis that is a `Prop` argument of a theorem is not an axiom, so the axiom report does not show the assumptions in the table above. Read the statements.

## 3. Overlap with the earlier result

Several modules (`Balance`, `Cycle`, `Deletion`, `Isolation`, `Rigid`, `Tags`) also appear in the Lean project of [xor-parity-certificates](../xor-parity-certificates/). They are included here only because the new theorems import them. Some of them have been edited since that release. The earlier result's own claims are not restated here.

## 4. Commands

From `lean/`, with the toolchain in [`lean-toolchain`](lean/lean-toolchain):

```sh
lake build
lake env lean AxiomsSlice.lean
```

A clean build has 83 jobs and took under a minute on a 4-core machine. The output of the second command is in [`lean/axioms.log`](lean/axioms.log).

The small finite checks need Python 3.10+ and NumPy:

```sh
python3 -I checks/enumerate_small.py | diff - checks/enumeration.txt
```

They cover all 65,536 four-bit functions for one copy, and 3,413 small transition maps for the edge-list minimum of §7.1. They do not enumerate joint flats over many copies.

The manuscript builds from [`paper/`](paper/) with `pdflatex main.tex`, run three times. It needs a TeX Live installation with Latin Modern, AMS packages, geometry, microtype, booktabs, TikZ and hyperref.
