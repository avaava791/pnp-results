# What the checks establish

**avaava791 · v0.1.0 · 26 December 2026**

The [paper](SPECTRA.md) is the source of the mathematical claims. This guide identifies which parts have a Lean proof and which examples have finite tests.

## Reproduce locally

Use the standard Lean 4.34.1 distribution (including Lake) and Python 3.10 or newer. The recorded run used Python 3.12.16. No Mathlib, third-party Lean package, or third-party Python package is needed. From the result folder run

```sh
(cd lean && lake clean)
python3 verify.py
```

With elan, the [toolchain file](lean/lean-toolchain) selects the version when the working directory is `lean/`. The [driver](verify.py) runs Lake there, checks the declaration inventory and axiom reports, then runs the four scripts in isolated Python processes and compares their output to the checked-in logs. Keep Python assertions enabled. To inspect Lean alone, run

```sh
cd lean
lake build
lake env lean Axioms.lean
```

The recorded [clean build](lean/build.log) completed 12 jobs. [Axioms.lean](lean/Axioms.lean) prints reports for 93 named theorems. The [reports](lean/axioms.log) use only subsets of `propext`, `Classical.choice` and `Quot.sound`. Build times and job order may vary. The driver compares the theorem reports and test outputs, excluding the build transcript. Its declaration scan follows the source layout of this release.

## From a flat to the Lean statement

The project uses a self-contained model. [Cube](lean/Slice/Cube.lean) defines `Word d` inductively as a length-indexed string of bits. [Rank](lean/Slice/Rank.lean) supplies linear maps and subspaces via preservation of zero and binary addition. [Rigid](lean/Slice/Rigid.lean) defines `dimS` by the integer binary logarithm of cardinality and proves that a subspace has exactly $2^{\mathrm{dimS}}$ elements.

For the matching lemma, choose coordinates on the direction space of the affine witness $x+W$. Write its $i$th projection as $x_i+h_i(t)$ with a common parameter $t$ of dimension $D$. Absorb $x_i$ into the input of the local bit. A `Piece` contains this bit, its width, a unit count and the linear map $h_i$. The representation permits simultaneous mixing of all copies. Individual projections may have kernels. There is no assumed pairing.

| Manuscript | Lean expression | Meaning |
|---|---|---|
| $D=\dim W$ | `m` | Number of independent parameters, unrelated to the paper's multiplicity vector |
| Injective joint parametrization | `faithful xs` | The intersection of all projection kernels is zero |
| Affine output | `flatOutput xs` | Every second difference of the sum vanishes at every point |
| Local nonvanishing | `ThirdAt k b` | Either projection dimension is at most $k=h-1$, or each independent triple in that image has a nonzero third difference somewhere in the image |
| Total width $M$ | `unitCount xs * q` | Each width is a positive integral multiple of $q$ |
| Half the deficit | `e` | $M=2(D+e)$, with $e+2k<q$ and $k\ge2$ |

Vanishing of all second differences is equivalent to affineness here. Evaluating at zero shows that removing the constant term makes the bit additive. This dictionary from the paper to the formal model is explained here in prose.

## What is formalized

- [Balance](lean/Slice/Balance.lean) proves `flag_balance`, including nonnegative deficit and the two-sided dimension count under the second-difference hypothesis.
- [Isolation](lean/Slice/Isolation.lean) proves `Slice.Block.near_matching` for even unit count and the hypotheses above. `third_implies_strong` supplies the second-difference test. `no_common_neighbor` uses mixed third differences. `Matching` gives a list of pairs whose flattening is a permutation of the original list. Repeated occurrences count separately. For each pair, `pair_restrictions` proves equality of widths, injectivity of both projections on the subspace fixing the other blocks, dimension at least the width minus $e$, and vanishing mixed second differences of the two-term sum there.
- [Tags](lean/Slice/Tags.lean) checks the cubic tag identity and local consequences of two tags. [Cycle](lean/Slice/Cycle.lean) and [Colors](lean/Slice/Colors.lean) check cycle parity and its contribution to counts under incidence assumptions.
- [Deletion](lean/Slice/Deletion.lean) proves `first_odd_bound` for a list with even counts of each part type, **assuming** reconstruction after deleting duplicate entries. It also checks two arithmetic steps about the number and widths of parts in [Theorem C](UPPER.md).

The Lean project does not construct the random tables, derive their hypotheses for the full construction, prove all reductions in §§2–6, or verify the general upper bound end to end. The geometric argument that supplies the deletion hypotheses and the small-width results are paper proofs.

## Finite checks and a failed strengthening

| Script and log | Coverage |
|---|---|
| [Colors](checks/audit_colors.py) · [log](checks/audit_colors.log) | 860 single-cycle and 5,936 disjoint-pair cases with total multiplicity at most seven, plus small tag and threshold checks |
| [Small widths](checks/audit_small.py) · [log](checks/audit_small.log) | All Boolean tables through four bits for the small-flat test. All 4,096 ordered triples of two-bit functions using all 26,387 affine flats in six bits, including translated and mixed flats |
| [Cross terms](checks/cross_terms.py) · [log](checks/cross_terms.log) | 1,048,576 pairs of a three-bit table and an affine map, all 4,096 triples of two-parameter perturbations, and the quadratic control below |
| [Parameters](checks/parameters.py) · [log](checks/parameters.log) | Integer bounds for §§4 and 7, the 44-bit union bound and Gaussian coefficient estimates through width 128 |

**Why some local hypothesis matters.** Take $g(x,y)=xy$ and four inputs

$$
(x,y),\quad(u,v),\quad(x,y+v),\quad(x+u,v).
$$

Their four values sum to zero identically on this four-dimensional flat. But fixing any other two blocks leaves at most one parameter for the remaining two. Hence the particular witness admits no full two-dimensional pair of the kind obtained at zero deficit in §5. The example refutes the unrestricted inference from half dimension and constant output to a matching for that witness. It falls outside the hypotheses of §5. It leaves open the use of a different witness, as in the minimization in [Theorem C](UPPER.md).

The finite tests do not enumerate the 44-bit or 1,024-bit truth tables. Their purpose is to catch errors in the finite identities, sample cases and parameter arithmetic.
