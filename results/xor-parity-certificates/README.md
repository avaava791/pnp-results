# Equality in parity certificates for XORs of Boolean functions

**avaava791 · v0.1.0 · 26 December 2026 · Not peer-reviewed**  
[Manuscript](SPECTRA.md) · [日本語概要](README_ja.md) · [Verification guide](VERIFICATION.md) · [Citation](CITATION.cff)

## Abstract

How many parity equations on independent copies of a Boolean function suffice to make their XOR constant? The equations may mix any of the copies. With affine output allowed, let $\alpha$ be the minimum for two copies. Both output conventions require at least $n\alpha/2$ equations for $n$ copies. We characterize the sets of multiplicities attaining this bound, jointly for both conventions and for lists of different functions.

The distinction is already visible at three copies. A [44-bit construction](THREE.md) requires at least 23 equations for one copy but only 66 for three. A larger family first attains equality at an odd multiplicity as late as $2^{d/16}-1$ for input width $d$. The quantity being delayed is **zero additive excess**. The average cost per copy always converges to $\alpha/2$ with error $O_f(1/n)$.

## Claims and their status

| Claim | Status | Where |
|---|---|---|
| Joint classification of affine and constant equality sets for arbitrary lists | Paper proof, Theorem A | [§§1–6](SPECTRA.md) |
| Quantitative realization, odd thresholds and polynomial-size nonuniform circuits for the cycle family | Paper proof, Theorem B and consequences | [§§3–7](SPECTRA.md) |
| Matching of blocks under the stated projection, width and deficit hypotheses | Lean-checked in a linear parametrization | [Isolation.lean](lean/Slice/Isolation.lean) and [guide](VERIFICATION.md) |
| Finite first odd equality is bounded by the number of eligible projections, and a finite threshold greater than one requires at least 16 bits | Separate paper proof, Theorem C. Only the deletion and some counting steps are formalized | [Upper bound](UPPER.md) and [small widths](SMALL.md) |
| Both first odd equalities can be three on 44 bits | Paper existence proof with an explicit three-copy flat | [Three copies](THREE.md) |
| Small cases, numerical bounds and a control example for cross-block cancellation | Computer checks | [Scripts and logs](checks/) |
| One-copy terminology, the even diagonal, previous results on normality and vector recovery | Cited work | [Motivation and §8](SPECTRA.md) |
| Sharp growth of the largest finite odd threshold, minimum width for the example at three, efficient coefficient selection | Open in this work | [§8](SPECTRA.md) and [Theorem C, §7](UPPER.md) |

## Definitions

The output is a **single XOR bit**. A certificate specifies a nonempty affine flat anywhere in the product space. Its cost is the codimension, or equivalently the minimum number of independent parity equations defining it. For a Boolean function $g$ on $D$ bits the constant cost is $D-\nu(g)$, where $\nu$ is its largest constant-flat dimension. The affine cost uses the largest affine-output dimension instead. Neither minimum fixes an input in advance. The [Lean model](VERIFICATION.md) defines binary words, maps, dimension and differences directly in Lean's standard library.

## What is not claimed

The classification concerns equality sets, leaving the exact costs away from equality undetermined in general. The existence proofs do not provide extracted truth tables or algebraic normal forms for the examples. The main theorems have no end-to-end formal verification. These results do not separate complexity classes.

## Prior work and novelty check

The [motivation and §8](SPECTRA.md) compare the parity kill number and diagonal construction of O'Donnell et al., normality and weak normality, direct sums of bent functions, and the vector-output problem of Besselman et al. The proposed contribution for review is the joint realization of both equality sets under arbitrary affine constraints, with quantitative bounds.

On 26 December 2026 the search covered arXiv, conference proceedings, author-hosted manuscripts and bibliographic records. Search terms included “parity kill number”, “XOR composition”, “parity certificate complexity”, “direct sums for parity decision trees”, “normality of direct sums”, “normal extensions of bent functions”, “weakly k-normal” and “odd girth”. Checks for GitHub, X and Google Scholar used publicly indexed web results with site filters. Their coverage is limited. This search does not establish priority.

## Reproduce the checks

From this folder, with Python 3.10 or later and Lean 4.34.1 with Lake available, run

```sh
python3 verify.py
```

The [toolchain](lean/lean-toolchain) is pinned. The [manifest](lean/lake-manifest.json) has no external packages. [Verification details](VERIFICATION.md) include the commands for a clean build and the scope of the 93 theorem reports.

## Use of AI

The author chose the research direction and approved public release. OpenAI models assisted with the derivations, formalization, adversarial checks, code and writing. The revision also considered an AI-assisted referee memo. There has been no independent human peer review.

## How to cite

See [CITATION.cff](CITATION.cff). The repository licenses are [Apache-2.0 for code](../../LICENSE) and [CC BY 4.0 for text and logs](../../LICENSE-TEXT).
