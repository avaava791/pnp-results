# Few NOT gates for monotone compositions of disjoint blocks: construction and proof

avaava791 · v0.1.1 · 26 December 2026 · Not peer-reviewed

This note explains the construction that is formalized in [`lean/`](lean/). The Lean statements
are the authoritative versions; this text is a guide to them. Logarithms are base 2.

## 1. Setting

The circuit model is the one of CSLib Frontier (see the [README](README.md#definitions)): De Morgan
circuits with constants, 1-input NOT and 2-input AND/OR gates; size counts every gate, including
constants and NOT gates; the NOT count counts every NOT gate.

A **block-composed function** on `N` inputs is given by

- `K` blocks; block `v` has length `len v ≤ m` and is placed on the inputs by an injection
  `emb v : Fin (len v) ↪ Fin N`; the images of different blocks are **pairwise disjoint**;
- for each block a general circuit `blk v` (NOT gates allowed) that computes a **monotone**
  function `h_v` of its `len v` inputs;
- an outer **monotone** circuit `outer` with `K` inputs computing `Φ`.

The function is `f(x) = Φ(h_1(x ∘ emb 1), …, h_K(x ∘ emb K))`. It is monotone. No bound on `K` is
assumed (blocks of length 0 are constants).

## 2. Statements

**Theorem 1** (`M4bT3poly.t3poly_polylog`). Fix natural numbers `a, A, k` with `a + 3 ≤ A`. For
all sufficiently large `N` (the threshold depends only on `a, A, k`): if `2 ≤ m ≤ ⌊log N⌋^k`, every
block circuit and the outer circuit have size at most `N^a`, then `f` is computed by a circuit of
size at most `N^A` with at most

  `log N − log log N + log log m + 3`

NOT gates (real logarithms).

**Theorem 2** (`M4bT3poly.t3poly_general`). The same with `a + 5 ≤ A` and only `2 ≤ m` assumed.

**Theorem 3** (`M4bT3poly.core`, non-asymptotic). For every band width `D ≥ 1`, `f` is computed
with at most `⌈log(⌊N/D⌋ + 1)⌉` NOT gates (`Nat.clog 2 (N / D + 1)` in Lean, natural-number
division) and size at most an explicit polynomial `coreBound N F B s S`, where `B` bounds the block
lengths, `F` bounds `(len v + 1)^(D−1)`, `s` bounds the block circuit sizes and `S` is the size of
the outer circuit.

**Lemma 4** (`M4bT3poly.not_bound`). For all `N ≥ 2` and `m ≥ 2`, with
`D = Nat.log (m+1) N + 1`,

  `⌈log(⌊N/D⌋ + 1)⌉ ≤ log N − log log N + log log m + 3`.

Theorems 1 and 2 follow from Theorem 3 with `D = Nat.log (m+1) N + 1` and Lemma 4.

## 3. The construction (Theorem 3)

Fix `D ≥ 1`. For a block `v` of positive length `ℓ = len v` write `w_v` for the Hamming weight of
its inputs and `T_v = ⌊ℓ/D⌋`.

1. **Bands.** Split the weight range `[0, ℓ]` into bands `j = 0, 1, …, T_v`; band `j` covers
   weights `[jD, jD + min(D−1, ℓ−jD)]`. For each band build a circuit with no NOT gates for the
   band function `b_{v,j}`: `0` below the band, `h_v` inside, `1` above. This is CSLib Frontier's
   monotone band construction (`SparseWindow`, a formal version of the recursion in Kardeş's
   Lemma 5.1 [K]); with singleton masks its size is at most
   `(ℓ+1)^(D−1) · (4s + 3W + 5ℓ² + 4ℓ + 25)` for a band of `D` layers, where `s` is the size of
   `blk v` and `W = O(ℓ²)` is an explicit inverter-size term (file `Shim.lean`).
2. **Thresholds.** For `j < T_v` build `t_{v,j+1} = [w_v ≥ (j+1)D]` with no NOT gates.
3. **One inverter.** There are `M = Σ_v T_v` thresholds in total, and `M ≤ ⌊N/D⌋` because the
   blocks are disjoint (`Σ_v len v ≤ N`). Negate all of them at once with CSLib Frontier's inverter
   `markovFischer_inverter M`, which uses exactly `⌈log(M+1)⌉` NOT gates. **These are the only NOT
   gates in the circuit.**
4. **Recombine.** By `bands_cover`,
   `h_v = (⋁_{j < T_v} (b_{v,j} ∧ ¬t_{v,j+1})) ∨ b_{v,T_v}`; build this with AND and OR gates.
5. **Outer circuit.** Substitute constants for blocks of length 0 (two shared constant gates) and
   feed the `h_v` into `outer`, translated to a De Morgan circuit with no NOT gates.

So the NOT count is at most `⌈log(⌊N/D⌋ + 1)⌉`. The Lean bands start at weight 0, so for
`ℓ = D` one threshold is negated; only the bound `Σ_v ⌊len v / D⌋ ≤ ⌊N/D⌋` is needed.

## 4. Counting NOT gates (Lemma 4)

Let `D = Nat.log (m+1) N + 1`, so `(m+1)^(D−1) ≤ N < (m+1)^D`, and let
`c = ⌈log(⌊N/D⌋ + 1)⌉`. Since `D ≤ N`, `⌊N/D⌋ ≥ 1`, so `c ≥ 1` and `2^(c−1) ≤ ⌊N/D⌋`, hence
`2^(c−1) D ≤ N`. (With real division instead of the floor this step fails: `N = 3, m = 2, D = 2`.)
From `N < (m+1)^D` we get `log N < D log(m+1)`. Together, `2^(c−1) log N < N log(m+1)`; taking
logarithms, `c − 1 + log log N < log N + log log(m+1)`. Finally `m + 1 ≤ m^4` for `m ≥ 2` gives
`log log(m+1) ≤ log log m + 2`. Hence `c < log N − log log N + log log m + 3`. This holds for all
`N ≥ 2`, `m ≥ 2`.

## 5. Size

With `D = Nat.log (m+1) N + 1`, `(len v + 1)^(D−1) ≤ (m+1)^(D−1) ≤ N`, so `F = N` in Theorem 3.
The Lean file `Main.lean` bounds `coreBound N N B N^a S ≤ 450 · N² · N^a · (B+1)²` when
`S ≤ N^a`.

- Theorem 1: `B = m ≤ ⌊log N⌋^k`, and `450(B+1)² ≤ N` for large `N` (`Asymptotic.lean`), so the
  size is at most `N^(a+3)`.
- Theorem 2: `B = N` (each `len v ≤ N` by injectivity), and `450(N+1)² ≤ N³` for `N ≥ 1800`, so the
  size is at most `N^(a+5)`.

## 6. Paper readings of the Lean statements (not separately formalized)

The Lean statements contain an explicit bound with the constant 3. The following are ordinary
consequences, stated here on paper:

- if `m` is a constant, the NOT count is `log N − log log N + O(1)`;
- if `m ≤ (log N)^k`, then `log log m ≤ log log log N + log k`, so the NOT count is at most
  `log N − log log N + log log log N + log k + 3`;
- the bound of Theorem 2 is below Fischer's `⌈log(N+1)⌉` only when
  `log log m + 3 < log log N`, i.e. roughly `m < N^(1/8)`; for larger `m` Theorem 2 is true but
  weaker than Fischer's bound. This threshold ignores the rounding term
  `⌈log₂(N+1)⌉ − log₂N` (between 0 and 1), which also enters the exact comparison, so
  `m ≈ N^(1/8)` is only a guide obtained by comparing real logarithms.

**Example (paper consequence).** Kardeş's family in [K, Theorem 2.3] is a recursive majority of
disjoint copies of bipartite perfect matching on `(log n)^(4+O(δ))` bits each. It is block-composed
with polylogarithmic block length, monotone outer circuit of polynomial size and block functions
in P. Theorem 1 therefore gives polynomial-size circuits with
`log n − log log n + O(log log log n)` NOT gates for it, while [K] proves that
`log n − (4+ε) log log n` NOT gates are necessary. We have not formalized this instantiation.

## 7. Relation to Kardeş's Theorem 5.2

Kardeş [K, Theorem 5.2] partitions the Hamming-weight layers of the whole input into blocks of a
fixed width `2^c`, computes a monotone circuit for each band by Lemma 5.1 (size `n^{d+O(1)}(s+1)`
for `d` layers), and negates only the band thresholds with one inverter. The construction above
uses the same skeleton. The difference is that the bands are taken **inside each block**: a block
has at most `m` inputs, so a band of width `D ≈ log N / log m` still costs only `m^{O(D)} = N^{O(1)}`.
The number of negated thresholds then drops from `N/O(1)` to `N/D`, which is where the
`log log N − log log m` saving comes from. The construction is elementary given [K] and the
inverter; we do not claim that the idea is new to experts (see Prior work in the README).

## 8. Where things are in Lean

| File | Content |
|---|---|
| `lean/Statement.lean` | Theorems 1 and 2 written out as propositions; checked against the proofs |
| `lean/M4bT3poly/Main.lean` | `t3poly_polylog`, `t3poly_general`, `main_step`, `coreBound_le` |
| `lean/M4bT3poly/Construction.lean` | `core` (Theorem 3), `coreBound`, `sum_len_le` |
| `lean/M4bT3poly/NotBound.lean` | `not_bound` (Lemma 4) |
| `lean/M4bT3poly/Cover.lean` | `bands_cover` (the recombination identity) |
| `lean/M4bT3poly/Realize.lean` | the predicate `Realizes s k f` and composition rules |
| `lean/M4bT3poly/Shim.lean` | re-exported band and threshold circuits from CSLib Frontier |
| `lean/M4bT3poly/Bounds.lean` | quadratic bounds on the inverter size formula |
| `lean/M4bT3poly/Asymptotic.lean` | a polylogarithm is eventually at most `N` |

## References

- [K] G. Kardeş, *Nearly optimal negation bounds for monotone Boolean functions*,
  arXiv:2612.00464 (2026). Lemma 5.1, Theorems 1.3, 2.3, 5.2.
- M. J. Fischer, *The complexity of negation-limited networks — a brief survey*, LNCS 33 (1975).
- A. A. Markov, *On the inversion complexity of a system of functions*, J. ACM 5 (1958).
- R. Beals, T. Nishino, K. Tanaka, *On the complexity of negation-limited Boolean networks*,
  SIAM J. Comput. 27 (1998).
- CSLib Frontier, https://github.com/cslib-community/cslib-frontier, commit `56275dc9`.
