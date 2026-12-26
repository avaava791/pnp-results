# Few NOT gates for monotone compositions of local functions with overlapping supports

avaava791 · v0.1.1 · 26 December 2026 · Not peer-reviewed · Paper proof, not formalized

Logarithms are base 2. `|x|` is the Hamming weight of `x`, `Thr_{≥t}(y) = [|y| ≥ t]`.

## 1. Model and setting

Circuits have fan-in-2 AND and OR gates, 1-input NOT gates and constants; size counts all gates,
including NOT gates. A circuit is monotone if it has no NOT gates. For a monotone function `f`,
a *band function* of `f` on the window `[a, b]` of weights is

  `F_{[a,b]}(x) = 0` if `|x| < a`, `f(x)` if `a ≤ |x| ≤ b`, `1` if `|x| > b`.

It is monotone.

**Definition (m-local family).** For each `N`, let

  `f_N(x) = Φ(h_1(x|_{Z_1}), …, h_K(x|_{Z_K}))`,

where `Z_v ⊆ [N]` with `|Z_v| ≤ m` (**the supports may overlap arbitrarily**), `K ≤ N^a`, each
`h_v` is monotone and has a general circuit of size at most `N^a`, and `Φ` is computed by a
monotone circuit of size at most `N^a`. Here `x|_Z` is the restriction of `x` to `Z` and
`Z̄ = [N] ∖ Z`. Then `f_N` is monotone.

The disjoint case (`Z_v` pairwise disjoint) is the setting of the companion result
`results/t3poly-block-negations/`, which is checked in Lean.

## 2. Tools used (cited, not reproved)

- **(K) Band circuits** (Kardeş [K], Lemma 5.1). If a monotone `h` on `n` variables has a circuit
  of size `s`, then for `0 ≤ a ≤ b ≤ n` the band function `F_{[a,b]}` of `h` has a monotone circuit
  of size `n^{d+O(1)}(s+1)`, where `d = b − a + 1` is the number of layers and `O(1)` is an
  absolute constant. (From the proof: at most `2n^d` recursion nodes, each of size
  `O(s + n²)`.)
- **(T) Thresholds.** All of `Thr_{≥t}(y)`, `0 ≤ t ≤ n`, for an `n`-bit `y` are computed together
  by one monotone sorting network, of size `O(n log² n)` (Batcher) or `O(n log n)` (AKS).
- **(I) Inverter** (Markov; Fischer [F]; Beals–Nishino–Tanaka [BNT]). The negations of `M` input
  bits can be computed with `⌈log(M+1)⌉` NOT gates in size polynomial in `M` (`O(M log M)` in
  [BNT]; an elementary `O(M log² M)` construction from Batcher networks also works).
- **(H) Band chain** (the skeleton of [K], Theorem 5.2). Split `[0, N]` into consecutive windows
  `[a_j, a_{j+1})`, `j = 1, …, K'`, with `a_1 = 0`, `a_{K'+1} = N + 1`. If `F_j` is a band function
  of `f` on window `j`, then

  `f = ⋁_{j < K'} (F_j ∧ ¬Thr_{≥a_{j+1}}) ∨ F_{K'}`.

  Indeed, if `|x|` lies in window `j₀`, the terms `j < j₀` vanish because `Thr_{≥a_{j+1}}(x) = 1`,
  the terms `j > j₀` vanish because `F_j(x) = 0`, and the remaining term equals `f(x)`. Only the
  `K' − 1` thresholds `Thr_{≥a_{j+1}}`, `j < K'`, are negated, so by (I) the formula is a circuit
  with `⌈log K'⌉` NOT gates and size `Σ_j size(F_j) + O(K' + N log² N) + poly(K')`.

## 3. Lemma L0 (window composition)

Fix a window `[a', a'+D]` (`D ≥ 0`). For each `v` and each integer `b`, let `B^v_b` be the band
function of `h_v` (on its `|Z_v|` variables) on the window `[b, b+D]`: `0` for weight `< b`, `h_v`
on `[b, b+D]`, `1` for weight `> b+D`. Define

  `G_v(x) = ⋁_{s=0}^{N−|Z_v|} ( Thr_{≥s}(x|_{Z̄_v}) ∧ B^v_{a'−s}(x|_{Z_v}) )`.

**Lemma L0.**

1. `G_v` is monotone.
2. If `a' ≤ |x| ≤ a'+D`, then `G_v(x) = h_v(x|_{Z_v})`.
3. `F = (Φ(G_1, …, G_K) ∧ Thr_{≥a'}) ∨ Thr_{≥a'+D+1}` is a band function of `f_N` on
   `[a', a'+D]`, and it is monotone.

*Proof.* (1) Each term is an AND of monotone functions. (2) Put `s₀ = |x|_{Z̄_v}|`, so
`|x|_{Z_v}| = |x| − s₀ ∈ [a' − s₀, a' − s₀ + D]`.

- For `s > s₀` the threshold `Thr_{≥s}(x|_{Z̄_v})` is `0`.
- For `s = s₀` the threshold is `1` and `|x|_{Z_v}|` lies in the window `[a'−s₀, a'−s₀+D]`,
  so the term equals `h_v(x|_{Z_v})`.
- For `s < s₀` the upper end of the window `[a'−s, a'−s+D]` satisfies
  `a'−s+D > a'−s₀+D ≥ |x|_{Z_v}|`, so the "above the window" case does not occur and the term is
  `0` or `h_v(x|_{Z_v})`.

Hence the OR is exactly `h_v(x|_{Z_v})`. (3) Inside the window, (2) gives
`Φ(G_1, …, G_K) = Φ(h_1, …, h_K) = f_N`; below the window `F = 0` and above it `F = 1`. ∎

The identity `|x| = |x|_{Z_v}| + |x|_{Z̄_v}|` holds for every `v` separately, which is why
overlaps between supports play no role.

**Size of F.** Fix `v` and write `n_v = |Z_v|`, so `n_v ≤ m` and `n_v ≤ N`.

- *Thresholds.* All `Thr_{≥s}(x|_{Z̄_v})` come from one sorting network on at most `N` bits:
  `O(N log² N)` gates by (T).
- *Band terms.* Let `b = a' − s`. If `b > n_v`, then `B^v_b ≡ 0` and the term vanishes. If
  `b + D < 0`, then `B^v_b ≡ 1` and the term is `Thr_{≥s}(x|_{Z̄_v})`; since these thresholds
  decrease in `s`, the OR of all such terms is the single threshold with the smallest such `s`.
  The remaining values `b ∈ [−D, n_v]` give at most `n_v + D + 1 ≤ N + D + 1` terms. For each, the band
  `B^v_b` is the band function of `h_v` on `[max(b,0), min(b+D, n_v)]` (a nonempty window of at most
  `D + 1` layers), so by (K) it has a monotone circuit of size at most
  `max(m,2)^{D+O(1)} (N^a + 1)`. (If `n_v = 0`, `h_v` is constant and so is every band.)
- *AND and OR gates* for `G_v`: the OR defining `G_v` has `N − n_v + 1` terms, so at most
  `2(N − n_v + 1) = O(N + 1)` gates.

So `size(G_v) ≤ O(N log² N) + O(N + 1) + (n_v + D + 1) · max(m,2)^{D+O(1)} (N^a + 1)`. Adding `Φ`
(at most `N^a`), the `K ≤ N^a` circuits `G_v`, the outer thresholds `Thr_{≥a'}` and
`Thr_{≥a'+D+1}` on all `N` bits (`O(N log² N)`) and the two combining gates:

  `size(F) ≤ N^a + N^a · [ O(N log² N) + O(N + 1) + (N + D + 1) · max(m,2)^{D+O(1)} (N^a + 1) ] + O(N log² N)`.

## 4. Theorem L

**Theorem L.** Fix `α > 0`. Let `(f_N)` be an `m`-local family with parameters as in §1 and
`2 ≤ m = m(N) ≤ N^α`, and put `D = ⌊α log N / log m⌋`. Then for all sufficiently large `N`
(depending only on `α`), `f_N` has a circuit with at most

  `⌈log ⌈(N+1)/(D+1)⌉⌉ ≤ log N − log log N + log log m − log α + 2`

NOT gates and size at most `N^{2a+α+O(1)} · m^{O(1)}`, where the `O(1)` are absolute constants.
In particular the size is polynomial, `N^{2a+O(α)+O(1)}`, and for `m = N^{o(1)}` it is
`N^{2a+α+O(1)}`.

*Proof.* Since `m ≤ N^α`, `α log N / log m ≥ 1`, so `D ≥ 1`, and `m^D ≤ N^α`. Put `d = D + 1` and
cut `[0, N]` into `K' = ⌈(N+1)/d⌉` consecutive windows of at most `d` layers (each of the form
`[a', a'+D]`, the last one possibly shorter). By Lemma L0 each window has a monotone band function
of size at most

  `N^a + N^a · [O(N log² N) + (2N + 1) · m^{D} · max(m,2)^{O(1)} · 2N^a] + O(N log² N)
   ≤ N^{2a+α+O(1)} · m^{O(1)}`,

using `n_v + D + 1 ≤ N + D + 1 ≤ 2N + 1` (as `D ≤ α log N ≤ N` for large `N`) and `m^D ≤ N^α`.
(Only the width `n_v + D + 1` is counted: when `α > 1`, `m > N` is allowed, so `m + D + 1` need not
be at most `2N + 1`.) The conclusion `N^{2a+α+O(1)} · m^{O(1)}` is unchanged. By (H) and (I), with `K' ≤ N + 1` windows, `f_N` has a
circuit with `⌈log K'⌉` NOT gates and size `N^{2a+α+O(1)} · m^{O(1)}`.

For the count: `D ≤ α log N`, so `d ≤ N` for all sufficiently large `N`. Then

  `K' = ⌈(N+1)/d⌉ ≤ (N+d)/d ≤ 2N/d`,  `⌈log K'⌉ < log K' + 1 ≤ log N − log d + 2`,

and `d = D + 1 > α log N / log m`, i.e. `log d > log α + log log N − log log m`. Together,
`⌈log K'⌉ < log N − log log N + log log m − log α + 2`. ∎

**Corollary (uniform saving).** Let `2 ≤ μ(N) ≤ N`. Every `m`-local family with `m ≤ μ(N)` has
circuits of size `N^{2a+O(1)}` (taking `α = 1`) with at most
`⌈log N⌉ − (log log N − log log μ(N) − 2)` NOT gates, for all sufficiently large `N`. If
`log μ(N) = o(log N)` the saving `log log N − log log μ(N) − 2` tends to infinity; for
`μ = polylog N` it is `log log N − O(log log log N)`.

## 5. Remarks

1. **Exponent.** The polynomial in Theorem L comes from Lemma L0 (`K ≤ N^a` components, each band
   costing `m^{D+O(1)} N^a`). It is not the exponent `a + 3` of the Lean-checked disjoint case,
   and Theorem L is not derived from that Lean theorem. For disjoint supports the Lean result is
   stronger in size (`N^{a+3}` for polylogarithmic `m`) and has the constant `3` in place of
   `2 − log α`; the leading terms agree.
2. **No uniform or effective FPT claim.** By Lemma L0 the cost of one window is at most
   `N^{c₀} m^{D+C}` with constants `c₀` (depending on `a`) and `C`. Fix the family, or a known
   common upper bound `μ(N) ≥ m(N)`, with `μ(N) = N^{o(1)}`. For each fixed `D`,
   `μ(N)^{D+C}/N → 0`, so `φ(D) = max(1, sup_{N≥2} μ(N)^{D+C}/N)` is finite and the window cost is
   at most `φ(D) · N^{c₀+1}`. This is a **non-uniform existence bound**: `φ` depends on the family
   (or on `μ`). The argument gives no `φ` common to all `N^{o(1)}` growth rates, no computable `φ`,
   no uniform construction, and in particular not `φ(D) = 2^{O(D)}`; we claim none of these.
   Theorem L does not use this remark; it uses `m^D ≤ N^α` directly.
3. **Scope.** Theorem L is a sufficient condition: it applies to every function that has *some*
   `m`-local decomposition. It says nothing about functions whose natural components read many
   variables, such as bipartite perfect matching; that observation does not exclude every local
   decomposition of such a function, and we do not claim that none exists. Whether such functions, or all monotone
   functions in P/poly, admit `⌈log N⌉ − ω(1)` NOT gates in polynomial size is **open**; this note
   makes no claim about it.
4. **How far from optimal.** Kardeş's family [K, Theorem 2.3] is block-composed (hence `m`-local)
   with `m = polylog N` and needs at least `log N − (4+ε) log log N` NOT gates in polynomial
   size. So for `m`-local families with polylogarithmic `m`, the best possible saving below
   `log N` is between `(1 − o(1)) log log N` (Theorem L) and `(4 + ε) log log N`.

## 6. Finite checks

`checks/local_window_check.py` builds random instances with `N ≤ 8` (81 of 85 with overlapping
supports), computes `G_v` and `F` by truth tables for every window `a' = 0, …, N` and
`D = 0, 1, 2`, and checks (1)–(3) of Lemma L0: no errors. As a control, replacing the selector
`Thr_{≥s}(x|_{Z̄_v})` by `Thr_{≥s}(x)` breaks (2) and (3). `checks/theorem_l_arithmetic_check.py`
checks the counting inequality of Theorem L on a grid of `(N, m, α)` with exact integer `D` and
`K'`: no violations. These checks do not prove the asymptotic statements.

## References

- [K] G. Kardeş, *Nearly optimal negation bounds for monotone Boolean functions*,
  arXiv:2612.00464 (2026). Lemma 5.1, Theorems 2.3, 5.2.
- [F] M. J. Fischer, *The complexity of negation-limited networks — a brief survey*, LNCS 33 (1975).
- A. A. Markov, *On the inversion complexity of a system of functions*, J. ACM 5 (1958).
- [BNT] R. Beals, T. Nishino, K. Tanaka, *On the complexity of negation-limited Boolean networks*,
  SIAM J. Comput. 27 (1998).
- K. E. Batcher, *Sorting networks and their applications*, AFIPS (1968).
