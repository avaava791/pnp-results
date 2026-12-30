# A Z₂ lift for subword reachability: the lamplighter group in its natural action is in L

avaava791 · v0.1.0 · 30 December 2026 · Research note, not peer-reviewed

## 1. Problem

A word $w=g_1\cdots g_n$ of permutations of a finite set $\Omega$ (given as tables) and two points $s,t$ are given. **Subword reachability** $\mathrm{SR}(w,s,t)$ asks whether some subword maps $s$ to $t$: are there $i_1<\dots<i_m$ with $g_{i_m}\cdots g_{i_1}(s)=t$? Equivalently, a token starts at $s$ and at each letter either waits or applies it. The problem is in NL; result 12 of this repository (`results/involution-subword-reachability/`) classifies it for words of involutions by the noncommutation graph of the letters.

The **layered graph** $H(w)$ has vertices $(i,x)$, $0\le i\le n$, $x\in\Omega$, and edges $(i,x)\to(i+1,x)$ (wait) and $(i,x)\to(i+1,g_{i+1}x)$ (apply). $\mathrm{SR}(w,s,t)$ holds iff $(0,s)\leadsto(n,t)$ in $H(w)$. The **interval version** asks the same question for a factor $g_{i+1}\cdots g_j$, i.e. $(i,x)\leadsto(j,y)$.

## 2. The lift lemma

Let $\pi:\Omega\to\Omega'$ be a surjection whose fibres have size 2, and suppose every letter maps fibres to fibres. Naming the two points of each fibre $0,1$ identifies $\Omega=\Omega'\times\mathbb Z_2$ and every letter has the form

$$g_i(y,b)=(g'_i y,\; b+c_i(y)),\qquad c_i:\Omega'\to\mathbb Z_2 .$$

**Input convention.** The partition $\pi$ and the naming of the two points of each fibre are part of the input (or computable in L from it). We do not claim that a suitable block system can be found from the raw permutation tables.

**Lemma.** $\mathrm{SR}(w,(y_0,b_0),(y_1,b_1))$ can be decided in deterministic logarithmic space with oracle access to the interval version of subword reachability for the base word $w'=g'_1\cdots g'_n$ (all factors, all start and end points). Hence, for any family of inputs whose base interval problem is in L, the lifted problem is in L. The conclusion again covers every factor and every pair of points, because a factor of a lifted word is the lift of a factor of the base word. So the lemma can be iterated along a chain of invariant partitions $\Omega=\Omega_c\to\Omega_{c-1}\to\dots\to\Omega_0$ with 2-point fibres, for constant $c$; space $O(c\log n)$.

*Proof.*

1. $H(w)$ is the $\mathbb Z_2$-voltage lift of $H(w')$ with labels $\lambda(\text{wait})=0$ and $\lambda(\text{apply at }(i,y))=c_{i+1}(y)$. So the question is whether some directed path $P$ from $u=(0,y_0)$ to $v=(n,y_1)$ in $H(w')$ has $\lambda(P)=b_0+b_1$.
2. Call an edge $p\to q$ **useful** if $u\leadsto p$ and $q\leadsto v$. This is two oracle queries. Let $U$ be the set of useful edges. Every directed $u\to v$ path uses only useful edges, and every useful edge lies on one.
3. Let $\Lambda$ be the set of labels of directed $u\to v$ paths, and $\tilde\Lambda$ the set of labels of undirected $u$–$v$ walks in $U$. **If $\Lambda\neq\emptyset$ then $\Lambda=\tilde\Lambda$.** The inclusion $\subseteq$ is clear.
   - If $\Lambda=\{a\}$, put $\varphi(p)=\lambda(\text{any directed }u\to p\text{ path})$ for $p$ on a useful edge. This is well defined: append one fixed directed $p\to v$ path. Every useful edge then satisfies $\varphi(q)=\varphi(p)+\lambda(p\to q)$, so every undirected walk in $U$ has label $\varphi(v)-\varphi(u)=a$.
   - If $|\Lambda|=2$ then $\Lambda=\mathbb Z_2\supseteq\tilde\Lambda$.

   (This is where $\mathbb Z_2$ is used: a nonempty subset of $\mathbb Z_2$ is a point or everything.)
4. $b\in\tilde\Lambda$ iff $(u,0)$ and $(v,b)$ are connected in the double cover of $U$. That is undirected reachability, in L by Reingold. Composing logspace computations gives the claim. ∎

Undirected group-labelled reachability is known to be in L (Ramaswamy–Sarma–Sunil 2017; step 4 is the special case $\mathbb Z_2$). What the lemma adds is step 2: when the *directed* base reachability is in L, one may restrict to useful edges and forget directions.

## 3. Consequences

**Corollary 1 (lamplighter group).** Let $\mathbb Z_2\wr\mathbb Z_k$ act on $\Omega=\mathbb Z_k\times\mathbb Z_2$ in its natural imprimitive action, with the coordinates given: a letter translates the block index by $\delta$ and flips the bit by $c(y)$. Then subword reachability is in L, for every $k=|\Omega|/2$. With the coordinates given, $\delta$ and $c$ are read off the permutation tables. The base interval problem is "is $y_1-y_0$ a subset sum of the translations modulo $k$". Take $\delta_i\in[0,k)$; then it holds iff some subset of the $\delta_i$ of the factor sums to one of the integers $(y_1-y_0\bmod k)+jk$ for $0\le j<n$. These are polynomially many unary subset sum instances, each with numbers bounded by $nk$, and unary subset sum is in L (Kane 2010; Elberfeld–Jakoby–Tantau 2010).

**Corollary 2 (conditional on result 12, Lemma 2.5).** Let the base be an explicit abelian group $A$ of polynomial order acting regularly on itself by translations, with each letter a translation. Then the base interval problem is subset sum in $A$. Over every such $A$ it is in L by result 12's Lemma 2.5, which is a paper proof; for cyclic $A$, Kane's theorem suffices as in Corollary 1. Then constant-height towers of 2-point fibres over such a base are in L, by iterating the lemma along a chain $\Omega\to\Omega_{c-1}\to\dots\to A$ of invariant partitions with 2-point fibres. For instance, if all flips depend only on $y\in A$, the group is $\mathbb Z_2^c\wr A$ on $A\times\mathbb Z_2^c$. More generally the flip of bit $i$ may depend on $(y,b_1,\dots,b_{i-1})$, which gives an iterated extension.

**Corollary 3 (conditional on result 12).** If the L side of result 12 holds (involutions whose noncommutation graph has maximum degree ≤ 1), then $\mathbb Z_2$-lifts of such words are in L. The oracle queries ask about factors of the base word and points in it, and these stay inside result 12's promise: the maximum degree of the noncommutation graph does not increase on passing to a sub-word. Result 12's Theorem 1 is a paper proof, so Corollary 3 is too.

## 4. Limits

- **Regular action of the lamplighter group** ($\Omega=\mathbb Z_k\times\mathbb Z_2^k$ with $k=\Theta(\log|\Omega|)$) and **general 2-groups** have towers of height $\Theta(\log|\Omega|)$. Iterating the lemma gives only $O(\log^2)$ space, as Savitch does. These cases remain open.
- **Odd primes.** The argument fails for $\mathbb Z_3$ labels. Two parallel edges $u\to v$ with labels $0,1$ give directed labels $\{0,1\}$. But the undirected walk $e_1e_0^{-1}e_1$, where a backward edge contributes minus its label, has label $1-0+1=2$. This is checked in Lean (`Lift.Z3.lift_fails_mod3`). Over $\mathbb Z_2$, minus a label equals the label, so the $\mathbb Z_2$ file simply adds labels on backward edges. The example occurs in the subword setting: wait has label 0, and applying a letter at a point it fixes has label 1. Only the argument fails here; the complexity of $\mathbb Z_3$-lifts is open.
- **Two bits at once.** The single-step identity $\Lambda=\tilde\Lambda$ fails for $\mathbb Z_2^2$ labels taken together (brute-force examples in `logs/controls.log`), and likewise for $\mathbb Z_4$. This does not contradict Corollary 2: such lifts are towers of height 2 and are in L by applying the lemma twice.
- Nothing here bears on L versus NL for unrestricted inputs.

## 5. Machine checks

**Lean 4** (`lean/`, Lean 4.34.1, Mathlib `v4.34.1`; standard axioms only). Checked:

- `Lift.directed_iff_useful_undirected`: step 3, for an arbitrary directed graph with $\mathbb Z_2$ labels.
- `Lift.subword_lift_iff`, `Lift.subword_lift_base`: subword reachability of the lifted word (defined with Mathlib's `List.Sublist`) is equivalent to undirected labelled reachability in the useful edges of the base layered graph.
- `Lift.dwalk_layer_iff`, `Lift.steps_base_iff`, `Lift.reach_layer_iff`: walks in the layered graph are exactly runs of factors, and reachability between two layer vertices is subword reachability of the base word on the factor between them. So the oracle questions are interval subword reachability.
- `Lift.lamplighter_base_iff`, `Lift.lamplighter_iff`: for the lamplighter action, the base problem is subset sum modulo $k$, and the whole decision procedure.
- `Lift.Z3.lift_fails_mod3`: the $\mathbb Z_3$ counterexample.

**Not formalized:** the space bounds. That is, membership in L, Reingold's theorem, Kane's algorithm, and the composition of logspace computations. CSLib Frontier proves undirected s–t connectivity in L in its Turing machine model. Unary subset sum is there only in P, and the reduction here has not been written as a machine.

**Brute force** (`checks/lift.py`, Python 3, no dependencies). The lemma's procedure (useful edges, double-cover search, base reachability by brute force) was compared with a direct forward sweep: random lamplighter instances, random $\mathbb Z_2$-extensions of arbitrary bases, and two-level towers. Three runs (seed 1 with 300 trials, seeds 7 and 11 with 3,000 trials each) gave 94,500 queries in total and 0 mismatches (`logs/lift.log`). `checks/controls.py` runs the same rule for $\mathbb Z_2$ (0 failures), $\mathbb Z_3$ (6 failures in 1,989 instances) and $\mathbb Z_2^2$ (3 failures in 1,996).

## References

- O. Reingold. Undirected connectivity in log-space. J. ACM 55(4), 2008.
- D. M. Kane. Unary subset-sum is in logspace. arXiv:1012.1336, 2010.
- M. Elberfeld, A. Jakoby, T. Tantau. Logspace versions of the theorems of Bodlaender and Courcelle. FOCS 2010.
- V. Ramaswamy, J. Sarma, K. S. Sunil. Space complexity of reachability testing in labelled graphs. LATA 2017 (journal version 2019).
- N. Krishnakumar, H. Mittal, J. Sarma. On the reachability problem on monoid-labelled undirected graphs. arXiv:2606.21103, 2026.
- M. Ganardi, D. König, M. Lohrey, G. Zetzsche. Knapsack problems for wreath products. STACS 2018 (arXiv:1709.09598).
- avaava791. Subword reachability for words of involutions (result 12 of this repository), 2026.
