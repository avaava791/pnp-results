---
title: "A linear-time rule for balanced colourings of complementary middle-layer sets"
author: "avaava791 (independent researcher)"
date: "Version 0.1.0, 2 January 2027. Research note, not peer-reviewed"
---

## Abstract

Bárány and Lim proved that the $m$-subsets of a $2m$-set can be coloured red and blue so that complementary sets receive different colours and every point lies in equally many red and blue sets, provided $m\ge 2$ is not a power of two; when $m$ is a power of two they attain the best possible imbalance, $+3$ on $m/2$ points and $-1$ on the rest. Their construction is greedy, and they remark that they could not find a direct colouring. We give a single explicit rule that computes the colour of one given $m$-set from that set alone, in $O(m)$ time and $O(\log m)$ working space, and that works uniformly for all $m\ge 2$, powers of two included. As a by-product, when $m$ is a power of two the rule gives a direct membership test for a regular intersecting family of the maximum size $\binom{2m-1}{m-1}-3$ determined by Ihringer and Kupavskii. The colouring theorem is formally verified in Lean 4 for an equivalent indicator-sum formulation of the rule. We also note that, for $m$ not a power of two, a polynomial-time direct rule already follows from a standard cyclic-orbit argument. The contribution here is therefore the uniform linear-time rule, not the mere existence of some efficient rule.

## 1. Introduction

Write $[2m]=\{1,\dots,2m\}$ and $N=\binom{2m-1}{m-1}=\tfrac12\binom{2m}{m}$. Two $m$-subsets of $[2m]$ are disjoint exactly when they are complementary. Hence a red–blue colouring of the $m$-subsets in which complements get different colours is the same thing as an intersecting family of size $N$ (the red sets). For a point $i$ let $R(i)$ and $B(i)$ be the numbers of red and blue sets containing $i$, and $d_i=R(i)-B(i)$.

**Theorem A (Bárány–Lim [1, Theorem 1.5]).** If $m\ge2$ is not a power of two, there is such a colouring with $d_i=0$ for all $i$. If $m$ is a power of two, there is one with $d_i=3$ for $m/2$ points and $d_i=-1$ for the other $3m/2$ points.

Bárány and Lim observe that the second case is best possible, since for $m$ a power of two $R(i)+B(i)=N$ is odd and $R(i)-B(i)\bmod 4$ does not depend on $i$. Their proof uses a vector-balancing lemma with a greedy step, together with a computer search for small $m$. It ends with the remark [1, §5]: "Our construction for Theorem 1.5 is based on a greedy algorithm and therefore is not explicit. It is conceivable that a direct coloring exists, but we have not been able to find one."

The existence statements are older. For $m$ not a power of two, Ihringer and Kupavskii [3, Theorem 24] attribute to Brace and Daykin [2, Example 1] (1972) a regular intersecting family of $m$-sets on $[2m]$ of size $N$, which is exactly the first half of Theorem A. For $m\ge4$ a power of two, the lower-bound proof of [3, Theorem 25] passes through an intersecting family of size $N$ with exactly the degree pattern of Theorem A, after exchanging colours; it is built by repeated exchanges. Neither source is cited in [1]. We have not been able to consult the original text of [2]. Ihringer and Kupavskii remark that their proof of Theorem 25 makes it easy to reconstruct the proof of Theorem 24, and that the exchange idea was used in [2, Theorem 1]. We do not know whether [2, Example 1] is given by an explicit rule.

**Our contribution.** We give one explicit rule $c$ (Section 2).

**Theorem 1.** For every $m\ge2$, the function $c$ maps each $m$-subset $X\subseteq[2m]$ to $\pm1$ and satisfies $c([2m]\setminus X)=-c(X)$. Its degree differences are, for $i\in[2m]$,
$$
d_i=\begin{cases}0 & m \text{ not a power of two},\\ 3 & m \text{ a power of two and } i\le m/2,\\ -1 & m \text{ a power of two and } i>m/2.\end{cases}
$$

**Proposition 2.** On a word-RAM with read-only input and $O(\log m)$-bit words, $c(X)$ can be computed from the characteristic vector of $X$ in $O(m)$ time and $O(\log m)$ working space. On a Turing machine with a read-only input tape the same algorithm uses $O(m\log m)$ time and $O(\log m)$ space.

**Corollary 3.** Let $m\ge4$ be a power of two and split $[2m]$ into consecutive quarters $H,L_1,L_2,L_3$ of size $m/2$. The family of all $m$-sets $X$ with $c(X)=+1$ and $X\notin\{H\cup L_1,H\cup L_2,H\cup L_3\}$ is a regular intersecting family of size $N-3$. By [3, Theorem 25] this is the maximum size. Membership can be decided within the same bounds as Proposition 2.

**What is and is not new.** We claim as new only the efficient uniform rule, and make no further priority claim. For $m$ not a power of two, a direct rule running in polynomial time can be read off from a standard orbit argument, which we record in Section 5 for comparison. The rule of Section 2 is simpler, runs in linear time, and treats powers of two by the same recursion.

**Verification.** The Lean 4 files accompanying this note (Lean 4.34.1 with its bundled core and Std libraries, no Mathlib) define a function `paint` that writes the rule of Section 2 as a sum of indicator terms, one term per case. They prove, for every $m\ge2$, the statements of Theorem 1 and of Remark 4 below for `paint`, using only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Lean name |
|---|---|
| Theorem 1 (antisymmetry, values, degrees) | `Color15.direct` |
| Theorem 1, degrees recounted by filtering the list of all sets | `Color16.paper` |
| Remark 4 | `Color15.joint_diff` |

The agreement of `paint` with the rule as written in Section 2 is not proved in Lean. It holds term by term: the $r=0$ case is `pack`, the $r=1$ case is `lone`, the $r=2$ and $r\ge3$ cases are `mode 2 options` and `mode 3 ok`, and the correction is the `flat` and `special` term. We also checked it by computer: exhaustively on all $m$-sets for $2\le m\le 8$, and on several thousand random, block-structured and alternating inputs for $9\le m\le 40$ and for $m\in\{63,64,65,96,127,128,129\}$, with no disagreement. Independently of Lean, a direct implementation of Section 2 satisfies Theorem 1 for every $m\le12$. Proposition 2 and Corollary 3 are proved on paper only, and Corollary 3 was checked by computer for $m=4$ and $m=8$.

## 2. The rule

Represent an $m$-set $X\subseteq[2m]$ by its sign word $x\in\{\pm1\}^{2m}$, with $x_i=+1$ iff $i\in X$. A word is *balanced* if its entries sum to $0$. Group positions into consecutive pairs $(1,2),(3,4),\dots$. A pair is *mixed* if its two signs differ and *equal* otherwise. Let $u$ be the word of **first** signs of the mixed pairs, and $z$ the word of common signs of the equal pairs, both in order. Put $r=|u|$. The sum of $x$ is twice the sum of $z$, so $x$ is balanced if and only if $z$ is. The number of $+1$ entries of $x$ is $r$ plus twice the number of $(+,+)$ pairs, so $r\equiv m\pmod 2$ for balanced $x$ of length $2m$.

Let $\delta(k)=1$ if $k\ge2$ is a power of two and $\delta(k)=0$ otherwise.

**Auxiliary sign.** For a nonempty balanced word $x$ of even length $k$ define $h(x)$ by $h(x)=+1$ if $k=2$, and for $k\ge4$
$$
h(x)=\begin{cases} h(z) & r=0,\\ u_1z_1 & r=1,\\ u_1u_2 & r\ge2.\end{cases}
$$

**Colour.** For a balanced word $x$ of length $2m\ge4$ set $c(x)=x_1$ if $m=2$. For $m\ge3$ first put
$$
c_0(x)=\begin{cases} c(z) & r=0,\\ u_1\,h(z) & r=1,\\ u_1u_2z_1 & r=2,\\ u_1u_2u_3 & r\ge3.\end{cases}
$$
Then let $c(x)=-c_0(x)$ if all three of the following hold, and $c(x)=c_0(x)$ otherwise:

1. $\delta(m-1)=1$;
2. all $m$ pairs are mixed;
3. all entries of $u$ are equal.

Colour $X$ red iff $c(x)=+1$.

*Well-definedness.* If $r=0$ then $z$ is balanced of length $m$, so $m$ is even, and $m\ge4$ because $m\ge3$. If $r=1$ then $m$ is odd and $z$ is balanced of length $m-1\ge2$. If $r=2$ then $m$ is even, so $m\ge4$ and $z$ is nonempty. In $h$, the same parity argument gives $r\equiv k/2\pmod2$. So the case $r=1$ forces $k/2$ odd; for $k\ge6$ the word $z$ then has even length $k/2-1\ge2$, and for $k=4$ the case $r=1$ does not occur. The correction affects exactly the two complementary alternating words $(+,-,+,-,\dots)$ and $(-,+,-,+,\dots)$.

*Odd $m$.* For odd $m$ the case $r=0$ cannot occur, so the rule reads: take the product of the first three mixed-pair orientations if $r\ge3$, or $u_1h(z)$ if $r=1$, and reverse the two alternating words when $m-1$ is a power of two.

*Examples.* Take $m=5$ and $X=\{1,3,5,7,10\}$. Then $x=(+,-,+,-,+,-,+,-,-,+)$, all five pairs are mixed, and $u=(+,+,+,+,-)$. So $c_0=u_1u_2u_3=+1$. The correction does not apply, since $m-1=4$ is a power of two but $u$ is not constant. So $X$ is red. Take $m=6$ and $X=\{1,2,5,6,9,10\}$. Every pair is equal, and $z=(+,-,+,-,+,-)$ is the alternating word for $m=3$. There $c_0(z)=+1$ and the correction applies, because $m-1=2$. So $c(z)=-1$ and $X$ is blue.

## 3. Proof of Theorem 1

**Lemma 4.** $h(-x)=h(x)$, and for every even $k\ge2$ the sum of $h$ over all balanced words of length $k$ equals $2\delta(k)$.

*Proof.* Complementation keeps the set of mixed pairs and negates $u$ and $z$. Each case of $h$ is an even product or a recursive call, so $h$ is invariant. For the sum, at $k=2$ the two balanced words give $2$. Let $k\ge4$. Reversing the first mixed pair keeps the word balanced, keeps the set of mixed pairs, $z$ and $u_2,u_3,\dots$, and negates $u_1$. Both cases $r=1$ and $r\ge2$ of $h$ are linear in $u_1$, so the words with $r\ge1$ cancel in pairs. What remains is $r=0$, where $x\mapsto z$ is a bijection onto the balanced words of length $k/2$. Their sum is $2\delta(k/2)$ by induction if $k/2$ is even, and $0$ if $k/2$ is odd; in both cases it equals $2\delta(k)$. $\square$

**Antisymmetry.** $c(-x)=-c(x)$. The terms $u_1u_2z_1$ and $u_1u_2u_3$ are odd products, $u_1h(z)$ is odd by Lemma 4, $c(z)$ is odd by induction, the base value $x_1$ is odd, and the correction reverses both of two complementary words or neither.

**Degrees.** Write $d_i^{(m)}$ for $d_i$ at size $m$. Let $m\ge3$ and fix $i$. Then $d^{(m)}_i=\sum c(x)$ over balanced $x$ of length $2m$ with $x_i=+1$. First sum $c_0$. Fix the set of mixed pairs and the word $z$. Balance depends only on $z$, so the orientations of the mixed pairs are free and independent, except that $x_i=+1$ fixes the orientation of the pair containing $i$ when that pair is mixed. When the pair of $i$ is equal, $x_i=+1$ is a condition on $z$.

* $r\ge3$: at least two of $u_1,u_2,u_3$ are free, so summing over one of them cancels the term.
* $r=2$: at least one of $u_1,u_2$ is free, so the term $u_1u_2z_1$ cancels.
* $r=1$: if the pair of $i$ is equal, $u_1$ is free and the term cancels. If the pair of $i$ is the mixed pair, then $u_1=\sigma_i$, where $\sigma_i=+1$ if $i$ is the first position of its pair and $\sigma_i=-1$ if it is the second. Summing over the balanced $z$ of length $m-1$ gives $\sigma_i\sum_z h(z)=2\sigma_i\,\delta(m-1)$ by Lemma 4.
* $r=0$: here $m\ge4$ is even, all pairs are equal, and $z$ is balanced of length $m$ with $z_{\lceil i/2\rceil}=+1$. This case contributes $d^{(m/2)}_{\lceil i/2\rceil}$. It is empty when $m$ is odd.

Now the correction. Suppose $\delta(m-1)=1$. As $m\ge3$, both alternating words fall in the case $r\ge3$, with preliminary values $u_1u_2u_3=+1$ for $(+,-,\dots)$ and $-1$ for $(-,+,\dots)$. Exactly one of them has $x_i=+1$, and its preliminary value is $\sigma_i$. Reversing it changes the sum by $-2\sigma_i$, which cancels the $r=1$ contribution. Hence, for $m\ge3$,
$$
d_i^{(m)}=\begin{cases}0 & m\text{ odd},\\ d^{(m/2)}_{\lceil i/2\rceil} & m\text{ even}.\end{cases}
$$
For $m=2$, $c(x)=x_1$ colours red exactly the three $2$-sets containing $1$, giving $(d^{(2)}_1,\dots,d^{(2)}_4)=(3,-1,-1,-1)$. If $m$ is not a power of two, repeated halving reaches an odd size $m'\ge3$, where the value is $0$. If $m=2^a$, iterating and using $\lceil\lceil i/2\rceil/2\rceil=\lceil i/4\rceil$ gives $d^{(m)}_i=d^{(2)}_{\lceil i/(m/2)\rceil}$, which is $3$ for $i\le m/2$ and $-1$ otherwise. $\square$

**Remark 4 (pairs).** For distinct $i,j$, let $d_{ij}$ be the red-minus-blue count over $m$-sets containing both $i$ and $j$. Then $2d_{ij}=d_i+d_j$ for *every* complement-antisymmetric colouring. Indeed $4\cdot\mathbf 1[x_i=x_j=+1]=(1+x_i)(1+x_j)$. Summing $c(x)$ times this over balanced $x$, the terms $\sum c(x)$ and $\sum c(x)x_ix_j$ vanish by antisymmetry, and $\sum c(x)x_i=2d_i$. So any colouring as in Theorem A with $d\equiv0$ has red and blue classes that are both $2$-designs. This is a general fact, probably folklore, and not a special feature of $c$.

## 4. Proofs of Proposition 2 and Corollary 3

*Proof of Proposition 2.* The recursion is a tail recursion with at most one side step. In $c$, the case $r=0$ returns $c(z)$; the case $r=1$ makes one call $h(z)$ and multiplies by $u_1$; the other cases end at once. In $h$, the case $r=0$ returns $h(z)$, and the other cases end at once. So one evaluation visits a chain of levels, changes from $c$ to $h$ at most once, and deletes at most one mixed pair. It needs only $O(1)$ sign accumulators and $O(1)$ indices.

The words visited before the side step are dyadic compressions of $x$. The level-$j$ word $w^{(j)}$ has length $2m/2^j$ and entries $w^{(j)}_k=x_{(k-1)2^j+1}$. It is reached exactly when $x$ is constant on every dyadic block of length $2^j$. At the active level $j$ (the first level with a mixed pair, or the base level of length $4$) the algorithm reads the pairs of $w^{(j)}$ in order. It records the orientations of the first three mixed pairs, the first entry of $z$, the position $p$ of the first mixed pair, and whether every pair is mixed with a constant $u$. This gives the case, and the correction test uses the current size $m_j=m/2^j$. If the case is $r=1$, the word $z$ has entries $z_k=w^{(j)}_{2k-1}$ for $k<p$ and $z_k=w^{(j)}_{2k+1}$ for $k\ge p$. The evaluation of $h(z)$ then runs through dyadic compressions of $z$ in the same way, and each of their entries is one entry of $x$ found by composing these index maps. Each index map costs $O(1)$ arithmetic operations on $O(\log m)$-bit numbers.

For the time bound, level $j$ costs $O(m/2^j)$, and the levels of $h(z)$ cost a geometric series in $m$, so the total on a word-RAM is $O(m)$. On a Turing machine each level needs a pass over the input tape, costing $O(m)$ head movement over $O(\log m)$ levels. We assume the input is a word of length $2m$ with exactly $m$ entries $+1$. This promise can be checked with one counter. $\square$

*Proof of Corollary 3.* A balanced word that is constant on each quarter has two $+$ quarters and two $-$ quarters. Its pairs are equal at every level down to length $4$, where it becomes the corresponding balanced word of length $4$. So $c(H\cup L_j)$ is the first entry of $(+,+,-,-)$, $(+,-,+,-)$ or $(+,-,-,+)$, which is $+1$ for $j=1,2,3$. No correction is applied on the way down, since those words have no mixed pairs before length $4$. Deleting these three red sets lowers the red degree of each point of $H$ by $3$ and of every other point by $1$. By Theorem 1, $R(i)=(N+d_i)/2$ was $(N+3)/2$ on $H$ and $(N-1)/2$ elsewhere, so all red degrees become $(N-3)/2$. The family contains at most one set of each complementary pair, so it is intersecting, and it has $N-3$ members. Membership costs one evaluation of $c$ and three block tests. $\square$

## 5. Comparison: an orbit-based rule for $m$ not a power of two

For comparison we record a direct rule that uses only standard ingredients. Let $m\ge3$ not be a power of two, and fix the point $2m$. Each complementary pair contains exactly one set through $2m$. Write it as $B\cup\{2m\}$, with $B$ an $(m-1)$-subset of $\mathbb Z_{2m-1}=\{0,\dots,2m-2\}$ (identifying $[2m-1]$ with $\mathbb Z_{2m-1}$). The translations of $\mathbb Z_{2m-1}$ act on such sets. Translating $B$ by $t$ adds $(m-1)t$ to $\sum B$. Because $\gcd(m-1,2m-1)=1$, this runs over all residues as $t$ does. So the action is free, and each orbit contains exactly one $B_0$ with $\sum B_0\equiv0\pmod{2m-1}$; explicitly $B_0=B+t$ with $t\equiv 2\sum B$, since $(m-1)^{-1}\equiv-2\pmod{2m-1}$. The number of orbits is
$$
\frac{1}{2m-1}\binom{2m-1}{m-1}=\frac1m\binom{2m-2}{m-1}=C_{m-1},
$$
the Catalan number. As $2m-1$ is odd, $C_{m-1}\equiv N\pmod 2$, and $N=\tfrac12\binom{2m}{m}$ is odd exactly when $m$ is a power of two [1, Lemma 4.1]. So $C_{m-1}$ is even here.

Colour $B\cup\{2m\}$ red if the lexicographic rank of $B_0$ among the zero-sum $(m-1)$-subsets is less than $C_{m-1}/2$, and colour its complement red otherwise. The point $2m$ then has red degree $N/2$. The red family is invariant under the translations, which act transitively on the other $2m-1$ points, so those points share one red degree $e$. Counting incidences, $N/2+(2m-1)e=Nm$, so $e=N/2$. The rank can be computed by a standard dynamic programme with $O(m^3)$ arithmetic operations on $O(m)$-bit integers. We checked this rule by computer for every such $m\le 11$. Bárány and Lim's appendix also uses cyclic-rotation orbits, for small cases.

So for $m$ not a power of two, an efficient direct colouring is not in itself hard to obtain. The orbit rule does not cover the power-of-two case, where the number of orbits is odd.

## Acknowledgements and use of AI

The rule of Section 2 and its Lean formalisation were developed with the help of AI systems (OpenAI Codex and Anthropic Claude). These systems also carried out the literature search, the independent re-verification and a referee-style review. The author takes responsibility for the content.

## References

1. I. Bárány and J. Lim, *Balancing games on unbounded sets*, arXiv:2512.03273 (2025).
2. A. Brace and D. E. Daykin, *Sperner-type theorems for finite sets*, in: Combinatorics (D. R. Woodall and D. J. A. Welsh, eds.), Inst. Math. Appl., Southend-on-Sea, 1972, 18–37.
3. F. Ihringer and A. Kupavskii, *Regular intersecting families*, arXiv:1709.10462 (2017, revised 2019).
