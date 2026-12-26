# How much can one cheaper Boolean signal save?

**A lower bound on the residual circuit size after one optimal help bit**

avaava791 · v0.1.0 · 26 December 2026 · Not peer-reviewed

## Abstract

A circuit computing a Boolean target $q$ may be given one extra bit $E(x)$, computed from the same input and chosen specifically for $q$, under the sole condition that $E$ itself is strictly cheaper to compute than $q$. Let $D(H)$ be the largest residual cost, over all targets of circuit size exactly $H$, that remains after the best such bit. Taking $E$ constant shows $D(H)\le H$. We prove the matching lower bound
$$
D(H)\ \ge\ H-(972H^3)^{1/4}\qquad\text{for every }H\ge1,
$$
and more precisely $s\,(H-D(H))\le 2H$ whenever $s\ge2$ and $H\ge 12s^4$. Hence $D(H)/H\to1$: in the worst case one strictly cheaper bit saves only a vanishing fraction of the gates. The circuits are unrestricted fan-out circuits over all sixteen binary Boolean operations. The whole argument is formalized in Lean 4 without external libraries.

## 1. Question, motivation and related work

**The quantity.** All sixteen binary Boolean operations cost one gate each. Constants, input wires and fan-out are free. A standalone negation costs one gate. Write $C(q)$ for the minimum number of gates of a circuit computing $q:\{0,1\}^n\to\{0,1\}$. For a one-bit function $E$ on the same input, write $d(q\mid E)$ for the minimum size of a circuit $B$ that reads all of $x$ and one extra input wire, with $B(x,E(x))=q(x)$ for every $x$. The behavior of $B$ on $(x,1-E(x))$ is arbitrary. Define
$$
D(H)=\max_{n,\ q:\,C(q)=H}\ \ \min_{E:\,C(E)<H}\ d(q\mid E),\qquad g(H)=H-D(H).
$$
Thus $g(H)$ is the saving that can be guaranteed for every target of size $H$. The helper need not occur in any optimal circuit for the target.

The outer maximum exists: the values lie in $[0,H]$, and targets of every size exist. For instance the AND of $H+1$ bits has cost exactly $H$, since tracing the output of an $s$-gate circuit backwards reaches at most $s+1$ input wires. The two quantifiers cannot be exchanged. For the AND of $H+1$ bits, the AND of the first $H$ bits costs $H-1$ and leaves a decoder of one gate. So the *best-case* saving, maximized over both $q$ and $E$, is exactly $H-1$ (formalized as `DeltaPlain.saving_cap` and `DeltaPlain.conjunction`).

**Why ask.** A minimum circuit of size $H$ contains many wires of smaller cost, but the rest of the circuit may read many of them, not just one. The question is whether some single cheaper bit, possibly not in any optimal circuit, can always carry a constant fraction of the work. A positive answer, $D(H)\le(1-\varepsilon)H+O(1)$, would say that every function decomposes as $q(x)=B(x,E(x))$ with a cheaper $E$ and a substantially cheaper $B$. Such decompositions through one intermediate signal are studied in logic synthesis (Ashenhurst-type decomposition, resubstitution) for given functions. Here we ask for the worst case over all functions, with exact gate counts. The answer is negative.

**Help bits.** A related line of work asks how much *help bits*, arbitrary functions of the input supplied for free, reduce the cost of computing several instances of a problem. Cai [5] proved an exponential lower bound for constant-depth circuits computing $m$ parities with $m-1$ help bits. Nisan, Rudich and Saks [6] studied the analogous question for decision trees, showing that $k-1$ help bits do not substantially reduce the cost of computing $k$ independent instances. Arvind and Srinivasan [7] studied constant-depth circuits and algebraic branching programs augmented with help functions. Our setting differs in three ways. There is a single target and a single help bit. The help bit is constrained only by having strictly smaller general circuit size than the target. We measure exact gate counts in unrestricted $B_2$ circuits and ask for the worst case over targets of the best possible saving.

**Conditional circuit size.** The quantity $d(q\mid E)$ is an instance of conditional (relative) circuit size. Boyack [1, Ch. 2] defined conditional circuit size over all sixteen binary gates and proved its triangle inequality. A Lean definition of relative circuit complexity is in CSLib [8] (pull request #960) and in complexitylib [9]. We claim no novelty for the definition. Section 6 lists further precedents for individual steps of the proof.

## 2. Theorem

**Theorem.** For positive integers $H$ and integers $s\ge2$,
$$
H\ge12s^4\quad\Longrightarrow\quad s\,g(H)\le2H .
$$
In particular $g(H)^4<972H^3$ for every $H\ge1$, and
$$
\lim_{H\to\infty}D(H)/H=1 .
$$
For each $\varepsilon>0$ and constant $b$, the inequality $D(H)\le(1-\varepsilon)H+b$ fails at every sufficiently large $H$.

Since $D(H)\le H$ is immediate, the content of the theorem is the lower bound $D(H)\ge H-O(H^{3/4})$. The bound $g(H)^4<972H^3$ only becomes nontrivial for $H>972$.

**Idea.** Two inner products sharing one vector force a high encoder cost whenever the decoder misses two selected inputs. This bound is within two gates of the obvious construction. Strict descent in integer cost then gives a function that resists every cheaper signal on many sets of visible inputs at once. Parity substitutions turn this property into a large lower bound on decoder size at every budget.

The function found in Lemma 3 is obtained by a finite search. We make no claim that it is explicit or efficiently constructible.

## 3. A lower bound stable under output flips

All polynomial expressions on bits in this section are over $\mathbb F_2$. Let $x$ consist of $t$ triples $(u_i,v_i,w_i)$. Write $A=\sum_i u_iv_i$ and $B=\sum_i u_iw_i$. For any bits $\alpha,\beta$ and any function $G$ of $x$, consider
$$
R(x,h,k)=(h+A+\alpha)(k+B+\beta)+G(x).
$$

**Lemma 1.** Every circuit for $R$ has at least $4t+1$ gates, even with free negations.

*Proof.* On the four settings of $h,k$, the unique point with a minority value is $(1+A+\alpha,\,1+B+\beta)$. So it determines $(A,B)$, regardless of the output flip $G$. In particular, if two assignments of one triple give different contributions $(u_iv_i,u_iw_i)$ while all other bits agree, the circuit must distinguish them for some choice of $h,k$. After any fixing of one triple, the output still depends on both $h$ and $k$. The case $t=0$ needs one gate.

For the induction, discard unused gates, absorb unary operations into wire polarities, and retain only gates with two essential inputs on different wires. Every such gate is an XOR or an AND up to input and output negations. An AND-type gate has a value of either input that forces its output to be constant (a *controlling value*).

*Removing a triple.* The three inputs of a triple are essential. The possible contributions after fixing one bit of the triple to one are:

| bits still free | fixed bit | possible $(uv,uw)$ |
|---|---|---|
| $v,w$ | $u=1$ | $00,\ 01,\ 10,\ 11$ |
| $u,v$ | $w=1$ | $00,\ 01,\ 11$ |
| $u,w$ | $v=1$ | $00,\ 10,\ 11$ |

Suppose some raw bit of a triple goes directly to an AND-type gate. Call the three raw bits of the triple *internal*, and recursively call a gate internal if both its predecessors are internal. Let $I$ count internal gates and $L$ count *boundary* gates, those with exactly one internal predecessor. Every internal wire is used, and the output is not internal. Counting uses of internal wires gives $2I+L\ge 3+I$. Fixing the whole triple makes every internal gate constant and every boundary gate at most unary, so all $I+L$ gates disappear. If $I+L\ge4$ we are done.

If $I+L=3$, every internal wire is used exactly once. Suppose $I>0$. The first internal gate combines two raw bits of the triple, and since each raw bit is used only once, the circuit sees these two bits only through this gate's single output. Setting the remaining raw bit of the triple to one leaves at least three possible pairs $(uv,uw)$ by the table, which the circuit must distinguish. This is a contradiction. Thus $I=0$ and $L=3$: each raw bit of the triple feeds exactly one gate, these three boundary gates are distinct, and each reads exactly one bit of the triple.

By assumption one of the boundary gates, say $g_1$ reading the raw bit $a$, is AND-type. Let $c$ be the controlling value of its input $a$. We fix the **whole** triple, in this order:

1. set $a:=c$;
2. set the other two bits of the triple to arbitrary values.

Any assignment of the triple keeps the form of $R$ (see the last paragraph), so this choice is allowed. After this restriction, $g_1$ is constant by the choice of $c$, and the other two boundary gates have their triple input fixed, so they are at most unary. Now follow any path from $g_1$ towards the output. If the next gate on the path is one of the two other boundary gates, both of its inputs are now constant: one is the constant gate before it on the path, the other is its fixed triple bit. So it is constant too, and we continue along the path. There are only three boundary gates, and the output is not constant after the restriction because it still depends on $h$ and $k$. Hence the path reaches a gate $g^*$ that is not a boundary gate, and whose predecessor on the path is constant. Then $g^*$ is at most unary. The three boundary gates and $g^*$ are four distinct gates that disappear.

In all cases at least four gates disappear. After fixing a triple, the restricted function has the same form with $t-1$ triples, updated constants $\alpha,\beta$ and an updated flip $G$. Induction gives $4+4(t-1)+1$.

*Remaining case.* Suppose every raw triple bit feeds only XOR-type gates.

**Dimension count.** No nonzero translation of the $3t$ visible bits changes $R$ by a constant. Such a translation would preserve the exceptional point for every $x$, forcing the changes in both $A$ and $B$ to vanish identically. For a translation by $(p_i,q_i,r_i)_i$, the change in $A$ is
$$
\sum_i (p_iv_i+q_iu_i+p_iq_i).
$$
Comparing coefficients gives $p_i=q_i=0$ and, from $B$, also $r_i=0$.

Let $X$ and $Y$ be the numbers of XOR-type and AND-type gates. At each XOR gate record just the sum of the raw triple inputs that it reads directly. A common kernel vector of these $X$ linear forms would preserve every gate, by induction in circuit order. Thus $X\ge3t$. Next treat all AND-type outputs as independent symbols. The $2Y$ wires entering those gates are affine in the symbols and the input bits. A common kernel vector of their visible linear parts would preserve the AND-type outputs in circuit order and change the final answer by a constant. Hence $2Y\ge3t$. For $t\ge1$ this gives $X+Y\ge4t+1$, proving Lemma 1. The second count is a version of the dimension bound in [3]. $\square$

## 4. From the restricted function to an encoder

**Lemma 2.** For $n\ge3$ consider
$$
Q_n(u,v,w)=\Bigl(\sum_{i=1}^n u_iv_i\Bigr)\Bigl(\sum_{i=1}^n u_iw_i\Bigr),\qquad C(Q_n)\le4n-1.
$$
If $Q_n$ is determined by a bit $F$ together with all raw inputs except two different $u$'s, then $C(F)\ge4n-3$. The reconstruction may have arbitrary size.

The upper bound uses $2n$ products, two sums of $n$ terms costing $2(n-1)$ gates, and one final product.

*Proof.* Call the omitted bits $h,k$, their coefficient columns $(a,b)$ and $(c,d)$, and the remaining sums $A,B$. Thus $Q_n=(A+ah+ck)(B+bh+dk)$. On every fixed visible assignment where $Q_n$ is nonconstant in $h,k$, the bit $F$ equals $Q_n$ or its complement on that face.

Fix $a=1$, $d=1$, $b=0$, $c=0$ in that order. Before each step, set all other coefficients to their final values for the purpose of testing dependence. When testing $a$ or $d$, take $A=B=1$, which is possible since $n-2\ge1$. The two faces depend respectively on one and on two hidden variables. When testing $b$ or $c$, take $A=B=0$. The faces are $hk$ and $hk+h$ or $hk+k$. These comparisons survive both choices of output polarity. Each fixed bit is therefore essential, and its restriction eliminates at least one gate. The remaining output still depends on both hidden bits, witnessed by taking the remaining coefficients at their final values. A directly affected gate becomes unary and its polarity can be absorbed. The final function has the form in Lemma 1 with $t=n-2$. The total cost is at least $4+4(n-2)+1=4n-3$. $\square$

## 5. Strict descent with a shrinking hidden set

For a set $V$ of raw coordinates, say that $E$ *determines $f$ on $V$* if equal values of $E$ and equal inputs on $V$ imply equal values of $f$. The decoder may use arbitrary operations on this information. Write $x^a=x\oplus e_a$.

**Two properties.** We will use a function $f$ of cost at most $L$ and a collection of visible sets $V$ for which the following hold.

1. Every bit determining $f$ on $V$ costs at least $L$.
2. For every coordinate $a$ there are three inputs agreeing on $V$ with three distinct ordered pairs $(f(x),f(x^a))$.

The visible assignment may depend on $a$. The second property forces a dependence in the parity substitution of Section 6.

**Lemma 3.** Fix $s\ge2$ and $n=3s^3$. There exist $F$ and a set $S$ of $r\ge3s$ of the $u$ coordinates such that $4n-3\le L=C(F)\le4n-1$, and both properties hold whenever $V$ misses at least $r/s$ coordinates of $S$.

*Proof.* Start with $F=Q_n$ and $S$ the set of all $n$ multipliers. Maintain the invariant that $F$ and the coordinates outside $S$ together determine $Q_n$. If the first property fails for an eligible $V$, replace $F$ by the cheaper bit $E$ and $S$ by $S\setminus V$. The invariant holds by composition. The new set has size at least $|S|/s$. After three replacements at least three hidden coordinates would remain, so Lemma 2 would still apply and give cost at least $4n-3$. But the initial cost is at most $4n-1$, and three strict decreases give at most $4n-4$. Hence at most two replacements occur, leaving $r\ge3s$. All choices can be made by finite search.

At a stopping point, fix $V$ as in the statement and take any coordinate $a$, say in triple $i$. Among the at least three missed multipliers choose $u_j,u_\ell$ outside triple $i$. Assign the corresponding columns $(1,0)$ and $(0,1)$ and set all other triples except $i$ to zero. If $a=u_i$, start triple $i$ at $(0,1,0)$. If $a=v_i$ or $w_i$, start at $(1,0,0)$.

As $u_j,u_\ell$ vary, the values of $Q_n$ before and after the flip are two singleton indicators on the four settings, with distinct exceptional points. Each of the two faces is nonconstant. By the invariant, $F$ on each face equals the indicator or its complement, and the two polarities may differ. The ordered pair still takes three distinct values, and the starting inputs agree on $V$. For example, before choosing polarities, a flip of the first factor gives $(u_ju_\ell,(1+u_j)u_\ell)$, whose values are $00$, $01$ and $10$. $\square$

## 6. Amplification by parity substitution

**Lemma 4.** Let $w_i$ be positive integers. Replace each input of $f$ by the parity of a disjoint group of $w_i$ fresh bits, obtaining $\widetilde f$. Suppose $0<L$, $C(f)\le L$, and the two properties of Section 5 hold for every $V$ of weight $\sum_{i\in V}w_i<T$. Put $L'=L+\sum_i(w_i-1)$ and assume $1\le T\le L'$. Then
$$
C(\widetilde f)=L',\qquad d(\widetilde f\mid E)\ge T\quad\text{for all } E \text{ with } C(E)<L'.
$$

*One split.* Replace coordinate $a$ by $y\oplus z$. A visible set $W$ on the new inputs induces a visible set $V$ on the old ones, which retains $a$ exactly when both children are visible. For this argument choose $y$ to be a hidden child whenever possible. Set $y=x_a$ and all unchanged bits to their original values. At each fixed $z=b$, old inputs agreeing on $V$ now agree on $W$. The new target on the two sections is $f(x)$ and $f(x^a)$ respectively. In particular, if only $z$ is visible, its fixed value supplies no information about $x_a$.

Suppose an encoder $K$ determines the new target on $W$. If $K$ were independent of $z$, its single value on these two sections, together with the old visible data, would determine the ordered pair of answers. Three different pairs with the same visible data contradict this. Thus $z$ is essential for $K$. The restriction $K|_{z=0}$ is nonconstant, since otherwise a constant encoder would determine $f$ on $V$, contrary to the first property and $L>0$.

Restricting $z=0$ removes at least one gate from $K$, because a gate directly reading $z$ becomes at most unary. Absorb any resulting negation into the subsequent operations, or allow a final output flip, which preserves the information carried by an encoder. So the simplified encoder computes the restriction or its complement with at most $C(K)-1$ gates. It still determines $f$ on $V$, so $C(K)\ge L+1$. One XOR suffices for the upper bound on the target. For the second property, lift the three starting inputs through $z=0$. Flipping either child flips the original coordinate, and all other flips are unchanged.

*Iteration and cost.* After all splits, a parent input is visible exactly when its whole group is visible. Fewer than $T$ visible raw coordinates thus give parent weight below $T$. The empty visible set forces $C(\widetilde f)\ge L'$, by taking the target itself as encoder, and the XOR construction gives equality. A decoder of size $d<T$ must use its auxiliary wire, since otherwise it computes $\widetilde f$ unaided too cheaply. Tracing its output gives at most $d+1$ source wires, one of them auxiliary. The other at most $d$ raw inputs contradict the first property for the expanded function. $\square$

## 7. Every integer budget

**Moving down by one gate.** For $H\ge1$, $D(H+1)\le D(H)+1$. In a minimum circuit of cost $H+1$, expose the output of the first gate as an independent new input. The resulting function costs exactly $H$, since a cheaper circuit would shorten the original on restoring that gate. Choose an encoder of cost below $H$ with decoder cost at most $D(H)$. Restoring the gate separately in the encoder and in the decoder raises each of their costs by at most one. The new encoder is still strictly cheaper than the original target. Maximizing over targets proves the claim. Equivalently, $g(H)$ is nondecreasing.

**Finishing the proof.** Take $H\ge12s^4$ and use $n,F,S,r,L$ from Lemma 3. Assign weight $m$ to the $r$ selected coordinates and weight one elsewhere. Choose the smallest positive integer $m$ with $H'=L+(m-1)r\ge H$. Then $H'\le H+r$, since $sL\le4sn=12s^4\le H$. Set $W=mr$ and $T=W-\lfloor W/s\rfloor$. Since $L\ge r$, we have $1\le T\le H'$.

A visible set of weight below $T$ omits selected coordinates of total weight greater than $W/s$, that is, at least $r/s$ of them. Lemma 4 gives $D(H')\ge T$. Using $W\le H-L+2r$ and $s\ge2$,
$$
s\,g(H)\le s\,g(H')\le s(L-r)+W\le sL+H\le2H .
$$
For $g=g(H)>0$, take $s=\lfloor 2H/g\rfloor+1$. Then $2H<sg\le3H$, which forces $H<12s^4$. Thus $Hg^4<12(3H)^4$, which is the fourth-power estimate. For each integer $j\ge1$, taking $s=2j+1$ gives $j\,g(H)<H$ whenever $H\ge12(2j+1)^4$, which proves the limit. $\square$

**Scope.** The proof allows a fresh optimized encoder after every change of the target. It makes no efficiency claim for finding the function of Lemma 3. The theorem, its explicit bound and the lemmas above are formalized in Lean 4 (see the table below). The correct order of $g(H)$ is open. Unpublished notes derive a stronger estimate $g(H)<2\sqrt{3(H+1)}-2$ for $H\ge12$, but that derivation depends on an exact $4n-1$ version of Lemma 2 and on finite computer checks, has not been formalized and has not been independently checked. It is **not** part of the results of this paper.

## 8. Lean correspondence

The Lean files are in [`lean/`](lean/). The model is defined in [`Cone.lean`](lean/Cone.lean). The quantity $D(H)$ is `rate H`, characterized by `LimitRate.minimax`.

| Step | Lean |
|---|---|
| Main statement in terms of circuits only | `DeltaPlain.circuits` |
| $D(H)$ as a max-min over targets and helpers | `LimitRate.minimax` |
| Theorem: $s\,g(H)\le2H$, fourth-power bound, limit, no linear gap | `DeltaLimit.quantitative`, `DeltaResult.fourth`, `DeltaResult.witness`, `DeltaLimit.limit`, `DeltaLimit.no_gap` |
| Lemma 1 (removing a triple, dimension count) | `DeltaErase.erase`, `DeltaReduce.lower` (with `DeltaRank`, `DeltaCoeff`) |
| Lemma 2 | `DeltaCoeff.extract`, `DeltaFloor.lower` |
| Lemma 3 | `DeltaThree.three`, `DeltaDescent.found` |
| Lemma 4 | `LiftStep`, `LiftWeight`, `LiftDecoder`, `LiftRate.weighted`, `DeltaWeight.lift` |
| Section 7 | `LiftRate.backward`, `DeltaLimit.quantitative` |
| Best case is $H-1$ | `DeltaPlain.saving_cap`, `DeltaPlain.conjunction` |

The Lean proof of Lemma 1 is organized slightly differently from the text. When an AND-type gate reads a raw bit of the triple, it first fixes the whole triple to agree with that gate's controlling value, and then shows directly that fewer than four eliminated gates would let at most two observed signals distinguish the four possible contributions.

## References

1. S. W. Boyack. *The Robustness of Combinatorial Measures of Boolean Matrix Complexity.* PhD thesis, MIT, 1985, Chapter 2. <https://people.csail.mit.edu/rivest/student-theses/phd-1985-boyack.pdf>
2. H.-P. Lin, J.-H. R. Jiang and R.-R. Lee. To SAT or not to SAT: Ashenhurst decomposition in a large scale. ICCAD 2008, Propositions 1–2.
3. Ç. Çalık, M. Sönmez Turan and R. Peralta. Boolean functions with multiplicative complexity 3 and 4. *Cryptography and Communications* 12 (2020), Theorems 1–2.
4. A. Kojevnikov and A. S. Kulikov. Circuit complexity and multiplicative complexity of Boolean functions. CiE 2010, Lemmas 2–3.
5. J.-Y. Cai. Lower bounds for constant-depth circuits in the presence of help bits. *Information Processing Letters* 36 (1990), 79–83.
6. N. Nisan, S. Rudich and M. Saks. Products and help bits in decision trees. FOCS 1994; *SIAM Journal on Computing* 28 (1999).
7. V. Arvind and S. Srinivasan. Circuit lower bounds, help functions, and the remote point problem. arXiv:0911.4337 (2009); ICS 2010.
8. CSLib, `Cslib.Computability.Circuit.RelativeComplexity` (relative circuit complexity, pull request #960). <https://github.com/leanprover/cslib>
9. complexitylib, `Complexitylib/Cslib/Circuit/RelativeComplexity.lean`. <https://github.com/SamuelSchlesinger/complexitylib-v1>
