# Equality in parity certificates for XORs of Boolean functions

**avaava791 · 26 December 2026 · v0.1.0**  
Independent research manuscript. Not peer-reviewed. Theorems A and B have paper proofs. The conditional matching lemma in §5 is [formalized in Lean](lean/Slice/Isolation.lean). See the [verification guide](VERIFICATION.md) for the exact boundary.

## Abstract

For a list of Boolean functions, take the XOR of any prescribed number of separate copies of each function. We ask how many parity equations suffice to make the result affine, or constant, somewhere. Both costs have a common additive lower bound determined by the two-copy affine costs. We characterize **all pairs of sets of multiplicity vectors on which equality holds**. They are exactly the additive submonoids satisfying inclusion and two elementary conditions on doubled coordinates. The realization uses colored cycles. Near equality, a dimension count and a third-difference argument force a matching of equal labels, turning arbitrary parity equations into even-degree conditions. We pack the cycle positions into affine spaces indexed by a set containing no affine plane. In particular a function on $d$ bits, with polynomial-size nonuniform circuits as $d$ varies, can first attain exact equality with its two-copy lower bound at an odd multiplicity of $2^{d/16}-1$. The statement for $d=1024$ allows every odd threshold through $2^{64}-1$. This delay concerns **exact equality**. The per-copy costs already approach their limiting value at a rate of $O_f(1/n)$. A [separate supplement](UPPER.md) bounds any finite first odd equality by the number of optimal affine flats of the input function.

## Motivation

In one copy this question is familiar. Write $\nu(g)$ for the maximum dimension of a flat where $g$ is constant, and $\nu_{\rm w}(g)$ for the maximum dimension of one where it is affine. Under the convention that constant functions count as affine, these are the largest $k$ for which the function is $k$-normal and weakly $k$-normal, respectively. Some authors reserve weak normality for a nonconstant affine restriction, as in [Polujan, Mariot and Picek, p. 4](https://ris.utwente.nl/ws/portalfiles/portal/463148039/1-s2.0-S0166218X24003901-main.pdf#page=4). Our affine minimum includes the constant case throughout. In even dimension, normality and weak normality conventionally refer to the half-dimensional test. See [Canteaut, Daum, Dobbertin and Leander](https://doi.org/10.1016/j.dam.2005.03.027). On a domain of dimension $D$, the constant cost $D-\nu(g)$ is also the **parity kill number** $C^\oplus_{\min}(g)$ of [O'Donnell et al.](https://arxiv.org/abs/1312.2143), and the affine cost is $D-\nu_{\rm w}(g)$.

A direct sum in Boolean function theory adds the outputs on independent blocks. Here only that one scalar bit is retained. Recovering the entire tuple, as in [Besselman et al., CCC 2025, Lemma 37](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2025.16), imposes a different requirement. For example, two equal inputs can cancel while both individual answers vary. The question here is which collections of functions allow exact cancellation at the optimal two-copy cost per occurrence.

## 1. Statement and examples

All vector spaces are binary. An affine flat is nonempty and may be translated. For $u$ in its direction space we write $\Delta_u g(x)=g(x+u)+g(x)$. An affine bit is the sum of a linear form and a constant. A parity equation on a vector fixes a binary linear functional to a bit. The cost of a flat is its codimension. For $r\ge1$ Boolean functions $f_i$ on $d_i$ bits, let

$$
F_m(x)=\sum_{i=1}^r\sum_{j=1}^{m_i} f_i(x_{ij}),\qquad m\in\mathbb N^r
$$

where $\mathbb N$ includes zero and the variables of different occurrences are disjoint. Write $a(m)$ and $C(m)$ for the minimum cost of a flat on which $F_m$ is affine and constant, respectively. We allow all parities across all occurrences. There is no prescribed point in the flat. Each multiplicity vector can use its own witness. We have $a(m)\le C(m)\le a(m)+1$ by killing the linear part of an affine output.

For the coordinate vectors $e_i$, define

$$
\alpha_i=a(2e_i),\qquad B(m)=\frac12\sum_i \alpha_i m_i,
\qquad S=\{m:a(m)=B(m)\},\qquad T=\{m:C(m)=B(m)\}.
$$

**Theorem A (classification).** Always $a(m)\ge B(m)$. A pair $(S,T)$ occurs if and only if all the following conditions hold.

1. $S,T$ contain zero and are closed under addition.
2. $T\subseteq S$ and $2e_i\in S$ for each $i$.
3. Whenever some $m\in T$ has $m_i>0$, one has $2e_i\in T$.

One may realize any such pair with all $\alpha_i=d$ for a common even $d$ and all input widths equal to $d$ or all equal to $d+1$. Width $d$ suffices when every $2e_i$ belongs to $T$. If $2e_i\notin T$, the $i$th input width must exceed $\alpha_i$, since the diagonal always gives constant output at cost equal to the input width. The realization can have an arbitrarily large additive gap $a(m)-B(m)$ simultaneously for all $m\notin S$. On $S\setminus T$ the exact costs are always $B(m)$ and $B(m)+1$.

This classifies equality sets, without classifying the costs away from equality or prescribing a minimum input width.

**One function.** The affine equality set contains every even number and a tail of the odd numbers, possibly empty. The constant equality set is either $\{0\}$, or contains every even number and an odd tail contained in the affine one. All choices occur. For example, simultaneous first odd equalities 3 and 5 give affine cost $3d/2$ but constant cost $3d/2+1$ at three copies. At five copies both are $5d/2$.

**Two functions.** Take $S=T$ generated by $(2,0),(0,2),(3,2)$. One copy of the first and two of the second miss equality. Three of the first and two of the second attain it. Both multiplicities have the same coordinate parities. Also, the first function alone never attains equality at odd multiplicities. Thus the second function can enable equality even though it occurs an even number of times.

**Theorem B (quantitative form).** For a realization choose finite lists $U,V$ with

$$
S=\langle 2e_i\ (1\le i\le r), U,V\rangle,\qquad
T=\langle 2e_i\ (i\in J),V\rangle,\qquad J=\{i:2e_i\in T\}.
$$

Here $\|g\|_1$ denotes the sum of the coordinates of $g$, brackets denote additive generation, and each list contains only nonzero vectors. Put $p=\sum_{g\in U}\|g\|_1+\sum_{g\in V}\|g\|_1$. Choose any positive even integer $q$ such that

$$
d=8q,\qquad h=\lceil3\log_2 d\rceil,\qquad q\ge4h,\qquad
\max(p,r)\le 2^{q/2}.
$$

These default hypotheses force $q\ge120$ and $d\ge960$. In fact $q\ge2$ first gives $h\ge12$, hence $q\ge48$ and $h\ge26$. Now $q\ge104$ gives $h\ge30$. The choice $q=120$ has $h=30$ and is admissible when the index bound holds. This is a minimum for this parameter rule only.

The realization in Theorem A may be chosen with this $d$ and

$$
m\notin S\quad\Longrightarrow\quad a(m)\ge B(m)+q-2h+2.
$$

If the edge labels and incidences specified in §3 can be read from their indices with circuits polynomial in $d$, the functions also have nonuniform circuits of size polynomial in $d$. In particular, this holds for the family of single cycles in §7. For arbitrary large lists we charge explicitly for their description.

## 2. Necessary conditions from two copies

For an anchor $x$ in the domain of a bit $f$ on $b$ bits, and a linear subspace $P$ of this domain, write $D_x(P)$ for the directions $v\in P$ such that $f(x+u+v)+f(x+u)$ is constant for $u\in P$. The directions form a subspace and their constant differences form a linear functional, by composition of translations. Put

$$
\kappa(f,x)=\min_P \big(2b-\dim P-\dim D_x(P)\big).
$$

Consider a witness $x+W$ for affine output. Order the occurrences arbitrarily. At position $j$ let $L_j$ be the components obtainable there from vectors of $W$ vanishing after $j$, and $R_j$ those from vectors vanishing before $j$. Write $\ell_j,r_j$ for the two dimensions. Rank-nullity on successively longer prefixes of supported vectors, and on suffixes, gives

$$
\sum_j\ell_j=\dim W=\sum_j r_j.
$$

Lifts of $u\in L_j$ and $v\in R_j$ have no common support except possibly at $j$. The mixed second difference of affine output is zero. Hence the mixed second difference of the local function in $u,v$ vanishes everywhere on its projected flat. On $P=L_j+R_j$, translations by elements of $L_j\cap R_j$ therefore have constant difference. Indeed the difference is invariant under translations in either summand. Consequently, writing $b_j$ for the width and $g_j$ for the local function,

$$
\ell_j+r_j\le 2b_j-\kappa(g_j,x_j).
$$

Summation bounds twice the cost below by the sum of the anchored parameters. Conversely the pairs $(x+u,x+u+v)$ for $u\in P$, $v\in D_x(P)$ give an affine output at cost $2b-\dim P-\dim D_x(P)$. Thus $\alpha_i=\min_x\kappa(f_i,x)$, proving the common lower bound.

Products of flats give closure under addition at equality. If a constant witness attains equality, order any chosen occurrence first. All the inequalities for that position are equalities. Its $R$ is the full projection and its $L$ consists of single-block directions. Since $L\subseteq D_x(R)$, equality forces $L=D_x(R)$. Constant output forces all their slopes to be zero. The two-copy construction with $P=R$ now gives constant output at cost $\alpha_i$. This proves condition 3.

To see that the lists in Theorem B exist, consider each coordinate parity class separately. The class in $S$ is upward closed by steps of two, and the class in $T$ has this property on $J$ and is zero off $J$. Each has only finitely many minimal vectors. Indeed any infinite sequence in $\mathbb N^r$ admits an infinite nondecreasing subsequence by extracting such a subsequence one coordinate at a time. In one coordinate use either an infinite constant subsequence or successive larger values. This precludes an infinite antichain. Within its parity class every element dominates a minimal one by descent. Use the nonzero minimal vectors and omit a redundant vector from $V$ only if it is redundant for $T$ as well. The list $U$ need only complete the generation of $S$ after including $V$ and all doubles.

## 3. Disjoint cycles and their encoding

For each $g$ in the two lists make a separate cycle of length $\|g\|_1$ whose edge colors contain exactly $g_i$ occurrences of $i$. A cycle of length one is a loop with two incidences. Length two uses two parallel edges joining two vertices. Mark every edge of a cycle from $U$ by $\epsilon_e=1$ and every edge of a cycle from $V$ by $\epsilon_e=0$. There are $p$ edges and $p$ vertices, each indexed separately. If $p=0$ the construction uses no edge spaces.

First build functions $b_i$ on $d$ bits. Write an input as a tag of $q$ bits, a pair of payload words of $2q$ bits each, and a free word $w$ of $t=3q$ bits. Put $K=\mathbb F_{2^{q/2}}$, $H=\mathbb F_{2^{2q}}$, and choose an injective binary linear map $\iota:K\to H$. Assign each edge a different index $z_e\in K$. Define its affine space by

$$
\text{tag}=(z_e,z_e^3)\in K^2,\qquad
\text{payload}=(v,\iota(z_e)v)\in H^2,\qquad w\text{ arbitrary}.
$$

Split the bits of $v$ as two independent $q$-bit words $v_1,v_2$. Give each vertex $u$ a Boolean function $A_u$ on $q$ bits. For an edge of color $i$ with endpoints $u,u'$ in a fixed order, prescribe on this space

$$
b_i=A_u(v_1)+A_{u'}(v_2)+\epsilon_e w_1.
$$

The two arguments are separate even on a loop. For color $i$ let $E_i$ be the union of the spaces of that color only. Use an independent exterior table for each $b_i$ outside $E_i$.

Three elementary facts justify the packing.

- The valid tags contain no affine plane. On any such plane the first component would be injective, with independent directions $a,b\in K$. The mixed second difference of the cube in those directions is $ab(a+b)\ne0$, whereas the second component on a plane would be affine in the first.
- A flat meeting the exterior of $E_i$ has at least a quarter of its points there. If the tag image has dimension at least two, partition it into affine planes and use equal fiber sizes. Otherwise the tag slice containing an exterior point has at least half the mass. In that slice either the tag is unavailable or the payload condition cuts out a proper affine subset, possibly empty.
- A flat inside $E_i$ with more than one tag has exactly two tags and dimension at most $t+1$. The directions preserving the tag must have payload in both slope spaces. Their intersection is zero since the slopes are different. Thus on either tag slice only $w$ can vary.

In particular any flat in $E_i$ has dimension at most $t+2q=5q$.

## 4. Choosing the Boolean tables

For $A_u$ test every affine $h$-flat. For $b_i$ test every affine $h$-flat meeting the exterior of $E_i$. Impose the following properties.

1. On each tested flat the third difference in any triple of independent internal directions is not identically zero.
2. Between two distinct vertex labels, and between two distinct colors, restrictions on two tested flats cannot become equal up to an affine bit under an affine bijection.

Property 1 also holds on larger flats of the indicated type. Pass to an $h$-flat with the given directions and, when necessary, an exterior point. The second difference in two independent directions cannot vanish identically either, since one can add a third independent direction.

First choose all vertex and exterior bits independently and fairly. On any tested flat, each coset of the span of a triple of independent directions that contains an exterior point contributes one independent fair sum of eight bits, conditional on the vertex bits. For vertex tests all cosets contribute independent sums, without conditioning. There are at least $2^{h-5}$ such cosets. Count the flat by its origin and an ordered basis, and the three directions in this basis. With $N=p+r$ the first failure probability is at most

$$
N\,2^{d(h+1)+3h-2^{h-5}}.
$$

For the second test use two affine injections of the same parameter space. They can encode every affine bijection. For distinct colors, fixing the vertex bits and the second restriction leaves at least $2^{h-2}$ independent fair bits of the first. For distinct vertex labels the first restriction has $2^h$ independent bits given the second. Taking the union over affine differences and both injections bounds this failure probability by

$$
N^2 2^{2d(h+1)+h+1-2^{h-2}}.
$$

Their sum is less than one since $\log_2 N\le 1+q/2$, $h+1\le d/8$ and $2^{h-5}\ge d^3/32$. Fix a successful choice. These tests concern only the component functions. Their number does not depend on multiplicities.

**Circuit claim.** Each individual test uses at most $4\cdot2^h$ distinct table entries. This bound includes the vertex entries used inside edge spaces on both sides of a comparison. Encode type, vertex or color index, and argument injectively in $2d$ bits, using separate types for the two kinds of table. Evaluate a random polynomial of degree below $4\cdot2^h$ over the field of order $2^{2d}$ and take a fixed nonzero binary linear functional. By interpolation the distribution on all entries used by any *one* test is unchanged. We do not condition the resulting polynomial on entire tables. The same union bound gives a choice of coefficients. Since $2^h<2d^3$, evaluation by polynomial-basis field arithmetic has polynomial cost. Hardwire those coefficients. For the general circuit bound take consecutive binary edge indices starting at zero and reject out-of-range indices. Explicit records of $O(d)$ bits per edge, including endpoints, color and mark, give lookup cost $O(pd)$ for $p>0$. Each vertex index fits in $q/2$ bits. All operations apart from reading the indexed data have polynomial cost in $d$. We do not have a polynomial-time procedure for finding successful coefficients. In particular no explicit table of coefficients is supplied here.

**A finite selection rule.** One can make the existence proof deterministic at high cost. Fix bases and irreducible polynomials for each field, for instance the first in lexicographic order of coefficient strings. With all indices and incidences fixed, order the coefficient bits. Consider the finite list of failures counted above. For an individual third-difference test, failure is a system of affine equations in the coefficient bits. For an individual comparison, include the candidate affine difference in the test index so that failure has the same form. Indeed evaluation at a fixed argument followed by the fixed binary linear functional is linear in the coefficients. With any prefix assigned, a consistent system of remaining rank $r'$ has conditional probability $2^{-r'}$ and an inconsistent one has probability zero. At each bit choose the value with smaller sum of conditional failure probabilities, breaking ties toward zero. Averaging ensures the sum stays below one. At the end it is an integer, so it is zero. There are $2^{O(d\log d)}$ test indices and each system has polynomial size for the default rule. This gives a finite $2^{O(d\log d)}$-time selection algorithm with explicit incidence data. We have not run that selection for the large example.

## 5. Near equality forces a matching

Keep $q,h$ as in Theorem B. The next argument allows arbitrarily many blocks. Consider an affine flat $x+W$ on a list of component functions, with widths $b_j$ positive multiples of $q$. Suppose their sum is affine there. Assume on every projected flat of dimension at least $h$ the second and third differences in independent directions do not vanish identically. Put

$$
M=\sum_j b_j,\qquad D=\dim W,\qquad \delta=M-2D.
$$

**Lemma.** Always $\delta\ge0$. When $M/q$ is even and $\delta<2(q-2h+2)$, the blocks partition into pairs of equal width. In each pair the two functions agree up to an affine difference under an affine bijection of subflats of dimension at least $b_j-\delta/2$.

*Proof.* Use $L_j,R_j$ from §2 for any order. If both are nonzero, both dimensions are at most $h-1$. Indeed this is automatic on a small projection, and on a large one every nonzero pair of directions from the two sides is dependent by the mixed second difference. This confines both to one line.

Let $a,b$ count the widths in units of $q$ of blocks positive only on the left, respectively only on the right, and $c$ the remaining width in those units. There are at most $c$ remaining blocks. Then

$$
D\le q\min(a,b)+c(h-1),\qquad
\delta\ge q|a-b|+c(q-2h+2).
$$

This proves the first conclusion. Under the strict bound and evenness, $|a-b|+c$ is even and must vanish. In every order the positive right blocks thus have total width $M/2$, as do the positive left blocks. Every positive contribution at $j$ has dimension at least $b_j-e$, where $e=\delta/2<q-2h+2$, since the total missing dimension on either side is $e$.

In one fixed order call the positive right indices $I$ and the others $J$. Projection on either set is injective on $W$, by considering respectively the first and last nonzero index of a nonzero vector. For $i\in I$ let $U_i$ be the subspace of $W$ zero on $I\setminus\{i\}$, and define $U_j$ symmetrically for $j\in J$. Each such space at index $i$ has dimension between $b_i-e$ and $b_i$, by rank-nullity and injectivity.

Join $i\in I$ to $j\in J$ when the projection of $U_i$ to $j$ is nonzero. Every $i$ has a neighbor. Use an order beginning with $I\setminus\{i\}$, then $j$, then $i$. Every member of the first group is positive on the right using its own $U$ space. The right contribution at $j$ is the rank of the projection of $U_i$ to $j$. If $j$ is a neighbor and this map has a nontrivial kernel, $i$ would also be positive on the right by injectivity on $I$. This exceeds the right width budget $M/2$. The map is thus injective for every neighbor. Its rank lies in both $[b_i-e,b_i]$ and $[b_j-e,b_j]$. These widths are multiples of $q$ and $e<q$, so $b_i=b_j$.

**Excluding a common neighbor.** Suppose distinct $i,i'\in I$ had a common neighbor $j$. The projections of $U_i,U_{i'},U_j$ at $j$ each have dimension at least $q-e>2h-2\ge3$. For the first two spaces this follows from the preceding injectivity argument. For $U_j$ it follows from injectivity on $J$. Select a nonzero vector in the first image, a vector outside its span in the second, and a vector outside the resulting plane in the third. Lift them to $u,v,w$ in the three respective spaces.

The supports can intersect pairwise on many blocks. On $I$, the supports of the first two lifts are disjoint, and on $J$ the third lift is supported only at $j$. Every summand except $j$ thus has at least one zero direction and drops out of the mixed third difference. With $\pi_j$ denoting the $j$th projection, for **every** $z\in x+W$ we have

$$
0=\Delta_u\Delta_v\Delta_w\left(\sum_\ell g_\ell\circ\pi_\ell\right)(z)
 =\left(\Delta_{\pi_j u}\Delta_{\pi_j v}\Delta_{\pi_j w}g_j\right)(\pi_j z).
$$

This contradicts the assumed nonvanishing on the whole projection. The identity concerns values on a flat. It makes no assumption about disjoint monomials or the degree of an algebraic normal form. A function whose restriction is quadratic on a large projection need not pass the test, and the lemma makes no assertion in that case.

The neighbor sets are disjoint, nonempty, and width preserving. The two sides have equal total width, so they give a perfect matching. On $x+U_i$ only $i$ and its matched $j$ can vary. Both projections are affine bijections to their images, and the sum of the two restricted bits is affine. This proves the lemma. $\square$

**Formal version.** [Slice.Block.near_matching](lean/Slice/Isolation.lean) takes arbitrary linear projections of one common parameter space with shifts absorbed into the local functions. It assumes injectivity only for the combined map. It constructs a list of pairs, and **pair_restrictions** derives the two local injections and vanishing second differences on their common parameter subspace. The formal proof uses a reverse-direction rank argument in place of the change of order above. No tests on an unbounded collection of truth tables are built into the theorem.

## 6. From arbitrary parity equations to the two monoids

First consider just the $d$-bit functions $b_i$. Start with any flat giving affine output. Its deficit is $\delta_0=d\|m\|_1-2\dim W$. Repeat the following operations on full blocks whose projected flat lies inside its own $E_i$.

- **One tag.** Record its edge. Remove the tag, keep the two vertex arguments as separate blocks, and drop the free word. Subtract the affine slope $\epsilon_e w_1$ from the output before projecting. Width drops by $d-2q=2t$, dimension by at most $t$, so the deficit does not increase.
- **Two tags.** First fix one of them at a loss of one dimension. On that slice the payload is fixed, and only $w$ may vary in this block. Subtract its affine contribution and drop the entire block. Width drops by $d$, dimension by at most $t+1$. Thus the deficit drops by at least $2q-2$.

In either case the sum on the image is affine because the modified output factors through the projection and an affine surjection has an affine section. Reconsider the projections after every step. Each operation removes a full block. At termination every remaining full block meets its exterior and the other blocks are vertex functions. The lemma applies, and the final width in units of $q$ is even. Hence $\delta_0\ge0$. Pairing two equal inputs costs $d$, so the two-copy affine minima of these functions really are $d$.

Suppose $\delta_0<2(q-2h+2)$. A two-tag step is then impossible. The lemma matches all remaining blocks. Distinct vertices cannot match by property 2 of §4, since matched subflats have dimension at least $q-e>h$. Nor can full blocks of different colors match. Each of their matched subflats has dimension at least $d-e>5q$, so each meets its exterior by §3. In the common parameter space choose an $h$-flat containing preimages of one exterior point from each side. This contradicts property 2.

Thus the remaining full blocks contribute equal-color pairs. For the recorded edges each vertex occurs an even number of times. On a cycle the two incident multiplicities have equal parity, so all edge multiplicities have the same parity. For a loop this is vacuous and its two incidences are counted. On every cycle the recorded color vector is therefore a sum of doubled colors and possibly one entire generator. This proves $m\in S$. If $m\notin S$, converting the deficit back to codimension gives the claimed gap.

For **constant** output at zero deficit, each step has exactly zero loss in deficit. In particular a one-tag step has a full $t$-dimensional projection kernel, so all pure $w$ directions in that occurrence are present. No marked edge can be used. Indeed up to the first marked edge all previous steps preserved constancy. Varying that edge's $w_1$ alone would change the output. Hence only cycles from $V$ and equal-color pairs can occur.

If $J$ omits any colors, append one bit $y$ to every input and put $f_i(x,y)=b_i(x)+[i\notin J]y$. Otherwise put $f_i=b_i$. For the padded case, projection dropping all added bits preserves the affine property after subtracting the linear terms. The projected cost is at most the original cost, and free extension attains the reverse inequality for the affine minimum. Thus all affine costs are unchanged. At constant equality the added bits must all be free independently, since the projected cost is at least the common lower bound. No color outside $J$ can occur. We are now left with unmarked cycles and pairs of colors in $J$, giving precisely the required necessity $m\in T$.

Conversely, a doubled color is attained by the diagonal on its two original inputs. Each cycle is attained by using one occurrence per edge on its indicated space. At each vertex use the same freely varying $q$-bit word for its two incidences. Keep every $w$ independent. Even for a loop each vertex word is recoverable from the inputs. The dimension per edge averaged over the cycle is $q+t=d/2$, and all vertex terms cancel. The sum of marked slopes is affine and unmarked cycles give constant zero. Leave appended bits free as well. For a constant witness all colors are in $J$, so no appended bit affects the output. Products attain every required vector. This completes both theorems.

## 7. The first exact odd equality

**Convergence is automatic.** For a single bit function put $\alpha=a(2)$ and $\rho=\alpha/2$. For odd $n$ repeat an optimal affine pair and treat one copy separately. For even $n$ use pairs only. With $\epsilon_n$ equal to the parity of $n$ as an integer,

$$
0\le a(n)-n\rho\le \epsilon_n(a(1)-\rho),\qquad
0\le C(n)-n\rho\le \epsilon_n(a(1)-\rho)+1 .
$$

Thus both costs per copy converge to $\rho$ with an $O_f(1/n)$ error. The threshold asks when the additive excess is **exactly zero** on an odd number of copies. An odd equality need never occur.

Let $r=1$, $U$ empty, $V$ consist of a single odd length $L\le 2^{q/2}-1$. Index the edges by the integer bit strings $1,\ldots,L$ interpreted as elements of $K$. The endpoints of edge $i$ are $i$ and its cyclic successor in that list. This is integer succession with wraparound. The field supplies distinct indices and the geometry of §3. No choice of primitive element or multiplicative orbit is involved. An odd number of edge occurrences with even degree everywhere must use every edge an odd number of times. Hence it must have at least $L$ occurrences. The size of the truth table places no requirement on the cycle length. The test and successor map have polynomial-size circuits, even when $L$ is exponential. In this family

$$
\begin{aligned}
a(n)=C(n)&=nd/2 &&\text{for even } n \text{ or odd } n\ge L,\\
nd/2+q-2h+2&\le a(n)\le C(n)\le nd/2+q &&\text{for odd } n<L .
\end{aligned}
$$

For the last upper bound keep equal pairs and use one edge with both endpoint words zero and $w$ free. It costs $d-t=d/2+q$ in the remaining copy. Setting $L=2^{q/2}-1=2^{d/16}-1$ gives exponential delay. The same affine lower bound holds for any anchor. We do not assert that the minima at different $n$ are attained at repetitions of a single anchor.

At every anchor $x$, $\kappa(f,x)=d$. Indeed the full space gives at most $d$ and the two-copy lower bound gives at least $d$ by the pair construction. Thus even costs at a repeated anchor equal $nd/2$ by diagonals, but mixed-anchor tables are not specified.

**Numerical instance.** At $q=128$, $d=1024$, $h=30$, the largest indicated $L$ is $18\,446\,744\,073\,709\,551\,615$. Each smaller odd $n$ costs between $512n+70$ and $512n+128$ for either notion. At $n=1$ the cost is therefore at least 582. The figure 512 for an even power is an average. For example the diagonal in two copies has dimension 1024 and projects onto the full 1024 bits in **each** copy. At $n=L$ the cycle witness has one 128-bit word per vertex and one 384-bit word per edge. Its dimension is $(128+384)L=512L$ in the $1024L$-dimensional product. At $n=L$ both cost exactly $512n$. For a small comparison choose $L=5$ and $L=7$ at the very same width. The former costs $2560$ at five copies and the latter costs between $2630$ and $2688$. Both cost $3584$ at seven copies. These are consequences of existence, not measured costs of an extracted truth table.

**Smaller sufficient parameters.** For the construction, one can replace the default parameter rule by $5\le h\le\lceil3\log_2d\rceil$, $q$ positive even, $q\ge 2h$, $d=8q$, the same index bound, and an explicit check that the two failure bounds of §4 sum to less than one. Indeed $q-2h+2$ is positive, $q-e>2h-2$ in the matching argument, and $2q-2\ge2(q-2h+2)$ excludes a two-tag step. These are sufficient for §§5–6. With $q=36,h=18$ one obtains a 288-bit existence example for $L=3$ or $L=7$. With $q=128,h=20$ one can obtain a gap of at least 90 at the same maximal displayed $L$, possibly by a different choice of function. See the [integer checks](checks/parameters.py).

**Corollary (long coincident prefixes).** Return to $h=\lceil3\log_2 d\rceil$. For every sufficiently large multiple $d$ of 16 there are two $d$-bit functions, each realizable by a polynomial-size circuit, with distinct first odd equalities, identical $\kappa$ at every point, identical even minima, and identical *exact* affine and constant minima for all

$$
n\le b=\left\lfloor 2^{d/(128h)}\right\rfloor.
$$

Thus even both exact prefixes through $b=2^{\Omega(d/\log d)}$, together with the even minima and all anchored $\kappa$ values, do not determine the first odd equality.

*Proof.* Use only odd $L>b$. On the odd positions in the prefix subtract $nd/2$ from each of the two costs. Each resulting sequence is nonincreasing, since a diagonal pair adds cost $d$. Each takes values among $2h-1$ integers by the quantitative bounds. Each sequence is determined by the counts of those values, the last count being redundant. The two prefixes together have at most $(b+1)^{4h-4}$ possibilities. The base-two logarithm of this bound is at most $d/32+4h$, while there are $2^{d/16-1}-O(b)$ choices of $L$. Two of the functions agree on both prefixes but have different thresholds. $\square$

## 8. Related results and scope

- [O'Donnell, Sun, Tan, Wright and Zhao, §6](https://www.cs.cmu.edu/~jswright/papers/paritykill.pdf#page=16) give the diagonal construction for two and for any even number of copies and discuss a factor of one half. Our question concerns the entire set of input multiplicities at equality. The scalar sum here also differs from [vector recovery](https://arxiv.org/pdf/2412.06552) and from [communication for a function of the XOR of inputs](https://doi.org/10.1137/17M1136869).
- [Canteaut et al., Lemma 25](https://www.rocq.inria.fr/secret/Anne.Canteaut/Publications/Canteaut_et_al06.pdf#page=9) prove preservation and reflection of normality and weak normality upon adjoining a disjoint term $yz$. [Carlet, Dobbertin and Leander](https://doi.org/10.1109/TIT.2004.836681) study normal extensions. The half-dimensional constant case for bent functions imposes the following restriction.
- [Leander, Chapter 4, especially Corollary 4.13](https://d-nb.info/973440996/34#page=47), restated by [Polujan, Mariot and Picek, Theorem 1.2](https://ris.utwente.nl/ws/portalfiles/portal/463148039/1-s2.0-S0166218X24003901-main.pdf#page=2), gives a strong restriction for bent functions. For a bent bit on $n$ variables, any flat of codimension $c$ with affine output gives $2^{-c}\le 2^{-n/2}$. Take the inner product of the sign of the bit with the flat indicator multiplied by the matching affine sign. The latter has normalized Walsh coefficients of absolute sum one, and those of the bent sign all have magnitude $2^{-n/2}$. Thus the two-copy affine cost is $n$ by the diagonal and the same bound on the bent pair. Constant equality means normality, the existence of a constant flat of half dimension. A non-normal bent function plus a normal bent function on disjoint variables stays non-normal. A pair of copies of a bent function is normal by the diagonal, and direct sums of bent functions are bent by multiplication of their Walsh transforms. Consequently adding such a pair cannot turn non-normality into normality for a bent sum. Our delayed constant equalities require leaving this class.
- Finite generation in §2 follows also from [Duncan and Reichstein, Lemma 3.1](https://personal.math.ubc.ca/~reichst/sagbi2-5-8.pdf#page=4). Graph incidence parity, zero sums, and odd girth are standard. See [Bhattacharyya, Chen, Sudan and Xie, §5](https://theoryofcomputing.org/articles/v007a006/v007a006.pdf#page=14). The tag construction uses elementary finite geometry. The contribution proposed for review is the joint realization theorem under **unrestricted affine constraints**, including exclusion of unintended near-optimal cancellations and the bound on input width.

**Finite upper bound and open problems.** The [supplement](UPPER.md) gives a paper proof that a finite first odd equality, with either output convention, is at most $4(d+1)2^{\lfloor(d+1)^2/4\rfloor}$. It also excludes finite first odd equalities greater than one below 16 input bits. A shorter independent argument for three copies with affine output appears in [SMALL.md](SMALL.md). A [separate construction](THREE.md) attains first odd equality at three on 44 bits for both costs. The minimum width for this pair of thresholds therefore lies in $[16,44]$. The growth of the largest finite threshold between the exponential construction and this upper bound, the minimum feasible width, and an efficient explicit construction remain open here.

The classification is about a minimum over all nonempty affine flats. It does not supply lower bounds for unrestricted running time or separate complexity classes.
