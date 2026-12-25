# Small widths in the XOR equality problem

**avaava791 · 26 December 2026 · v0.1.0**  
This note uses the affine-output cost and the two-copy lower bound of
[SPECTRA.md, §2](SPECTRA.md). All minima allow translated flats and arbitrary
equations across the blocks. The argument is on paper. The finite checks in
[audit_small.py](checks/audit_small.py) are supplementary.

**Proposition.** Let $f$ be a Boolean function on $d$ bits and let $a(n)$
be its minimum affine-output cost for the XOR of $n$ separate copies.
Put $\alpha=a(2)$. Then

$$
\alpha\le12,\qquad a(3)=3\alpha/2
\quad\Longrightarrow\quad a(1)=\alpha/2.
$$

Since $\alpha\le d$ by the diagonal, a first odd **affine** equality at
three requires $d\ge\alpha\ge14$. Indeed $\alpha$ must be even for an odd
equality. This direct three-block argument is independent of the matching argument in [Theorem C](UPPER.md), which gives the stronger bound 16 for both output conventions and all finite odd thresholds greater than one.

## A small-dimensional fact

The constant three-flat result for six variables is known. See [Gillot and Langevin, relative degree](https://langevin.univ-tln.fr/project/indice/indice.html), citing Dubuc. We give a self-contained counting argument.

**Eight points in five dimensions.** Any eight distinct points of
$\mathbb F_2^5$ contain an affine plane. Translate one to zero. The seven
remaining vectors admit two independent binary linear relations, with
supports $A,B$. If there were no plane, every nonzero relation would
have weight at least five. Weight three gives a plane by including zero,
and weight four gives a plane directly. But $A,B,A\triangle B$ support
three nonzero relations, contradicting
$15\le |A|+|B|+|A\triangle B|=2|A\cup B|\le14$.

**Affine flats.** Every Boolean function on $k\le6$ bits is affine on
some flat of dimension at least $\lceil k/2\rceil$. Width zero is
immediate. For $k=1,2$ use a line. For $k=3,4$ two parallel lines with
equal first difference exist by pigeonhole. Their union is a plane
with even output parity, hence affine output.

For $k=5,6$ let $u$ be a nonzero direction and identify the parallel lines
with points in a linear complement of $u$. Choose a largest class $S$ of
lines with a common first difference. Lift each $x\in S$ to
$(x,f(x))$ in $k$ dimensions using its complement representative.
For $k=5$ these are at least eight points, so they contain a plane.
For $k=6$ the number of unordered pairs exceeds the number of nonzero
sums, since $\binom{16}{2}>63$. Two different pairs with equal sum are
disjoint and give a plane. In both cases the four distinct representatives
also form a plane and the function values on it have even parity.
Adjoining direction $u$ gives a three-flat with affine output because
all four line differences are the same.

## A bound on a tight component without a half-dimensional constant flat

Call a Boolean function on $b$ bits **tight** here if every affine flat
$P$ satisfies $\dim P+\dim D(P)\le b$, where $D(P)$ is the space of
internal directions in which the first difference is constant on $P$.

**Lemma.** A tight Boolean function with no constant flat of dimension
$b/2$ must have $b\ge7$.

*Proof.* For odd $b=1,3,5$, the preceding small-dimensional fact supplies
a flat of dimension strictly above $b/2$ with affine output. Every
direction there belongs to $D(P)$, contradicting tightness. For even $b$
up to six the following argument gives a constant flat of dimension $b/2$
without using tightness. Width zero is immediate. At width two, two points
of the same color give a line. At width four a color class of size at least
eight has more unordered pairs than nonzero sums, since
$\binom{8}{2}=28>15$. Two disjoint pairs with equal sum give a plane.

Now suppose $b=6$. Take a largest color class $S$, of size at least 32.
For nonzero $u$, let $N(u)$ count unordered pairs from $S$ with sum $u$.
Since $\binom{32}{2}=496>63\cdot7$, some $N(u)$ is at least eight.
Those parallel lines project to at least eight points in the five-dimensional
quotient by $u$, hence contain a plane in that quotient. Its full inverse
image is a three-flat inside $S$. $\square$

## A general three-block obstruction

More generally let $f_i$ on $d_i$ bits, $1\le i\le3$, have respective
two-copy affine costs $\alpha_i\le12$. If the affine cost of their joint
XOR is $\sum_i\alpha_i/2$, then **at least one** $f_i$ has one-copy
affine cost $\alpha_i/2$.

Choose a minimizing flat and shift its anchor to zero. Let $W$ be its
direction space. Write $P_i$ for its projection on block $i$ and $K_i$
for the directions available in that block alone. Put $s_i=\dim P_i$
and $k_i=\dim K_i$. The first-position equality argument in §2, applied
with each block placed first in turn, gives

$$
s_i+k_i=2d_i-\alpha_i.
$$

Indeed in first position the two spaces in that argument are $P_i,K_i$,
and every individual inequality must be tight. Each direction of $K_i$
has constant first difference on $P_i$ because the joint output is affine
on $W$. These slopes define a linear functional on $K_i$. Extend it
linearly to $P_i$ and subtract it from $f_i$ there. The resulting function
descends to a function $g_i$ on $Y_i=P_i/K_i$ of width
$p_i=s_i-k_i\le\alpha_i$.

Let $V$ be the image of $W$ in $Y_1\oplus Y_2\oplus Y_3$.
The projection kernel on $W$ is exactly $K_1\oplus K_2\oplus K_3$.
Thus $D=\dim V=\sum_i p_i/2$, and the joint sum of the $g_i$ is affine
on $V$ by taking a linear section. Every single projection $\pi_i$ from
$V$ is surjective. Every projection onto two blocks is injective, since
a lift with two components in their $K_i$ can be corrected by those
single-block directions, leaving just a third single-block direction.

Write $H_i=\ker\pi_i$ in $V$, with $t_i=D-p_i$. After permuting the
occurrences assume $t_1\le t_2\le t_3$. Then $t_2+t_3=p_1\le12$, so
$t_1,t_2\le6$. On the third block put $U=\pi_3 H_1$ and $R=\pi_3 H_2$.
These have dimensions $t_1,t_2$ by two-block injectivity. The lifts of
directions in $U,R$ overlap only on block three. The mixed second
differences of $g_3$ in these directions vanish on $Y_3$ by surjectivity.

Put $I=U\cap R$ and $h=\dim I$, and choose complements $U',R'$ of $I$
in $U,R$ respectively. For $w\in I,u\in U',v\in R'$ the mixed identities
give

$$
g_3(w+u+v)=g_3(u)+g_3(v)+g_3(0)+\lambda(w)
$$

with $\lambda$ linear, since the first difference in $w$ is invariant
under translations in both summands. Apply the small-dimensional fact
separately to the restrictions on $U',R'$, keeping $I$ free. This gives
an affine-output flat in $U+R$ of dimension at least

$$
h+\left\lceil\frac{t_1-h}{2}\right\rceil+
\left\lceil\frac{t_2-h}{2}\right\rceil
\ \ge\ \frac{t_1+t_2}{2}=\frac{p_3}{2}.
$$

Lift that flat through $P_3\to Y_3$ and restore the linear term and
anchor. Its dimension is at least $k_3+p_3/2=d_3-\alpha_3/2$. The
one-copy lower bound forces equality. Applying this result to three
copies of $f$ proves the proposition.
