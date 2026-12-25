# First odd equality at three on 44 bits

**avaava791 · 26 December 2026 · v0.1.0**  
A separate paper proof using [the two-copy bound](SPECTRA.md). This is an existence example. The three-copy flat is explicit, while the Boolean table entries are selected by counting.

**Proposition.** A 44-bit Boolean function $f$ exists with $a(1)\ge23$ and

$$
a(n)=C(n)=22n\qquad(n\ge2).
$$

Together with [Theorem C](UPPER.md), the minimum input width permitting simultaneous first odd equalities at three lies between 16 and 44 inclusive.

## The flat attaining the bound

Take $k=11$ and write an input as $(u,v,w,z)$ with four words of $k$ bits. Let $E$ be the set on which at least one of $u,v,w$ is zero. Use three Boolean functions $A,B,C$ on $k$ bits vanishing at zero, and put $f=A(u)+B(v)+C(w)$ on $E$. Values outside $E$ are specified separately. On the three inputs

$$
\big((u,v,0,z_1),(0,v,w,z_2),(u,0,w,z_3)\big)
$$

the sum vanishes. Six independent words give a flat of dimension 66 and cost 66. Diagonal pairs and this triple suffice for every $n\ge2$.

## Choosing the tables

Take independent fair bits for each component, subtracting its bit at zero to normalize it, and take an independent fair exterior table. The following tests have a simultaneous solution.

1. No component is affine on a six-flat. The number of such flats in 11 bits is at most $4\cdot 2^{5\cdot7}$ by the Gaussian coefficient estimate in [Theorem C, §5](UPPER.md). There are $2^7$ affine outputs on a given six-flat. The failure bound over the three components is $3\cdot2^{37+7-64}$.
2. No component has a constant first difference in a nonzero internal direction on any seven-flat. Count at most $4\cdot2^{4\cdot8}$ flats, fewer than $2^7$ directions and two constant slopes. The 64 disjoint pairs have independent differences. Failure probability is at most $3\cdot2^{34+7+1-64}$. The same property follows on larger flats by restriction.
3. No two different components agree up to an affine bit under an affine bijection of their full domains. Count at most $2^{11\cdot12}$ affine maps and $2^{12}$ affine differences. Under a fixed bijection and output correction one independent table is determined by the other. Failure probability is at most $3\cdot2^{132+12-2048}$. The first three tests are invariant under adding a constant to any component, so the estimates use the tables before normalization.
4. On every flat of dimension at least 22 meeting the exterior, $f$ has no nonzero internal direction of constant first difference. It suffices to test 22-flats, since one can retain a given exterior point and direction. At an exterior point fix one nonzero bit in each of $u,v,w$. This leaves at least $2^{19}$ exterior points. In any direction at least $2^{18}$ disjoint pairs then involve an exterior bit. Conditional on the component tables, their differences are independent and fair. Allowing $2^{44\cdot23}$ choices of a flat, $2^{22}$ directions and two slopes gives a failure bound $2^{44\cdot23+22+1-2^{18}}$.

The sum is less than one. The [parameter check](checks/parameters.py) verifies the inequalities using integers.

## Why one copy misses equality

Write $D(P)$ for the constant-difference directions of the function restricted to an affine flat $P$. Each component satisfies $\dim P+\dim D(P)\le11$, with equality only on the entire domain. For dimension at most five use $\dim D(P)\le\dim P$. At dimension six a kernel of dimension at least five would make the restriction affine, since after removing the linear slope it factors through a quotient of dimension at most one. At dimensions seven through eleven use test 2.

Two different components on independent inputs cannot have affine sum on a flat of dimension 11. In fact if the first projection has dimension $r$, the fiber moving only that first component has dimension $11-s$, where $s$ is the second projection dimension. For the other fiber the dimension is $11-r$. Both fibers have constant slopes on their own projections. The component bounds force $r+11-s\le11$ and $s+11-r\le11$. Both are equalities, forcing full projections. The flat is then the graph of an affine bijection, excluded by test 3.

We now show $\dim H+\dim D_f(H)\le44$ on every flat $H$, with no affine output on a flat of dimension at least 22. Write $s=\dim H$. Dimensions below 22 are immediate. If $s\ge22$ and $H$ meets the exterior, use test 4. Otherwise $H\subseteq E$.

**One word always vanishes.** Suppose $w=0$ throughout. Projection to $(u,v)$ has dimension at least $s-11\ge11$, so the preceding two-component argument excludes affine output. To bound the dimension sum, apply the affine lower bound of [§2](SPECTRA.md) to two separate copies of the 33-bit function $A(u)+B(v)$ with $z$ free. The four component occurrences each contribute two-copy cost 11, so its two-copy affine cost is at least 22. Using the pair construction on $H$ gives $66-s-\dim D_f(H)\ge22$ as required. The other two cases are identical.

**No word always vanishes.** Let $t_u,t_v,t_w$ be the dimensions of the three projections. One, say $t_w$, is at least four since $s\le11+t_u+t_v+t_w$. The fraction with $w=0$ is at most $1/16$. Each of $u=0,v=0$ covers at most half the flat. If either projection had dimension at least two, the cover would have total fraction at most $1/16+1/4+1/2<1$. Thus $t_u,t_v\le1$ and $s\le24$. Fix $u,v$ at a point of the flat at a loss of at most two dimensions. The remaining $w$ projection has dimension at least $s-2-11\ge9$. Test 2 excludes affine output there. It also implies that every direction in $D_f(H)$ with zero $u,v$ components has zero $w$ component. Consequently $\dim D_f(H)\le11+2$ and the dimension sum is at most 37.

Finally the entire space gives dimension sum 44. Thus the two-copy affine cost is exactly 44, and the joint lower bound and the explicit pair and triple prove the proposition.
