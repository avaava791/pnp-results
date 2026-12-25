# A finite upper bound on the first odd equality

**avaava791 · 26 December 2026 · v0.1.0**  
Supplement to [Equality in parity certificates for XORs of Boolean functions](SPECTRA.md). This is a separate paper argument, subject to review. The construction in the main text does not depend on it.

## 1. Result

Use the costs of §1 of the main text, with no specified anchor. Fix a Boolean function $f$ on $d$ bits, set $\alpha=a(2)$, and choose one of $R=a$ (affine output) and $R=C$ (constant output). Let

$$
L_R(f)=\min\{n\ge1:n\text{ odd and }R(n)=n\alpha/2\},
$$

with the empty minimum equal to infinity. For an affine flat $P$ let $D_f(P)$ be the subspace of internal directions of constant first difference on $P$. Call $P$ optimal if

$$
\dim P+\dim D_f(P)=2d-\alpha.
$$

For $R=C$ count only optimal flats on which every direction of $D_f(P)$ has **zero** slope. For $R=a$ count all optimal flats. Denote this count by $N_R(f)$.

**Theorem C.** If $L_R(f)$ is finite, then

$$
L_R(f)\le N_R(f)\le
\sum_{c=0}^{\lfloor\alpha/2\rfloor}2^c\binom{d}{c}_{\!2}
\le 4(d+1)2^{\lfloor(d+1)^2/4\rfloor}.
$$

Here the Gaussian coefficient counts binary linear subspaces of codimension $c$. Moreover, if $1<L_R(f)<\infty$, then $\alpha\ge16$ and hence $d\ge16$.

For example neither 8 nor 12 input bits can give a first odd equality at 3 or 7 in either version of the problem. The proof covers all affine equations, including equations that mix all copies. This lower bound on input width does not establish that width 16 suffices.

The key step is to take an equality witness with minimal total projection dimension. After removing one-block directions and splitting the remaining functions into indecomposable summands, this witness consists of paired summands. Two identical original projections can then be deleted together. The near-equality argument of §5 in the main paper has much stronger local hypotheses. Here we use only exact equality.

## 2. Quotients of the projections

We prove the structural assertion for an arbitrary list of occurrences. Give occurrence $i$ input width $d_i$ and two-copy affine cost $\alpha_i$. Suppose a flat $Z=x+W$ achieves cost $\sum_i\alpha_i/2$ in the chosen output version. Among all such witnesses choose one minimizing the sum of the dimensions of its projections $P_i$. The set of choices is finite.

Write $s_i=\dim P_i$, $D_i=D_{f_i}(P_i)$, and $k_i=\dim D_i$. The first-position argument of [§2](SPECTRA.md) gives

$$
s_i+k_i=2d_i-\alpha_i.
$$

Indeed, putting $i$ first gives the full projection on one side and the space of directions supported on this occurrence alone on the other. Equality in the sum forces equality in each individual bound. Hence the single-occurrence directions are **exactly** $D_i$. In the constant version their slopes are zero.

For a fixed function and a fixed projection $P$, choose once and for all an origin and a complement to $D_f(P)$ within its direction space. On the projected flat the function is a bit on the complement plus the linear slope on $D_f(P)$. Call the bit on that complement $g_i$. Its input width is

$$
r_i=s_i-k_i=\alpha_i-2(d_i-s_i).
$$

Quotienting $Z$ by all $D_i$ gives an affine flat $Y$ of dimension $\sum_i r_i/2$, surjective on each complement. The preimage of $Y$ inside the product of the $P_i$ is precisely $Z$, since the whole direct sum of the $D_i$ is present. The sum of the $g_i$ on $Y$ has the chosen output property. The direction space of $Y$ contains no nonzero vector supported on a single occurrence. Lifting one and correcting all other coordinates by their pure $D_i$ directions would contradict the definition of $D_i$.

A bit $g$ on $b$ bits will be called tight in this supplement if

$$
\dim Q+\dim D_g(Q)\le b\qquad\text{for every affine flat }Q.
$$

Each $g_i$ is tight. A violation lifts by adjoining the $k_i$ free directions, increasing the dimension sum by at least $2k_i$ and violating optimality of $P_i$. A tight bit has no nonzero direction of constant first difference on its full domain. Its two-copy affine cost equals its width by §2 of the main paper.

Split each $g_i$ as far as possible into a sum on a direct decomposition of its variable space. A split $X=A\oplus B$ with both summands nonzero is allowed when $g(u+v)=g(u)+g(v)+g(0)$ for $u\in A$, $v\in B$. Affine coordinate changes and additive constants are harmless. The zero-dimensional case contributes no parts. Make the same choices for identical function-projection pairs. Uniqueness of decomposition is unnecessary. Every resulting part is tight, since a violating restriction on that part times the full domains of the others would violate tightness before splitting. After these coordinate changes $Y$ still projects onto each part, has half the total dimension, and has no nonzero direction supported on just one part.

## 3. What minimality rules out

Let $g$ on $X$ of width $b$ be one of the resulting parts. The following operation is impossible.

> Restrict $g$ to a proper affine flat $Q$ of codimension $t>0$ that has a $t$-dimensional space $I$ of internal translations leaving $g$ unchanged there.

Indeed restricting the part to $Q$ cuts $Y$ by exactly $t$ dimensions by surjectivity. Adjoin the $t$ pure directions $I$ in this part. They are independent modulo the restricted directions because there were no pure directions in $Y$. The output property is preserved on the entire enlarged flat. In the affine version it extends by the same affine value along each added fiber. In the constant version it stays constant. Lift back to the product of the original projections, restoring all the $D_i$ freely. The original cost is unchanged and no original projection grew. The original occurrence containing this part has a strictly smaller projection, contradicting the choice of $Z$.

**A coset argument.** Suppose $H\le X$ has codimension $t>0$, $I\le H$ has dimension $t$, and $\Delta_w g$ is constant on each coset of $H$ for every $w\in I$. Here $\Delta_w g(x)=g(x+w)+g(x)$. The slopes on a coset form a linear functional on $I$, giving a map

$$
X/H\longrightarrow I^* .
$$

This map is injective. Two distinct cosets with the same functional have affine union of dimension $b-t+1$ over the binary field. All $t$ directions of $I$ have constant first differences on that union, contradicting tightness. Both sets have $2^t$ elements. The zero functional thus occurs and its coset permits the forbidden operation. This step is why the argument also works for constant output.

In particular every part has some nonzero third difference. Otherwise for any nonzero $w$ the first difference $\Delta_w g$ is affine, since all its second differences vanish. Its linear part is nonzero by tightness and vanishes on $w$ by periodicity. The kernel $H$ of that linear part is a hyperplane containing $I=\langle w\rangle$. The coset argument with $t=1$ gives a contradiction.

## 4. Pairing without random-table hypotheses

Order the parts arbitrarily. For each part take the left and right spaces $L,R$ of §2 in the main paper. The sum of the dimensions of $L,R$ at this part is exactly $b$. Each sum is at most the part's width by tightness, and their total is twice the dimension of $Y$. All mixed differences in directions from $L$ and $R$ vanish on the entire space $X$ because the projection is surjective.

Put $H=L+R$, $I=L\cap R$. If $\dim I=t>0$, then $H$ has codimension $t$. For $w\in I$, the difference $\Delta_w g$ is invariant under translations by either summand. The coset argument rules this out. Hence $X=L\oplus R$. Both spaces cannot be nonzero since the mixed identities would give a split. Thus in every order exactly one side contributes the whole part and the other contributes zero.

Fix one order and write $A$ for the parts with full right contribution and $B$ for the rest. Projection of the direction space of $Y$ to either side is injective, by taking the first or last nonzero component of a putative kernel vector. Each side has dimension $\dim Y$, so $Y$ is the graph of an affine isomorphism between the two sides. In particular the fibers $U_i$ of §5 of the main paper project bijectively to the whole $i$th space.

For clarity, write $M$ for the linear part of the graph map from side $A$ to side $B$. A nonzero block $M_{ji}$ has full row rank. Use the order starting with $A\setminus\{i\}$, then $j$, then $i$. The right contribution at $j$ is the image of $M_{ji}$, hence full. If the kernel were nontrivial, $i$ would also be positive on the right and therefore full. Together with all of $A\setminus\{i\}$ this exceeds the total right dimension. Thus each nonzero block is an isomorphism.

If row $j$ had two distinct nonzero blocks at $i,i'$, choose the projections of three directions from $U_i,U_{i'},U_j$ at $j$ arbitrarily, using these isomorphisms. Their three supports can intersect simultaneously only at $j$. Taking the mixed third difference shows that **every** third difference of part $j$ vanishes everywhere. This contradicts §3. No assumption about every independent triple is needed here, since all three component maps are onto. Each row now has exactly one nonzero block by surjectivity of $M$, and each column exactly one by bijectivity and equality of the two total dimensions.

Call two parts equivalent when, under an affine bijection of domains, they differ by an affine bit in the affine version or a constant in the constant version. The graph just obtained is a product of pairs of equivalent parts. Indeed one can vary a matched pair with all other parts fixed. This proves the required pairing. An empty list of parts needs no matching.

## 5. Deletion and the numerical bound

For each original occurrence, the multiset of equivalence classes of its parts depends only on its function, chosen projection and fixed local choices. Every class occurs an even number of times across the whole list. Conversely, for any sublist retaining even counts, pair the parts within each class and use the matching affine bijection in each pair. The product of their graphs has half the total residual dimension and the required output property. Adding back all the free $D_i$ gives total dimension

$$
\sum_{i\text{ retained}}(k_i+r_i/2)=
\sum_{i\text{ retained}}(d_i-\alpha_i/2).
$$

The projection of a newly built witness need only be contained in the corresponding original $P_i$. The dimension count uses the preimage inside their product and is valid even when two parts in a single occurrence are paired.

Apply this to $L_R(f)$ copies when that threshold is finite. If two copies had the same projection as an affine subset of the original domain, they would have identical multisets. Deleting both would give a smaller positive odd equality. Thus all projections are different, proving $L_R(f)\le N_R(f)$.

For a projection of codimension $c$ the residual width is $\alpha-2c$, so $c\le\lfloor\alpha/2\rfloor$. Each direction space of codimension $c$ has $2^c$ cosets. Counting ordered independent vectors in the dual and dividing by the number of bases gives

$$
\binom{d}{c}_{\!2} =
2^{c(d-c)}\prod_{j=1}^c\frac{1-2^{-(d-c+j)}}{1-2^{-j}}
\le 4\cdot 2^{c(d-c)}.
$$

The denominator product is at least $1/4$, by separating $j=1$ and bounding the remaining product below by $1-\sum_{j\ge2}2^{-j}$. The integer $c(d+1-c)$ is at most $\lfloor(d+1)^2/4\rfloor$. This proves the numerical upper bound.

## 6. Small input widths

Each surviving part has width at least seven. It is tight, and at even positive width a constant flat of half dimension would permit the operation of §3 with its full direction space. The [small-width lemma](SMALL.md) proves the claim. This step needs no enumeration of candidate Boolean functions.

Assume $1<L_R(f)<\infty$. Then $\alpha$ is even by integrality of the cost. No occurrence can have zero residual width because it would by itself attain equality. If $\alpha\le12$, every occurrence has just one part since $r_i\le\alpha$. An odd number of parts contradicts the pairing.

Suppose $\alpha=14$. At least one occurrence has two parts, or the same parity contradiction applies. Both have width seven. For that occurrence $r_i=14$ forces the projection to be the entire domain. The original function therefore splits globally, in affine coordinates, into two tight seven-bit functions and a slope on the remaining free coordinates, with zero slope in the constant version. Use this same decomposition on **every** copy. Dropping the free coordinates after subtracting the slopes preserves affine output, and in the constant version there are no slopes to subtract. The projected witness has cost at most the old cost. The lower bound for the new list of seven-bit functions is exactly the old cost, hence equality holds in that list.

Reapply §§2–4 to a minimizing witness in the new list. Each occurrence now has two-copy cost seven. Its residual width is odd, positive and at most seven, so it is exactly seven. Its projection is full and it contributes just its own equivalence class. There are an odd number of copies of each of the two seven-bit functions, so those two classes must coincide. Pair them within a single copy of $f$ and restore the free coordinates. This gives one-copy equality, again a contradiction. This finishes Theorem C.

## 7. Remaining gap

Let $M_R(d)$ be the largest **finite** first odd equality among all $d$-bit functions. The main construction and Theorem C give, for sufficiently large multiples of 16,

$$
2^{d/16}-1\le M_R(d)\le 4(d+1)2^{\lfloor(d+1)^2/4\rfloor}.
$$

Whether $\log_2 M_R(d)$ grows linearly in $d$ remains open in this analysis. The same is true of the least width permitting a finite first odd equality greater than one. The lower bound 16 applies even when the two-copy cost is smaller than the input width. A [44-bit example](THREE.md) gives an upper bound on this minimum, even with both thresholds required to be three.
