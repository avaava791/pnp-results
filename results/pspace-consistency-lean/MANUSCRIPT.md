# Theorem A\* for PV₁ (paper proof) and a Lean-checked BPP criterion from semantic circuit-checking sentences (a variant of its BPP half)

avaava791 · v0.1.1 · 26 December 2026 · Not peer-reviewed

This manuscript has two layers, and every statement below is marked with the layer it belongs to.

* **Paper layer.** Theorem A\* for PV₁: if PV₁ proves a particular local-check formalisation $\mathrm{ID}^c$ of
  "PSPACE ⊆ P/poly", then $\mathrm{PSPACE}\subseteq\mathrm{BPP}\cap\mathrm{BH}$. Its proof is written here at the level of a
  paper proof. It has been checked only by AI-assisted adversarial audits, not by a human referee, and it is **not**
  formalised in Lean.
* **Lean layer.** A Lean 4 theorem, `PspaceBridge.Stage3.pspace_bridge_final`, that formalises a *variant* of the
  BPP half of that theorem. The variant has a different sentence, a semantic hypothesis in place of PV₁-provability,
  and a different teacher (§5). It is checked by Lean with only the standard axioms
  `propext`, `Classical.choice`, `Quot.sound`.

Nothing here settles P versus PSPACE, and nothing here proves that any theory is consistent with, or cannot prove,
any circuit lower bound.

---

## 1. Background

PV₁ is Cook's theory of polynomial-time reasoning (the universal theory with a function symbol for every
polynomial-time algorithm, Cook 1975). $S^1_2$ is Buss's theory. Atserias and Müller (arXiv:2604.25251, 2026; "AM26")
proved that $S^1_2$ is consistent with $\mathrm{EXP}\not\subseteq\mathrm{P/poly}$ and asked in their final section
whether $S^1_2$ is consistent with $\mathrm{PSPACE}\not\subseteq\mathrm{P/poly}$. For PSPACE they give conditional
answers, for instance consistency if $\mathrm{PSPACE}\not\subseteq\mathrm P^{\mathrm{NP}}_{tt}$ (their Prop. 7.2(a)).

**Trivial baseline (folklore).** By IP = PSPACE (Lund–Fortnow–Karloff–Nisan 1992; Shamir 1992) and the argument of
Babai–Fortnow–Lund (1991), $\mathrm{PSPACE}\subseteq\mathrm{P/poly}$ implies $\mathrm{PSPACE}=\mathrm{MA}$. If
$\mathrm{PSPACE}\not\subseteq\mathrm{P/poly}$ is *true*, then every sound theory is consistent with it. So a
feasible proof of PSPACE ⊆ P/poly gives PSPACE ⊆ P/poly, hence PSPACE = MA, for free. The point of Theorem A is to go
from MA to **BPP**, using the proof.

**Known ingredients.** KPT witnessing (Krajíček–Pudlák–Takeuti 1991) turns a PV₁-proof of a
$\forall\exists\forall$ sentence with an open matrix into a constant-round polynomial-time "student" that wins against
every teacher who answers with genuine counterexamples. Carmosino–Kabanets–Kolokolova–Oliveira (ECCC TR21-095, 2021;
"CKKO21") develop this into learning algorithms, and their Remark 3.23 recalls the route of
Fortnow–Klivans (2009) and Klivans–Kothari–Oliveira (2013) from an exact learner for a self-correctable,
downward self-reducible PSPACE-complete function to PSPACE ⊆ BPP. An expert may well regard the BPP half below as an
expected combination of these tools for a sentence chosen to fit them. We make no stronger claim (§7).

## 2. The local-check sentence $\mathrm{ID}^c$ (paper layer)

The natural matrix "$C(x)=L(x)$" for a PSPACE-complete $L$ is not an open PV formula. $\mathrm{ID}^c$ replaces it by
locally checkable constraints on circuits for Shen's arithmetisation of TQBF.

* **Parameters.** For a length parameter $y$ with $N:=|y|\ge2$: $q(N)$ is the least prime in $[N^4,2N^4]$ (with a
  fallback value 2 if none is found, which never happens in $\mathbb N$); field elements are written in
  $\nu(N)=|2N^4|+1$ bits; $D(N)=5N$; $M(N)=N(N+3)/2+1$.
* **QBFs.** A well-formed code $\Psi$ of length $N$ is a prenex 3-CNF QBF $Q_1x_1\cdots Q_nx_n\,\varphi$ in a fixed
  binary format with $n\ge1$.
* **Arithmetisation (Shen 1992).** There are $m(\Psi)=1+n+n(n+1)/2\le M(N)$ levels. The innermost polynomial
  $p_m=A_\varphi$ is the usual arithmetisation of the CNF. Each level $i<m$ has an operator
  $\mathrm{Op}_i\in\{L,\forall,\exists\}$ acting on a variable $x_{j_i}$:
  $p_i(z)=\mathrm{Op}_i\bigl(z,p_{i+1}(z[j_i{:=}0]),p_{i+1}(z[j_i{:=}1])\bigr)$, with
  $\mathrm{Op}_L(z,a,b)=(1-z_j)a+z_jb$, $\mathrm{Op}_\forall(z,a,b)=ab$ and $\mathrm{Op}_\exists(z,a,b)=1-(1-a)(1-b)$. The
  schedule linearises all variables, and then, for $k=n,\dots,1$, applies the quantifier on $x_k$ followed by
  linearising $x_1,\dots,x_{k-1}$. Over $\mathbb F_q$, $p_1$ is the constant truth value $[\![\Psi]\!]$.
* **Degree (Lemma 1.1).** Every $p_i$ has total degree $\le\max(3s,2n)\le D$, where $s$ is the number of clauses.
* **Candidates.** $\vec C=(C_1,\dots,C_{M(N)})$ is a tuple of Boolean circuits. $C_i$ maps $(\Psi,z)$, with
  $z\in\mathbb F_q^N$, to a field element. $\mathrm{Wf}_c(y,\vec C)$ says the tuple is well formed with total code length
  $\le N^c$.
* **Checks.** A check index $w$ names one of four checks:
  (a) base, $C_m(\Psi,z)=A_\varphi(z)$;
  (b) recursion at a point, $C_i(\Psi,z)=\mathrm{Op}_i(z,C_{i+1}(\Psi,z[j_i{:=}0]),C_{i+1}(\Psi,z[j_i{:=}1]))$;
  (c) exact low degree on a whole line, i.e. $t\mapsto C_i(\Psi,u+tv)$, evaluated at all $q$ points, is a polynomial of
  degree $\le D$;
  (d) output, $C_1(\Psi,\vec0)\in\{0,1\}$.
  $\mathrm{Chk}(y,\vec C,w)$ evaluates the named check, and every malformed index passes.
* **Sentence.** With $\varphi^c_{\mathrm{ID}}:=\mathrm{Wf}_c\wedge\mathrm{Chk}=1$ (an open PV formula) and terms
  $t_c(y)\ge2^{|y|^c}$, $s_{\mathrm{ID}}(y)=2^{32|y|^2}$:
  $$\mathrm{ID}^c:\equiv\forall y\,\bigl(|y|>1\to\exists\vec C\le t_c(y)\ \forall w\le s_{\mathrm{ID}}(y)\ \varphi^c_{\mathrm{ID}}(y,\vec C,w)\bigr).$$

The bit-level encodings (sequence coding, circuit codes, index formats) are fixed in the author's working notes and
are not reproduced here. Only the properties above are used.

**Proposition 1.2.** (1) *Rigidity:* if $\vec C$ is well formed and passes every check, then $C_i(\Psi,\cdot)=p_i^\Psi$
for all $\Psi,i$; in particular $C_1(\Psi,\vec0)=[\![\Psi]\!]$. (2) In $\mathbb N$, $\exists c\,\mathrm{ID}^c$ holds iff
$\mathrm{PSPACE}\subseteq\mathrm{P/poly}$. (3) $\mathrm{PV}_1\vdash\mathrm{ID}^c\to\mathrm{ID}^{c'}$ for $c\le c'$.

*Proof sketch.* (1) Downward induction on $i$, using (a) and then (b) at every point. (2) "⇐": the map
$(\Psi,i,z)\mapsto p_i^\Psi(z)$ is computable in polynomial space, so it has polynomial-size circuits; the true polynomials
pass (c) by Lemma 1.1 and pass (d) because $p_1\in\{0,1\}$. "⇒": by (1), $C_1(\cdot,\vec0)$ decides TQBF. (3) The same
$\vec C$ works. $\square$

## 3. The Teacher-Simulation Lemma (paper layer)

Fix $N\ge3$ (so $q\ge2D+1$), a well-formed $\vec C$ and a well-formed $\Psi$ of length $N$. Write
$f_i=C_i(\Psi,\cdot)$, $p_i=p_i^\Psi$ and $\delta_i=\Pr_z[f_i(z)\ne p_i(z)]$.

**Lemma 2.1 (random line through a fixed point).** Let $P$ have total degree $\le D$,
$\delta=\Pr_x[f(x)\ne P(x)]$, and fix any $y$ with $f(y)\ne P(y)$. For uniform $v$ the line $t\mapsto y+tv$ passes check
(c) with probability $\le(q-1)\delta/(q-D-1)\le2\delta$.

*Proof.* For $t\ne0$ the point $y+tv$ is uniform, so the expected number of disagreements with $P$ on the line is
$(q-1)\delta$. If the line passes, $f$ restricted to it equals a polynomial $h$ of degree $\le D$ with
$h(0)=f(y)\ne P(y)$. So $h-P|_{\text{line}}$ is a nonzero polynomial of degree $\le D$, and the line has at least
$q-D-1$ disagreements. Markov's inequality gives the bound. $\square$

**Lemma 2.2 (one step).** If $f_i(z)\ne p_i(z)$, then the test "check (b) at $(i,z)$, plus check (c) at level $i+1$ on
independent random lines through the two derived points" passes with probability $\le2\delta_{i+1}$. (If (b) passes,
then some derived point is wrong for $f_{i+1}$; apply Lemma 2.1 to it.)

**Theorem 2.4 (Teacher-Simulation Lemma).** There is a randomised procedure TS$(N,\vec C,\Psi)$, running in time
polynomial in $N$ and $|\vec C|$, that outputs either (1) a check index $w$, or (2) a bit $b$, such that:
(1) every output $w$ is a genuine counterexample, $w\le s_{\mathrm{ID}}$ and $\neg\varphi^c_{\mathrm{ID}}(N,\vec C,w)$,
with certainty; (2) $\Pr[\text{output (2) with }b\ne[\![\Psi]\!]]\le2^{-N}$; (3) if $\vec C$ has no counterexample, TS
outputs (2) with $b=[\![\Psi]\!]$.

*Proof sketch.* TS checks well-formedness and check (d). It then repeats $T=8N$ times a base test, level tests for
$i=m-1,\dots,2$ (Lemma 2.2 at a uniform $z$) and a final test (Lemma 2.2 at $(1,\vec0)$). It outputs the first failing
index; if no check fails, it outputs $C_1(\Psi,\vec0)$. If that value is wrong, some test fails with probability $\ge1/8$:
otherwise, by induction, $\delta_i<1/4$ for all $i\ge2$, and then the final test passes with probability $<1/2$, a
contradiction. Over $8N$ rounds this gives error $\le(7/8)^{8N}$. Truncated rejection sampling of field elements adds
at most $24N^4\cdot2^{-4N}$, by coupling with an ideal sampler and a union bound. The total is $\le2^{-N}$ for $N\ge8$, and
smaller $N$ are handled by brute force. $\square$

No low-degree test is needed. The comparison polynomial at level $i+1$ is the *true* $p_{i+1}$, and the exact
full-line check (c) turns an error at a non-random point into a violated local check.

## 4. Theorem A\* for PV₁ (paper layer)

**Fact 3.1 (KPT for PV₁; Krajíček–Pudlák–Takeuti 1991).** If $\mathrm{PV}_1\vdash\forall y\,\exists C\le t\,\forall w\le
s\,\theta$ with $\theta$ open, then there are $k$ and PV functions $g_1,\dots,g_k$ such that for all
$y,w_1,\dots,w_k$ some $j\le k$ has $\theta'(y,g_j(y,w_1,\dots,w_{j-1}),w_j)$, where
$\theta'(y,C,w):=C\le t\wedge(w\le s\to\theta)$.

**Theorem A (BPP part, PV₁).** If $\mathrm{PV}_1\vdash\mathrm{ID}^c$, then $\mathrm{TQBF}\in\mathrm{BPP}$.

*Proof.* On input $\Psi$ of length $N$ put $y_N=1^N$. Propose $\vec C_1=g_1(y_N)$. If $\vec C_1>t_c$, answer $w_1=0$;
otherwise run TS. If TS returns a counterexample $w_1$, propose $\vec C_2=g_2(y_N,w_1)$, and so on; as soon as TS
returns a bit, output that bit and stop. Every answer given to the student is genuine (the answer $0$ to an
oversized proposal trivially, and a counterexample from TS by Theorem 2.4(1)), so the disjuncts of Fact 3.1 for the
refuted rounds are false. Hence it is impossible that all $k$ rounds return a genuine
counterexample, and the run outputs a bit within $k$ rounds. The run may stop early: the candidate $\vec C_j$ on which
TS returns a bit need not pass every check, since TS may have missed a counterexample to it. What matters is only the
bit. The output is wrong only if, in some round $j\le k$, TS returns a bit $b\ne[\![\Psi]\!]$. Given the history
of the earlier rounds (which fixes $\vec C_j$), TS uses fresh coins, so by Theorem 2.4(2) this has conditional
probability $\le2^{-N}$. Summing these conditional errors over the at most $k$ rounds bounds the error by
$k\,2^{-N}$. $\square$

**Theorem B′ (Boolean hierarchy, PV₁).** If $\mathrm{PV}_1\vdash\mathrm{ID}^c$, then TQBF is decided in polynomial time with
$2k-2$ non-adaptive NP queries, so $\mathrm{PSPACE}\subseteq\mathrm{BH}$. This is the PSPACE analogue of Cook–Krajíček
(2007), Thm 3.5.

*Proof.* A *chain* is a sequence $w_1,\dots,w_j$ with $w_i\le s$ and $\neg\theta'(y_N,\vec C_i,w_i)$ for $i\le j$, where
$\vec C_i=g_i(y_N,w_{<i})$. Being a chain is decidable in polynomial time, and by Fact 3.1 no chain has length $k$. Let
$j^*$ be the maximal chain length. After *every* chain of length $j^*$, the next proposal is good (otherwise the chain
could be extended), and by rigidity it outputs $[\![\Psi]\!]$ at $(\Psi,\vec0)$. Ask in parallel
$A_j$ = "a chain of length $j$ exists" ($1\le j<k$) and $B_j$ = "some chain of length $j$ is followed by a
well-formed proposal whose first component outputs 1 at $(\Psi,\vec0)$" ($0\le j<k$). Output $B_{j^*}$, where
$j^*=\max\{j:A_j\}$. $\square$

**Theorem A\* (PV₁ version).** If $\mathrm{PV}_1\vdash\mathrm{ID}^c$ for some $c$, then
$\mathrm{PSPACE}\subseteq\mathrm{BPP}\cap\mathrm{BH}$.

(For $S^1_2$ the analogous statement is $\mathrm{PSPACE}\subseteq\mathrm{BPP}\cap\mathrm P^{\mathrm{NP}}_{tt}$. Its BPP half
needs an every-oracle form of relativised Buss witnessing, and its $\mathrm P^{\mathrm{NP}}_{tt}$ half is AM26's
Prop. 7.2(a) argument. The $S^1_2$ version is not part of this release.)

**Corollary 1′ (PV₁).** If $\mathrm{PSPACE}\not\subseteq\mathrm{BPP}\cap\mathrm{BH}$, then
$\mathrm{PV}_1\cup\{\neg\mathrm{ID}^c:c\in\mathbb N\}$ is consistent. (By compactness and monotonicity, Prop. 1.2(3).)
Compared with the trivial baseline and the BH argument alone, the only new case is
$\mathrm{PSPACE}\subseteq\mathrm{P/poly}\cap\mathrm{BH}$ with $\mathrm{PSPACE}\not\subseteq\mathrm{BPP}$. Corollary 1′
concerns the sentence $\mathrm{ID}^c$, which was chosen so that counterexamples can be found efficiently. It does not
answer AM26's question, which is about their own formalisation.

## 5. The Lean formalisation of the BPP half (Lean layer)

The Lean development builds on cslib-frontier (commit `2d2ad40`), a community extension of CSLib with Mathlib. From
cslib-frontier it uses the definitions of polynomial-time computability, `PSPACE`, `BPP`, `PPoly` and Boolean circuits,
and three theorems: KPT witnessing for arbitrary universal first-order theories
(`kpt_student_teacher_witnessing_iff`), PSPACE-hardness of an "anchored" QBF-value language
(`anchoredLanguage_pspaceHard`), and an instance checker for that language with perfect completeness and soundness error
$\le1/3$ (`exists_checker_anchoredLanguage`). All three are proved in cslib-frontier with only the standard axioms.

### 5.1 The theory

`pvLang` is the first-order language whose $n$-ary function symbols are *all* polynomial-time functions
$(\{0,1\}^*)^n\to\{0,1\}^*$, interpreted in the standard structure of binary words. `pvTrue` is the set of all universal
sentences of `pvLang` true in that structure. This is Krajíček's theory $T_{\mathrm{PV}}$ (arXiv:2004.11582). Every
`pvLang` term denotes a polynomial-time function (`term_polytime`). Every universal theory in this language that is true in
the standard model is contained in `pvTrue` (`subset_pvTrue`), so its semantic consequences are consequences of
`pvTrue` (`pvTrue_models_of_subset`). A formalisation of PV₁ whose symbols are interpreted by their intended
polynomial-time functions is such a theory, but **PV₁ itself, its proof system and this interpretation are not
formalised.** The hypothesis of the main theorem is semantic consequence, `pvTrue ⊨ σ`.

### 5.2 The sentence $\varphi_c$

For a checker $(q,\mathrm{chk})$, polynomial-time maps $r,r'$ and $c\in\mathbb N$, `psiOk q chk r r' c x C z` is the
following polynomial-time Boolean function. Decode $C$ as a pair of circuit codes $(w_1,w_2)$ and $z$ as a pair $(y,\rho)$.
The function is true iff $|y|\ne|x|$, or all of the following hold:
(a) $|w_1|,|w_2|\le|x|^c+c$;
(b) $w_1$ accepts $r(y)$ or $w_2$ accepts $r'(y)$;
(c) whenever $w_1$ accepts $r(y)$, $\mathrm{chk}$ accepts $(r(y),w_1)$ on the coins $\rho$, truncated or padded to exactly
$q(|r(y)|)$ bits, and likewise for $w_2$ and $r'(y)$.
`phi` is the atomic `pvLang` formula `psi(x, C, z) = [true]`, where `psi` is a single ternary function symbol, and the
sentence is $\forall x\,\exists C\,\forall z\,\varphi_c$.

The universal variable $z$ contains the checker's coins. A counterexample is therefore an input $y$ together with coin
strings on which the checker rejects the circuit's claimed answer, or a violation of (a) or (b). This plays the role of a
violated local check in $\mathrm{ID}^c$. A teacher can find one by random sampling, and the soundness of the checker
replaces the Teacher-Simulation Lemma.

### 5.3 The main theorem

`PspaceBridge.Stage3.pspace_bridge_final` states that there are a polynomial $q$ and a polynomial-time checker
$\mathrm{chk}$ for `anchoredLanguage` such that:
* *(completeness)* for every word $y$ in the language and every circuit $C$ that computes the language at length $|y|$,
  $\mathrm{chk}$ accepts $(y,\mathrm{code}(C))$ on every coin string of length $q(|y|)$;
* *(soundness)* for every word $y$ outside the language and every string $w$, at most a third of the coin strings make
  $\mathrm{chk}$ accept $(y,w)$;
* for every $A\in\mathrm{PSPACE}$ there are polynomial-time reductions $r$ of $A$ and $r'$ of its complement to the
  language, with output lengths given by polynomials $P(|y|)$ and $P'(|y|)$, such that:
  1. *(converse)* if $\forall x\exists C\forall z\,\varphi_c$ is true in the standard model, then for every $n$ there are
     circuit codes of length $\le n^c+c$ deciding $A$ (through $r$) and its complement (through $r'$) on all inputs of
     length $n$;
  2. *(truth)* if the anchored language has circuits whose codes have length $\le m^d+d$, in particular if it is in
     cslib-frontier's `PPoly`, then $\forall x\exists C\forall z\,\varphi_c$ is true in the standard model for some $c$;
  3. *(witnessing)* for every $c$, if $\mathtt{pvTrue}\models\forall x\exists C\forall z\,\varphi_c$, then $A\in\mathrm{BPP}$.

Items 1 and 2 show that $\varphi_c$ really expresses a circuit upper bound. The hypothesis of item 3 is not of an
impossible form. For example, if P = PSPACE, then a polynomial-time function $g$ can output correct circuit codes from
$|x|$. The universal sentence $\forall x\forall z\,\psi(x,g(x),z)=[\mathrm{true}]$ is then true (by completeness of the
checker), so it belongs to `pvTrue`, and it implies the hypothesis. This remark is a paper argument and is not
formalised.

### 5.4 Proof of item 3

KPT (`pv_kpt_polytime`) gives $k\ge1$ polynomial-time student functions $f_0,\dots,f_{k-1}$. The verifier, on input
$y_0$ and random string $R$, splits $R$ into $k(k+1)$ blocks, each of length $B(|y_0|)\ge q(|r(y_0)|),q(|r'(y_0)|)$. In
round $j$ it proposes $C_j=f_j(y_0,z_{<j})$ and tests $T=k+1$ fresh blocks. A block $b$ with
`psiOk y₀ C_j (y₀, b) = false` is a genuine counterexample $z_j$. If no block of the round rejects, the round outputs the
answer of $w_1$ on $r(y_0)$. By the KPT winning property some round decides. A wrong output requires that the checked
word lies outside the language while all $T$ blocks of the deciding round accept. Round $j$'s word depends only on earlier
blocks, so each round contributes probability $\le3^{-T}$, and the total error is $\le k\cdot3^{-(k+1)}\le1/3$.

### 5.5 How the Lean theorem relates to Theorem A\* (PV₁)

| Aspect | Theorem A\* (PV₁), paper layer | `pspace_bridge_final`, Lean layer |
|---|---|---|
| Theory | PV₁, syntactic provability | `pvTrue` (all true universal sentences of `pvLang`), semantic consequence. Contains every true universal theory in this language, such as a standard interpretation of PV₁; that inclusion for PV₁ is not formalised |
| Sentence | $\mathrm{ID}^c$: Shen-arithmetisation circuits with checks (a)–(d) | $\varphi_c$: circuits for frontier's anchored QBF-value language and its complement, through reductions $r,r'$; the checker runs inside the matrix with its coins universally quantified |
| Relation of the sentence to PSPACE ⊆ P/poly | Prop. 1.2(2) (paper) | Items 1 and 2 (Lean), relative to the anchored language. Membership of the anchored language in PSPACE is not proved in cslib-frontier at the pinned commit, so item 2 assumes circuits for that language directly |
| Witnessing | KPT for PV₁ (cited) | cslib-frontier's KPT theorem for any universal theory (Lean) |
| Teacher | Teacher-Simulation Lemma (paper, §3) | Random sampling of coin blocks plus the checker's soundness (Lean) |
| Conclusion | PSPACE ⊆ BPP ∩ BH | $A\in\mathrm{BPP}$ for every $A\in\mathrm{PSPACE}$ (frontier's definitions); the BH part is not formalised |

Neither layer contains a translation between $\mathrm{ID}^c$ and $\varphi_c$, or between either sentence and AM26's
formalisation of PSPACE ⊆ P/poly.

## 6. What is not done

* No Lean formalisation of PV₁ as a proof system, of $\mathrm{ID}^c$, of the Teacher-Simulation Lemma, of Theorem B′
  (BH) or of Corollary 1′.
* No proof, on paper or in Lean, that PV₁-provability of AM26's formalisation of PSPACE ⊆ P/poly implies PV₁-provability
  of $\varphi_c$ or of $\mathrm{ID}^c$.
* The $S^1_2$ and APC₁ versions, and the transfer to AM26's formalisation, belong to the author's working notes. They
  are not claimed here.
* The paper layer has had AI-assisted adversarial audits only.

## 7. Related work

* KPT witnessing: Krajíček, Pudlák and Takeuti, *Ann. Pure Appl. Logic* 52 (1991). Student–teacher games for PV:
  Krajíček's books (1995, 2019). cslib-frontier formalises KPT for arbitrary universal theories in Lean.
* Learning from proofs of circuit upper bounds: Carmosino, Kabanets, Kolokolova and Oliveira, ECCC TR21-095 (2021),
  Thm 2.16/2.17/4.7 and Remark 3.23.
* Learners plus self-correctable, downward self-reducible PSPACE-complete functions give PSPACE ⊆ BPP: Fortnow and
  Klivans (2009); Klivans, Kothari and Oliveira (2013); the Trevisan–Vadhan language (2007).
* AM26 Prop. 7.2(a) ($\mathrm P^{\mathrm{NP}}_{tt}$) and Cook–Krajíček, *J. Symb. Logic* 72 (2007), Thm 3.5 (BH), as
  templates for the non-BPP halves.
* Krajíček, arXiv:2004.11582, for the true universal theory $T_{\mathrm{PV}}$ of polynomial-time algorithms.
* Carmosino, Gupta and Volkovich (ISAAC 2026), Cor. 8(2): an algebraic analogue of "self-testable arithmetised TQBF plus a
  reconstruction algorithm gives PSPACE = BPP", without bounded arithmetic.
* Arteche, Khaniki, Pich and Santhanam (arXiv:2405.02232): sum-check soundness formalised in bounded arithmetic, the
  nearest formal counterpart of the MA baseline.

We found no earlier statement of the form "a bounded-arithmetic proof of (a formalisation of) PSPACE ⊆ P/poly implies
PSPACE ⊆ BPP", and no earlier Lean formalisation of such a statement. An independent audit judged it likely that a
specialist would call the BPP half implicit in CKKO21 together with Klivans–Kothari–Oliveira. We therefore present the
Lean theorem as a machine-checked version of an argument whose method is standard. We do not claim priority for the
method.

## References

* A. Atserias, M. Müller. From Gödel incompleteness to the consistency of circuit lower bounds. arXiv:2604.25251, 2026.
* L. Babai, L. Fortnow, C. Lund. Non-deterministic exponential time has two-prover interactive protocols. *Comput. Complexity* 1, 1991.
* S. Buss. *Bounded Arithmetic*. Bibliopolis, 1986.
* M. Carmosino, V. Kabanets, A. Kolokolova, I. C. Oliveira. Learn-uniform circuit lower bounds and provability in bounded arithmetic. FOCS 2021; ECCC TR21-095.
* S. Cook. Feasibly constructive proofs and the propositional calculus. STOC 1975.
* S. Cook, J. Krajíček. Consequences of the provability of NP ⊆ P/poly. *J. Symb. Logic* 72(4), 2007.
* L. Fortnow, A. Klivans. Efficient learning algorithms yield circuit lower bounds. *J. Comput. Syst. Sci.* 75(1), 2009.
* A. Klivans, P. Kothari, I. C. Oliveira. Constructing hard functions using learning algorithms. CCC 2013.
* J. Krajíček. Small circuits and dual weak PHP in the universal theory of p-time algorithms. arXiv:2004.11582, 2020.
* J. Krajíček, P. Pudlák, G. Takeuti. Bounded arithmetic and the polynomial hierarchy. *Ann. Pure Appl. Logic* 52, 1991.
* C. Lund, L. Fortnow, H. Karloff, N. Nisan. Algebraic methods for interactive proof systems. *J. ACM* 39(4), 1992.
* A. Shamir. IP = PSPACE. *J. ACM* 39(4), 1992.
* A. Shen. IP = PSPACE: simplified proof. *J. ACM* 39(4), 1992.
* L. Trevisan, S. Vadhan. Pseudorandomness and average-case complexity via uniform reductions. *Comput. Complexity* 16, 2007.
* cslib-frontier, https://github.com/cslib-community/cslib-frontier (Apache-2.0), commit 2d2ad40aa0308ba5c722f5836084ebbb0fa905b1.
