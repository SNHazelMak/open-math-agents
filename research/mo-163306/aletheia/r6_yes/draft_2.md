# MO 163306, round 6, YES track (construction): draft 2

**Status: no witness found. I do not claim the question is solved.**

Draft 2 fixes every issue raised in `review_1.md` and adds two new results.

* **Theorem 8 (descent).** Let $(P,M,N)$ be a Case-2 triple with $M\cong N$. If the three groups $H_i=M\cap G_i$
  are pairwise isomorphic, then $N$ is itself a witness, of order $|P|/4$. No hypothesis on the $G_i$ is needed. In
  particular, **a witness of minimal order admits no cycling automorphism stabilising $M$.** Every "fixed-kernel
  symmetric" construction is therefore a lift of a witness four times smaller, and any such witness has
  $|P|\ge4096$. This subsumes round 5's Corollary 3, draft 1's Corollary 5 (in the minimal setting), the reviewer's
  conditional descent, and the split $D\rtimes(C_4\times A_4)$ family of any size.
* **Proposition 10 (the case $C_D(\sigma)=D$).** If a cycling automorphism of 3-power order fixes $M$ and
  centralises $D$, then $P=N\circ_u Q_8$ and $M=D\circ_uQ_8$ for a central involution $u\in D\setminus N'$.

The best evaluator score this round is still **10**. That file is a negative control outside the evaluator's scope;
the round-4 best of 77.5 is not improved. All files are in `aletheia/r6_yes/`.

Notation is as in `CONTEXT.md`: $(P,M,N)$ is in Case 2, $D=M\cap N$, $P/D\cong C_4\times C_2^2$, $N/D\cong C_4$ and
$M/D\cong C_2^2$. A *cycling automorphism* is $\tau\in\operatorname{Aut}P$ with $\tau(N)=N$ that induces an element of
order 3 on $P/N\cong C_2^2$. Write $h(T,X)=|\operatorname{Hom}(T,X)|$, $i(T,X)$ for the number of injective
homomorphisms, and $c_k(X)=h(C_{2^k},X)$.

### Responses to review_1

| review issue | action in draft 2 |
|---|---|
| 1 (statements made for $\tau$ instead of $\sigma=\tau^r$) | Every statement is now made for the 3-part $\sigma$. The phrase "abelian subgroup containing $D_0$" is deleted. |
| 2 (the 13 order-64 pairs violate Theorem 4) | Accepted and proved (Theorem 6). The pairs are withdrawn as targets; see Proposition 7. |
| 3 ($Q_8^m$ example; $[D,\sigma]$ fixed-point-free) | Retracted. Fixed-point-freeness is not a consequence of coprime action, and $Q_8^m$ admits no fixed-point-free automorphism. |
| 4 (orbit length of a moved $M$) | Corrected in §5: the orbit has length 3 only when $D$ is $\tau$-invariant (round 5, Proposition 4). |
| 5 (census bookkeeping, negative control) | Corrected in §4. |

---

## 1. Reduction to a 3-element; coprime action

### Lemma 1 (3-part)
Let $\tau$ be cycling with $|\tau|=3^br$, $3\nmid r$, and put $\sigma=\tau^r$. Then $\sigma$ is cycling of order $3^b$
and stabilises every subgroup that $\tau$ stabilises.

*Proof.* The image of $\tau$ in $\operatorname{Aut}(P/N)\cong S_3$ has order 3, so the image of $\tau^r$ has order
$3/\gcd(3,r)=3$. The rest is clear. $\square$

**Warning (review issue 1).** Only $C_X(\tau)\le C_X(\sigma)$ holds. For example, take $P=Q_8\times C_4\times V_4$ with
$D=Q_8$, and $\tau$ acting by conjugation by $i$ on $Q_8$, by inversion on $C_4$, and by a 3-cycle on $V_4^\#$. Then
$|\tau|=6$, $C_D(\tau)=C_4$ and $C_D(\tau^2)=Q_8$ (`review_1.out`, line 1–2). All statements below concern $\sigma$.

### Lemma 2 (fixed points)
Let $\sigma$ be cycling of 3-power order with $\sigma(M)=M$. Then:
1. $\sigma(D)=D$, $C_P(\sigma)\le N$, and $C_M(\sigma)=C_D(\sigma)=:D_0$.
2. $C:=C_N(\sigma)=C_P(\sigma)$ satisfies $C\cap D=D_0$ and $C/D_0\cong C_4$.

*Proof.* We use the following direct fact. **(★)** If a 3-group $A$ acts on a 2-group $G$ and stabilises a normal
subgroup $L$, then $C_{G/L}(A)=C_G(A)L/L$. Indeed, an $A$-invariant coset $xL$ has $|L|$ elements, a number prime to
3, so some $A$-orbit in it has length 1; that orbit is a fixed point.

$\sigma(D)=\sigma(M)\cap\sigma(N)=D$. An element of order 3 in $GL_2(2)$ has characteristic polynomial $x^2+x+1$, so
it fixes no non-zero vector. By (★) with $L=N$, $C_P(\sigma)N/N=1$, so $C_P(\sigma)\le N$ and
$C_M(\sigma)\le M\cap N=D$. Next, $\operatorname{Aut}(N/D)\cong C_2$, so $\sigma$ acts trivially on $N/D$, and (★) with
$L=D$ gives $C_N(\sigma)D=N$. Hence $C/(C\cap D)\cong N/D\cong C_4$, and $C\cap D=C_D(\sigma)=D_0$. $\square$

### Lemma 3 (orbit counting)
If a 3-group $A$ acts on a finite set $X$, then $|X|\equiv|X^A|\pmod 3$. *Proof.* Every orbit that is not a
fixed point has length divisible by 3. $\square$

## 2. Hom congruences for fixed-kernel symmetric constructions

### Theorem 4
Let $(P,M,N)$ be Case 2 with $M\cong N$, and let $\sigma$ be cycling of 3-power order with $\sigma(M)=M$. Let $C$
and $D_0$ be as in Lemma 2. Then for every finitely generated group $\Gamma$,
$$h(\Gamma,C)\equiv h(\Gamma,D_0)\pmod 3 .$$

*Proof.* $\langle\sigma\rangle$ acts on the finite set $\operatorname{Hom}(\Gamma,M)$ by $\varphi\mapsto\sigma\circ\varphi$.
Its fixed points are exactly the maps into $C_M(\sigma)=D_0$. Lemma 3 gives $h(\Gamma,M)\equiv h(\Gamma,D_0)$, and in
the same way $h(\Gamma,N)\equiv h(\Gamma,C)$. Finally $h(\Gamma,M)=h(\Gamma,N)$. $\square$

### Corollary 5
In Theorem 4, $D_0=C_D(\sigma)$ is nonabelian.

*Proof (unchanged from draft 1).* Choose $a\in C$ mapping to a generator of $C/D_0\cong C_4$. Let $j\ge1$ be least
with $i_j(a^2):=\#\{x\in D_0a^2:x^{2^j}=1\}>0$. Elements of $D_0a^{\pm1}$ have image of order 4, and their squares
lie in $D_0a^2$. Hence $D_0a^{\pm1}$ contains no solution of $x^{2^j}=1$, and $c_j(C)-c_j(D_0)=i_j(a^2)>0$. If $D_0$
were abelian, the solutions in $D_0a^2$ would form a non-empty fibre of a homomorphism (round 5, Lemma 1), so their
number would be a power of 2. That contradicts Theorem 4 with $\Gamma=C_{2^j}$. $\square$

### Theorem 6 (automorphism divisibility; review_1)
In Theorem 4, $3$ divides $|\operatorname{Aut}C|$.

*Proof.* For finite groups $T$ and $X$, sorting homomorphisms by their kernels gives
$h(T,X)=\sum_{L\trianglelefteq T}i(T/L,X)$. By Theorem 4, $h(T,C)\equiv h(T,D_0)$ for every finite $T$. Induction
on $|T|$ (subtract the terms with $L\ne1$; the base $T=1$ is trivial) gives $i(T,C)\equiv i(T,D_0)\pmod 3$ for every
finite $T$. Take $T=C$. Then $i(C,C)=|\operatorname{Aut}C|$, while $i(C,D_0)=0$ because $|C|=4|D_0|$. $\square$

**Remark (a 3-reduced core).** The same argument shows the following. If $h(T,X)\equiv h(T,Y)\pmod 3$ for all
finite $T$, and $3\nmid|\operatorname{Aut}X|\cdot|\operatorname{Aut}Y|$, then $X\cong Y$. Indeed $i(X,Y)\equiv
|\operatorname{Aut}X|\not\equiv0$, so $X$ embeds in $Y$, and symmetrically $Y$ embeds in $X$. Iterating
$X\mapsto C_X(\alpha)$ for $\alpha\in\operatorname{Aut}X$ of order 3 preserves $h(\cdot,X)\bmod 3$ (Lemma 3). So every
finite group $X$ has a well-defined *3-core* $r(X)$: the unique group, up to isomorphism, that is reached this way
and has $3\nmid|\operatorname{Aut}r(X)|$. Uniqueness follows from the previous sentence, because all such terminal
groups have the same $h(\cdot,\cdot)\bmod3$ as $X$.

### Proposition 7 (sieve on $(C,D_0)$)
A pair $(C,D_0)$ with $D_0\trianglelefteq C$, $C/D_0\cong C_4$ is *admissible* if it satisfies the congruences of
Theorem 4 for $\Gamma=C_{2^a}\times C_{2^b}$ ($a,b\ge0$) and Theorem 6. There are no admissible pairs with $|C|\le128$.

*Evidence.* `review_1.g` (output `review_1.out`) gives the counts [kernels, power-count survivors,
commuting-pair survivors, $3\mid|\operatorname{Aut}C|$]:
$(19,0,0,0)$, $(97,4,0,0)$, $(653,35,13,0)$ and $(5975+48,553,128,0)$ at $|C|=16,32,64,128$. These are complete over
all SmallGroups ids. The order-$\le64$ power-count and commuting counts agree with my independent `sieve.g`
(`sieve_small.out`). The 13 order-64 survivors are $C\in\{\mathrm{SG}(64,67),\mathrm{SG}(64,91),\mathrm{SG}(64,199)\}$,
with $|\operatorname{Aut}C|=1024,512,4096$. **They violate Theorem 6 and are withdrawn as targets** (review issue 2),
as is $\mathrm{SG}(128,127)$ ($|\operatorname{Aut}|=512$). For $|C|\le8$, $D_0$ is abelian (Corollary 5).
The order-128 count was run by the reviewer; I did not re-run it, because of the time limit.

**Consequence.** $|C_D(\sigma)|\ge64$. Since $|D|\equiv|D_0|\pmod 3$ (Lemma 3) and $|D:D_0|$ is a power of 2,
$|D:D_0|$ is an even power of 2. So either $\sigma$ centralises $D$ (and then $N$, see Proposition 10), or
$|D|\ge256$ and $|P|\ge4096$.

## 3. New: descent, and the case $C_D(\sigma)=D$

### Theorem 8 (descent)
Let $(P,M,N)$ be a Case-2 triple with $M\cong N$. Put $H_i=M\cap G_i$ ($i=1,2,3$). These are the three subgroups
strictly between $D$ and $M$. If $H_1\cong H_2\cong H_3$, then for any isomorphism $\varphi:M\to N$ the triple
$$(P^\ast,M^\ast,N^\ast)=(N,\;D,\;\varphi(D))$$
is a witness, of order $|P|/4$. The hypothesis $G_1\cong G_2\cong G_3$ is **not** used.

*Proof.* $D\trianglelefteq N$ with $N/D\cong C_4$ (Case 2). $\varphi(D)\trianglelefteq\varphi(M)=N$ with
$N/\varphi(D)\cong M/D\cong C_2^2$. $M^\ast=D\cong\varphi(D)=N^\ast$ via $\varphi|_D$. Since $MN=P$, we have
$M/D=M/(M\cap N)\cong P/N$, and $G_i\mapsto G_i\cap M$ is a bijection from the three maximal subgroups containing $N$
onto the three subgroups strictly between $D$ and $M$. The three subgroups strictly between $N^\ast=\varphi(D)$ and
$P^\ast=N$ are the $\varphi(H_i)\cong H_i$, so they are pairwise isomorphic. Hence $(N,D,\varphi(D))$ satisfies every
condition of the problem. $\square$

### Corollary 9 (fixed-kernel symmetry is never minimal)
Suppose $(P,M,N)$ is Case 2 with $M\cong N$, and some $\beta\in\operatorname{Aut}M$ satisfies $\beta(D)=D$ and
induces an element of order 3 on $M/D$. This holds, for example, if a cycling $\tau\in\operatorname{Aut}P$ has
$\tau(M)=M$; take $\beta=\tau|_M$. Then $N$ is a witness of order $|P|/4$. Consequently:
1. a witness of minimal order admits **no** cycling automorphism stabilising $M$;
2. every witness with a cycling automorphism stabilising $M$ has $|P|\ge4\cdot1024=4096$, because there is no witness
   of order $\le512$ (`CONTEXT.md`, exhaustive);
3. in particular, the split family $D\rtimes(C_4\times A_4)$ of §4 (where $c$ fixes $M$) has no witness with
   $|D|\le128$, for **every** action, with no cap.

*Proof.* If $\tau(M)=M$ then $\tau(D)=\tau(M)\cap\tau(N)=D$, and $M/D\cong P/N$ is $\tau$-equivariant, so $\tau|_M$
induces order 3 on $M/D$. An element of order 3 of $GL_2(2)$ permutes the three lines cyclically. So
$H_1\cong H_2\cong H_3$, and Theorem 8 applies. (1)–(3) follow, since $|P|=16|D|$ in (3). $\square$

**Remarks.**
* Corollary 9(1) supersedes the reviewer's conditional descent: it needs no assumption on $|\operatorname{Aut}D_0|$.
  Theorem 4 and Theorem 6 remain useful as necessary conditions for non-minimal symmetric witnesses.
* Design consequence. A fixed-kernel symmetric construction of order $2^n$ can succeed only if a witness of order
  $2^{n-2}$ already exists. So the YES track should look for a **minimal** witness. Such a witness has no
  fixed-kernel cycling symmetry, and its $H_1,H_2,H_3$ are not all isomorphic.
* Theorem 4 is equivalent to $r(C)\cong r(D_0)$. For finitely generated $\Gamma$, write
  $h(\Gamma,X)=\sum_L i(\Gamma/L,X)$, where $L$ runs over the finitely many normal subgroups with
  $|\Gamma/L|\le|X|$.
* Sanity check (`t10check.g`, `t10check.out`). Over all Case-2 triples with $M\cong N$ at orders 32 and 64
  (80 and 568 triples), the $H_i$ are **never** all isomorphic. They are always split 2+1, mirroring the
  2+1 split of the $G_i$ recorded in `CONTEXT.md`. Theorem 8 predicts "never", because there is no witness of order
  $\le16$. The order-128 pass hit the 580 s timeout before printing, so order 128 is **not** covered.

### Proposition 10 (classification when $\sigma$ centralises $D$)
Let $(P,M,N)$ be Case 2 with $M\cong N$, and let $\sigma$ be cycling of 3-power order with $\sigma(M)=M$ and
$C_D(\sigma)=D$. Then $\sigma$ centralises $N$. Moreover $X:=[M,\sigma]\cong Q_8$, $[X,N]=1$ and
$X\cap N=Z(X)=\langle u\rangle$ with $u\in D\cap Z(P)$, $u\notin N'$. Thus
$$P=N\circ_uQ_8,\qquad M=D\circ_uQ_8 .$$

*Proof.* By Lemma 2, $C=C_N(\sigma)$ has $|C|=4|D_0|=4|D|=|N|$, so $C=N$.

*Step 1.* For $x\in P$ and $n\in N$ we have $xnx^{-1}\in N$, so
$xnx^{-1}=\sigma(xnx^{-1})=\sigma(x)n\sigma(x)^{-1}$. Hence $x^{-1}\sigma(x)\in C_P(N)$, and
$X=[M,\sigma]\le E:=M\cap C_P(N)$.

*Step 2 (coprime action; Gorenstein, *Finite Groups*, Thm 5.3.5 and 5.3.6).* $M=C_M(\sigma)[M,\sigma]=DX$, and
$X=[X,\sigma]$. $X$ is normal in $M$ and $\sigma$-invariant. Now $P=MN=XN$ with $[X,N]=1$, so
$X/(X\cap N)\cong P/N\cong C_2^2$. Also $X\cap N\le C_P(N)\cap N=Z(N)$, $X\cap N\le Z(X)$, and $X\cap N\le D$ is
centralised by $\sigma$.

*Step 3.* $\Phi(X)\le X\cap N$. $V=X/\Phi(X)$ is an $\mathbb F_2\langle\sigma\rangle$-module with $[V,\sigma]=V$, so by
Fitting's lemma $C_V(\sigma)=0$. The subgroup $(X\cap N)/\Phi(X)$ is centralised, so $X\cap N=\Phi(X)$. Hence
$X=\langle a,b\rangle$ is 2-generated, $\Phi:=\Phi(X)$ is central, and $X$ has class $\le2$.

*Step 4.* Squaring induces a map $s:X/\Phi\to\Phi/\Phi^2$, $x\Phi\mapsto x^2\Phi^2$. It is well defined because
$(xf)^2=x^2f^2$ for $f\in\Phi$. It commutes with $\sigma$, and $\sigma$ is trivial on $\Phi$, so $s$ is constant on
the single $\sigma$-orbit $\{a,b,ab\}\Phi$ (choose $b\equiv\sigma(a)$). From $(ab)^2=a^2b^2[b,a]$ we get
$[b,a]\equiv a^{-2}\pmod{\Phi^2}$. Also $\Phi=X^2X'=\langle a^2,b^2,[a,b]\rangle\Phi^2$, and $\Phi^2=\Phi(\Phi)$ because
$\Phi$ is abelian. By the Burnside basis theorem $\Phi=\langle a^2\rangle=\langle[b,a]\rangle$. But
$[b,a]^2=[b^2,a]=1$, so $|\Phi|\le2$. If $\Phi=1$ then $X\cong C_2^2$. Otherwise $a^2=b^2=[b,a]=u$ with $u^2=1$, and
$X\cong Q_8$.

*Step 5.* If $X\cong C_2^2$, then $X\cap N=1$, $P=N\times X$ and $M=D\times X$. So $M'=D'$; then $|N'|=|D'|$ and
$D'\le N'$ give $N'=D'$ and $P'=N'=M'$, which contradicts round 1, Theorem B ($|M'|<|P'|$). So $X\cong Q_8$, and
$X\cap N=\Phi(X)=\langle u\rangle$. Here $u\in D$ and $u$ is central in $N$ and in $X$, hence in $P=XN$. Finally
$P'=N'X'=N'\langle u\rangle$, so $u\in N'$ would give $P'=N'$, again contradicting Theorem B. $\square$

**Computation in this family (`q8cp.g`; `q8a.out` for $n\le32$, `q8b1.out`–`q8b3.out` for $n=64$ in three id
chunks; the $n=64$ part of `run_q8a.g` hit its timeout and was redone in those chunks).** For every nonabelian $D$ of order $n$ and every
central involution $u\in D$, form $M=D\circ_uQ_8$. Search for $C_4$-kernels $K$ of $M$ with $K\cong D$, then for
involutions $u_2\in Z(M)\cap K\setminus M'$ with $K\circ_{u_2}Q_8\cong M$. A hit would give the witness
$P=M\circ_{u_2}Q_8$ of order $16n$.

| $n$ | nonabelian $D$ | pairs $(D,u)$ | $C_4$-kernels of $M$ | kernels $\cong D$ | hits |
|---|---|---|---|---|---|
| 8 | 2 | 2 | 0 | 0 | 0 |
| 16 | 9 | 17 | 24 | 0 | 0 |
| 32 | 44 | 122 | 432 | 0 | 0 |
| 64 | 256 | 940 | 5,304 | 0 | 0 |

The first obstruction is that **no $C_4$-kernel of $D\circ Q_8$ is isomorphic to $D$**. For $n\le32$ this is forced by
Proposition 7: if $K\cong D$, then $(M,K)$ would be an admissible pair with $|M|\le128$, since $h(T,M)\equiv
h(T,D)=h(T,K)$. For $n=64$, Corollary 9(2) already excludes a hit ($|P|=1024<4096$), so the computation is a
consistency check rather than a search.

## 4. Split $C_4\times A_4$ family (corrected bookkeeping, review issue 5)

$S=D\rtimes_\rho(\langle z\rangle\times A_4)$, $P=D\rtimes(\langle z\rangle\times V)$, $N=D\rtimes\langle z\rangle$,
$M=D\rtimes V$. The element $c\in A_4$ of order 3 fixes $M$, $N$ and $D$ and cycles the lines of $V$. So this is a
fixed-kernel symmetric family, and **by Corollary 9(3) it contains no witness with $|D|\le128$, for any action**. For
larger $D$, any witness in it lifts a witness of order $4|D|\ge1024$.

The census of draft 1 is kept only as data. It covers $|D|=64$, the 24 nonabelian bases with
$3\mid|\operatorname{Aut}D|$, and a count-based cap of 60 actions per base. The logs `split_a.out` and `split_b.out`
contain 832 + 528 = 1,360 tested actions (`stats.homs`), with zero passes of the open-region filters. Ids 210–267
were not reached. The per-action obstructions in `diag.out` cover **364** actions on seven bases: $|M'|=|P'|$ (Theorem
B), or $|N'|=|P'|$ with $|M'|\ne|N'|$. `split.g` records exclusion types only in aggregate.

Lemma 7 (draft 1) still holds: $P'=D'[D,z][D,V]$, $N'=D'[D,z]$, $M'=D'[D,V]$, and if $c$ acts trivially on $D$ then
$V$ does too (the normal closure of $c$ in $A_4$ is $A_4$), so $P'=M'$, contradicting Theorem B.

**Evaluator.** `cand_split_64_138.g` scores `{"score":10,"summary":"d(P)>5 too many N","size":1024}`. It is a
**negative control**: $P^{ab}=C_2^5\times C_4$, $|P'|=8$, and its marked action has $|M'|=|N'|=|P'|=8$ and
$C_D(c)\cong C_2^2$. It is not a candidate in the open region. The evaluator stops at $d(P)>5$ before examining
markings.

## 5. Families and their exact obstructions

| family | status | obstruction |
|---|---|---|
| cycling $\tau$ with $\tau(M)=M$ (any $D$; includes split $C_4\times A_4$) | **never a minimal witness; none of order $<4096$** | Theorem 8 / Corollary 9 |
| same, necessary conditions on $C=C_N(\sigma)$, $D_0=C_D(\sigma)$ | proved | $r(C)\cong r(D_0)$ (Theorem 4); $D_0$ nonabelian; $3\mid|\operatorname{Aut}C|$; $|D_0|\ge64$ (Proposition 7) |
| same with $\sigma$ centralising $D$ | classified | $P=N\circ_uQ_8$ (Proposition 10); no $C_4$-kernel of $D\circ Q_8$ is $\cong D$ for $|D|\le64$ (computation) |
| any Case-2 triple with $M\cong N$ and $H_1\cong H_2\cong H_3$ | yields a witness $N$ of order $\lvert P\rvert/4$ | Theorem 8; never occurs at orders 32, 64 (order 128 not covered) |
| cycling $\tau$ with $\tau(D)=D$, $\tau(M)\ne M$ | open | $M$ has orbit length 3 (round 5, Proposition 4); Theorems 4 and 8 do not apply, since $\operatorname{Hom}(\Gamma,M)$ is not $\tau$-stable |
| cycling $\tau$ with $\tau(D)\ne D$ | open | the orbit of $M$ need not have length 3 (review issue 4: an automorphism of order 12 with an orbit of length 4); no constraint proved |
| no cycling symmetry, $d(M')\ge3$ | open | not attempted |

## 6. What is proved, what is missing

**Proved (computer-free):** Lemmas 1–3, Theorem 4, Corollary 5, Theorem 6, the 3-core remark, Theorem 8, Corollary
9(1), Proposition 10 and Lemma 7. Corollary 9(2)–(3) use only the exhaustive order-512 search recorded in
`CONTEXT.md`.

**Computational:** Proposition 7 (orders $\le64$ checked twice, order 128 by the reviewer's script), the $D\circ Q_8$
table, the $H_i$ sanity check, and the capped split census.

**Retracted from draft 1:** the 13 order-64 pairs and $\mathrm{SG}(128,127)$ as construction targets; the
$Q_8^m$ example; and the claim that the orbit of a moved $M$ has length 3 in general.

**Missing.** (a) A descent like Theorem 8 for a cycling $\tau$ that moves $M$; there only the triple
$M,\tau M,\tau^2M$ is stable. (b) Any construction of a minimal witness: by Theorem 8 it has no fixed-kernel cycling
symmetry, and its $H_i=M\cap G_i$ are not all isomorphic. In all small data the $H_i$ split 2+1, just like the
$G_i$. (c) The asymmetric region with $d(M')\ge3$. No witness has been found, and the question remains open.
