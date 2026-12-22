# mo-163306 · Aletheia round 1 · Track YES (construction) · draft 1

**Status: no witness found. Nothing below claims to settle the question.** What this draft contributes:

1. a symmetry principle, made rigorous (Lemmas 1–3), that produces explicit groups with $G_1\cong G_2\cong G_3$
   **and** $N$ in Case 2, for $|P|\ge 512$;
2. four new families built on it (F1–F4). They were tested for $M\cong N$: 625 groups $P$ of order 512–4096 in
   F1, F2 and F4, plus the complete F3 scan over $|P_0|\in\{16,32\}$. There were no hits, and no $(M,N)$ pair even
   agrees on five cheap invariants;
3. a proved obstruction (Lemma 4, Corollaries 5 and 6). In Case 2, if an automorphism stabilises $M$ and $N$ and
   cycles the three $G_i$, and $M'=N'$ (for example if $M$ is abelian), then $M\not\cong N$. This kills the most
   natural symmetric designs and explains part of the computational failure.

Notation as in `CONTEXT.md`: $D=M\cap N$, $P/M\cong C_4$, $P/N\cong C_2^2$, and $G_1,G_2,G_3$ are the maximal
subgroups of $P$ containing $N$. **Case 2** means $|P:D|=16$. Then $P/D\cong C_4\times C_2^2$, $MN=P$,
$M/D\cong C_2^2$ and $N/D\cong C_4$.

All files are in this directory: `fam1.g` to `fam4.g` (the searches), `sigsearch.g` (a first random attempt),
`cand_F1.g`, `cand_F2.g` and `cand_F3.g` (candidates in evaluator format), and the logs `run*.log`.

---

## 1. Symmetry principle

**Lemma 1 (cyclic symmetry gives $G_1\cong G_2\cong G_3$).** Let $\alpha\in\operatorname{Aut}(P)$ with
$\alpha(N)=N$, such that the automorphism $\bar\alpha$ induced on $P/N\cong C_2^2$ has order $3$. Then $\alpha$
permutes $G_1,G_2,G_3$ cyclically, so $G_1\cong G_2\cong G_3$.

*Proof.* The $G_i$ are the preimages of the three subgroups of order 2 of $V=P/N\cong\mathbb F_2^2$. An element of
order 3 in $\mathrm{GL}_2(\mathbb F_2)\cong S_3$ permutes the three nonzero vectors, hence the three lines, in a
3-cycle. Since $\alpha(N)=N$, $\alpha$ maps the preimage of a line $L$ to the preimage of $\bar\alpha(L)$. $\square$

**Lemma 2 ($\alpha$ fixes the Case-2 data).** In Case 2, suppose in addition that $\alpha(M)=M$. Then
$\alpha(D)=D$, and the natural isomorphism $M/D\to MN/N=P/N$ is $\alpha$-equivariant. So $\alpha$ permutes the three
subgroups strictly between $D$ and $M$ cyclically, and these are exactly the $M\cap G_i$.

*Proof.* $D=M\cap N$ is $\alpha$-stable. The map $mD\mapsto mN$ is an isomorphism because $MN=P$ and $M\cap N=D$,
and it commutes with $\alpha$. Lemma 1 applied through this isomorphism gives the cyclic permutation. Moreover
$M\cap G_i$ is the preimage of the line $G_i/N$ under $M\to P/N$. $\square$

**Lemma 3 (the four families carry such an $\alpha$).**

* **F1** (`fam1.g`). Let $X=\mathbb Z[\omega]/2^k$ with $\omega^2+\omega+1=0$, so $X\cong C_{2^k}^2$. Let
  $u\in X^\times$ with $u\equiv1\pmod 2$ and $u^{2^m}=1$, and put $P=X\rtimes_u\langle t\rangle$ with
  $t^{2^m}=1$ and $t$ acting by multiplication by $u$. Set $\alpha(x)=\omega x$ and $\alpha(t)=t$.
* **F2** (`fam2.g`). Let $\sigma$ be the automorphism of $F=F(t,a,b)$ with $t\mapsto t$, $a\mapsto b$,
  $b\mapsto(ab)^{-1}$; then $\sigma^3=1$. Fix a word $w\in F(a,b)$. Let $R$ be the $\sigma$-closure of
  $\{t^{2^m},\ a^{2^k},\ t^{-1}at\,w^{-1},\ w\,\sigma(w)\,\sigma^2(w)\}$, and let $P$ be the largest quotient of
  $F/\langle\!\langle R\rangle\!\rangle$ of 2-class $\le c$ (GAP `EpimorphismPGroup(F/R,2,c)`). The induced map
  of $\sigma$ on $P$ is $\alpha$.
* **F3** (`fam3.g`). Take any $P_0$ and $N_0\trianglelefteq P_0$ with $\pi:P_0\to V=P_0/N_0\cong C_2^2$, and let
  $s\in\mathrm{GL}(V)$ have order 3. Put $P=\{(p_1,p_2,p_3)\in P_0^3:\pi p_2=s\pi p_1,\ \pi p_3=s^2\pi p_1\}$,
  $N=N_0^3$ and $\alpha(p_1,p_2,p_3)=(p_2,p_3,p_1)$.
* **F4** (`fam4.g`, the Case-2 symmetrisation). Take a Case-2 configuration $(P_0,M_0,N_0)$ with
  $D_0=M_0\cap N_0$ and $\rho:P_0\to Q=P_0/D_0\cong C_4\times C_2^2$. Let $s\in\operatorname{Aut}Q$ fix the
  generator $x$ of $\rho(N_0)$ and cycle a basis $y_1\to y_2\to y_1y_2$ of $\rho(M_0)$. Then $P$ is the twisted
  triple fibre product over $Q$ (as in F3 with $\rho,s$), $N=$ the preimage of $\langle x\rangle$, and $\alpha$ is
  the shift. Here $|P|=|D_0|^3\cdot 16$.

In each family $\alpha$ is an automorphism of $P$, $\alpha(N)=N$, and $\alpha$ has order 3 on $P/N$. Hence
$G_1\cong G_2\cong G_3$ by Lemma 1.

*Proof.* **F1.** Multiplication by $\omega$ commutes with multiplication by $u$ in the commutative ring
$\mathbb Z[\omega]/2^k$, so $\alpha$ respects the semidirect-product relation $t x t^{-1}=ux$. Since
$u\equiv1\pmod 2$, we get $[X,t]=(u-1)X\subseteq 2X$. Hence $\Phi(P)=2X\langle t^2\rangle$,
$P/\Phi(P)\cong X/2X\times C_2$, and $N=\langle t\rangle\Phi(P)=2X\rtimes\langle t\rangle$ is $\alpha$-stable.
Also $P/N\cong X/2X=\mathbb F_4$, on which $\alpha$ acts as multiplication by $\omega$, of order 3.

**F2.** $\sigma(R)=R$, so $\sigma$ induces an automorphism of $F/\langle\!\langle R\rangle\!\rangle$. The kernel of
`EpimorphismPGroup(G,2,c)` is the $(c+1)$-st term $P_{c+1}(G)$ of the lower exponent-2 central series
($P_1=G$, $P_{i+1}=[P_i,G]P_i^2$). Each term is characteristic (see the GAP reference manual for
`EpimorphismPGroup`, and Huppert, *Endliche Gruppen I*, III.§1 for the series), so the automorphism descends to $P$.
The relators $t^{-1}at=w$, $t^{-1}bt=\sigma(w)$ and $t^{-1}(ab)^{-1}t=\sigma^2(w)$ are mutually consistent because
$w\sigma(w)\sigma^2(w)=1$ is imposed. Every tested $P$ has $d(P)=3$ (printed as `d=3` in `run3.log`), so
$\bar t,\bar a,\bar b$ form a basis of $P/\Phi(P)$. Then $N=\langle t\rangle\Phi(P)$ is $\alpha$-stable, and on
$P/N=\langle\bar a,\bar b\rangle$ the map $\alpha$ is $\bar a\mapsto\bar b\mapsto\bar a+\bar b$, of order 3.

**F3 and F4.** If $(p_1,p_2,p_3)\in P$, then $\pi p_3=s^2\pi p_1=s(\pi p_2)$ and $\pi p_1=s^3\pi p_1=s^2(\pi p_3)$
(using $s^3=1$), so $(p_2,p_3,p_1)\in P$. The shift is therefore a bijective homomorphism $P\to P$. In F3 it fixes
$N_0^3$, and on $P/N\cong V$ (via $p\mapsto \pi p_1$) it acts as $s$. In F4 the same holds with $\rho,Q$. The shift
induces $s$ on $P/D_0^3\cong Q$; since $s$ fixes $x$, $N$ is stable, and $s$ acts on $P/N\cong\langle y_1,y_2\rangle$
with order 3. $\square$

Lemma 1 was confirmed independently by the project evaluator, which compares 14 invariants of the three $G_i$:

| file | family | $\lvert P\rvert$ | evaluator score | Gmatch | MNmatch |
|---|---|---|---|---|---|
| `cand_F2.g` | F2, $w=a^5b^{-1}a^{-1}b^{-1}ab^2$, $k=4$, $m=2$, $c=5$ | 1024 | 80.71 | **1.0** | 0.571 |
| `cand_F1.g` | F1, $k=4$, $m=2$, $u=1+4\omega$ | 1024 | 67.86 | **1.0** | 0.286 |
| `cand_F3.g` | F3, $P_0=$ SmallGroup(32,2) | 2048 | 10 (evaluator refuses $d(P)>5$) | n/a | n/a |

So in these families the remaining condition is exactly **$M\cong N$ for some $C_4$-kernel $M$**.

---

## 2. A proved obstruction to the most natural symmetric designs

**Lemma 4 (distinguished line).** Let $A$ and $B$ be finite abelian 2-groups (written additively) with subgroups
$E\le A$ and $E'\le B$ such that $A/E\cong C_2^2$, $B/E'\cong C_4$, $A\cong B$ and $E\cong E'$. Then there is an
integer $k\ge1$ with $|A:E+\Omega_k(A)|=2$, where $\Omega_k(A)=\{x:2^kx=0\}$.

*Proof.* For an abelian group $X$ with subgroup $Y$, multiplication by $2^k$ is a surjection $X\to2^kX$ with kernel
$\Omega_k(X)$. It maps $Y$ onto $2^kY$, and the full preimage of $2^kY$ is $Y+\Omega_k(X)$. Hence
$$|2^kX:2^kY|=|X:Y+\Omega_k(X)|.\qquad(\ast)$$
Put $f_A(k)=|A:E+\Omega_k(A)|$ and $f_B(k)=|B:E'+\Omega_k(B)|$. By $(\ast)$, $f_A(k)=|2^kA|/|2^kE|$ and
$f_B(k)=|2^kB|/|2^kE'|$. Since $A\cong B$ and $E\cong E'$, we get $f_A=f_B$.

Now $f_B(0)=4$, and $f_B(k)=1$ for large $k$. Let $k_0\ge1$ be the least $k$ with $f_B(k)<4$. Then
$\Omega_{k_0-1}(B)\subseteq E'$. For $b\in\Omega_{k_0}(B)$ we have $2b\in\Omega_{k_0-1}(B)\subseteq E'$, so the
image of $b$ in $B/E'\cong C_4$ lies in $\Omega_1(C_4)$, which has order 2. So $(E'+\Omega_{k_0}(B))/E'$ has order
at most 2, and $f_B(k_0)\ge2$. Hence $f_B(k_0)=2$, and so $f_A(k_0)=2$. $\square$

**Corollary 5 (no cyclic symmetry fixing $M$ when $M'=N'$).** Assume Case 2, $M'=N'$ as subgroups of $P$, and
that some $\alpha\in\operatorname{Aut}(P)$ satisfies $\alpha(M)=M$ and $\alpha(N)=N$ and induces an automorphism of
order 3 on $P/N$. Then $M\not\cong N$.

*Proof.* Let $W=M'=N'$. Then $W\subseteq D$, because $M/D\cong C_2^2$ and $N/D\cong C_4$ are abelian. Put
$A=M/W$, $B=N/W$ and $E=E'=D/W$, so $A/E\cong C_2^2$ and $B/E\cong C_4$. If $M\cong N$, then
$A=M^{\rm ab}\cong N^{\rm ab}=B$, so Lemma 4 gives $k$ such that $H=E+\Omega_k(A)$ has index 2 in $A$. Since
$\alpha$ stabilises $M$, it stabilises $M'=W$ and $D$ (Lemma 2), so it induces an automorphism of $A$ that fixes
$E$ and the characteristic subgroup $\Omega_k(A)$. Hence $\alpha$ fixes $H$, and therefore fixes the line $H/E$ of
$A/E\cong M/D$. But by Lemma 2, $\alpha$ permutes the three lines of $M/D$ in a 3-cycle and fixes none of them.
This is a contradiction. $\square$

**Corollary 6 (abelian $M$).** In Case 2, if $M$ is abelian and some automorphism of $M$ stabilises $D$ and
permutes the three subgroups strictly between $D$ and $M$ transitively, then $M\not\cong N$. In particular, a
witness with $M$ abelian cannot admit an $\alpha$ as in Corollary 5.

*Proof.* If $M\cong N$ then $N$ is abelian, so $M'=N'=1$. Lemma 4 then applies with $A=M$, $B=N$ and $E=E'=D$,
and the argument of Corollary 5 only needs the automorphism of $M$. $\square$

*Remarks.*
1. Corollary 6 kills at once the first design I tried: $P=M\rtimes C_4$ with $M$ abelian, $N=D\times C_4$, and
   $\sigma$ commuting with the $C_4$-action. A direct LR-type analysis (partition $\lambda$ of $M$ equal to the
   partition $\mu$ of $D$ plus a part 2, with $\lambda/\mu$ a vertical 2-strip) forces $\lambda\supseteq\{2,1\}$
   and $|M:D+\Omega_1(M)|=2$. That is the same distinguished line.
2. Lemma 4 needs no symmetry at all. **Any** Case-2 witness with $M'=N'$ has a subgroup $H$ with $D<H<M$,
   determined by the pair $(M,D)$, namely the preimage of $D/W+\Omega_k(M^{\rm ab})$ for the least such $k$. This
   $H$ equals $M\cap G_j$ for one specific $j$. So a witness must either have $M'\ne N'$, or have no automorphism that both stabilises $M$ and
   cycles the $G_i$.
3. In F1 with $m=2$, the $\alpha$-fixed kernel is $M_{00}=X$, which is abelian, so Corollary 6 applies. The other
   three Case-2 kernels $M_{\varepsilon\delta}=\ker(t\mapsto1,\ x\mapsto 2\ell_{\varepsilon\delta}(x))$ are
   permuted by $\alpha$, and Corollaries 5 and 6 say nothing about them. They were tested computationally (§3).

---

## 3. Computations (GAP 4.16.1; each run under 10 minutes)

For each $P$, I enumerated every $C_4$-kernel $M$, using the same enumeration as the project evaluator (all
surjections $P^{\rm ab}\to C_4$ up to sign). A five-invariant prefilter compared $M$ with the $\alpha$-stable $N$:
abelian invariants, $|Z|$, exponent, $|G'|$ and the number of solutions of $x^2=1$. Only pairs that passed would have
gone to `IsomorphismGroups`. The column "same-size pairs passing the prefilter" counts $(M,N)$ pairs.

| family | parameters scanned | $P$ tested | of which $\lvert P\rvert\ge512$ | pairs passing the prefilter | $M\cong N$ |
|---|---|---|---|---|---|
| F1 | $k\in\{3,4,5\}$, $m\in\{2,3,4\}$, all $u\equiv1\ (2)$ with $u^{2^m}=1$, $512\le\lvert P\rvert\le4096$ | 218 nonabelian | 218 | **0** | 0 |
| F2 | 80 random $\sigma$-symmetric presentations, $k,m\in\{2,3,4\}$, $c\in\{3,\dots,6\}$ | 31 in range (512–4096) | 31 | **0** | 0 |
| F3 | all $P_0$ of order 16 and 32, all $N_0$ ($\lvert P\rvert=\lvert P_0\rvert^3/16$) | all | order-32 part ($\lvert P\rvert=2048$) | **0** | 0 |
| F3 | $P_0$ of order 64 ($\lvert P\rvert=16384$) | partial: timed out at 580 s with no prefilter pass printed | — | 0 so far | 0 |
| F4 | all Case-2 $(P_0,N_0,M_0)$ at $\lvert P_0\rvert=32$ ($\lvert P\rvert=512$); those with $M_0\cong N_0$ at $\lvert P_0\rvert=64$ ($\lvert P\rvert=1024$) | 112 + 264 | 376 | **0** | 0 |

F1, F2 and F4 include genuinely Case-2 kernels. For example, F2 prints `case2` counts of 4/4 or 16/28 kernels,
and F4 is Case 2 by construction.

**Which invariant obstructs.**

* **F1 and F2:** mostly the abelianisation. Typically $N^{\rm ab}$ has two small factors,
  $N^{\rm ab}=[2,2,2^j]$, against $M^{\rm ab}=[2,2^j,2^j]$ or $[4,2^j,2^j]$. This is visible in `run2.log` and
  `run3.log`. The closest case is `cand_F2`: $M^{\rm ab}=N^{\rm ab}=[4,4,4]$, but $|Z(M)|=16\ne|Z(N)|=32$ and
  $\exp M=16\ne\exp N=8$.
* **F3 and F4:** the rank. $N$ is a fibre product of three copies of $N_0$, so $d(N)$ is about $3d(N_0)$, much
  larger than $d(M)$. For example, with $P_0=$ SmallGroup(64,56) in F4, $N^{\rm ab}=[2^6,4]$ has rank 7 while every
  $C_4$-kernel has $M^{\rm ab}$ of rank 5 or 6. The symmetrisation multiplies the rank of $N$ by three but not that
  of $M$. I have not turned this into a proof.

---

## 4. What is proved, what is missing, and what would close the gap

**Proved:**
* Lemmas 1–3: cyclic-symmetry constructions give $G_1\cong G_2\cong G_3$ automatically. This is also confirmed by
  the evaluator (Gmatch $=1$ at $|P|=1024$).
* Lemma 4 and Corollaries 5–6: in Case 2, if $M'=N'$ then $M\cong N$ forces a distinguished index-2 subgroup
  between $D$ and $M$. Hence a symmetric witness cannot have an automorphism stabilising both $M$ and $N$ while
  cycling the $G_i$ when $M'=N'$, in particular when $M$ is abelian.

**Not proved:** any obstruction for
* (i) $C_4$-kernels that $\alpha$ moves (the orbit $\{M_{10},M_{01},M_{11}\}$);
* (ii) $M'\ne N'$;
* (iii) witnesses with no cyclic symmetry at all (the $G_i$ isomorphic "by accident").

The negative computations are evidence only.

**What could close the gap.**
* **YES route:** an $\alpha$-symmetric $P$ (F2-type presentations are the cheapest) in which the moved kernel
  $M_{10}$ is isomorphic to $N$ and $M_{10}'\ne N'$. A targeted search should therefore require
  $|P^{\rm ab}|$-compatible relators that make $N^{\rm ab}$ and $M_{10}^{\rm ab}$ equal. The F1/F2 data show that
  $N=\langle t\rangle\Phi(P)$ systematically has a smaller rank-2 part. Adding relators that enlarge
  $t$-commutators, such as $[t,a]\in\Phi(X)\setminus\mho_1$, is the obvious next steer.
* **NO route:** extend Lemma 4 from abelianisations to a filtration that does not need $M'=N'$. For example, use
  $M/[M,P]$ and $N/[N,P]$, or the lower exponent-2 series relative to $D$, and show that $M\cong N$ always
  distinguishes one of the three $G_i$. Corollary 5 is the special case of this programme where the filtration
  collapses to the abelianisation.
