# D1 — Direct components: exact recursion, reduction to $p$-group or twisted $2$-orbits, and constraints on the twisted orbits

Generator, obstruct polarity. Round 14.

## Notation

Write $G_{i+1}=\operatorname{Aut}G_i$. A tower is *periodic and nonconstant* if
$G_n\cong G_0$ for some $n\ge2$ and $G_1\not\cong G_0$. This is equivalent to
the existence of a witness for MO 27861, which can be taken to be $G_0$.

For a finite abelian group $A$ and a finite group $N$ put

$$
F_A(N):=\operatorname{Hom}(A,Z(N))\rtimes\operatorname{Aut}N ,
$$

where $\operatorname{Aut}N$ acts on $M=\operatorname{Hom}(A,Z(N))$ by
postcomposition, ${}^{\theta}u=\theta\circ u$. Write $\exp$ for the exponent,
$Z[k]=\{z\in Z:z^k=1\}$ and $\Omega_1(Z)=Z[p]$ for an abelian $p$-group $Z$.

Background from earlier rounds, used as cited:

- O5 = `g11/O5_gen.md`, in particular §3 (prime separation), §4 eq. (3) and
  §§5–6.
- N1f = `g13/N1f_rev.md`, (a1) and (c).

## Claim (Theorem D1)

**(a) Exact formula.** Let $K$ be a finite complete group, $A=K/K'$ and $N$ a
finite nilpotent group. Then

$$
\operatorname{Aut}(K\times N)\;\cong\;K\times F_A(N).
$$

Moreover $F_A(N)\cong\prod_p F_{A_p}(N_p)$ over the primes $p$, and
$K\times N\cong K\times N'$ if and only if $N\cong N'$.

Hence the tower of $K\times N_0$ is $G_i\cong K\times N_i$, where
$N_{i+1}\cong F_A(N_i)$ whenever $N_i$ is nilpotent.

**(b) Reduction.** Let $(G_i)$ be a nonconstant periodic tower with
non-nilpotent members, all of whose covers are direct at every prime. Let
$K$, $Q=K/\gamma_\infty K$ and $N_i=Z_\infty(G_i)$ be as in O5. Then:

1. $G_i\cong K\times N_i$ with $K$ complete.
2. At each prime, $N_{i+1,p}\cong F_{Q_p^{\rm ab}}(N_{i,p})$, a $p$-group, with
   $Q_p^{\rm ab}=A_p$.
3. Some prime $p$ has nonconstant $(N_{i,p})_i$. For every such prime, one of
   the following holds:
   - **Untwisted:** $A_p=1$. Then $(N_{i,p})$ is an ordinary nonconstant
     periodic Aut-tower of $p$-groups, so some $N_{i,p}$ is itself a
     $p$-group witness.
   - **Twisted:** $A_p\neq1$. Then $p=2$ and $(N_{i,2})$ is a nonconstant
     periodic orbit of $N\mapsto F_{A_2}(N)$ on $2$-groups.

Conversely, every nonconstant periodic $F_A$-orbit of $2$-groups, for any
abelian $2$-group $A\ne1$, yields a non-nilpotent witness $K\times N_0$ with
all components direct.

So an all-direct witness exists **iff** a $p$-group witness exists or a
nonconstant periodic twisted $2$-orbit exists.

**(c) Constraints on a twisted 2-orbit.** Let $A\neq1$ be an abelian $2$-group
with $m=\exp A$, and let $N_0,N_1,\dots$ be a nonconstant periodic orbit of
$2$-groups with $N_{i+1}\cong F_A(N_i)$. Write $Z_i=Z(N_i)$ and
$B_i=\operatorname{Aut}N_i$.

1. **(Cited from O5 §5.)** Every $B_i$ is a $2$-group, and every $Z_i$ is
   noncyclic with constant exponent $2^b>m$. Moreover
   $\exp W_m(N_i)=2^b$, where
   $W_m(N)=\{\alpha\in Z(\operatorname{Aut}N):\alpha|_{Z(N)[m]}=1\}$.
2. **New (twist rigidity).** $\operatorname{Aut}A$ embeds in
   $\operatorname{Aut}N_{i}$ for every $i$. Hence $\operatorname{Aut}A$ is a
   $2$-group, so the invariants of $A\cong\bigoplus_j C_{2^{a_j}}$ are
   **pairwise distinct**. For example $A_2=C_2\times C_2$ (as for
   $K=S_3\times S_4$) or $C_4\times C_4$ is impossible.
3. **New (maximal member).** A member $N^*$ of maximum order satisfies

   $$
   |\operatorname{Hom}(A,Z(N^*))|\cdot|\operatorname{Aut}N^*|\le|N^*| ,
   $$

   hence $|\operatorname{Aut}N^*|\le|N^*|/4$. In particular $|N^*|\ge512$.
   For every member $N_i$ with $|\operatorname{Aut}N_i|\ge|N_i|$ (e.g.
   $|N_i|\le256$) we have $|N_{i+1}|\ge4|N_i|$.
4. **New (every member).** Every member has order $\ge256$, improving O5's
   bound of 128.

**What remains** for the all-direct case is exactly:

- **(R1)** $p$-group witnesses. These are the ordinary nilpotent problem,
  subject to O2/P1/P2.
- **(R2)** Nonconstant periodic $F_A$-orbits of $2$-groups with
  $A\neq1$ having pairwise distinct invariants, all members of order
  $\ge256$, maximum member of order $\ge512$ with
  $|\operatorname{Aut}N^*|\le|N^*|/|\operatorname{Hom}(A,Z(N^*))|$, and the
  constraints of (c)1.

## Proof

### (a) The formula

Let $G=K\times N$. Since $K$ is complete it is centreless, so
$Z_\infty(K)=1$. As $N$ is nilpotent, $Z_\infty(G)=Z_\infty(K)\times
Z_\infty(N)=1\times N$. Hence $N$ is characteristic in $G$ and
$G/N\cong K$.

Let $R$ be the kernel of the restriction map
$r:\operatorname{Aut}G\to\operatorname{Aut}(G/N)\cong\operatorname{Aut}K$.

**Elements of $R$.** Let $\psi\in R$. Since $\psi$ induces the identity on
$G/N$, we have $\psi(k,1)=(k,u(k))$ for a function $u:K\to N$. Also
$\psi(1,n)=(1,\theta(n))$ with $\theta=\psi|_N\in\operatorname{Aut}N$.

- Multiplicativity on $K\times1$ makes $u$ a homomorphism.
- $(k,1)$ commutes with $(1,n)$, so $(k,u(k))$ commutes with every
  $(1,\theta n)$. Hence $u(k)\in Z(N)$.

So $u\in\operatorname{Hom}(K,Z(N))=\operatorname{Hom}(A,Z(N))$, because
$Z(N)$ is abelian. Conversely, for every
$u\in\operatorname{Hom}(K,Z(N))$ and $\theta\in\operatorname{Aut}N$, the map

$$
\psi_{u,\theta}(k,n)=(k,u(k)\theta(n))
$$

is a homomorphism, since $u(k)$ is central. It is injective, hence lies in
$R$. Composition gives

$$
\psi_{u,\theta}\psi_{u',\theta'}=\psi_{u\cdot(\theta\circ u'),\ \theta\theta'} .
$$

So $R\cong M\rtimes\operatorname{Aut}N=F_A(N)$ with the postcomposition
action.

**The inner part.** Let $I=\{c_{(k,1)}:k\in K\}$. Then $I\cong K$, since
$Z(K)=1$. Its image under $r$ is $\operatorname{Inn}K=\operatorname{Aut}K$,
because $K$ is complete. Hence $\operatorname{Aut}G=I R$. Also $I\cap R=1$,
since $c_k$ is trivial on $K$ only for $k=1$.

**$I$ and $R$ commute.** We have

$$
c_{(k,1)}\psi_{u,\theta}c_{(k,1)}^{-1}(k',n)
 =(k',u(k^{-1}k'k)\theta(n))=\psi_{u,\theta}(k',n),
$$

because $u$ factors through the abelian group $Z(N)$. Therefore
$\operatorname{Aut}G=I\times R\cong K\times F_A(N)$.

**Prime splitting.** $Z(N)=\prod_pZ(N_p)$ and
$\operatorname{Hom}(A,Z(N_p))=\operatorname{Hom}(A_p,Z(N_p))$. Also
$\operatorname{Aut}N=\prod_p\operatorname{Aut}N_p$, because Sylow subgroups
of $N$ are characteristic. Postcomposition respects these factorisations.
Hence $F_A(N)\cong\prod_pF_{A_p}(N_p)$.

**Isomorphism criterion.** If $K\times N\cong K\times N'$, then
$N=Z_\infty(K\times N)\cong Z_\infty(K\times N')=N'$. The converse is clear.

**The tower.** If $N_i$ is nilpotent, the formula applied to $G_i=K\times N_i$
gives $G_{i+1}\cong K\times F_A(N_i)$.

### (b) Reduction

**Part 1.** By O5 §6 (equivalently N1f (c)), if every component of the
periodic tower is direct, then $G_i\cong K\times H_i$ with $K$ complete and
$H_i=Z_\infty(G_i)$ nilpotent. So $N_i=H_i$.

**Part 2.** By (a), $N_{i+1}\cong F_A(N_i)$. Here $A=K/K'=Q^{\rm ab}$,
because $\gamma_\infty K\le K'$ and $K/\gamma_\infty K=Q$. By prime
splitting, $N_{i+1}\cong\prod_pF_{A_p}(N_{i,p})$. This group is nilpotent
(it is $Z_\infty(G_{i+1})$), so each factor $F_{A_p}(N_{i,p})$ is nilpotent.
O5 §3 shows that each such factor occurring on a periodic tower is a
$p$-group:

- when $A_p=Q_p^{\rm ab}\ne1$, via the shears argument;
- when $A_p=1$, it is $\operatorname{Aut}N_{i,p}$, and cyclic foreign
  factors are excluded there.

By the uniqueness of Sylow subgroups, $N_{i+1,p}\cong F_{A_p}(N_{i,p})$.

**Part 3.** If every sequence $(N_{i,p})_i$ were constant, then $N_1\cong N_0$
and $G_1\cong G_0$ by the criterion in (a). So some prime $p$ is nonconstant.

- **$A_p=1$.** Then $N_{i+1,p}\cong\operatorname{Aut}N_{i,p}$. Choose $i$
  with $N_{i+1,p}\not\cong N_{i,p}$. Periodicity gives
  $\operatorname{Aut}^nN_{i,p}\cong N_{i,p}$, so $N_{i,p}$ is a $p$-group
  witness.
- **$A_p\ne1$.** Then $p=2$ by O5 §5. The argument there: $M\neq1$ is
  abelian, and inversion on $M$, fixing $B$, is a $B$-equivariant
  automorphism of $M\rtimes B$ of order 2, which is impossible for odd $p$.

**Converse.** Let $A\cong\bigoplus_{j=1}^rC_{2^{a_j}}$ with $a_j\ge1$. By
Dirichlet's theorem, choose distinct odd primes $q_j\equiv1+2^{a_j}\pmod
{2^{a_j+1}}$, so that $v_2(q_j-1)=a_j$. Let $K=\prod_j\operatorname{Hol}(C_{q_j})$.

Each $H_q=\operatorname{Hol}(C_q)=C_q\rtimes C_{q-1}$ is centreless and
complete. To see this, let $\alpha\in\operatorname{Aut}H_q$.

1. $\alpha$ preserves $C_q=F(H_q)$.
2. The complements of $C_q$ are conjugate by Schur–Zassenhaus. After
   composing with an inner automorphism, $\alpha(C_{q-1})=C_{q-1}$.
3. $\alpha|_{C_q}$ is $x\mapsto x^s$, which is conjugation by an element of
   $C_{q-1}=\operatorname{Aut}C_q$. Composing again, we may assume
   $\alpha|_{C_q}=1$.
4. Then, for $h\in C_{q-1}$, $\alpha(h)$ and $h$ act equally on $C_q$. Since
   $C_{H_q}(C_q)=C_q$, we get $\alpha(h)\in hC_q\cap C_{q-1}=\{h\}$.

So $\alpha$ is inner.

The $H_{q_j}$ are centreless, directly indecomposable (a decomposition would
have a factor centralising the unique minimal normal subgroup $C_q$, which is
self-centralising) and pairwise non-isomorphic. Hence
$\operatorname{Aut}K=\prod\operatorname{Aut}H_{q_j}=K$ by Bidwell–Curran–McCaughan
(*Automorphisms of direct products of finite groups*, Arch. Math. 86 (2006)
481–489, main theorem: for finite $H,L$ with no common direct factor,
$\operatorname{Aut}(H\times L)$ is the group of invertible matrices
$\begin{pmatrix}\alpha&\beta\\\gamma&\delta\end{pmatrix}$ with
$\beta\in\operatorname{Hom}(L,Z(H))$, $\gamma\in\operatorname{Hom}(H,Z(L))$; these
$\operatorname{Hom}$ terms vanish because the centres are trivial; induct on
the number of factors, using Krull–Remak–Schmidt for "no common direct factor"). So $K$ is complete.

Also $K^{\rm ab}=\prod_jC_{q_j-1}$, since $H_q'=C_q$ for odd $q$. Hence
$(K^{\rm ab})_2\cong A$.

By (a), the tower of $K\times N_0$ is $K\times N_i$, with
$F_{K^{\rm ab}}(N_i)=F_A(N_i)$ for $2$-groups $N_i$. Now
$\operatorname{Aut}^n(K\times N_0)\cong K\times N_n\cong K\times N_0$. Also
$\operatorname{Aut}(K\times N_0)\cong K\times N_1\not\cong K\times N_0$,
after re-indexing the orbit so that $N_1\not\cong N_0$, using the criterion in
(a). So $K\times N_0$ is a non-nilpotent witness with all components direct.
(N1f Lemma R gives other choices of $K$.)

### (c) Constraints on a twisted 2-orbit

Throughout, $Y=N_{i+1}=M\rtimes B$, where $M=\operatorname{Hom}(A,Z_i)$ and
$B=B_i$.

**(c)1.** This is O5 §5 verbatim; its argument applies to any orbit
$N_{i+1}\cong F_A(N_i)$ of $2$-groups:

- $B_i\le N_{i+1}$ is a $2$-group.
- $Z(Y)=M^B\times W_m(N_i)$ (eq. (4) there).
- $\exp Z$ is constant.
- The alternative $\exp Z\le m$ forces $N=C_2$ and a constant orbit.
- Hence $2^b=\exp Z>m\ge\exp M^B$, so $\exp W_m(N_i)=\exp Z(N_{i+1})=2^b$,
  and $Z(N_{i+1})\supseteq M^B\ne1$ together with $W_m\ne1$ is noncyclic.

The centre formula is re-verified in D1_check1 and the screen. Its proof: if
$(u,b)$ is central then, testing against $(v,1)$, $b$ acts trivially on $M$;
testing against $(0,c)$ gives $u\in M^B$ and $b\in Z(B)$. The union of
images of maps $A\to Z$ is $Z[m]$, because $A$ surjects onto $C_m$.

**(c)2.** For $\sigma\in\operatorname{Aut}A$, let $\sigma$ act on $M$ by
precomposition, $\sigma\cdot u=u\circ\sigma^{-1}$. This commutes with
postcomposition by $B$. Hence

$$
\mu_\sigma(u,b)=(\sigma\cdot u,b)
$$

is an automorphism of $Y=M\rtimes B$. Indeed

$$
\mu_\sigma\big((u,b)(v,c)\big)=(\sigma u+\sigma(bv),bc)=(\sigma u+b(\sigma v),bc)
=\mu_\sigma(u,b)\mu_\sigma(v,c),
$$

and $\mu_\sigma$ is bijective. The map $\sigma\mapsto\mu_\sigma$ is a
homomorphism. It is injective: $Z_i$ is an abelian $2$-group of exponent
$2^b\ge m$, so it contains a cyclic subgroup $C_m$. The homomorphisms
$A\to C_m\le Z_i$ separate the points of $A$ (duality of finite abelian
groups). So if $\sigma\ne1$, pick $a$ with $\sigma^{-1}a\ne a$ and $u$ with
$u(\sigma^{-1}a)\ne u(a)$; then $\sigma\cdot u\neq u$.

Thus $\operatorname{Aut}A\hookrightarrow\operatorname{Aut}N_{i+1}=B_{i+1}$,
which is a $2$-group by (c)1. If two invariants coincide, say
$a_1=a_2=e$, then $\operatorname{Aut}A$ contains
$\operatorname{GL}_2(\mathbf Z/2^e)$, acting on $C_{2^e}^2$ and fixing the
other summands. That group contains

$$
\begin{pmatrix}0&1\\-1&-1\end{pmatrix},
$$

of order 3, since $X^2+X+1$ annihilates it and $X^3-1=(X-1)(X^2+X+1)$. It
is not the identity. This is a contradiction, so the $a_j$ are pairwise
distinct.

**(c)3.** $|N_{i+1}|=|M|\,|B_i|$. If $N_i=N^*$ has maximum order, then
$|N_{i+1}|\le|N^*|$, which gives the displayed inequality.

$A\ne1$ has a summand $C_{2^a}$, $a\ge1$. Then
$|\operatorname{Hom}(A,Z^*)|\ge|Z^*[2^a]|\ge|\Omega_1Z^*|\ge4$, because
$Z^*$ is noncyclic by (c)1. Hence $|\operatorname{Aut}N^*|\le|N^*|/4<|N^*|$.

Every $N_i$ is a noncyclic $2$-group (its centre is noncyclic). By
D1_check3, every noncyclic $2$-group of order $\le256$ has
$|\operatorname{Aut}N|\ge|N|$. Hence $|N^*|\ge512$. For any member with
$|B_i|\ge|N_i|$, the same count gives $|N_{i+1}|\ge4|N_i|$.

**(c)4.** By (c)1 and $W_m\subseteq W_2$ (since $Z[m]\supseteq\Omega_1Z$ for
$m\ge2$), every member $N$ satisfies the **first filter**:

- $N$ is a noncyclic $2$-group with $\operatorname{Aut}N$ a $2$-group;
- $Z(N)$ is noncyclic with $\exp Z(N)\ge4$ (since $>m\ge2$);
- $\exp W_2(N)\ge\exp Z(N)$, where
  $W_2(N)=\{\alpha\in Z(\operatorname{Aut}N):\alpha|_{\Omega_1Z(N)}=1\}$.

D1_check_member shows the following:

- No $2$-group of order $16$, $32$ or $64$ passes the first filter. This
  agrees with O5's twist check.
- Exactly 11 groups of order 128 pass it: $(128,i)$ for
  $i\in\{45,46,47,54,55,62,70,107,109,841,846\}$. All have
  $Z\cong C_2\times C_4$, so $\exp Z=4$.

Suppose such an $N$ were a member. Then $m<4$, so $m=2$, and by (c)2
$A\cong C_2$. Its successor $Y=F_{C_2}(N)=Z(N)[2]\rtimes\operatorname{Aut}N$
is again a member, with $\exp Z(Y)=4$ by (c)1, so it must pass the first
filter. D1_check_next computes $Y$ for all 11 and finds that every one
fails:

- for 4 of them, $\operatorname{Aut}Y$ is not a $2$-group;
- for 7 of them, $\exp W_2(Y)=2<4=\exp Z(Y)$.

Hence no member has order $\le128$. Since all members are $2$-groups, every
member has order $\ge256$. $\square$

## Computational checks

All scripts are in `g14`. Run them with
`timeout -s KILL 900 gap -q -b -o 8g <script>` from the `g14` directory.
Outputs are saved alongside as `.out`.

- **`D1_check1.g` → `D1_check1.out`: `CHECK1 PASS`.**
  - Formula (a): $\operatorname{Aut}(K\times N)\cong K\times F_{K^{\rm ab}}(N)$,
    with $F$ built explicitly as a semidirect product. Isomorphism was decided
    by `IdGroup`, and all 43 pairs agreed. The pairs were:
    - $K\in\{S_3,S_4,F_{20},F_{42},S_3\times S_4\}$;
    - $N\in\{C_2,C_4,C_2^2,D_8,Q_8,C_2\times C_4,C_3,C_6,C_4^2,C_2\times D_8,C_{12}\}$;
    - only pairs of order $\le3000$.
  - The examples include mixed primes, for example $F_{42}$ with
    $A=C_2\times C_3$ and $N=C_6,C_{12}$, which confirms prime splitting.
  - The centre formula $|Z(F_AN)|=|M^B|\,|W_m|$ was checked on 105 pairs
    ($A\in\{C_2,C_4,C_2\times C_4,C_2^2,C_8\}$, all groups of order 4, 8 and 16).
- **`D1_check3.g` → `D1_check3.out`: `CHECK3 PASS`.**
  - Reads the round-7 $|\operatorname{Aut}|$ census for orders 4–256. Every
    noncyclic $2$-group has $|\operatorname{Aut}N|\ge|N|$.
  - Equality holds exactly for $(8,2),(8,3),(16,5),(16,6),(16,8),(32,11),
    (32,16),(32,17),(64,31),(64,50),(64,51),(128,133),(128,159),(128,160),
    (256,502),(256,537),(256,538)$.
  - The census was re-verified by direct `AutomorphismGroup` computation for
    all groups of order $\le64$, and for all equality cases plus 150 random
    groups at orders 128 and 256. The `cyc` rows are exactly the cyclic
    groups $(n,1)$.
- **`D1_check_member.g` → `D1_check_member_{16,32,64,128}.out`.**
  - Applies the first filter, with candidates selected from the census by
    $|\operatorname{Aut}N|$ a power of 2. Census mismatches: 0.
  - Results: 1, 8 and 47 candidates at orders 16, 32 and 64, with 0
    survivors. At order 128 there were 384 candidates and the 11 survivors
    listed above.
  - Exploratory runs at order 256 were split into three index ranges
    (`D1_check_member_256_*.out`):
    - indices 19001–38000: 387 candidates, 2 survivors ($(256,26412)$ and
      $(256,26413)$);
    - indices 38001–56092: 386 candidates, 0 survivors;
    - indices 1–19000: at least 173 survivors among the first $\approx14000$
      indices. This range is incomplete because of its 1500 s kill timer.

    These results are recorded only as information on (R2) and are not used
    in any proof.
- **`D1_check_next.g` → `D1_check_next.out`.** "killed 11 of 11", with the
  reasons listed in (c)4. $Y$ has order 1024, 2048 or 4096, and was converted
  to a pc group for `AutomorphismGroup` (autpgrp).
- **`D1_screen.g` → `D1_screen.out`: `SCREEN PASS`.** This script is
  self-contained, with about 150 s CPU and 420 s wall time on the loaded
  machine. It re-tests:
  1. 38 formula instances;
  2. 84 centre-formula instances;
  3. the faithful $\operatorname{Aut}A$ action: for $A\in\{C_2^2,C_4^2\}$ and
     each of 52 non-cyclic $2$-groups $N$ of order $\le32$ with
     $\operatorname{Aut}N$ a $2$-group and $\exp Z(N)\ge\exp A$, we have
     $3\mid|\operatorname{Aut}F_A(N)|$;
  4. $|\operatorname{Aut}N|\ge|N|$ for all noncyclic $2$-groups of order
     $\le64$, recomputed;
  5. the whole order-$\le128$ member elimination, recomputed from scratch:
     the first filter gives exactly the 11 survivors, and all are killed at
     the successor.

## Relevance

The brief asked about the remaining non-nilpotent case: periodic towers
$K\times_QP_i$ with every component direct. D1 settles its structure.

**Structure.** In this case the tower is literally $K\times N_i$ with $K$
complete. The kernels evolve by the explicit, prime-local recursion
$N_{i+1,p}=\operatorname{Hom}(Q_p^{\rm ab},Z(N_{i,p}))\rtimes\operatorname{Aut}N_{i,p}$.

**Reduction.** The question becomes:

- a $p$-group witness (untwisted primes); or
- a twisted $2$-orbit of $F_A$, for which every abelian $2$-group $A$ is
  realisable by a complete $K$.

Together with N1f (nondirect components force order $\ge9216$), any
non-nilpotent witness of order $<9216$ reduces to (R1) or (R2).

**New obstructions on twisted orbits.**

- (c)2 is a structural rigidity: the twist must have pairwise distinct cyclic
  invariants. This kills, for example, every base $K$ with
  $(K^{\rm ab})_2\cong C_2^2$.
- (c)3 forces a large member with unusually small automorphism group,
  $|\operatorname{Aut}N^*|\le|N^*|/4$, so $|N^*|\ge512$.
- (c)4 raises the per-member order bound from 128 (O5) to 256.

**Next steps.**

- For (R2): enumerate the order-256 first-filter survivors and test their
  successors, as in D1_check_next. If all die, every member has order
  $\ge512$.
- Combine (c)3 with P1/P2-type extremal arguments on $N^*$ with the twisted
  inequality $|\operatorname{Hom}(A,Z^*)|\,|\operatorname{Out}N^*|\le|Z^*|$.
  This follows from (c)3 and $|N^*/Z^*|=|\operatorname{Inn}N^*|$.
