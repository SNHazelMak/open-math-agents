# P2 — Central automorphisms fixing the centre: a general-centre obstruction

## Claim

**Notation.** For a finite group $G$ write $A=\operatorname{Aut}G$,
$I=\operatorname{Inn}G\cong G/Z$, $Z=Z(G)$, $Z_2=Z_2(G)$,
$W=G/ZG'$, $u=\log_p|Z_2:Z|$, $\operatorname{hom}(M,N)=|\operatorname{Hom}(M,N)|$.
For $p$-groups we also write $\Phi=\Phi(G)$, $V=G/\Phi$, $d=d(G)$,
$n=\log_p|Z|$, $r=d(Z)=\log_p|\Omega_1Z|$, and
$B_1=\{b\in Z_2:[b,G]\le\Omega_1Z\}$, $u_1=\log_p|B_1:Z|$.
**H2** means: $|\operatorname{Out}G|\le|Z|$, and if equality holds then $|Z(A)|\le|Z|$.

**Theorem P2.**

**(A) (any finite group).** $X=\{\alpha\in A:\alpha$ is trivial on $G/Z$ and on $Z\}$
is an abelian normal subgroup of $A$ centralised by $I$. Also
$X\cong\operatorname{Hom}(W,Z)$, $|X\cap I|=|Z_2:Z|$, and $Z_2/Z$ embeds in
$\operatorname{Hom}(W,Z\cap G')$. If $G$ satisfies H2 and $Z_2\neq Z$, then

$$
\operatorname{hom}(W,Z)\;<\;|Z|\cdot|Z_2:Z|. \tag{A1}
$$

If $Z$ is cyclic, then $|Z_2:Z|=|G:C_G(Z_2)|$.

**(B) ($p$-groups, $\Omega_1$-layer).** Let $G$ be a $p$-group satisfying H2 with
$\Omega_1(Z)\le\Phi$. If $dr>n$, then

$$
u_1\ \ge\ dr-n+1. \tag{B1}
$$

**(C) (orbits).** Let $P_{i+1}\cong\operatorname{Aut}(P_i)$ be a nonconstant
periodic orbit of finite $p$-groups. Let $P$ be a member of maximum order,
and among those of maximum centre order. Then:

1. $P$ satisfies H2. $P$ is nonabelian of class $\ge3$, and $|Z|\ge p^2$.
   If one member has elementary abelian centre, g12/P1 applies.
   Otherwise every member has a centre of exponent $\ge p^2$.
2. (A1) holds for $P$. Write $W=\bigoplus_iC_{p^{w_i}}$ and
   $Z=\bigoplus_jC_{p^{z_j}}$. Then
   $$\textstyle\sum_{i,j}\min(w_i,z_j)\ \le\ n+u-1,\qquad d(W)\ge2,$$
   and $Z_2/Z\hookrightarrow\operatorname{Hom}(W,Z\cap P')$.
3. $\Omega_1(Z)\le\Phi$ whenever $p$ is odd or $Z$ is cyclic. In those
   cases (B1) holds for $P$.
4. **Cyclic centre** $Z=C_{p^n}$, which forces $n\ge2$. Then:
   - $\sum_i\min(w_i,n)\le n+u-1$;
   - $p^u=|P:C_P(Z_2)|$;
   - if $d>n$, then $u_1\ge d-n+1$.
5. $|P|\ \ge\ p\cdot\operatorname{hom}(W,Z)\cdot|P:Z_2|\ \ge\ p^{2r+3}$.

Everything in (C) uses only these **local extremal conditions (LE)** of $P$:
- $A$ is a $p$-group and $|A|\le|P|$;
- if $|A|=|P|$, then $|Z(A)|\le|Z|$ and $|\operatorname{Aut}A|\le|P|$;
- $P\not\cong D_8\not\cong A$;
- $P$ is not cyclic.

## Proof

Use $[x,y]=x^{-1}y^{-1}xy$. Maps act on the left.

### 1. The group $X$ (part A)

Let $\alpha\in A$ be trivial on $G/Z$. Put $f(x)=x^{-1}\alpha(x)\in Z$. Since
$f(x)$ is central,
$f(xy)=y^{-1}x^{-1}\alpha(x)\alpha(y)=f(x)f(y)$, so $f\colon G\to Z$ is a
homomorphism. It kills $G'$, because $Z$ is abelian. It kills $Z$ exactly
when $\alpha$ is trivial on $Z$.

Conversely, let $f\in\operatorname{Hom}(W,Z)$ (viewed on $G$). Then
$\tau_f(x)=xf(x)$ is an endomorphism, because the values of $f$ are
central. It is injective: if $xf(x)=1$, then $x\in Z$, so $f(x)=1$ and $x=1$.

Hence $f\mapsto\tau_f$ is a bijection $\operatorname{Hom}(W,Z)\to X$. Because
$g(x)\in Z\le\ker f$,
$$\tau_f\tau_g(x)=xg(x)f(xg(x))=xf(x)g(x)=\tau_{f+g}(x).$$
So $X\cong\operatorname{Hom}(W,Z)$ is abelian. It is normal because $Z$ is
characteristic.

For $c_b(x)=bxb^{-1}$ we have
$c_b\tau_fc_b^{-1}(x)=x\,f(b^{-1}xb)=xf(x)$, since $f$ kills $G'$ and $c_b$
fixes $Z$. So $I$ centralises $X$. An inner automorphism $c_b$ is always
trivial on $Z$, and it is trivial on $G/Z$ iff $b\in Z_2$. Hence
$X\cap I=\{c_b:b\in Z_2\}\cong Z_2/Z$.

For $b\in Z_2$, the map $x\mapsto[b,x]$ is a homomorphism $G\to Z$, by
$[b,xy]=[b,y][b,x]^y$. It kills $G'$ and $Z$, and it takes values in
$Z\cap G'$. Its kernel is all of $G$ iff $b\in Z$. This gives the
embedding $Z_2/Z\hookrightarrow\operatorname{Hom}(W,Z\cap G')$.

*Proof of (A1).* Suppose instead that $|XI/I|=\operatorname{hom}(W,Z)/|Z_2:Z|\ge|Z|$.
Since $XI/I\le\operatorname{Out}G$, H2 forces $|\operatorname{Out}G|=|Z|$ and
$A=XI$. Then $X$ is central in $A$: it is abelian and centralised by $I$.
Therefore, using $|Z_2:Z|>1$,
$$|Z(A)|\ \ge\ |X|=|XI/I|\cdot|Z_2:Z|\ >\ |Z|,$$
which contradicts the equality clause of H2.

*Cyclic $Z$.* The pairing $Z_2/Z\times G/C_G(Z_2)\to Z$, $(b,x)\mapsto[b,x]$,
is biadditive. It is additive in $x$ as above, and in $b$ by
$[bb',x]=[b,x]^{b'}[b',x]$. Its left kernel is trivial (by the
definition of $Z$) and its right kernel is trivial (by the definition of
$C_G(Z_2)$). Each side therefore embeds in the dual of the other with
values in the cyclic group $Z$, and $|\operatorname{Hom}(M,Z)|\le|M|$.
Hence the two orders are equal. $G/C_G(Z_2)$ is abelian, being the image
of $G\to\operatorname{Hom}(Z_2/Z,Z)$.

### 2. The $\Omega_1$ layer (part B)

Let $R=\Omega_1(Z)\le\Phi$. For $f\in\operatorname{Hom}(V,R)$, the map
$\tau_f(x)=xf(x\Phi)$ is an automorphism. It is an endomorphism because
the values are central. It is injective because $xf(x)=1$ forces
$x\in R\le\Phi$, so $f(x)=1$.

Put $T_1=\{\tau_f\}$, so $|T_1|=p^{dr}$. As in §1:
- $\tau_f\tau_g=\tau_{f+g}$, because $g(x)\in R\le\Phi\le\ker f$;
- $I$ centralises $T_1$, because $f$ kills $G'$.

Now consider an inner automorphism $c_b$ lying in $T_1$. We need
$b\in Z_2$ with $x\mapsto[x,b]$ taking values in $R$ and killing $\Phi$.
Conversely, for $b\in B_1$ the map $x\mapsto[x,b]$ is a homomorphism into the
elementary abelian group $R$, so it kills $G^pG'=\Phi$. Hence
$T_1\cap I\cong B_1/Z$, and $|T_1I/I|=p^{dr-u_1}$.

If $dr-u_1\ge n$, H2 forces $A=T_1I$ with $|\operatorname{Out}G|=|Z|$. Then
$T_1\le Z(A)$, so $|Z(A)|\ge p^{dr}>p^n$, a contradiction. Hence (B1).

### 3. The orbit theorem (part C)

**H2 and LE.** Every member $Q$ satisfies $|\operatorname{Aut}Q|\le|P|$. Since
$|A|=|P/Z|\,|\operatorname{Out}P|$, we get $|\operatorname{Out}P|\le|Z|$.
In the equality case $|A|=|P|$, so $A$ has maximum order, and the choice
of $P$ gives $|Z(A)|\le|Z|$.

$\operatorname{Aut}(D_8)\cong D_8$, so a nonconstant periodic orbit contains no
$D_8$: once a member is $D_8$, every later member is $D_8$, and the
periodicity then makes the orbit constant. By g12/P1 §1, no member is cyclic.

**Abelian $P$ is impossible.**

*Odd $p$.* Let $P=\bigoplus_iC_{p^{e_i}}$ with exponent $p^e$. Let $m$ have
multiplicative order $p-1$ modulo $p^e$ (a Teichmüller lift of a
primitive root). Then $x\mapsto x^m$ is an automorphism of order $p-1>1$,
so $A$ is not a $p$-group.

*$p=2$.* Suppose two cyclic factors have the same exponent $e$. The
matrix $\begin{pmatrix}0&-1\\1&-1\end{pmatrix}\in\mathrm{GL}_2(\mathbb Z/2^e)$,
extended by the identity, has order 3.

So assume the exponents are distinct, $e_1<\dots<e_k$, with $k\ge2$. Use
Hillar–Rhea, *Automorphisms of finite abelian groups*, Amer. Math.
Monthly 114 (2007) 917–923, Thm 4.1 with $d_j=c_j=j$:
$$|A|=\prod_j(2^j-2^{j-1})\prod_j2^{e_j(k-j)}\prod_j2^{(e_j-1)(k-j+1)}.$$
Since $\sum_j[(j-1)-(k-j+1)]=-k$, this gives
$$\log_2|A|-\log_2|P|=\sum_{j<k}2(k-j)e_j-k.$$
This is $\le0$ only for $k=2$, $e_1=1$, where it is $0$. For $k\ge3$ the
$j=1$ term alone is $2(k-1)>k$. Thus $P=C_{2^a}\times C_2$ with $a\ge2$, and
$|A|=|P|$.

- *$a=2$.* Here $A\cong D_8$, which is excluded.
- *$a\ge3$.* Write $P=\langle x\rangle\times\langle y\rangle$. Every
  automorphism has the form $x\mapsto x^sy^\varepsilon$,
  $y\mapsto yx^{t2^{a-1}}$ with $s$ odd, which gives $2^{a+1}$ in total.
  - The maps $\alpha_s\colon x\mapsto x^s,\ y\mapsto y$ commute with
    $\beta\colon x\mapsto xy$ (since $y^s=y$) and with
    $\gamma\colon y\mapsto yx^{2^{a-1}}$ (since $x^{s2^{a-1}}=x^{2^{a-1}}$).
    So $U=\{\alpha_s\}\cong(\mathbb Z/2^a)^\times\cong C_2\times C_{2^{a-2}}$ is
    central and noncyclic.
  - $|A/U|=4$, so $A'\le U\le Z(A)$.
  - $\beta\gamma(x)=xy\ne xyx^{2^{a-1}}=\gamma\beta(x)$.

  Hence $A$ has class exactly two and a noncyclic centre. It is not $D_8$
  and not $M_b$, because $Z(M_b)=\langle x^2\rangle$ is cyclic. By the
  class-two lemma of [g10/O2 §2](../g10/O2_gen.md), $|\operatorname{Aut}A|>|A|=|P|$,
  which violates LE.

**Class two is impossible.** By the same lemma, $P\in\{D_8,M_a\}$. $D_8$ is
excluded. For $P=M_a$ we have $|A|=|P|$, and $A$ has class two with
noncyclic centre. The lemma again gives $|\operatorname{Aut}A|>|P|$.

**$Z=C_p$ is impossible.** Here the class is $\ge3$.
- $Z\le\Phi$. Otherwise $P=H\times C_p$ for a maximal subgroup $H$ avoiding
  $Z$, and then $|Z(P)|=p|Z(H)|\ge p^2$.
- By Müller's theorem (as proved by Singh–Garg, Arch. Math. 119 (2022)
  563–567, used exactly as in g12/P1 §1), the kernel $K$ of $A$ on $V$
  contains a non-inner automorphism. Also $I\le K$. So
  $|\operatorname{Out}P|\ge p=|Z|$, and H2 gives equality and $A=K$.
- The group $T=\{\tau_f:f\in\operatorname{Hom}(V,Z)\}$ has order $p^d$ with
  $d\ge2$. Each $\tau_f$ is an automorphism because $Z\le\Phi$.
- Every $\alpha\in A$ acts trivially on $V$, and also on $Z$ because
  $|\operatorname{Aut}C_p|=p-1$. Hence
  $\alpha\tau_f\alpha^{-1}=\tau_{\alpha_Zf\alpha_V^{-1}}=\tau_f$.
- So $T\le Z(A)$, and $|Z(A)|\ge p^2>|Z|$, contradicting H2.

**Elementary $Z$, $r\ge2$.** g12/P1 applies to the orbit and gives
$c\ge5$. Its propagation statement says that if one centre is elementary,
all are. So in the non-elementary case every member has
$\exp Z\ge p^2$, hence $|Z|\ge p^2$. This proves (C1).

**(C2).** $Z_2\ne Z$ since $P$ is nilpotent and nonabelian. So (A1) applies,
and by Hillar–Rhea style counting
$\operatorname{hom}(\bigoplus C_{p^{w_i}},\bigoplus C_{p^{z_j}})=p^{\sum\min(w_i,z_j)}$.
Also $d(W)=d(P/Z)\ge2$: $ZP'/Z=(P/Z)'\le\Phi(P/Z)$, and $P/Z$ is not cyclic.

**(C3).** Suppose $z\in\Omega_1Z\setminus\Phi$. Take a maximal $H\not\ni z$;
then $P=H\times\langle z\rangle$. For odd $p$, the map that is the identity
on $H$ and sends $z\mapsto z^m$ ($m$ a primitive root mod $p$) is an
automorphism of order $p-1>1$, which is impossible. For cyclic $Z$ of
order $p^n$ with $n\ge2$, $\Omega_1Z=Z^{p^{n-1}}\le P^p\le\Phi$. Now apply (B).

**(C4).** This is the specialisation of (C2), (A)-cyclic and (C3) with
$r=1$. $n\ge2$ follows from (C1).

**(C5).** By (A1), $|Z||Z_2:Z|\ge p\cdot\operatorname{hom}(W,Z)$, and
$|P:Z_2|\ge p^2$ because $P/Z_2$ is noncyclic for class $\ge3$. Also
$\operatorname{hom}(W,Z)\ge\operatorname{hom}(W,\Omega_1Z)=p^{r\,d(W)}\ge p^{2r}$. $\qquad\blacksquare$

## Computational checks

All scripts are in this directory and were run with GAP 4.16.1.

**`P2_check1.g` → `P2_check1.out`.** Uses the census
(`search/out/ag_*.txt`) and recomputes Aut for every noncyclic $p$-group of
order $\le 256$ ($p=2$) or $\le243$ ($p=3$) with $|\operatorname{Aut}|\le|P|$.
For $p$-groups, H2's first clause is exactly $|A|\le|P|$.
- There are 18 such 2-groups, all with $|A|=|P|$, and no 3-groups.
- Abelian cases: exactly $C_{2^a}\times C_2$, as proved.
- (A1), (B1) and (A)-cyclic hold in every H2 case.
- LE fails for every listed group, for these reasons:
  - $D_8$;
  - $|\operatorname{Aut}(M_a)|\in\{64,768,1536,3072,6144\}>|M_a|$;
  - for $SD_{16}$ and the class-3 groups $(32,11),(64,31),(128,133),(256,502)$,
    $|Z(A)|=2|Z|>|Z|$.

  This is consistent with the theorem and with the census.
- Output ends `bad = 0`.

**`P2_screen.g` → `P2_screen.out`** (self-contained, 345 s wall time, final line `SCREEN PASS`).

| Part | What it checks | Cases |
|---|---|---|
| Abelian | $p$-groups up to $2^9,3^5,5^4$: Aut is a $p$-group of order $\le|P|$ iff $C_{2^a}\times C_2$, $a\ge2$. $\operatorname{Aut}(C_4\times C_2)=D_8$. For $3\le a\le7$, $\operatorname{Aut}(C_{2^a}\times C_2)$ has class 2, noncyclic centre and larger automorphism group. Same properties for $\operatorname{Aut}(M_a)$, $2\le a\le6$. | — |
| (A) | Every nonabelian group of order $\le100$ with $Z_2\ne Z$: the embedding of $Z_2/Z$. For order $\le64$, $X$ is built explicitly and $|X|=\operatorname{hom}(W,Z)$, $|X\cap I|=|Z_2:Z|$, normal and abelian. | 360 explicit $X$ |
| (A1) under H2 | All H2 groups in the ranges below | 17 general, 21 $p$-groups |
| $p$-groups | All of order $2^3..2^6$, $3^3..3^6$, $5^3..5^4$, $7^3..7^4$ | — |
| (A)-cyclic | $p$-groups in that range | 215 |
| (B1) | $p$-groups in that range | 1 |
| Müller step | Non-inner automorphism trivial on $V$ for $|Z|=p$, class $\ge3$, order $\le p^6$ | 135 |
| Class-two exceptions | Order $\le p^5$ | 86 |
| LE ⇒ (C1) | Vacuously true: no LE group occurs | — |

The screen also checks that the $|XI|$ prefilter never skips a group with
$|A|\le|P|$.

## Relevance

P1 handled only elementary centres. P2 gives the first general-centre
restrictions on an extremal $p$-group member of an Aut-orbit:
- class $\ge3$ and $|Z|\ge p^2$ always;
- the centre-fixing central automorphism inequality (A1), which needs
  $\log|Z_2:Z|\ge\sum\min(w_i,z_j)-n+1$, i.e. a large second centre whenever
  $P/ZP'$ is large relative to $Z$;
- the $\Omega_1$-layered version (B1) for odd $p$ or cyclic $Z$;
- for cyclic centres, the perfect-pairing identity $|Z_2:Z|=|P:C_P(Z_2)|$,
  plus the bounds of (C4). This is a target-(iii) step that complements
  O4's small-order exclusions.

Limitations, stated honestly:
- The order bound (C5) is weak, at least $p^{2r+3}$. Better bounds come from
  the census (no orbit inside order $\le511$) and, for elementary centres,
  from P1 ($p^{11}$).
- Cyclic centres are constrained but not excluded.
- For $p=2$ with a noncyclic, non-elementary centre, the hypothesis
  $\Omega_1Z\le\Phi$ of (B1) is unproved.

Next steps:
- Lift P1 §3 (shifts with a variable Frattini correction) to the layered
  centre, using $B_1$ in place of $Z_2$.
- Settle $\Omega_1Z\le\Phi$ for $p=2$ by a direct-factor count, as in P1 §1.
