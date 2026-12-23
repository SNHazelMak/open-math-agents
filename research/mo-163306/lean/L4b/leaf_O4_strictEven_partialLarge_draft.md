# O4.strictEven.partialLarge — a Frattini-involution cut

**Partial, not a closure of the leaf.** The result below is uniform in
$n,a,k$ and does not assume $I$ elementary. On the first nontrivial
action layer it gives a new obstruction even for arbitrarily large $k$.
The remaining cases are in §6. No simultaneous witness is claimed.

## 1. Notation and statement

Use the hypotheses in `Skeleton.lean` for `leaf_O4_strictEven_partialLarge`.
I use the reviewed L2 O4 setup and L3 `leaf_O4_strictEven_draft.md`
§§1–3, 8 (not §9). Here $P=MN$, $D=M\cap N$, $M/D=V$ a Klein
four, $N/D=\langle tD\rangle$ cyclic of order four. Write

$$
 H=H_M,\quad J=H_N,\quad B=K_M,\quad C=K_N,\quad
 T=B\cap D,\quad I=B\cap C,\quad T_0=B\cap J,\quad L=J\cap D.
$$

The $H$'s and $K$'s are the CD tops and bottoms. In particular $B,C$
are abelian and normal in $P$, $C_P(B)=H$, $C_P(C)=J$, $M=BD$,
$P=BN$, $J=LC$, $[C:C\cap D]=2$, $[B,P]\le T$, $[B,C]\le I$.
Every $b\in B-T$ gives the line $G_{bD}=N\langle b\rangle$;
$J,C$ are intrinsic as the top and bottom in **each** line. For
$g\in M-H$ the fixed index on $B$ is at least four, by strict
nonoptimality above the CD top. Also $C_B(L)=I$: adjoining $L$ to
$H$ increases its order by $2a$, so its fixed group in $B$ has order
strictly less than $|B|/(2a)=2|I|$, and contains $I$.

Here $k\le a$ and $k\ge2$, so the elementary-centres conclusion of
L3 §2 applies: $U=Z(M)$, $W=Z(N)$, $R=Z(P)$ are elementary,
$U\cap W=R$ has index two in both, $U,W\le D$, $U\le I$.
In particular $W\cap H=R$: $H$ centralizes $B$, and $BN=P$.
For $u\in U-R$, $[u,t]=z\in R-\{1\}$, independent of $u$; $DC$
is the even subgroup of $N$ and centralizes $U$. For $w\in W-R$,
$[w,b]\ne1$ on every exterior direction. We use F4 (each line has
an involution outside $N$) and F13 (common intrinsic nontrivial
subgroup in $D$ gives descent). In F4 the involution is necessarily
even, i.e. belongs to $M C$, by the cyclic quotient $P/M$.

Put $\Phi(X)=\langle x^2:x\in X\rangle$, $K(X)=\Phi(\Phi(X))$,
$A=\Phi(D)$, $K=K(D)$ (this $K$ is **not** the maximal subgroup
$MC$). Write $\Omega(E)=\{x\in E:x^2=1\}$ on abelian groups.
Define

$$
 S=U B^2[B,M],\qquad S_*=W C^2[C,N],\qquad
 O_M=\Omega(B\cap\Phi(M)),\quad O_N=\Omega(C\cap\Phi(N)).
$$

**Theorem.** Assume $[S:U]=2$ and $O_M\le U$. Then the following
are necessary:

1. $B^2\le I$, and $1\ne B^4\not\le K$.
2. $B^2\cap U\not\le R$.

Without $O_M\le U$, §5 gives two additional tests on the whole
index-two row. In particular if $B^4\le K$, a certain explicit
two-coordinate map on $T_0$ must have image of order at least four.

In particular, if $[S:U]=2$, $O_M\le U$ and $I$ is elementary,
the branch is closed for **every** $k$, not just $k\le4$. In the
non-elementary case this still closes $B^2\not\le I$ regardless
of the exponent or size of $I$. A simpler sufficient hypothesis
for $O_M\le U$ here is $B\cap\Phi(M)\le S$, since §2 proves
$\Omega(S)=U$.

## 2. The binary action and a sharp comparison

The following repeats the index-two calculation to specify its range.
Use additive notation on $B$, and $\beta_g b=[b,g]$ for $g\in M$.
Choose $p\in S-U$; define $\rho,\mu_g:B\to\mathbb F_2$ as the
coefficients of $p$ modulo $U$ in $2b,\beta_g b$. Put
$y_g=\beta_g p\in U$. Since $\beta_g U=0$,

$$
 (g^2-1)b=(2\beta_g+\beta_g^2)b=(\rho(b)+\mu_g(b))y_g .
$$

Thus $g^2\in H$ by the fixed-index bound. In particular $A\le H$,
$\Phi(M)\le H$, and $\Phi(N)\le J$ by isomorphism. Some $y_g\ne0$
because $p\notin Z(M)$. For all such $g$, $\mu_g=\rho$; for the
others $\mu_g=0$ by multiplying by one of the former ($\mu$ and
$y_g$ add under multiplication). If $\rho=0$, then $[B,M]\le U$,
forbidden by L3 §3. For $\rho(b)=1$, $2\beta_g b=\beta_g(2b)$
gives $2p=y_g$ whenever $y_g\ne0$. Thus $p$ has order four,
$\Omega(S)=U$ and

$$
 B^4=S^2=[S,M]=\langle y\rangle,\qquad y=2p\in R-\{1\}.
$$

Here $y$ is central in $P$ since $B^4$ is normal of order two.
Moreover $T\le\ker\rho$: otherwise $\ker\rho$ supplements $D$ in
$M$ and acts through $U$, again forbidden by L3 §3. Consequently
there is one nonzero direction $v_0$ with $\rho=0$; the other two
have $\rho=1$. We may take $p\in 2B$ from now on. If $p\notin I$,
some $\ell\in L$ moves $p$, so $[b,\ell]\in p+U$ when $\rho(b)=1$.
Normality puts this commutator in $T_0$, whence $S\le T_0$.
This also holds if $p\in I$. In particular $[B,C]$ is elementary:
$[b,c]^2=[b^2,c]=1$ since $C$ centralizes $T_0$.

We next sharpen L3 (9). Both $S,S_*$ lie in $D$, as $C$ projects
with order two. Put $m=S\cap\Phi(M)$, $m_*=S_*\cap\Phi(N)$.
They have equal orders by isomorphism. Expanding in $M=DB$ gives
$\Phi(M)=A m$, whereas $A m_*\le D\cap\Phi(N)$ and the latter
has index two in $\Phi(N)$. Hence

$$
 2\le |A\cap S_*|/|A\cap S|.
$$

But $A\cap W=A\cap R$ as $A\le H$, and $[S_*:W]=2$. Thus the ratio
is exactly two, $A\cap S=A\cap R$, and $A\cap S_*$ contains a
representative of $S_*-W$. The order comparison is sharp and gives

$$
 \Phi(N)\cap D=A m_*\le A W,\quad
 \Phi(N)=\langle A m_*,t^2\rangle,\quad
 N'\le AW,\quad \Phi(N')\le K .
 \tag{1}
$$

Indeed $W$ is elementary central in $N$. Also
$K(M)=K\langle y\rangle$ since $A$ centralizes $B$, $\Phi(M)\le AS$
and $B^4\le K(M)$.

## 3. Two tests before the cut

**If $p\notin I$, then $y\in K$.** On $v_0$, with lift $b_0$,
$[b_0,J]\le\Omega(I)$: use $J=LC$, $[b_0,L]\le U$ and the
elementary cross-commutators above. Thus
$[G_{v_0},J]\le [N,J]\Omega(I)$, since the right side is normal in
$P$. As $I$ centralizes $J$, we have
$\Phi([G_{v_0},J])=\Phi([N,J])$. The left rule is intrinsic in the
line, so by inclusion and equal orders this equality holds on every
line. With $\ell$ as in §2, $[b,\ell]^2=y$ on either $\rho=1$
direction. Hence $y\in\Phi([N,J])\le\Phi(N')\le K$ by (1).

For the rest impose $O_M\le U$, equivalently $O_N\le W$. Set
$d_b=[b,t]\in T$ and $r_b=d_b^2=[b^2,t]$. Since $S$ is normal in
$P$ and $|S/U|=2$, $r_b\in U\cap A\le R$. Also

$$
 [T,D]\le U\cap A\le R,\qquad [d_b,t]\in R,\qquad
 [d_b,\Phi(N)]=1 .
 \tag{2}
$$

The first follows from $T\le\ker\rho$. For the second, $[d_b,t]$
has square $[d_b^2,t]=1$ and belongs to $B\cap AW$ by (1).
Since $A\le H$, $B\le H$ and $W\cap H=R$, it lies in
$(A\cap B)R$. Its $A\cap B$ factor is an involution or trivial,
hence belongs to $O_M\le U$, and $A\cap U\le R$. This proves (2):
the commutator with $d_b$ on $N$ is now a homomorphism into $R$.

For any fixed lift $b$ put $E_b=\langle b^2,[b,D]\rangle\le S$.
In the next display the product denotes a subgroup:

$$
 \Phi(G_{bD})=\Phi(N)\,E_b\,\langle d_b\rangle .
 \tag{3}
$$

Indeed the factors on the right are in the Frattini subgroup.
They form a subgroup centralizing across factors, since $E_b,d_b$
lie in the abelian $B$, (2) holds, and $\Phi(N)\le J$ need not
centralize $T_0$ but **does** centralize $S$: $A$ centralizes $B$,
$W$ centralizes $T$, and $[S,t]\le U$ with $[S,t]\le R$ since
$S=\langle U,p\rangle$ and $p\in2B$. Apply (1). The product
is normal in $G_{bD}$: conjugating $E_b,d_b\subset D$ by $N$
changes them by elements of $N'\le\Phi(N)$, $B$ centralizes them,
and $\Phi(N)$ is normal. Modulo this product the generators
$N,b$ commute and square to one. In particular

$$
 K(G_{bD})=K(N)\, E_b^2\,\langle r_b\rangle .
 \tag{4}
$$

On $v_0$, $E_{b_0}\le U$. If $b_0^2\in R$ then $r_{b_0}=1$,
so $K(G_{v_0})=K(N)$ and equality follows on every line. The
other lines give $y\in K(N)$ by (4); thus $K(M)=K\langle y\rangle
\le K(N)$, equality by orders. This nontrivial common subgroup
is in $D$ (use $K(M)\le D$), contradicting F13. Therefore
$b_0^2\in U-R$, proving assertion 2 of the theorem.

## 4. The new cut when $y\in K$

Suppose $y\in K$. Then $K(M)=K(N)=K\ne1$ by inclusion and orders.
By (4), every line has

$$
 K(G_v)=K\langle r_b\rangle,\qquad r_b\notin K,
 \tag{5}
$$

since equality with $K$ on one line would give it on all lines
and allow descent. Take $b_1$ on a $\rho=1$ line and
$b_2=b_0 b_1$ on the other. Because $B$ is abelian,
$r_{b_0}=z$ and $r_{b_2}=z r_{b_1}$. These three vectors are
distinct nonzero modulo $K$; in particular the line subgroups in
(5) meet pairwise in $K$.

Use the intrinsic line rules

$$
 Q_v=\Omega(C\cap\Phi(G_v)),\qquad Y_v=C_{G_v}(Q_v).
$$

Here $C$ is intrinsic in the lines, not an externally marked
subgroup. Each $Q_v$ contains $O_N$. By (3), (5) every element of
$Q_v$ has the form

$$
 x=n s,\qquad n\in\Phi(N),\quad s\in E_b .
 \tag{6}
$$

Indeed even powers of $d_b$ belong to $A\le\Phi(N)$ as $d_b\in D$,
and an odd power is impossible by squaring (3), since
$n^2,s^2\in K$ but $r_b\notin K$. On $v_0$, $s\in U\le C$ and has square one,
so $n\in O_N$. We obtain

$$
 O_N\langle b_0^2\rangle\le Q_{v_0}\le O_N U\le W U .
 \tag{7}
$$

If $O_N\not\le R$, an element of $W-R$ in it is moved by every
exterior lift; hence $Y_v\le N$ for all $v$. On $v_0$, (7) gives
$D\le Y_{v_0}$, so $K(Y_{v_0})=K$. Since all $K(Y_v)$ are
intrinsic, of equal orders and contained in $K(N)=K$, they all
equal $K$, giving F13.

It remains that $O_N\le R$. Now $Q_{v_0}\le U$ and contains
$b_0^2\notin R$. Thus

$$
 [Q_{v_0},G_{v_0}]=\langle z\rangle\le K(G_{v_0}),\qquad
 Y_{v_0}=G_{v_0}\cap MC .
$$

Consequently, on **each** line $[Q_v,G_v]$ has order two and
is contained in $K(G_v)$, and $Y_v$ has index two and contains
every involution of $G_v$. These are intrinsic assertions; in
particular the involution assertion uses no transport of the
marking $MC$.

**Claim.** $D$ centralizes both $Q_{v_1}$ and $Q_{v_2}$.

For $i=1,2$ no element of $Q_{v_i}$ lies in $U-R$, since that
would put $z$ in $K(G_{v_i})$, contrary to (5). If $x=n s$
in (6) has $s\in U$, then $n\in O_N$ and $x\in R$.
Otherwise $s b_i^{-2}\in U$; this element is in $\Phi(G_{v_i})$
and in $C$ and hence must be in $R$. Thus every noncentral
element (meaning outside $R$) of $Q_{v_i}$ lies in
$\Phi(N)b_i^2 R$.

Choose $x_i\in Q_{v_i}-R$, which exists by the order-two
commutator assertion. Because $b_1^2 b_2^2=b_0^2 b_1^4$
and $b_1^4=y\in R$, we have $x_1x_2\in\Phi(N)b_0^2 R$
($\Phi(N)$ centralizes $S$). This is an involution or identity
in $C$, so

$$
 x_1 x_2\in O_N b_0^2 R\subset U-R .
$$

For the last step write $x_1x_2=n b_0^2 r$, $r\in R$, and
square, using $b_0^2\in U\le C$. It follows that
$[x_1x_2,t]=z$ and $[x_1,d]=[x_2,d]$ for every $d\in D$:
the commutators lie in central groups of order two and their
product is trivial on $D$. If any common value on $D$ is
nontrivial, then the two order-two groups
$[Q_{v_i},G_{v_i}]$ coincide and lie in
$K(G_{v_1})\cap K(G_{v_2})=K$. This puts $z$ in $K$,
impossible. This works for **any** choices of $x_1,x_2$,
proving the claim.

Now $Y_v$ contains $D$, $t^2$ (the order-two commutator group is
central) and an exterior involution by F4. The latter lies in $MC$,
so together they generate $G_v\cap MC$. By index,
$Y_v=G_v\cap MC$ for every $v$. Write this group as
$DC\langle b\rangle$. Expanding squares gives

$$
 A\le\Phi(Y_v)\le A W\,S\,[B,C].
$$

Indeed $\Phi(DC)\le\Phi(N)\cap D$ and (1) applies. Here $T$
centralizes $AW$; $S,[B,C]\le T$ have squares in $\langle y\rangle$
and $1$ respectively, while $\Phi(AW)=K$. Thus $K(Y_v)=K$
on all lines, a final contradiction by F13. This proves the cut.

## 5. Two additional tests, without the involution hypothesis

Sections 3–4 show $y\notin K$, hence $p\in I$ by the first test,
and $B^2\le I$. Since $p$ has order four this proves the
elementary-$I$ corollary.

Now **drop** $O_M\le U$ but keep $[S:U]=2$. Section 2 and the first
test of §3 still apply. So do $r_b\in R\cap A$, $[T,D]\le R$,
$[S,\Phi(N)]=1$, and (3) as a product of subgroups, because
$\Phi(N)$ is normal. We do **not** assume $[d_b,\Phi(N)]=1$ or
(4). In particular one should not silently replace
$B\cap\Phi(M)$ by $B^2[B,M]$: $A\cap B$ can contribute involutions.

### 5a. The deep case $y\in K$

As before $K(M)=K(N)=K\ne1$. Consider

$$
 \Delta:T_0\longrightarrow (R/(R\cap K))^2,\qquad
 h\longmapsto (h^2,[h,t^2])\pmod{R\cap K}.
$$

This is a homomorphism. Indeed $2T\le U\cap A\le R$ by the
character $\rho$, and $t^2\in J=LC$ acts on $T_0$ as an element
of $L$ since $C$ centralizes $T_0$. Thus $[T_0,t^2]\le[T,D]\le R$.
Equivalently its kernel consists of those $h\in T_0$ with
$h^2\in K$ and $[h,\Phi(N)]\le K$: $T$ centralizes $AW$,
so this follows from (1). This description is independent of $t$.

For every $b\in B-T$ we must have

$$
 d_b\in T_0,\qquad \Delta(d_b)\ne0 .
 \tag{8}
$$

In fact if $d_b\notin T_0$, then (3) gives
$\Phi(G_{bD})\cap J=\Phi(N)E_b$ since $d_b^2\in A$ and
$\Phi(N)E_b\le J$. This has Frattini subgroup $K$.
If $d_b\in\ker\Delta$, the Frattini subgroup of the intersection
is again $K$: modulo $K$, (3) is a commuting product of elementary
abelian groups by the kernel condition. In either case the intrinsic
line rule $\Phi(\Phi(G_v)\cap J)$ equals $K$ on one line and
contains it on the others, giving F13 by equal orders.

As $B$ is abelian, $b\mapsto d_b$ is a homomorphism and $B-T$
generates $B$. Hence $[B,P]\le T_0$ by (8), $[B,D]\le S\le T_0$
and $P=BN$. The kernel of $b\mapsto\Delta(d_b)$ is contained
in $T$, so **$[T_0:\ker\Delta]\ge4$**. In particular, if
$[T_0,\Phi(N)]\le K$ and $[T_0^2:T_0^2\cap K]\le2$ the row is
closed. For example this applies at $k=2$ with $p\notin I$
and $[I^2:I^2\cap K]\le2$: then $T_0=I S$, $I$ centralizes $J$,
$S$ centralizes $\Phi(N)$ and $S^2\le K$.

### 5b. The shallow case $y\notin K$

Here $p\in I$. Put $L_X=\Phi(X')$ for this paragraph only.
By (1) we have $L_N\le K$. As in the proof of (3),
$G_{bD}'=N'\,[b,D]\,\langle d_b\rangle$ (where $[b,D]$ denotes
the subgroup generated by those commutators). Indeed, the right
side is normal and the quotient abelian. Its factors centralize
one another since $N'\le AW$ centralizes $T$. Thus

$$
 L_{G_{bD}}=L_N\langle y^{\rho(b)},r_b\rangle .
$$

For this formula, when $\rho(b)=1$ choose $d\in D$ moving $p$
($M=DB$); then $[b,d]^2=y$. On $v_0$ the index over $L_N$
is at most two. On both other lines it is at least two since
$y\notin K$. Thus $r_{b_0}=z\notin L_N$ and
$r_{b_1},r_{b_2}\in L_N\langle y\rangle$. Their product is $z$.
Consequently

$$
 z\notin K,\qquad zy\in L_N,\qquad
 L_{G_v}=L_N\langle y\rangle\quad\text{for all }v .
 \tag{9}
$$

In particular `movingSquare` is necessary even without `clean`.
Also $d_{b_0}\in T_0$: otherwise $G_{v_0}'\cap J$ lies in
$N'\,[b_0,D]\langle r_{b_0}\rangle$ whose Frattini subgroup is
$L_N$ (the extra factors are elementary and centralize $N'$).
But on both other lines $\Phi(G_v'\cap J)$ contains $L_N$ and $y$,
contradicting intrinsic orders.

## 6. Exhaustive residuals and transfer

Use predicates

* $s_B=[U B^2[B,M]:U]$ (unrelated to the branch's `w.s`);
* `clean` : $\Omega(B\cap\Phi(M))\le U$;
* `deep` : $B^4\le\Phi(\Phi(D))$;
* `inner` : $B^2\le I$;
* `movingSquare` : $B^2\cap U\not\le R$;
* `largeMap` : $[B,P]\le T_0$ and $[T_0:\ker\Delta]\ge4$.
  Here $\ker\Delta=\{h\in T_0:h^2\in K,\ [h,\Phi(N)]\le K\}$
  is a subgroup in the index-two case, as proved in §5a.

All are subgroup products, intersections, commutators, power
subgroups or elementary membership tests in the original $P$.
In particular `clean` can be encoded without an omega functor as
`∀ x ∈ B ⊓ Φ(M), x ^ 2 = 1 → x ∈ U`.

The tree, retaining **all** hypotheses of the input leaf:

| Extra conditions | Conclusion |
|---|---|
| $s_B=1$ | closed by L3 §3 |
| $s_B=2$, `deep`, and (`clean` or not `largeMap`) | **closed here** |
| $s_B=2$, not `deep`, and (not `inner` or not `movingSquare` or $z\in K$ or $zy\notin\Phi(N')$) | **closed here** |
| $s_B=2$, $I$ elementary and $k\le4$ | closed by reviewed L3 §8, independently of `clean` |
| $s_B=2$, not `deep`, `inner`, `movingSquare`, $z\notin K$, $zy\in\Phi(N')$ | open; $I$ non-elementary |
| $s_B=2$, `deep`, not `clean`, `largeMap`, and ($I$ non-elementary or $k\ge8$) | open; also (8) |
| $s_B\ge4$ | open |

In the shallow row $y,z$ are the unique nonidentity elements of
$B^4$ and $[U,N]$ respectively, so the last two bit tests can
also be written as subgroup conditions. The index is a power of
two, so this is exhaustive. The overlap
of closed rows can be assigned to either. No assertion is made
that any open row is realizable.

Nothing in the argument requires $n>1$ or $k\ge2$ beyond ensuring
$a>1$. Thus the same implication holds on `fullLarge` and on
`partialOne` with $a>1$. In `fullLarge`, $I=U$ so `inner` is
impossible at $s_B=2$. The proof uses $J=LC$, $U\le I$ and a
common intrinsic $C$ in the lines: it is not a proof for the
mixed or equal-weight siblings.

## 7. GAP controls

`lean/L4b/leaf_O4_strictEven_partialLarge_check.g` runs from
`research/mo-163306`. GAP 4.16.1 gave the following outputs with
all assertions passing:

* Index-two action on abelian normal subgroups (orders 16, 32,
  and a sample at 64): 68 layer tests, 33 with the fixed-index
  bound, all 33 having nonzero fourth powers and the binary
  character relations.
* On index-two extensions at orders 16, 32 there were 3,564
  product/square checks, 88 enlarged double Frattini subgroups,
  30,516 cyclic-modulo-involutions tests (including repeated
  choices of generator), 88 extra-square instances and 176
  involution-intersection tests.
* A permutation control with $b^t=bq$, $b^d=b^{-1}$,
  $w=[d,t]$, $[w,b]=[b^2,t]=q^2\ne1$ gave
  $[|G|,|N|,|D|,|Q|,|C_G(Q)|,|K(G)|,|K(C_G(Q))|]$
  equal to $[2048,1024,256,8,512,4,2]$; the cut recovers
  $K(D)=K(N)$ while $K(G)$ itself is too large.

The inherited L4 script also passed its mixed and diagonal controls
and the small-group scan (`[244208,4556,296,0,0,18382,9452]`):
there were **zero** applicable abelian supplements in its 296
isomorphic kernel markings. These are local tests only, not
verification of the simultaneous witness hypotheses or a substitute
for the proof.
