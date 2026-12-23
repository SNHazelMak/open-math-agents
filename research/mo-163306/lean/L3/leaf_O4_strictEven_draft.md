# L3 — strict weight in O4: the first two intersection indices

**Partial result, both `leaf_O4_strictEven` and `leaf_O4_strictMixed`.**
I do not have a counterexample or a proof of either whole leaf. The new
all-order exclusions are as follows. Use the notation of the L2 O4 draft,
and introduce

$$
 k=[B\cap J:I],\qquad n=[D:FL]=ej/(4a).
$$

* In either projection, the elements $b\in B$ with $[b,M]\le U$ cannot
  project onto the plane. In particular $[B,M]\not\le U$. If $a>1$,
  the kernel centres are elementary, so this also excludes central action
  on the CD bottoms.
* When $n=1$, the even projection requires **$k\ge4$**, and the mixed
  projection requires **$k\ge8$**. The argument does not bound $e$ above.
  In particular the full-product subcase of the mixed leaf at $e=8$
  needs $k=8$.
  In both full-product cases $T_0/U$ must be noncyclic. At $e=8$ the
  group $L$ must act trivially on this elementary plane.
* In the even projection $k=1$ always implies both kernel CD lattices
  are singletons, including when $a>1$.
* Write $S_M=U B^2[B,M]$. The first possible index $[S_M:U]=2$
  is excluded for $j=2,\ k\le4$ with $I$ elementary, even if $n>1$.
  This forces $S_M=T_0$ in the even index-eight argument below.
* The least possible centre rank, $|R|=4$, is excluded if $k=a$
  or $n=1$. It is also excluded for $n=2$ except possibly in the
  even projection with $a/k\ge4$ and $N/FJ$ cyclic.
* The full-product even case $j=2,n=1,e=8$ is excluded entirely.
  Thus $j=2,n=1$ requires $e\ge16$. Both projections at $n=1$
  now require $|P|\ge2^{19}$.

The point of the second assertion is that one can allow arbitrarily many
directions in the CD bottoms. It is the size of the **intersection with
the opposite top** that controls the number of operators outside the
bottoms. The exponent-eight possibility in this calculation cannot just
be discarded: squares of commutators with the intrinsic CD top, and in
one case commutators with its Frattini subgroup, detect it.

## 1. Setup and CD identities

Throughout, impose precisely `w.Branch 1 1`, `w.b = 1`, the plane
condition, `w.s = 1` and one of `O4.strictEven`, `O4.strictMixed` from
`Skeleton.lean`. Thus this is a *minimum* witness, $D=M\cap N$,
$P=MN$, $M/D=V\simeq C_2^2$, $N/D\simeq C_4$. Write $G_v$ for the
overgroup in direction $v\ne0$. Put

$$
\begin{array}{llll}
 H=H_M,&J=H_N,& B=K_M,& C=K_N,\\
 F=H\cap D,& L=J\cap D,& X=H\cap J,& I=B\cap C,\\
 T=B\cap D,& C_0=C\cap D,& T_0=B\cap J,& C_1=C\cap H .
\end{array}
$$

Here $H_Y,K_Y$ are the greatest and least Chermak–Delgado members.
Use $U=\Omega_1 Z(M), W=\Omega_1 Z(N), R=\Omega_1 Z(P)$, and
$u\in U-R$, $w\in W-R$. We have $U,W\le D$, $[U:R]=[W:R]=2$,
$U\cap W=R$. Every lift of a nonzero $v$ moves $w$, since
$W^{G_v}=R$. An odd $t\in N$ (meaning $tD$ generates $N/D$) acts on
$U$ by $[u,t]=z\in R-\{1\}$; in particular all even elements of $N$
fix $U$. Here $[x,g]=x^{-1}x^g$.

I use the reviewed L2 setup and strict-weight consequences
(`L2/leaf_O4_draft.md`, setup and (1), `cosci/c4/test1/report.md`
H2.1, H2.4–5). In particular

$$
 m(P)=m(M)=m(N)=m(G_v)=4m(D),\quad H_{G_v}=J,\quad K_{G_v}=C,
 \qquad M=BD,\quad [C:C_0]=2.
$$

Recall that the equality $H_{G_v}=J$ uses $b=1$ and equal line and
kernel weights. The ambient equalities ensure that $(H,B),(J,C)$ are
optimal in $P$ itself, hence are mutual centralizer pairs there.
$B=Z(H), C=Z(J)$ are abelian and all the displayed subgroups are
$P$-normal. Combining the pairs by taking a join on one side and an
intersection on the other gives $(HJ,I),(X,BC),(HC,T_0)$ optimal in
$P$. The product formula and $|B|=|C|,\ |H|=|J|$ give

$$
 [B:I]=[C:I]=[H:X]=[J:X]=4a,\quad
 [F:X]=a,\quad [L:X]=4a/j,\quad [T:I]=a,
 \quad [T_0:I]=[C_1:I]=k .
$$

For the last equality, $|HC||T_0|=|H||B|$ gives
$[C:C_1]=[B:T_0]$. Also $C_1,T_0\le X$, $H=FB$, $[D:F]=e$,
$[D:FL]=ej/(4a)$, $[H:XB]=[J:XC]=k$. We will use

$$
 [B,C]\le I,\quad C_B(C)=T_0,\quad C_C(B)=C_1,\quad
 [B,P]\le T .
 \tag{1}
$$

Indeed normality gives the commutator assertions (for the last one
use $P'\le D$); the centralizers follow from the optimal pairs.
For $j=2$, $J=LC$, $U\le I$. For $j=4$, $U\le T_0$ since $C$ is
even, but $U\cap I=R$ since $J$ contains an odd element.

**Descent convention.** If a nontrivial subgroup in $D$ is given by
the same intrinsic rule in the two kernels and by an intrinsic rule
in each of the three overgroups (possibly a different rule from the
kernel one), the quotient by it is a smaller witness. Normality follows
from characteristicity in $M,N$, and all isomorphisms pass to the
quotient. In particular we may use $J$ as an intrinsic subgroup of
each $G_v$. Every $G_v-N$ contains an involution: otherwise all three
contain none, all involutions of $M$ belong to $D$, and equal counts
put all involutions of $N$ in $D$ as well. Their generated subgroup
then gives a nontrivial descent.

## 2. Centres for arbitrary $n$

In a group with extremal optimal pair $(H,B)$, if $Y>H$ then
$[B:C_B(Y)]>[Y:H]$ by strict nonoptimality of $(Y,C_B(Y))$.
In particular the fixed index of any element outside $H$ in $M$
is at least four. The same assertions hold for $(J,C)$ in $N$.
For $a>1$ apply the strict inequalities to $JF$ in $N$ and $HL$ in
$M$. Both are proper enlargements by the indices above. This gives

$$
 C_C(F)=IW,\qquad C_B(L)=
 \begin{cases}
 I & j=2,\\
 IU & j=4 .
 \end{cases}
 \tag{2}
$$

Indeed the first centralizer contains $IW$ of order $2|I|$
($w$ moves $B$), but has order strictly less than $4|I|$; the
second has order strictly less than $j|I|$, with the stated lower
bounds. This is the strict analogue of the equal-weight restrictions
of L2; it does **not** require $D=FL$.

Write $Z_0=Z(P), Z_M=Z(M), Z_N=Z(N)$. Since $C_P(N)=Z_N$
(CASETREE F8) and $C_P(B)=H$, $Z_0\le I$ and $Z_N\cap I=Z_0$
by $P=BN$. By (2), $Z_N\le IW$, so $Z_N=Z_0W$ and, by orders,
$Z_M=Z_0 U$. Every $Z(G_v)=Z_0$ since $w$ is moved. Thus the
squares of the five centres equal $Z_0^2$, giving descent unless
trivial. We have proved

$$
 a>1\quad\Longrightarrow\quad Z_M=U,\quad Z_N=W,\quad Z_0=R .
 \tag{3}
$$

For all $a$, $Z(D)=Z_M W$. Indeed $(FW,TW)$ is optimal in $D$
(H2.4, or intersect $(H,B)$ with $D$ and adjoin $w$ to both).
Thus $Z(D)\le TW$, and $T\cap Z(D)=Z_M$ since $T$ centralizes $B$,
$M=BD$ and $Z_M\le D$ (CASETREE F10). When $n=1$, the strict
leaf hypotheses give $I=U$ for $j=2$ and $I=R$ for $j=4$.

## 3. No supplement acting through $U$ — including $a=1$

Let $E=\{b\in B:[b,M]\le U\}$, a subgroup. I claim $ED\ne M$.
Suppose otherwise. Write $A=\Phi(D)$ and $A_Y=Z(Y)\cap\Phi(Y)$.
Throughout, $\Phi(Y)=Y^2$ denotes the subgroup generated by squares
in a finite 2-group. Each $b\in E$ has $b^2\in Z_M$, and the
homomorphism $d\mapsto[b,d]$ into $U$ kills $A$. Thus

$$
 \Phi(M)= A A_M,\qquad Z_N\cap A\le Z_M\cap A.
$$

The inclusion uses $M=DE$. Consequently

$$
 [\Phi(M):A]=[A_M:Z_M\cap A]
 \le [A_N:Z_N\cap A]\le [\Phi(N):A],
$$

and both inequalities are equalities by kernel isomorphism. Thus
$A\cap Z_M=A\cap Z_N=:F_0$ and $\Phi(N)=A A_N$. The case $Z_N\le D$
is already impossible since $\Phi(N)$ contains the square of an odd
element. For the remaining case choose $c\in A_N-D$, necessarily
even, so that the even part of $N$ is $D\langle c\rangle$. For
$b\in E$ we have $[b,c]\in B\cap Z_N=Z_0$ by normality, and
$[b,c]^2=[b^2,c]=1$. Hence $c^2\in Z_0$.

For each $b\in E-T$, choose an involution in $G_{bD}-N$.
It can be written $b d c^i$, $d\in D$, $i=0,1$: its $N$ factor
must be even since an involution cannot generate a cyclic quotient
of order four. The square of this product shows

$$
 b^2\in A\,U\,\langle c^2\rangle .
$$

Indeed $d$ commutes with $c$, $[b,d]\in U$ and $[b,c]\in R$.
For $b\in E\cap D$ the bound is automatic. Since $M=DE$, it follows
that $A_M\le F_0 U\langle c^2\rangle$. Taking squares inside the
abelian centres gives

$$
 A_M^2\le F_0^2\langle c^4\rangle\le
 F_0^2\langle c^2\rangle\le A_N^2 .
$$

The extremes have equal orders. Thus $c^2\in F_0^2$ (the cyclic
2-group generated by $c^2$ modulo $F_0^2$ equals its square).
Dividing $c$ by a square root in $F_0$ gives an involution of
$Z_N$ outside $D$, impossible. This proves the claim. In particular
the image of $E$ in $V$ has order at most two. No hypothesis on
$B^2$ or the exponent of $Z_N$ was needed.

## 4. Rank zero and the first residual rank

First take $j=2,k=1$ at **any** $n$. Then $H=XB$ and $J=XC$,
so $H'=X'=J'$ since the bottoms centralize the tops. This descends
via the derived subgroup of the CD top unless trivial. Hence
$H=B$, $J=C$, $X=I$. In particular for $n=1$ we have $M=HL$,
$L\le C$ and $[B,M]\le I=U$, impossible by §3. For $j=4,n=1$ the
case $k=2$ is already excluded in the Lean leaf hypotheses.

Now assume $n=1$ and either $(j,k)=(2,2)$ or $(4,4)$. Thus $M=HL$,
$I=U$ or $R$ respectively, and $[T_0:U]=2$ in both cases. The pairing
in (1) has elementary values, and both $B,C$ centralize its values.
Consequently

$$
 B^2\le T_0,\quad C^2\le C_1,\quad [L:X C_0]=2.
 \tag{4}
$$

For the index use $[L:X]=4a/j$ and $[C_0:C_1]=2a/k$. Choose
$\ell\in L-X C_0$, so $L=X C_0\langle\ell\rangle$. On $B$ use
additive notation and set $\beta=\ell-1$. Choose $p\in T_0-U$.
Then $\beta B\le T_0$, $\beta U=0$, $y=\beta p\in U$ by normality
and the index two. Moreover $y\ne0$: otherwise $p$ centralizes $L$
and $H$, contrary to (3). For $b\in B$, let $\rho(b),\mu(b)$ be
the coefficients of $p$ modulo $U$ in $2b,\beta b$ respectively.
These are binary characters. We obtain

$$
 (\ell^2-1)b=(2\beta+\beta^2)b=(\rho(b)+\mu(b))y .
$$

As $\ell^2\in D$, the fixed-index bound in $M$ gives $\ell^2\in X$
and $\rho=\mu$. If $\mu=0$, $[B,M]=[B,L]\le U$ by (1) and the
generators of $L$. Otherwise $2\beta b=\beta(2b)$ for $\mu(b)=1$
gives $2p=y$. Hence

$$
 \mu\ne0,\qquad 4B=2T_0=\langle y\rangle,\qquad
 [T_0,M]=\langle y\rangle,\qquad \Phi(M)\le\Phi(D)T_0.
 \tag{5}
$$

Here and below the nonzero vector $y$ denotes also the corresponding
involution in multiplicative formulas. The last inclusion follows by
expanding squares in $BD$. Every $b\in\ker\mu$ acts through $U$ on
$M$, so §3 implies $T\le\ker\mu$ (otherwise the hyperplane
$\ker\mu$ would project onto $V$). Both values of $\mu$ therefore
occur on exterior directions, with a unique nonzero direction $v_0$
of value zero. From (5),

$$
 1\ne\langle y\rangle\le \Phi(\Phi(M))\le
 \Phi(\Phi(D))\langle y\rangle .
 \tag{6}
$$

The upper bound uses $[T_0,\Phi(D)]\le\langle y\rangle$.

## 5. Even projection: square the commutators with the common top

Here $J=LC$. Since $M/H=L H/H$ is generated by the image of $C_0$
and $\ell$, it is elementary by (4), $\ell^2\in X$ and
$[C_0,\ell]=1$. Thus $N/J$ is elementary by isomorphism, and
$\Phi(N)\le J$.

For $b$ over $v_0$, $[b,J]\le U$ by (1) and $\mu(b)=0$.
Consequently $[J,G_{v_0}]\le[J,N]U$ and
$$
 \Phi([J,G_{v_0}])=\Phi([J,N])
$$
because $U$ is elementary and centralized by the even subgroup $J$.
This is an intrinsic line invariant ($J=H_{G_v}$). Equal orders and
inclusion give equality for all three lines. On a line with $\mu=1$,
$[b,\ell]^2=y$, whence $y\in\Phi([J,N])\le\Phi(\Phi(N))$.
Now (6) and kernel isomorphism give

$$
 \Phi(\Phi(M))=\Phi(\Phi(N))\ne1.
$$

For descent, **do not assume** that $\Phi(G_v)\le J$. By (1), (4)
we have $\Phi(G_v)\le\Phi(N)T$, and hence

$$
 \Phi(N)\le \Phi(G_v)\cap J\le\Phi(N)T_0 .
$$

Since $[T_0,J]\le\langle y\rangle$ by (5) and $J=LC$,
$\Phi(\Phi(G_v)\cap J)=\Phi(\Phi(N))$. This supplies the requisite
intrinsic rule in each overgroup and proves the even exclusion.

## 6. Mixed projection: use the square of the odd operator

Here $P=HJ$, $N=FJ$, $I=R$. Choose $t\in J$ odd and put
$\alpha=t-1$ on $B$. Then $\alpha B\le T_0$, $\alpha p=\delta\in U$,
$\alpha U=\langle z\rangle$. Write
$t^2=c\ell^\eta x$, $c\in C-C_0$, $x\in X$, $\eta\in\{0,1\}$,
using $J$'s even part $LC$. As $(2\alpha+\alpha^2)B\le U$ and
$(c-1)B\le R$, the equality $\mu\ne0$ forces $\eta=0$.
In particular $\alpha\delta=0$ by applying $t^2-1$ to $p$, so
$\delta\in R$.

Let $\nu(b)$ be the coefficient of $p$ modulo $U$ in $\alpha b$.
For any lift over $v_0$, $2b\in U$ and
$$
 \nu(b)y=2\alpha b=\alpha(2b)\in\langle z\rangle .
$$
If $y\ne z$, this gives $\nu(b)=0$. In that case $[b,N]\le U$
using $N=FJ$ and the generators $X,C,\ell,t$ of $J$, and $2b\in U$.
Thus $\Phi(G_{v_0})\le\Phi(N)U$, whose square subgroup is
$\Phi(\Phi(N))$ since $\Phi(N)$ is even. By equal orders and
inclusion all $\Phi(\Phi(G_v))$ equal $\Phi(\Phi(N))$. On a
$\mu=1$ line this contains $b^4=y$. Again (6) gives descent.

It remains that $y=z$. For $b$ with $\mu(b)=1$, the equation
$\nu(b)y=\alpha(2b)\equiv\delta\bmod\langle z\rangle$ gives
$\delta\in\langle z\rangle$. Thus
$$
 [B,N]\le T_0,\qquad [T_0,N]\le\langle z\rangle,\qquad
 T_0^2=\langle z\rangle.
 \tag{7}
$$

Define $Q(Y)=[\Phi(Y),Y]\,\Phi(\Phi(Y))$. We claim $z\in Q(N)$.
Indeed $[B,J']\le\langle z\rangle$ by (7): modulo that line each
map $g\mapsto[b,g]$ on $J$ is a homomorphism. Since $J'\le D$,
the fixed-index bound implies $[B,J']=1$. The action of $\Phi(J)$
on $B$ is therefore generated by the actions of the squares of
$X,C,\ell,t$. Only $t^2=c x$ can act nontrivially, and
$(t^2-1)B\le\langle z\rangle$ by (7). The action is nontrivial
because $c\notin H=C_P(B)$. If $z\notin Q(N)$, then $T$ centralizes
$\Phi(J)$, as $[T,\Phi(J)]\le Q(N)\cap\langle z\rangle$.
The nonzero binary character $b\mapsto[b,t^2]$ on $B$ would factor
through $V$, so one exterior direction centralizes $\Phi(J)$ and the
other two do not (using lifts in $B$). Thus $[\Phi(J),G_v]$ equals
$[\Phi(J),N]$ on that first line but is strictly larger on the others,
since $[\Phi(J),N]\le Q(N)$. These are intrinsic subgroups, proving
the claim.

Finally (7) implies $[B,\Phi(N)]\le\langle z\rangle$ by the same
homomorphism argument modulo $\langle z\rangle$, using also that
$T_0/\langle z\rangle$ is elementary. Since
$\Phi(G_v)\le\Phi(N)T_0$, it follows that $Q(G_v)=Q(N)$.
Likewise $Q(M)\le Q(D)\langle z\rangle\le Q(N)$ by (5), or by
applying (7) with $D$ in place of $N$. Equal kernel orders give
equality. As $z\ne1$ we have the final descent.

## 7. Larger intersections when $n=1$

Throughout this section $M=HL$, $[B,M]\le T_0$, and the pairing
argument of (4) still gives $2B\le T_0,\ 2C\le C_1$. Also

$$
 A=L/XC_0\text{ acts faithfully on }T_0,\qquad
 |A|=[T_0:U]=2k/j,\qquad C_{T_0}(L)=U.
 \tag{8}
$$

Indeed $C_P(T_0)=HC$ by the optimal pair $(HC,T_0)$; intersecting
with $L$ gives $XC_0$. The orders follow by (4)'s index calculation
without restricting $k$, and the fixed group by $M=HL$, (3).

### The quotient $T_0/U$ cannot be cyclic

By §§4–6 it suffices to consider order $2^m$ with $m\ge2$. Choose
$r$ generating modulo $U$. Then $2^{m-1}r$ is fixed by $L$ if
$2^m r=0$: the multiplier on $r$ modulo $U$ is odd, and multiplying
an error in $U$ by $2^{m-1}$ kills it. This contradicts (8), so
$2^m r\ne0$ and $\Omega_1(T_0)=U$.

The automorphism group of $T_0/U$ has order $2^{m-1}$, so by (8) some
$g\in L$ acts trivially on this quotient but not on $T_0$. Write
$\beta=g-1$. On $T_0$ it has kernel $2T_0+U$ and image a line in
$U$. For $b\in B$, $2\beta b=\beta(2b)\in U$, hence
$\beta b\in 2T_0+U$: indeed its class has order at most two in a
cyclic group of order at least four. Thus $\beta^2 b=0$, and the
image of $g^2-1$ on $B$ is contained in the single line $\beta T_0$.
The fixed-index bound forces $g^2$ to centralize $B$, so
$2B\le\ker(\beta|_{T_0})=2T_0+U$.

Each exterior direction now has a lift $b\in B$ with $2b\in U$ by
subtracting a member of $T_0$. All its differences under $M$ belong
to $T_0$ and are killed by two, hence lie in $U$, contradicting §3.

### A plane with nontrivial $L$-action

Suppose $T_0/U$ is elementary of order four, and $[B,P]\le T_0$.
The latter condition always holds for $j=4$ here since $P=HJ$,
and for either $j$ if $k=a$ since $T=T_0$. We show $L$ acts
trivially on $T_0/U$.

Suppose not. Its image has order two; choose $p,r\in T_0$ projecting
to a basis so that a lift $\ell\in L$ of the nontrivial action has
$\beta r=p\bmod U$ and $\beta p=y\in U$ for $\beta=\ell-1$.
The kernel of the action in $A$ has order two. Its nonidentity
element acts by a difference into $U$ which kills $p$: it commutes
with $\beta$ on $T_0$ since $|A|=4$, and kills $U$. Hence $y\ne0$
by (8). Also $2p=0$ since $2\beta r=\beta(2r)=0$.
Thus $(\ell^2-1)r=y$, so $A$ is cyclic of order four generated by
the image of $\ell$. In particular $L=XC_0\langle\ell\rangle$.
Moreover $[T_0,L,L]=\langle y\rangle$ (left-associated subgroup
commutators), so $y\in R$ by normality in $P$.

For $b\in B$ let $\mu(b)$ be the $r$-coefficient of $\beta b$
modulo $U$. It is nonzero as a character: otherwise $\beta B$
lies in $S=U+\langle p\rangle$, of exponent two, and $\ell^2-1$
on $B$ has image in $\langle y\rangle$, contradicting the fixed-index
bound and $(\ell^2-1)r=y$. Since $\beta^3 b=\mu(b)y$, we have
$\gamma_4(M)\ne1$.

Choose $t\in N$ odd and put $\alpha=t-1$. On $T_0/U$ the whole
$P$-action has order two, so $\alpha r\equiv\epsilon p\bmod U$,
$\alpha p\in U$, for $\epsilon\in\{0,1\}$. Conjugation by $t$ on the
cyclic group $A$ is by $1$ or $-1$. Thus the discrepancy between
$\alpha\beta$ and $\beta\alpha$ on $B$ is the difference of the two
actions of $\ell t$ and $t\ell$, which differ by an element of
$XC_0\ell^{2\sigma}$ for a fixed bit $\sigma$. On $r$ this
discrepancy belongs to $\langle y\rangle$, since $XC_0$ centralizes
$T_0$ and $\ell^2-1$ maps $T_0$ to that line. As $\beta r\in p+U$,
$\alpha U=\langle z\rangle$ and $\beta\alpha r=\epsilon y$, we get
$\alpha p\in\langle y,z\rangle$. Hence $[S,N]\le R$.

Modulo $U$ the discrepancy on $b\in B$ equals
$\sigma\mu(b)p$: $XC_0$ acts trivially there, and $\ell^2-1$
induces $\beta^2$ modulo $U$ since $2T_0\le U$. Applying this
difference to a conjugate of $b$ gives the same class since
$[B,P]\le T_0$ and $\beta^2 T_0\le U$. Therefore for
$b\in\ker\mu$ we have $\alpha\beta b\in U$ and $\beta\alpha b\in U$,
so $\alpha b\in S$. Such a $b$ exists outside $T$ since the latter
has index four. Now $[b,N]\le S$ using $N=\langle F,L,t\rangle$,
and $[S,N]\le R$ gives $[b,N,N,N]=1$.

For clarity, adjoining $b$ to $N$ leaves its fourth term unchanged.
Indeed $B$ is abelian and normal; for $g\in N$ write $D_g=g-1$
on $B$. Any product of three or more such differences kills $b$.
For $g\in\gamma_i(N)$ the difference $D_g$ is a sum of products
of at least $i$ differences, by induction using
$gh-hg=D_gD_h-D_hD_g$ and $gh-1=D_g+D_h+D_gD_h$ (inverse group
elements also have the form $1+D_{g^{-1}}$). Therefore a simple
commutator of weight four in the generators $N,b$ vanishes whenever
it involves $b$, wherever $b$ occurs. This suffices by normal
generation of the fourth term by those commutators; $\gamma_4(N)$
is normal in $P$. Thus $\gamma_4(G_{bD})=\gamma_4(N)$, and all three lines
have this same subgroup by orders and inclusion. Adjoining $b$ to
a different line likewise yields $\gamma_4(P)=\gamma_4(N)$, since
its action on $B$ is still just that of $N$ by $P=BN$.
By kernel isomorphism this also equals $\gamma_4(M)\ne1$, a
contradiction by descent.

## 8. An intrinsic defect, including some proper products

For both projections and all $n$ set

$$
 S_M=U B^2[B,M],\quad S_N=W C^2[C,N],\quad A_0=\Phi(D).
$$

These are transported by any kernel isomorphism and lie in $D$:
for $S_N$ use the order-two projection of $C$ and $N'\le D$.
As $\Phi(M)\le A_0 S_M$ and $S_M\cap\Phi(M)$ corresponds to
$S_N\cap\Phi(N)$, while $\Phi(N)$ projects with order two, we get

$$
 |A_0\cap S_N|\ \ge\ 2|A_0\cap S_M|.
 \tag{9}
$$

Indeed $[\Phi(M):A_0]=[S_M\cap\Phi(M):S_M\cap A_0]$, whereas
$[\Phi(N):A_0]\ge 2[S_N\cap\Phi(N):S_N\cap A_0]$.

Suppose $[S_M:U]=2$, and pick $p\in S_M-U$. The following argument
does not require $n=1$. For $g\in M$ put $\beta_g=g-1$ on $B$,
$y_g=\beta_g p\in U$ and let $\mu_g,\rho$ be the coefficients of
$p$ in $\beta_g b,2b$ modulo $U$. As in §4, $g^2-1$ has image in
$\langle y_g\rangle$ and hence vanishes. Thus $M/H$, and therefore
$N/J$, are elementary. If some $y_g\ne0$, then $\mu_g=\rho$ for
every such $g$. For $h$ with $y_h=0$, applying this also to $gh$
gives $\mu_h=0$, since these characters add under multiplication
($M$ fixes $S_M/U$). Thus $\rho\ne0$ by §3 and all nonzero $y_g$
equal $y=2p$ by $2\beta_g b=\beta_g(2b)$. As before $\rho$ kills
$T$ and (6) holds with $S_M$ in place of $T_0$ in its proof.

Now assume $j=2$, $I$ elementary and $k\le4$. If $a=1$ then
$I=T$ is elementary and $Z_M\le T$, hence $Z_M=U$.
In all cases $Z_M=U$ by this observation or (3), so some
$y_g\ne0$ and $p$ has order four. This rules out $a=1$ and gives
$p\notin I$. By (2) some $\ell\in L$ moves $p$. Hence
$[B,\ell]$ contains a member of $p+U$, and $U\le T_0$ gives
$S_M\le T_0$. Put $S=S_M I$. Then $[T_0:S]=k/2\le2$,
$S^2=[S,J]=\langle y\rangle$ since $J=LC$, $C$ centralizes
$T_0$, and $I$ is elementary central in $J$.

On the unique exterior direction where $\rho=0$, $[b,J]\le I$
because $[b,L]\le U$ and $[b,C]\le I$. The comparison of
$\Phi([J,G_v])$ in §5 works with $I$ in place of $U$, and
$[b,\ell]^2=y$ on the other directions. Thus again
$\Phi(\Phi(M))=\Phi(\Phi(N))\ne1$.

It suffices to find **one** line with
$\Phi(G_v)\cap J\le\Phi(N)S$: the intrinsic subgroup
$\Phi(\Phi(G_v)\cap J)$ will equal $\Phi(\Phi(N))$ there and
hence on all lines by inclusion and orders. For odd $t\in N$ and
any lift $b\in B-T$, write $d_b=[b,t]\in T$. Since
$[b,D]\le S_M$, $[b,t^2]\le S$ by $t^2\in J$, and
$d_b^2=[b^2,t]\in U$ by $P$-normality of $S_M$ and $U$,
the subgroup $S\langle d_b\rangle$ is $N$-stable: $D$ changes
$d_b$ by elements of $S_M$ and $d_b d_b^t=[b,t^2]$. It is
centralized by $B$. Therefore

$$
 \Phi(G_{bD})\le \Phi(N)S\langle d_b\rangle .
$$

If some $d_b\notin T_0$, intersecting with $J$ gives the desired
bound since $d_b^2\in S$ and $\Phi(N)\le J$. Otherwise all
exterior lifts have $d_b\in T_0$, hence so do all $b\in B$ by
multiplicativity. The map $b\mapsto d_b S$ into $T_0/S$ has
kernel of index at most two, yielding an exterior lift with
$d_b\in S$. This proves the exclusion.

## 9. A moved involution and the smallest centre

The two independent commutators $[w,b]$ for lifts of a basis of $V$
span a plane $Z\le R$: $b\mapsto[w,b]$ is a homomorphism on $B$
with kernel $T$. Assume $|R|=4$, so $Z=R$. Fix a kernel isomorphism
$f:M\longrightarrow N$ and set $h=f(w)$. Then $h$ is an even
involution, and

$$
 [h,N]=[h,C]=f(R)\le W.
$$

If $f(R)=R$ we can descend by $R$ using this specific $f$ and
$\Omega_1Z(G_v)=R$ on each line. Thus the homomorphism
$\lambda:N\to W/R$, $\lambda(x)=[h,x]R$, is nonzero even on $C$.
Here $W\cap H=R$ since $H$ centralizes $B$. It follows that $h$
cannot belong to $FJ$, as $[FJ,C]\le C_1\le H$. In particular $n>1$
since $h\in DC$.

In fact $h$ acts nontrivially on $B/T_0$. Otherwise $h$ and each
$b\in B$ commute as operators on $C$, since $[h,b]\in T_0\le J$.
Choose $c\in C$ with $\lambda(c)\ne0$. Commuting the differences
on the abelian $C$ gives

$$
 [[c,h],b]=[[c,b],h]\in[I,h]\le R\cap f(R).
$$

The left side ranges over $Z$ whereas the right lies in a group of
order two. This proves $k<a$, since $P$ acts trivially on $B/T$.

Now let $n=2$. Then $[N:FJ]=e/a=4n/j\le4$, so $N'\le FJ$.
We must have $W\cap D'\le R$: otherwise $w\in D'R\le M'H$,
whence $h\in N'J\le FJ$. In particular $\lambda$ kills $L$:
write $h=d c'$ with $d\in D,c'\in C$; $c'$ centralizes $L$, and
normality of $D'$ gives $[h,L]\le D'$. It kills $F$ too since
$[h,F]\le H$. For odd $t$, $\lambda(t^2)=0$; therefore $t^2$
cannot belong to $FJ$. Indeed, if it did, its even projection would
allow $t^2=f_0\ell c$ with $f_0\in F,\ell\in L,c\in C-C_0$,
forcing $\lambda(c)=0$ and hence $\lambda(C)=0$ since $C_0\le L$.

This excludes $j=4$ by taking $t\in J$. For $j=2$, $N/FJ$ must be
cyclic of order four, with $hFJ=t^2 FJ$ since the even part has
index two. But $FJ$ acts trivially on $B/T_0$ by normality, and
$t^2$ does too if $[T:T_0]=2$: $t$ acts trivially both on $B/T$
and on the order-two group $T/T_0$, so twice applying $t$ fixes
each element modulo $T_0$. This proves the additional bound.

For a quantitative consequence, $T_0C_1\le X$ has order $k^2|I|$
since $T_0\cap C_1=I$. In fact it equals $Z(X)$: $C_P(X)=BC$, and
an element $bc\in X$ with $b\in B,c\in C$ has $b\in J,c\in H$.
Thus

$$
 |P|=16ea|X|\ \ge\ 16ea\, k^2 |I|.
$$

At $n=1$, the even case has $a=e/2\ge4$, $k\ge4$ and $|I|=2|R|\ge16$,
giving $|P|\ge 2^{17}$. The mixed case has $a=e\ge8$, $k\ge8$ and
$|I|=|R|\ge8$, giving $|P|\ge 2^{19}$. If $X$ is nonabelian both
bounds improve by a factor of at least four.

## 10. The full-product even projection at index eight

Assume $j=2,n=1,e=8$, so $T=T_0=S_M$, $k=a=4$ and $I=U$.
I rule out $M/H\simeq L/X$ not elementary abelian, then exclude
the elementary case separately. In this section use $f$ for a chosen
kernel isomorphism and $Z=[w,B]$ as in §9, **without** assuming
$Z=R$. The local bit $s$ below records a square in $T$, not the
branch parameter `w.s`. Differences act on the left in operator
products, so $(i t)$ acts by first applying $i$, then $t$.

First $C/C_1$ is a plane by (4), with basis the images of $w$ and
any $c\in C-C_0$. For $b\in B-T$ the map $d\mapsto[b,d]$ on $C$
has kernel exactly $C_1$, by the strict fixed-index bound in
$G_{bD}$ (whose top is $J$). Thus the three maps from $B/T$ given by
$w,c,cw$ are injective. Also
$$
 [C,N]\le C_1,\qquad [C,B]\le R .
 \tag{10}
$$
Indeed $[C,F]\le C_1$, and an odd $t\in N$ cannot send $c$ to $cw$
modulo $C_1$: conjugating $[b,c]\in U$ by $t$ would change it by
$[b,w]$ for every $b$, since $b^t\in bT$ and $T$ centralizes $C$.
This is impossible as $[U,t]$ has order two. The same calculation
now shows $t$ fixes $[B,C]$.

### Operators on the two planes

Use additive notation on $B$. By §7, $[T,L]\le U$ and
$A=L/XC_0$ acts faithfully on $T$ by differences into $U$, so
$A$ is elementary of order four. We have $f(T)=S_N\le C_0$
and $u\in f(T)$ since $T=C_B(w)$ and the involution $f(w)$ is even.
Take $p=f^{-1}(u)$; complete it to a basis $p,q$ modulo $U$ of $T$.
Let $\zeta=f^{-1}(z)$, so $[p,M]=\langle\zeta\rangle$. Pick
$g,h\in L$ projecting to a basis of $A$ with $[p,g]=\zeta$,
$[p,h]=0$. Thus $f(g)$ is odd and $f(h)$ even. On $T/U$ the
differences for $g,h$ with values in $U$ have columns
$(\zeta,\epsilon),(0,\delta)$, respectively, with $\delta\ne0$.
Write $y=2q\in U$; $2p=0$ because $p=f^{-1}(u)$. On $B/T$ write
the coefficients modulo $U$ of $2b$ as $(\rho_p,\rho_q)$ and
those of $(i-1)b$ as $\mu_i=(m_i,n_i)$ for $i=g,h$.
These are well defined since $2T,[T,L]\le U$ and $2B,[B,L]\le T$.

Since $h^2\in XC_0=X\langle w\rangle$, its difference has rank zero
or two; on the other hand the difference is
$(2(h-1)+(h-1)^2)b=(\rho_q+n_h)\delta$. Thus $h^2\in X$ and
$n_h=\rho_q$. Commuting the differences with doubling gives
$n_h y=n_h\delta$ and $n_g y=\rho_p\zeta+n_h\epsilon$.

### Nonabelian quotient

Here $[g,h]\in wX$, because $wX$ is central
and $L/X$ is generated by $g,h,w$ modulo $X$. Comparing $gh,hg$
on $B$ gives
$$
 z_b=[w,b]=m_h\zeta+n_h\epsilon+n_g\delta
          =(m_h+\rho_p)\zeta+n_g(\delta+y).
 \tag{11}
$$
Indeed the cross-products of differences are $m_h\zeta+n_h\epsilon$
and $n_g\delta$, and $w-1$ kills $T$. Thus $\delta\ne y$,
$n_h=\rho_q=0$ and $n_g\ne0$. Hence $y=s\zeta$ for a bit $s$,
$\rho_p=s n_g$, $m_h,n_g$ are independent and
$Z=\langle\zeta,\delta\rangle$. After replacing $g$ by $gh$ if
necessary we have $g^2\in X$, since their squares differ by $w$
modulo $X$. This does not change $n_g$. Now
$(m_g+s n_g)\zeta+n_g\epsilon=0$, so changing $q$ by a multiple of
$p$ gives the normal form (put $m=m_h$)
$$
 \mu_g=n_g(q+s p),\qquad \mu_h=m p,\qquad
 [q,g]=0,\qquad [q,h]=\delta .
 \tag{12}
$$
In particular $z_b=m\zeta+n_g\delta$ and $[B,M,M]=Z$. By (10),
$[C,G_v,G_v]=[C,N,N]=f(Z)$ for every $v$: the extra first
commutators are central and $B$ centralizes $[C,N]$. Thus $f(Z)$
is intrinsic on the lines. We must have $f(Z)\ne Z$, or else
descend by $Z$.

**The odd square forces $z\in Z$.**

Set $t=f(g)$, $\alpha=t-1$ on $B$. Conjugation by $t$ fixes $A$
pointwise: its three nonzero elements have distinct images of
their differences on $T$, namely $\langle\zeta\rangle$,
$\langle\delta\rangle$, $Z$, and $t$ fixes $R$. It follows that
$\alpha T\le U$ since $g-1,h-1$ on $T$ have common kernel $U$ and
values fixed by $t$. Thus $(t^2-1)B=(2\alpha+\alpha^2)B\le U$.
As $t^2\in J$ and $J=XC\langle g,h\rangle$ (meaning generated
together), (12) forces $t^2\in XC$, say $t^2=c x$ for $x\in X$,
$c\in C-C_0$. Hence $Y_b=(t^2-1)b$ and $Y_b+z_b$ are both injective
as functions of $bT$.

Suppose $z\notin Z$. Work modulo $\langle z\rangle$ in $U$,
where $\zeta,\delta$ are still independent. Write
$\alpha b=\nu_p p+\nu_q q\bmod U$, with coefficients depending on
$b$. Comparing $gt,tg$ and $ht,th$ on $B$ yields
$$
 n_g\,\alpha(q+s p)+\nu_p\zeta=\sigma_g z_b,\qquad
 m\,\alpha p+\nu_q\delta=\sigma_h z_b .
$$
Here the bits $\sigma_i$ record $[i,t]\in w^{\sigma_i}X$;
the formulas follow by taking cross-products as in (11), using
$\alpha U=\langle z\rangle$. By evaluating on the two basis
directions for $(m,n_g)$ we get, for some bits $d,e_0$,
$$
 \alpha(q+s p)=\sigma_g\delta+d\zeta,\quad
 \alpha p=\sigma_h\zeta+e_0\delta,\quad
 \nu_p=\sigma_g m+d n_g,\quad
 \nu_q=e_0 m+\sigma_h n_g .
$$
If $s=1$, comparing $2\alpha b$ with $\alpha(2b)$ gives
$\nu_q\zeta=n_g\alpha p$ modulo $z$, so $e_0=0$ and
$\nu_q(\alpha p+\zeta)=0$. Thus in either case
$$
 Y_b=\nu_p\alpha p+\nu_q(\alpha q+s\zeta)
     =\nu_p\alpha p+\nu_q\alpha(q+s p)
     =(\sigma_g\sigma_h+d e_0)z_b
     \pmod{\langle z\rangle}.
$$
One of the two injections therefore has image of order at most two,
impossible. This proves $z\in Z$. The same two cross-product equations
before reducing modulo $z$ give $\alpha q,\alpha p\in Z$ by choosing
$n_g=1$ and $m=1$, respectively. Thus $Y_b\in Z$ for all $b$.

### Abelian but not elementary quotient

Now $[g,h]\in X$ and $g^2\in wX$ since $h^2\in X$. Write $m=m_g$,
$l=n_g$. The zero cross-difference and the square of $g$ give
$$
 0=(m_h+\rho_p)\zeta+l(\delta+y),\qquad
 z_b=m\zeta+l(\epsilon+y).
$$
Thus $m,l$ are independent, $\epsilon+y\notin\langle\zeta\rangle$
and $\delta+y\in\langle\zeta\rangle$. In fact $y=s\zeta$ for a
bit $s$: otherwise $l y=n_h\epsilon$ modulo $\langle\zeta\rangle$
forces $\epsilon=y$ there, impossible. Hence $n_h=\rho_q=0$,
$\delta=\zeta$, $\rho_p=s l$, $m_h=l$, and
$Z=\langle\zeta,\epsilon\rangle$. In particular $[B,M,M]=Z$
again, so $[C,G_v,G_v]=f(Z)$ and $f(Z)\ne Z$ as above.

Set $t=f(g)$, again odd. Write $\beta_i=i-1$ on $B$.
Conjugation by $t$ on $L/X$ fixes $wX$ and preserves the unique
rank-one difference on $T$ from $A$, that of $h$. Thus
$$
 g^t\equiv g h^\sigma w^\tau,\qquad
 h^t\equiv h w^\kappa \pmod{X}
$$
for bits $\sigma,\tau,\kappa$. On $T/U$, $t$ therefore fixes $p$
and sends $q$ to $q+\sigma p$: compare the two differences
$\beta_g,\beta_h$ there with values in $Z$, fixed by $t$.
Write $\alpha=t-1$,
$$
 \alpha p=P_1,\quad \alpha q=\sigma p+Q_1,\quad
 \alpha b=a_b p+d_b q\bmod U,\quad
 \beta_h b=l p+E_b,\qquad P_1,Q_1,E_b\in U.
$$
The square $t^2$ is even and lies in $FJ$ since $N=FJ\langle t\rangle$
and the even part is $FJ$. On $B$ its action is therefore that of
$c h^\eta$ with $c\in C-C_0$: a $g$ factor is impossible because
$(t^2-1)b\equiv\sigma d_b p\bmod U$ has no $q$ coefficient.
Thus $\sigma d_b=\eta l$. Write $Y_b=[b,c]$.

Here are the operator calculations, modulo $\langle z\rangle$ in
$U$. In the first two compare $i t$ with $t i^t$ on $b$, for
$i=h,g$ respectively; in the last use $2\alpha+\alpha^2$.
$$
 \begin{aligned}
 l P_1+d_b\zeta&=\kappa z_b,\\
 m P_1+l Q_1+a_b\zeta+d_b\epsilon
    &=\sigma E_b+\sigma(l+d_b)\zeta+\tau z_b,\\
 Y_b&=a_b P_1+d_b Q_1+s d_b\zeta+\eta E_b.
 \end{aligned}
 \tag{13}
$$
For the middle equation the extra terms from $h^\sigma$ are
$\sigma\beta_h(1+\beta_g)(1+\alpha)b$; these give
$\sigma(l p+E_b+(l+d_b)\zeta)$, with the $p$ term cancelling on
the left. All dropped errors from $\alpha U$ lie in $\langle z\rangle$.
The $w$ terms are unchanged because $w$ fixes $T$.

Suppose $z\notin Z$. If $\sigma=1$, then $d_b=\eta l$, so
the first equation gives $\kappa=0$, $P_1=\eta\zeta$. Multiplying
the middle equation by $\eta$ and substituting in the last gives
$$
 Y_b=\eta\big(m\eta\zeta+\eta l\epsilon+
              (l+\eta l)\zeta+\tau z_b+s l\zeta\big)
     =\eta(1+\tau)z_b .
$$

If $\sigma=0$, then $\eta=0$. Write
$P_1=\kappa\epsilon+D_1\zeta$ by the first equation; it gives
$d_b=\kappa m+(D_1+\kappa s)l$. If $s=1$, comparing
$2\alpha b=\alpha(2b)$ gives $d_b\zeta=lP_1$ modulo $z$, so
$\kappa s=0$ in all cases. The middle equation now gives
$$
 Q_1=(\tau+D_1)\epsilon+E_1\zeta,\qquad
 a_b=(\tau+D_1)m+(E_1+\tau s)l
$$
for a bit $E_1$. Substitution in the last gives
$Y_b=(D_1(\tau+D_1)+\kappa E_1)z_b$ modulo $z$.
In either case one of $Y_b,Y_b+z_b$ fails to be injective,
contrary to (10) and its preceding argument. Thus $z\in Z$.
Now (13) first gives $P_1\in Z$, then $l Q_1=\sigma E_b$
modulo $Z$, and finally $Y_b=0$ modulo $Z$ (use
$\sigma d_b=\eta l$). This completes the second case.

### A central coset separates the three lines

In both cases $Z\cap f(Z)=\langle z\rangle$ since $f(\zeta)=z$
and $f(Z)\ne Z$. Put $w_*=f(w)$. Since $[B,N]\le T\le J$
and $B^2\le J$,
$$
 G_v/J=(N/J)\times\langle bJ\rangle,\qquad bT=v.
$$
The intrinsic subgroup $C_{G_v}([C,G_v])/J$ has exactly three
nonidentity elements, represented by $w_*,b,w_*b$. Indeed $B$
centralizes $[C,N]$ by (10) and $[C,b]\le R$, while
$C_M([B,M])=C_M(T)=HW$ by $U[B,M]=T$ and $C_P(T)=HC$:
in (12) and in the abelian nonelementary case the $\mu_i$ together
span $T/U$, and $HC\cap M=HC_0=HW$.
Transport by $f$ gives $C_N([C,N])=J\langle w_*\rangle$.
The multiset of their fixed indices on $C$ is an
intrinsic invariant: $C$ and $J$ are the CD bottom and top, and
$J$ centralizes $C$. The first two indices are four.

On $C$ the differences of $w_*,b$ are maps $A_*,D_b$ with images
$f(Z),Z$ and kernels $f(T),C_1$, respectively. Indeed $[C,b]$ is
a plane in $Z$ because its generators are $z_b,Y_b$.
Both images are central by
(10), so the difference for $w_*b$ is $A_*+D_b$.

The kernels have index four in $C$ and index two in $C_0$.
They are distinct: $w\in f(T)-C_1$, and
$f(T)C_1=C_0$. Their intersection has index eight in $C$.
Choose $x\in C_1-f(T)$ and write $d_*=A_*(x)\ne0$.
On the basis $x,w,c$ modulo the intersection the sum has columns
$$
 d_*,\quad z_b,\quad A_*(c)+D_b(c).
$$
Each of $(d_*,A_*(c))$ and $(z_b,D_b(c))$ is a basis of its
respective plane. The sum therefore has rank two if $d_*=z_b=z$,
rank three if exactly one of $d_*,z_b$ equals $z$, and rank two
if neither equals $z$. For the last case, modulo the first two
columns the two summands in the third both equal $z$; for the
middle case one summand is outside the plane of the first two.
As $z_b$ takes all three nonzero values in $Z$, the multiset cannot
be constant. This proves the contradiction.

For reuse, the same test works whenever $U[B,M]=T$, $[C,b]=Z$ for
every $b\in B-T$ and $f(Z)\cap Z\ne1$. Indeed (10) implies
$f(Z)=[C,f(w)]\le W\cap C_1=R$. If the two planes coincide, on the
direction $z_b=d_*$ the sum has rank one, because the other two
basis vectors $A_*(c),D_b(c)$ are equal modulo $\langle d_*\rangle$.
This already violates the fixed-index bound for $w_*b$ outside $J$.

### Elementary quotient

Now $g^2,h^2,[g,h]\in X$. The equations on the two planes give
$$
  m_g\zeta=n_g(\epsilon+y),\qquad
  m_h\zeta=n_h\epsilon+n_g\delta,\qquad
  \rho_p\zeta=n_h\epsilon+n_g y .
$$
The images of $\mu_g,\mu_h,\rho=(\rho_p,n_h)$ must together span
$T/U$ since $S_M=T$. If $n_g=0$, then $\mu_g=0$ and
$\mu_h=\rho$, but $\rho_p\zeta=n_h\epsilon$ prevents surjectivity.
Thus $n_g\ne0$; changing $q$ by a multiple of $p$ gives
$\epsilon=y$, $m_g=0$. If $y\notin\langle\zeta\rangle$, the last
equation forces $n_h=n_g$, $\rho_p=0$, whence $\delta=y$ and
$m_h=0$, again impossible. Therefore $y=s\zeta$, and
$\delta=\zeta$ by the middle equation and $n_h y=n_h\delta$.
In particular
$$
 [T,L]=[B,M,M]=\langle\zeta\rangle,\qquad
 [C,G_v,G_v]=[C,N,N]=\langle z\rangle.
$$
Here $[T,L]=[B,M,M]$ also follows directly from $\mu_g$ hitting
$q$ and $[q,h]=\zeta$. Thus $\zeta\in R$ by normality and
$\zeta\ne z$ by descent.

Suppose $s=1$. Write $l=n_g$, $r=n_h$. Then
$$
 \mu_g=l q,\quad \mu_h=\rho=(l+r)p+r q .
$$
In particular $l\ne r$. If $r=0$, all these maps vanish on one
exterior direction, and on the others $[b,g]^2=\zeta$. The argument
of §5 applies verbatim with $T^2=[T,J]=\langle\zeta\rangle$:
comparison of $\Phi([J,G_v])$ forces $\zeta\in\Phi(\Phi(N))$;
(6) follows from $\Phi(M)\le\Phi(D)T$ and $[b,g]^2=\zeta$;
then $\Phi(\Phi(G_v)\cap J)$ gives descent.

Otherwise $l,r$ are independent and $T=2B+U$. For odd $t\in N$
write $\alpha=t-1$. Since $\alpha B\le T$, we have
$\alpha T\le\langle\zeta,z\rangle=:Z_1$ and hence $t$ fixes
$T/U$. It fixes $A$ by the faithful action on $T$ through differences
into $\langle\zeta\rangle$. Also $t^2\in J$ and induces a difference
into $Z_1$, so $t^2\in XC$ by independence of the two maps
$\mu_g,\mu_h$. Thus $Y_b=(t^2-1)b$ injects $B/T$ into $Z_1$. Also $U[B,M]=T$
by surjectivity of $\mu_h$.
For $i=g,h$ we have $[i,t]\in w^{\sigma_i}X$. If either bit is
nonzero then $Z\le Z_1$ by comparing the two cross-products
on $B$ (both have image in $Z_1$). Hence $Z=Z_1$ and $[C,b]=Z$
for every exterior $b$. Since $z=f(\zeta)$, the central coset
test just proved gives a contradiction.

If both bits vanish, work modulo $z$. Write $\alpha p=A_1\zeta$,
$\alpha q=A_2\zeta$ and $\alpha b=\nu_p p+\nu_q q\bmod U$.
Comparing $2\alpha b$ with $\alpha(2b)$ and commuting $\alpha$
with $g-1$ gives
$$
 \nu_q=A_1(l+r)+A_2 r,\qquad \nu_p+\nu_q=A_2 l .
$$
Then $Y_b=(A_1\nu_p+(1+A_2)\nu_q)\zeta=0$ modulo $z$, contradicting
injectivity. This finishes $s=1$.

For $s=0$ the necessary form is $T$ elementary,
$\mu_g=l q,\mu_h=l p,\rho=0$ with $l=n_g\ne0$.
On the exterior direction in $\ker l$ we have $[b,J]\le U$, so
$[[G_v,J],J]=[[N,J],J]$ since $J$ fixes $U$. By inclusion and
equal orders this holds on all lines. On either other direction
$[b,g,h]=\zeta$, hence $\zeta\in\gamma_3(N)$. Since
$[B,M,M]=\langle\zeta\rangle$, adjoining $B$ to $D$ gives
$\gamma_3(M)\le\gamma_3(D)\langle\zeta\rangle\le\gamma_3(N)$
(expand commutators modulo $\langle\zeta\rangle$, where $[B,M]$
is central). Thus $\gamma_3(M)=\gamma_3(N)=:K$. Crucially,
**both** $\zeta$ and $z$ lie in $K$ since $[C,N,N]=\langle z\rangle$.

### Last direction when $s=0$

Choose $b_0\in B-T$ over the direction in $\ker l$, and any odd
$t\in N$. As before $\alpha=t-1$ acts on $B$. We show
$$
 [b_0,N,N]\le K .
$$
Since $N=FJ\langle t\rangle$, $F$ fixes $B$, $[b_0,J]\le U$,
$[U,N]=\langle z\rangle$, $[b_0,t]\in T$ and
$[T,J]=\langle\zeta\rangle$, it suffices to show $\alpha^2 b_0\in K$.
Indeed modulo $K$ the first differences on the generators will then
all be central under $N$. Note $t^2\in J$ because $N/J$ is elementary.

If $t$ acts nontrivially on $T/U$, its difference there has image
equal to kernel, a line. Since $T$ is elementary,
$\alpha^2 b_0=(t^2-1)b_0\in U$, so $\alpha b_0$ belongs to
$\alpha T+U$. Thus
$\alpha^2 b_0\in (t^2-1)T+\alpha U\le\langle\zeta,z\rangle$.

Otherwise $t$ fixes $T/U$, hence also $A$: the differences on
$T$ are faithful on $A$ with values in the fixed line
$\langle\zeta\rangle$. Write $[g,t]\in w^{\sigma_g}X$,
$[h,t]\in w^{\sigma_h}X$, $\alpha b=\nu_p(b)p+\nu_q(b)q\bmod U$.
The two cross-products as in the nonabelian case give, modulo $z$,
$$
 l\,\alpha q+\nu_p(b)\zeta=\sigma_g z_b,\qquad
 l\,\alpha p+\nu_q(b)\zeta=\sigma_h z_b .
$$
At $b=b_0$ these imply
$\sigma_h\nu_p(b_0)+\sigma_g\nu_q(b_0)=0$ since $\zeta\ne z$.
Taking $b=b_1$ with $l=1$ gives
$\alpha q\equiv\sigma_g z_{b_1}$ and
$\alpha p\equiv\sigma_h z_{b_1}$ modulo $K$. Therefore
$\alpha^2 b_0\equiv
(\sigma_h\nu_p(b_0)+\sigma_g\nu_q(b_0))z_{b_1}=0$ modulo $K$
as required.

In $G_{b_0D}/K$, the group $N/K$ has class at most two and
$[b_0,N]$ is central (it also commutes with $b_0$ since $B$ is
abelian). Thus $b_0$ centralizes $N'$ modulo $K$ by the homomorphism
property of its commutators, and the overgroup has class at most two
modulo $K$. Consequently $\gamma_3(G_{b_0D})=K$, and equality
holds on all lines by orders and inclusion. This is a nontrivial
descent and completes the exclusion of $j=2,n=1,e=8$.

## 11. Residual split and scope

Each row below is still **open**. All indices are powers of two;
$1\le k\le a$ and $n=ej/(4a)$. Retain the original leaf bounds
$e\ge8$, and $a\ge4$ when $j=4$.

| Projection | Product | Additional conditions |
|---|---|---|
| $j=2$ | $n=1$ | $e\ge16$, $a=e/2$, $k\ge4$ |
| $j=2$ | $n>1$ | $a<e/2$, $k=1$, $H=B,\ J=C$ |
| $j=2$ | $n>1$ | $a<e/2$, $k\ge2$ |
| $j=4$ | $n=1$ | $a=e$, $k\ge8$ |
| $j=4$ | $n>1$ | $a<e$, $k\ge2$ |

All rows require the proper-plane condition of §3, the intrinsic
restrictions of §8 and the centre restrictions of §9; (2)–(3) apply at
$a>1$. At $n=1$, §7 requires $T_0/U$ noncyclic and, when it is a
plane and $[B,P]\le T_0$, $[T_0,L]\le U$. The §10 exclusion
raises the full-product even order bound from §9 by a factor of
four (both $e$ and $a$ at least double). The small-$e$ strategy
in L2 used a single extra involution
to generate the even side over $J$, or $T/U$ of order two. Neither
is available for arbitrary $e$. Here $T_0/U$ of order two suffices
in the full-product case. For $n>1$, $D$ can act on $I$ through
$D/FL$, and $[B,M]$ need not even lie in $T_0$. For $n=1$ but
larger $k$, the single operator $\beta$ and binary character $\mu$
do not capture all the actions of $L/XC_0$ on $B$.

## GAP checks

Run `lean/L3/leaf_O4_strictEven_check.g` from `research/mo-163306`
with GAP 4.16.1. The CD scan through order 64 checked 159 strict
fixed-index bounds (12 at subgroup index at least four) and 40
strict centre decompositions, 14 with non-elementary centre of $D$.
Two order-256 permutation groups realize the local operator tests.
In direction order $x,v,xv$, the orders of the tested subgroups were:

| Model | $\Phi([J_{\rm even},G_v])$ | $\Phi(\Phi(G_v))$ | $[\Phi(J_{\rm mixed}),G_v]$ |
|---|---|---|---|
| Dependent | 2,1,2 | 2,1,2 | 1,1,1 |
| Independent | 2,1,2 | 2,2,2 | 1,2,2 |

Here $J_{\rm mixed}=N$ and $J_{\rm even}$ is its even part in the
local controls, not asserted to be a CD top. In particular the second
control illustrates why simply comparing double Frattini orders does
not suffice. Two more order-1,024 controls give fourth-term orders
`[2,1,2]` for both the trivial and inversion actions of $t$ on
$\langle\ell\rangle$ in §7. For cyclic quotients of orders 4, 8,
16 and 32 the four nonsplit tests all gave a rank-one square
operator; the four split tests gave a trivial square and
$2B\le 2T_0+U$. An order-512 dihedral-action control checks (11)
and (12) with $s=0$. The two binary substitutions in §10 passed
64 and 96 tests, respectively. On a six-dimensional translation
group the two central-coset controls gave indices `[4,8,8]` and
`[8,4,4]` for the sum. The final two controls have kernel third
terms equal of order four, with line third-term orders `[4,4,4]`
and `[8,4,8]` for the trivial and nontrivial actions on the plane,
respectively. These checks are not simultaneous witness tests.
