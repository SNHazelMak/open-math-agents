# L5 — `leaf_O4_strictMixed`: the odd action and two power tests

**Partial.** The odd action on the residual plane in `fullEight` is
necessarily trivial. This is the action of **all of $P$**, not just
of $L$. There are further restrictions on doubling, including a
two-pencil test. There are also uniform cuts for `fullLarge` and
`partial`. No counterexample is asserted.

For orientation, in `fullEight` let $j_2,r$ be the ranks of doubling
on $T_0/U$ and from $B/T_0$ respectively, as in §3. The resulting
exhaustive split is below; every open entry is subject to additional
necessary conditions in §§3–6. The already reviewed `fullFour`
is not part of this calculation.

| $j_2$ | $r=0$ | $r=1$ | $r=2$ |
|---|---|---|---|
| 0 | open, exponent four | excluded | excluded |
| 1 | excluded | only $a>8$ and $d\rho=0$ open | excluded |
| 2 | excluded | only two $a=8$ configurations open | split or field; field needs $a>8$ and $z\notin Y$ |

## 1. Setup

Use exactly `w.Branch 1 1`, `hb`, `plane`, `hs`, `O4.strictMixed w` in
`Skeleton.lean`. In particular the witness is minimal. Use the notation
of the L4b mixed review:

$$
 H=H_M,\quad J=H_N,\quad B=Z(H),\quad C=Z(J),\quad
 F=H\cap D,\quad L=J\cap D,\quad X=H\cap J,\quad
 I=B\cap C,\quad T=B\cap D,\quad T_0=B\cap J,\quad C_0=C\cap D .
$$

Here $D=M\cap N$, $P=MN$, $M/D$ is a plane, $N/D$ cyclic of order
four. We use the standing facts checked in the L4b review §§2,4,
not the square assertion explicitly rejected there:

* $H,B$ and $J,C$ are mutual centralizer pairs in $P$, all normal;
  $J=H_{G_v}$ on every line. $M=DB$, $P=NB$, $[B:T]=4$,
  $[C:C_0]=2$. Choose $t\in J$ odd, i.e. $tD$ generates $N/D$.
  Thus $N=\langle D,t\rangle$, $J=\langle L,t\rangle$.
* $U=Z(M),W=Z(N),R=Z(P)$ are elementary and in $D$;
  $U\cap W=R$, $[U:R]=[W:R]=2$, $[U,t]=\langle z\rangle$ of
  order two. $U\le T_0$, $C_B(L)=IU$, $U\cap I=R$.
  Indeed $[HL:H]=a>1$ makes $(HL,C_B(L))$ strictly
  suboptimal in $M$, so $[B:C_B(L)]\ge 2a$ and use
  $[B:I]=4a$, $IU\le C_B(L)$.
* For $g\in M$, the image of $g-1$ on $B$ has order one or at least
  four: adjoining $g\notin H$ to the CD top $H$ while retaining the
  fixed subgroup in $B$ must give **strictly** smaller weight. Also
  $E_B=\{b\in B:[b,M]\le U\}$ does not supplement $D$ in $M$.
  For the latter, if it did, $A=\Phi(D)$ would be centralized by $E_B$
  (commutators on $D$ are homomorphisms into $U$), $E_B^2\le U$,
  $\Phi(M)=A(U\cap\Phi(M))$, and $A\cap W\le A\cap U$. Thus
  $[\Phi(M):A]\le[W\cap\Phi(N):W\cap A]\le[\Phi(N):A]$;
  equality by kernel isomorphism would put $t^2$ in $AW\le D$.

Write $B$ additively, with $D_g b=[b,g]=b^{-1}b^g$; products of
operators mean composition. Let $a=[F:X]$, $e=[M:H]$, $k=[T_0:I]$.
Only $a=e$ with $k=8$ or $k\ge16$, and $4\le a<e$ are considered here.
In the full rows $P=HJ$, $M=HL$, $N=FJ$, $I=R$;
then $[B,P]\le T_0$ by normality, and $2B\le T_0$ since
$[B,C]\le R$ and $C_P(C)=J$. We never assume these full-row
properties in the partial row.

**Centralizer cut (all rows).** Write $C_1=C\cap H$.
If $a>k$, then

$$
                   C_C(T)=C_1W,\qquad C_J(T)=XW.        \tag{0}
$$

Indeed $[T:T_0]=a/k>1$. The pair $(JT,C_C(T))$ in $N$ is strictly
suboptimal since $J$ is its CD top. Hence $[C:C_C(T)]\ge 2a/k$,
and $[C:C_1]=4a/k$ by the reviewed index formulas. The lower bound
$C_1 W\le C_C(T)$ is sharp since $W\cap H=R$: $W$ centralizes
$N$, and $H$ centralizes $B$. Finally $C_P(T_0)=HC$ by ambient
optimality of $(HC,T_0)$; intersect with $J$ to get $XC$ and
use that $X$ centralizes $T$. In particular **$t^2$ must move
$T$** when $a>k$, since $XW\le D$.

## 2. Two tests valid at arbitrary indices

Write $K(Y)=\Phi(\Phi(Y))$, $Q(Y)=[\Phi(Y),Y]$ (no second factor).
As usual a common nontrivial characteristic value in the kernels
and on the lines contradicts minimality by F13.

**Scalar-action test.** Put $V_2=[B,P,P][B,P]^2$. Then

$$
                       |V_2|\ \ge 4.                         \tag{1}
$$

Indeed modulo $V_2$ the differences on $B$ are central elementary,
so $[B,\Phi(P)]\le V_2$. Since $t^2\notin M$ it cannot centralize $B$,
so $V_2\ne1$. If $|V_2|=2$, it is central. Every element of
$J'\le D$ and every square from $L$ then centralizes $B$ by the
fixed-index bound. Thus the action of $\Phi(J)$ on $B$ is generated
by $t^2$ alone. If $V_2\not\le Q(N)$ then
$[T,\Phi(J)]\le Q(N)\cap V_2=1$, so $b\mapsto[b,t^2]$ gives a
nonzero scalar on $B/T$. The intrinsic rule $[\Phi(H_G),G]$ on
$G=N\langle b\rangle$ equals $[\Phi(J),N]$ on its kernel line
and is twice as large on the other two. Impossible. Hence
$V_2\le Q(N)$. But

$$
 Q(P)=Q(N)V_2:
$$

indeed $\Phi(P)=\Phi(N) B^2[B,N]$, and the extra commutators
are in $V_2$; conversely $[B,P,P]\le Q(P)$ and
$[B,P]^2=[B^2,P]\le Q(P)$. Thus $Q(G_v)=Q(N)$ for all $v$ and
$Q(M)=Q(N)$ by inclusion and orders, a nontrivial descent.

**Power test.** For $b\in B$ let $E_b=\langle 2b,D_n b:n\in N\rangle$.
Set $S=2B+[B,P]$. Then

$$
 S^2[S,\Phi(N)]\ne1\quad\Longrightarrow\quad
 \{b\in B:E_b^2[E_b,\Phi(N)]\le K(N)\}\ \le T .             \tag{2}
$$

Indeed $\Phi(N\langle b\rangle)=\Phi(N)E_b$ since the right side
is normal (the additional generators are in $B\cap N$) and the
quotient elementary abelian. Taking its Frattini gives
$K(N)E_b^2[E_b,\Phi(N)]$; similarly $K(P)=K(N)S^2[S,\Phi(N)]$.
One exterior $b$ violating the conclusion gives $K(G_v)=K(N)$
on that line, hence by orders on every line. Since every $b$
belongs to some line and the $E_b$ generate the abelian $S$,
$K(P)=K(N)$ as well. Now use inclusion, orders and F13.
The set on the left of the inclusion is an intersection of kernels
on $B$: square and commute each listed generator with $\Phi(N)$,
then reduce modulo $K(N)$. Thus its index must be at least four.
This test does not presume $\Phi(N)\le D$.

There is a parallel fourth-term test. If an exterior $b$ is killed
by all threefold products of differences from $N$ then
$\gamma_4(P)=1$. In fact for $N\langle b\rangle$ the extra fourth
term over $\gamma_4(N)$ is generated by those threefold differences.
One can first replace $b$ by its abelian normal closure $B_b$ in
that group: the lower central terms are
$\gamma_i(N)[B_b,{}_{i-1}N]$, by induction using that differences
of $\gamma_i(N)$ are sums of products of at least $i$ differences
(expand $gh-hg$ and multiply by inverses). All extra conjugates
of $b$ are covered by the same vanishing. Equality propagates to
all lines by orders, then to $P$ since $B$ is generated by the
exterior elements and acts trivially on $B$. Inclusion and orders
give equality for $M$ as well, hence triviality by F13.

## 3. The odd transvection is impossible (`fullEight`)

Here the L4b review §4 proves that $E=T_0/U$ is an elementary plane
fixed pointwise by $L$, and $A=L/XC_0$ is an elementary plane
acting faithfully on $T_0$ with fixed group $U$. For $i\in A$
use any representative in $L$. Define

$$
 d:E\to U,\quad d(x)=2x,\qquad
 \lambda_i:E\to U,\quad \lambda_i(x)=D_i x,\qquad
 \rho,\mu_i:B/T_0\to E,\quad \rho(b)=2b\bmod U,\quad
 \mu_i(b)=D_i b\bmod U.
$$

These are linear and the indexed families are linear in $i$:
$XC_0$ acts trivially on $T_0$ and into $R$ by differences on $B$.
The $\lambda_i$ have common kernel zero, $i\mapsto\lambda_i$ is
injective, and the $\mu_i$ are not all zero by the supplement test.
We use

$$
 d\mu_i=\lambda_i\rho,\qquad
 \lambda_i(\rho+\mu_i),\quad
 \lambda_i\mu_j+\lambda_j\mu_i
 \quad\text{have ranks other than one (last two maps).}     \tag{3}
$$

The two rank tests are the actions of a square and a commutator:
expand $2D_i+D_i^2$ and the discrepancy of the actions of $ij,ji$.
An invertible conjugation factor does not change rank.

Suppose $t$ induces a transvection on $E$. Write $\alpha=D_t$,
and take a basis $p,q$ of $E$ with $\alpha q=p,\ \alpha p=0$
on $E$. Letters also denote lifts when needed. On $B/T_0$, $t$
acts trivially. Hence $\rho=l p$ for a scalar $l$, and the family
$\mu$ intertwines conjugation by $t$ on $A$ with the transvection
on its output. Conjugation on $A$ has order at most two. Set
$\nu(b)=$ the $q$-coordinate of $\alpha b\bmod U$; this vanishes
on $T_0$. Write $t^2=i_0 c$ with $i_0\in L$, $c\in C-C_0$.
Then

$$
                         \mu_{i_0}=\nu p                  \tag{4}
$$

because $2\alpha B\le U$ and $\alpha^2b\bmod U=\nu(b)p$.

**Case 1.** Some $\mu_g$ has nonzero $q$-coordinate $m$.
Then $h=g^t+g$ is nonzero, and
$\mu_g=n p+m q,\ \mu_h=m p$; these are independent maps.
In particular $\nu=0$ or $m$. Take $b\notin T$ in the kernel of
$m$ (possible by index four). By adding a lift of $q\in T_0/U$
if necessary we can arrange $\alpha b\in U$, since $\nu(b)=0$.
This does not change any of the $\mu$ values.

If $n$ is a multiple of $m$, we have $[b,N]\le U$ and hence all
threefold differences kill $b$. Otherwise we claim $\lambda_h(p)=0$.
Indeed, if nonzero the square test for $h$ gives $l=m$. The doubling
identity gives $\lambda_h(p)=d(p)\ne0$. If $d$ has rank one,
its kernel is a $t$-stable line, necessarily $\langle p\rangle$,
impossible. Thus $d$ is injective. From $d\mu_g=\lambda_g\rho$,
$n$ is a multiple of $m$, contrary to assumption.

With $\lambda_h(p)=0$, the commutator test in (3) reads
$m(\lambda_g(p)+\lambda_h(q))$, hence $\lambda_g(p)=\lambda_h(q)$.
This value belongs to $R$ since $h$ is fixed by $t$ on $A$ and
$\lambda_h(p)=0$. Also $\alpha p\in U$ and
$\alpha^2p=(t^2-1)p=\lambda_{i_0}(p)=0$ since (4) puts $i_0$ in
$\langle h\rangle$ modulo $XC_0$. Thus $\alpha p\in R$. Now
$[b,N]\le U+\langle p\rangle$ and $[U+\langle p\rangle,N]\le R$,
so threefold differences kill $b$ also in this case.

In both cases the fourth-term test gives $\gamma_4(P)=1$. But for
$b_1$ with $m(b_1)=1$, $\alpha D_g b_1=p\bmod U$, and some
$\lambda_i(p)\ne0$. Thus $D_i\alpha D_g b_1\ne0$, a contradiction.

**Case 2.** Every $\mu_i$ has image in $\langle p\rangle$.
Write $\mu_i=m_i p$. Pick $g$ with $\lambda_g(p)\ne0$; (3)
gives $m_g=l$, and adding elements killing $p$ to $g$ shows that
$m_i=0$ for these elements. Thus $l\ne0$, and (3) forces every
nonzero $\lambda_i(p)$ to equal $d(p)=y\ne0$. Since $t$ sends
$d(q)$ to $d(q)+y$ we have $y=z$. By (4), $\nu=0$ or $l$.
If $\nu=l$, take $b\notin T$ in $\ker l$, adjusting by a lift
of $q$ as before to get $\alpha b\in U$. Then $[b,N]\le U$,
so $\gamma_4(P)=1$, whereas for $l(b_1)=1$ we get
$D_g\alpha^2 b_1=y$, impossible. Thus $\nu=0$. We have
$[B,P]\le U+\langle p\rangle$; and $\alpha p\in\langle y\rangle$
by writing $p=2b_1\bmod U$ and using $2\alpha b_1\in\langle y\rangle$.
This contradicts (1).

Consequently $[T_0,P]\le U$ in every remaining `fullEight` case.

## 4. A uniform first-layer exclusion, including proper products

Put $\Sigma=U[B,P]$ (no squares in this definition). At **every**
index in this leaf,

$$
                          [\Sigma:U]\ge4 .                 \tag{5}
$$

First consider $U[B,M]/U$ of order two, generated by $p\bmod U$.
Write $D_g b=m_g(b)p\bmod U$ for $g\in M$, and $D_g p=y_g\in U$.
Both $m_g$ and $y_g$ depend additively on $g$. We have $2p\in U$.
On $B$ the square $g^2$ has difference $m_g(b)(2p+y_g)$, so every
active $m_g$ has $y_g=2p$. Adding a kernel element to an active
element shows that $m_g=0$ implies $y_g=0$. As $p$ is not central
in $M$, $y=2p\ne0$. Two distinct nonzero $m_g$ would add to a
nonzero character with zero $y_g$, impossible. Thus there is just
one nonzero character $l$. Since $D_g(2b)=2D_g b=l(b)y_g$,

$$
  2b=l(b)p\bmod U,\qquad 4B=\langle y\rangle\le R .
$$

The last inclusion uses normality in $P$. Moreover $l$ kills $T$:
otherwise $\ker l=E_B$ supplements $D$. One may take $p\in 2B$.
In fact $p\in T_0$: this holds if $p\in IU$, and otherwise some
$g\in L$ moves $p$, so its differences hit $p+U$ and belong to
$B\cap J$.

If (5) fails, the supplement test makes the preceding binary case
mandatory and $\Sigma=U+\langle p\rangle$. If $y=z$ then
$\alpha p\in 2\Sigma=\langle y\rangle$ by $p\in2B$;
all of $[\Sigma,P]$ is in $\langle y\rangle$, contradicting (1).
Otherwise take $b\notin T$ with $l(b)=0$. Then $2\alpha b$ lies
in both $\langle y\rangle$ and $\alpha U=\langle z\rangle$,
so $\alpha b\in U$. Thus $E_b\le U$, centralized by $\Phi(N)$
since $N=\langle D,t\rangle$ acts on $U$ through order two.
This contradicts (2) since $4B\ne0$. This proves (5).

### Stronger binary cut, including the partial row

In fact $[U[B,M]:U]=2$ forces **$a=k$**, $[T,P]\le R$, and
$4\le[\Sigma:U]\le8$. To see this, put $A_0=\Phi(D)$,
$D_*=\Phi(N)\cap D$, $S_M=U+\langle p\rangle$. The binary
calculation shows all squares in $M$ act trivially on $B$, so
$A_0\le H$ and $A_0\cap W=A_0\cap R$. Also
$\Phi(M)=A_0(S_M\cap\Phi(M))$ by the supplement formula, and
$|S_M\cap\Phi(M)|=2|U\cap\Phi(M)|=2|W\cap\Phi(N)|$ since
$p\in 2B$. Using $[\Phi(N):D_*]=2$ gives

$$
 [D_*:A_0(W\cap\Phi(N))]
       =\frac{|A_0\cap R|}{|A_0\cap S_M|}.
$$

Thus both sides are one, so $A_0\cap U=A_0\cap R$ and $N'\le A_0W$.
In particular $N'$ centralizes $T$. For $g\in D$ we have
$D_g T\le A_0\cap U\le R$ since $l(T)=0$. Consequently
$D_g\alpha T=\alpha D_g T=0$ because $[g,t]$ fixes $T$.
So $\alpha T\le U$, and in fact $\alpha T\le R$ since
$U\cap A_0W=(U\cap A_0)R=R$ (use $W\cap H=R$).
Thus $t^2$ fixes $T$, proving $a=k$ by (0). Since $p\in T$ and
$\alpha B\le T$, modulo $U$ the subgroup $\Sigma$ is generated
by $p$ and the image of the plane $B/T$ under $\alpha\bmod U$.
Here $T/U$ is elementary by $l(T)=0$, and $2T\le R$ by
$[T,P]\le R$. This proves the asserted bounds by (5) and gives
$\gamma_4(P)=1$ by the fourth-term test.

More precisely choose $b_0,b_1$ lifting a basis of $B/T$ with
$l(b_i)=i$ and take $p=2b_1$. With $q=\alpha b_0$, $r_*=\alpha b_1$
we have

$$
 2b_0\in U-R,\quad 2q=z\notin K(N),\quad 2r_*=\alpha p,\quad
 \Sigma=U+\langle p,q,r_*\rangle.
$$

Indeed $\Phi(N)$ centralizes $T$ by $[T,P]\le R$, so the line
power formula in §2 leaves only $2\alpha b_0=\alpha(2b_0)$
on the weak direction ($D_g b_0\in U$ for $g\in D$, and the
doubles of differences are central). This contribution must be
nonzero modulo $K(N)$ by (2) since $4B\ne0$. In particular $T_0$
elementary is impossible, and if $y\ne z$ then $p,q$ are independent
modulo $U$. This proof does not require $I$ central or $D=FL$.

Even in the partial row we now have $[B,C]\le R$ and $[C,N]\le C_1$.
Indeed $[C_0:C_1]=2a/k=2$, so $C_0=C_1 W$. Since $t^2$ fixes
$T=T_0$, we have $t^2\in XC$ by $C_P(T_0)=HC$. Its differences
on $B$ land in $R$ by $2T+[T,P]\le R$, settling the remaining
coset of $C_0$. Now $C$ centralizes $T\ge [B,N]$, so the
actions of $B,N$ on $C$ commute. Taking cross-differences gives
$[C,N,B]=1$, hence $[C,N]\le C_1$. The same holds for $C^2\le C_1$
by the central pairing. Consequently for a kernel isomorphism
$f:M\to N$ one has $f(y)\in K(D)\cap Q(D)$: indeed
$f(p)\in C^2\le C_1\cap D_*\le A_0R$ (take $p=2b_1$), and
$f(y)=f(p)^2=[f(p),f(g)]$ for an active $g\in M$. In this
commutator replace $f(g)$ by its $D$ factor since $t$ centralizes $C$.

## 5. Automatic class three and power restrictions

Here is another uniform cut. It applies to **all** rows satisfying

$$
               [\Sigma:U]=4,\qquad [\Sigma,P]\le U.        \tag{6}
$$

In `fullEight` both assertions follow from (5), $\Sigma\le T_0$
and §3; $\Sigma=T_0$. Put $E=\Sigma/U$. Under (6), $E$ is
elementary: $\Sigma$ is generated by $U$ and the differences, and
for $v\in\Sigma$, $2v$ centralizes $M$ since $[v,M]\le U$.

**Claim.** $[\Sigma,P]\le R$.
For each $i\in D$ take $x=[i,t]$ and also take $x=t^2$.
On $\Sigma$, the differences of these elements are, respectively,
$\alpha D_i$ and $\alpha^2$, taking values in $\langle z\rangle$:
on this subgroup $D_i$ kills $U$, all differences land in $U$,
and $t$ fixes $R$. These computations are independent of
commutator sign because the outputs are central involutions.
Moreover $D_x B\le U$, since the action on $B/U$ is through
translations into the fixed elementary subgroup $E$.
For $g\in D$, the discrepancy between $gx$ and $xg$ on $B$
is therefore, up to sign, $D_xD_g$ with image in $\langle z\rangle$.
By the fixed-index bound $[g,x]$ acts trivially, so $D_xD_g=0$.

If the claim fails, at least one of these $D_x|_\Sigma$ is nonzero
since the kernel of $\alpha$ on $U$ is $R$. All these operators
kill $U[B,D]$, which properly contains $U$ by the supplement test.
Their common kernel $S_1$ on $\Sigma$ must therefore have index
two and satisfy $[S_1,P]\le R$. Choose $b\notin T$ with
$\alpha b\in S_1$ by the index bound. Then $[b,N]\le S_1$,
so the fourth-term test gives $\gamma_4(P)=1$. But a nonzero
$D_x|_\Sigma$ means some triple difference on $B$ is nonzero:
it kills $U$, and $\Sigma=U[B,P]$. This contradiction proves the claim.

Consequently $\gamma_4(P)=1$ by the same test (and the class is
exactly three by F5). We have $[\Sigma,\Phi(P)]=1$, since
differences on $\Sigma$ are central elementary. Also $2\Sigma\le R$
(double an element of $\Sigma$ and commute).

**Depth restrictions.** Whenever $[\Sigma,P]\le R$, including
the binary case of §4 and all of (6), $\Phi(P)$ is abelian and
$K(P),Q(P)\le R$. In fact $S=2B+[B,P]$ satisfies $[S,P]\le R$
by $2\Sigma\le R$, so $S^2\le R$ and $[S,\Phi(P)]=1$. Therefore
$\Phi(P)'=\Phi(N)'$ and this must be trivial by inclusion, orders
and F13. Further, $K(P)=K(N)S^2$, $Q(P)=Q(N)V_2$ with
$S^2,V_2\le R$. Now $[B,\Phi(N)]\le V_2$ gives $[B,K(N)]=1$
by squaring the central elementary differences ($\Phi(N)$ is
abelian). It also gives $[B,Q(N)]=1$: the actions of $\Phi(N)$
and $N$ on $B$ commute because both cross-differences vanish,
using $[S,\Phi(N)]=1$. Hence $[K(P),P]=[K(N),N]$ and
$[Q(P),P]=[Q(N),N]$, both trivial by the same descent.

In the binary case put $Q^+(Y)=Q(Y)K(Y)$. Then in addition

$$
 K(N)=K(D)\langle t^4\rangle,\quad Q(N)\le Q^+(D),\qquad
 K(M)=K(D)\langle y\rangle,\quad Q(M)=Q(D)\langle y\rangle .
$$

Indeed $\Phi(N)=D_*\langle t^2\rangle$ with $D_*\le A_0W$
from §4 and $A_0\le D_*$, giving the first formula by squaring.
Modulo $Q^+(D)$ the subgroup $A_0W$ is elementary abelian and
centralizes $D$. Since $[D,t]\le A_0W$, conjugating a square
from $D$ by $t$ does not change it modulo $Q^+(D)$. Hence $t$
centralizes $A_0W$ there, and $t^2$ centralizes $D$ there too.
This proves the bound for $Q(N)$. The assertions for $M$ follow
from $\Phi(M)\le A_0 S_M$, $[A_0,B]=1$, and
$y=4b_1=[p,g]$ for an active $g\in D$. In particular if
$y\notin Q^+(N)$ then $t^4\notin Q^+(D)$ by the orders of $Q^+$.
In that case $Q(D)<Q(N)\le Q^+(D)$ as well. These tests apply
also to the binary subcase $p=v$ of the $(2,1)$ calculation below.

In the full-eight row $2B\le\Sigma$, and every $K(G_v)$ is now just

$$
 K(N)\langle 4b,\ 2D_i b,\ 2\alpha b: i\in L\rangle ,
 \qquad b\in B-T,                                      \tag{7}
$$

because $N=FJ$, $F$ fixes $B$, and $J=\langle L,t\rangle$.
The displayed doubles of differences on generators suffice since
$2\Sigma\le R$.

### A finer exhaustive `fullEight` split

Use $r=\operatorname{rank}\rho$, $j_2=\operatorname{rank}d$ (not the
projection $j=4$), $Y=dE$, and $\nu(b)=\alpha b\bmod U$, now an
$E$-valued map on $B/T_0$. Then $E$ is spanned by all the images
of $\mu_i,\nu$ by (5). For each exterior lift the **same positive
dimension** is required when $j_2>0$:

$$
 \dim\langle d\rho(b),\ \lambda_i\rho(b)\ (i\in A),\
                 d\nu(b)\rangle \pmod{Y\cap K(N)}.         \tag{8}
$$

Here and below taking the dimension means first projecting the span
in $Y$ onto $Y/(Y\cap K(N))$. This follows from (7) and (2):
$S=2B+[B,P]$ spans $E$ modulo $U$, so $S^2=Y$.
In addition, $Y$ is central, and $t^2$ acts trivially on $T_0$,
so $t^2\in XC$ by $C_L(T_0)=XC_0$.

1. **Zero doubling.** If $j_2=0$ then $\rho=0$ by the common
   kernel property of the $\lambda_i$. Formula (7) gives
   $K(P)=K(N)$, so $K(P)=1$ by descent. Thus $\Phi(P)$ is
   elementary and $P$ has exponent four. Also $2B\le R$ since
   $\alpha(2B)=2\alpha B=0$.

2. **Nonzero doubling.** Now $r\ne0$. Indeed, if $r=0$ then
   $d\mu_i=0$ so $\dim\sum\operatorname{im}\mu_i\le1$.
   The supplement test excludes dimension zero, and the binary
   argument of §4 excludes dimension one since it forces $r=1$.
   We always have $Y\not\le K(N)$.

   If $r=1$, choose $b_0\notin T$ in $\ker\rho$ by index.
   The only possible contribution in (8) is
   $d\nu(b_0)=\alpha(2b_0)\in\langle z\rangle$. Consequently
   $2b_0\in U-R$, $z\in Y-K(N)$, and the common dimension is one.
   In particular $j_2=1$ here requires $Y=\langle z\rangle$.

   If $j_2=2$ and $r=1$, necessarily $|Y\cap K(N)|=2$.
   To see this, write $\rho=l p$. Then $\mu_i=l p_i$ by
   injectivity of $d$. If the $p_i$ span $E$, any exterior lift
   with $l=1$ gives the entire plane in (8) before reduction.
   If they span a line, §4 gives $U[B,M]=U+\langle p\rangle$.
   Thus $\nu$ hits outside $\langle p\rangle$. There is an element
   with $l=1$ and $\nu$ outside that line (two nonzero binary
   functionals are simultaneously one somewhere); it is exterior
   since $l$ kills $T$ by §4. Again the unreduced span is the
   entire plane. The common dimension one proves the assertion.

   **Closure when $j_2=r=1$ and $d\rho\ne0$.** Choose $p,q$ in
   $E$ with $d(p)=0$, $\rho=lq$, $d(q)=z$. By (3) we have
   $\lambda_i(q)\in\langle z\rangle$; take $g,h$ representing a
   basis with $\lambda_g(q)=z,\lambda_h(q)=0$. Then
   $\mu_g=m p+l q$, $\mu_h=m' p$. The square of $h$ gives
   $m'=0$ since $s_0=\lambda_h(p)\ne0$. The commutator test
   then gives $m=0$. Choose the lift of $q$ in $2B$; thus
   $\alpha q\in\langle z\rangle$. Write $\nu=n p+\chi q$.
   We have $n\ne0$ since the $\mu_i$ and $\nu$ together span $E$.

   We first have $z\notin Q(N)$. Indeed for an exterior $b$ in
   $\ker n$ all first differences on $N$ and $2b$ belong to
   $U+\langle q\rangle$, which is elementary central modulo $z$
   in its action by $N$. Thus $Q(G_{bD})\le Q(N)\langle z\rangle$
   by expanding $\Phi(G_{bD})$ as in §2 (modulo $z$ the commutator
   with $b$ kills $\Phi(N)$). If $z\in Q(N)$ we get equality with
   $Q(N)$ on all lines and hence on $P$: the line terms contain
   all $[b,N,N]$ and $[2b,N]$, which together generate $V_2$.
   This would be nontrivial descent.

   The operator of $[h,t]$ on $B$ is
   $n(b)s_0+\alpha D_h b$, where $D_h b\in U$.
   Suppose $s_0\ne z$. Then this operator is nonzero and has
   rank two by the fixed-index bound. It vanishes on $T$ by §4:
   $U[B,M]=U+\langle q\rangle$ is binary, so $N'$ centralizes $T$.

   Therefore $n(T)=0$. For $b\in T$, $\chi(b)=0$ also (since
   $2\alpha b\in K(N)$), so $\alpha b\in U$. Then
   $D_{t^2}b\in\langle z\rangle\cap Q(N)=0$. Both $[h,t]$ and
   $t^2$ thus act by differences factoring through $B/T$.
   Neither $t^2$ nor $t^2[h,t]$ can have a nonzero kernel on that
   plane: the elements are outside $M$, so the actions are
   nontrivial, and a rank-one action trivial on $T$ is impossible
   by the ambient CD argument in item 3 below.
   But on the nonzero direction in $\ker n$, the difference for
   $[h,t]$ is $z$ (it has rank two); that for $t^2$ is also $z$
   since $\alpha b\in U+\langle q\rangle$ there. This contradiction
   proves $s_0=z$.

   Now $[h,t]$ has difference into $\langle z\rangle$, hence zero.
   Thus $\alpha D_h b=n(b)z$. Moreover $U,p,q$ are independent
   in the following precise sense: $T_0/U$ injects into
   $P/(\Phi(N)U)$. In fact $p\notin\Phi(N)U$ since $[p,h]=z$
   is not in $Q(N)$; no lift of $q$ or $p+q$ is there either,
   since its square is $z\notin K(N)$ and $\Phi(N)$ centralizes
   $U$. Choose $b$ with $l(b)=n(b)=1$, possible for any two
   nonzero characters. It is exterior since $l$ kills $T$.
   Then $\Phi(G_{bD})R$ contains $U$ by $D_h b$, and modulo
   $\Phi(N)U$ it contains both directions by $\rho$ and $\nu$.
   On an exterior lift in $\ker l$, however, only $\nu$ contributes
   modulo $\Phi(N)U$. Hence $\Phi(G)Z(G)$ has unequal orders,
   impossible. This proves the closure.

3. **Surjective $\rho$, rank-one doubling.** If $r=2,j_2=1$,
   write $Y=\langle y\rangle$. Every $\lambda_i$ lands in $Y$
   by $d\mu_i=\lambda_i\rho$. The square test (3) makes $M/H$
   elementary, since $M=HL$. We have $\rho(T)=0$: for $b\in T$
   all entries in (8) are in $K(N)$, so $\lambda_i\rho(b)=0$
   for every $i$. Also $y\ne z$: otherwise $T_0=2B+U$ gives
   $\alpha T_0\le\langle y\rangle$, whence $[T_0,P]\le
   \langle y\rangle$ and (1) fails. Thus the rank-one value
   required at $r=1$ is **forbidden** at $r=2$. In fact this
   entire surjective rank-one-doubling case is impossible, as
   proved next.

   **Closure of $(j_2,r)=(1,2)$.** Choose a basis $p,q$ of $E$
   with $d(p)=0,d(q)=y$, and $g,h$ in $L$ inducing the dual
   coordinates $\lambda_g,\lambda_h$ with values in $\langle y\rangle$.
   These exist by injectivity of $i\mapsto\lambda_i$. Write
   $\rho=(a_1,a_2)$; these are coordinates on $B/T$.
   The identities (3), all square and commutator actions there
   having rank at most one and hence zero, give

   $$
   \mu_g=(a_1,a_1),\qquad \mu_h=(a_1,a_2).
   $$

   In detail, doubling fixes the second coordinates, the square
   of $g$ fixes the first coordinate of $\mu_g$, and the commutator
   fixes that of $\mu_h$. Write
   $\alpha p=A_1 y,\ \alpha q=A_2 y\bmod\langle z\rangle$
   and $\nu=(n_1,n_2)$. Then $n_2=A_1 a_1+A_2 a_2$ by
   $2\alpha b=\alpha(2b)$. Working modulo $z$ the differences of
   $[g,t]$ and $t^2$ on $b$ have respective coefficients of $y$

   $$
   n_1+(A_1+A_2)a_1,\qquad
   A_1 n_1+(1+A_2)n_2=A_1\big(n_1+(A_1+A_2)a_1\big).
   $$

   Indeed the first discrepancy is the sum of the two cross-products
   of differences, the second is $2\alpha+\alpha^2$; centrality
   of the outputs removes any conjugation factors. All differences
   of $\Phi(J)$ on $B$ land in $\langle y,z\rangle$ by
   $[T_0,P]\le\langle y,z\rangle$, $2T_0=\langle y\rangle$.

   Hence $x=t^2[g,t]^{A_1}\in\Phi(J)-D$ acts by a nonzero scalar
   into $\langle z\rangle$, nonzero since $C_P(B)=H\le M$.
   Its character cannot vanish on $T$. Otherwise the subgroup
   $B_1=C_B(x)$ would project onto a single line, while
   $(\langle H,x\rangle,B_1)$ has weight at least $|H||B|=m(P)$:
   this makes $B_1$ an ambient CD member, forbidden by the
   zero-or-full projection property (L4b review §2, c4 H2.1).
   Here $\langle H,x\rangle$ need not be in the line, so it is
   the **ambient** property that is being used.
   In particular $z\in[T,x]\le[\Phi(J),N]$.

   Modulo $[\Phi(J),N]$ the images of the operators from $\Phi(J)$
   now lie on at most the single remaining $y$-line. We need the
   additional fact that their **characters** modulo $z$ span at
   most a line. Indeed $L$ has elementary action on $B$ since
   $M/H$ is elementary, and $[h,t]$ gives zero modulo $z$
   by $n_2=A_1a_1+A_2a_2$. The other generators of $L$ modulo
   $\langle g,h\rangle$ are in $XC_0$, acting into $R$ by
   differences and commuting with $t$ as operators on $B$:
   $X$ acts trivially and $C_0$ commutes with $t$. In a class-three
   group the actions of commutators on $B$ are central differences,
   so conjugation of those operators changes nothing. Thus only
   the displayed pair of proportional characters can contribute.
   There is an exterior $b$ killing both modulo $z$ by index.
   On its line $[\Phi(H_G),G]=[\Phi(J),N]$, hence this holds on
   all lines. Therefore $[B,\Phi(J)]\le[\Phi(J),N]\le Q(N)$.
   If $y\in Q(N)$ then $Q(P)=Q(N)$ by §2, contradicting descent.
   Thus every difference from $\Phi(J)$ lands in $\langle z\rangle$,
   so $J'$ acts trivially on $B$ by the fixed-index bound. In
   particular $x$ and $t^2$ have the same action, and
   $n_1=(A_1+A_2)a_1$.

   Pick $b_*\in T$ moved by $x$. Since $\nu(b_*)=0$,
   $\alpha b_*\in U$ and $\alpha^2 b_*=z$; hence
   $U\le\Phi(N)R$ (the first difference belongs to $N'$).
   The map $T_0/U\to P/(\Phi(N)R)$ is injective: a nonzero class
   in the kernel has nonzero commutator $y$ with $g$ or $h$, but
   $[\Phi(N)R,N]\le Q(N)$ excludes $y$. On the line
   $(a_1,a_2)=(0,1)$, $\rho,\mu_g,\mu_h,\nu$ span just
   $\langle q\rangle$. On $(1,0)$ they span the whole plane.
   These spans compute exactly $[\Phi(G)R:\Phi(N)R]$ as orders
   two and four, respectively, by the product formula in §2
   (the generators from $XC_0$ change nothing modulo $U$).
   This is impossible since $R=Z(G)$ on every line. This last
   equality also follows from $C_P(N)=W$ and the rank-one
   centre loss in the branch.

4. **Both maps surjective.** If $r=j_2=2$ put $L_i=d^{-1}\lambda_i$;
   then $\mu_i=L_i\rho$. The $L_i$ form a plane of matrices on $E$.
   By (3), $L_i+L_i^2$ never has rank one. Hence its nonzero
   matrices are rank-one idempotents, the identity, or order-three
   matrices: a rank-one nilpotent and a nonidentity involution are
   both forbidden. Two nonzero rank-one idempotents sum to the
   identity if their sum is allowed (trace zero). The two possible
   order-three matrices also sum to the identity. An order-three
   matrix plus a rank-one idempotent cannot be allowed: in a basis
   diagonalizing the latter, the former has both off-diagonal entries
   one, so the sum has trace zero but is not the identity.
   Thus exactly two types remain:

   * split, the diagonal matrices in some basis;
   * field, the multiplication maps of $\mathbb F_4$.

   In the field case $\rho(T)=0$, since for a nonzero value on $T$
   the entries $\lambda_i\rho(b)$ alone would fill $Y\le K(N)$.
   In the split case $\rho(T)$ lies on one of the coordinate axes,
   by the same argument applied to vectors off the axes. Moreover
   if $Y\cap K(N)=0$, the unreduced span in (8) has dimension two
   on **each** exterior direction: in the field case this was just
   proved, and in the split case $\rho(T)=0$ by $d\rho(T)=0$, so
   one direction hits the sum of the axes and use equality.

These are restrictions, not existence statements about the surviving
pencils. In particular one cannot assume $L_i+L_i^2=0$: it is the
identity for the order-three matrices.

### Additional exclusions, including two when $a=k=8$

When $a=k=8$ we have $T=T_0$ and $C_0/(C\cap H)$ has order $2a/k=2$,
generated by the image of $w\in W-R$ (it moves $B$).
Every element in $XC_0$ induces zero or the map $Z_b=[b,w]$,
which is injective on the plane $B/T$. Also the difference of
any element in $\Phi(J)-D$ acting on $B$ is injective on this
plane: $T=T_0$ centralizes $\Phi(J)$, so use the ambient CD
argument in item 3. Differences of $\Phi(J)$ are central and
therefore additive in the acting element. In fact
$\Phi(J)\le XC$: it centralizes $T_0$, hence belongs to
$J\cap C_P(T_0)=J\cap HC=XC$.

**Field pencil, $(j_2,r)=(2,2)$.** Identify the domain $B/T$
with $E$ by $\rho$, and $E$ with $Y$ by $d$. Put $A_*=\nu\rho^{-1}$
on $E$. Modulo $\langle z\rangle$, $\alpha$ on $T_0$ is given
by $dA_*$, since $2\alpha b=\alpha(2b)$, and $\alpha U=\langle
z\rangle$. Choose $g\in L$ with $L_g$ multiplication by a
primitive $\omega$ of $\mathbb F_4$. The actions by differences
of $g^2,[g,t],t^2$ are, modulo $z$ and with the identifications
just made,

$$
                 1,\quad A_* L_g+L_g A_*,\quad A_*+A_*^2.
$$

These formulas follow as in item 3; the first uses
$L_g+L_g^2=1$. Write $A_*(v)=c v+d_*v^2$ over $\mathbb F_4$
(all sixteen linear endomorphisms occur, by uniqueness of the
degree-at-most-two polynomial). Then the second map is $d_*v^2$,
and the third is

$$
     (c+c^2+d_*^3)v+(1+c+c^2)d_*v^2.
$$

The coefficients of $1$ and $d_*v^2$ in this last expression are binary.
Hence some element $t^2(g^2)^\epsilon[g,t]^\delta$ has difference
into $\langle z\rangle$, contradicting injectivity.

**Field pencil when $a>8$.** We show that $z\notin Y$,
$Y=[B,W]$, and $\nu(T)=0$. We already have $\mu_i(T)=\rho(T)=0$
and $\rho$ identifies $B/T$ with $E$. Since $T_0=2B+U$, we have
$\alpha T_0\le Y+\langle z\rangle$. If $\nu(T)\ne0$, a first
difference on $T$ represents a nonzero vector of $E$ and lies in
$N'$. Commuting with $L$ gives all of $Y$ in $Q(N)$ by the field
action. Also $z\in Y$ since $0\ne d\nu(b)=\alpha(2b)$ for some
$b\in T$. This would put $V_2\le Q(N)$, impossible by §2. Hence
$\nu(T)=0$. Now $t^2$ moves $T$ by (0); its difference there is
$\alpha^2$ with image in $\langle z\rangle$, giving
$z\in[\Phi(J),N]$. Consequently $Y\not\le Q(N)$.

The action of $g^2$ is exactly $d\rho$; it centralizes $T$,
so by (0) it equals the action of $w$, proving $Y=[B,W]$.
The preceding field display applies again, with
$A_*=\nu\rho^{-1}$ on the quotient $B/T$. Write $F_*(v)=d_*v^2$.
The differences of $J'$ on $B$ are generated by that of $[g,t]$:
indeed the other basis element of $A$ has $L_i=1$, so its commutator
with $t$ acts into $\langle z\rangle$, hence trivially. The
commutators within $L$ act trivially by (3) and commutativity of
the field, and $XC_0$ adds nothing. All these differences are
central, so products add. Modulo $z$, $\Phi(J)$ acts through the
two maps $d\rho,dF_*\rho$, since the only other generator needed
besides the commutators and squares in $L$ is $t^2$.

Suppose $z\in Y$. If $[g,t]$ moves $T$ then $z\in[J',N]$,
since first differences on $T$ land in $U$. Here $F_*\ne0$,
else $[g,t]$ acts trivially by the fixed-index bound. So $F_*$
is invertible. On the lines the rule $[H_G',G]$ extends
$[J',N]$ by the column of $dF_*\rho$ modulo that subgroup. This
column is zero on one direction and nonzero on the other two
since $Y\cap[J',N]=\langle z\rangle$. Impossible. If $[g,t]$
centralizes $T$, its action is zero or that of $w$ by (0).
Thus modulo $z$ the only map needed for $\Phi(J)$ is $d\rho$;
the very same contradiction now uses $[\Phi(H_G),G]$, since
$Y\cap[\Phi(J),N]=\langle z\rangle$. This proves the exclusion.

The field case with $a>8$ thus also needs
$U\le\Phi(N)R$ (use $\alpha^2 T\ne0$), and $T_0/U$ injects into
$P/(\Phi(N)U)$ since any nonzero vector there coming from
$\Phi(N)U$ would put $Y\le Q(N)$ by commuting with $L$.

**Split pencil, $(j_2,r)=(2,2)$, any index.** In this case too
$\rho(T)=\nu(T)=0$. Moreover both off-diagonal entries of
$A_*=\nu\rho^{-1}$ are one in the diagonalizing basis.

Here $M/H$ is elementary by (3), so $A_0=\Phi(D)\le H$.
Use $S_M=U B^2[B,M]=T_0$, $A_0\cap W=A_0\cap R$, and put
$D_*=\Phi(N)\cap D$. We have the exact formula

$$
 [D_*:A_0(W\cap\Phi(N))]
    =\frac{2}{[A_0\cap T_0:A_0\cap R]}.                    \tag{S}
$$

Indeed $\Phi(M)=A_0(T_0\cap\Phi(M))$ and
$|T_0\cap\Phi(M)|=4|U\cap\Phi(M)|=4|W\cap\Phi(N)|$ since doubles
cover $E$. Now $[\Phi(N):D_*]=2$ gives (S). One consequence:
if $D_*$ meets $U-R$ then $D_*\le A_0WU$ and
$T_0\cap\Phi(N)U=U$. In fact if $A_0$ meets $U-R$, (S)
gives $A_0\cap T_0=A_0\cap U$ and $D_*\le A_0W$. Otherwise
an element of $D_*\cap(U-R)$ lies outside $A_0 W$ since
$W\cap H=R$. It fills the index in (S) and forces
$A_0\cap T_0=A_0\cap R$. In both cases intersect $A_0 WU$
with $T_0\le H$ to get the assertion.

Suppose first $\rho(T)\ne0$, necessarily an axis $\langle p\rangle$.
Then $y=d(p)\in K(N)\cap Q(N)$ by doubling and commuting $2T$
with the projector onto $p$. There is an exterior $b$ in the kernel
of $\rho$ by index. Thus (8) gives $z\in Y-K(N)$ and
$Y\cap K(N)=\langle y\rangle$. Here $z\notin Q(N)$, since otherwise
$[T_0,P]\le Y$ gives descent by $Q$ (use $T_0=2B+U$).
On $T$, $d\nu$ takes values in $\langle y\rangle$ by (7);
it vanishes when $\rho=0$ since $\alpha U=\langle z\rangle$.
So $\nu|_T=\epsilon\rho|_T$ for a bit $\epsilon$, and by doubling
$\alpha p=\epsilon y\bmod z$. On $T$ the difference of $t^2$
is therefore zero modulo $z$ since $\epsilon+\epsilon^2=0$.
It is zero absolutely since $[T,t^2]\le Q(N)$. But $\rho(T)\ne0$
requires $a>8$, contradicting (0).

Next suppose $\rho(T)=0$ but $\nu(T)\ne0$. By doubling
$d\nu(T)=\langle z\rangle$. For $p=d^{-1}(z)$, all the values
$\lambda_i(p)$ belong to $Q(N)$ by commuting a lift in $[T,t]$
with $L$. They cannot span $Y$, since $z\in Y$ and this would
again give descent. Hence $p$ is an axis, $z\in Q(N)$ and
$Q(N)\cap Y=\langle z\rangle$. Also $\alpha p\in\langle z\rangle$
by commuting the same lift with $t$. Take $g$ acting by the projector
onto $p$ in the pencil. Then $[g,t]$ acts into $\langle z\rangle$:
$D_g\alpha$ takes values there, and $\alpha D_g$ does too because
$\mu_g$ lands on the $p$-axis. It acts trivially by the fixed-index
bound. For $b\in T$ with $\nu(b)=p$ this gives
$\alpha D_g b=D_g\alpha b=z$. Thus $D_g b\in A_0\cap(U-R)$.
But the consequence of (S) now excludes the lift of $p$ in $[T,t]$.

This proves the two vanishings. If $a>8$, (0) now gives
$\alpha^2 T\ne0$ so $D_*$ meets $U-R$. The consequence of (S)
shows $T_0/U$ injects into $P/(\Phi(N)U)$, with $U\le\Phi(N)R$.
The span in $E$ of $\rho(b),\mu_i(b),\nu(b)$ has dimension two
on the sum of the axes by the projectors. Thus it has dimension
two also on both axes, by constancy of $|\Phi(G)R|$ and the product
formula. This proves the off-diagonal assertion.

For $a=8$, put $A_*=\left(\begin{smallmatrix}a_1&b_1\\c_1&d_1\end{smallmatrix}\right)$
and write $O$ for its off-diagonal part. Modulo $z$, under the same
identifications as for the field pencil, the differences of $[g,t]$
and $t^2$ are $O$ and
$A_*+A_*^2=b_1c_1\,1+(1+a_1+d_1)O$. If $b_1c_1=0$, either
$t^2$ or $t^2[g,t]$ acts into $\langle z\rangle$, impossible.
This completes the proof at both indices. In fact the action of
$[g,t]$ is always that of $w$: it is nonzero modulo $z$ by the
off-diagonal assertion and centralizes $T$ (use (S) for $a>8$,
and $T=T_0$ otherwise), so use (0) or $XC_0=X\langle w\rangle$
respectively.

Return to $a=k=8$ for the next exclusion.

**The other rank-one case, $(j_2,r)=(1,1),\ d\rho=0$.** As in
item 2, $Y=\langle z\rangle$, $z\notin K(N)$. Take $p,q$ with
$\rho=l p$, $d(p)=0$, $d(q)=z$. We have
$\alpha p=A_1 z$ since $p$ is represented modulo $U$ by a double.
Choose $g,h$ with $\lambda_g(p)=z,\lambda_h(p)=0$ by (3).
Put $\lambda_g(q)=e_0,\lambda_h(q)=s_0\ne0,\alpha q=\tau$.
Write $\mu_g=(m,l)$, $\mu_h=(n,0)$, $\nu=(n_*,\chi)$.
Then $l,\chi$ are independent coordinates on $B/T$ by (8).
The differences of the following elements, reduced modulo $z$,
are as indicated (expand the two products, as in (3)):

$$
\begin{array}{c|ccccc}
 & g^2 &[g,h] &[h,t] &[g,t] & t^2\\\hline
 \bmod z & l e_0 & l s_0 & \chi s_0 & l\tau+\chi e_0 & \chi\tau .
\end{array}
$$

The first four entries are zero or the same map modulo $z$,
because the elements are in $XC_0$. This forces $s_0=z$ and
$e_0\in\langle z\rangle$; injectivity of $t^2$ forces
$\tau\notin\langle z\rangle$. Change $q$ by $p$ to make $e_0=0$
(redefining $\tau,n_*,m$ accordingly). The first three operators
are zero even before reduction, and $[g,t]$ gives $Z_b$. The
square and commutator formulas give $m=n=l$. In particular
$J'$ acts through just $Z_b$ since $J$ is generated by
$X,C,g,h,t$, with $X$ acting trivially and $C$ central in $J$.

We next prove $z\in Q(N)$. For the exterior direction $(l,\chi)=(1,0)$,
write $\alpha b=n_* p+u_*$, $2b=p+u'$ with $u_*,u'\in U$.
Then $\alpha u'=A_1 z$ by doubling. The nonzero value
$D_{t^2} b$ is $z$ and equals $n_* A_1 z+\alpha u_*$,
so $\alpha(\alpha b-n_*2b)=z$. This puts $U$ in $\Phi(G)R$
on that line. The two coefficients of $E$ are both attained
there, by $\rho,\mu_g$. On $(0,1)$ only $\nu$ contributes
in $E$. Hence if $T_0/U$ injects into $P/\Phi(N)U$ the two
orders of $\Phi(G)R$ differ. An element projecting off
$\langle p\rangle$ cannot be in $\Phi(N)U$ since its square
is $z\notin K(N)$ and $\Phi(N)$ centralizes $U$. Thus
$p\in\Phi(N)U$, and commuting with $g$ gives $z\in Q(N)$.

Finally (7) gives the **common** value $K(G)=K(N)\langle z\rangle$
on all lines. Use the intrinsic rule $[H_G',G]K(G)$.
Modulo $[J',N]K(N)\langle z\rangle$ its extra generator $Z_b$
vanishes on $l=0$ and equals $\tau$ on $l=1$. Thus
$\tau\in [J',N]K(N)\langle z\rangle\le Q(N)K(N)$.
As $[T_0,P]\le\langle z,\tau\rangle$, this gives
$Q(P)K(P)=Q(N)K(N)$ by §§2,5. This is nontrivial descent,
since $QK$ is monotone and isomorphism invariant.

**Same ranks when $a>8$.** Use the same coordinates and the same
table modulo $z$ (now $m,n,n_*$ can be nonzero on $T$). The table
still factors through $B/T$ because $l,\chi$ vanish on $T$ by (7)
and $z\notin K(N)$, and they are independent by (8). Consequently
$[T,t^2]$ is precisely $\langle z\rangle$ by (0), so $z\in Q(N)$.
The first four columns lie in the image of $XC_0$ since
$\Phi(J)\le XC$, hence span dimension at most $\log_2(a/4)$ by
$[C_0:C_1]=a/4$. In particular if $e_0,s_0$ are independent
modulo $z$ then those columns have dimension four, forcing $a\ge64$.

There is a further necessary column test. Put
$H_*=[J',N]K(N)\langle z\rangle$. The rule $[H_G',G]K(G)$
has extra columns $s_0$ and respectively $\tau,e_0,\tau+e_0$
over $H_*$, by the table (again $K(G)=K(N)\langle z\rangle$).
Thus $\tau,e_0$ are either both zero or independent modulo
$H_*\langle s_0\rangle$. In the former case $s_0\notin Q(N)K(N)$,
else all of $[T_0,P]$ is in $Q(N)K(N)$ and the preceding descent
applies. In particular $s_0,e_0$ cannot both vanish modulo $z$.

### The remaining index-one doubling map into a two-dimensional power group

Here $j_2=2,r=1$ and $a$ is arbitrary. The following further
cuts use $Q^+(Y)=Q(Y)K(Y)$.
Write $\rho=l p$ and $\mu_i=l p_i$ as above. Then
$\lambda_i(p)=d(p_i)$, and (3) gives

$$
       \lambda_i(p_i)=d(p_i),\qquad
       \lambda_i(p_j)=\lambda_j(p_i) .                     \tag{9}
$$

Indeed all the relevant maps factor through $l$. The common kernel
of the $\mu_i$ is $\ker l$, so $l(T)=0$ by the supplement test.
Let $v=d^{-1}(z)$. On $\ker l-T$ we have $\nu=v$ by (8), whence
$\nu(T)=0$ by subtracting two such lifts. All of $\mu_i,\nu,\rho$
therefore factor through the exterior plane. Also $K(G)=K(N)Y$
on every line, since $Y\cap K(N)$ is a line missing $z$.

**First, $z\notin Q^+(N)$.** Otherwise $Y\le Q^+(N)$.
If the $p_i$ span a line it is $\langle p\rangle$ by §4;
choose an exterior lift with $\nu$ in that line. Then both its
double and its first differences from $N$ belong to
$U+\langle p\rangle$, elementary central modulo $Y$ since
$\alpha p\in Y$ (represent $p$ by a double). Thus $Q^+(G)=Q^+(N)$
there, and equality propagates to $P$ by §§2,5.
If instead the $p_i$ span $E$, choose $g,h$ with $p_g=p,p_h=q$
for a complementary $q$. By (9) $\lambda_g=d$, and
$\lambda_h(p)=\lambda_h(q)=d(q)$. Choose $q=v$ if $v\ne p$.
Modulo $Y$, the only potentially nonzero action of commutators
from $J$ on $B$ is $[h,t]$, with difference $l\alpha q$:
indeed $\alpha p\in Y$ and $\lambda_i(E)\le Y$. Comparing
$[H_G',G]K(G)$ on $\ker l$ and off it forces
$\alpha q\in[J',N]K(N)Y\le Q^+(N)$. Consequently
$[T_0,P]\le Q^+(N)$ and $Q^+(P)=Q^+(N)$ in this case too.
This would give nontrivial descent, proving the assertion.

Every difference of $\Phi(J)$ on $T$ now vanishes. In fact first
differences on $T$ land in $U$ since $\mu_i(T)=\nu(T)=0$, so
the second differences and the actions of $\Phi(J)$ land in
$\langle z\rangle$; but $[T,\Phi(J)]\le Q(N)$. Hence on $B/T$
each nonzero action from $\Phi(J)$ is injective by the fixed-index
bound or the ambient CD argument. In particular $t^2$ acts
injectively, as does its product with any commutator from $J$.
Since $t^2$ centralizes $T$, (0) gives **$a=k=8$**.

**If $p\ne v$**, take $q=v$, $y=d(p)$, $\nu=A_1 l p+\chi q$
for a bit $A_1$ and independent $l,\chi$. Then
$\alpha p=A_1 y\bmod z$ by doubling. For any $i$ the difference
of $[i,t]$ on the $\chi=0$ direction is zero modulo $z$ when
$p_i\in\langle p\rangle$; this follows by expanding
$\alpha D_i+D_i\alpha$. The same is true of $t^2$ since
$A_1^2=A_1$. Hence such a commutator acts trivially, or else
both injective maps have value $z$ on that direction, impossible
for their product.

If the $p_i$ span a line, take $h$ with $p_h=0$.
Triviality of $[h,t]$ gives $\chi\lambda_h(q)=\alpha D_h b$
on every lift $b$, so $\lambda_h(q)=z$ and $D_h b$ hits $U-R$
whenever $\chi=1$. Modulo $\Phi(N)U$, the vector $q$ is independent
of $\langle p\rangle$: no $q+c p$ can lie there since commuting
with $h$ gives $z\notin Q(N)$. On $(l,\chi)=(1,1)$ the subgroup
$\Phi(G)R$ contains $U$ and both $p,q$ modulo $\Phi(N)U$, whereas
on $(1,0)$ it is contained in $\Phi(N)U\langle p\rangle$.
Impossible. Thus the $p_i$ must span $E$.

In that case on $(1,0)$ write $2b=p+u'$, $\alpha b=A_1p+u_*$
with $u',u_*\in U$. As above $D_{t^2} b=z$; expanding gives
$\alpha(\alpha b-A_1(2b))=z$, using $2\alpha b=A_1y$
and $A_1^2=A_1$. Thus $\Phi(G)R$ contains $U$ and both
directions on $(1,0)$, while only $q$ occurs modulo $\Phi(N)U$
on $(0,1)$. By equal orders $p+c q\in\Phi(N)U$ for some bit $c$.
Commuting with $h$ gives $(1+c)z\in Q(N)$, so $c=1$.

**If $p=v$**, take any complementary $q$, $y=d(q)$ and write
$\nu=\chi p+A_1 lq$ with $l,\chi$ independent.
Then $\alpha p=A_1y\bmod z$. If the $p_i$ span $E$, use $g,h$
from (9). The differences of $t^2$ and $[h,t]$ modulo $z$ are
respectively

$$
 A_1(l(y+\alpha q)+\chi y),\qquad
 l\alpha q+(\chi+A_1l)y.
$$

So $t^2[h,t]^{A_1}$ has rank at most one, impossible. Thus the
$p_i$ span $\langle p\rangle$ and $A_1=1$ since $\nu,\mu_i$
together span $E$. Take $h$ with $p_h=0$. The difference of
$[h,t]$ is $l\lambda_h(q)+\alpha D_h b$. If it is nonzero it
is injective on $B/T$, so $\alpha D_h b=z$ on $(0,1)$.
If zero, $\lambda_h(q)=z$ by nonvanishing and
$\alpha D_h b=l z$. In either case some lift with $l=1$ has
$D_h b\in U-R$ (in the nonzero case use additivity).
As before its $\Phi(G)R$ contains $U$ and both $p,q$ modulo
$\Phi(N)U$, while only $p$ occurs on $l=0$. Thus some $q+c p$
lies in $\Phi(N)U$. Commuting with $h$ puts
$\lambda_h(q)\in Q(N)$, excluding $\lambda_h(q)=z$.

In both surviving configurations there is therefore an element
of $\Phi(N)U$ projecting to a vector complementary to $v$,
whose double spans $Y\cap K(N)$: square the product using
$[\Phi(N),U]=1$.

## 6. What remains and transfer

* `fullEight`: residuals $(j_2,r)=(0,0)$, $(1,1)$ with $d\rho=0$
  and $a>8$, $(2,1)$ with $a=8$ and either $p=v$ and the $p_i$
  spanning a line or $p\ne v$ and the $p_i$ spanning the plane,
  $(2,2)$ split with both off-diagonal entries one, or $(2,2)$
  field with $a>8$ and $z\notin Y$,
  **all** subject to §§3–5 and the original
  hypotheses. In particular class above three, a moving odd action
  on $E$, and all other rank pairs are excluded.
* `fullLarge`: impose (0), (1), (2), (5), the fourth-term test and
  the L4b noncyclicity restriction; the subcell (6) requires class
  three and $[\Sigma,P]\le R$. No argument here bounds $k$.
* `partial`: impose (0), (1), (2), (5), the fourth-term test and the
  same conditional class test. In **either** row the binary
  $U[B,M]$ subcell requires $a=k$, class three and the power
  restrictions at the end of §4. We did not assume $I$
  central, $M=HL$, or $N=FJ$ here.

The Frattini and fourth-term tests use only an abelian normal
supplement $B$ and the witness isomorphisms/minimality, so apply
also to strict-even. The binary calculation preceding (5) uses
the supplement and fixed-index bounds, not $t\in J$.
The class cut (6) likewise uses only $N=\langle D,t\rangle$,
not $t\in J$. In contrast (1) needs $t$ in the intrinsic line top;
the use of (1) in proving (5) must be replaced in the even case:
when $y=z$ one has $[B,P,P]\le\langle y\rangle$ and a weak
$b$ need not have vanishing triple contribution. Thus **only**
the $y\ne z$ part of the last step of (5) is asserted to transfer
without a separate scalar test.

## 7. Mechanical controls

The accompanying `leaf_O4_strictMixed_check.g` uses all order-32
groups and fixed-stride samples at orders 64 and 128. In its final
sample it checks the Frattini, $Q$, fourth-term and assembly formulas
on 5,044 normal abelian supplement/plane markings, with 16 scalar
and 50 active $K$ markings. The pencil control finds three split
planes and one field plane. The transvection control leaves **one**
local pair; §3 needs a weak lift, not a matrix-only obstruction.
`leaf_O4_strictMixed_local.g` includes a nonzero fourth-term example
($D_{32}\times C_2$ with extras of orders $1,2,2$), the rank-one
and field column checks, the four split matrices without a scalar
correction, 263 strict CD-top enlargements, 20 binary Frattini
index comparisons, a separate index-four control on
$D_{16}\times D_{16}$ and 50 cyclic-extension controls for
the deep $Q$ and $K$ bounds.
The samples and finite control computations are not witness searches
and do not verify the witness-dependent implications or replace the
proofs above.
