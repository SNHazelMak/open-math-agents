# O7, L5 — a second-centre size obstruction

**Partial, order-free.** The new closures include both **IIb-1 and IIb-2**,
all of **II with $q_0=4$**, and all of **IIa with $b_0=4$** (not only
the old small-order row). There are further restrictions in I and IIb.
This is not a proof of the unsplit Lean leaf. See the decision list below.

## 1. Statement and inputs

`Skeleton.lean`, `leaf_O7`: a minimum witness with `Branch 1 1`, `b=2`,
`Common`, `s=1`. In particular $P=MN$, $D=M\cap N$,
$P/D=C_4\times V$, $V=C_2^2$, via the quotient maps $\pi,\nu$ with
kernels $M,N$. Put $G_v=\nu^{-1}\langle v\rangle$ for $v\ne0$.
Write

$$
B(X)=\Omega_1 Z(X),\qquad
E(X)=\{x\in X:x^2\in B(X),\ [x,X]\le B(X)\}.
$$

The latter is a characteristic subgroup (the inverse image of
$\Omega_1 Z(X/B(X))$). Write $R=B(P)$, $U=B(M)$, $W=B(N)$, $S=B(D)$.
The common inputs and the two structural cases below are from
`L2/leaf_O7_draft.md`, through “The split” and “A coupled optimal product”,
with `L2/leaf_O7_review.md` and `L3/leaf_O7_review.md`. In particular:

* $U,W\le D$, $U=R\langle u\rangle$, $W=R\langle w\rangle$,
  $S=UW$, $U\cap W=R$, $[U:R]=[W:R]=2$. The containment for $U$
  uses the minimum-witness c2 H2.5; the one for $W$ is in `Branch`.
  We use $C_M(D)=Z(D)$ from the same result. For $g\in P$,
  $[u,g]=z^{\pi(g)\bmod 2}$, $[w,g]=z_{\nu(g)}$, where $z\ne1$ and
  $v\mapsto z_v$ is linear and injective into $R$; put $Z=[w,M]$,
  the resulting plane. Indeed both actions fix $R$ and act trivially
  modulo it on the respective elementary centres; every line moves $w$
  by $d=1$ and uniformity of $B(G_v)=C_W(G_v)=R$.
* Write $H_X,K_X$ for the greatest and least Chermak–Delgado (CD)
  members of $X$, and $m(X)$ for the maximum weight $|A||B|$ of a
  commuting pair. Write $m=m(M)=m(N)$, $H=H_M$, $K=K_M$, $J=H_N$,
  $C=K_{G_v}$ (common). Thus **$K$ here denotes the CD bottom, not
  $M\Phi(P)$**. One has $m(G_v)=m$, $H_{G_v}\cap N=J$,
  $K_N=C\times\langle w\rangle$, $L=C_P(C)$, $L\cap N=J$ and
  $L\cap G_v=H_{G_v}$. These follow by intersecting both coordinates
  of a commuting pair with $N$ and adjoining $W$ to both (a loss on
  one side forces the other to miss $w$), using the CD extrema and
  `b=2`. We use $K_X=Z(H_X)=C_X(H_X)$ and $H_X=C_X(K_X)$.
* $a=|\pi(C)|\in\{1,2\}$, $\lambda=m(P)/m\in\{2,4\}$,
  $j=|\pi(J)|\in\{2,4\}$ in the cases below. The isomorphism
  $f:M\to N$ carries $H,K,U,E(M)$ to $J,K_N,W,E(N)$ respectively.
  If a nontrivial subgroup of $D$ is matched by $f$ and by the three
  overgroup isomorphisms, and is normal in $P$, quotienting by it
  contradicts minimality. In particular this applies to a common
  nontrivial characteristic-rule value (r2 Lemma 10).

## 2. L4b repairs and Case I

At $a=1$ the reviewed L2 reduction gives full CD tops in both kernels
and all three overgroups, and
$Z(M)=U,\ Z(N)=W,\ Z(G_v)=Z(P)=C=R$. This reduction uses the smaller
witness in $L$ and the common-square descent, **not** any unconditional
CD inheritance for $M\Phi(P)$. Both values of $\lambda$ are allowed.

### Repairs

For $X$ with $m(X)=|X||Z(X)|$ put $Z_X=Z(X)$. Call an index-two CD
subgroup a point. The following is the corrected part of L4b §§2–4.

* For a point $Y$, $C_X(Y)=Z_X\langle b\rangle$ of order $2|Z_X|$
  is abelian. **It lies in $Y$**: otherwise an element of it outside $Y$
  together with $Y$ generates $X$, so the whole abelian centralizer
  centralizes $X$, impossible. Hence $C_X(b)=Y$. Normality of $Y$
  fixes the unique nontrivial centralizer coset modulo $Z_X$, so
  $[b,-]$ is a central homomorphism with kernel $Y$, whose unique
  nonidentity image is called the value. Conversely a noncentral
  element with index-two centralizer $Y'$ represents a point, since
  $2|Z_X|\le |Z_X\langle b\rangle|\le |C_X(Y')|\le 2|Z_X|$.
  This is the **inequality**, not an a priori square assertion, needed
  in L4b T(ii) when $Y'=C_X(b)$ is computed by extending from $Y$.
* In $G_v$, $N$ **is** a point represented by $w$ with value $z_v$;
  the other designated point is $C_{G_v}(u)$ with value $z$.
  Every representative belongs to $E(G_v)\le N$: the first containment
  uses $Z(G_v)=R$ and the second is c4/test2 Corollary 4 (common
  $B(G_v)=R$). Each point other than $N$ thus restricts to a point
  of $N$ with unchanged value, by the converse above. Conversely, a
  representative of a point of $N$ lifts if it commutes with some
  element outside $N$ in $G_v$; then its centralizer indeed has index
  two. Visibility is existential over representatives.
* Delete the old rank assertion. For value $c$, let $t_c$ count
  **points** of $N$ with that value and a visible representative.
  Above each such point the two possible cosets modulo $R$ differ
  by $w$. For $c\ne z_v$ exactly one works: the exterior commutator
  must belong to $\langle c\rangle$ and changes by $z_v$. For $c=z_v$
  both work, and $N$ contributes one more. Thus the numbers of
  points are $t_c$ and $1+2t_c$ respectively. If a rank is desired,
  the cosets with commutators in $\langle c\rangle$, including the
  identity coset, form an elementary space (products and squares
  follow from centrality). The point count is $2^{d_c}-1$.

In particular the old `zIn ∧ allz` closure stands for both $\lambda$:
if $z\in Z$ and the only point value of $N$ is $z$, the overgroups
have respectively one, two, two distinct values. Here `allz` refers to
`CD.MaximalWeight` **inside $N$**, mapping commutators to $P$ by the
subtype before comparison, as in the L4b review.

### New Case I restrictions when $e=\dim E(N)/W=2$

We give the details because the point values themselves need not be
fixed by a sibling isomorphism. Put $x=f^{-1}(u)$, $y=f(w)$,
$\ell=[x,M]=\langle f^{-1}(z)\rangle$, $Y=[y,N]=f(Z)$.
The two independent directions in $E(M)/U$ are $x,w$ (commutator
ranks one and two), so always $e\ge2$. Assume equality. Then
$E(M)=S\langle x\rangle$ and $E(N)=S\langle y\rangle$.
Since $E(N)$ has even projection ($W\le D$), $u$ centralizes it,
so $x$ centralizes $w$, i.e. $x\in D$. Also $[x,D]=\ell$, since
otherwise the involution $x$ belongs to $B(D)=S$. Normality modulo
$S$ implies $x^g\in xS$ for $g\in P$; hence $\ell=[x,D]$ is normal
and $\ell\le R$. In particular

$$
[wx,M]=Z\ell,\qquad [yu,N]=Y\langle z\rangle.
$$

The first equality follows by restricting first to $D$ and then
using the full plane from $w$. As in the L2 second-centre argument,
$Y\le R$: if not, conjugation of an element in $Y\setminus R$ adds
any prescribed $z_v$. Choose $g$ with $Y^g\ne Y$. Since $y^g\in yS$,
$[y,D]\le Y\cap Y^g$ has rank at most one and
$Y^g\le Y\langle z\rangle$. Thus $z\notin Y$, but $[yu,N]$ has rank
at most two since $[yu,D]=[y,D]$ and $N/D$ is cyclic, a contradiction.

The only point value in $N$ is $z$: representatives are in $E(N)$,
and each element of $yS$ has commutator rank at least two by the
preceding equations. Thus we need only treat $z\notin Z$.

**Claim I.** $E(G_v)=E(N)$ on all three lines, and

$$
T_1:=[E(N),N]=Y\langle z\rangle,\qquad T_1\cap Z=1.
$$

Indeed $S\le E(G_v)\le E(N)$, with the second containment as in the
repairs. If all are $S$, the map $g\mapsto[y,g]R$ from $M$ to $S/R$
induces an injection of $V$: it is linear since $[S,P]\le R$, kills
$D$ since $Y\le R$, and a zero on any line would put $y$ in its
$E(G_v)$. Write the two coordinates of this isomorphism in the basis
$uR,wR$ as $a(v),b(v)$. Some $a(v)=1$ gives
$Y=[y^g,N]=[yu,N]$, so $z\in Y$. For the two directions with
$b(v)=1$, $[y,g^2]=[y,g][y,g]^g=z_v$ lies in $Y$ as $g^2\in D$.
Then $Y=Z$, impossible. Uniform sizes now give the claimed equality.

For the intersection assertion set $Y_0=[y,D]$. It has rank at least
one, and either $Y_0=Y$ or $z\in Y_0$: if the rank is one, $[yu,N]$
has rank at most two, so $z\in Y$, and both $[y,t]$ and $[y,t]z$
must generate $Y/Y_0$ for an odd $t\in N$. This forces $z\in Y_0$.
The only two points in $G_v$ are the ones represented by $w,u$, by
restriction or the fibre counts. Their intersection is
$D\langle t^2\rangle$, and $[E(G_v),D\langle t^2\rangle]=Y_0$
since $[y,t^2]=1$. Counting how many of the two values belong to
this intrinsic subgroup shows $Z\cap Y_0$ cannot be a line (the count
is $\mathbf1_{z\in Y_0}+\mathbf1_{z_v\in Y_0}$).

Next count the points $Q$ for which their
own value belongs to $[E(G_v),Q]$. For the point $N$ the test is
$z_v\in T_1$. For $Q=C_{G_v}(u)$ the subgroup $[E(G_v),Q]$ contains
$Y_0$ and $z_v$, since $Q$ contains $D$ and a lift of $v$ in $M$.
If $Z\cap T_1$ is a line, on its unique direction **both** tests
hold: either $z\in Y_0$, or $Y_0=Y$, $z\notin Y$, in which case
$z_v\notin Y$ by the previous count and $z\in Y_0\langle z_v\rangle$.
On each other direction the first test fails, contradicting invariance.

There is one more possibility, $Z\le T_1$. Since $z\notin Z$,
this would give $\dim T_1=3$, $z\notin Y$, $Y_0=Y$ and $Z\cap Y$
a line, already excluded by the further count. This proves Claim I.

Consequently $e=2$ forces $\dim R\ge4$, or $\ge5$ if $z\notin Y$.
Moreover **$y\notin D$**: otherwise $[y,M]\le R$ by
$E(G_v)=E(N)$, so $y\in E(M)$ and $y\in xS$. Then
$Y_0=\ell$ has rank one, so $z\in Y=f(Z)$ and
$1\ne\ell\le Z\cap T_1$, impossible. This last conclusion is for
every chosen kernel isomorphism.

## 3. A size obstruction independent of CD

**Lemma E.** In any Case-2 witness with $W\le D$ one has
$[E(M):E(M)\cap D]\le2$.

Suppose $M=D E(M)$. Take $d\in E(N)\cap D$. Then $d^2\in W$
and $[d,D]\le W$, so they centralize $D$. For each $s\in E(M)$
the map $[s,-]:M\to U$ is a homomorphism into an elementary central
group. It kills squares and commutators, hence $s$ centralizes $d^2$
and $[d,D]$. Thus both lie in $U$, and $[d,E(M)]\le U$ as well.
This proves $E(N)\cap D\le E(M)\cap D$. But $E(N)$ has even
projection and $E(M)$ was supposed to have full projection, giving

$$
|E(N)|\le 2|E(M)\cap D|=\tfrac12|E(M)|,
$$

contrary to isomorphism. This proof needs neither minimality nor the
overgroup isomorphisms. With just one exterior $s\in E(M)$ in O7 we
still obtain $d^2\in R$ and $[d,D]\le R$, since $C_W(s)=R$.

## 4. Case II structure and the small bottom

Use the following reviewed L2 Case II facts, with the L3 scope repairs:

$$
F=H\cap D,\quad T=K\cap D,\quad A=J\cap D,\quad C_0=C\cap D,
\quad b_0=[T:U],\quad q_0=[D:F]=[M:H],\quad n=[H:K],
\quad p=[T:T\cap C_0]=[F:F\cap A].
$$

Here $a=2$, $\lambda=4$, $m(D)=m/4$, $K$ and $C$ are normal abelian
subgroups of $P$ centralizing each other, $M=DK$, $H=FK$,
$K/T\simeq V$, $|C_0|=|T|$, $[C:C_0]=2$, $T\le A$,
$C_0\le F$, $[D:A]=j q_0/4$. Also $[K,P]\le T$ by normality and
$P/D$ abelian. The commuting pair $(FW,TW)$ is optimal in $D$;
in particular $C_D(T)=FW$. The bounds are $b_0\ge2$,
$4\le q_0\le 2b_0$, $n\ge p^2$, $n\ne2$, $\dim R\ge3$.
At $j=2$ one has $u\in C$; at $j=4$, $u\notin C$. We use only
the reviewed order-free reductions, not a bound on the size of $P$.

Lemma E immediately excludes the cell **$K^2\le U$ and $[K,M]\le U$**
in all of II. Here $K^2$ denotes the subgroup of squares.

### Theorem B. The entire $b_0=2$ cell is impossible.

We detail the small-bottom argument to show that there is no condition
on $n$. Here $q_0=4$, $|T|=4|R|$, and $p\le4$ since $R\le T\cap C$.
The old $p=1$ row is closed. If $j=2$, $[D:A]=2$ gives $p\le2$
and $T$ is elementary: $T=C_K(w)$, so
$f(T)=C_{K_N}(f(w))$ contains $UW$ of the same order (the involution
$f(w)$ is even, and $U\le C$). Thus $T$ is not centralized by $D$:
otherwise $T\le B(M)=U$. At **every** $p$ the same noncentrality
follows here from $C_D(T)=FW$ and $q_0=4$.

Take $x\in T\setminus U$ and $d\in D\setminus FW$. The index-two
quotient $T/U$ gives $[T,d]=\langle a_0\rangle$ with $a_0=[x,d]\ne1$
in $U$. This lies in $R$ since $[T,D]$ is normal of order two.
Conjugation by $d^2$ changes $k\in K$ by
$[k,d]^2[k,d,d]$, either $1$ or $x^2a_0$. This image cannot have
order two: the commuting pair $(\langle H,d^2\rangle,C_K(d^2))$
would attain or exceed $m$ outside the greatest optimal coordinate.
Hence $d^2\in F$, $D/F$ is elementary and the same conclusion about
squares holds for all of $D$.

If $[K,M]\le U$, then $K^2\le T$ centralizes $D$ and so lies in $U$
as $C_T(D)=U$ by the nontrivial action on $T$. This contradicts
Lemma E. Thus $[K,d]\not\le U$ (the other generators $F,w,K$
give commutators in $R$), and the preceding norm gives

$$
x^2=a_0,\qquad K^4=T^2=\langle a_0\rangle,\qquad
[k,d]\in U\ \Longleftrightarrow\ k^2\in U\quad(k\in K).
$$

Indeed $[k^2,d]=[k,d]^2$ and $k^2\in T$; some $k^2$ lies outside
$U$. This excludes $j=2$, and leaves the non-elementary $T$ case at
$j=4$. Necessarily

$$
C^4=K_N^4=\langle f(a_0)\rangle\ne\langle a_0\rangle
$$

by common fourth-power descent on the CD bottoms. Both lines are
normal in $P$ and lie in $D$.

Suppose $p=2$. Now $I=T\cap C$ has index two in $T$ and misses $u$.
Choose $x\in I\setminus U$, so $T=IU$. Choose odd $t\in J$. Then
$[x,t]=1$, $[T,t]=\langle z\rangle$, $N=\langle D,t\rangle$.
For each $k\in K$ set $h=[k,t]\in T$. We have

$$
h^2=[k^2,t]\in\langle z\rangle,\qquad
[k,t^2]=h^2[h,t]\in\langle z\rangle .
$$

Since $t^2\in J$ projects to the even coset, $t^2\in AC$.
Here $[A:A\cap F]=p=2$ by $[D:A]=[D:F]=4$, and $w\in A\setminus F$.
Hence $A=(A\cap F)\langle w\rangle$. Its action on $K$ is just the
order-two group generated by $w$, whose nonidentity action has
commutator image the **plane** $Z$. As $C$ centralizes $K$, the
line bound forces $[K,t^2]=1$.

Now $x\in C\le K_N$, so $k=f^{-1}(x)\in K$. It cannot lie in $T$:
the only possible nontrivial square in $f(T)$ is $f(a_0)$, whereas
$x^2=a_0$. Since $[x,N]=[x,D]=\langle a_0\rangle$,

$$
[k,M]=\langle k^2\rangle=\langle[k,w]\rangle\le R
$$

(the last commutator is nontrivial as $k\notin D$). Thus
$h=[k,t]$ has $h^2=1$, whence $h\in U$ since every element of
$T\setminus U$ squares to $a_0$. The identity $[k,t^2]=1$ now
gives $[h,t]=1$, so $h\in R$. This puts $k\in Z_2(P)\setminus N$,
contrary to c3 H8.3. This excludes **IIb-1 in full**.

### The last small-bottom cell: a derived-commutator count

Now let $p=4$ (in fact the following argument works also for $p=2$
at $j=4$). Again take odd $t\in J$, but **do not** suppose $t$
centralizes $x$. Instead choose $x=k_1^2\notin U$, $k_1\in K$.
Then $[x,t]=[k_1,t]^2=a_0^r$ for some bit $r$, since
$[k_1,t]\in T$ and $K$ is abelian. In particular $[T,P]\le R$.
For each $k\in K$ write

$$
k^2=x^\kappa u^i\bmod R,\qquad
[k,d]=x^\kappa u^\beta\bmod R,\qquad
[k,t]=x^\rho u^\sigma\bmod R .
$$

The first two $x$-coordinates agree by the square test above.
The functions $\kappa,\rho$ are linear on $K/T=V$: the square and
difference maps on $K$ are homomorphisms, and $T^2,[T,t]\le U$.
The equality $[k^2,t]=[k,t]^2$ gives

$$
a_0^{\kappa r} z^i = a_0^\rho .
$$

Consequently the norm and the interchange error both have image in
the single line $\langle z\rangle$:

$$
\begin{aligned}
[k,t^2]&=a_0^{\rho(1+r)}z^\sigma,\\
[k,d,t][k,t,d]^{-1}&=a_0^{\kappa r+\rho}z^\beta .
\end{aligned}
$$

For the first formula, if $r=0$ then $a_0^\rho=z^i$, and if $r=1$
the $a_0$ factor vanishes. For the second, expand $k^{dt}$ and
$k^{td}$ in the abelian $K$: their ratio is exactly the displayed
error, hence this also bounds the image of $dt(td)^{-1}$ acting
on $K$ (conjugating the error preserves the central line).
Both actions must be trivial. Indeed $t^2\in CD$ with $C$ centralizing
$K$, and the word $dt(td)^{-1}$ lies in $D$; no action by $D$ has
image of order two by the same CD weight test used for $d^2$.
The remaining generators $F,w$ act trivially or by a central
difference $z_{\nu(k)}$ fixed by $P$. Thus all $N$-actions on $K$
commute and $[K,N']=1$.

For fixed $k$ the triple map $(g,h)\mapsto[k,g,h]$ on $N\times N$
is multiplicative in both slots: the first differences lie in $T$,
whose further differences are central, so the cross terms die.
It kills $F,w$ in either slot. In the generating directions $d,t$
the matrix of bits in the line $\langle a_0\rangle$ is

$$
B_v=\begin{pmatrix}\kappa(v)&\rho(v)\\
                    \rho(v)&\rho(v)\end{pmatrix},\qquad v=\nu(k).
$$

Indeed the off-diagonal entries agree by interchange, and
$[k,t,t]=[k,t]^2$ by the vanishing norm. There is no nonzero common
kernel direction of $\kappa,\rho$, or its lift would satisfy
$[k,P,P]=1$ (use $P=NK$ and $K$ abelian), violating c3 H8.3.
Thus the two coordinates are independent. Also the two directions
$d,t$ give a genuine plane quotient of $N$: send $g$ to its action
on $K$ modulo the action of $w$. This quotient is elementary of
rank at most two by the norm, interchange and $d^2\in F$. A
relation between $d,t$ would be a null vector for every displayed
matrix, impossible since $(\kappa,\rho)=(0,1)$ gives rank two.
Write $\bar n$ for the corresponding coordinate vector of $n\in N$.

**Disjointness.** We have $a_0\notin\gamma_3(N)$. Otherwise
$\gamma_3(G_v)=\gamma_3(N)$ for every $v$: adjoining $k$ adds only
the displayed triples, since $[N',k]=1$ and $[k,N,k]=1$.
Likewise $\gamma_3(P)=\gamma_3(N)$ since all of $K$ commutes with
$N'$ and with $[K,N]$. Hence $\gamma_3(M)\le\gamma_3(N)$ with
equal orders, and the common nontrivial third term descends.

Now compare the isomorphism invariant
$\sum_{g\in G_v}|[G_v',g]|$, where brackets with an element denote
the subgroup generated by all the corresponding commutators.
For $g=n k^i$, $n\in N$, $i=0,1$, $k$ a fixed lift of $v$ in $K$,

$$
|[G_v',g]|=|[N',n]|\,
\begin{cases}
1 & B_v\bar n=0,\\
2 & B_v\bar n\ne0 .
\end{cases}
$$

Indeed $G_v'=N'[k,N]$ (the second factor is normalized by $N$ by
the commutator identity, and $k$ centralizes it). Both factors are
centralized by $k$. The first contributes $[N',n]\le\gamma_3(N)$,
the second exactly the column image on $\bar n$ in the central
line $\langle a_0\rangle$, disjoint by the preceding paragraph.
There are no other terms since $[K,N']=1$.

The three matrices have ranks $1,2,1$. The nonsingular one gives
a pointwise no-smaller summand and a **strictly** larger one for
any $\bar n$ in the nonzero kernel direction of a rank-one matrix.
This contradicts the overgroup isomorphisms and closes **IIb-2**.

## 5. Case IIa: aligned bottoms $p=1$

The reviewed aligned-intersection reduction gives
$j=2$, $C_0=T$, $A=FW$, $J=FWC$ and $K,C$ elementary abelian.
Thus **$[K,M]\not\le U$** by Lemma E. Also $C_D(T)=FW$ as above.
All action arguments below use $F$ as the kernel on $K$ in $D$,
not an assumption $F=T$.

**The quotient $Q=D/F\simeq M/H\simeq N/J$ has a central plane.**
Indeed $wF$ is a central involution. Write $f(w)=dc$ with $d\in D$,
$c\in C$, possible since the projection is even. Then $d\notin FW$
as $w\notin H$. Also $[f(w),N]=f(Z)=[f(w),K_N]\le R$ since
$K$ projects onto $V$, $K_N=CW$, $C$ is normal in $P$, and
$W\cap C=R$. Since $[C,N]\le T$, this gives $[d,D]\le T$ and
$d^2\in T$ by taking the square modulo $T$. Thus $dF$ supplies
the second central involution. In particular $Q$ of order four is
elementary. There $d^2\in F$ implies $[K,d]$ is fixed by $d$
on the elementary $K$. It lies in $T$ and the $d$-fixed subgroup
of $T$ is $U$ because $D=\langle F,w,d\rangle$. This contradicts
$[K,M]\not\le U$, **closing $q_0=4$ at every $n$**.

Suppose $b_0=4$. Then only $q_0=8$ remains. The argument below extends
the L2 last-row operator test without either the $n=1$ or the
$|R|=8$ hypothesis. The central plane forces $Q$ abelian. If
$Q=C_4\times C_2$ and $wF$ is not a square, then $DJ/J\simeq
Q/\langle wF\rangle$ is cyclic of order four. Its involution $f(w)J$
is a square, impossible by the induced isomorphism. Otherwise in this
type take $d^2F=wF$. Write $\Delta_g$ for conjugation minus identity
on $K$. Since $\Delta_d^2 K=Z$ and $\Delta_d K\le T$,
$\Delta_d T=Z$ with kernel $U$ there, by $\dim T/U=2$. The action
on $T$ of an odd $t\in N$ commutes with $d$ since $N/J$ is abelian
and $T\le C$. Thus $\Delta_t T\le U$. Write $t^2=c e$ with $c\in C$,
$e\in D$. Then $e\notin FW$: the subgroup $DJ/J$ is now the entire
elementary subgroup of order four of $N/J$, so $tJ$ has order four.
But $\Delta_e K=\Delta_t^2 K\le U$, so $\Delta_e\Delta_d K=0$
by commutation on $K$. As $\Delta_d K$ projects onto $T/U$, this
forces $e\in C_D(T)=FW$, impossible.

Finally let $Q=C_2^3$ and choose $d,e$ lifting a basis of $D/FW$.
On $K$ their operators commute and square to zero. The mixed product
kills $T$: otherwise $x,\Delta_d x,\Delta_e x$ for a suitable $x\in T$
are independent modulo $U$ (apply the mixed product and then the
individual operators to a relation). Thus both operators send $T$
to $U$. If the mixed product kills $K$ then $[K,M]\le U$, impossible.
Otherwise both maps $T/U\to U$ have rank one, since each is nonzero
and kills the nonzero image modulo $U$ of its own operator on $K$.
Their images agree because of the nonzero mixed product, giving

$$
1\ne [K,M,M]=[T,D]\quad\text{of order two}.
$$

On $C$, the actions of $d,e,t$ commute and square to the identity,
since they factor through $N/J$, which they generate. Every nonzero
mixed difference can be taken with $d$ or $e$ last. As $[C,N]\le T$,
$[C,N,N]\le[T,D]$, and equality follows from $f$ because $K_N=CW$.
On each $G_v$ adjoining a lift $k_v\in K$ to $N$ leaves this same
iterate on $C$, since $k_v$ centralizes $C$ and $[C,N]\le C$.
The characteristic rule $X\mapsto[K_X,X,X]$ now gives forbidden
common descent. This completes **the full $b_0=4$ aligned case**.

## 6. The remaining index-four cells in IIb-3

**Theorem C.** Even without assuming elementary bottoms, $q_0=4$ is
impossible. It remains to take $p\ge2$, $b_0\ge4$. Throughout II,

$$
Z(G_v)=C_C(N)=Z(P),\qquad Z(N)=Z(P)\times\langle w\rangle .
$$

Indeed $Z(G_v)\le K_{G_v}=C$ and $Z(N)\le K_N=C\times\langle w\rangle$.
Conversely $C$ centralizes $K$, $P=NK$, and $Z(P)\le C_P(w)=N$.
Thus if $Z(P)\le D$, the three subgroups $Z(P)^2=Z(N)^2=Z(G_v)^2$
are contained in $Z(M)^2$, the latter of the same order by $f$.
Common descent then forces $Z(M)=U$, $Z(N)=W$, $Z(P)=R$.

**A general fixed-space identity.** Write $I=T\cap C$. For any
$p>1$, without a restriction on $q_0$, $C_C(F)=I$. In fact
$C_C(F)\ge I$ and $[C:I]=2p$, whereas $[JF:J]=p$.
The pair $(JF,C_C(F)W)$ commutes in $N$ and is strictly suboptimal
since $JF>J$. Hence $[C:C_C(F)]>p$, proving equality by the 2-power
indices. Thus $Z(P)\le I\le D$ and the centre descent applies in
every IIb row. In IIa the elementary bottoms already imply elementary
centres of the kernels.

Furthermore, if $FA=D$ then $I$ centralizes $D$ (it centralizes $F$
through $K$ and $A$ through $C$). It centralizes $K$, so $I\le Z(M)=U$.
For $j=2$ this means $I=U$, giving $p=b_0$ and
$q_0=2b_0$. For $j=4$ it means $I=R$, giving $p=2b_0=q_0$.
Here we used $p=[D:A]=jq_0/4$ when $FA=D$.

Return to $q_0=4$. Since $b_0\ge4$, the previous paragraph excludes
$FA=D$. Thus $p=2,j=4$. Choose $e\in F\setminus A$. Since
$F/(F\cap A)$ has order two, the fixed-space identity gives
$C_C(e)=I$ and $C_{K_N}(e)=IW$.

We have $T=IU$ and $[C:I]=4$. The group $M/H$ has order four.
If its nontrivial element $f^{-1}(e)H$ is not $wH$, then
$M=\langle H,w,f^{-1}(e)\rangle$. Set $Y=C_K(f^{-1}(e))$.
Here $[K:Y]=4$ by the fixed-index computation, so $|Y|=|T|$.
Since $C_K(w)=T$, $Y\cap T=C_K(M)=U$. Also $[Y,M]\le R$:
only the commutators with $w$ are needed. Consequently
$Y^2\le Z(M)=U$ and $Y\le E(M)$. Its image in $M/D$ has size
$[Y:Y\cap T]=b_0\ge4$, contrary to Lemma E.

Thus $f(w)J=eJ$. Use the intrinsic rule

$$
L_X^*=C_{K_X}\big(C_X([K_X,X])\big).
$$

In $M$, the inner centralizer contains $HW$ because $[K,M]\le T$.
It cannot be $M$, since $[K,M]\le Z(M)=U$ would give $K^2\le U$
and violate Lemma E. As $HW$ is maximal, $L_M^*=C_K(w)=T$.
Transport gives $L_N^*=C_{K_N}(e)=IW$. On $G_v=N\langle k_v\rangle$
the inner centralizer is generated by its counterpart in $N$ and
$k_v$: $[C,G_v]=[K_N,N]\le C$ and $k_v$ centralizes $C$.
Thus $L_{G_v}^*=L_N^*\cap C=I$. But

$$
[T,M]=[I,D]=[IW,N]=[I,G_v]\ne1,
$$

since $T=IU$, an odd $t\in J$ centralizes $I$, $K$ centralizes $I$,
$W$ centralizes $N$, and $C_D(T)=FW<D$. Descent on
$X\mapsto[L_X^*,X]$ gives the contradiction. This proves Theorem C.
In particular the index-four argument did not require $H$ abelian
or a prescribed order for $H/K$.

## 7. Decision list and residual constraints

Use first-true rows, with all earlier tests negated. The parameter
definitions are in §§1,4 and `L4/leaf_O7_draft.md` §3.1. In particular
$q_0$ is not the skeleton's `w.q`. No order cutoff is used.

**Case I** ($C\le M$): do this list separately for **I.λ2** and
**I.λ4**, i.e. $m(P)=2m$ or $4m$. Write `zIn` for $z\in Z$.

| Test | Status |
|---|---|
| `zIn ∧ allz` | CLOSED (L4b, repaired §2) |
| $[E(M):E(M)\cap D]=4$ | CLOSED (Lemma E) |
| $e=2$ and any of $E(G_v)\ne E(N)$ for some $v$, $T_1\cap Z\ne1$, $f(w)\in D$ | CLOSED (Claim I and consequence) |
| $e=2$ | OPEN I.low: `zOut`, $E(G_v)=E(N)$, $T_1\cap Z=1$, $f(w)\notin D$, $\dim R\ge 2+\dim T_1\ge4$ |
| `zIn` | OPEN I.in: $e\ge3$, not `allz` |
| otherwise | OPEN I.out: $e\ge3$, `zOut` |

In I.low the conditions hold for every kernel isomorphism. In each
open row the point counts in §2 must have the same multiset across
the three overgroups, not necessarily under a fixed naming of values.

**Case II** ($C\not\le M$): $\lambda=4$, $a=2$. The first six rows
retain the old names even when subsumed by the stronger closures.

| Row | Test | Status |
|---|---|---|
| II.n2 | $n=2$ | CLOSED (L3, cyclic central quotient) |
| II.c1 | $b_0=2,\ p=1$ | CLOSED (L3) |
| II.c2 | $b_0=2,\ p=2,\ n=4$ | CLOSED (L3) |
| II.c3 | $p=1,\ q_0=4,\ D/F$ cyclic | CLOSED (L3) |
| II.c4 | $p=1,\ q_0=4,\ n=1,\ D/F$ noncyclic | CLOSED (L3) |
| II.c5 | $p=1,\ q_0=8,\ n=1,\ b_0=4,\ \lvert R\rvert=8$ | CLOSED (L3) |
| IIb-1 | $b_0=2,\ p=2$ | **CLOSED** (§4) |
| IIb-2 | $b_0=2$ | **CLOSED** (§4, derived count) |
| II.any-full | $[E(M):E(M)\cap D]=4$ | **CLOSED** (§3) |
| IIa.small | $p=1$ and ($q_0=4$ or $b_0=4$ or $B(D/F)$ has rank below two) | **CLOSED** (§5) |
| IIb-3.index4 | $q_0=4$ | **CLOSED** (§6) |
| IIa.large | $p=1$ | OPEN |
| IIb-3 | otherwise | OPEN |

For IIa.large one needs elementary $K,C$, $j=2$, $b_0\ge8$,
$8\le q_0\le2b_0$, the central plane in $D/F$ from §5,
$[K,M]\not\le U$, $n=1$ or $n\ge4$. For IIb-3 one needs
$b_0\ge4$, $p\ge2$, $8\le q_0\le2b_0$,
$p\le\min(2b_0,j q_0/4)$ (use $R\le T\cap C_0$, $[D:A]=j q_0/4$),
$n\ge p^2$, and $[K,M]\not\le U$ (otherwise $K^2\le Z(M)=U$).
Also $Z(M)=U,\ Z(N)=W,\ Z(G_v)=R$, $C_C(F)=I$, with the extra
equalities of §6 when $FA=D$.
Both require $[E(M):E(M)\cap D]\le2$ and the Case II structure in §4.
For each positive commutator iterate of the CD bottom, or the square
of the bottom, the value in $N$ is the same as in every $G_v$
($G_v=N\langle k_v\rangle$, $[C,k_v]=1$, $C\lhd P$). If nontrivial,
its equal-order image in $M$ must therefore be **different**. These
are necessary conditions only.

**Transfer.** Lemma E applies to *all* sibling leaves with `Safe`,
even if $b,s$ and the ranks differ. The final derived count of §4
works whenever adjoining the lift centralizes $N'$ and adds a disjoint
central triple line with nested, unequal right kernels. It does not
require $N$ to be characteristic in the overgroups. The particular
matrices use the small-bottom hypotheses. The point-fibre argument
requires the CD-top and no-exterior-representative assumptions; it
does not apply just from isomorphism of the three overgroups.

## 8. Mechanical checks

These are **local tests**, not searches establishing nonexistence.
The L5 scripts and their output are adjacent to this file.
The final runs completed with zero failed assertions. No witness is
assumed to exist at any tested order.

* Reran `L4b/leaf_O7_sigma.g`: 18, 90, 473 point transfers at orders
  16, 32, 64 and 18, 270, 1198 point-pair checks, all passed.
* `leaf_O7_screen.g`: the corrected fibre counts passed on 15 and
  227 eligible points of groups of orders 32 and 64 (98 different-value
  checks at 64). In Case-2 sections with $W\le D$ but without
  isomorphism assumptions, the full-projection inequality of Lemma E
  passed on 48, 812, 256 rows at orders 32, 64, 128, including
  16, 348, 160 with nonabelian $M$. The stronger one-line check with
  moving $W$ had **no** such small controls. The abelian-supplement
  screen had 1,600 central-action successes at order 64 and
  4, 252, 16 noncentral square-trivial-action rows at orders 32,
  64, 128 checking the norm, fourth powers and character equivalence.
  These loops use CPU caps, so counts need not be exhaustive.
* `leaf_O7_local.g`: the two intrinsic counts in Claim I were tested
  on 24 and 360 restriction rows in central ranks three and four
  (576 and 17,280 direction/commutator tests). There were 896
  $p=2$ norm rows, 64 compatible general small-bottom norm/interchange
  rows, and the three indicated binary matrices had ranks $1,1,2$
  with strict kernel nesting against the nonsingular matrix.
  Direct enumeration checked the derived-size factorization on
  **598** class-three index-two sections (36,544 elements) at
  orders 32 and 64 under the commutation and disjointness hypotheses.
  The quotient test used 0, 48, 704, 7,418 independent marked pairs
  in auxiliary groups of orders 4, 8, 16, 32 respectively, including
  explicit square-lift checks for the primitive $C_4\times C_2$
  obstruction. Of 3,906 jointly injective operator pairs from a
  plane to a three-space, 42 nonzero compatible mixed rows all gave
  the asserted single joint image line.
* `leaf_O7_index4.g`: at orders 32, 64, 128 the capped runs checked
  56, 371, 604 index-four fixed subgroups and 168, 345, 57
  same-action restrictions. The other-generator test had 148 rows
  at 128. The full-image alternative was tested on 36 elementary
  module controls. Since the capped prefixes had no noncentral
  intrinsic-rule rows, the separate `O7Example()` run constructed
  the action on $C_8\times C_2^2$ generated by inversion of the
  $C_8$ factor and fifth power coupled with a transvection. Its
  order-128 semidirect product and three central extensions passed
  the double-centralizer checks. These test the action step, not
  the assertion that the chosen abelian subgroup is a CD bottom.
