# O6, cycle 2: the odd-lift obstruction and iterated plane transport

**Partial proof, not a proof of `leaf_O6`.** All of $s\ge2$ closes:
the plane by exterior involutions, the line by involution transfer
and iteration of a commutator plane. On the line **both odd and
mixed close** even when $s=1$. At $s=1$ the plane and the both-even
line with $[D:H_D]\ge4$ remain. No order hypothesis is used.

## 1. Setup and common facts

Use the exact hypotheses of `Skeleton.lean`:
`(w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2) (indep : w.Independent)`.
In particular we have minimality, $MN=P$, $W\le D$, $H_M\not\le D$,
$r=d=1$. Here $D=M\cap N$, $M/D=V=C_2^2$, $N/D=C_4$ and
$P/D=V\times C_4$. Write

$$
 R=\Omega_1 Z(P),\quad U=\Omega_1 Z(M),\quad W=\Omega_1 Z(N),
 \quad S=\Omega_1 Z(D),\qquad s=\log_2[S:U].
$$

The $G_i$ are the three line preimages over $N$. A nontrivial subgroup
in $D$ transported by the kernel isomorphism and by all the overgroup
isomorphisms, and normal in $P$, gives a smaller witness on factoring
it out. In particular this holds for a common value of intrinsic rules
on the kernels and overgroups; the two rules need not be the same.
This is precisely the minimality argument in `descent`.

For the Chermak–Delgado (CD) maximum $m(X)$ of $|L||J|$ over commuting
subgroup pairs use $H_X,K_X$ for the greatest and least optimal
coordinates. Our abbreviations are

$$
 A=H_D,\quad E=K_D,\quad H=H_N,\quad B=K_N,\quad C=K_M,\quad
 I=B\cap C,\quad H_i=H_{G_i},\quad B_i=K_{G_i}.
$$

I use the basic CD calculus of `cosci/c4/test1/report.md` H2.1:
optimal partners are mutual full centralizers; joins and intersections of
optimal coordinates are optimal (the two new weights multiply to at
least the original product by the subgroup product formula). In
particular $K_X=Z(H_X)$, and if $X\le Y$ have equal maxima, optimal
pairs in $X$ remain optimal in $Y$ with the same partners. All the
displayed extrema are normal in $P$ by characteristicity within normal
subgroups.

Here are the common reductions, including where the maxima in the
Lean definitions matter.

* No $G_i$ has a central involution outside $N$: such an involution
  would give $G_i=N\times C_2$ and $G_i^2=N^2$ (subgroups generated
  by squares). The three $G_j^2$ contain $N^2$ and have equal orders,
  hence all equal $N^2$. The $G_j$ cover $P$, so $M^2\le N^2$, hence
  equality by isomorphism, impossible since the square of a generator
  modulo $D$ in $N$ is outside $M$. Thus $R\le W$ and
  $\Omega_1 Z(G_i)=C_W(G_i)$ have constant order. The rank conditions
  give $[W:R]=2$ and $C_W(G_i)=R$ on every line. Every exterior
  element moves $W$; since $W\le M$, also $U\le D$ and $[U:R]=2$,
  $U\cap W=R$. For $u\in U\setminus R$ and $tD$ generating $N/D$,
  $[u,t]\in R\setminus1$, since $P$ preserves $U$ and fixes $R$.
* Replacing both coordinates of a commuting pair in $G_i$ by their
  intersections with $N$ enlarged by $W$ gives a commuting pair in
  $N$. Each cost of two for an exterior coordinate forces a gain of
  at least two on the opposite side. Thus $m(G_i)=m(N)=m(M)$.
  Consequently the maximum $b=2$ is attained on all three lines by
  isomorphism: $[H_i:H]=[B:B_i]=2$. If $H_i\le N$, its optimal
  pair would lie in $N$, forcing $H_i\le H$. Thus $H_i\not\le N$,
  $H_i\cap N=H$ and $B=B_iW$ (the exterior elements move $w$).
* Use `cosci/c4/test1/report.md` H2.7, alternative 1: its hypotheses
  are exactly the line movement and exterior tops just proved and
  pairwise distinct $B_i$. Hence $m(P)=m(N)$. In particular
  $C_P(B)=H$, $C_P(C)=H_M$. We recall the action calculation.
  For $w\in W\setminus R$, $h_i\in H_i\setminus H$, the differences
  from the identity on $B$ are $z_i\lambda_i$, with
  $z_i=[w,h_i]\in R$, $\ker\lambda_i=B_i$ and $\lambda_i(w)=1$.
  The $z_i$ are the three nonzero elements of a plane $Z$ (the map
  $P/N\to R$ at $w$ is an injective homomorphism). The three binary
  characters are independent: none coincide and an odd relation is
  impossible at $w$. Therefore for $y=h_0h_1h_2\in N$,
  $[B,y]=Z$ by adding these three operators, whose products vanish.
  In particular $H<N$, and $H_M<M$ by isomorphism.
* Put $T_X=[K_X,X]$. Then
  $T_{G_i}=[B_i,N]=[B,N]=T_N$ since $h_i$ centralizes $B_i$ and
  $W$ centralizes $N$. Also $T_N\le\bigcap_i B_i$ by normality
  and index two in $B$. Thus $[T_{G_i},G_i]=[T_N,N]$.
  Since $T_N\ge Z$, **$T_M=T_N$ is impossible**, and likewise equality
  of the second commutator terms forces their triviality. Inclusion
  suffices in either comparison, by the kernel isomorphism.

Call $h_i$ **even** if its image in $P/M=C_4$ is 0 or 2, and **odd**
if it is 1 or 3. When $|H D/D|=2$ this is well defined on $H_i-H$;
an even representative can then be normalized into $M$ by multiplying
by an element of $H$. Neither a residue-2 lift nor a product of two
odd lifts has to be in $M$.

## 2. Two transfer arguments

**Top involutions.** If a line has odd exterior tops, meaning every
element of $H_i-H$ is odd, there are no involutions there. Since the
three tops are isomorphic and contain the same $H$, no $H_j-H$ has
an involution.

**Largest elementary subgroups.** Write $\mathcal L(X)$ for the family
of elementary abelian subgroups of *largest order* and $a(X)$ for that
order. Then

$$
a(G_i)=a(N)=a(M)
$$

by the same replacement with $W$ as above (now replace a single
subgroup by its intersection enlarged by $W$). Whenever $K_X$ is
elementary, every member $Q$ of $\mathcal L(X)$ lies in $H_X$ and
contains $K_X$. Indeed if $QH_X>H_X$, strict suboptimality above
$H_X$ gives

$$
[Q:Q\cap H_X]<[K_X:C_{K_X}(Q)]\le[K_X:Q\cap K_X],
$$

making $(Q\cap H_X)K_X$ larger. Inside $H_X$, adjoin $K_X$.
This is the localization argument of `cosci/c3/test1/report.md` H5.4.

In particular, if there are no exterior top involutions, and all
$\mathcal L(M)$ lie in $D$, then (assuming the $B_i$ elementary)
all five families agree. Indeed $\mathcal L(G_i)=\mathcal L(N)$ by
localization and the order equality, and
$\mathcal L(M)\subseteq\mathcal L(N)$ is equality by isomorphism.
The subgroup generated by this common family is nontrivial, contained
in $D$, and gives descent. This uses largest-order subgroups, **not**
arbitrary elementary CD members, which need not transfer.

## 3. Projections when $s\ge2$

These reductions recall H5.5 and H2.9 with the relevant details.
Replace a commuting pair in $M$ by intersection with $D$ and adjunction
of $S$. A line costs two and forces gain at least two on the other
side because it moves $W$. A full plane costs four and forces gain
at least four because $C_S(M)=U$. Thus all six maxima including
$m(D)$ coincide. In particular $B,C\le E$ and $A\le H,H_M$.
On the pair $(H_M,C)$ replacement gives $(H_M\cap D,CS)$, optimal
in $D$ since $S\le A$. Hence

$$
 H_M\cap D=A,\quad E=CS,\quad
 q=[H_M:A]=[H:A]=[E:C]=[E:B]\in\{2,4\}.
$$

Here $q>1$ uses movement. Since $E$ is abelian and $S$ elementary,
$E^2=C^2$; $B^2\le E^2$ with equality by orders, and $B_i^2=B^2$
by $B=B_iW$. Descent forces $E$ elementary.

If $H\le D$ its pair optimizes in $D$, impossible. If $HD=N$ then
$q=4$, $M=DH_M$, $C\cap S=U$, $B\cap S=W$, giving $E=BS=CS$
by the equal indices. Thus $T_M=[E,D]=T_N$, impossible.
Only the middle projection $[HD:D]=2$ remains.

## 4. The plane $s\ge2,\ q=4$ is closed

Here $M=DH_M$ and $C\cap S=U$, so $[S:U]=4$. Let $L=H\cap D$;
$[L:A]=2$. Since $(L,BS)$ commutes inside $D$, strict suboptimality
above $A$ gives $S\le B$. Hence $U\le I$ and

$$ B=IS,\qquad [B:I]=4. $$

At most one line is odd: for any odd lift the nonzero commutator of
$u\in U-R$ with it is $[u,t]$, but since $u\in B$ this must be
$z_i$, distinct on the three lines.

On **every even line**, normalize $h_i\in M$ and choose
$m_i\in H_M$ in the same direction modulo $D$. They act identically
on $S$, which $D$ centralizes. Thus $m_i$ has fixed index two on $S$
and centralizes $I$, hence fixed index two on $B=IS$. The commuting
pair $(H\langle m_i\rangle,C_B(m_i))$ reaches at least $m(G_i)$,
so $m_i\in H_i$. In particular $\lambda_i$ vanishes on $I$, and
**all** of $H_M\cap G_i$ is in $H_i$, since its kernel on $V$ is $A$.
Not all three lines can be even: three independent characters cannot
factor through $B/I$ of order four.

There is now one odd line, so §2 excludes all exterior top involutions.
Take $Q\in\mathcal L(M)$; $Q\le H_M$ by localization. If it maps onto
the plane, it has an involution in an even direction, hence in $H_i-H$,
impossible. If it maps onto a line, it belongs to $\mathcal L(G_i)$
by the common order, and again has an involution in $H_i-H$.
Thus all such $Q$ lie in $D$, giving the descent of §2. **Closed.**

## 5. The line, including $s=1$: no odd lift survives

In this section suppose directly $[H_MD:D]=2$, with direction 0.
The pair $(H_M,C)$ lies in $G_0$, so optimizes there; in particular
$H_M\le H_0$. Also $m(D)=m(M)$: replace this pair by intersection
with $D$ and adjunction of $W$. Each nontrivial projection costs
only two and moves $W$, forcing gain at least two on the other
side. As in §3 this gives $H_M\cap D=A$, $E=CW$,
$[H_M:A]=[H:A]=2$, $E$ elementary and $[HD:D]=2$.
The hyperplanes $B,C$ in $E$ differ since $W\le B$ but $H_M$ moves
$W$. Thus $B=IW$, $E=BC$, $H_0=H_M H$ and $B_0=I$ (the product
centralizes $I$ and reaches the maximum).

Take $h_0\in H_M-A$. If **either** other lift is odd, all involutions
in $H_i$ are in $H$ by §2. In particular those in $H_M\le H_0$ are
in $A=H_M\cap H$. By isomorphism $H_M\simeq H$, the involutions in
$H$ are exactly those in $A$ too. The subgroup generated by top
involutions is now common in all five groups and gives descent.
**This closes both-odd and mixed**, with no test on
$[I,D]\langle z_1\rangle$. In the mixed case that earlier test
would give only a sufficient condition for $T_M=T_N$; the converse
is not used.

## 6. Both-even line: reductions for every $s$

Normalize $h_1,h_2\in M$. Thus $y=h_0h_1h_2\in D$ and
$F=[I,D]\ge [I,y]=Z$ since $B=IW$. As $H_i/H$ has order two and
is normal in $P/H$, each $[h_i,P]$ and $h_i^2$ lies in $H\cap D=A$.
In particular with $Y=D/A$,

$$
 M/A=Y\times C_2^2,\qquad M/H_M\simeq Y\times C_2,\qquad
 N/H\simeq Y\times C_2 .
$$

We may choose an odd $t\in N$ with $t^2\in H$ and $[t,P]\le A$.
Indeed $DH/H\simeq Y$ has index two in $N/H$, and the latter has
twice as many central elements killed by 2 as $Y$. So there is such
a central involution outside $DH/H$ (inside, it would be central in
that subgroup). Lift it to $t$; $[t,N]\le H\cap D=A$, and use the
$h_i$ for the rest. Put $e=t^2$, so $H=A\langle e\rangle$.
In particular $P/A\simeq Y\times C_2^2\times C_4$.

We have $U\le I$ because $H$ centralizes $U$ (the action on $U$
factors through parity) and $U\le S\le E$. The characters
$\lambda_1,\lambda_2$ restrict independently to $I=\ker\lambda_0$.
On $I\cap S$ the action of $y$ is trivial, so both vanish there;
thus $I\cap S=U$ since $M=D\langle h_0,h_1\rangle$.
Consequently $B\cap S=UW$ and **$s\le2$**.

For any $k\in C-I$, $[k,e]\ne1$ by $C_E(H)=B$; also
$[k,h_i]\notin\langle z_i\rangle$ for $i=1,2$. Indeed otherwise
$h_i$ would have fixed index two on $C$ and adjoining it to $H_M$
would attain or exceed the maximum in $M$, contrary to its direction.
One useful test in the residual $s=1$ case is
$[k,M]\le T_N$: this is impossible, since
$[I,M]=F\le T_N$ would give $T_M\le T_N$ and descent.

### Maximizers and one step of transport

For **every** $s$ on this line, each $G_i$ has an exterior largest
elementary subgroup. Otherwise $\mathcal L(G_i)=\mathcal L(N)$ on
one line, hence all three by inclusion and the equal counts. Then
every $\mathcal L(M)$ member lies in $H_M\le G_0$ and hence belongs
to $\mathcal L(G_0)=\mathcal L(N)$, giving equality and descent.
For $i=1,2$ fix such a $Q_i$. It lies in $H_i$, with
$[H_i:A]=4$. The replacement $(Q_i\cap A)E$ is elementary abelian
in $D$; hence

$$
[E:Q_i\cap E]\le[Q_i:Q_i\cap A]\le4.
$$

If $Q_i$ meets $h_i A$, the fixed index of this lift on $E$ is
four (use $[k,h_i]\notin\langle z_i\rangle$ and $E=B\langle k\rangle$).
Thus both inequalities are equalities, the replacement belongs to
$\mathcal L(D)$ and $Q_i$ projects onto $H_i/A$. Otherwise $Q_i$
projects just onto the line $h_i e A$; in that case

$$
 [k,h_i]\in [k,e]\langle z_i\rangle .
$$

Indeed $[k,h_i]\in I$ by normality of $C$ and index two of $I$ in
$C$, and $e$ fixes $I$; the fixed index on $E$ of $h_i e$ must be
two by the replacement inequality.

Suppose at least one $Q_i$ projects onto $H_i/A$, and choose
$h_i\in Q_i\cap M$ exterior (without changing $h_i A$).
For every isomorphism $f:M\to N$ we claim

$$
 f(w)\in A-E,\qquad f^{-1}(k)\in A-E.
$$

Suppose $f(w)\in H-A$. Let $\mathcal T$ be the **set of cosets**
$dA$ in $Y$ admitting a representative $d\in D$ with $d^2=1$.
The map $dA\mapsto f(d)H$ is injective since $f^{-1}(H)=H_M$ and
$D\cap H_M=A$. Each chosen $f(d)$ commutes with $f(w)$; one of
$f(d),f(d)f(w)$ is in $D$ because both are killed by two and $f(w)$
has residue 2. Thus the injection lands in $\{dH:dA\in\mathcal T\}$,
a set of the same size since $H\cap D=A$.

But $h_i$ commutes with $B_i$. Take $b\in B_i-I$, which exists by
distinctness of the hyperplanes. Then $b\in wI$, so $f(b)\in H-A$
since $f(I)\le B$. Applying the same adjustment to $f(h_i)$ with
the involution $f(b)$ shows $f(h_i)H$ lies in that already exhausted
set. This would give $h_i\in DH_M$, impossible. Hence $f(w)\in A$;
it cannot lie in $E$, since then $f(E)=B\langle f(w)\rangle=E$ and
$f(A)=A$ by centralizers. This is impossible by the orders of the
square subgroups in $M/A$ and $N/A$: they are $|Y^2|$ and $2|Y^2|$,
respectively. Finally $k$ commutes with $f(w)$, so $f^{-1}(k)$
in $H_M$ centralizes $w$, giving membership in $A$. Membership in
$E$ would again give $f(E)=E$.

### The small case $s=1,\ |Y|=2$ is closed

Always $y\notin A$ because $[B,y]=Z$, so this is the smallest
possible $Y$. Write $a=[k,e]$, $c_i=[k,h_i]$ for $i=1,2$.
Here $a\in T_N$, since $[k,t]\in I$ and $a=[[k,t],t]$.
Also $[k,y]=c_1 c_2$: the actions of the $h_i$ commute on $E$
since their commutators lie in $A$. In particular
$[c_1,h_2]=[c_2,h_1]\in\langle z_1\rangle\cap\langle z_2\rangle=1$.
Now $[k,y]\notin Z$. Otherwise correct $k$ by an element of $I$
using $[I,y]=Z$ to centralize $y$, and hence $D=A\langle y\rangle$,
contrary to $S=UW\le B$. Thus $y$ acts with fixed index eight on $C$,
but four on $B$.

In particular **no involution lies in $yA$**: it would map by $f$
to an involution in $DH-H=yH$, which has fixed index four on $B$,
contrary to transport of its index eight on $C$.
At least one $Q_i$ projects onto $H_i/A$; otherwise both
$c_i\in a\langle z_i\rangle$, contradicting $c_1 c_2\notin Z$.
They cannot both do so: the two resulting involutions $h_1,h_2$
give distinct nonidentity elements of $M/H_M$ (their actions differ
on $I$) but both must map into the single coset $yH$.
Relabel so $Q_1$ projects fully, $h_1\in Q_1$, and
$c_2\in a\langle z_2\rangle\le T_N$. Then $c_1\notin T_N$, since
otherwise $T_M\le T_N$ by $C=I\langle k\rangle$ and
$M=A\langle h_0,h_1,h_2\rangle$. It follows that

$$
 [k,f(h_1)]\notin T_N
$$

since $f(h_1)\in yH$, $[k,H]=\langle a\rangle$, and
$[k,y]=c_1c_2\notin T_N$.

By the transport step $v=f^{-1}(k)\in A-E$. The subgroup
$Q_1\cap A$ must centralize $v$: if an element $b$ of this
intersection moves $v$, then $f(b)\in H-A$ because $A$ fixes
$k$. One of $f(h_1)$ and $f(h_1)f(b)$ would be an involution in
$yA$, impossible. Thus $v$ centralizes $(Q_1\cap A)E$, a largest
elementary abelian subgroup in $D$. Being itself an involution of
$D$, it belongs to that subgroup. Write $v=b a_0$ with
$b\in Q_1\cap A$, $a_0\in E$. Then $[v,h_1]=[a_0,h_1]\in T_M$
since $[E,h_1]=\langle c_1,z_1\rangle\le T_M$. Applying $f$
contradicts the display. Thus **$|Y|\ge4$ for $s=1$**.

## 7. Both-even line with $s=2$: central tensor and forced involutions

Now $S\not\le B$; since $B=IW$ and $E=CW$, take $k\in S\cap(C-I)$
by correcting with $w$ if necessary. Then $S=UW\langle k\rangle$.
Both $C/I$ and $E/B$ have order two, so $[k,P]\le I\cap S=U$.
Write

$$
 u_0=[k,t]\in U-R,\qquad z=[k,e]=[u_0,t]\in R-\{1\},
 \qquad c=[k,h_1]=[k,h_2].
$$

Indeed $e=t^2$ moves $k$, and $[k,y]=1$ gives the last equality
since $M$ fixes $U$. Also $c\in R$: the actions on $S$ commute,
and $h_1$ fixes $u_0$.

We have $T_M=F\langle c\rangle$ since $C=I\langle k\rangle$ and
$D$ fixes $k$. Since $F\le T_N\le\bigcap B_i$,
$[T_M,M]=[F,D]\le[T_N,N]$. By §1 both are trivial. Hence
$T_N\le W\cap I=R$ (use $T_N=[I,N]$), and $T_M\le R$.
The two groups have equal order but cannot coincide, so

$$
 c\notin T_N,\qquad T_N\cap T_M=F,\qquad
 [T_N:F]=[T_M:F]=2.
$$

In particular $M/H_M$ is elementary: its faithful action on $C$
has all differences mapping into the fixed elementary subgroup
$T_M$, so these automorphisms commute and square to the identity.
Thus $Y$ is elementary too.

### The two exterior directions must have commuting involution pairs

For $i=1,2$ **every** $x\in H_i-H$ has fixed index four on $E$.
On $B$ its image under subtraction is $\langle z_i\rangle$.
On $k$ the difference is $c$ or $cz$ according as $x\in h_i A$
or $h_i e A$; neither is in $T_N$, whereas $Z\le T_N$.

Thus both $Q_i$ in §6 surject onto $H_i/A$ and $Q_i\cap E=B_i$.
Also $(Q_i\cap H)B\in\mathcal L(N)$ by the order-preserving replacement
(lose two, gain two), and it contains an element of $H-A$.

In particular we can now choose $h_1,h_2$ to be **actual involutions
in $M$**, each commuting with an involution of $H-A$, by lifting
the two basis cosets inside the respective $Q_i$. These choices differ
from the previous normalized ones only by $A$. The existence of
$\mathcal L(N)$ members outside $A$ also forces such members in $M$:
otherwise every $\mathcal L(M)$ member is in $A$, hence in
$\mathcal L(N)$, forcing equality. Thus $h_0$ can also be taken to be
an involution in $H_M-A$.

### A second involution-coset transfer forces $z\in F$

Fix an isomorphism $f:M\to N$. The two involutions $h_1,h_2$ act on $C$ with images
$\langle c,z_1\rangle,\langle c,z_2\rangle$, respectively.
Their images in $M/H_M$ are independent: each is nonzero and their
actions differ. Their $f$-images lie in $DH$ because they are
involutions in $N$. Thus $|Y|\ge4$ and
$f(\langle c,Z\rangle)\le[B,DH]=F$. Hence $|F|\ge8$ and $|R|\ge32$
since $T_MT_N\le R$ has order $4|F|$.

Take $v=f^{-1}(k)\in A-E$ as in §6. Denote by $\mathcal D$
the set of cosets $dA$ of $Y$ admitting **both** a representative
$d$ killed by 2 and an elementary subgroup $Q\le A$ of order
$a(D)/4$ commuting with it. Here $a(D)=a(G_i)$ by the replacements
of the $Q_i$. For any nonidentity such coset, $[E:C_E(d)]\ge4$
by strict suboptimality above $A$ in $D$. Thus $QE$ is elementary
of order at least $a(D)$ and hence is a largest elementary subgroup
of $D$. The same statement holds if $d$ is replaced by one of the
two $h_i$, $i=1,2$, taking $Q=Q_i\cap A$ by the full projection.

Suppose $z\notin F$. For any of these representatives $d$ (including
the additional $h_i$) we show that $f(d)H$ lies in
$\{d'H:d'A\in\mathcal D\}$. We may skip the identity coset.

* If $f(Q)\not\le A$, multiply $f(d)$ if necessary by a commuting
  involution in $f(Q)-A$ to obtain an involution $d'\in D$ in the
  same coset modulo $H$. Use $(f(Q)\cap A)\langle k\rangle$ as
  the elementary subgroup: $k\in Z(D)$ and $k\notin f(Q)$ because
  it moves every element of $H-A$. This restores exactly the lost
  factor two.
* If $f(Q)\le A$, then $v$ centralizes $Q$ and $E$, so belongs to
  $QE$ by maximality. Hence $[v,d]\in[E,d]$. For $d\in D$ we have
  $[E,d]=[C,d]$, since $w$ centralizes $D$; for $d=h_i$ we have
  $[E,d]=[C,d]=\langle c,z_i\rangle$. Thus
  $[k,f(d)]\in[B,f(d)]\le F$, since $f(d)\in DH$ is even.
  But an involution in $DH-D$ moves $k$ by $z$. Therefore
  $f(d)\in D$, and $f(Q)$ works unchanged.

The cosets in $\mathcal D$ already exhaust the target by injectivity
as in §6. The extra $h_1$ gives a contradiction. Hence **$z\in F$**.
In fact the same proof shows that for each extra $h_i$ the enlarged
set must have a failure of the second adjustment, requiring
$z\in[B,f(d)]$ at that failure.

### Iterating the rank-two plane: contradiction in all dimensions

Write the elementary groups additively here. Regard $Y=D/A$ as a
hyperplane of $V_M=M/H_M$, and also identify it with $DH/H$ in
$V_N=N/H$ by inclusion. On $V_M$ write $\delta_v:C\to T_M$ for
commutation by a representative of $v$. The maps are linear in
both variables because $T_M$ is central of exponent two; likewise
on the $N$ side with $B,T_N$. On $Y$ these two systems agree up
to change of input: they are identical on $I$, and the remaining
generators $k$ of $C/I$ and $w$ of $B/I$ are fixed by $D$.

Let $L$ be the inverse image of $DH/H$ under the isomorphism
$V_M\to V_N$ induced by $f$. It gives a linear bijection
$\varphi:L\to Y$. The plane $J=\langle h_1H_M,h_2H_M\rangle$ lies
in $L$ but not in $Y$. Thus $Y_0=L\cap Y$ has codimension one in
$Y$, and $L=Y_0+\langle h_1H_M\rangle$. Set
$$
 F_0=\sum_{v\in Y_0}\operatorname{im}\delta_v .
$$
We have $Z\le F_0$ since $yH_M\in Y_0$. Therefore
$$
 f^{-1}(F)=\sum_{v\in L}\operatorname{im}\delta_v
          = F_0\oplus\langle c\rangle,\qquad [F:F_0]=2.
$$
Here $F=[B,DH]=[C,D]$ and $c\notin F$. Take $a=f^{-1}(u_0)\in C$
(recall $u_0\in U\le I\le B$).
Then $\delta_v(a)=0$ on $L$ and $\delta_v(a)=r_*=f^{-1}(z)\ne0$
off $L$: $DH$ fixes $u_0$, and every odd element moves it by $z$.
Because some $v\in Y$ is outside $L$, $r_*\in F$; because $z\in F$
by the second transfer, $r_*\in f^{-1}(F)$. Hence **$r_*\in F_0$**.

Call a plane in $V_M$ special if in some basis its maps have form
$$
 p\kappa+q\alpha,\qquad p\kappa+r\beta
$$
with $p,q,r$ independent outputs and $\kappa,\alpha,\beta$ independent
input functionals. The plane $J$ is special: use $c,z_1,z_2$, the
coordinate on $k$, and the restrictions of $\lambda_1,\lambda_2$
to $I$ extended by zero on $k$.

**Every special plane in $Y$ lies in $Y_0$.** Otherwise choose its
nonzero vector $v$ in $Y_0$ and a vector $v'$ outside $Y_0$. The
three maps are the two displayed and $q\alpha+r\beta$. As
$\delta_v(a)=0$ and $\delta_{v'}(a)=r_*\ne0$, inspection shows
$r_*\notin\operatorname{im}\delta_v$: for the three possible $v$
the nonzero value is respectively $r,q,p$. Thus the three-space
spanned by all outputs of this plane lies in $F_0$, being spanned
by $\operatorname{im}\delta_v$ and $r_*$. But $Y=Y_0+\langle v'\rangle$
and the outputs of $Y$ span $F$, contradicting $[F:F_0]=2$.

Finally $\varphi$ takes every special plane in $L$ to a special
plane in $Y$: first transport the commutators via $f:C\to B$,
then use the input isomorphism $C\to B$ fixing $I$ and taking
$k$ to $w$. In particular it injects the finite set of special
planes in $Y$ into itself, since they all lie in $Y_0$. The extra
plane $J\subset L$ outside $Y$ cannot also map into this exhausted
set. **This closes the both-even $s=2$ case.**

## 8. Refining the $s=1$ plane

Assume now $H_MD=M$ and $s=1$. The following split does not assume
the $b=1$ hypotheses of c4 H2.2; the local calculations from c4
H2.4–5 work as follows.

**Equal weight.** If $m(D)=m(P)$, then $C,B\le E$. Conversely if
either $C$ or $B$ lies in $D$, the optimal pair
$(H_M\cap H,CB)$ in $P$ is in $N$ or $M$, respectively, so its
first coordinate contains $B$ or $C$, putting both in $D$ and
giving equal weight. In this case $H_M\cap H=A$ by optimality in
$D$ and inclusion in the other direction, whence $E=CB$ and
$$
 q=[H_M:A]=[H:A]=[E:C]=[E:B]=[B:I]\ge4.
$$
The projection of $H$ has order 2 or 4, since $H\le D$ would put
its whole pair in $D$. For each line
$$
 [H_M\cap H_i:A]=[CB:CB_i]\in\{1,2\};
$$
this follows by comparing the optimal pairs with partners $CB_i$
and $CB$. Index two occurs exactly when $I\le B_i$, and is always
an even direction if $[HD:D]=2$.

Here is one further closed subcase: $q=4$, $C$ elementary, projection
$[HD:D]=2$, at least one odd direction and at least one $I\le B_i$.
Indeed $H_M\cap G_i$ then has order $2|A|$, so lies in $H_i$.
By the odd direction no $H_j-H$ has involutions. The argument of
§4 now applies verbatim: a plane maximizer in $M$ would meet this
one shared direction and a line maximizer would be a maximizer of
its own overgroup. All the necessary bottoms are elementary by
isomorphism and $B_j\le B$. This gives descent.

**Strict weight.** Both $C$ and $B$ escape $D$. If $C$ projects
onto just line $i$, the optimal pair $(H_M\cap H_i,CB_i)$ lies
in $G_i$; thus $B_i\le H_M$, giving $B=B_iW\le D$, impossible.
So $C$ projects onto the plane. For $X_i=M\cap G_i$, replacement
with $W$ gives $m(X_i)=m(D)$, $H_{X_i}\cap D=A$ and
$E=K_{X_i}W$ as in §5 (including the stationary case).
Intersecting both coordinates of $(H_M,C)$ with $X_i$ costs four,
so the strict weight ratio is two or four.

In fact the ratio is four. Put $J_i=H_M\cap X_i$ and $L_i=C\cap X_i$.
Their weight is at least $m(X_i)/2$. Combine with
$(H_{X_i},K_{X_i})$ by the CD product inequality; at least one
of the two output pairs is optimal, since two strict losses would
cost at least a factor four. Thus either $J_i\le H_{X_i}$ or
$L_i\le H_{X_i}$, and in either case $L_i\le H_{X_i}$.
In particular $C\cap D\le A$. The plane $C/(C\cap D)$ acts on $E$:
each direction fixes $K_{X_i}$ and moves $w$ by $z_i$, so its
difference is $z_i\mu_i$ for a binary character with kernel
$K_{X_i}$. Composing two actions gives the third; independence
of two $z_i$ forces all three characters equal. With their common
kernel $K_*$, the pair $(AC,K_*)$ in $M$ thus has weight $2m(D)$.
Equality with $m(M)$ is impossible since $K_*\le D$ cannot contain
$C$. Hence $m(M)=4m(D)$.

Lastly $BD/D$ has order two. Otherwise take $b\in B$ generating
$N/D$ modulo $D$. Since $b$ moves $u\in U-R$ and centralizes
$H$, neither $H\cap D$ nor $B\cap D$ contains $u$. Adjoin $u,b^2$
to each; these commute since $b^2$ fixes $u$ and $D$ centralizes
$u$. The resulting pair has weight $16|H\cap D||B\cap D|=m(N)$
but neither side contains $b$, impossible. This leaves $[HD:D]=2$
or 4 also in the strict case.

## 9. Exhaustive disposition

Split first on $[H_MD:D]$, which is 2 or 4, not on an assumed
projection of $H_N$.

* **Plane, $s=1$**: open in the equal-weight and fourfold-weight
  cases of §8, each with $[HD:D]\in\{2,4\}$, excluding the closed
  subcase there. The sufficient common nontrivial square test
  $C^2=B^2\ne1$ closes by §1 and $B_i^2=B^2$.
* **Plane, $s\ge2$**: closed (§§3–4).
* **Line**: $q=2$, $[HD:D]=2$; either odd lift closes (§5).
  With both lifts even, $s>2$ is impossible (§6).
  * **Both even, $s=1$**: open only for $[D:A]\ge4$, subject to §6.
  * **Both even, $s=2$**: closed (§7).

The statement of the Lean leaf is not refuted. The reductions do not
justify replacing its `sorry` with a proof.

## 10. GAP sanity checks

Run `lean\L3\leaf_O6_check.g` from `research\mo-163306` with GAP
4.16.1. These are local tests, not candidate witnesses or proof by
enumeration. In each group $E$ is elementary abelian and normal;
the script checks $[V:E]\le[E:C_E(V)]$ for all subgroups above $E$.
For a commuting pair, applying this to the preimages of both projections
modulo $E$ bounds its weight by $|E|^2$. In an optimal pair each
projection must be tight, and each tight preimage optimizes with its
fixed subgroup. This computes the tops in all sections containing $E$.

* The L2 review's mixed control, order 1,024, gave 27 quotient
  subgroups, even flags `(true,true,false)` and exterior top
  involution counts `(48,48,0)`. Here $F=1$ but $T_M=T_N=Z$,
  illustrating why the mixed converse should not be used.
* A both-even $s=1$ variant of order 32,768 gave 118 quotient subgroups,
  $[D:A]=2$, $|F|=4$, $|T_M|=|T_N|=16$, intersection of order 8,
  and exterior counts `(768,512,768)`. It checks the fixed indices
  eight versus four for $y$ on $C$ versus $B$, the unequal fixed
  indices of the two lifts times $e$ on $E$, and the obstruction
  $[k,g]\notin T_N$ throughout $g\in yH$.
* The both-even control of order 16,384 gave 118 quotient subgroups,
  $s=2$, $|F|=4$, $|T_M|=|T_N|=8$ with intersection $F$, and
  exterior counts `(384,256,256)`. It checks the commuting
  elementary lifts of both directions and all six ordered choices
  of the two distinct directions in the special-plane calculation:
  the second map on the first kernel has image a complementary line.
  It fails the overgroup isomorphisms and has $z\notin F$.
* The L2 plane control `yes_leaf_O6/cand_12.g` of order 8,192
  gave $s=2$, $q=4$, flags `(false,true,true)`, counts `(0,0,192)`.
  The script checks $S\le B=IS$ and $H_M\cap G_i\le H_i$ on both
  even lines. All assertions passed.
