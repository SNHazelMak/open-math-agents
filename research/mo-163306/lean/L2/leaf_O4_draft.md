# L2, `leaf_O4`: CD joins, kernel actions and triple ranks

**Partial result, not a proof of O4.** Write $H=H_M$, $J=H_N$, $B=K_M$,
$C=K_N$ for the CD tops and bottoms. Put $e=[M:H]=[N:J]$,
$a=[H\cap D:H\cap J]$ and $j=[J:J\cap D]$. In the equal-weight
case $m(P)=m(D)$ I exclude **$e\le2$** and **$a=2,j=4$ for every
$e$** by a power argument and comparing joins of abelian CD members.
In the strict-weight branch $m(P)=4m(D)$:

* **$e\ge8$**. For $e=4$, the even-projection case dies by a central
  layer comparison. In the full-projection case a forced rank-two pencil
  gives different scalar triple-commutator rank counts on the overgroups.
* If $j=4$, then $a\ge4$.
* For every $e$, $j=4$ and $D=(H\cap D)(J\cap D)$ require
  $[B\cap J:B\cap C]\ge4$.

The last section lists the residual branches. The equal-weight case is
not conflated with the strict case.

## Setup and local CD facts

I use the exact hypotheses of `Skeleton.lean`, lines 867–869: a minimum
witness with $MN=P$, $W\le D$, plane projection of $H$, and $r=d=b=s=1$.
In particular, `b` is a maximum of **relative indices**, not a logarithm.
Use F3, F7–F11 of `CASETREE.md` (in particular $Z(M)\le D$ and
$C_P(N)=Z(N)$). Here $U=\Omega_1 Z(M)$, $W=\Omega_1 Z(N)$,
$R=\Omega_1 Z(P)=U\cap W$. Choose $u\in U-R$ and $w\in W-R$. Then
$\Omega_1 Z(D)=UW$. For $tD$ generating $N/D$, put $z=[u,t]\ne1$.
This is in $R$ because $U/R$ has order two. Likewise on $V=M/D$,
$v\mapsto z_v=[w,m_v]$ is an injection into $R$: on each line the
fixed space in $W$ is $R$ since these spaces are the elementary centres
of the isomorphic overgroups, and the maximum log index is one.
Write $Z=\langle z_v:v\in V\rangle$; thus $|Z|=4$.
Commutator conventions are $[x,y]=x^{-1}x^y$ and $x^y=y^{-1}xy$.

Replacement from $G_v$ to $N$ by intersecting a commuting pair with
$N$ and adjoining $W$ costs at most two on each escaping side and
gains at least two on the opposite side. Thus $m(G_v)=m(N)$, so
$J\le H_{G_v}$. Now the maximum index one gives $H_{G_v}=J$, hence
$K_{G_v}=C$. By `cosci/c4/test1/report.md` H2.1–2,
$m(P)=m(M)=m(N)=m(G_v)$ and all optima in $M,N$ optimize in $P$.
Recall the simple reason for the ambient estimate: in a line an optimum
is inside $N$; a commuting pair with one exterior side therefore costs
a factor at least two, and one with both exterior sides costs at least
four by the join/meet inequality with $(J,C)$. Intersecting with a line
then gives the ambient bound (for two distinct line projections apply
the join/meet inequality with $(J,C)$ in $P$ itself).

In particular,

$$
C_P(B)=H,\qquad C_P(C)=J.
$$

We use that an element outside $H$ in $M$ fixes a subgroup of index
**at least four** on $B$: adjoining it to $H$ and pairing with its fixed
subgroup would otherwise give an optimum strictly above $H$, or more
than the maximum. Likewise for $J,C$ inside any $G_v$. These facts do
not assert that $B,C$ are elementary.

Write

$$
F=H\cap D,\quad L=J\cap D,\quad X=H\cap J=F\cap L,\quad
I=B\cap C,\quad T=B\cap D,\quad C_0=C\cap D .
$$

These subgroups and $H,J,B,C$ are normal in $P$. Combining the two
optimal pairs in $P$ yields the optimal pairs $(X,BC)$ and $(HJ,I)$.
Consequently, with $q=[H:X]$,

$$
q=[J:X]=[B:I]=[C:I],\qquad
q=4a,\quad [L:X]=4a/j,\quad
e=[D:F],\quad [D:FL]=ej/(4a).
\tag{1}
$$

Here and below $e,a,j$ are also usable as raw indices outside the
strict case. In particular $|P|=16ea|X|$. We use minimum descent in
the following form: if a nontrivial isomorphism-invariant subgroup of
$H$ equals the corresponding one of $J$, then it is intrinsic in the
kernels via the CD tops, and in all three overgroups via their common
top $J$. Quotienting gives a smaller witness. The same works for
different intrinsic rules on the kernels and the overgroups.

## Equal weight: a fixed-subgroup restriction

If $m(D)=m(P)$, both $B,C$ lie in $K_D$, and $(X,BC)$ is optimal in
$D$. Thus $X=H_D$, $BC=K_D$. Also $j>1$, since otherwise $(J,C)$
optimizes in $D$ and $J\le X$. When $q=4$, the upper interval
$[X,H]$ is a cover (a proper intermediate optimum would have line
projection); the equal-length and index-four cover lemmas in c4 H2.3
then give $j=2$.

For $a>1$ one has

$$
C_C(F)=IW,\qquad
C_B(L)=\begin{cases}I&j=2,\\ IU&j=4.\end{cases}
\tag{2}
$$

Indeed $F>X$ gives $|F||C_{BC}(F)|<|X||BC|$ by greatestness in
$D$. Since $B$ centralizes $F$, this says $[C_C(F):I]<4$; the
subgroup contains $IW$ of index two over $I$ since $w$ moves $H$.
Likewise $L>X$ gives $[C_B(L):I]<j$; for $j=4$ it contains $IU$
of index two over $I$ because $J$ contains an odd lift and moves $u$.
For $j=2$ the same proof works also at $q=4$. There is no assertion
that $[H:H_D]=4$ in all equal-weight cases.

**In particular, for $a>1$ both kernel centres are elementary.**
Put $Z_0=Z(P)$. Since $C_P(N)=Z(N)\le C\le D$, we have
$Z_0\le I$. By (2), $Z(N)\le IW$. But $Z(N)\cap I=Z_0$ since
$I$ centralizes $H$ and $P=NH$. Thus $Z(N)=Z_0W$ and
$[Z(N):Z_0]=2$. Equal centre orders imply $Z(M)=Z_0U$.
Consequently $Z(G_v)=Z_0$ by the action on $w$. The squares of
all five centres equal $Z_0^2$, so descent gives $Z_0^2=1$.
Thus $Z(M)=U$, $Z(N)=W$, $Z(P)=R$.

For $a=1$, $j=2$, (2) still gives $Z(M)\le I$. Now
$[Z(N):Z_0]\le [C:I]=4$ by the same intersection argument. Thus
either the same elementary-centres conclusion holds (index two),
or $C=I Z(N)$ (index four). If $D>L$ then $Z(M)<I$: otherwise
every element of $D$ would centralize $IW$, of index two in $C$,
whereas those outside $L$ must have fixed index at least four.

### No equal-weight case with $q=4$ and $D=L$

Here $F=X$, $j=2$, $[D:X]=2$, $e=2$, $N/J$ has order two.
Write $D=X\langle \ell\rangle$. By (2), $Z(M)=I$: indeed
$Z(M)\le B$, $H$ centralizes $B$, and $M=HL$. Put
$Z_0=Z(P)$ and $Z_1=Z(N)$. We shall show $C=I Z_1$, so in
particular $Z_1\le D$, $Z_0=I\cap Z_1$.

Here are details of the initial operator reduction, also studied in
`leaf_O4_yes.md`. By the index-four cover lemma of c4 H2.3, $J/X$
and $B/I\simeq BC/C$ are elementary planes. The two directions
$t^2X,\ell X$ form a basis of $J/X$. On $B$, each of
$t^2-1,\ell-1,t^2\ell-1$ induces an injection $B/I\to U$:
the fixed kernel is $I$, the image on $BC$ lies in $C$ by the
cover lemma and is elementary, and $B$ is normal. These operators
commute with $t$ because $\ell X$ is central in $N/X$ and $X$ fixes
$B$. Their third is the sum of the first two since both kill $I$.
Put $\theta=t-1$ on $B$. If $\theta$ were nonzero modulo $I$, the
first two injections would send a nonzero $\theta b+I$ to the same
nonzero vector of $\theta U=\langle z\rangle$, impossible. Thus
$\theta B\le I$, and both images are fixed by $t$ and belong to $R$.
In particular $[B,M]\le R$.

Now $(t^2-1)B=\theta((t+1)B)\le\theta I$ since $2B\le I$.
But $|\theta I|=[I:I\cap Z_1]\le[C:Z_1]=4$ by $|Z_1|=|I|$,
since $D$ fixes $I$. Therefore $\theta I$ is a plane,
$C=I Z_1$, and $[C,N]=\theta I$. We have $Z_1\le C\le D$, so
$Z_0\le M$ and indeed $Z_0=I\cap Z_1$. Both $I/Z_0$ and
$Z_1/Z_0$ have order four and are elementary: the former by
$\theta I$ elementary, the latter by $C/I$ elementary.
Also $Z(G_v)=Z_0$ for all $v$: the fixed subgroup of a lift in $H$
on $C$ is $I$ by the other index-four cover, and $Z(G_v)\le Z_1$.

The rest is a square and exponent obstruction. Use additive notation
on the abelian $BC$. We have $I\cap W=R$, $\Omega_1(I)=U$,
$\Omega_1(Z_1)=W$, and $U Z_0,I$ have relative index two, as do
$W Z_0,Z_1$. Hence

$$
[2I:2Z_0]=[2Z_1:2Z_0]\le2,\qquad 2C=2I+2Z_1\le Z_0 .
$$

Also $\theta(2B)\ne0$: otherwise $\theta B\le U$, whence
$(t^2-1)B=\theta^2B\le\langle z\rangle$, impossible. Thus
$2B\not\le Z_0$. In particular $[2B:2I]=[2C:2Z_1]>1$ by kernel
isomorphism; these indices must equal two. It follows that

$$
 2I\cap2Z_1=2Z_0,\qquad 2B\cap Z_0=2I.
\tag{E}
$$

Let $\exp I=2^h$; $h\ge2$ since $[I:UZ_0]=2$. If
$2^{h-1}I=2^{h-1}Z_0$, equal orders and inclusion give the same
equality for $Z_1$, a nonzero descent by top powers of the five
centres. Thus **every element of $I$ outside $UZ_0$ has order
$2^h$**: any such element together with $UZ_0$ generates $I$, and
its $2^{h-1}$-multiple must be outside $2^{h-1}Z_0$.
But $\exp B=\exp C=\exp I$, using $C=I Z_1$ and $I\simeq Z_1$.
Consequently $2B\le UZ_0$, and $\theta(2B)=\langle z\rangle$.
Moreover $z\notin 2Z_0$: otherwise $2\theta B\le2Z_0$ would imply
$\theta B\le UZ_0$ and hence $(t^2-1)B\le\langle z\rangle$.

So $z\in 2I\cap[C,N]$ since $\theta B\le I$ and $z\in\theta I$.
On the other hand $2B\cap[B,M]\le2I$ by (E) and $[B,M]\le R$.
Transport by the kernel isomorphism gives $2C\cap[C,N]\le2Z_1$.
This puts $z$ in $2I\cap2Z_1=2Z_0$, the contradiction.

### Join of abelian optima: forcing a large even CD step

Here is a general equal-weight obstruction. For any group $Y$ write
$A_Y$ for the **join of all abelian CD members**, not necessarily
abelian itself. It is a characteristic CD member containing $K_Y$.
We have $A_D\le A_M,A_N$ and $A_N=A_{G_v}$ by equality of the
optimal families on the cyclic side. For any abelian CD member $Q$
of either kernel, $Q\cap X\le A_D$: indeed $Q\cap X$ is an abelian
optimum in that kernel, and adjoining $E=K_D$ preserves both
abelianness (as $E$ centralizes $X$) and optimality. The result is
in the common interval $[E,X]=\mathcal C(D)$.

The two intervals $[A_D,A_M]$ and $[A_D,A_N]$ have the same length
and the same subgroup index. The index assertion is immediate by
isomorphism. For lengths subtract the lengths below $A_D$ from the
equal lengths below $A_M,A_N$: the intervals $[B,E]$ and $[C,E]$
have equal lengths by duality and H2.3, and $[E,A_D]$ is common.
All lengths here are in the respective CD lattices.

For each abelian optimum $Q$ of $N$, suppose $[X,XQ]$ has a
saturated CD chain all of whose steps have subgroup index two.
Then the whole interval $[A_D,A_N]$ has such a chain. Indeed build
the join from $A_D$ by adjoining these $Q$ one by one. At a stage
$V$ the interval $[V,VQ]$ is isomorphic to $[V\cap Q,Q]$ by the
modular law, with indices preserved by the product formula. The
latter is a terminal subinterval of $[X\cap Q,Q]\simeq[X,XQ]$
since $X\cap Q\le A_D$. Every saturated chain in $[X,XQ]$ has
only index-two steps by gradedness and the total index, so the
same holds in the subinterval. Concatenating proves the assertion.

This is impossible in a minimum witness. Otherwise equality of
length and index would force only index-two steps also in
$[A_D,A_M]$. If an abelian $M$ optimum $Q$ lies outside $X$, then
$A_D\cap Q=X\cap Q$ and $[A_D,A_DQ]\simeq[X,XQ]$. But the first
step out of $X$ in $M$ has index at least four: it cannot be inside
$D$ by the interval lemma and cannot have line projection by H2.1.
Thus all such $Q$ lie inside $X$, whence $A_M=A_D=A_N$, forbidden
by descent ($A_D\ge E\ne1$).

Consequently **there is an abelian CD member $Q$ of $N$, entirely
even, for which $[X,XQ]$ has a cover of index at least four.**
Indeed the preceding criterion gives such a $Q$ without the parity
condition. If $Q$ contains an odd element then its dual $Q^*=C_N(Q)$
does too, since $Q$ is abelian. Hence $u\notin Q^*$, and $C_Q(u)$
has index two in $Q$, precisely its even part. The commuting pair
$(\langle Q^*,u\rangle,C_Q(u))$ must optimize (first factor up by
at least two, second down by two). Replace $Q$ by $C_Q(u)$; this
removes only the last index-two step from a chain through $XC_Q(u)$,
so the required large step remains. No normality of $Q$ is needed.

### No equal weight with $a=2,j=4$, regardless of $e$

Here $J/X$ has order eight with normal subgroup $L/X$ of order two
and cyclic quotient, so is abelian. Let $J_2$ denote the even part
of $J$. Since $[J_2:X]=4$, the large even step just proved means
$J_2$ itself is optimal and covers $X$. Apply the index-four cover
argument of H2.3 to this section: $C_N(X)=E$ is abelian and the
dual $C_E(J_2)$ has index four in $E$. Any nonidentity direction
in $J_2/X$ fixes precisely $C_E(J_2)$ on $E$ (a larger fixed group
gives an intermediate optimum or overweight). Thus the same proof
gives elementary planes $J_2/X$ and $E/C_E(J_2)$ and injective
difference maps on the latter into $C_E(J_2)$.

Choose $t\in J$ odd and $\ell\in L-X$. Then $t^2X,\ell X$ are a
basis of $J_2/X$. Since $C$ centralizes $J$ and $E=BC$, the
fixed subgroup on $B$ has index four, hence equals $IU$ (both
$I$ and $U$ are fixed by $J_2$, and $[B:I]=8$, $[IU:I]=2$).
In additive notation $t^2-1$ and $\ell-1$ therefore induce
injections $B/IU\to IU$, as does their sum, the difference for
$t^2\ell$. These maps commute with $t$ since $J/X$ is abelian.
If $t$ acts trivially modulo $IU$, then $(t^2-1)B=(t-1)(t+1)B$
lies in $(t-1)IU=\langle z\rangle$, impossible. Otherwise choose
$b$ with $(t-1)b\notin IU$; both maps send this vector to $z$ by
commutation with $t$, contradicting injectivity of their sum.

This completes the exclusion of $e\le2$: (1) and $j=2$ when $q=4$
leave just the last case or $q=4,D=L$ already excluded above.

## Strict weight: basic consequences

By c4 H2.4–5, the other possibility is $m(P)=4m(D)$, with
$BD=M$, $[C:C_0]=2$, $j\in\{2,4\}$. Only these conclusions of the
strict interval calculation are needed. In particular

$$
H=FB,\quad [B:T]=4,\quad [T:I]=a,\quad
[B,P]\le T,\quad B\text{ abelian},\qquad
C_P(w)=N .
$$

Here $C_P(w)=N$ follows from the injective map defining $Z$.
The action of $w$ on $B$ has kernel $T$ and image under subtraction
of the identity $Z$. Hence $w\notin H$, $e\ge2$.
For $j=2$, $U\le I$ since $t^2$ fixes $U$ and $J$ is even. For $j=4$,
$u\in T\cap J$ but $u\notin I$: $C$ is even and centralizes $u$, so
$u\in C_P(C)=J$, whereas $J$ moves $u$.

**Central-layer comparison.** Since $B$ is central in $H=FB$,
$\gamma_3(H)=\gamma_3(F)$. If $e=2$ then $D=FW$ and
$M=H\langle w\rangle$. The subgroup $[w,M]=Z$ is central in $M$.
Consequently

$$
\gamma_3(H)=\gamma_3(D)=\gamma_3(M)
\ \le\ \gamma_3(N).
$$

The first and last have equal orders by the kernel isomorphism.
Applying the same isomorphism to $H\le M$ now gives
$\gamma_3(J)=\gamma_3(N)$. This is common descent by the tops if
nontrivial. If trivial, the kernels have class at most two, excluded by
`cosci/c1/test1/report.md`, H4.4. Hence $e\ge4$.

Fix any kernel isomorphism $\varphi:M\to N$. Write $w_*=\varphi(w)$.
Then $w_*$ is an involution outside $J$ with
$[w_*,N]=\varphi(Z)\le W$ and $C_C(w_*)=\varphi(T)$.

**The case $D=FL$ at any remaining index.** Here $M=HL$,
$I\le Z(M)$, and $e=4a/j$. The pair $(M,Z(M))$ is strictly
suboptimal because $e>1$. Thus
$[Z(M):I]<[B:I]/e=j$. Moreover
$m(D)=j|D||I|$, and $IUW\le Z(D)$ has order $j|I|$:
when $j=2$ it is $IW$, when $j=4$ both $u,w$ contribute
independent directions modulo $I$ (the former belongs to $B$,
the latter does not). Thus $Z(D)=IUW$ and $D$ is its own CD top.

For $j=4$, $P=HJ$, so $I$ is central in $P$. The preceding strict
bound and its counterpart for $N$ force $Z(M)=IU$, $Z(N)=IW$.
For $j=2$ the bound gives $Z(M)=I$. In this case $C_C(D)=IW$:
it contains $IW$, and its intersection with $D$ is $IW=Z(D)$.
If larger, its projection has order two and the commuting pair
$(D C_C(D),C_C(D))$ in $N$ has weight $2|D|\cdot4|I|=m(N)$.
This would give $D\le J$, impossible since $[D:L]=e/2\ge2$.
Hence $Z(N)\le IW$, so $Z(N)=Z(P)W$ by intersecting with $I=Z(M)$.
In both cases the overgroup centres are $Z(P)$, and the two
isomorphic kernel centres have squares equal to $Z(P)^2$ by
inclusion and order. Descent implies

$$
 Z(M)=U,\qquad Z(N)=W,\qquad Z(D)=UW,\qquad
 I=\begin{cases}U& j=2,\\ R& j=4.\end{cases}
$$

## Excluding $e=4,\ j=2$

Put $E=DC$, the even subgroup of $N$. Since $w_*$ is an involution,
$w_*\in E$. We have $[E:J]=2$, so $E=J\langle w_*\rangle$.
As $[w_*,N]$ is central in $N$, $\gamma_3(E)=\gamma_3(J)$.
Indeed $E'=J'[J,w_*]$, the second factor is central and $w_*$
centralizes $J'$ by the homomorphism $x\mapsto [x,w_*]$ on $J$.
Thus

$$
\gamma_3(H)=\gamma_3(F)\le\gamma_3(D)\le
\gamma_3(E)=\gamma_3(J).
$$

The ends have equal order. Descent by the tops gives
**$\gamma_3(D)=1$**. In particular $[B,D]$ cannot be central in
$M$, since $M=BD$ would then have class at most two. By (1),
$a\in\{1,2\}$.

### $a=1$

Here $T=I$, $F=X$, $L=FW$, $C_0=TW$ (orders and inclusion).
The group $Q=M/H\simeq N/J$ has order four.

If $Q$ is elementary, choose $d\in D\setminus L$ of least order
there. Since $D/F\simeq Q$ and $L/F$ is generated by $wF$, the
element $t_*=\varphi(d)$ is outside $E=J\langle w_*\rangle$.
It has order at least four, centralizes $w_*$, and $t_*^2\in J$.
If $w_*\in D$, take $d_1=w_*$; otherwise take $d_1=w_*t_*^2$.
In either case $d_1\in D\setminus L$ (both nontrivial even cosets
cancel in the second case) and its order is at most $|t_*|/2$,
where $|t_*|$ denotes element order. This is impossible.

Suppose $Q$ cyclic. Choose $d\in D\setminus L$; $dJ=w_*J$.
So $[C,d]=\varphi(Z)$ is an elementary plane in $W$. Write
$C=C_0\langle c\rangle$. Since $I=T\le C$, $[T,d]\le R$, and
$[C,d]$ is generated by $[T,d]$ and $[c,d]$. In fact $[c,d]\in R$.
Otherwise $[T,d]$ has order two. But for every $b\in B$ conjugation
by $d$ and $b$ commutes on $C$ since $[b,d]\in T\le C$, whence

$$
[[c,b],d]=[[c,d],b].
$$

The left belongs to $[T,d]$, while the right ranges over the plane
$Z$, a contradiction. Thus $[B,C]$ centralizes $d$ by the same
identity, so $[B,C]\le Z(M)$ since $D=FW\langle d\rangle$ and $F$ fixes $B$.

Take any odd $t\in N$. Conjugation by $d$ and $t$ also commutes on
$C$, since $N/J$ is abelian. As $[C,d]\le W$, this gives
$[T,t]\le C_T(d)\le Z(M)$. Also $T^2\le C_T(d)$ since $[T,d]$
is elementary. From $[B,t]\le T$ it follows that $[B,t^2]\le Z(M)$.
Now $t^2 J=dJ$ because $N/J$ is cyclic of order four, and $J=LC$
with $L=TW F$. Each of $L$ and $C$ acts on $B$ by differences in
$Z(M)$. Equivalently write $t^2=d\ell c'$ with $\ell\in L$,
$c'\in C$; the actions of $L,C$ on $B$ are trivial modulo $Z(M)$,
which is normal in $P$. Thus $[B,d]\le Z(M)$, the contradiction
noted above.

### $a=2$

Now $D=FL$ and $M=HL$. By the general calculation above $I=U$
and $C_C(D)=IW$. Because $DJ=E=J\langle w_*\rangle$,
$C_C(D)=C_C(w_*)=\varphi(T)$. Hence **$T$ is elementary**.

Let $\ell$ lift the generator of $L/XW$ (order two). The actions on
$B$ of $L$ are generated by $w,\ell$, as $X$ centralizes $B$.
We have $[B,\ell]\le T$ and $[T,\ell]$ of order at most two because
$[T:I]=2$ and $I\le Z(M)$. In additive notation on $B$,
$(\ell^2-1)B=(\ell-1)^2B$ since $T$ is elementary. Its size is at
most two, so $\ell^2\in X$: the other coset $wX$ acts with rank two.
It follows that $[B,\ell,\ell]=1$; $w$ fixes $T$, and $[B,w]=Z$
is central. Therefore $[B,D]$ is central in $M$, again impossible.

## Mixed projection $j=4$

Here choose $t\in J$ with $tD$ generating $N/D$. Then $T_0=B\cap J$
contains $IU>I$. Also $L\ge XW>X$. In particular $a\ge2$.

**Excluding $a=2$ for all $e$.** We have $L=XW$,
$T_0=T=IU$. Write $t^2=c x$ where $c\in C-C_0$ and $x\in X$,
absorbing a possible $w$ into $c$. Since $T=IU$ centralizes $C$ and
$[B:T]=4$, the group $C_C(B)$ has index four in $C$: indeed the
optimal pair $(B\cap J,HC)$ gives
$[C:C\cap H]=[B:B\cap J]=4$. Also $w\notin H$, so
$C=(C\cap H)\langle c,w\rangle$ (the intersection is inside $D$).
On $B$, therefore, the map $b\mapsto [b,c]$ has image of order
four. To see injectivity on $B/T$, choose any $b\notin T$. If
$[b,c]=1$, the subgroup $C_C(b)$ would have index at most two in
$C$, forbidden in the corresponding $G_v$. Here $C/(C\cap H)$
has order four and the nonzero coset of $c$ generates at least two.
On the other hand $[B,t]\le B\cap J=T$ and $B^2\le T$, whence

$$
(t^2-1)B\le (t-1)(2B)+(t-1)^2 B\le [T,t]=\langle z\rangle .
$$

This contradicts the action of $c$ because $x$ fixes $B$.

**If $D=FL$ then $T_0>IU$.** Otherwise $P=HJ$ and
$[B,P]\le T_0=IU$. Here $I$ is central in $P$, and $[U,P]=\langle z\rangle$.
Modulo $\langle z\rangle$ the image of $[B,P]$ is central, so
$[B,P']\le\langle z\rangle$ (for each $b$ the commutator with $b$
is then a homomorphism). Since $P'\le D\le M$, the fixed-index
bound outside $H$ forces $P'\le H$. Thus all actions on $B$ commute.
For $\ell\in L$, $[B,\ell,t]=[B,t,\ell]=1$ because $\ell$ fixes
$IU$. Therefore $[B,L]\le I$. The homomorphism
$B\to\langle z\rangle$, $b\mapsto[b,t,t]$, has kernel of index at
most two; this kernel cannot lie in $T$. A lift in its kernel belongs
to $Z_2(P)$, since $P$ is generated by $H,L,t$ and all its
commutators with these generators are in $I$. This contradicts
`cosci/c3/test3/report.md` H8.3, $Z_2(P)\le N$.

### The remaining index-four case $e=4$

Here $a=4$ by (1) and the preceding exclusion of $a=2$, hence
$D=FL$, $P=HJ$ and $I=R$ by the general calculation above. Since
$[T:I]=4$, the last exclusion gives $T_0=T$.

Choose $\ell\in L-XW$, so $L=XW\langle\ell\rangle$.
Since $X$ is normal and $w$ is central in $N$, $[t,\ell]\in XW$.
Thus for each $b$ lifting $v\ne0$ the discrepancy between the actions
of $t\ell$ and $\ell t$ on $b$ belongs to $\langle z_v\rangle$,
and either equals $z_v$ for every $v$ or is trivial for every $v$.

Use additive notation on the abelian $B$ and put $\alpha=t-1$,
$\beta=\ell-1$. Let $\sigma\in\{0,1\}$ be the discrepancy bit just
defined; thus $(\alpha\beta-\beta\alpha)b=\sigma z_v$.
Choose $p\in T-U$ and set $\delta=\alpha p$, $y=\beta p$.
These belong to $U$ since $[T:U]=2$; $y\ne0$ since otherwise $T$
would centralize $M=HL$, contrary to $Z(M)=U$. As $w$ fixes $T$,
the two actions commute on $T$, giving $\alpha y=\beta\delta=0$,
so $y\in R$. Also $2p\in U$ and $\alpha(2p)=2\delta=0$, whence
$2T\le R$. Define characters $\rho,\mu,\nu$ on $V=B/T$ by taking
the coefficients of $p$ modulo $U$ in $2b,\beta b,\alpha b$
respectively. These are well defined by the preceding inclusions.

Since $\ell^2\in XW$, its difference has image of order one or four.
But $(2\beta+\beta^2)b=(\rho(v)+\mu(v))y$, so $\rho=\mu$ and
$\ell^2\in X$. Write
$t^2=c\ell^\eta x$, with $c\in C-C_0$, $\eta\in\{0,1\}$ and
$x\in X$, absorbing $w$ into $c$. As in the $a=2$ argument,
$[C:C\cap H]=[B:T_0]=4$. Hence $v\mapsto Y_v=[b,c]$ and
$v\mapsto Y_v+z_v=[b,cw]$ are both injections into $R$:
$T\le J$ centralizes $C$, and the cross-commutators belong to $I$.
Since $c$ fixes $T$, this gives

$$
\begin{aligned}
 (2\alpha+\alpha^2)b &=Y_v+\eta\beta b
             \equiv(\mu(v)+\nu(v))\delta\pmod{\langle z\rangle},\\
 \alpha\delta&=\eta y, \qquad \eta\mu=0,\\
 \sigma z_v&\equiv \mu(v)\delta+\nu(v)y\pmod{\langle z\rangle}.
\end{aligned}
\tag{3}
$$

For example $2\alpha b=\alpha(2b)\equiv\rho(v)\delta$ modulo $z$.
The second line follows by applying the square to $p$, and reducing the
first equation modulo $U$. The last line uses $\beta(U)=0$ and
$\alpha(U)=\langle z\rangle$.

**In fact $\eta=0$.** Suppose $\eta=1$. Then $\mu=0$, $y=z$ and
$\sigma=0$ by (3) and independence of the $z_v$. Thus
$\beta B\le U$, central in $M$, so $[B,M]\le U$. In particular
$Y_*:=\gamma_3(M)=\gamma_3(D)=\gamma_3(N)$ by the kernel orders.
For $b$ over $v$, the group $G_v$ is generated by $N,b$ and

$$
\gamma_3(G_v)=\gamma_3(N)\,[b,N,N].
\tag{4}
$$

Indeed $B$ is normal abelian. One can first take the normal closure
of $b$ in $G_v$, which is abelian, and then expand third terms for
this abelian normal supplement to $N$. Explicitly, $[b,N]$ generated
by all differences is $N$-stable by the product identity, $G_v'=
N'[b,N]$, and $[b,N']\le[b,N,N]$ by centralizing $[b,N]$ modulo
that last subgroup. This proves (4).
Here $N=FJ$, and $F,X$ act trivially on $B$; only $t,\ell,w$
need be considered. After one commutator the result is in $T$, after
two in $U$, and $w$ contributes nothing to double commutators.
For $\nu(v)=0$ the double commutators are in $\langle z\rangle$;
for $\nu(v)=1$ they include $y=z$ and $\alpha^2 b\equiv\delta$
modulo $z$. These assertions follow by applying $\alpha,\beta$ to
$\alpha b,\beta b$; the bounds are stable under conjugation.
If $\nu=0$ identically, $\alpha^2$ maps $B$ into $\langle z\rangle$
and the other three products vanish. An element in its kernel outside
$T$ belongs to $Z_2(P)$, impossible. Thus both kinds of nonzero
directions occur. If $z\in Y_*$, the $\nu=0$ direction has third
term $Y_*$ and equal orders force the same on the other two, giving
common descent since $Y_*\ne1$. Otherwise the $\nu=0$ direction has
third term of order at most $2|Y_*|$, forcing
$\delta\in Y_*\langle z\rangle$ from the other directions. Since
$Y_*$ is $P$-normal and $\alpha\delta=z$, this again puts $z$ in
$Y_*$, impossible.

**The surviving action is forced.** Now $\eta=0$, so (3) gives
$\langle Y_v:v\in V\rangle=\langle z,\delta\rangle$ of order four
and $\delta\in R$. There is a second way to evaluate its reduction
modulo $z$: write $\alpha b=\nu(v)p+u_b$ with $u_b\in U$. Then

$$
 Y_v=(2\alpha+\alpha^2)b\equiv
 \nu(v)(2p+\delta)\equiv(\mu(v)+\nu(v))\delta
 \pmod{\langle z\rangle}.
$$

This map is nonzero. Thus the nonzero characters $\nu$ and $\mu+\nu$
have the same kernel, so $\mu=0$. For $0\ne v_0\in\ker\nu$ one has
$Y_{v_0}=z$. Since $Y_{v_0}+z_{v_0}\ne0$, (3) yields $\sigma=0$.
Consequently $\alpha\beta b=\beta\alpha b=\nu(v)y$ and $y=z$
because $\beta B\le U$ and $y\ne0$. Finally $\mu=\rho=0$ puts
$2b$ in $U$, so $2\alpha b$ belongs to $\langle z\rangle$;
on $\ker\nu$ we have $\alpha b\in U$, hence $2\alpha b=0$ there.

As $\beta B\le U$, $[B,M]\le U$, giving
$Y_*=\gamma_3(M)=\gamma_3(D)=\gamma_3(N)$. On $v_0$ the only
nonzero product of two differences on $b$ is $\alpha^2b=z$.
On the other directions both cross products equal $z$ and
$\alpha^2 b\equiv\delta$ modulo $z$. All these products are central
in $P$. Applying (4) and equality of orders now gives

$$
 z\notin Y_*,\quad \delta\in Y_*\langle z\rangle,\quad
 \gamma_3(G_v)=Y_*\langle z\rangle\quad\text{for all }v.
$$

Indeed if $z\in Y_*$ we could descend by $Y_*\ne1$.
Also $[Y_*,B]=1$ since $Y_*\le D'$ and $[B,D]$ is central
in $M$. Hence $\gamma_4(G_v)=[Y_*,N]=\gamma_4(N)$, and
$\gamma_4(M)=[Y_*,D]\le\gamma_4(N)$, equality by isomorphism.
Descent forces all these fourth terms trivial. So $Y_*$ is central
in $P$ and $K=Y_*\langle z\rangle\le R$ is elementary.

### Scalar triple ranks distinguish the lines

For $G=G_v$ and $\lambda:K\to\mathbb F_2$ linear, use the form

$$
 \mathcal T_{G,\lambda}(\bar x,\bar y,\bar h)
     =\lambda([[x,y],h])\qquad(\bar x,\bar y,\bar h\in G/\Phi(G)).
$$

The triple commutator is multiplicative in each slot in class at most
three (the conjugation errors have weight at least four), and $K$ is
elementary, so this is well defined and trilinear. Use the rank of
the map from the first slot to bilinear forms on the last two slots.
The number of $\lambda$ giving rank at most two is intrinsic to $G$,
as $K=\gamma_3(G)$. The form is alternating in the first two slots
and the cyclic sum vanishes by Hall–Witt in class three. In particular
knowing the values with $b$ first determines the other mixed values;
any value with two occurrences of $b$ is zero since $B$ is abelian
and normal.

For $\lambda(z)=0$, on direction $v_0$ **all** mixed values vanish.
The rank there is exactly the rank restricted to $N$ (computed after
pulling back to $N/\Phi(N)$). Indeed the image of $N$ together with
$b$ spans the domain, and $b$ is in the radical in every slot. On
any other direction the rank is at least this restricted rank since
restriction cannot increase rank and the restriction is the same.
No injectivity of $N/\Phi(N)\to G/\Phi(G)$ is assumed.

For $\lambda(z)=1$ and $\nu(v)=1$, the matrix
$\mathcal T_{G,\lambda}(b,-,-)$ on $t,\ell$ is

$$
\begin{pmatrix} * & 1\\ 1 & 0\end{pmatrix}.
$$

The three first-slot images of $b,t,\ell$ are independent: evaluate
a relation with second slot $b$ and third slot $t,\ell$ to kill the
last two coefficients by the invertible matrix, then use the nonzero
first image. Thus no such character contributes rank at most two.

In direction $v_0$ take the character killing $Y_*$ with $\lambda(z)=1$.
Its restriction to triples in $N$ is zero. With first slot $b$, only
the $t,t$ entry on the generators $F,X,t,\ell,w$ of $N$ is nonzero:
it equals one. By alternation and the cyclic identity this leaves only
$b,t$ active in the first slot. So its rank is exactly two. The number
of characters of rank at most two is therefore **strictly larger** in
direction $v_0$, a contradiction. This finishes $e=4$.

## Exhaustive residual split

For clarity the variable $q$ in (1) equals the blueprint's
$[H_M:H_D]$ **only in the equal-weight discussion**. The following
cases are not excluded by this draft. The indices are powers of two;
in each row $[D:FL]=ej/(4a)$ must be an integer. Both equal-weight
rows require the large even CD step proved above; for $a>1$ they
also require elementary kernel centres.

| Weight | $e$ | $j$ | Further restrictions |
|---|---:|---:|---|
| Equal | $\ge4$ | 2 | $a\ge1$; (2) holds for $a>1$ |
| Equal | $\ge4$ | 4 | $a\ge4$; (2) holds |
| Strict | $\ge8$ | 2 | $1\le a\le e/2$; if $a=e/2$ then $I=U$ and $Z(D)=UW$ |
| Strict | $\ge8$ | 4 | $4\le a\le e$; if $a=e$ then $[B\cap J:I]\ge4$, $I=R$ and $Z(D)=UW$ |

## GAP checks

`lean/L2/leaf_O4_check.g` runs with GAP 4.16.1 from the problem
directory, using the existing `cosci/c4/test1/lib.g`. It tests local
statements, not the simultaneous full witness assumptions. Results:

* Seven index-two-top controls, including one with nontrivial
  $\gamma_3$, verify the third-term comparison using CD extrema.
* The join test uses maximal and cyclic-index-four kernels at orders
  $8,16,32$, plus an elementary abelian subgroup of order 16 in
  $\mathrm{UT}_3(4)$. It checked 154 equal-weight inclusions and
  380 cuts by an index-two centralizer. The abelian join grew in
  129 inclusions, one with a large step. This checks the local
  interval and parity arguments without assuming the full marking.
* Three abelian centre configurations (72 exterior elements, including
  a case where $I$ and $Z_0$ have the **same** exponent) verify the
  square intersection and highest-power argument.
* Over orders $8,16,32$ the square adjustment into $D\setminus L$
  gave 6,072 tests with the involution already in $D$, 6,072 requiring
  multiplication by the odd element's square, and 752 outputs of
  order greater than two. All decreased order.
* Three actual order-1,024 affine groups realize the final mixed
  triple patterns, with $\gamma_3(N)$ of order two and common
  $\gamma_3(G_v)$ of order four. Direct commutator evaluation on
  generators returned the four scalar ranks `[0,2,2,2]`,
  `[0,2,3,4]`, `[0,2,3,4]`, counts at most two equal to `4,2,2`.
  The affine control does not assert the other marking conditions.
