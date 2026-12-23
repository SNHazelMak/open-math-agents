# L5 — `leaf_O6_plane_s1_strict`: a cyclic-action obstruction

**Partial proof.** S4a is impossible. In both S2 and S4b, put

$$
 \Lambda=U C^2[C,M]\le\Delta=U C^2[C,P],\qquad C=K_M,\quad U=\Omega_1 Z(M).
$$

Then **$\Delta/U$ must be noncyclic**; moreover **$\Lambda/U$ must
be noncyclic or of order two**. These statements include elementary $C$.
The exclusion at $[\Delta:U]=2$ uses two intrinsic line statistics, the size of the
derived subgroup modulo the centre and the centralizer order of the
Frattini subgroup. It does **not** require $H_N$ to be characteristic in
the lines. In the full-product rows of §5 a larger section must also be
noncyclic. Moreover, for elementary $C$ the CD action quotient has
order at least eight, and at eight it must be $C_4\times C_2$.
In particular **the entire elementary-bottom index-eight regime
is impossible at every order**, and **the whole leaf forces
$|P|\ge32768$**, not just for the modules sampled in the L5 YES
run. See §§2.1, 5.3–5.5. For the order bound alone, use §§1–4,
the partial-product paragraph of §5, §§5.1–5.2 through (9), and
§§5.4–5.5. The finer profiles and elementary index-eight argument
§5.3 are not needed for that bound.
The remaining cells are stated in §6. No claim that the Lean
`sorry` can be removed.

## 1. Setting and two short eliminations

Use precisely `w.Branch 1 1`, `hb : w.b = 2`, `indep : w.Independent`
and `h : O6.planeStrict w` from `Skeleton.lean`. Write $D=M\cap N$,
$V=M/D=P/N$ (identified by inclusion), $N/D=C_4$, $G_i$ the three
line preimages, and $tD$ a generator of $N/D$. The CD tops and bottoms
are $H_M,C$ in $M$, $H=H_N,B=K_N$ in $N$, and $H_i,B_i$ in $G_i$.
Write

$$
 R=\Omega_1 Z(P),\quad W=\Omega_1 Z(N),\quad
 I=B\cap C,\quad T=C\cap D,\quad j=[H:H\cap D].
$$

I use the reviewed reductions of `L3/leaf_O6_draft.md` §§1, 8 and
`L4b/leaf_O6_plane_s1_strict_review.md` §§2–4. In particular:

* $CD=M$, $[B:B\cap D]=2$, $j=2$ or $4$, $C,B$ are abelian and
  normal in $P$, and the maxima in $P,M,N,G_i$ coincide. Hence their
  optimal pairs are mutual full centralizers even in $P$: in particular
  $C_P(C)=H_M$, $C_P(B)=H$. The same applies to $H_i,B_i$.
* $U,W\le D$, $U\cap W=R$, $[U:R]=[W:R]=2$. For $u\in U-R$,
  $[u,t]=z\in R-\{1\}$; $D$ centralizes $U$, so the action on $U$ is
  by parity modulo $D$. For $w\in W-R$ every exterior element on
  line $i$ moves $w$ by $z_i\in R$, the three nonzero elements of a
  plane $Z$. In particular $C_P(w)=N$ and $[C,w]=Z$.
* $H_i\cap N=H$, $G_i=NH_i$, $B=B_i W$. On $B$ an exterior lift
  $h_i\in H_i$ acts by $b\mapsto b z_i^{\lambda_i(b)}$, where
  $\ker\lambda_i=B_i$ and $\lambda_i(w)=1$. The three characters
  are independent, so $[B,h_1h_2h_3]=Z$ and $Z\le[B,N]$.
* We use minimum-witness descent (`CASETREE.md`, F13): a common
  nonidentity intrinsic subgroup of the two kernels and of the three
  lines, inside $D$, is impossible. The kernel and line rules can
  differ. In particular, if $Y(M)\le Y(N)$ for an intrinsic rule,
  isomorphism gives equality; if one $Y(G_i)=Y(N)$ and all contain
  $Y(N)$, all three agree. Below $\Phi(X)$ is the subgroup generated
  by squares in a finite 2-group; $\Phi^r$ means iteration.

**S4a.** The repair to L4b is just $I\le T$, $[C:T]=4$,
$[B:I]=[C:I]\ge4$. If $j=4$ an odd element of $H$ moves $u$, whereas
$H$ centralizes $B$. Thus $u\in T-I$, and $[B:I]\ge8$. This eliminates
all of S4a, not only the non-elementary square-descent slice.

**Centres.** In this leaf the full centres satisfy

$$
 Z(M)=U,\qquad Z(N)=W,\qquad Z(P)=Z(G_i)=R.
 \tag{1}
$$

Indeed $Z(N)\le B$. On this subgroup the product $h_1h_2h_3$ is
trivial. The three differences on $B$ have central values, and
$z_3=z_1 z_2$ with $z_1,z_2$ independent. Consequently all three
$\lambda_i$ coincide on $Z(N)$. Their common kernel there is $Z(P)$
($Z(P)\le N$ by $C_P(w)=N$), and the common character is nonzero on
$w$. Therefore $Z(N)=Z(P)W$. Moreover $Z(G_i)\le N$ since exterior
elements move $w$, so $Z(G_i)=Z(P)$. Finally $Z(P)\le C_P(C)\le M$,
and isomorphism and orders give $Z(M)=Z(P)U$. The squares of all
five centres are $Z(P)^2$, which must vanish by descent. This proves
(1); in particular the putative larger-centre exception is not needed.

Here is another necessary condition useful independently of the
cyclic-action test:

$$
 |R|\ge8,\qquad
 Z\le U\cap C^2[C,M],\quad Z\le W\cap B^2[B,N]\le R.
 \tag{2}
$$

Indeed each $B_i$ is normal in $P$ by characteristicity in the
normal $G_i$, and $B/B_i$ has order two, so $B^2[B,N]\le\bigcap B_i$.
Also
$B_i^2[B_i,G_i]=B^2[B,N]$ since $B=B_iW$, $H_i$ fixes $B_i$ and
$G_i=NH_i$. The two kernel intersections in (2) have equal orders;
the second equals the corresponding intersection in every $G_i$.
If $|R|=4$ both would equal $Z$, giving descent. In fact the second
intersection must strictly contain $Z$ regardless of $|R|$.

## 2. Preparatory facts

Use $[x,y]=x^{-1}x^y$. Three elementary tools:

1. For $g\in M-H_M$, $[C:C_C(g)]\ge4$. Otherwise adjoining $g$ to
   $H_M$ and pairing with $C_C(g)$ would beat the maximum or give a
   larger optimum in $M$. This is a bound in the **kernel**, not the
   analogous false bound on an exterior element of $G_i$ acting on $B$.
2. Put $E_0=\{c\in C:[c,M]\le U\}$. Then $E_0D\ne M$. Here is the
   short elementary-centre version of the argument in
   `L3/leaf_O4_strictEven_draft.md` §3, with $B,C$ reversed. Otherwise
   $E_0^2\le U$, and $E_0$ centralizes $A=\Phi(D)$ since its
   commutator maps on $D$ have central elementary values. As $M=DE_0$,
   $\Phi(M)=A(\Phi(M)\cap U)$ by expanding product squares. Moreover
   $A\cap W\le A\cap U$ since $D,E_0$ centralize $A\cap W$. Thus
   $[\Phi(M):A]\le[A(\Phi(N)\cap W):A]$ by the kernel isomorphism.
   The right-hand group is inside $D$ and properly below $\Phi(N)$
   because $t^2\notin D$. This contradicts $|\Phi(M)|=|\Phi(N)|$.
3. $\Delta$ is normal in $P$ and lies in $T$: $P'\le D$, $C^2\le T$.
   On writing $C$ additively, $g-1$ denotes the endomorphism
   $c\mapsto[c,g]$. In particular $2(g-1)c=(g-1)2c$.

For use on the construction side: $B$ cannot have an elementary
abelian complement in $N$ (Y1). Indeed $B$ maps to the order-two
subgroup of $N/D$, and so would an elementary complement, impossible.
Also every line must have exterior involutions. Their counts agree
by the line isomorphisms, and if zero all involutions of $M$ would
lie in $D$, hence all those of $N$ too by equal counts. The group
generated by involutions would be common to all five groups, a
nontrivial descent. This strengthens C′ in the minimum setting.
Neither fact is being used as a substitute for the action argument.

### 2.1 A second central action is forced

Put $Q_X=X/H_X$ acting faithfully on $K_X$, and
$$
 L_X=\{gH_X:[K_X,g]\le Z(X)\},\qquad
 Z_L(X)=[K_X,\text{preimage of } L_X].
$$
The action of an element of $L_X$ is the identity plus a map into
the fixed elementary centre. Hence these actions square to the
identity and commute with each other. They need not all be central
in $Q_X$; use $L_X^0=L_X\cap Z(Q_X)$ instead, and write $Z_0(X)$
for its commutator image by the same rule.

The natural identification $Q_N\simeq Q_{G_i}$ identifies $L_N$
with $L_{G_i}$: for $g\in N$ one has $[B_i,g]=[B,g]$ since
$B=B_iW$, and the latter lies in $\bigcap B_i$, which meets $W$
in $R=Z(G_i)$. Thus $Z_0(N)=Z_0(G_i)$. In $M$, $wH_M$ belongs
to $L_M^0$: $D$ centralizes $w$, $M=DC$ and $[C,w]=Z$. In $N$,
$h_1h_2h_3 H$ belongs to $L_N^0$ since its action on $B$ is the
sum of the three central differences $z_i\lambda_i$ added to the
identity; $N$ preserves each $\lambda_i$ and fixes each $z_i$.
Both commutator images are $Z$. Consequently $Z$ lies in both
$Z_0(M)$ and $Z_0(N)$, of equal orders. Equality with $Z$ would
descend. In particular
$$
 |Z_0(M)|\ge8,\qquad |L_M^0|\ge4,\qquad
 |\Omega_1 Z(Q_M)|\ge4 .
$$
The middle inequality follows because if $L_M^0$ had order two
its sole nonidentity element would be $wH_M$. This argument also
sharpens (2): both $Z_0$'s already lie in the corresponding centre
intersections in (2). In particular $Q_M$ cannot be cyclic.

**Small socle obstruction.** If $L_M^0$ fixes $\Delta$ pointwise,
then $|R|\ge16$. This applies in particular if $\Lambda=T$.
Indeed each representative $v\in M$ of $L_M^0$ acts trivially on
$U$ and $C^2$, and also on $[C,M]$ since its action commutes with
that of $M$ and has central differences. Under the stated
condition its difference is a homomorphism $C/\Delta\to U$.
Conjugating this action by $t$
does not change the source coordinates, since $[C,t]\le\Delta$, and
changes its values only by elements of $\langle z\rangle$. Hence
$v^{-1}v^t\in M$ acts with fixed index at most two, so actually
fixes $C$ by §2(1). All the values of the original homomorphism
therefore lie in $C_U(t)=R$. It follows that $Z_0(M)\le R$.
But also $Z_0(N)\le R$, and both have order at least eight, so
$|R|=8$ would give a nonzero common descent. Consequently
$$
 \Lambda/U\text{ noncyclic}\quad\Longrightarrow\quad |C|\ge512.
$$
Indeed if $\Lambda=T$ then $|U|\ge32$, $[T:U]\ge4$;
otherwise $|U|\ge16$, $[T:U]\ge8$. In either case $[C:T]=4$.

If $C$ is elementary, $Q_M/L_M^0$ cannot be generated by a single
involution **lift** $g\in Q_M$ (allowing the identity). Indeed
$(g-1)^2=0$, and for $v\in L_M^0$ we have
$(v-1)(g-1)=(g-1)(v-1)=0$ since $v$ is central and has image of
$v-1$ in $U$. Hence $[C,M]\le U$, contradicting §2(2).
It follows that $|Q_M|\ge8$, and at equality $Q_M=C_4\times C_2$:
the nonabelian groups of order eight and the cyclic group have
cyclic centre, and the elementary group has just been excluded.
In this exceptional case $L_M^0=\Omega_1 Q_M$. An order-four
generator $g$ modulo this subgroup satisfies $(g-1)^3=0$ and
$\operatorname{rank}(g-1)^2\ge2$ by §2(1) applied to $g^2$.
Thus there are at least two length-three Jordan blocks, giving
$[C:U]\ge16$. Also $[C,N]\le T_0=C\cap H$: the argument is the
one in §5 below and only needs $Q_N$ abelian.

## 3. Excluding cyclic $\Lambda/U$ of order at least four

Suppose $|\Lambda/U|=2^m$ cyclic with $m\ge2$. For a generator $r$
modulo $U$, $2^m r\ne0$: otherwise $2^{m-1}r$ is an involution
outside $U$ fixed by $M$ (odd multipliers modulo $U$ and the errors
in $U$ disappear). Thus $\Omega_1(\Lambda)=U$. If $2C\le 2\Lambda+U$,
every direction would admit a lift $c\in C$ with $2c\in U$ by
subtracting a member of $\Lambda\le T$. Such lifts act through $U$
on $M$, since $(g-1)c\in\Lambda$ is killed by two for $g\in M$.
This contradicts §2(2). Therefore $\Lambda=2C+U$.

The map $c\mapsto 2c\bmod (2\Lambda+U)$ is a nonzero binary character.
Its kernel cannot supplement $D$, by the very same adjustment, so
it vanishes on $T$. Take a nonzero kernel direction with adjusted
lift $c_0$ satisfying $2c_0\in U$, and a lift $c_1$ in a different
direction. Then $\Lambda=\langle 2c_1\rangle+U$ and $8c_1\ne0$.

Write $J=\{a\in T:4a=0\}$. Then $2J\le U$, $[J,D]\le U$ by the
same calculation, and $[c_0,N]\le J$ since $4c_0=0$. Put
$J_1=2J+[J,\Phi(N)]$; both $J,J_1$ are normal in $P$. We claim
$2J_1=0$ and $[J_1,\Phi^2(N)]=1$. Indeed every $g\in\Phi(N)$ fixes
$U$, so $(g-1)J$ is killed by two. Modulo $U$ the action on $J/U$
of this even subgroup factors through the cyclic group of order two
generated by $t^2D$. On this elementary section the difference of
that generator squares to zero. Thus $(g-1)J_1\le U$, and $g^2$
fixes $J_1$ (apply $2(g-1)+(g-1)^2$). This proves the claim.
Consequently on the low line

$$
 \Phi(G_0)\le\Phi(N)J,\qquad
 \Phi^2(G_0)\le\Phi^2(N)J_1,\qquad
 \Phi^3(G_0)=\Phi^3(N).
$$

Products are of normal subgroups. By equal orders
and inclusion this last equality holds on every line, so $8c_1\in
\Phi^3(N)$ (in multiplicative notation $c_1^8$).

In the kernel, $\Phi(M)\le\Phi(D)\Lambda$. The action of any square
on $\Lambda$ differs from the identity by a map into $2\Lambda$:
on $r$ a map $r\mapsto a r+u'$ with $a$ odd, $u'\in U$ squares to
$r\mapsto a^2 r$ for actions from $M$, since $M$ fixes $U$.
It follows that $\Phi^2(M)\le\Phi^2(D)(2\Lambda)$ and
$\Phi^3(M)\le\Phi^3(D)(4\Lambda)$, the last step using
$[2\Lambda,\Phi(D)]\le4\Lambda$. Now $4\Lambda=\langle 8c_1\rangle$,
so $\Phi^3(M)\le\Phi^3(N)$, a nontrivial common descent.

In particular $\Delta/U$ cannot be cyclic of order at least four:
the same argument applies with $\Delta$ instead of $\Lambda$,
since only normality, containment in $T$ and containment of $\Lambda$
were used for the subgroup under consideration.

## 4. Excluding $[\Delta:U]\le2$

Index one is §2(2). Suppose the index is two. Use additive notation
on $C$ until indicated. For $p\in\Delta-U$ and $g\in M$ write
$y_g=(g-1)p\in U$. Write $\rho(c)$ and $\mu_g(c)$ for the coefficients
of $p$ modulo $U$ in $2c$ and $(g-1)c$ respectively. Since $M$ fixes
$U$,

$$
 (g^2-1)c=(\rho(c)+\mu_g(c))y_g .
$$

Thus $g^2$ fixes $C$ by §2(1). Some $y_g\ne0$ because $p$ is not
central in $M$ by (1). For every such $g$, $\mu_g=\rho$; for
$y_g=0$, $\mu_g=0$ by multiplying by a $g'$ with $y_{g'}\ne0$
(both $y_g$ and $\mu_g$ add under composition). Therefore
$\ker\rho\le E_0$ and §2(2) forces $\rho\ne0$, $\rho(T)=0$.
Replacing $p$ by $2c$ for $\rho(c)=1$ gives $2p=y_g$ for each
$y_g\ne0$, by $2(g-1)c=(g-1)2c$. Set $y=2p\ne0$. The line
$\langle y\rangle=4C$ is normal in $P$, so $y\in R$.
Choose $\ell\in D$ with $[p,\ell]=y$ (use $M=DC$). In particular
$[p,M]\le\langle y\rangle$, and $[p,t]\in 2\Delta=\langle y\rangle$
because $p\in 2C$.

### 4.1 An easy line, if available

Choose $c_0$ in the nonzero direction of $\ker\rho$ on $V$.
If $[c_0,t]\in U$, then $[c_0,N]\le U$, since $c_0\in E_0$.
Thus $\Phi(G_0)\le\Phi(N)U$ and $\Phi^2(G_0)=\Phi^2(N)$.
As above all lines give this equality, whence $y\in\Phi^2(N)$ by
taking the fourth power of a lift with $\rho=1$. But
$\Phi^2(M)\le\Phi^2(D)\langle y\rangle$ by
$\Phi(M)\le\Phi(D)\Delta$, $[\Delta,M]\le\langle y\rangle$.
This is again a common nonzero descent.

In particular $y=z$ is necessary: otherwise
$2[c_0,t]=[2c_0,t]\in\langle z\rangle\cap\langle y\rangle=0$,
and $\Omega_1(\Delta)=U$. Henceforth $y=z$ and $[c_0,t]\in p+U$.

### 4.2 Central corrections

Return to multiplicative notation. We have

$$
 [C,P]\le\Delta,\qquad [\Delta,P]\Delta^2\le\langle z\rangle.
 \tag{3}
$$

Put $Q(X)=[\Phi(X),X]\Phi^2(X)$. Modulo $\langle z\rangle$,
$[C,P]$ has central elementary values, so $[C,\Phi(P)]\le
\langle z\rangle$. Further $[C,P']=1$: each element of $P'$
lies in $D\le M$ and acts on $C$ with fixed index at most two,
so §2(1) applies. Expanding the defining commutators and squares
using $\Phi(M)\le\Phi(D)\Delta$, $\Phi(G_i)\le\Phi(N)\Delta$ yields

$$
 Q(M)\le Q(D)\langle z\rangle,\qquad
 Q(G_i)\le Q(N)\langle z\rangle .
$$

If $z\in Q(N)$ these bounds give common descent (use $Q(D)\le Q(N)$,
equal kernel orders, and $Q(N)\le Q(G_i)$). Thus suppose $z\notin Q(N)$.
Then

$$
 N'R\cap\Delta=R.
 \tag{4}
$$

Indeed an element of the intersection commutes with $N$ because its
commutators are both in $Q(N)$ and in $\langle z\rangle$. But
$C\cap Z(N)=R$, since $C$ supplements $N$ in $P$ and is abelian.

### 4.3 Two intrinsic statistics give a contradiction

For any lift $c_i\in C$ in direction $i$, put $V_i=[c_i,N]\le\Delta$
(the subgroup generated by these commutators). Then
$G_i'=N' V_i$: for instance the values $[c_i,n]$ generate an
$N$-invariant subgroup by the product identity for $[c_i,nm]$,
and $c_i$ centralizes it.

First, $V_0 R=\Delta$. Indeed $[c_0,t]\in pU$ while $[c_0,\ell]\in U$.
The actions of $t,\ell$ commute on $C$ by $[C,P']=1$. Subtracting
the identity from both actions and composing in either order gives

$$
 [[c_0,\ell],t]=[[c_0,t],\ell]=z .
$$

Hence $[c_0,\ell]\in U-R$, proving the assertion. By (1), (4),
the intrinsic order

$$
 |G_i' Z(G_i)|=|N'R|\,[V_i R:R]
$$

is independent of $i$. Therefore $V_iR=\Delta$ on **all** lines.
Consequently $\Phi(G_i)R=\Phi(N)\Delta$ for every $i$, by both
inclusions. In particular $C_{G_i}(\Phi(G_i))$ is the centralizer
in $G_i$ of the **same** subgroup $\Phi(N)\Delta$.

Finally $c\mapsto[c,t^2]$ is a nonzero character from $C$ to
$\langle z\rangle$: (3) gives its range, and $t^2\notin M$
cannot centralize $C$ since $C_P(C)=H_M$. It is zero on $T$, since
$T\le N$ and $z\notin Q(N)$. It thus induces a nonzero character
on $V$. In addition $c$ centralizes $\Phi(N)$ iff this character
vanishes: the actions on $C$ of the elements of $N$ commute, and
every square of $D$ acts trivially, so only $t^2$ is relevant.

On the kernel direction $c_i$ itself centralizes $\Phi(N)\Delta$.
On either other direction no element $n c_i$ with $n\in N$ does:
$[t^2,n]\in Q(N)$ cannot cancel the nontrivial $[t^2,c_i]=z$,
since $c_i$ fixes $N'$. Thus the three intrinsic centralizer orders
are $2b,b,b$ where $b=|C_N(\Phi(N)\Delta)|$. This is impossible.

This finishes the cyclic-action obstruction without treating $H$ as
intrinsic in the lines.

## 5. Consequences for the CD indices

Define

$$
 F=H_M\cap D,\quad L=H\cap D,\quad X=F\cap L,\quad
 T_0=C\cap H,\qquad
 a=[T:I],\quad k=[T_0:I],\quad n=[D:FL].
$$

Here $a$ is **one quarter** of the index called $a$ in L4b's O6
draft. All products here are subgroups by normality. In the ambient
CD lattice, combining $(H_M,C)$ with $(H,B)$ gives the optimal pairs
$(X,CB)$, $(H_M H,I)$ and $(H_M B,T_0)$. Indeed joining two
coordinates and intersecting their partners gives a commuting pair;
the two new weights multiply to the two old weights by the subgroup
product formula, so both are optimal. In particular

$$
 [H_M:X]=[H:X]=[B:I]=4a,\quad [F:X]=a,\quad [L:X]=4a/j,
 \quad C_P(T_0)=H_M B .
$$

$U\le T_0$: $B$ is even and hence centralizes $U$. If $j=2$ then
$H$ is even and $U\le I$; if $j=4$ then $U\cap I=R$.

**Full product $n=1$.** In this case $I$ centralizes $D=FL$ and
also $C$, whence $I\le Z(M)=U$. Thus $I=U$ for $j=2$ and $I=R$
for $j=4$. We claim

$$
 T_0/U\ \text{is noncyclic},\qquad
 [T_0:U]=2k/j\ge4 .
 \tag{5}
$$

Indeed $[C,B]\le I$ is elementary and centralized by $C$, so
$C^2\le C_C(B)=T_0$. Also $M=H_M L$ gives $[C,M]=[C,L]\le T_0$.
Thus $\Lambda\le T_0$. If $T_0/U$ were cyclic of order at least
four, §3 would apply with $T_0$ in place of $\Lambda$. Index one
is excluded by §2(2). At index two we have $\Lambda=T_0$, and the
first paragraph of §4 through the conclusion that $g^2$ fixes $C$
uses only $\Lambda$, not $[C,P]\le\Lambda$. Hence $M/H_M$ is
elementary abelian, and $N/H$ is too by kernel isomorphism. For any
exterior $c\in C$ write $c=h_i n'$ with $h_i\in H_i$ and $n'\in N$.
Then $[h_i,N]\le H_i\cap N=H$ by normality and $[n',N]\le H$.
Thus $[c,N]\le H$, also true for $c\in T$ since $T\le N$.
Consequently $[C,N]\le T_0$, so $\Delta=\Lambda$ (use $P=CN$).
This contradicts §4 and proves (5).

**Partial product.** At any $n$, the same last argument shows that
if $[\Lambda:U]=2$ then $\Delta\le T_0$, so $[T_0:U]\ge4$.
In this case $\Lambda=U C^2$ with $C$ of exponent eight by §4's
binary calculation; $\Delta>\Lambda$ requires
$[C,t]\not\le\Lambda$. Moreover $C^2[C,M]$ contains the plane $Z$,
and its intersection with $U$ has order at least eight by (2).

One additional constraint applies even when $n>1$. Write
$A=\Phi(D)$, $J_M=C^2[C,M]$, $J_N=B^2[B,N]$. Expansion in $M=DC$
gives $\Phi(M)=A J_M$. But $A J_N\le D\cap\Phi(N)$ is proper in
$\Phi(N)$ because $B$ is even and $t^2\notin D$. As $J_M,J_N$ have
equal orders,

$$
 |A\cap J_N|\ \ge\ 2|A\cap J_M|.
 \tag{6}
$$

For a kernel isomorphism $f:M\to N$ the unverified transport assertion
of L4b N3 has a short proof: $Bf(D)=N$ since $CD=M$; modulo $D$,
$B$ has image of order two, so $f(D)$ must map onto $C_4$. Thus
$Df(D)=N$. This does not identify $D$ with $f(D)$ inside $N$ or
permit descending through arbitrary common-looking quotients.

### 5.1 The surviving binary kernel layer forces class three

Assume $[\Lambda:U]=2$. We know $\Delta>\Lambda$. The following
restricts **both** projections and does not require $D=FL$.
Use the binary calculation from §4 with $\Lambda$ through
$p=c_1^2,\ y=p^2\ne1,\ [p,\ell]=y$, now multiplicatively; choose
$c_0$ over the kernel direction and $c_2=c_0 c_1$. Use
$\Lambda_*=WJ_N=f(\Lambda)$. We have

$$
 A\cap\Lambda=A\cap R,\qquad
 N'\le\Phi(N)\cap D\le A W,\qquad A\le H_M\cap H .
 \tag{7}
$$

For detail, $M/H_M,N/H$ are elementary as in §5, giving the last
inclusion and $A\cap W=A\cap R$ since $w\notin H_M$.
The groups $m=\Lambda\cap\Phi(M)$ and $m_*=\Lambda_*\cap\Phi(N)$
have equal orders. We have $\Phi(M)=A m$ and $A m_*\le\Phi(N)\cap D$,
an index-two subgroup in $\Phi(N)$. Hence
$2|A\cap\Lambda|\le|A\cap\Lambda_*|$. But $[\Lambda_*:W]=2$ and
$R\le\Lambda$, so equality holds and $A\cap\Lambda=A\cap R$.
Also $\Phi(N)\cap D=A m_*$, and $\Lambda_*=(A\cap\Lambda_*)W$.
This proves (7).

In fact

$$
 [T,P]\le R,\qquad \operatorname{class}(M)=
 \operatorname{class}(N)=\operatorname{class}(P)=3.
 \tag{8}
$$

For $x\in T$, $[x,D]\le A\cap\Lambda\le R$; also $[x,t]\in
C\cap A W\le A R$ since $C,A\le H_M$ and $W\cap H_M=R$.
The element $x$ centralizes $A W$, hence $N'$ by (7). Therefore
$[x,d^t]=[x,d]$ for $d\in D$. But
$[x^t,d^t]=[x,d]^t=[x,d]$, so $[x,t]$ centralizes $D$. It is
in $C$ and hence centralizes $CD=M$, giving $[x,t]\in U$.
Since $U\cap A R=R$ by (7), this proves the first assertion.

Now $P'=N'[C,N]$, with $[C,N]\le T$, $[T,P]\le R$, and
$[N',C]\le R$ by (7) and $[W,C]=Z\le R$. Thus
$\gamma_3(P)\le\gamma_3(N)R$. Moreover (7) gives
$\gamma_3(N)\le[AW,N]=[A,N]\le A$, which $C$ centralizes.
It follows that $\gamma_4(P)=\gamma_4(N)$.
If nontrivial this common fourth term descends by inclusion and
isomorphism; it is therefore trivial. Finally $[c_1,\ell]\in pU$
and $[[c_1,\ell],\ell]=y$ force class at least three.

### 5.2 Binary square profiles

Write $K=\Phi^2(D)$, $K_N^*=\Phi^2(N)$ (not a CD bottom),
$J^*=\Phi(N')$, $\delta=[p,t]$. For any low lift $c_0$ we must have

$$
 c_0^2\in U-R,\qquad [c_0,t]^2=z\notin K_N^*,\qquad
 [c_1,t]^2=\delta,\qquad [c_2,t]^2=\delta z.
 \tag{9}
$$

Moreover one of the following holds:

* $y\notin K_N^*$, $yz\in J^*$, $\delta\in J^*\langle y\rangle$;
* $y\in J^*$ and $\delta,z$ are independent modulo $K_N^*$.
  In this case $[T_0:U]\ge8$ and (11) below holds.

Here is the power computation. In class three with elementary centre
$[P',P]$ is central elementary, so $(P')^2$ is central. Expanding
$[g^2,h]$ then gives $[\Phi(P),P]\le R$ and $\Phi(P)$ is abelian
because $[g^2,h^2]=[g^2,h]^2=1$. Also $[T,\Phi(P)]=1$ by (8).
Put $s_i=[c_i,t]^2=[c_i^2,t]$, well-defined for these chosen lifts.
Then $s_0\in\langle z\rangle$ and $s_1=\delta$, $s_2=s_0\delta$.
For either $Y_i=\Phi(G_i)$ or $Y_i=G_i'$,

$$
 \Phi(Y_i)=\Phi(Y_N)\langle y^{\rho(c_i)},s_i\rangle,\qquad
 Y_N=\Phi(N)\ \text{or}\ N'\ \text{respectively}.
 \tag{10}
$$

Indeed $G_i'=N'[c_i,N]$ and $\Phi(G_i)$ just adds $\Phi(N)$ and
$c_i^2$ to this formula. The squares of the commutators with $D$
are generated by $y^{\rho(c_i)}$ by the binary calculation, with
$\ell$ attaining that value; commutation with $t$ adds $s_i$.
Products and conjugates add nothing since all terms are in the
abelian $\Phi(P)$ and their squares are central. The fourth power of
$c_i$ already belongs to the displayed group. Likewise
$\Phi^2(M)=K\langle y\rangle$.

If $s_0\in K_N^*$ then $\Phi^2(G_0)=K_N^*$, so the same holds for
all lines, forcing $y\in K_N^*$ and descending by $\Phi^2$. Thus
$s_0=z\notin K_N^*$, proving (9). Since $J^*\le K_N^*$, (10) says
both $\langle y,\delta\rangle$ and $\langle y,\delta z\rangle$
have image of order two modulo **each** of $J^*,K_N^*$. If
$y\notin J^*$, the first images modulo $J^*$ force $yz\in J^*$
and $\delta\in J^*\langle y\rangle$, hence $y\notin K_N^*$. If
$y\in J^*$, both $\delta,\delta z$ are nonzero modulo $K_N^*$,
so $\delta,z$ are independent modulo $K_N^*$. Then $p,[c_0,t],
[c_1,t]\in T_0$ have independent squares $y,z,\delta$ since $y\ne1$
lies in $J^*$; squaring kills $U$, proving the stated index bound.

Put $u=c_0^2$, $x_i=[c_i,t]$. Modulo $\Phi(N)R$, $u,p$ are
independent involutions: indeed $\Phi(N)\cap D\le AW$, so its
product with $R$ meets $\Lambda$ in $R$ by (7), using
$W\cap H_M=R$. Modulo $\Phi(N)R$ the group $\Phi(G_0)R$ is
generated by $u,x_0$, independent since $x_0^2=z\notin K_N^*$.
Here and below one can calculate inside the abelian $\Phi(P)R$,
and all the listed generators have squares in $R$. Thus the index
$[\Phi(G_i)R:\Phi(N)R]$ is four for every line, by (1).

If $y\in J^*$ then for $i=1,2$, $x_i$ lies outside
$\Phi(N)\Lambda$ since $x_i^2\notin K_N^*$ but $\Lambda^2=\langle
y\rangle\le K_N^*$. The two independent generators $c_i^2,x_i$
already exhaust that index four. Hence $[c_i,D]\le\Lambda$ maps
into the span of $c_i^2$ modulo $\Phi(N)R$, equivalently modulo
$R$ by the intersection just proved. For $d\in D$ write
$[p,d]=y^{\alpha(d)}$. By §4 the coefficient of $p$ modulo $U$
in either high commutator is $\alpha(d)$, so
$$
 [c_i,d]\equiv (c_i^2)^{\alpha(d)}\pmod R\qquad (i=0,1,2).
 \tag{11}
$$
Here $i=0$ follows by multiplying the other two congruences. In
particular $[C,D]R=C^2 R$ in this profile.

### 5.3 Elementary $C$: the order-eight action quotient

Assume $C$ elementary and $|Q_M|=8$. By §2.1 both action quotients
are $C_4\times C_2$, and **every** element whose action has order
at most two acts by central differences. Put $r$ equal to the
rank of the action difference of the unique nontrivial square in
this quotient; $r\ge2$. For $X=M,N,G_i$ put
$$
 E_X=[K_X,X,X].
$$
In the two kernels this is exactly the image of the difference
of that square: if $g$ represents a generator modulo the action
involutions, every product of two differences involving one of
the latter vanishes, leaving only $(g-1)^2=g^2-1$. This group
is central of rank $r$. Also $E_{G_i}=E_N$: the first commutator
is $[B,N]$, and $H_i$ fixes it since it lies in $B_i$.
Consequently **$E_M\ne E_N$** by descent.

By §§2.1, 3–4 (the binary kernel layer forces exponent eight),
$|C|\ge512$. If $H_M>C$, then
$[H_M:C]\ge4$ since $C=Z(H_M)$ and a group cyclic modulo its
centre is abelian. This already gives $|P|\ge65536$. In the
rest of this subsection suppose $H_M=C$, hence $H=B$, so $j=2$.
Set $B_D=B\cap D$ and $Q_0=DB/B$ of order four in $N/B$.

We claim
$$
 [C,N]\le I,\qquad [C,B]\le R,\qquad [B,N]\le I .
 \tag{12}
$$
For the first assertion $[P,N]\le H=B$ because $N/H$ is abelian
and $[H_i,N]\le H$. For the second, every $c\in C$ is an
involution or the identity. If $c\in N$ its differences on $B$
lie in $W$. Otherwise $c=h_i n$ with $n\in N$, and $n^2\in H$
by $G_i/H_i\simeq N/H$. Thus $n$ has central differences on $B$
and so does $c$ by the formula for $h_i$. Since $W\cap C=R$ this
proves the second assertion. For the third, any $c\in C$ acts on
$B$ by central differences and commutes on $B$ with the action
of $N$ by the first assertion and abelianness of $B$. Hence it
fixes $[B,N]$, so $[B,N]\le C_P(C)=C$ as required.

If $Q_0$ is elementary then $D$ fixes $[B,N]$, since its
operators on $B$ have central differences and commute with $N$.
By (12) $C$ fixes this subgroup too, so $[B,N]\le U$. But then
$E_N\le[U,N]=\langle z\rangle$, impossible by $r\ge2$.
Thus $Q_0$ is cyclic of order four. Write $D=B_D\langle d\rangle$
where $dB_D$ generates $Q_0$. In particular $[T:I]\le2$ since
$T/I$ embeds in the cyclic quotient. On $B$ put $A_d=d-1$.
Choose $t$ anew with $tB$ an involution outside $Q_0$; this exists
in $C_4\times C_2$. Thus $tD$ is odd, and $t^2\in B-B_D$.
Since $[d,t]\in B$ has order dividing two, $[d^2,t]$ belongs to
$[B,N]$. The action of $t$ fixes $[B,N]$ by §2.1 and commutativity
of the action quotient. Hence $[d^2,t^2]=[d^2,t]^2=1$. This
recovers the entire square image even on the hyperplane:
$$
 E_N=A_d^2 B=[B,d^2]=[B_D,d^2]=A_d^2 B_D .
 \tag{13}
$$

If $[T:I]=2$, then $T B_D/B_D$ is the unique order-two
subgroup of $D/B_D$, so $d^2\in T B_D$. Both factors centralize
$I$, and $w$ centralizes $d^2$. Thus $A_d^2$ kills
$I\langle w\rangle$, an index-two subgroup of $B_D$ since
$[B:I]=4[T:I]=8$. This contradicts (13) and $r\ge2$.
If $T=I$, then $B_D=I\langle w\rangle$. By (13),
$E_N=A_d^2 I=[I,d,d]\le[C,M,M]=E_M$, another contradiction.
This closes the self-centralizing case $H_M=C$ at every order.

### 5.4 The binary layer also lies above the search cap

Suppose $[\Lambda:U]=2$. The binary calculation shows that $Q_M$
is elementary and $L_M^0$ is the kernel of the nonzero character
$g\mapsto\alpha(g)$ defined by $[p,g]=y^{\alpha(g)}$. Indeed
$[C,g]\le U$ exactly when $\alpha(g)=0$. Thus $|Q_M|\ge8$ by
§2.1. Also $\Delta\le T_0$ by §5, with $[\Delta:U]\ge4$, so
$|C|\ge256$. If $H_M>C$, then $[H_M:C]\ge4$ and $|P|\ge32768$.

Now $H_M=C$, $H=B$, so $\Delta\le I$ and $j=2$. By (8),
$T^2\le R$: for $x\in T$ all its commutators in $P$ are central
involutions or trivial. But $[C^2:T^2]\ge4$ by $p=c_1^2\notin U$
and $u=c_0^2\in U-R$. Thus $T=I$ is impossible: it would give
$B_D=I\langle w\rangle$ and $B_D^2=T^2$, whence
$[B^2:T^2]\le2$ since $[B:B_D]=2$ and $B$ is abelian. Therefore
$[T:U]\ge8$, $|C|\ge512$.

If $|Q_M|=8$, then $B_D/I$ lies in $L_M^0$ since $B_D$ centralizes
$p\in I$. Its order $2[T:I]\ge4$ forces equality. It follows
that $L_M^0$ fixes $\Delta\le I$ pointwise, and §2.1 gives
$|R|\ge16$. Thus $|C|\ge1024$. If $|Q_M|>8$, the previous
$|C|\ge512$ suffices. This proves $|P|\ge32768$ throughout.

### 5.5 Finishing the order bound; the non-elementary case

It remains to treat $\Lambda/U$ noncyclic. Then $|C|\ge512$
by §2.1. Moreover $L_M^0<Q_M$ since otherwise $[C,M]\le U$,
contradicting §2(2). Consequently $|Q_M|\ge8$. For $|P|\le16384$
we must have
$$
 |C|=512,\quad H_M=C,\quad H=B,\quad |Q_M|=8,\quad
 |L_M^0|=4,\quad [\Lambda:U]=4,\quad [T:\Lambda]\le2 .
 \tag{14}
$$
Indeed $|P|=4|C|[H_M:C]|Q_M|$; the last two conditions follow
from $|T|=128$, $|U|\ge16$, and $|U|\ge32$ if $\Lambda=T$.
In particular $\Lambda/U$ is elementary and $\Lambda^2\le U$.
Both action quotients are abelian since their centres have index
at most two. Write $B_D=B\cap D$.

As in (12), $[P,N]\le B$, hence $[C,N]\le I$. Also $B_D/I$
embeds into $L_M^0$: its representatives centralize
$[C,D]\le I$ and their operators commute with those of $D$, so
their differences on $C$ are fixed by $D$ and thus belong to $U$.
Since $[B_D:I]=2[T:I]$, we get $[T:I]\le2$. For $c\in C,b\in B$
one has $[c,b^2]=[c^2,b]$ since $[c,b]\in I$. Thus the action
difference of $b^2$ on $C$ factors through the squaring map to
$T/I$, as $b$ fixes $I$. Since $b^2\in D$, §2(1) forces this
action to be trivial. Hence $B^2\le I$ and $C^2\le I$ as well
by $C_P(B)=B$. In particular $\Delta\le I$.

**If $[T:I]=2$**, the whole $L_M^0$ is induced by $B_D$, so fixes
$\Delta\le I$. Section 2.1 gives $|U|\ge32$. Hence $\Lambda=T$,
contradicting $\Lambda\le I<T$.

**If $T=I$**, then $B_D=I\langle w\rangle$. Use the intrinsic subgroup
$$
 F_*(X)=[K_X,X]^2[K_X,X,X].
$$
As before $F_*(G_i)=F_*(N)$. In either kernel this subgroup is
nontrivial, since otherwise all bottom commutators are central,
contrary to §2(2) and isomorphism. Put $Q_0=DB/B$ and
$L^0=L_N^0$, both of order four in $Q_N$.

If $Q_0=L^0$, then $D$ fixes $[B,N]\le B_D$, so
$[B,N]\le U W$: the fixed part of $I$ under $D$ is $U$, and $w$
is fixed. Thus $[B,N]$ is elementary, and $[B,N,N]\le\langle z\rangle$.
For every $g\in N$ the identity
$[b,g^2]=[b,g]^2[[b,g],g]$ for $b\in B$ shows $g^2$ acts with
fixed index at most two. The $N$ version of §2(1) forces $g^2$
to fix $B$, so $(g-1)^2=0$ on $B$. All products of two differences
vanish: factors from $L^0$ annihilate all others, and there is
only one generator modulo $L^0$. This contradicts $F_*(N)\ne1$.

If $Q_0$ is cyclic, then $Q_M\cong Q_N=C_4\times C_2$. Now
$Q_M=D/T$ and its quotient by $wT$ is $D/B_D\cong Q_0$, cyclic
of order four. So $wT$ is **not** a square in $Q_M$. But the
kernel isomorphism $f:M\to N$ sends $w$ to an involution outside
$B$. Its image in $N/D$ has order at most two, so $f(w)\in DB$.
Thus $f(w)B$ is the unique involution of $Q_0$, a square in
$Q_N$. This contradicts the induced isomorphism of action
quotients; no preservation of $D$ by $f$ is being assumed.

It remains that $Q_0$ is elementary and distinct from $L^0$.
Take $d\in D$ representing an element of $Q_0-L^0$
and $t$ representing one of $L^0-Q_0$. Then $t^2\in B-B_D$,
and $t$ fixes $[B,N]$. Since $Q_N/L^0$ has order two,
$$
 F_*(N)=[B,d]^2[B,d,d].
$$
In fact central differences from $L^0$ have elementary values,
are fixed by $N$, and kill $[B,N]$. On $B_D=I\langle w\rangle$
the displayed generators all belong to $F_*(M)$. For the remaining
generator $t^2$ of $B$ modulo $B_D$, put $h=[t,d]\in B_D$. Then
$$
 [t^2,d]=h^2[h,t],\quad [t^2,d]^2=h^4,\qquad
 [[t^2,d],d]=[h^2,d]\in[I,d]^2 .
$$
Here $h^2\in I^2$ and $[h,t]\in W$. Since $d^2\in B$ we have
$[t,d^2]=h^2[h,d]\in W$; squaring gives
$h^4=[h,d]^{-2}\in[I,d]^2$, since $h\in I\langle w\rangle$. Thus
$F_*(N)\le F_*(M)$, giving equality and a nonzero common descent.
This finishes the contradiction to (14), hence proves the bound.

### 5.6 Index eight without an order cap

If $[M:C]=8$, §2.1 and $L_M^0<Q_M$ give $H_M=C$,
$|Q_M|=8$, $|L_M^0|=4$. All the argument through
$[T:I]\le2$, $\Delta\le I$ in §5.5 is independent of size.
The three contradictions for $T=I$ are also independent of size.
Thus $[T:I]=2$, which still gives $|R|\ge16$; in fact $|C|\ge1024$
since $[\Delta:U]\ge4$ and $\Delta\le I$. Since $H_M=C$,
$H=B$, we have $j=2$, $F=T$, $L=B_D$, $X=T_0=I$, hence
$n=2$. Only the non-elementary S2-partial cell can survive at
this index by §5.3.

## 6. Residual split

All rows require **$|P|\ge32768$** and retain the original hypotheses and the L4b residual
$C^2=1$ or $C^2\not\le B^2$. The remaining necessary conditions
are (1), (2), (6), $Df(D)=N$, balanced nonempty exterior involutions,
and no elementary complement as in §2. The action quotient has
at least four central elements of order dividing two by §2.1.
For elementary $C$, either $|Q_M|=8$, $H_M>C$ and $|P|\ge65536$
by §5.3, or
$|Q_M|\ge16$ and $|P|\ge32768$ by §2.1.
In every open row $\Delta/U$
is noncyclic; either $\Lambda/U$ is noncyclic or $[\Lambda:U]=2$
with the extra restrictions in §5, **including class exactly three,
$|P|\ge32768$, and the two profiles (9)–(11)**. In particular exponent at most four
on $C$, or class above three, leaves only the noncyclic kernel layer.

| L4b cell | Extra conditions | Status |
|---|---|---|
| S4a | $j=4,\ [B:I]=4$ | **closed** by $U\not\le B$ |
| S2-full | $j=2,\ n=1,\ I=U,\ T_0/U$ noncyclic, $4\le k\le a$ | open |
| S2-partial | $j=2,\ n\ge2,\ U\le I,\ 1\le k\le a$ | open |
| S4b-full | $j=4,\ n=1,\ I=R,\ T_0/U$ noncyclic, $8\le k\le a$ | open |
| S4b-partial | $j=4,\ n\ge2,\ U\cap I=R,\ 2\le k\le a$ | open |

Exhaustiveness follows from $[B:I]=4a$, $I\le T_0\le T$, the two
possibilities for $j$, and the fact that all indices are powers of
two. In particular no small-order assumption or equality $D=FL$
has been inserted into a partial row. These are necessary tests, not
evidence for consistency or an isomorphism construction.

**Scope.** The cyclic arguments use the strict supplement $CD=M$,
the CD centralizer identities and (1). The last step of (5) and
§2.1 use $H_i\cap N=H$ and exterior tops, so they do not transfer
automatically to $b=1$. No transfer to the equal-weight plane or
the O6 line is asserted.

## 7. GAP checks

`lean/L5/o6strict_check.g`, GAP 4.16.1. The local tests separate
the hypotheses; they are not a search through witnesses.

* Nonabelian groups of orders 16 and 32 and sampled order-64 IDs
  7, 23, 39: 440 fixed-index tests, 12 binary-action tests,
  146 equal-maximal-weight restrictions, 111 line-top cuts, 800
  CD pair dualities, 100 product power/plane tests, 44 $w$ tests,
  36 class-at-most-three tests, 220 tests of the $D$-centralization
  step in (8), and 68 tests of the power correction in §3. An early
  test overclaimed centrality in the whole cyclic extension without
  the other kernel; only centralization of $D$ holds at that step.
  The proof of (8) also uses $C$, $M=CD$ and (7).
* Four explicit actions on $C_4\times C_8$ with kernel section
  of order 64 and lines of order 128 test §4.3. The control with
  all three derived-mod-centre indices equal to four gives power
  centralizer orders $(32,16,16)$. The other three controls have
  derived-mod-centre indices $(4,2,4),(4,4,2),(4,2,2)$ respectively.
  The controls check both formulas (10) and the local identities
  where $Q(N)=1$; the proof
  above handles nontrivial $Q(N)$ by (4) and the noncancellation
  argument, not by assuming a split or treating $Q(N)$ as intrinsic
  in $G_i$.
* A $C_{16}\times C_2$ control with inversion and a central twist
  has $|\Delta/U|=4$, kernel orders 64 and line orders 128. It gives
  third iterated Frattini orders $(1,2,2)$ as predicted by §3.
* An elementary module over $C_4\times C_2$ has four central
  fixed-image operators, their total image of rank four, and two
  length-three blocks. It tests §2.1 including removal of a
  fixed direct summand. It does not impose the strict-plane
  relations on two simultaneous kernels.
* An affine order-1024 control tests (13) with $[d^2,t]\ne1$
  and $[d^2,t^2]=1$. The computed square image has order four
  on both $B_D$ and $B$.
* Non-elementary abelian normal subgroups of nonabelian groups of
  orders 16 and 32 give 6,089 small power-image tests and 229,952
  tests of the $[t^2,d]$ correction in §5.5. There are 9,120
  order-four $h$ and 4,832 nonidentity $[t^2,d]$ among the tests.

All final assertions passed. No use is made of a listed do-not-cite
claim, nor of the incorrect L4b “repaired L4” or transfer paragraph.
