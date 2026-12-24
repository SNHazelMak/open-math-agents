# O6 strict plane — L7, uniform direction

**Partial proof, not a proof of `False`.** The main new device is an
intrinsic weighted fixed-space maximum on the two bottom actions. It
excludes a whole range of the strict-weight partial products in both
projections, in particular **all partial products with $n=2$ and $P$
not its own CD top**. A separate quadratic-action argument excludes
**$n=2,\ k=j/2$ also when $P$ is its own CD top**, including nonabelian
action groups. At the Pstrict boundary $a=n$ the bottom action must
split, and the same smallest $k$ is impossible for every $n$.
The last section gives the surviving cases. The full
products are not resolved by this method.

## 1. Inputs and notation

Take precisely `w.Branch 1 1`, `w.b = 2`, `w.Independent`,
`O6.planeStrict w`. I use the accepted reductions of
`L3/leaf_O6_draft.md` §§1,8, `L4b/leaf_O6_plane_s1_strict_review.md`
§§3,5, `L5/leaf_O6_plane_s1_strict_draft.md` §§1–6 and
`L6/leaf_O6_plane_s1_strict_b_draft.md` §§2–4, with their reviews.
The following records the inputs used, so the new proofs do not require
any proposed argument from an open section of a previous draft.

* $D=M\cap N$, $P=MN$, $P/D=(M/D)\times(N/D)=C_2^2\times C_4$.
  Odd means odd modulo $M$; $t\in N$ is odd. Write $G_i$ for the
  three overgroups of $N$. Use minimum-witness descent F13: a common
  nontrivial intrinsic subgroup in $D$ on the two kernels and the
  three overgroups is impossible.
* Write $H_X,K_X$ for the top and bottom of the Chermak–Delgado
  lattice in $X$, $m(X)$ for the maximum product of the orders of a
  commuting pair. Put $C=K_M$, $B=K_N$, $H=H_N$,
  $H_i=H_{G_i}$, $B_i=K_{G_i}$. All five maxima coincide with $m(P)$,
  and $m(P)=4m(D)$. Optimal partners remain mutual centralizers in
  $P$. In particular $H_M=C_P(C)$, $H=C_P(B)$. The bottoms are
  abelian and normal in $P$. We have $M=DC$, $[B:B_D]=2$ for
  $B_D=B\cap D$.
* The **full** centres $U=Z(M), W=Z(N), R=Z(P)=Z(G_i)$ are elementary,
  $U,W\le D$, $U\cap W=R$, $[U:R]=[W:R]=2$, $Z(D)=UW$.
  Here one needs L5 (1) for the full centres and L6_b §2 for $Z(D)$:
  the optimal pair $((H_M\cap D)W,(C\cap D)W)$ in $D$ puts $Z(D)$
  in $(C\cap D)W$, and $C\cap Z(D)\le U$ by $M=DC$. Odd elements
  move every $u\in U-R$ by the same nontrivial $z\in R$, even elements
  fix $U$. For $w\in W-R$ the three exterior directions move $w$ by
  the three nonzero vectors $z_i$ of a central plane $Z$; $C_P(w)=N$.
* $G_i=NH_i$, $H_i\cap N=H$, $B=B_iW$, $B_i\cap W=R$. Each $B_i$
  is normal in $P$ of index two in $B$. For $h_i\in H_i-H$ its
  action on $B$ has difference $z_i\lambda_i$, with $\ker\lambda_i=B_i$.
  In particular $[B,N]\le\bigcap B_i$. A useful detail is that
  **at least two $h_i$ can be chosen in $M$**. If $H$ projects onto
  $N/D$ this is immediate. Otherwise $H$ is even, so $U\le B$;
  an odd $h_i$ would give $z_i=z$ by evaluating on $u$. At most one
  can do this. The other two can be adjusted into $M$ using $H$,
  which projects onto the order-two subgroup of $N/D$.

Use the following normal subgroups and indices:

$$
\begin{gathered}
 F=H_M\cap D,\quad L=H\cap D,\quad X=F\cap L,\quad
 I=C\cap B,\quad T=C\cap D,\quad T_0=C\cap H,\quad B_0=B\cap H_M,\\
 j=[H:L]\in\{2,4\},\quad a=[T:I],\quad k=[T_0:I]=[B_0:I],
 \quad n=[D:FL],\quad h=[I:I\cap U].
\end{gathered}
$$

Here $I\cap W=R$, since $P=CN$. Also $U\le T_0$ since $B$ is even;
$I\cap U=U$ for $j=2$, $I\cap U=R$ for $j=4$ by the action of $H$.
The L5 §5 CD product identities give

$$
 [C:I]=[B:I]=4a,\quad [F:X]=a,\quad [L:X]=4a/j,\quad
 [M:H_M]=[N:H]=4an/j.
 \tag{1}
$$

In particular $j/2\le k\le a$; $j=4,\ [B:I]=4$ is excluded.
The optimal pair $(H_M H,I)$ in $P$ has $H_MH\cap D=FL$:
if a product of an $H_M$ and an $H$ element lies in $D$, both
factors are in $D$. Thus $[P:H_MH]=4n/j$ and

$$
 \frac{m(P)}{|P||R|}=\frac{j|I|}{4n|R|}=\frac{h}{n}\ge1.
 \tag{2}
$$

This uses the weight calculation accepted in the non-b L6 review.
There is no bound $n\mid4$. Call equality **Ptop**, strict inequality
**Pstrict**. In Ptop also $m(D)=|D||UW|$ and $|T|^2\le|D||R|$ by
applying the ambient bound to $C$. For $n=1$, $I$ centralizes
$FL=D$ and $C$, hence $h=1$: both full rows are Ptop.
For $j=2$ even in the full row $HF$ is only $DH$, of index **two**
in $N$; we do not use $N=HF$ there or import L5 (12).

## 2. Intrinsic action comparisons

Write $Q_X=X/H_X$ acting faithfully on $K_X$. In a kernel, for
every nontrivial $J\le Q_X$,

$$
 [K_X:C_{K_X}(J)]\ \ge\ 2|J|.
 \tag{3}
$$

Indeed the preimage of $J$ and the indicated fixed group commute;
an optimal pair is impossible strictly above the top. In particular
every nonidentity operator has fixed index at least four. The
isomorphism $M\simeq N$ transports the action pairs. The natural
identification $Q_N\simeq Q_{G_i}$ preserves all fixed indices:
for $J\le Q_N$,

$$
 C_B(J)=C_{B_i}(J)W,\qquad
 [B,J]=[B_i,J],\qquad
 [C_B(J),N]=[C_{B_i}(J),G_i]
 \tag{4}
$$

where the last equality uses $H_i$ centralizing $B_i$, and in
commutators with $J$ we use its preimage. Thus a selection of
subgroups of $Q_X$ intrinsic to the action and unchanged by this
line comparison yields intrinsic commutator subgroups for descent.
In particular

$$
 [K_X,Q_X']=[K_X,X']
 \tag{5}
$$

is such a rule. For a fixed-space selection $J$ normal in $Q_X$ the
last commutator in (4) is nontrivial if the fixed group is larger
than the centre. The resulting common group, whenever equality
between the kernels is shown, is in $D$ by $P'\le D$.

We use the following already proved constraints. Set

$$
 E_X/H_X=\{q\in Z(Q_X):[K_X,q]\le Z(X)\},\quad
 V_X=C_{K_X}(E_X),\quad J_X=[V_X,X],\qquad
 \Lambda=U C^2[C,M],\quad\Delta=U C^2[C,P].
$$

By L5 §2.1 and L6_b §§2–3, $4\le[E_M:H_M]<|Q_M|$,
$\Lambda\le V_M$, $J_M\ne J_N$, and $\Lambda/U$ and $\Delta/U$
are noncyclic. In particular the L5 cyclic exclusions are supplemented
by the L6_b §2 second-centre contradiction at $[\Lambda:U]=2$.
The rule $E$ agrees on $N$ and its lines under (4), since
$[B,N]\cap W\le R$. We retain the full L6_b §2 obstruction:
with $A=\Phi(D)$ the three conditions $N'\le AW$, $A\cap UW\le R$,
and $t^2\in Z_2(N)$ for some odd $t\in N$ cannot hold simultaneously.

Two elementary centralizer formulas are useful:

$$
 C_C(B_D)=T_0,\qquad C_B(T)=B_0W\quad(a>k).
 \tag{6}
$$

For the first, fixing $w$ puts the element in $T\le N$; fixing
$B_D$ then forces it to fix $B$ by (3). For the second, $TH/H$
has order $a/k>1$ and $[B:B_0W]=2a/k$, so use (3).
If $Q_M$ is abelian then $B_D H_M\le E_M$:
$[P,N]\le H$ since $[H_i,N]\le H$ and $N/H$ is abelian. Thus $B_D$
fixes $[C,M]=[C,D]\le H$, and its operators commute with those of
$M$, so their differences are fixed by $M$. This is the abelian
calculation of L6_b §3, not an assertion for general partial rows.

One more useful observation, valid without an abelian quotient, is

$$
 x\in[B,N]\quad\Longrightarrow\quad
 \{[x,m]:m\in M\}=\{[x,d]:d\in D\}.
 \tag{7}
$$

Indeed $x$ is fixed by both of the adjusted exterior $h_i$ in §1.
They generate $M$ modulo $D$, so $M=C_M(x)D$. In particular if
$x\in[B,N]\cap D$ and the right hand side is in a line, then
$x\in H_M$ by (3) on $C$. This tests actual elements of $[B,N]$,
not arbitrary elements of $B$.

One immediate order improvement is worth recording: **in Ptop,
$|Q_M|\ge16$**, even if $H_M>C$. Indeed (1) gives $[C:U]=2|Q_M|$
there. But $[C:V_M]\ge2[E_M:H_M]\ge8$ by (3) and $[V_M:U]\ge4$
by the noncyclicity of $\Lambda/U$. This concerns the action index,
not just the previously excluded $[M:C]=8$.

## 3. A weighted fixed-space maximum (both partial rows)

**Theorem 1.** In every partial row with $a>1$ one must have

$$
 (h/n)^{\log_2 a}\ \le\ n .
 \tag{8}
$$

In particular Pstrict requires $a\le n$, with $h=2n$ if $a=n$.
The argument is uniform in $k$.

For a positive real $\epsilon$ use the intrinsic score on **all**
subgroups of the action quotient

$$
 \sigma_X(J)=\frac{|J|^{1+\epsilon}}{[K_X:C_{K_X}(J)]}.
$$

It has a unique greatest maximizer $Y_X$: the product of two scores
is at most the product of the scores of the intersection and join.
Indeed the join contains the product set, its fixed group is the
intersection of the fixed groups, and the fixed group of the
intersection contains their product. Thus maximizers are closed
under joins. This works also when restricted to a subgroup of the
action quotient. The greatest maximizer of a restriction is contained
in the global greatest maximizer: compare the two by the same
inequality, using restricted maximality on the intersection. By (4)
the line and $N$ maximizers agree.

Call $A_0\le Q_X$ tight if its fixed index is $2|A_0|$. If
$|A_0|^\epsilon\ge2$, then $A_0\le Y_X$: its score is at least
one and dominates all its subgroups by (3). Compare with the global
maximizer as before. There are two useful tight subgroups:

$$
 A_M=H_M L/H_M,\quad |A_M|=4a/j,\quad C_C(A_M)=IU;
 \qquad
 S_N=HF/H,\quad |S_N|=a,\quad C_B(S_N)=IW.
 \tag{9}
$$

Indeed the right hand fixed spaces are contained in the actual ones
and give index exactly twice the indicated order, so (3) suffices.
Both subgroups are nontrivial here. In $Q_M$ we have $D$ surjecting
with kernel $F$ and preimage $FL$ for $A_M$; in $Q_N$ it surjects
onto $Q_0=DH/H$ with kernel $L$ and preimage $FL$ for $S_N$.
Consequently the overgroups of $A_M$ in $Q_M$ and of $S_N$ in
$Q_0$ are identified via the same subgroups $FL\le D_1\le D$.
The corresponding fixed spaces are

$$
 C_I(D_1)U,\qquad C_I(D_1)W.
 \tag{10}
$$

Their indices relative to the fixed spaces in (9) are both
$[I:C_I(D_1)]$ since $D$ fixes $U,W$. Hence the two scores
relative to the corresponding starting scores agree at every step.

Suppose (8) fails, and take $\epsilon=1/\log_2 a$. Both tight
subgroups are absorbed, including $S_N$ in the restricted maximizer
on $Q_0$. Also

$$
 \sigma_M(Q_M)/\sigma_M(A_M)=n^{1+\epsilon}/h<1.
$$

Thus $Y_M$ is proper and $V=C_C(Y_M)$ is strictly larger than
$U$: the full group would otherwise have a higher score. Let
$V'=C_B(Y_N)$. The greatest restricted maximizer on $Q_0$ corresponds
to $Y_M$ by (10), hence $V'\le C_I(D_1)W$ with $V=C_I(D_1)U$.
The two actual fixed groups have equal order by kernel isomorphism.

* If $j=4$, $Q_0=Q_N$, and $V'=C_I(D_1)W$. Thus
  $[V,M]=[C_I(D_1),D]=[V',N]$ since $C$ centralizes $V$,
  $H$ centralizes $V'$, and $N=DH$.
* If $j=2$, the restricted fixed group is $VW$, twice the order of
  $V'$. So $Y_N$ cannot be contained in $Q_0$ (or it would be the
  restricted maximizer). Its preimage contains an odd element $g$.
  Thus $V'=W(V'\cap V)$, and $V'\cap V$ has index two in $V$
  and misses $U-R$. Hence $V=U(V'\cap V)$.
  As $g$ fixes $V'$ and $N=D\langle g\rangle$,
  $[V,M]=[V'\cap V,D]=[V',N]$.

Either equality is a nontrivial common intrinsic descent by (4).
This proves (8).

## 4. The boundary $n=2$, Pstrict

**Theorem 2.** Both Pstrict rows require $n\ge4$.

For $n=2$ the only case not covered by (8) has $a=2$, $h=4$,
$j=2$. Indeed $|Q_M|\ge8$ excludes $a=1$ and also $a=2,j=4$.
Now $|Q_M|=8$, its centre has order at least four, so it is abelian.
$[E_M:H_M]=4$ and $[C:U]=32$. By (3), $\Lambda\le V_M$ and
$[\Lambda:U]\ge4$, we get $V_M=\Lambda$ of order $4|U|$.
The group $E_M/H_M$ is tight of order four and equals $A_M$ in
(9): two distinct tight subgroups of order four have nontrivial
intersection, so (3) and the join inequality at $\epsilon=0$
force their join tight, whereas $Q_M$ is not tight. Thus $V_M=I$.

Write $A'=E_N/H$ and $I'=V_N=WB^2[B,N]$. If $S_N\le A'$ then
$I'\le IW$. If $A'=Q_0$, $I'$ centralizes $D$, hence $I'\le UW$
since $C_I(D)=U$, impossible by size. Otherwise $A'$ has an odd
lift and the $j=2$ argument at the end of Theorem 1 gives descent.

If $S_N\not\le A'$ then $Q_N=A'S_N$ and $I'\cap IW=W$.
The orders now give $B=I'\,(IW)$: $[I':W]=4$, $[IW:W]=8$,
$[B:W]=32$. On $IW$ the subgroup $S_N$ is trivial and $A'$ has
central elementary differences, so $(IW)^2\le W$ and
$[IW,N]\le W$. Consequently

$$
 I'/W=(I'/W)^2[I'/W,N].
$$

This is impossible for a nontrivial abelian 2-group under a 2-group
action: on the nonzero elementary quotient modulo squares there is
a nonzero fixed linear functional (orbit counting on the dual),
annihilating all differences. This proves Theorem 2.

## 5. The smallest $k$ at $n=2$, including Ptop

**Theorem 3.** Neither projection admits $n=2,\ k=j/2$.

It suffices by Theorem 2 to consider $h=2$. Put $d=a/k$, so that
$|Q_M|=|Q_N|=4d$, $d\ge2$. Now $T_0=IU$, $|B_0|=k|I|$,
and $[B_0W:W]=4$. In $Q_M$ the abelian normal subgroup

$$
 A=H_M B_D/H_M
$$

has order $2d$ by (1), hence index two. Its fixed space is $IU$ by
(6), of index $4d$ in $C$, and $[C,A]\le I\le IU$.
The quotient cannot be abelian: otherwise $A\le E_M/H_M$ by §2,
so $\Lambda\le V_M\le IU$ contrary to $[IU:U]=2$.
In particular $d\ge4$ since $|Z(Q_M)|\ge4$.

Call an index-two subgroup of $Q_X$ eligible if it is abelian,
has fixed index $4d$ on the bottom, and has differences contained
in its fixed group. These conditions transfer exactly to the lines
by (4) (differences already lie in each $B_i$); the action quotient
is the same. There is at least one eligible $A'\le Q_N$ since $A$
is eligible. For each such $A'$ put $I'=C_B(A')$.
Then $[I':W]=2$, $[B,A']\le I'$. Define the two lines

$$
 Y=[I,D],\qquad Y'=[I',N].
$$

Indeed $I$ is fixed by $FL$, $[D:FL]=2$, and
$[I:C_I(D)]=h=2$; use the difference on $I$ of a generator of
$D/FL$. The same argument applies to $I'$ using $Q_N/A'$.
These lines are central in $D$ and $N$ respectively.

The basic comparison is

$$
 1\ne [C,Q_M']=[C,[B_D,D]] .
 \tag{11}
$$

In fact $Q_M$ is the image of $D$, its quotient by the abelian $A$
is cyclic, and $Q_M'=[A,Q_M]$: modulo this last subgroup the group
is cyclic modulo a central subgroup. Faithfulness gives nontriviality.
Thus if $[B_D,D]\le IW$ we have a contradiction at once by (7),
since $[IW,D]=Y$. More generally, if $[B_D,D]\le II'W$, then (7)
gives $[C,Q_M']\le YY'$, and this must be a plane equal to $YY'$
by (3) and (11). If also $[B,Q_N']\le YY'$, (5) gives descent.

### 5.1. The subgroup $T H/H$ must lie in every eligible $A'$

Write $T'=TH/H$, of order $d$. Suppose $T'\not\le A'$. Then
$Q_N=A'T'$ and $Q_0=(A'\cap Q_0)T'$ because $T'\le Q_0$.
On $B$ the differences of $T'$ land in $I$, and those of $A'$
in $I'$, so $[B,N]\le II'$ and the plane conclusion of (11)
applies. Here $I'$ is $N$-normal as a fixed group of a normal
subgroup; both factors are in $B$.

If $Q_0$ is nonabelian, its derived group is generated normally by
the mixed commutators of $T'$ with $A'\cap Q_0$ (both factors are
abelian). Their action on $B$ has differences in $YY'$: the two
orders of multiplying differences give images in
$[I,D]=Y$ and $[I',T]\le Y'$. Indeed the operators commute modulo
$YY'$, which is $D$-invariant. Thus
$1\ne[B,Q_0']\le YY'$; it is the whole plane by (3). Since
$[B,Q_N']$ has order four by isomorphism and (11), this gives
the forbidden equality.

If $Q_0$ is abelian, the operators of $D$ commute with those of
$T$ on $B$. Therefore $[[B_D,D],T]\le[[B,T],D]\le Y$ by commuting
the two differences. Choose $x\in[B_D,D]$ not centralizing $C$,
possible by (11), and write $x=i i'$ with $i\in I,\ i'\in I'$.
Then $i'\notin W$ by (7), or $[x,D]$ would lie in $Y$. Since
$Q_N=A'T'$, $[i',T]=Y'$. But $T$ fixes $I$, so $Y'\le Y$,
contrary to the plane conclusion. This proves the containment.

### 5.2. The remaining eligible subgroups

By (6), every $I'$ lies in $B_0W$.

If $j=2$, $B_0=I$. There cannot be two distinct eligible subgroups
$A'_1,A'_2$: their join is $Q_N$, so $[B,N]\le I'_1 I'_2\le IW$,
contrary to (11) and (7). The unique $A'$ cannot be $Q_0$ either,
since then $[B_D,D]\le I'\le IW$. Hence there is an odd lift
centralizing $I'$. As before $I'=W(I'\cap I)$ and
$I=U(I'\cap I)$, giving $[I,D]=[I',N]$. Uniqueness transfers
to $M$ and to each line, so this is a nonzero common intrinsic
subgroup by (4) applied to the unique eligible fixed group $IU=I$
in $M$ and $I'$ in $N$.

If $j=4$, $S_N=HF/H$ also has index two. Suppose $A'\ne S_N$.
The two generate $Q_N$, so $I'\cap IW=W$ by (9), and
$I'\,(IW)=B_0W$ by orders. Moreover $T'$ centralizes both since
$T'\le A'$ and $F$ centralizes $T$. Its differences lie in
$I\cap I'\le W$ (use $T'\le A'$), so it fixes $[B,N]$ pointwise
by commuting operators. Therefore

$$
 [B,N]\le C_B(T')=B_0W=I' I W,\qquad
 [B,Q_N']\le[B,N,N]\le[I' I W,N]=Y'Y.
$$

The second inclusion follows because all operators commute modulo
$[B,N,N]$; $[I,N]=[I,D]$ uses $N=DH$ here. Again (11) gives
descent. Thus the only eligible subgroup in $N$ is $S_N$, with
fixed group $IW$. The unique one in $M$ fixes $IU$.
$[IU,M]=[I,D]=[IW,N]$ gives the same intrinsic contradiction by
(4). This proves Theorem 3.

## 6. The Pstrict boundary $a=n$

**Theorem 4.** Suppose $h>n=a\ge2$. Then $h=2n$, $[C,B]\le R$,
and $k>j/2$. There are complementary normal subgroups of $Q_N$
of orders $4a/j$ and $a$ whose fixed groups multiply to $B$.

Indeed (8) gives $h=2n$. Use again $\epsilon=1/\log_2 a$.
Now $\sigma_M(A_M)=\sigma_M(Q_M)$. If the maximum were strictly
larger, the descent in Theorem 1 would still apply: both starting
subgroups are absorbed, and the greatest maximizer for $M$ is proper.
Hence **there is no tight subgroup larger than $p=4a/j$** in either
kernel. Two tight subgroups with nontrivial intersection have tight
join, by (3) and the score inequality with exponent $\epsilon=0$.

Consider the normal tight subgroups $A'$ of order $p$ in $Q_N$;
they exist by transport of $A_M$. Write $I'=C_B(A')$. For $j=2$
the subgroup $A'$ is unique: two of this order in a group of order
$pa$ intersect in order at least two. If $A'$ meets $S_N$
nontrivially it must therefore contain $S_N$, by the tight join.
It cannot then be contained in $Q_0$: under (10) this would give
a tight subgroup of order $2p$ in $Q_M$. Hence it has an odd
lift; $I'\le IW$, and $I=U(I'\cap I)$, $I'=W(I'\cap I)$ by the
same argument as in Theorem 1. Since the unique normal tight
subgroup of order $p$ in $M$ fixes $I$, (4) gives descent.
Thus $A'\cap S_N=1$.

For $j=4$ we may also impose an extra intrinsic selection condition
on the normal tight subgroups of order $p$, provided it is preserved
by (4) and $A_M$ satisfies it. At least one selected $A'$ differs
from $S_N$: otherwise the selection would be unique, fixing $IW$
in $N$ and $IU$ in $M$, and (4) again gives descent through $[I,D]$.
This $A'$ is disjoint from $S_N$ by the tight join.

In either case $Q_N=A'\times S_N$. We have $I'\cap IW=W$ and
$B=I'\,(IW)$ by orders: $[I':W]=h=2a=[B:IW]$. Also $I'$ is
normal in $P$, since it is normal in $N$ and every exterior top
lift moves $B$ only by values in $Z\le W$. Hence $[I',C]\le
I'\cap I=R$. Since $C$ centralizes $I$ and $[C,W]\le R$ this proves
$[C,B]\le R$, so $C^2\le T_0$ and $B^2\le B_0$ by bilinearity.

Now select the complementary $A'$ again, with the extra condition
on a normal tight subgroup $J$ of order $p$ in the action on $K_X$:
writing $V=C_{K_X}(J)$, impose

$$
 [V K_X^2[K_X,J]:V]\le 2k/j.
$$

This is preserved on lines by (4) and $B^2=B_i^2$. It holds for
$A_M$ since $[C,L]\le C\cap H=T_0$, $C^2\le T_0$ and
$[T_0:IU]=2k/j$. For $j=2$ the unique $A'$ therefore satisfies it
automatically. In $N$ the $IW$ component contributes
$(IW)^2[B,A']$ modulo $W$ of order at most $2k/j$: this subgroup
lies in $IW$ and $I'\cap IW=W$. The other component contributes
$I'^2[B,S_N]$ inside $I'\cap B_0$, since $S_N$ fixes $IW$,
$[B,F]\le B_0$ and $B^2\le B_0$. Its image modulo $W$ has size
at most $k$ since $I'\cap I=R$ and $[B_0:I]=k$. Therefore

$$
 4\le [\Lambda:U]=[W B^2[B,N]:W]\le 2k^2/j .
$$

This excludes $k=j/2$ as claimed.

## 7. GAP screens

`L7/o6strict_quadratic.g`, GAP 4.16.1, tests local identities,
not a small-order witness search. Orders 16,32 and sampled 64 gave
1,720 fixed-group and mixed-action checks (1,089 noncentral fixed
groups, 397 nontrivial intersections in the action quotient, 11
nontrivial mixed sums, 8 nontrivial mixed commutator images);
516 line comparisons, 492 with nontrivial fixed-group commutators.
A unitriangular order-64 control checks a noncommuting mixed pair.
An initial control asked for the noncentral fixed line on the wrong
one of the two directions; it was corrected to the subgroup generated
modulo the last-column module by the $(2,3)$ and $(1,3)$ transvections.
The final run passed. The second screen reported
`[3318,6,60,63,3690,1938]`: slope joins, proper nontrivial
maximizers, ties, tight absorptions, fixed-space restrictions and
cyclic-complement derived identities, respectively. This samples
normal subgroups; the proof of Theorem 1 uses all subgroups.
The final complementary-action screen gave `[964,4,802]`: 964
fixed-product decompositions, four with a power or commutator term
outside the joint fixed group, and 802 with non-elementary bottom.

## 8. Residual cells and witness constraints

In the following table all indices are powers of two, $j/2\le k\le a$,
and $h=[I:U]$ for $j=2$, $h=[I:R]$ for $j=4$.

| open row | necessary conditions |
|---|---|
| S2-full | $j=2,\ n=1,\ I=U,\ k\ge8,\ \lvert P\rvert\ge2^{21}$ |
| S4b-full | $j=4,\ n=1,\ I=R,\ k\ge16,\ V_M<T_0,\ \lvert P\rvert\ge2^{23}$ |
| S2-partial.Ptop | $j=2,\ h=n\ge2,\ an\ge8$; at $n=2$ require $k\ge2$ |
| S4b-partial.Ptop | $j=4,\ h=n\ge2,\ an\ge16$; at $n=2$ require $k\ge4$ |
| S2-partial.Pstrict | $j=2,\ n\ge4,\ h\ge2n,\ (h/n)^{\log_2 a}\le n$ |
| S4b-partial.Pstrict | $j=4,\ n\ge4,\ h\ge2n,\ (h/n)^{\log_2 a}\le n$ |

For $a=1$ the last inequality is vacuous. In both Pstrict rows, if
$a=n$ also require $h=2n$, $k>j/2$ and the split action and bounds
of Theorem 4. Retain (1)–(7) and all
prior tests, in particular $|R|\ge8$, $|C|\ge512$, $[M:C]\ge16$,
$|P|\ge32768$ ($\ge65536$ for $j=4$), no elementary complement
to $B$ in $N$, $C^2=1$ or $C^2\not\le B^2$, nonempty balanced
exterior involutions, and L5 §5 (6) and $Df(D)=N$ for every kernel
isomorphism $f$. Both full rows retain noncyclic $T_0/U$ and the
L6_b §4 bounds. Retain L6_b §3's abelian-action and fixed-bottom
tests even outside Theorem 3, and §2's second-centre obstruction.
These include $H_M=C,\ Q_M$ abelian forcing $n\ge4$ in the S2
partial row. No existence for any surviving row is claimed.
