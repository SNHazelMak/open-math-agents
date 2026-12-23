# O4: construction log

No witness in ten GAP evaluations. Best: `yes_leaf_O4/cand_10.g`
(93.57142857, also on the intended marking). The NO-side arguments
below are proposed proof sketches for review, not Lean-checked results.

## Shape before search

Work in the non-escaping minimum branch. Write $D=M\cap N$ and use
$H_X,K_X$ for the greatest and least Chermak–Delgado members (not the
maximal subgroup over $M$). Pick $x,y\in H_M$ projecting to a basis
of $P/N$ and $t\in N$ projecting to a generator of $N/D$. Then
$P=\langle D,x,y,t\rangle$, $M=\langle D,x,y\rangle$, $N=\langle D,t\rangle$;
$x^2,y^2,t^4$ and all cross commutators belong to $D$.

Put $R=\Omega_1Z(P)$, $U=\Omega_1Z(M)$, $W=\Omega_1Z(N)$.
Since $r=d=s=1$, $S=\Omega_1Z(D)=UW=R\oplus\langle u,w\rangle$
with $u\in U$, $w\in W$. On $S$ the only nontrivial generator
commutators are $[u,t]=z\ne1$, $[w,x]=a$, $[w,y]=b$, with $z,a,b\in R$
and $a,b$ independent (no nonzero direction fixes $w$).
In particular $S\le Z_2(P)$ and $|R|\ge4$.

The condition $b=1$ on CD indices means $H_{G_i}=H_N$, hence
$K_{G_i}=K_N$ by equal weights, and $m(P)=m(N)=m(M)$ by c4/test1 H2.1–2.
In **every** nonzero direction, every lift must move $K_N$ with fixed
index at least four: adjoining the lift to $H_N$ and pairing with its
fixed subgroup on $K_N$ would otherwise match or exceed the optimum.
H2.4–5 gives two targets: equal weight already in $D$, or
$m(P)=4m(D)$ with $K_M$ surjecting onto the plane and $K_N$ projecting
onto the involution in $N/D$. In the latter one may take $x,y\in K_M$,
so they commute and $[K_M,N]\le K_M\cap D$.

## A size obstruction for the equal-weight construction

Here is a partial NO lemma, independent of the evaluator. In O4 with
$m(D)=m(P)$ a minimum witness has **order at least 32768**.
Put $q=[H_M:H_D]$, $A=H_D,C=K_D,I=K_M\cap K_N$,
$F=H_M\cap D,L=H_N\cap D$. Since the weights coincide,
$A\le H_M,H_N$ and $K_M,K_N\le C$. Combine the two optimal pairs
in $P$: $(H_M\cap H_N,K_MK_N)$ lies in $D$ and is optimal there,
so it must be $(A,C)$. In particular

$$[H_M:A]=[H_N:A]=[C:K_M]=[C:K_N]=[K_M:I]=[K_N:I]=q.$$

Here $q\ge4$ by the plane projection. Also $F\cap L=A$, so
$[D:A]\ge(q/4)^2$, $|C|=q^2|I|$, and $R\le I$. Thus $q\ge8$
already gives $|D|\ge1024$. Equality here could only occur for
$q=8$, $A=C$, $I=R$ of order four and both full projections.

### Excluding this $q=8$ equality

Suppose $|D|=1024$ in the equality configuration just described.
Then $C$ is abelian of order 256, $|K_M|=|K_N|=32$, $D/C$ is the
product of the disjoint normal order-two subgroups $F/C,L/C$. Choose
$j\in F\setminus C$ and $\ell\in L\setminus C$. They respectively
generate $N/H_N$ and $M/H_M$, both of order two. In particular
$P=H_M H_N$ by orders. Every $g\in H_M\setminus C$ has fixed
index at least four on $K_N$: use the line weight argument for
$g\notin D$, and greatestness of $H_N$ for $g\in F\setminus C$.
The fixed subgroup of $j$ is exactly $W$ since $j$ fixes $W$ of
order eight. Similarly $\ell$ has fixed subgroup $U$ on $K_M$.

Write $J=[K_N,j]$. This is isomorphic to $K_N/W$ via $j-1$, has
order four, and is $P$-normal since it equals $[K_N,N]$.
We first show that $H_M/C$ is elementary in both possible cases.

1. Suppose $K_N/W$ is elementary. Then $K_N^2\le W$, and in fact
   $K_N^2\le R$: a $P$-normal subgroup of $W$ containing a vector
   outside $R$ contains both independent commutators with $H_M$
   and has order at least eight, whereas $|K_N^2|\le4$.
   If $j$ acts nontrivially on $K_N/W$, its action generates the
   whole image of $H_M$ there, since a Sylow 2-subgroup of
   $\mathrm{GL}_2(2)$ has order two. Every $g$ in the kernel of this
   action centralizes $J$: $g$ commutes with $j$ on $K_N$ because
   $F/C$ is normal of order two, and $(g-1)K_N\le W$.
   Also $j$ inverts $J$, hence fixes it. So $J$ is fixed by $H_M$,
   putting it in $I$, contrary to nontrivial action modulo $W$.
   Therefore $J\le W$, and normality gives $J=R$.
   No $g\in H_M$ can have $g^2\in jC$: its action on the three-space
   $K_N/R$ would square to the identity, so $g-1$ there has rank
   at most one. Consequently $(g-1)^2$ on $K_N$ has image of size
   at most two since $g$ fixes $R$. But $2(g-1)K_N=0$ since
   $2K_N\le R$, so this image would be $J$. This proves the claim.
   Moreover some $g\in H_M\setminus D$ acts trivially on $K_N/W$
   by the image bound. Its difference has image in $W$ and is
   fixed by $g$ since $g$ acts involutorily and $W$ has exponent
   two. Thus $[K_N,g]\le R$. For its line $[K_N,G_v]=R$; the same
   holds on every line by isomorphism, since $K_{G_v}=K_N$ and
   $[K_N,N]=R$. In particular $[K_N,H_M]\le R$.
2. Suppose $K_N/W$ is cyclic. Now $j$ must invert the cyclic quotient
   since otherwise $J$ would be elementary. Again no square in
   $H_M$ can be in $jC$, by the order-two automorphism group of
   this quotient. If $bW$ generates it, $[b,j]$ generates $J$ and
   equals $b^{-2}$ times a member of $W$, forcing $|b|=8$. Hence
   $K_N\simeq K_M\simeq C_8\times C_2^2$ and $\Omega_1(K_N)=W$.

Now $M/C$ is elementary, since $H_M/C$ is elementary and $L/C$ is
a further normal line. $N/C$ is not, by its cyclic quotient.
Thus any kernel isomorphism $f$ moves $C$. Put $E_M=f^{-1}(C)$,
$E_N=f(C)$; these are abelian CD members of their respective
kernels. Both indices $[C:C\cap E_X]$ are the same number $m>1$,
also equal to $[CE_X:C]$. They divide eight. The fixed-index bound
excludes $m=2$ since an exterior element of $E_M$ (outside $C$)
would centralize $C\cap E_M$, hence fix a subgroup of index at
most two in $K_N$.

If $m=8$, $H_M=C E_M$ and $H_N=C E_N$, with
$C\cap E_X=K_X$ by orders and centralizer duality. Thus
$K_M/I\simeq C/K_N\simeq H_N/E_N\simeq H_M/C$ is elementary.
This excludes case 2 since $I$ has exponent two. In case 1,
$K_N/I$ too is elementary, whereas
$K_N/I\simeq C/K_M\simeq H_M/E_M\simeq H_N/C$ maps onto $C_4$.

It remains that $m=4$.

* In case 1 the commutator pairing of $H_M/C$ against $K_N/R$
  takes values in $R$. Both input spaces have dimension three.
  Every nonzero first input has rank two by the fixed-index bound.
  Thus exactly seven pairs of nonzero inputs commute, one per
  nonzero first input. Every nonzero second input has a nonzero
  kernel by dimensions, hence exactly one nonzero vector there.
  But $E_MC/C$ is a plane and $K_N\cap E_M$ has order eight
  (use $K_M\le E_M$ and $C=K_M K_N$). This gives a nonzero
  second input commuting with a plane, impossible.
* In case 2 put $Y=E_M\cap K_N$, again of order eight and containing
  $R$. It is not $W$, since the plane $E_MC/C$ includes a direction
  outside $F/C$ moving $w$. Therefore $Y$ contains an element of
  order four outside $W$, of the form $b^2 w_0$ with $w_0\in W$.
  The plane contains a nonzero direction acting trivially on
  $K_N/W$, which cannot be $jC$; choose a lift in $E_M$.
  It fixes $b^2$ since it changes $b$ by an involution, and fixes
  $b^2w_0$ by abelianness. Hence $w_0\in R$ and $b^2\in Y$.
  Now $E_N C/C\simeq C/(C\cap E_M)\simeq K_N/Y$ is an elementary
  plane, so contains $L/C$ by the cyclic projection. Thus
  $E_N\cap K_M$ is fixed by $\ell$ and equals $U$ by order.
  Compare the squares of $C\cap E_M=K_M Y$ and
  $C\cap E_N=K_N U$, which are isomorphic by $f$. Their orders are
  $|K_M^2 K_N^4|$ and $|K_N^2|=4$. This forces $K_N^4\le K_M^2$,
  so $K_N^4=K_M^4$ since $K_M^2$ is cyclic of order four.
  This common nontrivial line descends via $K_X^4$ in kernels
  and overgroups, a contradiction.

### The remaining $q=4$ case

Suppose now $q=4$. Then $F=A$. By c4/test1 H2.1 no intermediate
optimum can occur in $[A,H_M]$: it would project to a line.
By the equal-length and cover arguments in H2.3 (which require equal
weights and index four, not $s\ge2$), both $H_X/A$ and $C/K_X$
for $X=M,N$ are elementary planes. Each nonidentity direction acts
on $C$ with fixed kernel $K_X$ and image in $K_X$ under subtraction
of the identity. Hence $[H_M,C]=[H_M,K_N]\le I$, and symmetrically
for $N$, by normality. $H_N$ cannot be inside $D$ since its dual is
inside $D$ and $H_N>A$; its projection therefore has order two.
So $S\le K_N$ (the even power of $t$ centralizes $S$), $U\le I$,
and $[L:A]=2$. The following details avoid assuming $C$ elementary.

* If $I=U$, $D$ fixes $IW$ pointwise, an index-two subgroup of
  $K_N$. Thus $D=L$, since an element of $D\setminus H_N$ with this
  property would enlarge the top optimum in $N$.
* Suppose $D=L$. Then $N/H_N$ has order two and $t^2,\ell$ span
  $H_N/A$ for $\ell\in L\setminus A$. On $K_M$ the two endomorphisms
  $B=\ell-1$ and $E=t^2-1$ both induce injections $K_M/I\to U$:
  their images are elementary in $I$, and $I$ is fixed by $D$ and
  $H_M$, hence $\Omega_1(I)=U$. Both commute with $t$ since
  $L/A$ is normal of order two in $N/A$. Their sum is the difference
  for $t^2\ell$ and is again injective on the plane. If $t-1$ acts
  nontrivially on $K_M/I$, take a nonzero vector in its image.
  Both injections send it to the unique nonzero element of
  $(t-1)U$, impossible. Hence $t$ acts trivially on $K_M/I$.
  Write $T=t-1$ on $K_M$. Then $T(K_M)\le I$, $2K_M\le I$,
  and $E(K_M)=T((t+1)K_M)\le T(I)$.
  If $I=U$, this has size at most two, impossible. Thus $|I|\ge16$.
* Still with $D=L$, we have $Z(M)=I$: the fixed subgroup on $K_M$
  of $\ell$ is $I$, and $M=H_M D$. Therefore $J_0=Z(N)$ has
  index four in $K_N$. But $[I:I\cap J_0]=|T(I)|\ge4$, so
  $K_N=IJ_0$ and $T(I)=E(K_M)$ is a plane in $R$ (fixed by $t$
  since $t$ acts trivially on $K_M/I$). Also $B(K_M)\le R$ for
  the same reason. Every $x_v\in H_M$ lifting a nonzero direction
  has $[K_N,x_v]\le R$: the image lies in $\Omega_1(I)=U$ and is
  fixed by $t$ since $t$ acts trivially on $K_N/I$, with
  $[x_v,t]\in A$ centralizing $C$. If $|R|=4$ this gives
  $[K_M,M]=[K_N,N]=[K_{G_v},G_v]=R$, forbidden by minimum descent.
  Consequently $D=L$ forces $|R|\ge8$, $|I|>|U|\ge16$ and
  $|D|\ge2\cdot16\cdot32=1024$.
* In this last inequality equality forces $|I|=32$,
  $|\Omega_1(I)|=16$, hence $I^2$ has order two. $J_0\simeq I$,
  so $K_N=IJ_0$, and thus $K_M$, have exponent four.
  As $T((t+1)K_M)=T(I)$ has rank two but $T(U)$ rank one, there
  is $k$ with $2(t+1)k\ne0$. This is $T(2k)$, generating $I^2$.
  Thus $I^2=T(U)\le T(I)$ and $2k\notin R$. Now
  $A=C$, and an isomorphism $f:M\to N$ must move $C$, since
  $M/C$ is elementary whereas $N/C$ maps onto $C_4$. Thus
  $H_N=C f(C)$ by the upper cover and the product property;
  likewise $H_M=C f^{-1}(C)$. Both factors are abelian, so
  $H_X'=[C,H_X]$ for $X=M,N$. Both subgroups lie in $R$ by the
  commutator calculations just made, and have equal rank at least
  two. Rank three would yield common descent through $H_X'$.
  Thus $B(K_M)=E(K_M)=T(I)$ and $[K_M,M]=[K_N,N]=T(I)$.
  By isomorphism $J_0^2\le T(I)$ since $I^2\le T(I)$.
  Then $K_N^2=I^2 J_0^2\le[K_N,N]$ whereas
  $K_M^2\not\le[K_M,M]$ by $2k\notin R$, a contradiction.
* Finally take $D>L$. For $|D|\le1024$ the inequalities
  $[D:A]\ge4$, $|C|=16|I|$, $|I|\ge16$ force equality everywhere,
  $A=C$, $|R|=4$, $[I:U]=2$. Again $f(C)\ne C$, since
  $M/C=(D/C)\times (H_M/C)$ has Frattini subgroup $\Phi(D/C)$,
  whereas $\Phi(N/C)$ strictly contains it by the cyclic projection.
  As above $H_X'=[C,H_X]$. Every $g\in P$ centralizes $H_M/C$
  since $[P,H_M]\le H_M\cap D=C$. On $K_N/I$ it fixes $wI$,
  so for $y\in K_N\setminus IW$ it sends $yI$ to $yw^e I$.
  Thus $[y,x_v]^g=[y,x_v][w,x_v]^e$. For $g\in D$ we must have
  $e=0$, since $[I,g]$ has order at most two, while the $[w,x_v]$
  span a plane. Hence $H_M'$ is fixed by $D$, so lies in $U$;
  repeat with $g=t$ using $[U,t]$ of order two. Thus $H_M'=R$.
  In particular $H_N'$ is a plane. Any $g\in P$ centralizing
  $H_N/C$ fixes this plane pointwise: the commutator maps from
  $K_M/I$ into $H_N'$ for a basis of $H_N/C$ are two equivariant
  isomorphisms with invertible sum. Their ratio has order three
  in $\mathrm{GL}_2(2)$, so no nontrivial element of 2-power order
  commutes with it. They also force $g$ to fix $K_M/I$.
  All of $D$ centralizes $H_N/C$: $L/C$ is normal of order two
  in $N/C$, and $t^2$ acts trivially on the group $D/C$ of order
  four. If $D/C$ is cyclic, a generator $dC$ squares to $\ell C$,
  but $(d-1)K_M\le I$, so
  $(d^2-1)K_M\le(d-1)I+2(d-1)K_M=(d-1)I$
  has size at most two, impossible. Otherwise $N/H_N\simeq D/C$
  is elementary, $t^2\in H_N$, and $H_N/C$ is generated by
  $L/C,t^2 C$. Then $t$ centralizes $H_N/C$ as well. Thus $H_N'$
  is central in $N$ and fixed by $H_M$ since it is in $I$.
  This gives $H_N'=R=H_M'$, again forbidden by descent.

These arguments concern the **equal** weights only, not the strict
case or a proof of O4 in general.

## Strict-weight obstruction from the moved involution

**Lemma.** In the strict alternative with $|R|=4$, $N/K_N$ cannot be
elementary abelian. Also $[K_N:K_N\cap K_M]$ cannot be four,
regardless of the quotient type.

Write $I=K_M\cap K_N$, $T=K_M\cap D$, $B=K_N\cap D$. All are normal
in $P$. The isomorphism $f:M\to N$ identifies $K_M,K_N$. Put
$e=f(w)$. Then $[e,K_N]=f([w,K_M])=f(R)$ by the plane projection
and $|R|=4$. Also $[e,N]=f(R)\le W$, so $e$ commutes with $t^2$.
The involution $e$ is in the even coset or in $D$. Abelian kernel
quotients give $D'\le I$. If $N/K_N$ is elementary, $t^2\in K_N$
and $K_N=B\langle t^2\rangle$. As $K_N$ is abelian, $t^2$ commutes
with $B$; hence $[e,K_N]=[e,B]\le I$.

For the second assertion do **not** assume abelian quotients. Now
$B/I$ has order two, so $B=IW$ and $[e,B]\le I$. Write
$K_N=\langle B,v\rangle$ with $v=t^2d_0$, $d_0\in D$.
Since $[d_0,t]=[v,t]\in B$, the fact that $t$ fixes $B/I$ gives
$[d_0,t^2]\in I$. If $[e,v]\notin I$, write $e=t^{2i}d$, $d\in D$.
Then $[e,v]=[e,d_0]\equiv[d,d_0]\pmod I$, and this commutator
belongs to $W\setminus I$. Thus $w\in D'I\le M'K_M$, giving
$e\in N'K_N$. But $K_N/I$ has order four, so its automorphism group
has Sylow 2-subgroups of order at most two. Consequently $N'$ acts
trivially on $K_N/I$, and so does $K_N$, a contradiction.

In each case $f(R)\le I\cap W=R$: an element of $I\cap W$ commutes
with $D$ and $K_M$, which generate $M$. Thus $f$ preserves $R$,
and all overgroup isomorphisms do too because
$\Omega_1 Z(G_v)=R$ (use $C_P(N)=Z(N)$ and $d=r=1$).
Quotienting by $R$ gives a smaller witness. This rules out the strict
elementary-quotient models below as exact minimum witnesses; the
conditions on $R$ and the quotients are essential to this argument.

### A further strict reduction, with no restriction on $R$

If $[K_N:I]=4$ in a minimum strict witness, then **both kernel CD
lattices are singletons**, $I>U$, $C_D(I)=IW$, $C_N(I)=K_N$ and
$C_M(I)=K_MW$. Indeed $T=I$ by orders, so $U\le I$, $B=IW$ and
$H_N$ cannot have an odd projection since it centralizes $U$.
Write $F=H_M\cap D$, $A=H_N\cap D$. We have $A=C_D(I)$: anyone
in $D$ fixing $I$ fixes $IW$ of index two in $K_N$, so must lie
in $H_N$ by the weight bound. Hence $F\le A$, and by equal orders
and the projection indices $[A:F]=2$. But $w$ does not centralize
$K_M$, so $A=FW$. Consequently

$$H_M=F K_M,\qquad H_N=F K_N,\qquad H_M'=F'=H_N'.$$

The last equality holds since the least members are the centers of
the greatest members. As all $H_{G_v}=H_N$, descent forces $F'=1$;
thus $H_M=K_M$, $H_N=K_N$, $F=I$, $A=IW$. Centralizers follow
from the projections, since odd powers of $t$ move $U$.
If $I=U$, then $A=D$, $[N:K_N]=2$ and $K_N$ would be an abelian
maximal subgroup, impossible by c1 H1.1/H1.2.

In particular in this subcase, if $e=[M:K_M]\ge8$ and
$|P|\le16384$ then necessarily $e=8$, $|I|\in\{64,128\}$.
Indeed $|R|\ge8$ by the preceding moved-involution argument, and
$4|I|=|K_M|>e|Z(M)|\ge16e$ by strict nonoptimality of the pair
$(M,Z(M))$. Combine with $e|I|=|D|\le1024$. The hypotheses on
$e$ and $[K_N:I]$ are important here.

**Central-action lemma (all strict cases).** One cannot have both
$[K_N,N]\le W$ and $K_N^2\le W$. No restriction on $R$, $I$ or
the quotient is needed. In particular if $K_N$ is elementary then
$[K_N,N]$ must be noncentral.

Indeed isomorphism gives $[K_M,M],K_M^2\le U$. Hence
$\Phi(M)=\Phi(D)K_M^2[K_M,M]\le\Phi(D)U$, by $M=DK_M$.
Also $\Phi(D)$ centralizes $K_M$, since for fixed $k\in K_M$ the
homomorphism $d\mapsto[k,d]$ lands in the elementary central group $U$.
Thus $W\cap\Phi(D)\le U$ since elements of $W$ already centralize $D$.
Write $a=[\Phi(M):\Phi(D)]=[\Phi(N):\Phi(D)]$. Then

$$|U\cap\Phi(M)|=a\,|U\cap\Phi(D)|,\qquad
 |W\cap\Phi(N)|\le (a/2)\,|W\cap\Phi(D)|.$$

The equality is the subgroup product formula. For the inequality use
$W\le D$ and $[\Phi(N):\Phi(N)\cap D]=2$ by $N/D=C_4$.
This contradicts isomorphism. Equivalently, the lemma excludes **any**
supplement $M=DY$ with $[Y,M],Y^2\le U$ in a non-escaping witness.

## PC experiments

`yes_leaf_O4/inspect.g` computes CD extrema for normal marked groups
by intersecting the normal cores of element centralizers. This suffices
because the extrema of a normal subgroup are normal in the ambient
group and mutual centralizers there after intersection with the subgroup.
Run from the problem root in GAP with `Read("lean/L2/yes_leaf_O4/inspect.g");`
and then `Read(Concatenation(O4Base,"cand_6.g")); O4Inspect(O4Mark(Candidate()));`
(use `O4StemMark` instead for candidate 1). The evaluator maximizes
over other markings too; **its score need not be the intended marking's
score**. The raw score reported separately below is the formula on
the specified pair only. All counts of elements killed by two include
the identity.

* **1 — 85** (marked 85), order 8192. A paired central lift of
  `cosci/c1/test1/cand_cross.g` with the old stem tail and an
  additional tail on $z^2,[z,x],[z,t]$. Both kernels match all 14
  invariants, but $D$ is abelian, $s=2$, $H_M$ projects to a line
  and one overgroup has twice the elementary center of the other
  two (32 vs 16). Its involution count is 320 vs 192. This control
  motivates moving the CD minima themselves rather than just lifting
  the previous paired presentation.

For 2–6 the pc sequence starts $t,d,e,x,y,w,v$ followed by $I$.
Set $v=t^2$, $D=\langle I,w,d,e\rangle$,
$M=D\langle x,y\rangle$, $N=D\langle t\rangle$.
The abelian factors $K=\langle I,x,y\rangle,L=\langle I,w,v\rangle$
commute internally and have a rank-two commutator pairing between
their two quotient planes. Write $A,B,T$ for the differences from the
identity of $d,e,t$ acting on $I$, all mapping into $R$ and killing it.
Then $[v,x]=T[x,t]$, $[v,d]=T[d,t]$, and similarly for $y,e$.
The linear equations in `module.py`, `plane.py`, `rank3.py` enforce
the commutation of the three actions up to the indicated inner twists.
`profiles.py` screens parameters by square and commutator forms before
building the pc groups. These are design searches, not exhaustive
theorems. GAP checked `IsInternallyConsistent(Pcgs(P))` for each.

* **2 — 77.5** (marked 74.29), order 8192. $R$ has rank two, $I$
  rank six, and the center ranks are correct. $|M'|=32$ versus
  $|N'|=16$. One line enlarges $H_N$ by two, so $b=1$ fails:
  the corresponding lift can be corrected by $d$ to a rank-one
  operator on $L$. Here $A$ has image the second central line,
  $[w,x]$ is in that line, and $[v,x]=[v,d]$, so $xd$ gives the
  defect. The other two lines have $H_G=H_N$.
* **3 — 73.21** (marked 68.93), order 16384. Enlarge $I$ to rank
  seven, taking $A,B$ to independent two-coordinate projections on
  $I/R$. This realizes the strict CD pattern and $r=d=s=b=1$,
  with $|M'|=|N'|=32$ and all line involution counts 896. However
  $M^{ab}$ is elementary of rank seven whereas $N^{ab}$ has type
  $C_4\times C_2^5$: the extra square $t^2=v$ has no counterpart.
* **4 — 87.14** (marked 83.93), order 16384. Move the $w$-tail to
  $[e,d]$; both abelianizations now have type $C_4\times C_2^5$.
  The strict CD pattern persists. The line counts split 896,768,768;
  the kernels differ in $|Z_2|$ (256 vs 512), $|\Omega_1|$
  (2048 vs 1024), abelianization of the derived centralizer, and
  conjugacy statistics.
* **5 — 88.21** (marked 83.93), order 16384. Put $w$ in $d^2$ and
  $[d,t]$ instead, with changed mixed commutators. The strict CD
  pattern and both abelianizations persist. Line counts now agree
  (768 each), but the joint order/class-size histograms differ.
  The same four kernel defects remain.
* **6 — 90.36** (marked 83.93), order 16384. Give $R$ rank three,
  allowing $[w,\langle x,y\rangle]$ and $[v,\langle x,y\rangle]$
  to be distinct planes. Both kernels have class three, derived
  order 64, common derived intersection order 16 and abelianization
  $C_4\times C_2^4$. All three line counts are 768, with all line
  invariants except the joint histogram matched. Again $|Z_2|$
  is 256 vs 512, $|\Omega_1|$ is 2048 vs 1024, and the derived
  centralizers and histograms differ.
* **7 — 83.93** (marked 83.93), order 16384. In 6, give $x,v$
  distinct nontrivial central squares, masks 7 and 4 in the ordered
  central basis. Both least members now have type $C_4\times C_2^7$.
  This corrects $|\Omega_1|$ to 1024 on both sides and the
  abelianizations of the derived centralizers to $C_4\times C_2^6$.
  But $v=t^2$ now has order four: $N$ has exponent eight and
  $\Phi(N)$ contains an order-four element, whereas $M$ has exponent
  four and elementary Frattini subgroup. The second centers and
  histograms also still differ. Each line has count 512.
* **8 — 90.36** (marked **90.36**), order 16384. Drop the fourth
  power of $t$ and use mask 3 for $x^2$ to allow involutions in the
  mixed lines. The intended pair attains the full evaluator score,
  unlike 6. It agrees on 12/14 kernel invariants; each line pair
  agrees on 13/14. The kernels split on $|Z_2|=256,512$ and the
  histogram (448 vs 640 killed by two); the lines split only on
  the histogram despite 768 killed by two on each. The CD minima
  themselves have different types ($C_4\times C_2^7$ vs $C_2^9$).
  This is the best rank-three numerical control, **not** an isomorphism.
* **9 — 90.36** (marked 90.36), order 16384. Return to the rank-two
  central coordinates of 3–5 and screen on the distribution of
  ranks of commutator forms in each line modulo $R$, separated by
  whether the square vanishes modulo $R$. Now all 14 invariants
  agree on the overgroups, including 640 killed by two in each.
  Both kernels have derived order 32 and abelianization
  $C_4^2\times C_2^3$. The kernels differ on $|Z_2|=256,512$,
  the derived centralizer's abelianization (elementary of rank
  eight vs $C_4\times C_2^6$), and the histogram (384 vs 512
  killed by two).
* **10 — 93.57** (marked **93.57**), order 16384. Move the
  $w$-square from $d$ to $e$, change the interaction with $t$, and
  make $x,y$ commute with $d$. GAP gives the same strict CD
  extrema as 3–8 for both 9 and 10, and verifies their pc
  consistency. For 10 all 14 overgroup invariants again agree,
  with 896 killed by two on each line. The kernels both have
  $|Z_2|=512$, derived order 32, abelianization $C_4\times C_2^5$,
  even the same **number** killed by two (640), but they generate
  subgroups of orders 2048 vs 1024, and the class histograms
  differ (36 vs 84 classes of involutions of size two).
  The pure $x$-coset has no involution because $x^2$ has mask 3
  and $[w,x]$ has mask 2, but the mixed $dx$-coset does, since
  $[d,I]=R$. Thus the twisted square does not remove the
  corresponding direction from $\Omega_1(M)$.
  The line groups are **not** isomorphic: for the $x$-line exactly
  one maximal subgroup has centre, derived and Frattini orders
  $(16,32,64)$; neither of the others has such a maximal subgroup.
  This is the best score, not a witness.

For 9 and 10, $C_P(N)=Z(N)$ and each nonzero direction has
$|[N,x_v]N'/N'|=4$, so the action on $N^{ab}$ is faithful. The
orbits on the common CD minimum agree in each line (4 singletons,
42 pairs, 106 orbits of length four); the deeper maximal-subgroup
test above illustrates why matching those actions numerically does
not certify isomorphism.

For reproducibility, after `O4Inspect(O4Mark(P))` on 10, this is
the extra test, in $x,y,xy$ order:

```gap
g:=Pcgs(P);; n:=O4Mark(P)[3];;
List([g[4],g[5],g[4]*g[5]], x->
  Number(MaximalSubgroups(ClosureGroup(n,x)), h->
    [Size(Centre(h)),Size(DerivedSubgroup(h)),Size(FrattiniSubgroup(h))]
      =[16,32,64]));
# [ 1, 0, 0 ]
```

For 3–8 the marked values are $m(P)=2^{18}$, $m(D)=2^{16}$,
$K_M=H_M=K$ and $K_N=H_N=H_{G_i}=L$ of order 512, with plane and
order-two projections respectively. The $Z_2$ failure in 4–6 reflects
the action: $[L,N]\le R$ puts all of $L$ in $Z_2(N)$, while $x,y$
move $d,e$ by noncentral elements of $I$. In particular **any**
construction with $[K_N,N]\le Z(N)$ must have $[K_M,M]\le Z(M)$
under kernel isomorphism. This is a restriction of the model,
not a claim that the branch forces central action.

Additional checks: for 6, $C_P(N)=Z(N)$, $Z_2(P)\le N\cap M\Phi(P)$,
neither kernel has an abelian maximal subgroup, $[\Phi(P):\Phi(N)]=4$,
and the three differences on $D\Phi(N)/\Phi(N)$ have image orders
4,2,4. All of these data except the statistics dependent on squares
are unchanged by the central power twists in 7–8. As a check on
deforming the best model to class four, `H4Univ` from
`cosci/c1/test1/coho.g` gives class **three** for the universal
elementary central cover of 2 and for each of the seven order-8192
central-line quotients of 6. Thus varying a central line in these
parents does not yield class four.

## Higher-index module attempt

`pencil8.py` tests a construction outside the index-four CD-intersection
lemma: $K/I,L/I$ have bases $x,y,k$ and $w,\ell,v$ and mutual
commutator pairing multiplication in $\mathbf F_8$ projected onto
the first two coordinates, in the basis $1,z,z^2$ with $z^3=z+1$.
Set $|I|=32$, $|R|=4$, $v=t^2$ and adjoin $d,e,t$. Their differences
on $I/R$ take values in $R$, $d,e$ kill the first basis vector,
and $t-1$ is the first-two-coordinate projection. Require their
differences on $K,L$ to land in $I$. The five relators
$d^2,e^2,[e,d],[d,t],[e,t]$ have components in $k,w,\ell$ of
rank three (needed for generation by $d,e,t,x,y$). `masks()` checks
the induced square and commuting-action identities on $K,L$;
576 parameter sets remain. None lifts even modulo $R$ through
`compatible()`: the assigned action on $v$ does not agree with
the one forced by $v=t^2$. No pc group or evaluator candidate arises
from this restricted family. The zero count is not a general
exclusion of index eight.
