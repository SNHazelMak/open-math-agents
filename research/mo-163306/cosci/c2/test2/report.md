# H2 — the two elementary centres

Use the case-2 notation $P=MN$, $D=M\cap N$, $N/D=\langle tD\rangle=C_4$,
$V=M/D=C_2^2$, $G_v=N\langle m_v\rangle$ for a lift $m_v$ of $0\ne v\in V$.
Write $B(X)=\Omega_1(Z(X))$, $U=B(M)$, $W=B(N)$, $R=B(P)$.
All dimensions are over $\mathbb F_2$. A *marking* includes the choices of both kernels.

Case 2 loses no witness: otherwise $MN$ has index two, as the distinct
kernels have equal order. An element of least order outside $MN$ squares
into $N\setminus D$ (its image generates $P/M$), so by subtracting
counts in $D$ the smaller order occurs in $M\setminus D$. Comparing
$MN$ with another overgroup of $N$ and subtracting counts in $N$
then gives this smaller order outside $MN$, impossible. The asserted
quotient coordinates follow by mapping to the product of both quotients.

The round-6 centre assumptions used below can also be deduced here
from H2.5, which uses neither assumption. It gives $C_P(N)\le
C_P(D)\le N$, hence $C_P(N)=Z(N)$. A central involution $w$ outside
$D$ would then belong to $N$. All involutions in $N$ lie in
$D\cup wD$, so their generated subgroup has twice the order of
the involution-generated subgroup of $D$. By isomorphism the same
index holds for $M$, and by counts $M$ has an involution outside
$D$. Its involutions therefore project onto just one nonzero direction
of $V$. But all three exterior pieces $G_v\setminus N$ must have
involutions, and multiplying by $w$ when needed gives one in each
direction of $M$, a contradiction. Thus $R\le D$.

## PROVED H2.1 — the escaping line

Assume $M\simeq N$, $C_P(N)=Z(N)$, $R\le D$, and equal ranks of the
three $B(G_v)$. These are weaker than the witness conditions. Then
$R=U^t=W^V$ and $B(G_v)=W^v$: an element of the last centre centralizes
$N$, hence belongs to $Z(N)$ by hypothesis. Normality makes the actions
well-defined. Write $d$ for the common codimension in $W$.

If $u\in U\setminus D$, let $y=uD$. Since $u$ centralizes $W\cap D$
and $[W:W\cap D]\le 2$ (involutions project to the order-at-most-two
subgroup of $C_4$), $d\le1$. If $d=0$, $W=R$, hence $U=R$ by equal
dimensions, a contradiction. Therefore $d=1$, $W^y=W\cap D$ and
there is $w=t^2a\in W\setminus D$, $a\in D$. Put $T=t-1$ on $U$.
Then $T^2u=[u,t^2]=[u,w]\ne1$ since $a$ centralizes $U$ and $w\notin W^y$.
The nilpotent operator $T$ ($T^4=0$) thus has rank at least two. Also
$\dim U/R=\dim W/R\le2$ because fixed hyperplanes of any two distinct
directions intersect in $R$. Equality holds, and the three hyperplanes
are distinct. In particular $T^2U$ is a line killed by $T$.

The maps $A_v=v-1$ on $W$ have rank one. Each preserves the image line
of each other by commutation, and kills it since it is nilpotent. Thus
$A_{v+v'}=A_v+A_{v'}$ for independent directions. Two rank-one maps with
different kernels and independent image lines would have sum of rank two.
Consequently all images coincide, and the value $[u,w]$ identifies the line:

$$
[W,G_v]=[U,t,t]=L\le R\cap M'\cap N',\qquad |L|=2.
$$

Indeed $[U,t]\le D$ gives $L\le N'$, and any $v\ne y$ acts nontrivially
on $W^y\le D$, giving $L\le M'$.

## PROVED H2.2 — no escaping $U$ in a witness

One needs only equality of involution counts of the $G_v$ in addition to
H2.1's hypotheses. In $N$ all involutions lie in $D\cup wD$, with exactly
as many in $wD$ as elements of square one in $D$. In $M$ this same count
already occurs in $uD$, as $u$ centralizes $D$. By $M\simeq N$ there are
no involutions in either other nonzero direction of $M/D$.
The stabilizer of $w$ in $V$ has order two by H2.1 (its orbit is
$\{w,w[u,w]\}$). Its nonzero element $v$ is not $y$. Outside $N$ any
involution in $G_v$ lies in $m_vD$ or $wm_vD$ by projection to $P/M$.
Multiplication by $w$ preserves squares between these two cosets since
$w$ is fixed by $v$. Thus there are none, whereas $u\in G_y\setminus N$.
This contradiction proves $U\le D$. The line need not be characteristic.

## PROVED H2.3 — Sylow alignment; no cyclic centre in a smallest witness

Let $P$ be a finite 2-group with $1<R=B(P)$, and $X_i$ isomorphic
normal subgroups all containing $R$. In $S_i=\operatorname{Aut}(X_i)$
choose a Sylow 2-subgroup $Q_i$ containing the conjugation image of $P$.
This is legitimate because $S_i$ is finite and that image is a 2-group.
Set $F_i=B(X_i)^{Q_i}$. Then

$$
1<F_i\le B(X_i)^P=R.
$$

The inequality follows by counting orbits of $Q_i$ on $B(X_i)$, a
nontrivial elementary abelian group (it contains $R$): non-fixed orbits
have even order and the identity is fixed. The equality follows since
an element fixed by all of $P$ is central in $P$ and $R$ is in $X_i$.
An arbitrary isomorphism $X_1\to X_i$ transfers $Q_1$ to a Sylow
2-subgroup of $S_i$. Compose with an automorphism of $X_i$ conjugating
that Sylow subgroup to $Q_i$ (Sylow conjugacy). This chosen isomorphism
carries $F_1$ onto $F_i$. In particular if $\dim F_1=\dim R$ then
all these isomorphisms carry $R$ onto $R$.

Apply independently to the kernels and to the overgroups. They are
normal (the latter have index two), and $R\le D$ by the round-6
necessary condition. For $|R|=2$ the dimension test is automatic in
both families. Hence $P/R$ with kernels $M/R,N/R$ is a smaller witness:
the isomorphisms descend, quotients are unchanged, and the three
intermediate groups are exactly the images by correspondence. Thus
**every minimum-order witness has noncyclic centre**. This does not claim
that a larger witness with cyclic centre is impossible: the centre can
grow on passage to the quotient. More generally at least one family in
a minimum witness must have Sylow-fixed dimension strictly below $\dim R$.
Neither a characteristic order-two subgroup nor an order-three symmetry
of the overgroups is required for this descent.

## PROVED H2.4 — characteristic flags and a stronger rank obstruction

The same proof works on any nontrivial characteristic elementary central
subspace $E_X\le B(X)$ defined invariantly within a family. Its
$Q_X$-fixed subspace is nonzero and lies in $R\cap E_X$. Indeed,
conjugation is defined because $X$ is normal in $P$, and the fixed-vector
orbit proof uses only that $|E_X|$ is even. If $R\cap E_X$ is the **same
line** in every group, alignment descends by that line. The kernel and
overgroup definitions of $E_X$ can differ.

In particular, take any subgroup rule $C$ preserving isomorphisms and
monotone under inclusions, nontrivial on $M$. The subgroup $C(X)$
is characteristic in $X$, nontrivial for all five $X$, and normal in
$P$. The nonzero space $E_X=B(X)\cap C(X)$ exists by the same orbit
count for the action of $X$ on $C(X)$, then taking a suitable power of
a nonidentity central element. All $R\cap E_X$ are contained in
$R\cap C(P)$. Hence in a smallest witness

$$
\dim (R\cap C(P))\ge2.
$$

Examples are the derived series, lower central series and subgroups
generated by powers, at **every** index where the corresponding subgroup
of the kernels is nontrivial. In particular $B(P)\cap P'$ is noncyclic
in a least witness (the kernels are nonabelian). One can replace
$C(P)$ by the subgroup generated by the five $C(X)$, or use unrelated
rules in the two families if the resulting ambient intersection
still has dimension one. This conclusion concerns minimality, not
all orders.

## PROVED H2.5 — the action is faithful already on the common hyperplane

For **every witness** $V=P/N$ acts faithfully on
$E=D\Phi(N)/\Phi(N)$, not just on $N/\Phi(N)$. In particular
$C_P(D)\le N$, so $C_M(D)=Z(D)$ and $Z(M)\le D$, strengthening H2.2.
Here is a derivation including the generator bound from
`aletheia/r9_no/draft_2.md`, Theorem 2 and Lemma 3, for clarity.

Put $A=\Phi(M), B=\Phi(N), Q=\Phi(P)$; the Frattini subgroup of a
finite 2-group is generated by squares, since the quotient by squares
is elementary abelian and every maximal subgroup has index two.
We have $|A|=|B|$, $A\le D$, $t^2\in B\setminus D$, so $[Q:B]\ge2$.
Suppose there is a witness with equality and choose a smallest such.
Then $A=Q\cap D$, $Q=A\langle t^2\rangle$ (project to $P/D$), and
$P'\le A$. Write $J(X)=[\Phi(X),X]\Phi(\Phi(X))$, $J=J(M)$.
Modulo $J$, $A$ is elementary central in $M$, and $t$ fixes $M/A$.
Thus $t$ fixes squares in $M$ modulo $J$, whence it fixes $A$ there,
and $t^2$ centralizes $M$ there. Consequently $[Q,P]\le J$ and
$J(P)=J\langle t^4\rangle$. If $t^4\in J$ then $J(N)=J(G_v)=J$ by
monotonicity and equal kernel orders of $J(-)$. If $J=1$, the
conclusion $[Q,P]=1$ contradicts the accepted class bound (round 8
NO Theorem 21, applicable to any witness). If $J\ne1$ it gives
descent. If $t^4\notin J$, elements of $Q\setminus A$ square to $t^4$
modulo $J$, so $\Omega_1(Q)=\Omega_1(A)=\Omega_1(B)=\Omega_1(\Phi(G_v))$
by inclusions and orders. This too gives descent by a nontrivial group
($t^2\ne1$ ensures $B\ne1$). Both descents preserve $[Q:B]$ since the
subgroup factored out lies in $B$ and Frattini subgroups map onto
Frattini subgroups. Thus $[Q:B]\ge4$.

Now take a smallest witness failing the claimed faithfulness. Failure
persists on any common descent in $D$ since $E$ maps equivariantly
onto its counterpart. Every $G_v\setminus N$ has an involution $g_v$:
otherwise none do by equal counts, and all involutions of $M$ and $N$
are in $D$ by the kernel counts. Then all five involution-generated
subgroups equal the same nontrivial $\Omega_1(D)$, giving descent.

On $N/B$ put $\delta_v=v-1$ and $I_v=\operatorname{im}\delta_v$.
$E$ is a hyperplane by projection to $N/D$. Squaring in
$G_v/B=(N/B)\rtimes\langle g_vB\rangle$ gives
$\Phi(G_v)/B=I_v$. The dimensions are equal and the sum is $Q/B$
since the $G_v$ cover $P$. Also $S=\sum_v\delta_v E$ is nonzero:
otherwise $[D,M]\le B$. Multiplying $g_v$ by $1$ or $t^2$ gives
$u_v\in M$ with $u_v^2\in B$. Modulo $M\cap B$ the subgroup $D$
is central of exponent at most two. The product of two distinct
$u_v$ differs from the third by an element of $D$, so squares to one
in this quotient. The lifts therefore commute, giving $A\le B$,
impossible by orders.

If some $\delta_y$ kills $E$, every $\delta_v$ has rank one. The
commuting square-zero maps annihilate each other's image lines, hence
$\delta_{v+w}=\delta_v+\delta_w$. The images are not all equal since
$[Q:B]\ge4$. For two maps with distinct images, a sum of rank one
requires the same kernel; then all three share that kernel, necessarily
$E$, contradicting $S\ne0$. This proves faithfulness. The centralizer
assertions follow because $N$ acts trivially on $E$.

## PROVED H2.6 — what would happen if $W$ escaped

Suppose $w\in W\setminus D$ in a witness. Put $T(X)=\Omega_1(X)$
(the subgroup generated by involutions), $I=B(T(D))$, $F=N'$, $H=M'$.
Then $T(N)=T(D)\times\langle w\rangle$, since every involution lies
in $D\cup wD$ in $N$. Now $B(T(M))$ has order $2|I|$; if contained
in $D$ it would lie in $I$. Choose $z\in B(T(M))\setminus D$ and put
$y=zD$. Then $T(M)=T(D)\times\langle z\rangle$ by orders, and

$$
Y=B(T(M))=I\times\langle z\rangle,\qquad
Z=B(T(N))=I\times\langle w\rangle,\qquad [z,P]\le Y\cap D=I.
$$

The last inclusion uses normality of $Y$ and $P'\le D$.
In particular $[z,D]\not\le\Phi(N)$ by H2.5, so $I$ must have
nonzero image on the common hyperplane.

Since $z$ centralizes $W\cap D$, and $U\le D$ while $W\not\le D$,
the common codimension of $W^v$ is one and $W^y=W\cap D$.
Each $G_v\setminus N$ contains involutions by comparing with $z$.
For $v\ne y$ these are all in $wm_vD$, since $T(M)$ has direction
only $y$. Thus no $w'\in W\setminus D$ is fixed by such $v$, else
multiplication by $w'$ supplies an involution in $m_vD$. Hence

$$
B(G_v)=W\cap D=R\quad\text{for all }v,\qquad
\dim U/R=\dim W/R=1.
$$

The map $v\mapsto [w,m_v]$ is well-defined and injective linear into
$R$ (commutators lie in $W\cap D$, now central in $P$; $w$ centralizes
$D$). Moreover $B(T(G_v))\le I$. Indeed centralizing $w$ excludes
all involutions outside $N$ in $G_v$; no involution in $wD$ commutes
with $z$ on line $y$, or with an exterior involution on another line
(their product would be a forbidden involution of $M$).

### A centralizer index

Write $C=C_D(I)$. We have $U\le I$; some element of $U$ is moved by
$t$ since $\dim U/R=1$. Hence no element of $N$ mapping to a generator
of $N/D$ centralizes $I$. Therefore $C_N(Z)=C\times\langle w\rangle$.
Its order equals $|C_M(Y)|$ by isomorphism. Intersecting the latter
with $D$ gives $C_C(z)$, of index at most four in $C_M(Y)$.
It follows that $[C:C_C(z)]\le2$. In case of equality $C_M(Y)$ maps
onto $M/D$, so it centralizes $B(D)\le I$, as does $D$. Thus $B(D)=U$.

### A conditional descent

If $[I,F]=1$, then $[Z,F]=1$ and $[Y,H]=1$ by transport.
$G_y'=F[z,N]$ with $[z,N]\le I$ (the commutator subgroup here
is normalized by $N$, and centralized by $z$). Hence
$\Phi(G_y')=\Phi(F)$ as the extra subgroup is elementary abelian
and centralizes $F$. For $v\ne y$ put $K_v=M\cap G_v$; $M=K_v\langle z\rangle$
and likewise $H=K_v'[z,K_v]$ gives $\Phi(H)=\Phi(K_v')\le\Phi(G_v')$.
Isomorphisms of the overgroups and $F\le G_v'$ first give
$\Phi(G_v')=\Phi(F)$ for every $v$, and then $\Phi(H)=\Phi(F)$
by orders. Thus in a least-order witness with $W$ escaping,
**either $[I,N']\ne1$ or $N'$ is elementary abelian**. A nontrivial
common subgroup would give a smaller witness still having the escape,
since it lies in $D$ and the image of $w$ is still an exterior central
involution of the new $N$.

## PROVED H2.7 — recovering the even subgroups gives descent

In a smallest witness with $W$ escaping, **$I\not\le Z(D)$**. In
particular $D$ would need a noncentral element in the elementary
centre of its involution-generated subgroup.

In fact if $I\le Z(D)$ then $C=D$, and H2.5 forces
$[C:C_C(z)]=2$ by the centralizer index above. Thus $I=B(D)=U$.
Every involution in $G_v$ is even, i.e. belongs to
$E_v=G_v\cap M\langle w\rangle$, by projection to $P/M$. The
subgroup $U$ centralizes $M\langle w\rangle$, so $U\le B(T(G_v))$.
The opposite inclusion into $I$ proved above now shows equality.
Since $t$ does not centralize $U$, this identifies the even subgroups
by the **same characteristic rule** $E_v=C_{G_v}(B(T(G_v)))$.

$$
\gamma_3(E_y)=\gamma_3(D),\qquad
\gamma_3(E_v)=\gamma_3(M)\quad(v\ne y).
$$

Indeed adjoining $s$ to $K$ with $[s,K]$ central in the resulting
group leaves $\gamma_3$ unchanged: the commutator with $s$ is a
homomorphism on $K$ killing $K'$, and the new derived subgroup is
$K'[s,K]$. Apply this to $D$ adjoining $z$, then $w$ on line $y$;
on either other line adjoin $z$ or $w$ to $K_v$ to obtain $M$ or
$E_v$ respectively. Here $[z,M]\le I=U$, $[w,M]\le R$, and $w$
centralizes $D$. Since all $E_v$ are isomorphic and $D$ lies in
both kernels, inclusions and orders give
$\gamma_3(D)=\gamma_3(M)=\gamma_3(N)=\gamma_3(E_v)$ for all $v$.
This nontrivial subgroup (accepted cosci c1 H4.4, class of the kernels
at least three) is normal in $P$ and gives descent preserving the
escape. Minimality here is among **all** escape witnesses; no
preservation of $I\le Z(D)$ after quotienting is assumed.

**More generally**, if $B(T(G_y))=I$, the same argument forces
$C=C_D(I)$ to have class at most two and exponent dividing four in
a smallest escape witness. Indeed equality of orders and the earlier
inclusions give $B(T(G_v))=I$ for all $v$. Set
$J_X=C_X(B(T(X)))$ and let $L(X)$ denote either $\gamma_3(X)$ or
the subgroup generated by fourth powers. Then
$J_N=C\times\langle w\rangle$, $J_{G_y}=C\langle w,z\rangle$:
both $z,w$ centralize $I$. Also $[z,C]\le I$ centralizes $C,w,z$
and $[w,z]\in R$. Thus $L(J_N)=L(J_{G_y})=L(C)$; for fourth
powers this uses $(xs)^4=x^4$ when adjoining an involution $s$ with
central commutators of exponent at most two, by squaring twice.
Every $J_{G_v}$ contains $C$, hence $L(J_{G_v})=L(C)$ by orders.
For $v\ne y$, $J_M=(J_M\cap G_v)\times\langle z\rangle$ because
$z\in Y$ centralizes $Y$ and $J_M$, and $z\notin G_v$.
$J_M\cap G_v\le J_{G_v}$ since $I\le Y$. Thus $L(J_M)\le L(C)$,
again equality by orders. Either nontrivial rule gives descent.
This variant does not require $I\le Z(D)$ or H2.5.

## PROVED H2.8 — testing a fixed choice of isomorphisms

Choose a kernel isomorphism and two isomorphisms from one overgroup
to the other two, and write $\mathcal F$ for this list. Start at
$S_0=R$ and set

$$
S_{j+1}=\{s\in S_j: f(s), f^{-1}(s)\in S_j
\text{ for every }f\in\mathcal F\}.
$$

All maps and inverses are defined on $R$ since $R\le D$.
The sequence consists of subspaces: the tests are preimages of
subgroups and the source is elementary abelian. It stabilizes after
at most $\dim R$ strict drops. The limit is invariant under the
chosen maps, and contains every invariant subspace of $R$ by induction.
A nonzero limit gives normal descent because it is central. A zero
limit is **not** a certificate against other choices.

## COMPUTED — GAP 4.16.1

I used the bundled `bash.exe --login -c`, `cygpath -u` on the problem
directory, then from that directory `timeout 540 /opt/gap-4.16.1/gap
-q -b cosci/c2/test2/FILE.g < /dev/null`. Scripts also check CPU
budgets between groups. Counts below are from the saved logs; capped
prefix lengths can vary. No new candidate was proposed; the three
named controls are the previously scored groups (87.14, 87.14, 85),
not witness claims.

* `baseline.out`: reran `cosci/c2/gen1/central.g`, 2,328 groups of
  order 128 and three controls; eight escaping-$U$ markings.
* `verify.g`, `more.g`, `tail.g` and corresponding `.out` files:
  H2.1–2 checked directly, including the stabilizer's empty exterior
  involution set. The first log ends with a GAP range-endpoint error
  **after** the first 2,041 archive IDs at 256. The range was corrected
  and the 512 sample run separately; the last two runs covered IDs
  at positions 2,042–3,167 and 3,168–3,200 at 256. These 3,200 IDs
  are the distinct parent groups in the project's pair archive,
  not a fresh enumeration of every group of order 256. At 512 the
  sample includes three direct products of smaller controls with cyclic
  factors, then a strided SmallGroups sample. Eligibility means
  nonabelian isomorphic kernels, case 2, $R\le D$, $C_P(N)=Z(N)$.

|order|groups visited|eligible markings|equal elementary centre ranks|common $R$|$U$ escapes|only $W$ escapes|
|---:|---:|---:|---:|---:|---:|---:|
|16|14|0|0|0|0|0|
|32|51|0|0|0|0|0|
|64|267|0|0|0|0|0|
|128|2328|80|44|36|8|0|
|256|3200|1123|628|496|104|28|
|512|3129|56|48|8|32|8|

* `sylow.g`: on orders 16, 32, 64, 128, 256, 512 the visits were
  14, 51, 267, 480, 586, 276. The script works in the permutation
  images of automorphism groups on elementary centres (Sylow subgroups
  map onto Sylow subgroups of a quotient by the order formula). It
  found 190 isomorphic normal pairs containing $R$; all 132 cyclic-centre
  tests and 149 derived-line tests passed, with overlap. These are
  tests of H2.3–4 on **pairs**, not whole witnesses.
* `faith.g`: 14, 51, 267, 2,118, 2,977, 5,000 visits respectively.
  Tested H2.5's action calculation on 2,110 case-2 markings with equal
  kernel Frattini orders, exterior involutions and equal overgroup
  Frattini orders, **without** requiring isomorphisms. All 140 with
  $[\Phi(P):\Phi(N)]>2$ had faithful action on $E$, and all 1,970
  with a direction killing $E$ had index two. These checks test the
  linear implication, not the minimal-counterexample induction.
* `wbranch.g`: 4, 15, 61, 364, 1,201, 1,003 visits. A preliminary
  guard accidentally asked $I\le Z(M)$ instead of $U\le I$; corrected
  before the saved run. Across 2,718 escaping-$W$ markings with
  isomorphic kernels (weaker than witness hypotheses), all 2,718
  satisfied $[I,F]=1$ and the local Frattini identities, including
  80 with nontrivial $\Phi(F)$. No tested case exercised the index-two
  centralizer branch or satisfied all the exterior and centre guards
  simultaneously. H2.7 is a proof, not an experimental extrapolation.
* `even.g` checks the local characteristic subgroup and central
  commutator identities of H2.7 independently. `even.out` has
  14, 51, 267, 1,777, 1,001, 746 visits, with 563 index-two
  centralizers of $B(T(X))$ and 2,269 extensions tested for third-term
  preservation. `even4.out` adds the fourth-power assertion under
  its exponent guards on a rerun visiting 14, 51, 267, 1,673, 980,
  705 groups, respectively. `smoke.out` repeats the main tests after
  code cleanup on SmallGroup(128,560), SmallGroup(256,1736) and
  SmallGroup(64,23).
* `core.g`: 4, 15, 61, 364, 583, 1,000 small parents visited and three
  controls. Of 62 selected small markings, the chosen kernel map plus
  one matching overgroup pair when available gave zero core three times.
  These are partial lists of maps, not full witness tests. For the
  order-4,096 stem control the supplied kernel map is bijective and
  preserves all eight elements of $R$ setwise; the overgroup centre
  ranks are 3, 4, 3, so no simultaneous descent follows. The two
  round-8 controls have $R$ of order two and all five elementary
  centres equal to it, but the kernel classes are four and five.

## DEAD_END — no automatic alignment above rank one

In `sylow.out` the isomorphic pair of type SmallGroup(32,22) in
SmallGroup(128,696) has quotients by the **same** $R$ of types
SmallGroup(8,5) and SmallGroup(8,2). Hence *no* isomorphism carries
the full $R$ onto itself. The overgroup centre ranks are unequal,
so this does not refute descent for actual witnesses. It does refute
the generalization of the Sylow alignment argument to arbitrary
normal pairs with higher-rank common fixed space. In the same parent
`core.out` displays a drop from order four to one for particular
maps. A simultaneous common flag in higher rank is not proved.

## Remaining gap

The results give a global descent when the ambient centre, or its
intersection with a suitable characteristic subgroup, has rank one.
They also rule out an escaping $U$ and constrain the opposite escape.
They do not settle the higher-rank case, in particular when both
elementary centres are inside $D$ but unequal. No witness or complete
Lean disproof is claimed.
