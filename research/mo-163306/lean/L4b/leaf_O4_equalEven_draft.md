# O4.equalEven — paired transport, cyclic exclusion and the small fixed group

**Partial result.** I do not prove `leaf_O4_equalEven` in full. I exclude a
cyclic kernel-top quotient in **all three** EE rows, exclude EE1 with
$[I:U]\le2$ even for nonabelian $X$, and force elementary sections of
order eight at $a=2$. See §9 for the exhaustive residual split. The
transport test in §2 does not require the kernel isomorphism to preserve
$D$, $X$ or $Z(X)$.

## 1. Inputs

Use the exact hypotheses in `Skeleton.lean`, including minimality. Write
$H=H_M,J=H_N,B=Z(H),C=Z(J)$ for the CD tops and bottoms,
$F=H\cap D,L=J\cap D,X=H\cap J,I=B\cap C,E=BC$.
The maximum weight is $m$, and “member” means a subgroup attaining it.
I use the reviewed L2 setup and equal-weight calculation, with the repairs
in `L3/leaf_O4_equalEven_review.md`:

* $D=M\cap N$, $M/D=C_2^2$, $N/D=C_4$. The CD maxima in $P,M,N,D$
  and the three lines $G_v$ are all $m$. Optimal pairs remain optimal with
  unchanged centralizers when going up in this list by inclusion. All lines
  have top $J$ and the same CD members as $N$. Indeed their optima and
  their duals are inside $J\le N$; conversely optima of $N$ persist.
* $X=H_D,\ E=K_D=Z(X)$, $C_P(E)=X$, $C_P(X)=E$,
  $C_P(B)=H$, $C_P(C)=J$. In particular $B,C\le X$; the $\kappa=1$
  correction in `leaf_O4_equalMixed_review.md` applies here as well.
  These are normal subgroups of $P$. The CD interval $[E,X]$ is common
  to both kernels and the three lines. Joins and meets of members are
  members, and centralizer duality reverses intervals preserving indices.
* $e=[M:H]=[N:J]\ge4$, $a=[F:X]$, and

  $$q=[H:X]=[J:X]=[B:I]=[C:I]=4a,\quad [L:X]=2a,\quad
    [D:FL]=e/(2a).$$

  Indeed $HD=M$, $[J:L]=2$, and joining and meeting the two pairs
  $(H,B),(J,C)$ gives $(HJ,I),(X,E)$. In particular $H/X$ and
  $J/X$ commute in $P/X$. Any $g\in M-H$ has fixed index at least
  four on $B$; any $g\in P-J$ has fixed index at least four on $C$
  (work in a line containing $g$). Otherwise adjoining $g$ to the
  corresponding top gives an optimum above the top or an overweight pair.
* $U=\Omega_1 Z(M),W=\Omega_1 Z(N),R=U\cap W=\Omega_1 Z(P)$,
  with both relative indices two. Write $u\in U-R,w\in W-R$, and $t$
  for an odd lift in $N$ (a generator modulo $D$). Then
  $[u,t]=z=\alpha\in R-\{1\}$; $[w,h]$ for $h\in H$ gives an injection on
  $H/F$ into $R$. In particular $W\cap B=R$. Since $J$ is even,
  $U$ centralizes $J$ and $U\le I$. This uses $J\le D\langle t^2\rangle$,
  **not** $t^2\in J$ in general. For $a>1$ the reviewed fixed-subgroup
  and centre calculation gives $Z(M)=U$, $Z(N)=W$,
  $C_B(L)=I$, $C_C(F)=IW$. When $D=FL$ it gives $I=U$.
* A member $Y$ with $X<Y\le H$ projects onto the plane $H/F$:
  a line is forbidden by c4 H2.1, and $Y\le D$ is impossible since
  its dual lies in $E\le D$ and $H_D=X$. Similarly a member
  $X<Y\le J$ cannot lie in $L$. At $a=1$ the interval $[X,H]$ is
  therefore a cover. The equal-length formula in c4 H2.3 gives a
  cover on the other side. The index-four cover calculation there
  gives elementary planes $H/X,J/X,B/I,C/I$; each nonzero $J/X$
  direction acts by an injection $B/I\to I$ under subtraction of
  the identity, and similarly $H/X$ on $C/I$. Containment in $I$
  uses normality of both bottoms. In particular a fixed nonzero input
  has independent images for any two independent directions.

For general $a$, $C_B(L)=I$ also follows by the strict weight bound for
$HL>H$ in $M$: $[B:C_B(L)]>[HL:H]=2a$ and $[B:I]=4a$.
The descent used below is simply to quotient by a nontrivial subgroup of
$D$ preserved as an actual subgroup by the required isomorphisms and
normal in $P$ (CASETREE F13). No lower bound on the witness order is used.

## 2. Paired first exit

**Lemma.** There are CD members $X<Y_M\le H$, $X<Y_N\le J$ with

$$
 [Y_M:X]=[Y_N:X]=b_0\ge4,\qquad
 [E,Y_M,Y_M]=[E,Y_N,Y_N]=1,
$$

and both $Y_M/X,Y_N/X$ abelian. Brackets of length three are left-normed.
In particular one may discard the row if the two lists of indices of
members with these properties are disjoint.

**Proof.** Take as forward maps $H\to J$ the restrictions of all kernel
isomorphisms, and their composites on the left with restrictions of all
line-to-line isomorphisms. They identify the two CD families, including
their centralizer polarities. Their inverses are the backward maps.
Consider a word of forward maps applied successively to $E$ as long as
each intermediate image stays inside $X$, and likewise for a word of
backward maps. If every forward word stays inside $X$, the join $S$ of
all forward images (including $E$) satisfies $\phi(S)\le S$ for every
forward map $\phi$, hence equality by finiteness. All kernel and line
isomorphisms then carry $S$ onto $S$; in particular it is normal in
$M,N$ by using inner automorphisms before and after a fixed kernel
isomorphism. Thus $1<E\le S\le X\le D$ gives descent.

Choose a shortest exit over **both** directions, say of length $n$.
Write its word as $\phi_n\cdots\phi_1$, initially taking the forward
orientation (otherwise interchange sides in the construction).
Its endpoint is $A_+=\phi_n\cdots\phi_1(E)\le J$. Run the inverse
word on $E$ and call its endpoint $A_-\le H$. All proper subwords
in either direction stay in $X$, so both calculations are defined.
The word identifies the pair $(A_-,E)$ with $(E,A_+)$: at each step
the two intermediate groups lie in the domain, so this is an
isomorphism on their join. Since $E$ is normal and abelian and the
image pair has the same property for its first coordinate, **both**
coordinates are normal abelian in either join. Hence their mutual
commutators lie in their intersection and centralize both.

Although a bare iterated image need not be a member, $XA_+$ and $XA_-$
are members. Indeed set $S_0=E$, $S_i=E\vee\phi_i(S_{i-1})$.
For $i<n$ this is a join of suffix images inside $X$ containing $E$,
and inductively a member in the common interval. Thus
$X\vee\phi_n(S_{n-1})=XA_+$ is a member; use the inverse word for
$XA_-$. Now

$$
 [XA_+:X]=[A_+:C_{A_+}(E)]
          =[E:C_E(A_-)]=[XA_-:X].
$$

Here the first equality uses $C_P(E)=X$, the second the pair
isomorphism, the last optimality and $C_P(X)=E$. Thus the inverse
word exits too. Taking $Y_M=XA_-$, $Y_N=XA_+$ gives the lemma:
$X$ centralizes $E$, each endpoint is abelian, and the $M$ side
projects onto a plane. This proof does not assume a CD member
containing the bottom centralizes the top. $\square$

The word (inverted if necessary so that it goes from $M$ to $N$)
also identifies the commutator maps for $Y_M$ on $E$ and
$Y_N$ on $E$ **with their slots exchanged**, taking each input modulo
its kernel. In particular no element of $E$ can have centralizer
of index two in $Y_N$: it would correspond to an element of $A_-$
with fixed index two on $E$; its action is on $C$ alone since it
fixes $B$, contradicting the strict fixed-index rule outside $J$.

**Transfer.** The same lemma applies to `O4.equalMixed`: the proof
uses equal weight, common line CD families, and the plane projection,
not the parity of $J$. There the preceding observation applied to
$u\in E$ forces $Y_N$ entirely even. It does not apply directly in strict weight.
In the present even leaf when $b_0=q$ both actions satisfy $[B,J],[C,H]\le I$
by normality and the two centralizer identities.

## 3. A cyclic exclusion for $a>1$

Write $A=M/H=D/F$, $T=N/J\simeq A$. I prove:

1. If $L/X$ is cyclic, then $a=2$.
2. In this cyclic $a=2$ case, $J/X$ must be nonabelian and
   $L/X$ cannot lie in $\Phi(A)$ (identify $L/X=LF/F$).
3. Even that case is impossible. Thus **$L/X$ and $A$ are both
   noncyclic** for $a>1$.

For the first assertion use this norm bound. If $g$ induces an
automorphism of order $2^m$, $m\ge2$, on a finite abelian 2-group $B$, and
$V_{m-1}=(g^{2^{m-1}}-1)B$ has order at least four, then

$$ |V_0|\ge 2^{2m-1},\qquad V_i=(g^{2^i}-1)B. $$

The last nonzero group is inverted by $g^{2^{m-1}}$ so cannot be
cyclic: inversion on a cyclic group of order divisible by four is
not a square automorphism (reduce modulo four). Thus its involution
space has dimension at least two. Each
$V_{i+1}=(1+g^{2^i})V_i$ is contained in $V_i$, and on this last
involution space $1+g$ is nilpotent. Its kernel has dimension at
least one, and the kernel of each power $(1+g)^{2^i}$ for $i\ge1$
has dimension at least two. Multiplication of the index bounds proves
the claim.

Let $\ell X$ generate $L/X$, of order $2^m=2a$.
Its action on $B$ is faithful by $C_P(B)=H$. The last involution
has fixed index at least four, and $|V_0|=[B:I]=2^{m+1}$.
Thus $m\le2$, proving (1). At $m=2$, $V_1$ is an elementary
plane and $1+\ell$ on $V_0$ has kernel of order two. Hence
$V_1\not\le I$: otherwise that plane would be fixed by $\ell$
and killed by $1+\ell$. In particular $\ell$ has order four
on $B/I$ of order eight.

Here are the elementary order-eight automorphism facts needed.
A cyclic group of order eight has no automorphism of order four.
For $C_4\times C_2$ the automorphism group has order eight
(four choices of the order-four image, two of the independent
involution) and is dihedral: the shears adding the involution
generator to the long generator and adding twice the long generator
to the short generator are involutions whose product has order four.
For $C_2^3$ a Sylow 2-subgroup is upper unitriangular, also dihedral
of order eight. Thus the centralizer in a 2-subgroup of an element
of order four is its cyclic group, and the Frattini subgroup has
exponent at most two. The latter already excludes $L/X\le\Phi(A)$.
Also $[B:I V_0]=2$: on $B/I$ an order-four automorphism cannot have
fixed index one or two (a difference image of order two is fixed
pointwise and the automorphism squares to the identity); a nonzero
fixed point exists by orbit counting.

Suppose $J/X$ is abelian. Its image on $B/I$ then has order four,
so the kernel in $J/X$ is a line generated by $jX$ outside $L/X$.
The map $j-1$ on $B$ takes values in $I$, kills $I$, and kills
$V_0$ by commutation with $\ell$. Its image therefore has order at
most two and is nontrivial by $C_P(B)=H$. Consequently $X\langle
j\rangle$ is a CD member: its centralizer in $E$ has index two,
as $j$ fixes $C$. Every order-four subgroup of $J/X$ other than
$L/X$ either is cyclic or contains $jX$ (the group is the direct
product of $\langle\ell X\rangle$ and $\langle jX\rangle$).
In fact **no** order-four member over $X$ is possible. Such a
member would be a cover: if it contained a member of index two
over $X$, the length from $X$ to $J$ would be three, whereas the
equal length on the $H$ side is at most two. A cyclic cover of
index four is excluded by c4 H2.3; its proof applies to the
section since $X,E$ are normal and the dual fixed subgroup has
index four in $E$. The noncyclic possibility contains the line
just found.

The paired first exit therefore has $b_0=8$ and $Y_N=J$. But then
$[B,J]\le I$, contrary to $\ell$ having order four on $B/I$.
This proves (2). The norm bound also gives $2^{2m-1}\le [B:U]=4a[I:U]$
for every order-$2^m$ element of $A$, $m\ge2$, whether or not
$L/X$ is cyclic.

### 3a. The nonabelian possibility: counting involutions twice

Continue with $L/X$ cyclic of order four. Write
$K=LF/F\triangleleft A$, $T_0=DJ/J<T$, $V=FJ/J\le T_0$ and

$$ Q=D/FL=A/K=T_0/V.$$

Here $|K|=4$, $|V|=2$, $[T:T_0]=2$ and $V$ is central in $T$.
The character $\chi:Q\to C_2$ describing inversion on $L/X$
is well defined because $F,L$ centralize $L/X$. It is invariant
under $t$ since $\operatorname{Aut}(C_4)$ is abelian. Moreover

$$ \chi(t^2J\bmod V)=1 $$

in additive binary notation. Indeed $J/X$ is nonabelian, so a
representative $t^2d$ of $J-L$ inverts $L/X$. The action of $t^2$
itself there is trivial, so $d$ inverts, and $dJ=t^{-2}J$.
The map $T_0\to C_4$ given by $2\chi$ therefore extends to $T$
by sending $tJ$ to $1$: it respects conjugation and the coset
representative's square. In particular every involution of $T$
lies in $T_0$.

The action of $A$ on $B/I$ induces a surjection onto a dihedral
group of order eight, with $K$ mapping isomorphically to the rotation
subgroup: there is an order-four rotation and an element inverting it,
and the Sylow bound above is eight. Taking the preimage of a reflection
subgroup splits $A=K\rtimes Q$, with action $\chi$. Consequently

$$ \Phi(A)=K^2\times\Phi(Q). $$

Indeed modulo this product the group is elementary, both factors are
generated by squares, and $\Phi(Q)$ acts trivially on $K$.

Write $i(Y)=|\{y\in Y:y^2=1\}|$. Above each $q\in Q$ with
$q^2=1$, there are two such elements in $A$ if $\chi(q)=0$ and
four if $\chi(q)=1$. But

$$ 2i(Q)\le i(A)=i(T)=i(T_0)\le2i(Q), $$

where the final bound uses $|V|=2$. Thus $\chi$ vanishes on all
involutions of $Q$. This is impossible as follows.

We have $|\Phi(T)|=2|\Phi(Q)|$ by the splitting and $A\simeq T$.
Now $\Phi(T_0)$ maps onto $\Phi(Q)$ and lies in the kernel of
$2\chi$ whereas $(tJ)^2\in\Phi(T)$ does not. Hence
$[\Phi(T):\Phi(T_0)]=2$ and $\Phi(T_0)\simeq\Phi(Q)$.
Since $\Phi(T)\simeq C_2\times\Phi(Q)$, it has twice as many
square roots of one as $\Phi(T_0)$. One lies outside $\Phi(T_0)$,
in the coset $(tJ)^2\Phi(T_0)$, and projects to an involution
of $Q$ with $\chi=1$. This proves (3). $\square$

### 3b. At $a=2$ both $H/X$ and $J/X$ must be elementary (all $e$)

Here $L/X$ is a Klein four by §3. Put $K=LF/F$, $V=FJ/J$,
$Q=D/FL$, $T_0=DJ/J$ as above. We first exclude nonabelian
$J/X$. It would be dihedral of order eight since it contains
the elementary plane $L/X$. The paired exit cannot be full
since $Y_N/X$ is abelian. Therefore both paired sections have
order four and are covers: a line above $X$ on the $M$ side is
impossible, and on the $N$ side an intermediate would give length
three instead of at most two. In particular $Y_N/X$ is a second
elementary plane, intersecting $L/X$ in the central line $rX$.

The action of $K$ on $B/I$ is faithful. Indeed a nontrivial
kernel is a nontrivial normal subgroup of $J/X$ inside $L/X$,
so contains $rX$. Put $S'=C_B(Y_N)$, of order $2|I|$;
the cover injection $r-1:B/S'\to S'$ would take values in
$I$. Every $g\in J$ commutes with $r$ modulo $X$ and fixes
$I$ pointwise, so by equivariance $g$ acts trivially on $B/S'$.
Choose $g\in L-X$ and $h\in Y_N-X$ with $[g,h]X=rX$.
Then $(h-1)(g-1)B=0$ while $(g-1)(h-1)B\le(g-1)S'$ has
order at most two. Their difference must have image of order
four, since the products of the two automorphisms differ by
the action of $r$. This contradiction proves faithfulness.

Just as in §3a, conjugation on $L/X$ defines a nonzero
$t$-invariant character $\chi$ on $Q$, detecting $t^2J\bmod V$:
the entire $P$-image in $\operatorname{Aut}(C_2^2)$ has order
at most two, and $t^2d\in J-L$ acts nontrivially for any
such representative. Thus every involution of $T$ is in
$T_0$. But the image of $A$ on $B/I$ is dihedral of order
eight (a faithful Klein four and an element acting nontrivially
on it). Lifting a complementary order-two subgroup splits
$A=K\rtimes Q$. Above every square root of one in $Q$ there
are at least two in $A$, since an involution on a binary plane
fixes at least a line; above the identity there are four.
Therefore $i(A)>2i(Q)\ge i(T_0)=i(T)$, impossible.

If the now abelian $J/X$ contained an element of order four,
its square would be in $L/X$ and have fixed index at least
four on $B$. The norm proof in §3 then gives fixed index eight
for the element itself, so its fixed group is $I$ and it acts
with order four on $B/I$. The entire abelian argument of §3
now applies with this element as $\ell X$: it needs only these
two properties, not $\ell\in L$. So $J/X$ is elementary.

If $b_0=4$, $H/X$ is the product of the elementary plane
$Y_M/X$ and the complementary central line $F/X$. If $b_0=8$,
$H/X$ is abelian with $[C,H]\le I$ by §2. An order-four
element would have square outside $X$ of fixed index at least
four on $C$, so the norm argument would force order four on
$C/I$, again impossible. This proves the assertion.

## 4. EE1: the power cut

Here $a=1$, $F=X$, $A=D/X$. The following strengthens the cyclic
observation of `leaf_O4_equalEven_yes.md`. For any $k\ge1$ write
$Y^{2^k}$ for the subgroup generated by $2^k$-th powers. It is
impossible to have

$$
 1\ne A^{2^k}\ \le\ \big((D\cap J N^{2^k})/X\big)^2.
$$

Indeed $G_v/J=(N/J)\times C_2$ since a lift from $H$ squares into
$X$ and commutes with $N$ modulo $X$. Thus
$[C,G_v^{2^k}]=[C,N^{2^k}]$ for all three lines. Any
$g\in D\cap J N^{2^k}$ acts trivially on $B/I$: this plane has
2-automorphism groups of exponent at most two, and $J$ acts trivially
by the cover calculation. Since $2B\le I$, in additive notation

$$
 (g^2-1)B=(g-1)(1+g)B\le(g-1)I\le [C,N^{2^k}].
$$

The displayed hypothesis implies $[B,M^{2^k}]\le[C,N^{2^k}]$
as $H$ centralizes $B$. Both groups have equal order by the
kernel isomorphism and are nontrivial by faithfulness of $A$ on $B$.
Their equality gives common descent by the rule
$Y\mapsto[Z(H_Y),Y^{2^k}]$.

In particular if $A$ is cyclic of order $e$, take $2^k=e/2$ and
$dX$ a generator. Then $dJ$ has order $e/2$ in the cyclic group
$T$, so $d^{e/4}J$ lies in $T^{e/2}$, and its lifted square
generates $A^{e/2}$. This also handles $e=4$ without supposing
$d$ itself a square in $D$.

## 5. EE1: $[I:U]=2$ is impossible, with no restriction on $X$

This uses the local action idea of the L4b YES note. The decisive
change is to transport **the action on $E/C$**, not to require that
$f^{-1}(E)$ supplement $X$. In particular the argument also works
when both transported centres stay inside $X$.

The case $I=U$ is already impossible: $D>L$ and $D$ fixes $IW$ of
index two in $C$. Suppose $[I:U]=2$. Since $JD>J$ centralizes
$UW\le C$ of index four, $e/2=[JD:J]<4$ by strict nonoptimality
in $N$. Thus $e=4$, and by §4 both $A=D/X$ and $T=N/J$ are
elementary planes. Take $D=X\langle d,\ell\rangle$ with
$L=X\langle\ell\rangle$. Then $t^2\in J-L$, so $J/X$ is
generated by $t^2X,\ell X$. The line $\langle\ell X\rangle$
is central in $N/X$, and $[d,t]\in L$ since $T$ is abelian.
Consequently $J/X$ is central in $N/X$. Also $H/X$ is central
in $P/X$, since $[H,P]\le H\cap D=X$.

Write the abelian subgroup $E$ additively, using $T_1,V,L_1$ for
the differences of conjugation by $t,d,\ell$ respectively. Take
$i\in I-U$. Then $V$ kills $U$, and $Vi=r$ is a nonzero involution:
otherwise $d$ would fix $IW$ of index two in $C$. The action on
$I/U$ is trivial, so $r\in U$. As $t,d$ commute on $I$,
$r$ is fixed by $t$ and lies in $R$. Put $\alpha=T_1u=z$.

### 5a. The two planes

The two injections of $B/I$ into $I$ given by $t^2-1,L_1$
are $d$-equivariant by centrality of $J/X$ in $N/X$. If $d$
acted nontrivially on $B/I$, a nonzero vector of its difference
image there would give two independent elements of $V(I)=\langle
r\rangle$, impossible. Thus these injections take values in
$C_I(d)=U$. Repeat with $t$, using $T_1(U)=\langle\alpha\rangle$,
to get trivial action on $B/I$ and images in $R$. The same argument
with two independent directions of $H/X$ works on $C/I$, since
$H/X$ is central in $P/X$. Hence

$$
 [B,N]\le I,\qquad [C,N]\le I,\qquad [B,J],[C,H]\le R.
$$

Now $(t^2-1)B=T_1((1+t)B)\le T_1(I)$, since $2B\le I$.
The left side is a plane, and $[I:R]=4$. Thus $T_1(I)$ is a
plane, $C_I(t)=R$, and $T_1(I)\le R$ since $t^2$ fixes $I$.
Write $\beta=T_1i$, independent of $\alpha$. Replacing $t$ by
$td$ works as well: $(td)^2X$ is either $t^2X$ or $t^2\ell X$.
Hence $\beta+r$ is independent of $\alpha$, so
$r\notin\{\beta,\beta+\alpha\}$.

We have $2B,2C\le U$. Indeed for either bottom the doubles
are in $I$ by the plane quotient. A double outside $U$ would
map under $V,T_1$ to two distinct nonzero elements in $2I$
(one is $r$, the other $\beta$ or $\beta+\alpha$), although
$|2I|\le2$. In particular $4E=0$, and $V(B)\le U$ since
$V(B)\le I$ is killed by two and fixed by $d$ (as $d^2\in X$).

### 5b. The operator square

Choose $p,q_1$ representing a basis of $B/I$ with
$(1+t)p\equiv u$ and $(1+t)q_1\equiv i$ modulo $R$. Indeed
$1+t$ maps $I$ into $R$ since $T_1(1+t)I=0$, and induces an
isomorphism $B/I\to I/R$ by the injection for $t^2-1$.
Write $[d,t]\equiv\ell^k\bmod X$ with $k=0,1$.
The difference $T_1 V-V T_1$ on $B$ equals $k L_1$:
the two products of the conjugations differ by $\ell^k$,
whose differences lie in $R$ and are unchanged by the products.
But $V T_1p=0$ since $2p\in U$, and $T_1Vp\in\langle\alpha\rangle$.
The cover gives $L_1p$ independent of $(t^2-1)p=\alpha$.
Thus $k=0$, and **$N/X$ is abelian**. Commuting the operators
on $p,q_1$ gives

$$ Vp\in R,\qquad T_1 Vq_1=r,\qquad r=\alpha,\qquad Vq_1\in u+R. $$

### 5c. Transport without a supplement

Fix a kernel isomorphism $f:M\to N$. Set $Y=f^{-1}(X)$ and
$E_0=f^{-1}(E)$. For any $h\in E_0$ and $g=d,\ell,d\ell$, put
$c_g=[h,g]$. **Always $c_g\in B$**: §5a gives
$[E,N]=[BC,N]\le I\le C$, and $f(B)=C$. Also $h^2\in B$
has order at most two since $E/C$ is elementary and $4E=0$.
Because $N/X$ is abelian, $[d,\ell]\in Y$, which centralizes
$E_0$. Hence $d,\ell$ commute as operators on $E_0$ and

$$ V c_\ell=L_1 c_d\in R,\qquad c_\ell\in I+\langle p\rangle. $$

The second assertion follows since $Vq_1\notin R$ whereas $Vp,V(I)$
lie in $R$. I claim that $[h,\ell^2]=(1+\ell)c_\ell$ takes at most
two values as $h$ varies. If $2I=0$ this follows since $1+\ell$
kills $I$. If $2I\ne0$, then $2I=\langle2i\rangle$ has order two,
and

$$ T_1(2q_1)=2i\ne0,\qquad T_1(2p)=0 $$

by the choice of the basis and $4E=0$. Thus $2I=\langle\alpha\rangle$,
$2q_1\in u+R$ and $2p\in R$. We have $|2B|=|2C|\le4$ since
$C/I$ has a basis represented by $w$ and one more element.
Therefore $2p\in\langle\alpha\rangle$ (already $2q_1$ and
$\alpha$ are independent). The $q_1$ coordinate of $h^2\in B$
vanishes because $2q_1\notin R$ and $h^2$ has order at most
two. Hence

$$
 2c_\ell=[h^2,\ell]\in\langle L_1p\rangle,\qquad
 2c_\ell\in\langle\alpha\rangle .
$$

Here $E_0$ is abelian and contains $B$. Independence gives $2c_\ell=0$,
so $(1+\ell)c_\ell=L_1c_\ell$ again has at most two values.

If $f(\ell)$ were odd, $f(\ell)^2\in J-L$ and its commutators
on $E$ would have order four by the cover. This contradicts the
claim transported by $f$. Thus $f(\ell)$ is even. As $\ell\notin H$,
$f(\ell)J=dJ$ is the unique nonzero even coset. Therefore

$$ f(I)=f(C_B(\ell))=C_C(d)=UW $$

by containment and orders. In particular $I$ is elementary.

### 5d. The kernel isomorphism fixes $\alpha$

We do **not** assume $f(R)=R$. Instead, $f(i)\in UW-W$ since
$f(U)=W$ and $f(I)=UW$. Also $f(d)$ is odd, since its image in
$T$ is independent of $f(\ell)J=dJ$. Consequently

$$
 f(\alpha)=f([i,d])=[f(i),f(d)]=[u,t]=\alpha.
$$

It remains to recognize the same vector in the three lines. Since
$M=HD$, §§5a–b give $[B,M]\le U$. Thus $[C,N]\le W$ by isomorphism,
and in fact $[C,N]\le R$ by $[C,N]\le I$. Also $[C,H]\le R$.
So $[C,P]\le R$, and $2C\le R$ since $2C\le U$ and $T_1(2C)=0$
by $T_1(C)\le I$ and $2I=0$.

### 5e. The line incidence calculation (finite certificate)

In each $G_v$, the subgroup $C$ is its intrinsic CD bottom, $J$
its intrinsic top, and $R=\Omega_1 Z(G_v)$ by the elementary-centre
action. Consider the biadditive commutator map

$$
 (G_v/J)\times(C/R)\longrightarrow [C,G_v]\le R,\qquad
 (gJ,cR)\longmapsto[c,g].
$$

Its dimensions on the left are three and four: $G_v/J=T\times C_2$,
$[C:R]=16$. Choose a fourth basis vector $c_0$ extending $u,i,w$
modulo $R$, and a lift $h_v\in H$ of each nonzero direction. In bases
$t,d,h_v$ and $u,i,w,c_0$ the entries are

$$
 \begin{pmatrix}
 \alpha & \beta & 0 & \tau\\
 0 & \alpha & 0 & \delta\\
 0 & 0 & z_v & \eta_v
 \end{pmatrix}.
$$

The first two rows were proved above; $H$ fixes $I$ and $H/X$
acts linearly by these differences. Thus the last row for the
third line is the sum of the last rows for the first two. Each
nonzero row combination has image of size at least four by the
fixed-index rule on $C$.

For $0\ne y\in[C,G_v]$, let $r(y)$ count nonzero inputs in the first
space for which the image on the second space contains $y$, and $s(y)$
the analogous count with the roles reversed. The sorted list of pairs
$(r(y),s(y))$ is intrinsic, hence the three lists must agree.

**Finite fact.** For every such triple with equal lists, $\alpha$ is
the unique lexicographic maximizer of $(r,s)$ in each line.
Here is the exhaustive verification; the standalone implementation
is `leaf_O4_equalEven_tensor.py` (standard Python, run without `-O`).
Binary vectors are bitmasks, sum is XOR. No bound on $|R|$ is needed.

1. Work only in the span of the eight entries
   $\alpha,\beta,\delta,\tau,z_1,\eta_1,z_2,\eta_2$.
   Normalize the independent first two to 1,2. As $\delta$ is
   independent of $\alpha$ by the second row, take $2,3,4$ in turn.
   For each further entry try every old vector and **one** new basis
   vector (if the old span has dimension $b$, try $0,\ldots,2^b$
   inclusive). This is exhaustive by extending a basis at each first
   independence. Require the three pairs $(z_v,\eta_v)$ independent
   within each pair, using the sum for the third pair.
2. For each line separately recode its span by first independence
   in the same way, with $\alpha$ still 1. Form the $7\times15$
   array of evaluations at every pair of nonzero inputs, by taking
   all subset sums in the two slots. Reject if any row together
   with zero has size less than four.
3. For each nonzero vector in that **line's** span, count rows and
   columns containing it, sort the list, and discard unequal triples.
   For every remaining line the last pair has first coordinate six,
   is strictly larger than the penultimate pair, and is the pair
   for vector 1. The run prints `equal-profile triples: 2835`.

Thus every line isomorphism preserves $\alpha$. The nonzero central
line $\langle\alpha\rangle\le D$ now gives descent by §5d. This
closes the entire small-$I$ cut, not just the moved-centre case.

## 6. EE2 at $a=2$: the nontrivial quotient action is impossible

Here $e=4$, $I=U$, $D=FL$, $M=HL$, $[F:X]=2$,
$[L:X]=4$, and $A\simeq L/X\simeq T$ is elementary by §3.
Write $v_0$ for a representative of the nonzero element of $F/X$.
Then $t^2\in J-L$ and $J/X$ is abelian: $t$ acts on the plane
$L/X$ with order at most two. Also $t^4\in X$. Indeed if
$t^4\in L-X$, the action of $t$ on $B$ has order eight and its
fourth power has fixed index at least four. The norm bound of §3
requires $[B:C_B(t)]\ge32$, whereas $[B:R]=16$.
Thus $J/X$ is elementary.

**Claim.** Necessarily

$$
 [C,H]\le U,\quad [B,J]\le U,\quad 2B,2C\le U.
$$

If $b_0=8$ in §2, the commutator inclusions hold, and the rest
will follow below. Otherwise $b_0=4$ and $Y_M,Y_N$ are covers
of $X$: on the $M$ side this follows from the plane projection.
On the $N$ side any proper intermediate member has index two above
$X$ and would give length three from $X$ to $J$, impossible by
equality of lengths. Now $Y_M/X$ is elementary and complementary to
the central line $F/X$, so $H/X$ too is elementary. In the
$b_0=8$ case we need this last assertion separately: $H/X$ is
abelian by §2 and acts by differences into $U$ on $C$ with $U$
fixed. These differences double to zero, and the action is faithful,
so it is elementary as well.

In the cover case put $S=C_C(Y_M)$. Then $[S:U]=2$ and $[C:S]=4$.
The two independent cover directions induce injections $C/S\to S$
with injective sum (apply c4 H2.3 on $E$ and restrict to $C$).
They commute with $v_0$; its action on $S$ has difference image of
order at most two as it fixes $U$. Hence $v_0$ acts trivially on
$C/S$, or the injections would send a nonzero vector to two
independent elements of that image. As $C_C(H)=U$, we obtain

$$ [C,H]\le S,\qquad [C,Y_M]\le C_S(v_0)=U. $$

The identical reasoning on $B$, with any complementary element
of $J/X$ outside $Y_N/X$, gives $[B,J]\le S'=C_B(Y_N)$ and
$[B,Y_N]\le U$. Here $[S':U]=2$.

On either bottom $V=B$ or $C$, if all the corresponding top
differences land in $U$, then $2V\le U$ by the elementary $U$
and the exact fixed subgroup $U$. If not, take the complementary
element $g$ and $c\in V$ with $p=(g-1)c$ outside $U$ in the
index-two extension $S'$ or $S$. Since the fixed group on that
extension under $g$ is exactly $U$, and $g^2$ acts trivially,

$$ 0\ne(g-1)p=-2p,\qquad (g-1)(2c)=2p . $$

Thus $p$ has order four and $2c$ is in the same nonzero coset
modulo $U$ as $p$ (the cover quotient is elementary). In particular
$c$ has order eight. Since $B\simeq C$, this alternative occurs on
both sides or neither.

Suppose it occurs. On $C$ the fixed subgroup $UW=C_C(v_0)$
is elementary of index four. Consequently $|\Omega_1(C)|=|C|/4$:
the reverse size bound follows from the existence of an order-eight
element. So $2C$ is cyclic of order four; the same holds for
$2B$. Write $\Omega=\Omega_1(B)$, $[\Omega:U]=2$, and
$B=\langle b\rangle+\Omega$ for $b$ of order eight.

The plane $Y_N/X$ is precisely the kernel of the $J/X$ action
on $2B$: its differences on $B$ lie in $U$, and a complementary
direction moves $2b$ by the preceding calculation. As $t$ acts
on the cyclic group $2B$ with square one, $t^2\in Y_N$. Let
$\ell X$ generate $(Y_N\cap L)/X$, a line since $t^2$ is outside
$L$. This line is $t$-invariant, so $t$ commutes with $\ell$
on $B$. Write $t b=n b+s$, $n$ odd, $s\in\Omega$, in additive
operator notation; $n$ is odd since the action on $2B$ is invertible.
Then

$$ (t^2-1)b=(t-1)s . $$

Choose $p_*\in\Omega-U$. Its coset modulo $S'$ is nonzero
since $S'-U$ consists of order-four elements. The direction
$t^2X$ in the cover must move $p_*$. As $(t-1)p_*\in U$,
this gives $(t^2-1)p_*=\alpha=[u,t]$. Moreover $s\notin U$:
otherwise both $b$ and $\Omega$ have differences under $t^2$
inside $\langle\alpha\rangle$, contradicting rank two.
But then, using $(\ell-1)B\le U$ and commutation on $B$,

$$
  (\ell-1)p_*=(\ell-1)s=(\ell-1)(t-1)b
      =(t-1)(\ell-1)b\in\langle\alpha\rangle ,
$$

contradicting independence of the two cover evaluations at $p_*$.
This proves the claim.

In fact $[C,P]\le R$ in the surviving case. By isomorphism
$[C,N]\le W$ since $[B,M]=[B,L]\le U$. For $h\in H$,
$[h,t]\in F$, and $G_{hD}/J$ is abelian precisely when
$[h,t]\in X$ (for $h\notin F$). The map $H/F\to F/X$ given
by $[h,t]X$ is linear since $F/X$ is central of order two.
At least one line quotient is abelian, hence all are by isomorphism
and the intrinsic $J$. Thus $h,t$ commute on $C$. On $C$ this gives

$$ (h-1)(t-1)C=(t-1)(h-1)C
   \le \langle [w,h]\rangle\cap\langle\alpha\rangle . $$

Choose $h$ with $[w,h]$ nonzero and different from $\alpha$.
Then $(t-1)C\le C_W(h)=R$. Hence for **every** $h$ the displayed
images vanish and $(h-1)C\le C_U(t)=R$. This proves the assertion,
since $P=\langle H,J,t\rangle$. It implies also $2C\le R$ because
$2C\le U$ and $[C,t]\le R$.

## 7. EE2 at $a=2$: the remaining action has large image

In this section use §6 and write

$$
 \beta:(C/U)\times(H/X)\longrightarrow R,\qquad
 \theta:(B/U)\times(J/X)\longrightarrow U
$$

for the two commutator maps. Each input has binary dimension three;
$H$ fixes $U$ and so does $J$. The maps are bilinear.

**Claim.** $|[C,H]|\ge8$ (in particular $|R|\ge8$). Also, if
there is no member strictly between $X$ and $H$, then
$|[C,N]|\ge8$.

If $[X,H]$ is a cover, §2 necessarily pairs the two **full**
maps, up to interchanging their slots and isomorphisms of the input
and image spaces. Indeed the word identifies $(A_-,E)$ with
$(E,A_+)$, and one takes each input modulo its centralizer of the
other. These quotients are $H/X,E/B=C/U$ on one side and
$E/C=B/U,J/X$ on the other. Every nonzero input to either
map has image dimension at least two. For the $H/X$ slot this
uses the strict fixed-index bound on $C$; for $C/U$, an image of
dimension one would give a plane in $H/X$ centralizing an extra
vector modulo $U$, hence a member of index four above $X$. Zero
is excluded by faithfulness. Pairing transfers both bounds.

Suppose $|[C,H]|=4$. Then for every nonzero functional on this
plane the contracted scalar form of $\beta$ is nonsingular: on
the $H/X$ side each nonzero vector has the whole plane as image,
and the input dimensions agree. Thus every nonzero $C/U$ input
also has rank two, precluding an intermediate member. The same
conclusions hold for $\theta$ by full pairing.

Conjugation by $t$ acts on the image plane of $\theta$. It cannot
act by a transvection: choose a fixed nonzero functional and a
second one differing from its translate by that functional.
The corresponding invertible $3\times3$ matrices $A_1,A_2$ are
simultaneously equivalent to $A_1,A_2+A_1$, by the action on
the two slots. Then $A_1^{-1}A_2$ is similar to
$A_1^{-1}A_2+1_3$, contrary to the traces in odd dimension.
So $t$ acts trivially on the image.

This is already impossible for a full cover. In fact $t$ acts
with square one on both inputs of $\theta$ ($t^2\in J$, and
$[B,J]\le U$). If it moves a vector of $B/U$, the nonzero
difference pairs to zero with the $t$-fixed space of $J/X$,
of dimension at least two. This contradicts rank at least two.
If it acts trivially on $B/U$, then

$$ (t^2-1)B=(1+t)(t-1)B\le (1+t)U=\langle\alpha\rangle,$$

also impossible since $t^2X$ is nonzero. This proves the first
claim.

For the second claim work again in a full cover. Put $\Lambda=L/X$,
$s=t^2X$ and $P_0=[B,L]=[B,M]$. Suppose $|[C,N]|=4$, so $P_0$
is a plane by isomorphism. As just shown, the action of $t$ on
$B/U$ cannot be trivial. Moreover $t$ must move $\Lambda$: if it
fixed $\Lambda$ then it would fix all $J/X=\langle\Lambda,s\rangle$,
and a nonzero difference in $B/U$ would pair into
$(t-1)U=\langle\alpha\rangle$ with the whole of $J/X$.
And $t$ must move $P_0$: otherwise a nonzero difference in
$\Lambda$ would pair trivially with the fixed plane of $B/U$.

Take a nonzero fixed direction $l$ of $\Lambda$. Its rank-two
map has kernel a line $\langle p\rangle$ in $B/U$; hence $p$
is fixed by $t$. Then $\theta(p,\Lambda)$ is a line (the
fixed subgroup of $L$ on $B$ is $U$) invariant under the
nontrivial action of $t$ on $P_0$. Therefore it is the line
$(t-1)P_0=\langle\alpha\rangle$. But $\theta(p,s)$ is also
in that line, by applying $(1+t)(t-1)$ to a representative
of $p$. This contradicts rank at least two at $p$. $\square$

## 8. EE2 at $a=2$: the two-dimensional $[C,N]$ cut

Here is a stronger restriction if $P_1=[C,N]$ is a plane. Write
$P_0=[B,M]=[B,L]$, also a plane by isomorphism. Then

* $P_1$ is intrinsic on **each** line, so $P_1\ne P_0$ by descent;
* $16\le |[C,H]|\le32$, and $b_0=4$;
* $\alpha\in P_0\cap P_1$, so their intersection is precisely
  $\langle\alpha\rangle$.

**Proof.** By §7 there is a member $Y$ strictly between $X$ and $H$.
Then $Y/X$ is a plane complementary to $F/X$ and is a cover of $X$.
Write $f_0=v_0X$ for the nonzero direction of $F/X$. The map
$\beta(-,f_0)$ has image precisely $P_1$: its kernel on $C$ is
$UW$ of index four and $v_0\in N$. Choose $c$ representing the
nonzero element of $C_C(Y)/U$; it is independent of $w$ modulo
$U$ since $w$ is moved by every nonzero $Y/X$ direction. Extend
$u,c,w$ by $x$ to a basis of $C/R$.

For each nonzero $h\in Y/X$, use the commutator tensor on its line
in the bases $tJ,v_0J,hJ$ (using lifts for $h$) and $u,c,w,x$ modulo
$R$. These are indeed binary spaces: §6 gives abelian line quotients,
$t^2\in J$, $H/X$ elementary, and $2C\le R$. The matrix is

$$
\begin{pmatrix}
 \alpha & b & 0 & d\\
 0 & p & 0 & q\\
 0 & 0 & z_h & k_h
\end{pmatrix},
\qquad \langle p,q\rangle=P_1,\quad b,d\in P_1 .
$$

The line lists of §5e agree and every nonzero row combination has
rank at least two. At least one last row has an entry outside $P_1$
by §7. The following small check is in `leaf_O4_equalEven_tensor.g`,
functions `EEPlaneProfile`, `EEPlaneRun`:

1. Normalize $\alpha=1$ and $(p,q)=(1,2)$ or $(2,1)$; change $x$
   by $c$ if needed when $p\ne\alpha$. Adding $u$ to $c,x$ independently
   normalizes $b,d$ to $0$ or $2$ without changing the last two rows.
2. Extend the span $0,1,2,3$ one entry at a time for the two independent
   last rows as in §5e; the third is the sum. Apply exactly the two
   tests (row ranks and equal sorted lists) above. Discard triples
   entirely in $P_1$.
3. There are 228 triples left. In every line the span has dimension
   four, and the three nonzero vectors of $P_1$ have profiles strictly
   greater lexicographically than all other vectors.

This proves intrinsicity, and in particular $|[C,H]|\ge16$, since
the line image is spanned by $P_1$ and the last row, all in $[C,H]$.
Also $[C,G_v]$ is the direct sum of $P_1$ and that last row's image.

For the upper bound write $\Lambda=L/X$, $s=t^2X$. Each nonzero
$l\in\Lambda$ induces a map from $B/U$ onto $P_0$, by the strict
fixed-index test on $B$. Its kernel is a line generated by $p_l$.
These three lines are distinct since $C_B(L)=U$. The three $p_l$
are independent: otherwise, writing $p_{l+m}=p_l+p_m$, the two
nonzero values $\theta(p_l,m)$ and $\theta(p_m,l)$ agree, say with
value $v$. At a vector outside this plane the $l$ and $m$ values must
both lie outside $\langle v\rangle$, so their sum lies in it. That
contradicts surjectivity for $l+m$. Moreover the three lines
$\theta(p_l,\Lambda)$ are distinct: each pair is the pair of basis
images for the remaining direction. In particular $t$ acts by the
same permutation on the three $l$, the three $p_l$, and the three
nonzero outputs of $P_0$.

If the permutation is nontrivial, $(t-1)P_0=\langle\alpha\rangle$,
and the fixed space of $t$ on $B/U$ is a plane. There the $s$-map
has image in $\langle\alpha\rangle$, by $(t^2-1)=(1+t)(t-1)$ and
$(1+t)U=\langle\alpha\rangle$. If the permutation is trivial, that
bound holds on *all* of $B/U$. Either way $|[B,J]|\le8$, so full
pairing is impossible by the just proved lower bound for $[C,H]$.
Hence $b_0=4$. Now $Y_N/X$ contains a nonzero $l\in\Lambda$ and
a direction $s+m$ with $m\in\Lambda$. Its common fixed line in
$B/U$ must be $\langle p_l\rangle$. In the trivial-permutation case
$m$ cannot lie in $\langle l\rangle$, since the $s$-map has rank
at most one and every direction in the cover has rank two. Thus
$\theta(p_l,s)=\theta(p_l,m)\ne0$, giving $\alpha\in P_0$ also in
this case. Finally $|[C,Y_M]|=|[B,Y_N]|\le8$ by pairing. Adjoining
the $F/X$ direction adds at most a plane, proving the upper bound.
This proves the three restrictions. $\square$

## 9. Exact disposition and controls

Use the stated equal-even hypotheses throughout. The following
subpredicates are disjoint, and every possible witness lies in one
of them. All are **open**, not existence assertions. In every row
require $A=M/H$ noncyclic and the existence of a pair as in the
display of §2 with abelian quotient sections.

* **EE1r:** $a=1$, $[I:U]\ge4$, and the containment of §4 fails for
  every $k\ge1$ with $A^{2^k}\ne1$. In particular
  $e/2<2[I:U]$ by applying strict weight to $JD>J$ with $UW$.
* **EE2s:** $a=2$, $e=4$, with $H/X,J/X$ elementary, $[B,J]\le U$,
  $[C,P]\le R$, $2B\le U$, $2C\le R$. Require $[C,N]$ of order four,
  $|[C,H]|\in\{16,32\}$, $[C,N]\cap[B,M]=\langle\alpha\rangle$,
  and the pair of §2 with $b_0=4$.
* **EE2t:** same $a,e$ and elementary, commutator and double
  inclusions as EE2s, but $|[C,N]|\ge8$ and $|[C,H]|\ge8$.
  These exhaust $a=2,e=4$ since already $[C,F]$ has order four.
* **EE2l:** $a\ge4$, $e=2a$, $L/X$ noncyclic.
* **EE3s:** $a=2$, $e>4$, $H/X,J/X$ elementary.
* **EE3l:** $a\ge4$, $e>2a$, $L/X$ noncyclic.

For EE2l and EE3l the exponent bound in §3 is an additional filter.
Only the paired exit and its even-image consequence in §2 are claimed
for `equalMixed`. In particular §5 requires $U\le I$, which fails there.
Neither the candidate in the YES log nor the controls below supply a
witness. The proof gives no reason to assume the paired exit is full,
that an individual transport preserves $D$, or that the planes $P_0,P_1$
coincide in §8. These are obstacles to extending the present cuts.

**Mechanical checks.** Run the three GAP files from `research/mo-163306`,
and the optional Python cross-check without optimization. The two incidence
calculations above are exhaustive within their stated binary predicates.
The following are only *local* tests, not full witness searches:

* `leaf_O4_equalEven_uniform.g`: small groups through 128 (sampled at
  64,128) and one unitriangular example, testing dual indices for
  abelian escaping members and double commutators in the normal case;
  iterated first-exit examples from powers of a dihedral group; Sylow
  actions on small abelian groups; the operator and norm checks on
  candidate 6 from the YES log. A noncentral interior is possible, so
  no argument here requires $E C_X(Q)=X$ for an escaping member $Q$.
* `leaf_O4_equalEven_rows.g`: small quotient controls through 128
  (sampled at 64,128), 107 cyclic and 98 elementary kernels in the
  dihedral quotient test, 51 strict cyclic root excesses and 138
  Frattini witnesses. The abelian long-generator test gives 64 actions
  and 256 commuting partners, and the trace test gives 48 normalized
  nonsingular binary pencils.
* `leaf_O4_equalEven_tensor.g`: 2,835 EE1 equal-profile triples and
  228 EE2 triples, of which 128 have joint span of dimension four.
  `leaf_O4_equalEven_tensor.py` independently recodes each EE1 line
  rather than working in the joint span and gives the same 2,835.
