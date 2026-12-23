# `leaf_O8` — colouring Chermak–Delgado chains (L3)

**Claim: proved informally.** O8b falls to the colour histogram.
For O8a, a transported cyclic interval and the action on elementary CD
members yield the contradiction. All notation refers to the minimum witness in
`Skeleton.lean`, not the order-specific cases of earlier rounds.

## Input and notation

Use `Branch 1 1`, $b=2$, `Common`, $s\ge2$, $q=4$, $H_N D=N$ as in
`leaf_O8`. I use L2 `leaf_O8_draft.md` Lemmas 1–6 with the proofs and
normalizations checked in `leaf_O8_review.md` §§1–6. In particular:

* $D=M\cap N$, $P/D=\langle tD\rangle\times V$, where $N/D=\langle
  tD\rangle=C_4$ and $M/D=V=C_2^2$. For lifts $m_i$ of the three
  nonzero directions, $H_i=D\langle m_i\rangle$, $G_i=N\langle m_i\rangle$.
* $D,M,N,G_i$ are all their own Chermak–Delgado (CD) tops and have
  identical maximum measure. Their centres are elementary, respectively
  $S,U,W,R$, with $R=Z(P)$ and $U\cap W=R$. Moreover $C_P(D)=S$.
  These facts use the full-projection reduction and two minimality
  descents, not the assertion that $P$ has the same maximum measure.
* On $S$ write $T=t-1$, $A_i=m_i-1$, using additive notation.
  We may take $S=R\oplus\langle u,w,x\rangle$, $W=R+\langle w\rangle$,
  $U=R+\langle u\rangle$, $Tx=u$, $Tu=e\in R\setminus0$, $TW=0$.
  Indeed the image of $T$ modulo its intersection with $W$ has
  dimension one. Since $A_i$ kills $U$ and $A_iw=z_i$ are the three
  distinct nonzero elements of a central plane $Z$, commutation with the
  $A_i$ puts $Tx$ in $U$: to see this without assuming the basis,
  start with any $x$ with $T^2x=e$ and $u_0\in U\setminus R$.
  Then $Tu_0=e$ by L2 Lemma 3, so $Tx=u_0+w_0$ with
  $w_0\in W$. If $w_0\notin R$ then $A_iTx=z_i$ for
  all $i$, whereas $TA_i x\in TS\cap W=\langle e\rangle$, impossible.
  Set $u=Tx$. Now $A_i x\in W$, and $A_i^2=0$, so $A_i x\in R$.
* The upper cyclic chain $D<N_2=D\langle t^2\rangle<N$ is CD. Its
  length forces a CD chain $D<H_1<M$ by isomorphism, modularity and
  duality (L2 Lemma 4). A line is CD precisely when $A_i$ has rank one.
  Change $x$ by $w$ if needed so that $A_1 x=0$. Put $c=A_2x=A_3x$;
  here $A_3=A_1+A_2$ since the images lie in $R$. We have $c\ne0$
  since $S^M=U$. The two-line case O8b is $c=z_2$ or $z_3$. The
  one-line case O8a is $c=z_1$ or $c\notin Z$.

## 1. A coloured length invariant

For a finite group $X$, write $A^*=C_X(A)$ for CD members. Label a
cover $A<B$ in its CD lattice by

$$([B:A],\ [B,A^*]).$$

The second coordinate is an **actual subgroup**, not an abstract type.
It is nontrivial by the double-centralizer property. The multiset of
labels along any saturated chain between fixed endpoints is independent
of the chain, and duality preserves each label.

Indeed CD meets are intersections, joins are set products, and $*$ is
an order-reversing involution (the optimizing-pair inequalities in the
L2 review). If $I=B\cap C$, $J=BC$, compare $I<B$ to $C<J$. The
indices agree. Also $I^*=B^*C^*=C^*B^*$ and $J=CB$. Hence

$$[B,I^*]=[B,C^*]=[J,C^*].$$

For instance in the first equality write the second entry as a factor
in $B^*$ times one in $C^*$; the former commutes with the first entry.
The last equality uses $[C,C^*]=1$ in the same way. The two sides
of any diamond therefore have identical label multisets. Induct on
interval size, comparing distinct penultimate members via their meet
(they both cover the meet by modularity); this proves chain independence.
Duality preserves the index by equality of measures and preserves the
subgroup since $[B,A^*]=[A^*,B]$.

For index two, the subgroup label has order two. In fact for $b\in B$,
$a\in A^*$ the commutator centralizes $A$ since $b$ normalizes $A$ and
$a$ centralizes it. It centralizes $B^*$ by the dual argument. Thus it
belongs to $B\cap A^*$, so $A^*$ normalizes $B$ and $B$ normalizes
$A^*$. Both actions on the respective index-two quotients are trivial,
so the commutator belongs to $A\cap B^*$ and commutes with both
groups. The commutator pairing now factors bilinearly through two
groups of order two and is not trivial. Call the unique nonidentity
element of the label the **colour**.

If $Y$ is one of our CD-top groups inside another $X$ with the same
maximum measure, then $\mathcal C(Y)$ identifies with the interval
$[Z(Y),Y]$ of $\mathcal C(X)$ **including the labels**: a $Y$ optimum
cannot acquire a larger centralizer in $X$, while a member of this
interval has centralizer contained in $C_X(Z(Y))=Y$. Thus the
multiset for $X$ is that for $Y$ plus twice the labels above $Y$.

All steps above $D$ in the chosen chains in $M,N$, and above $N$ in
$G_i$, have index two. Consequently every larger-index label occurs
identically in all five groups. If there is one, the subgroup generated
by all larger-index labels is nontrivial, lies in $D$, and is given by
an isomorphism-invariant rule in all five groups. This contradicts
minimality by quotient descent (F13). Likewise any colours occurring
an odd number of times give a common nontrivial descent. Thus **all
covers have index two and all colour multiplicities are even**; here a
cover in any of these lattices extends to a saturated chain.

## 2. The two increment equations

Let $d_X(a)$ be half the multiplicity of colour $a$ for $X$, zero
elsewhere in $P$. Write $d=d_D$, $n=d_N$, and $\delta_a$ for the
point mass at $a$. The equations are

$$d_M=d+\delta_{z_1}+\delta_c,\qquad
n=d+2\delta_e,\qquad d_{G_i}=n+\delta_{z_i}.$$

Indeed the lower of the two upper cyclic covers has label
$[N_2,S]=\langle e\rangle$, and the upper one has
$[N,\ker T^2]=\langle e\rangle$. The two plane labels are
$[H_1,S]=\langle z_1\rangle$ and $[M,U+\langle x\rangle]=\langle
c\rangle$. The last label is $[G_i,W]=\langle z_i\rangle$.

Isomorphism preserves the histogram of this function, including zeros
when padded to $P$. The sum of squares for the overgroups implies

$$n(z_1)=n(z_2)=n(z_3)=:h.$$

**O8b closed.** Here $c\in\{z_2,z_3\}$. If $e$ equals one of the
two incremented plane colours, then relative to $n$ the change to
$d_M$ is $-1,+1$ on two equal entries, impossible. Otherwise the
change is $+1,+1,-2$ at values $h,h,n(e)$. Equality of sums of
squares would give $4h-4n(e)+6=0$, again impossible.

## 3. O8a reductions

If all five supports are identical then their generated subgroup gives
descent, since the cyclic chain contributes $e\ne0$. More generally
one may descend whenever the generated subgroups agree.

**If $c=z_1$**, then $e=z_1$ would give $h\ge2$ and common support.
Otherwise the changes $+2,-2$ relative to $n$ give $n(e)=h+2$.
Thus $e\notin Z$. Positive $h$ would again give common support, so
$h=0$, $d(e)=0$.

**If $c\notin Z$**, first suppose $e=z_1$ or $e=c$. The change from
$n$ is $-1,+1$; the decremented entry starts at least at two, so the
other starts at least at one by histogram equality. Hence $h>0$ and
support is common. Otherwise we have

$$\{h,n(c),n(e)\}=\{h+1,n(c)+1,n(e)-2\}$$

as multisets. The two increased entries must start at $j,j+1$ in some
order, and $n(e)=j+2$ (match the largest, then the other entries).
In particular $e\notin Z$. Positive $j$ yields common support, so
$j=0$ and $d(e)=0$.

**The alternative $h=1,n(c)=0$ is also impossible.** Let $L$ be
generated by the support of $d$. It contains $Z$. The five colour
groups are $L\langle c\rangle$ for $M$, $L\langle e\rangle$ for $N$
and the three overgroups. By equal orders and descent, neither $e$
nor $c$ is in $L$. Call a supported colour redundant if it is in
the subgroup generated by all other supported colours. Adding either
central involution outside $L$ leaves redundancy of every old colour
unchanged and gives a nonredundant new one. But the sum of the
normalized multiplicities of redundant colours has increased by one in
$M$ compared with $N$: $z_1=z_2z_3$ is redundant. This contradicts
isomorphism.

Consequently only the following two O8a possibilities survive:

1. $c=z_1$, $e\notin Z$, $d(e)=d(z_i)=0$.
2. $c\notin Z$, $e\notin Z$, $e\ne c$, $d(c)=1$, $d(e)=d(z_i)=0$.

In either case, $L=\langle\operatorname{supp}d\rangle$ contains
neither $z_1$ nor $e$. Indeed the kernel colour groups are now
$L\langle z_1\rangle,L\langle e\rangle$, and if both equal $L$ then
the first overgroup colour group equals $L$, hence so do the others
by inclusion and equal orders. This gives descent. In case 2, $c$ must
be nonredundant in the support of $d$ by the same redundancy count.
Any multiplicity at least three is untouched in all five groups, so
there is none by descent.

In fact $L\le R$. First $L$ is normal in $P$, being characteristic
in $D$. Any element of $L\cap S$ with $x$-component would give
$e\in L$ by applying $T^2$, one with only $u,w,R$ components but
nonzero $u$-component gives $e\in L$ by $T$, and one with nonzero
$w$-component alone modulo $R$ gives $z_1\in L$ by $A_1$. Thus
$L\cap S\le R$. Consequently each colour of $D$ outside $R$ is
noncentral in **all five** groups. The outer colours are all central,
so the noncentral colours, if any, give descent.

## 4. Transporting a cyclic interval, not just its length

Call a colour $a$ *cyclic* in $X$ if there are CD members $A<B$,
$A\trianglelefteq B$, $B/A=C_4$, with a saturated chain of two
covers of colour $a$, and $E=C_X(A)$ elementary abelian. This is
intrinsic. In $N$, $e$ is cyclic via $D<N$.

If $a$ does not occur in the outer increments of $X=M$ or $N$,
cyclicity is equivalent in $D$ and $X$. The upward implication is
the labelled interval lemma. Downward, replace $A,B$ by
$(A\cap D)S,(B\cap D)S$. The interval cannot lose any step: the
interval $AD\le BD$ is transposed from a terminal subinterval of
$[A,B]$, so is trivial by the disjoint colours. Similarly
$A\cap S=B\cap S$ by transposition of an initial subinterval.
Hence $B\cap D$ maps onto $B/A$ with kernel $A\cap D$, and adjoining
$S$ on both sides preserves this quotient since $S$ centralizes $D$.
The two transpositions preserve the labels. The new lower member's
centralizer in $D$ is $(E\cap D)S$ by CD duality, still elementary.

In both remaining cases, among colours with normalized multiplicity
two, $N$ has the colours of multiplicity two in $D$ plus $e$, while
$M$ has those same colours of $D$ plus $c$. The old colours are not
outer increments in either group. Counting cyclic colours of this
multiplicity by isomorphism therefore proves:

**There exists such a cyclic interval $[A,B]$ of colour $c$ in $M$.**
Put $F=C_M(B)$. Since $E$ is abelian, $F\le E\le A$. In a chain
through $F,E,A,B$, the intervals $[F,E]$ and $[A,B]$ already account
for all four copies of $c$; there is none below $F$ or above $B$.
In particular $B\not\le H_1$, because $[H_1,M]$ has colour $c$.
Thus $BD=M$ (the unique CD line is $H_1$), and $AD=H_1$ or $M$ since
the quotient $M/AD$ is cyclic. For any CD member $J$, the labels below
it are the sum of those below $J\cap S$, those from $S$ to
$(J\cap D)S$, and those from $D$ to $JD$, by transposition. This
accounts for the steps in both dual intervals simultaneously.
Write $S_1=U+\langle x\rangle$, the centralizer of $H_1$.

## 5. Case 1 ($c=z_1$) is impossible

Here all four copies of $c$ are outside $[S,D]$. We cannot have
$AD=M$: both steps of $[A,B]$ would then be below $S$ in the
accounting, forcing $B=A(B\cap S)$, contrary to the exponent of
$B/A$. Thus $AD=H_1$. The cyclic interval
uses one step above $D$ and therefore one below $S$. Hence
$A\cap S=S_1$, $B\cap S=S$, $ED=H_1$, $FD=D$. In particular
$B\cap D=(A\cap D)S$, and $E\cap D=F S_1$ by counting.

We use the following **absence test**. For $J$ a CD member in $D$,
if $d_0\in D$ satisfies $[d_0,J]\le Z$, then $[d_0,J]=1$.
Indeed take the first noncentralized step of a saturated chain from
$S$ to $J$. The commutator map to the central plane is a homomorphism,
so at that step it has image of order two. Writing $C$ for the upper
member of the step, the commuting pair
$(C_C(d_0),\langle C_D(C),d_0\rangle)$ must optimize (loss two,
gain at least two). Therefore $C_C(d_0)<C$ is a CD cover whose colour
is in $Z$, impossible since $d(z_i)=0$. More explicitly the second
member of the pair must equal $C_D(C_C(d_0))$, and the order-two
label contains the nonidentity commutator from $[C,d_0]$. This
argument works on any interval if $d_0$ centralizes its lower end
and the central subgroup bounding the commutators contains no colour
of the interval.

Choose $b\in B$ of projection $m_2D$, and $y\in E$ of projection
$m_1D$. Then $bA$ generates $B/A$; $b^2\in (A\cap D)w$.
Consequently $[y,b^2]=z_1$. The element $b$ normalizes $E$ and
centralizes $F$, so $[y,b]\in E\cap D=F S_1$ and
$[[y,b],b]=z_1$ (expand $[y,b^2]$, using that $E$ is elementary).

Write $Y_0=B\cap D$ and $L_0=C_D(Y_0)=FS$. Since $y$ centralizes
$A$, $[y,Y_0]\le Z$; also $[b,L_0]\le Z$. Let $Y$ be the product
of all $P$-conjugates of $Y_0$, and $L_*=C_D(Y)\le L_0$. Both are
$P$-normal CD members of $D$.

We can replace $y$ by $\tilde y\in yL_0$ with
$[\tilde y,Y]\le Z$. Indeed the chosen lift $y^g$ works on each
$Y_0^g$. To glue lifts $a_1,a_2$ in the same $D$-coset working on
$Y_1,Y_2$, the difference $a_1^{-1}a_2\in D$ centralizes
$Y_1\cap Y_2$ modulo $Z$, hence exactly by the absence test. It
therefore belongs to $C_D(Y_1)C_D(Y_2)$ by CD duality. Adjusting
each lift by its own centralizer gives a shared lift, working on
$Y_1Y_2$. Iterate, starting at $Y_0$. Since $[b,L_0]\le Z$ and
$L_0=FS$ centralizes $[y,b]\in FS_1$, the replacement preserves
$[[\tilde y,b],b]=z_1$.

By normality and the absence test, $[\tilde y,P]\le L_*$: compare
$\tilde y$ and each conjugate on $Y$, using $P/D$ abelian. Likewise
$[b,P]\le Y$ by comparing lifts on $L_*$. Modulo $Z$, the two
iterated brackets $[[\tilde y,P],b]$ and $[[b,P],\tilde y]$ vanish.
Equivalently, conjugating $p=[\tilde y,b]$ by $g\in P$ replaces the
two entries by $\tilde y l,bv$ with $l\in L_*,v\in Y$; modulo $Z$
the extra factors commute with the opposite entries and with each
other, and $p\in L_*\cap Y$ commutes with both. Hence $[p,P]\le Z$.
The absence test gives $p\in S$. Now $Tp\in Z\le R$ gives
$p\in UW$, so $[p,b]\in\langle z_2\rangle$, contradicting
$[p,b]=z_1$. This closes case 1.

## 6. Two invariants of the elementary CD members

For each colour $a$, write $\ell_a(H)$ for the **unhalved** number
of occurrences on a chain from the bottom to a member $H$ in the
ambient CD lattice. This is an increasing valuation, i.e.
$$\ell_a(JK)+\ell_a(J\cap K)=\ell_a(J)+\ell_a(K),$$
by the transposition argument. Its total is $2d_X(a)$; duality
replaces a value by its complement in that total.

Write $J\sim_a K$ if $\ell_a(JK)=\ell_a(J\cap K)$. This is a lattice
congruence: replacing a member by a larger one of equal valuation
does not change the valuation after join or meet with any member,
by the valuation identity and monotonicity. For transitivity, if
$J\sim_a K\sim_a L$ then the valuation on $JKL$ equals that on
$K$, and likewise for the triple meet. It follows also that the
largest member of valuation zero is the join of all such members.

Let $J_X$ denote the join of all **elementary abelian CD members** of
$X$ and put $j_X(a)=\ell_a(J_X)$. Call $a$ active in $X$ if some
elementary CD member $C$ has $C\not\sim_a C^g$ for some $g\in X$.
Both statistics are intrinsic, with colours transported by isomorphisms.

If $D\le X$ as here and $a$ is absent from the two outer intervals,
every elementary CD member $C$ of $X$ is equivalent to
$C_0=(C\cap D)S$, an elementary CD member of $D$. This follows
by separately intersecting with $D$ and adjoining $S$: the lost or
gained labels are outer ones. Conversely every elementary CD member
of $D$ is one of $X$. On $[S,D]$ the valuation and congruence agree
with those for $D$. Therefore $j_X(a)=j_D(a)$, and activity is tested
on the elementary CD members of $D$ under the $X$-action. This last
assertion uses $D\trianglelefteq X$ and the fact that all colours
are in $R$, so conjugation preserves the congruence.

**Elementary action lemma.** If $d_X(a)=1$, conjugation by every
element of $J_X$ fixes the $\sim_a$-class of each elementary CD
member. Here all covers have index two and $a$ is central.

First, two elements $v,w$ in two elementary CD members have
$(vw)^4=1$. The members permute, so write $wv=v'w'$ in the reverse
order with $v'$ in the first, $w'$ in the second. Then $wv'=vw'$
and $w'v=v'w$. Hence $ww'$ commutes with $v$ and $v'$ and
$(vw)^2=vv'w'w$ has square one. In particular $v$ and $v^w$
commute.

Suppose $C\not\sim_a C^w$ for $C$ elementary CD and $w$ in another
elementary CD member. We must have $\ell_a(C)=1$ (it is at most
one since $C\le C^*$). Let $K$ be the largest member of valuation
zero and $Y=K^*$, of valuation two. The member $(C\cap Y)K$ is
equivalent to $C$; it and its conjugate by $w$ have meet of valuation
zero, necessarily $K$. Take a cover $K<B\le (C\cap Y)K$, necessarily
of colour $a$. Then $B=K\langle v\rangle$ with
$v\in C\cap Y$ by modularity and index two. The members $B,B^w$
have meet $K$, hence join of valuation two. Yet both centralize
$B\cap Y=(K\cap Y)\langle v\rangle$: $K$ and $Y$ commute, and
$v^w$ commutes with $v$. This is impossible since $(B\cap Y)^*$
has valuation one. Products of the elementary generators now give
the assertion for $J_X$.

## 7. Case 2 ($c\notin Z$): the cyclic interval must move an elementary member

Assume the remaining multiplicities from §3:
$d(c)=1$, $d(e)=d(z_i)=0$, $c\ne e$. Compare $j$ by isomorphism,
first for colours of normalized multiplicity one, then for those
of multiplicity two. The unchanged colours cancel by §6, giving

$$j_M(z_1)=j_N(c)=j_D(c),\qquad
j_M(c)=j_N(e)\le3.$$

The bound holds since all elementary subgroups of $N$ lie in $N_2$,
and the last step has colour $e$. No elementary CD member of $M$
projects onto $V$. Otherwise $J_M D=M$ and $S\le J_M$, so both
outer copies of $z_1$ occur below $J_M$; hence $j_D(c)=2$. But
$J_D\le J_M$ would then give $j_M(c)\ge 1+2+1=4$, counting the
lower outer copy, the internal ones and the upper outer copy.

Return to $F\le E\le A<B$ from §4. We have $ED\le H_1$. If
$AD=M$, the two steps in $[A,B]$ project neither above $D$ nor
below $S$: the latter projection is dual to $[FD,ED]$, which
cannot use the line colour $z_1\ne c$. Thus all four copies in the
two dual intervals would be internal, impossible. Hence $AD=H_1$,
$ED=FD$, $E\cap S=S_1$, $F\cap S=U$. Define

$$F_0=F\cap D,\quad K_0=F_0 S,\quad Q_0=(E\cap D)S,\quad
Y_0=C_D(K_0).$$

Here $K_0<Q_0$ is an internal CD cover of colour $c$ and
$\ell_c(K_0)=0$ in $D$, by the accounting in §4. Both are elementary.
Choose $p\in(E\cap D)\setminus K_0$; thus $E=F S_1\langle p\rangle$.

Choose $j=2$ or $3$ with $z_j\notin L$; this is possible since
$z_2+z_3=z_1\notin L$. Write $J=\langle c,z_j\rangle\le R$.
Then $J\cap L=\langle c\rangle$. Choose $b\in B$ projecting to
$m_jD$. We have

$$[b,K_0]\le J,\qquad [p,Y_0]\le\langle c\rangle,\qquad
q=[p,b]\in xF_0,\qquad [q,b]=c.$$

Indeed $b$ centralizes $F$ and acts on $S$ as specified; the second
assertion is the cover label. Since $b^2\notin A=C_M(E)$, it moves
$E$ but centralizes $FS_1$, so moves $p$. Conjugation by $b$ preserves
$E$ and $FS_1$ and acts trivially on their order-two quotient. Thus
$q\in F_0 S_1$, and $[q,b]=[p,b^2]\ne1$ since $E$ is elementary.
This gives the remaining claims by the action on $S_1$.

Let $K$ be the join of the $P$-conjugates of $K_0$ in $D$,
$Y=C_D(K)$, and $Q=K\langle p\rangle$. Then $\ell_c(K)=0$,
and $Q$ covers $K$ with colour $c$. The absence test from §5
applies with $J$ on every CD member below $K$: no label there lies
in $J$. Accordingly the gluing argument of §5 applied to the lifts
$b^g$ on the $K_0^g$ gives $\tilde b\in bY_0$ with
$[\tilde b,K]\le J$, and $[\tilde b,P]\le Y$. Replacing $b$ by
$\tilde b$ preserves the displayed claims: the correction centralizes
$K_0$ and changes $[p,b]$ at most by $c\in F_0$. We use $b,q$
for the adjusted elements.

**Claim: $Q$ is not normal in $P$.** Otherwise $[p,P]\le K$ by the
index two, and $[p,Y]\le\langle c\rangle$ by the cover $K<Q$.
For $g\in P$, the commutator $q^g$ is of the form $[p k,b y]$
with $k\in K$, $y\in Y$. Modulo $J$ the extra entries commute with
the opposite entries and each other. Also $q\in K$ commutes with
$Y$, and $q\in Y$ since $q$ lies in $[b,P]$. Thus $[q,P]\le J$.
Since $q$ centralizes $Y$, the absence argument applies this time
along the chain **from $Y$ up to $D$**: no colour in $J$ occurs
there by duality from $[S,K]$. Thus $q\in S$. Now $Tq\in J\le R$
gives $q\in UW$, impossible since $[q,b]=c\notin Z$.

Choose $g\in P$ with $Q^g\ne Q$. Since $Q,Q^g$ cover $K$, their
join has valuation two in colour $c$. But $Q=KQ_0\sim_c Q_0$,
and $Q_0$ is elementary. It follows that

$$Q_0\not\sim_c Q_0^g\quad\text{in }D,\qquad j_D(c)=2.$$

## 8. Case 2: the overgroups forbid that movement

First $j_M(z_1)=2$ gives an elementary CD member escaping $D$ in
$M$: the upper copy of $z_1$ must be used. Its projection is $H_1/D$
by §7. Adjoin $S_1$, which centralizes it and is CD in $M$. The
result is elementary CD with its dual contained in $H_1=C_M(S_1)$.
It is therefore optimal in $H_1$, and in $G_1$ since $H_1\le G_1$
and the maximum measures agree. In particular $G_1$ has an elementary
CD member outside $N$. All elementary CD members of $N$ are such
members of each $G_i$, and any elementary CD member of $G_i$ contained
in $N$ but not optimal there might in principle contribute extra
members. To see directly that **each** $G_i$ has an escaping one,
compare instead $j_{G_i}$ on normalized multiplicity-one colours.
The old colours of $N$ are unchanged by the labelled interval argument
of §6 with $N$ in place of $D$ (use its elementary centre $W$).
Only the new colour $z_i$ is added. It has $j_{G_1}(z_1)=2$
since $W$ and an exterior member lie in $J_{G_1}$. Thus
$j_{G_i}(z_i)=2$ for every $i$, proving the assertion. Choose
$g_i\in G_i\setminus N$ in an elementary CD member.

For every $a$ of normalized multiplicity one in $N$, we have also
$d_D(a)=d_{G_i}(a)=1$. The elementary action lemma in $G_i$ shows
that $g_i$ fixes the class of every elementary CD member of $D$
in colour $a$, since the congruence restricts unchanged. Thus for
any colour of multiplicity one common to $M$ and $N$, activity in
$M$ implies activity in $N$: it is enough to test elementary members
of $D$ by §6, and $P$ is generated by $N$ and the $g_i$. All actions
on $D$ preserve the congruence because the colours are central.

We also need that **$z_1$ is inactive in $M$**. Let $C$ be any
elementary CD member. If $C\le D$ then $CS$ contains $S$ and lies
in $D$. In that interval all members are equivalent in colour $z_1$.
More precisely, $\ell_{z_1}(C)$ is entirely accounted for by
$C\cap S$ since $d(z_1)=0$; hence $C\sim_{z_1} C\cap S$, and this
intersection is fixed by $M$ (the interval $[U,S]$ is a chain).
If $C$ is exterior, it projects onto $H_1/D$. Adjoining $S_1$ is
harmless for this congruence since $[U,S_1]$ has colour $c$.
Assume then $S_1\le C$; take $y\in C\setminus D$ and let
$V_0=C_D(C\cap D)=(C_M(C)\cap D)S$. Then $[y,V_0]\le\langle z_1\rangle$.
For $m\in M$ the two lifts $y,y^m$ agree modulo $D$ and their
difference centralizes $V_0\cap V_0^m$ by the absence test. Thus
they differ by an element of
$$C_D(V_0)C_D(V_0^m)=(C\cap D)(C^m\cap D)S.$$
After adjustment by elements of $C\cap D$ and $C^m\cap D$,
respectively, the two lifts differ by $s\in S$ (use $S=Z(D)$).
Both are involutions, so $s$ commutes with the first, i.e. $s\in S_1$.
Thus $C\cap C^m$ still projects onto $H_1/D$. This accounts for its
upper copy of $z_1$ and gives $C\sim_{z_1}C^m$, as required.

Finally compare the **number of active multiplicity-one colours**
in the isomorphic kernels. All the shared ones active in $M$ remain
active in $N$. The only extra one in $M$ is the inactive $z_1$.
Therefore the only extra one in $N$, namely $c$, must also be
inactive. As $d_D(c)=d_N(c)=1$, every element of $N$ preserves
every elementary CD class in $D$ in colour $c$. So do all the $g_i$
by the elementary action lemma. They generate $P$ together with
$N$, contradicting the movement in §7. This closes case 2 and hence
`leaf_O8`.

## GAP check

`o8_colours.g` computes CD members by intersecting element centralizers
and tests **all** incoming covers, independently comparing label
multisets at every merge. It also checks the cyclic repeated-colour
rule in qualifying elementary-centre CD-top sections. GAP 4.16.1:

| order | groups | covers | merges | cyclic chains | plane chains |
|---:|---:|---:|---:|---:|---:|
| 8 | 5 | 12 | 4 | 0 | 0 |
| 16 | 14 | 36 | 12 | 0 | 0 |
| 32 | 51 | 690 | 428 | 3 | 21 |
| 64 | 267 | 4378 | 2448 | 4 | 55 |
| `SG(32,6)` × D8 | 1 | 210 | 136 | 1 | 15 |
| `SG(32,7)` × D8 | 1 | 210 | 136 | 2 | 4 |

The same run also tested the §5 absence test on 224 central-plane
instances and the §4 descent on 18 monochrome cyclic intervals (the
last two product groups supply all 18). The §6 elementary action check
covered 974 generator/member/colour triples, but none moved the
underlying member, so this check was weak. Zero failures. These are
local tests, not examples of O8.
