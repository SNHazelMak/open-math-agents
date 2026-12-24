# O7, L7 — involution detection, the even plane and an order-eight marker

**Partial, order-free.** Both L6 cells **I.low.A and I.low.C are closed**,
including the formerly ambiguous $z\in Y$ alternatives. The argument
actually excludes the minimum *involutory* second layer in either CD
case. It also closes **$e=3$ in both CD cases**,
**I.in with $e=4$**, **I.out with $e=h=4$**, and
**IIa.large with $q_0=8$** (no bound on the bottom or top).
The unsplit Lean statement remains open. The last section lists the
residual cells. For a short audit of the two former I.low leaves,
read §§1–2 only. For the aligned quotient cut, read §§1 and 5;
it is independent of the long point-count argument in §§3–4g.

## 1. Data and accepted reductions

The target is `Skeleton.lean`, `leaf_O7`: a minimum witness, `Branch 1 1`,
`b=2`, `Common`, `s=1`. References to L2–L6 below are relative to `lean/`.
Use $D=M\cap N$, $P/D=C_4\times V$, $V=C_2^2$, with maps $\pi,\nu$
of kernels $M,N$. Put $G_v=\nu^{-1}\langle v\rangle$ for $0\ne v\in V$,
fix $t\in N$ with $\pi(t)$ odd, and write

$$
P_0=\ker(\pi\bmod2),\qquad N_2=N\cap P_0=D\langle t^2\rangle,\qquad
Q_v=P_0\cap G_v.
$$

Every $G_v$ contains an involution outside $N$ (CASETREE F4):
otherwise the equal exterior counts vanish, the involutions of $M,N$
are all in $D$ by their equal counts, and the common subgroup generated
by involutions descends. Every involution is in $P_0$.

Write $B(X)=\Omega_1 Z(X)$,
$E(X)=\{a:a^2\in B(X),\ [a,X]\le B(X)\}$ inside $X$, and
$I_2(X)=\{a\in E(X):a^2=1\}$, a **set** in general.
Fix any isomorphism $f:M\to N$. In the notation of L5 §§1,4,

$$
R=B(P),\quad U=B(M)=R\langle u\rangle,\quad W=B(N)=R\langle w\rangle,
\quad S=B(D)=UW,\quad U\cap W=R.
$$

Here $U,W\le D$, by the branch and F7. Normality and the index-two
extensions of $R$ give

$$
[u,g]=z^{\pi(g)\bmod2},\qquad [w,g]=z_{\nu(g)},\qquad
Z=[w,M]=\{z_v:v\in V\},
$$

where $z\ne1$, $Z$ is a plane in $R$, and $v\mapsto z_v$ is injective:
$B(G_v)=C_W(G_v)=R$ by F7 and uniformity of the fixed index.
In particular $C_M(w)=D$, $C_N(u)=N_2$. We use the accepted
`cosci/c4/test2/report.md` Corollary 4: $E(G_v)\le N$ (common $B(G_v)$).
Thus $S\le E(G_v)\le E(N)\le N_2$, the last inclusion by squaring.
In fact $I_2(G_v)$ contains $S$.

For clarity, these are the CD reductions used, including their scope.
Write $H_X,K_X$ for the top and bottom of the Chermak–Delgado lattice,
$m(X)$ for the maximum product of orders of commuting coordinates.
Optimal coordinates are mutual centralizers; joining one pair of
coordinates and intersecting the opposite pair, and vice versa, proves
the lattice assertions, $K_X=Z(H_X)$ and characteristicity.
Set

$$
H=H_M,\quad J=H_N,\quad K=K_M,\quad C=K_{G_v}\text{ (common)},\quad
m=m(M)=m(N),\quad a=|\pi(C)|.
$$

In particular $K$ is **not** $P_0$. Intersecting a commuting pair in
$G_v$ with $N$ and adding $W$ on both sides never decreases its weight:
an exterior coordinate costs two and forces the opposite coordinate to
miss $w$. Consequently $m(G_v)=m$, $H_{G_v}\cap N=J$ and
$K_{G_v}W=K_N$. The three top indices are equal, hence two by `b`;
$K_N=C\times\langle w\rangle$.

We use the reviewed reduction in `L2/leaf_O7_draft.md`, “Two elementary
estimates” through “Aligned intersection”, with `L2/leaf_O7_review.md`
§3, and `L5/leaf_O7_draft.md` §§3–6 with its review. In detail:

* The cyclic projection bound gives $a=1,2$. In **I** ($a=1$),
  $H_X=X$ for the kernels and lines, and $Z(M)=U$, $Z(N)=W$,
  $Z(G_v)=Z(P)=R$. Here $L=C_P(C)$ has intersections with the five
  groups equal to their CD tops; the two marked quotients in $L$ have
  the required types. Minimality forces $L=P$; descent by the common
  square subgroup of the bottoms makes the centres elementary. Both
  $\lambda=m(P)/m=2,4$ are allowed. The strict-centre conclusion
  of L2 requires $[Z(D):S]=2$, **not** just $m(D)=m$.
* In **II** ($a=2$), $m(P)=4m$, $m(D)=m/4$; put
  $F=H\cap D$, $A=J\cap D$, $T=K\cap D$, $C_0=C\cap D$,
  $I=T\cap C_0$, $j=|\pi(J)|$,
  $b_0=[T:U]$, $q_0=[D:F]=[M:H]$, $n=[H:K]$,
  $p=[T:I]=[F:F\cap A]$. Then
  $M=DK$, $H=FK$, $K/T\simeq V$, $P=NK$,
  $[K,C]=1$, $[K,P]\le T$, $|T|=|C_0|$, $[C:C_0]=2$,
  $T\le A$, $C_0\le F$, $C_D(T)=FW$, $[D:A]=jq_0/4$,
  $j=2,4$, $u\in C$ exactly when $j=2$.
  These are the L2 coupled-product formulas, also recorded in L5 §4.
  The bounds are $n\ge p^2$, $n\ne2$, $q_0\le 2b_0$, $\dim R\ge3$.
  For $p>1$, $C_C(F)=I$: $(JF,C_C(F)W)$ in $N$ has strictly
  suboptimal weight since $JF>J$, so $[C:C_C(F)]>p$, whereas
  $[C:I]=2p$. Thus $Z(P)\le I$. The L5 §6 centre argument
  ($Z(N)=Z(P)\times\langle w\rangle$, $Z(G_v)=Z(P)$ and square
  descent) gives the **same elementary centres** as in I.
  If $FA=D$ then $I$ centralizes $D$ and $K$, so $I\le U$:
  at $j=2$ one has $I=U,p=b_0,q_0=2b_0$, and at $j=4$ one
  has $I=R,p=2b_0=q_0$.
* In **IIa** ($p=1$), $j=2$, $C_0=T$, $A=FW$, $J=FWC$,
  $K,C$ elementary abelian, again giving the elementary centres.
  For $k_v\in K$ lifting $v$, $H_{G_v}=J\langle k_v\rangle$,
  $(H_{G_v})'=F'\langle z_v\rangle\le R$. For the last inclusion:
  $H'=J'=F'$ and adjoining $k_v$ adds just $z_v$. Thus
  $[H',M]=[F',D]\le [J',N]$ with equal orders, and
  $[(H_{G_v})',G_v]=[F',N]$ since $k_v$ centralizes $F$.
  Common descent makes this term trivial, so $F'\le Z(P)=R$.
  This avoids any uncorrected assertion about the exponent of $\Phi(F)$.
* L5 Theorems B and C and §5 (review's audits of §§4–6) exclude $b_0=2$,
  $q_0=4$, and $p=1,b_0=4$, including the old small rows of L3.
  Thus II starts at $q_0\ge8$, $b_0\ge4$ (at least eight for IIa).
  L5 Lemma E excludes $D E(M)=M$: indeed in that case the maps
  $[s,-]$ for $s\in E(M)$ kill squares and commutators of $M$, so
  for $d\in E(N)\cap D$ the elements $d^2,[d,D]$ centralize both
  $D$ and $E(M)$, putting $d$ in $E(M)$. Now $E(N)$ has at most
  two cosets modulo $D$, contradicting equal orders. In II this also
  excludes $[K,M]\le U$, since then $K^2\le Z(M)=U$.

Descent below always means an actual normal $1\ne B\le D$ with
$f(B)=B$ and line isomorphisms preserving $B$. Taking the quotient
preserves the two quotients, the kernel isomorphism and the three line
isomorphisms, contradicting minimality. One fixed kernel isomorphism
suffices; no ambient extension is presumed.

## 2. The minimum involutory layer is impossible (new)

Write $x=f^{-1}(u)$, $y=f(w)$, $\ell=\langle f^{-1}(z)\rangle$,
$Y=f(Z)$, $e=\dim E(M)/U=\dim E(N)/W$.
Since $u$ centralizes $E(N)$, $x$ centralizes $E(M)$, in particular
$w$, so $x\in D$. Its commutator image is $\ell$ of order two.
It cannot be in $S$: there the ranks on $M$ are zero and two.
Consequently $[x,D]=\ell$, since otherwise $x\in B(D)$.
The commuting involutions $x,w$ give at least four cosets in $I_2(M)/U$.
We record a useful identity **without any dimension restriction**:

$$[y,D]=Y.$$

Indeed $f(C_D(x))=C_N(y)\cap C_N(u)=C_{N_2}(y)$, its
order is $|D|/2$, and $[y,t^2]=1$.

**Claim.** $|I_2(M)|>4|U|$. In particular $e=2$ is impossible.

Suppose equality. Then $I_2(M)=S\langle x\rangle$ and
$I_2(N)=S\langle y\rangle$ are elementary groups. The only
involutory breadth-one coset in $M$ modulo $U$ is $xU$:
$[wx,M]=Z\ell$ by first restricting to $D$. Thus $x^t\in xU$,
$\ell\le R$ (its value is fixed), and in $N$ the only such coset
is $uW$, with

$$
[y,N]=Y,\qquad [yu,N]=Y\langle z\rangle .
$$

Here and below “breadth one” means centralizer of index two.
In $G_v$ the only possible involutory breadth-one cosets modulo $R$
are $u,w,uw$, since any element of $yS$ already has rank at least two
on $N$. A breadth-one involution lies in $E(G_v)$: its conjugacy class
has two members, and their quotient is a central involution (equivalently,
the action on the class has kernel of index two, and the element
commutes with its other conjugate). More explicitly the kernel is its
centralizer, normal, so both conjugates lie in the centre of that
kernel and their product is fixed by all conjugations.
The cosets $u,w$ always work and $uw$ works just when $z=z_v$.
Uniform counts therefore give $z\notin Z$.

**Detection.** In each $G_v$, $uR$ is the unique involutory
breadth-one coset whose centralizer contains every involution.
Indeed it contains $Q_v$ (in fact equals it), whereas $C_{G_v}(w)=N$
misses an exterior involution by F4. Hence the **actual line**
$\langle z\rangle$ is preserved by every overgroup isomorphism.
It remains to show $\ell=\langle z\rangle$.

We give the second-layer step explicitly so that extra elements of
order four in $E(M)$ do not affect the argument. First $Y\le R$:
if not, $Y\cap R$ is a line and conjugation can add any $z_v$ to
an element of $Y-R$. Choose $g$ with $Y^g\ne Y$. Since $y^g\in yS$,
$[y,D]\le Y\cap Y^g$ has rank at most one and
$Y^g\le Y\langle z\rangle$ by $[S,N]\le\langle z\rangle$.
Thus $z\notin Y$, yet $[yu,N]$ has rank at most two by restriction
to $D$ and adjoining one generator $t$, a contradiction.

Now $I_2(G_v)$ lies between $S$ and $I_2(N)$ and has constant size.
If all equal $S$, then $g\mapsto [y,g]R$ on $M$ induces an injection
$V\to S/R$: it kills $D$ as $Y\le R$, is linear as $[S,P]\le R$,
and a zero direction would place $y$ in that $I_2(G_v)$.
A nonzero $u$-coordinate gives $Y=[yu,N]$, so $z\in Y$.
On the two directions with nonzero $w$-coordinate,
$[y,g^2]=[y,g][y,g]^g=z_v\in Y$. Hence $Y=Z$, contradicting
$z\notin Z$. Thus $I_2(G_v)=I_2(N)$ on every line and $[y,P]\le R$.
In particular $y$ centralizes $P'$.

Set $r=[x,t]\in U$.

* If $r\in R$, then $x\in I_2(N)\setminus S$. Both $[x,N]$ and
  $[xu,N]$ have rank two (not one by uniqueness, at most two from
  $D,t$). By the two displayed images both equal $Y$. Modulo $\ell$
  their generators $r,rz$ must be the same nonzero element of
  $Y/\ell$. Thus $z\in\ell$.
* If $r\notin R$, then $x\notin I_2(N)$ since $U\cap W=R$.
  Necessarily $y\notin D$: otherwise $[y,P]\le R$ gives
  $y\in I_2(M)\setminus S$, hence $x\in yS$. Thus $y=t^2 d$,
  $d\in D$. The key normalization is
  $x_*=f^{-1}(r)\in M'$, because $r=[x,t]\in N'$.
  Since $r\in uR$, one has $x_*\in xU$, and $t^2$ centralizes $U$.
  Consequently

  $$
  [x_*,t^2]=[x,t^2]=r r^t=z,\qquad
  1=[x_*,y]=[x_*,d]z .
  $$

  The second equality uses $[y,P']=1$, not an assumption that $y$
  centralizes $M$. Thus again $z\in[x_*,D]=\ell$.

In either case $f(z)=z$, so detection and descent through
$\langle z\rangle$ finish the proof. In particular this closes both
I.low.A and I.low.C without requiring a prescribed action on $Y$.

### Relation to the earlier cuts and review corrections

For the original $e=2$ reduction the following are also valid before
the final contradiction. The characteristic intersection of index-two
CD members in $G_v$ is $N_2$, and likewise in $N$; in $M$ it is
$C_M(x)$. For a full CD top, an index-two optimum has centralizer of
order $2|Z(X)|$ lying inside it (otherwise the abelian centralizer
centralizes the whole group); conversely a breadth-one representative
forces that order by the weight bound. Thus the point calculation is
also valid for the CD definition. One has **individually**
$f(D)=C_N(y)$ and $f(C_M(x))=N_2$. Comparing $C_M(E(M))=C_D(x)$
and $C_N(E(N))=C_{N_2}(y)$ gives $[y,D]=Y$ by orders, since $[y,t^2]=1$.
In particular $y\notin D$, as otherwise $y\in xS$.
The common-rule cut of L6 Lemma 5 is descent on any common nontrivial
$\theta(N_2)=\theta(C_M(x))\le D$, including the derived rule
($N_2$ nonabelian by c1 H1.1).

For the intersection test, $Y=[E(G_v),N_2]$ is intrinsic.
Counting point values lying in $Y$ excludes a line $Z\cap Y$;
if $Y=Z$, the same intrinsic rule and $f(Z)=Z$ give descent
(the L5 repair). Now $Z\cap Y=1$. If $Z\cap Y\langle z\rangle$
is a line, then on its direction both points $B=N,Q_v$ have
their own value in $[E(G_v),B]$: for $Q_v$ use that this contains
$Y$ and $z_v$. Elsewhere $N$ fails. A plane intersection is
impossible by $Z\cap Y=1$. The conclusion is **only**
$Z\cap Y\langle z\rangle=1$, not $z\notin Y$.

L6 Lemma 3's profile cut applies with this intersection: modulo $Y$
put $\bar b_v=[y,k_v]Y$ for any lift $k_v\in M$.
For $\bar z\ne0$ the mixed alternative
$\bar b_v\in\bar z+\langle\bar z_v\rangle$ on every direction
would give $\bar z\in\bar Z$ by summing the three relations, impossible.
The remaining uniform profiles are A or C as in L6 §3. In A one can
normalize by $y^*=y$ or $yw$ for the rank computation, **not** for
transport by $f$. If $z\in Y$, both $yW,uyW$ have rank two in
$N$, and $uwR,y^*R,uy^*R$ have rank two in the normalized line
profile; $\langle z,z_v\rangle\cap Y=\langle z\rangle$. None of
these distinctions is needed for the new descent.

## 3. A second squeeze on the even plane (new)

In this section $U$ is central elementary in $P_0$. For $U\le X\le P_0$
put $L(X)=\{b\in X:b^2\in U,\ [b,X]\le U\}$. This is a subgroup.
We claim

$$
\text{if all }|L(Q_v)|\text{ agree, then }L(Q_v)\le N_2\text{ for every }v. \tag{1}
$$

If one escapes $N_2$, its intersection with $N_2$ is $L(N_2)$:
an escaping element already commutes modulo $U$ with $N_2$.
Thus all escape by sizes. Taking exterior representatives on the
three lines, `cosci/c4/test2/report.md` Lemma 1 with ambient $P_0$,
base $N_2$, central subgroup $U$ and trivial error shows the first
two have mutual commutator a central involution or identity in $P_0$.
Here $B(P_0)=U$: such an involution centralizes $M$, and an involution
of $P_0-M$ centralizing $M$ would centralize $w$ and hence lie in
$N_2-D$, excluded by r3 Proposition E. Therefore $L(P_0)$
projects onto $V$.

But $E(N)\le L(P_0)$ in that situation. Indeed for $b\in E(N)\le N_2$,
$b^2,[b,N_2]$ centralize $N_2$ and are killed by the homomorphisms
$[s,-]:P_0\to U$ for every $s\in L(P_0)$, being squares or
commutators in $P_0$. They thus lie in $B(P_0)=U$; also
$[b,L(P_0)]\le U$. Since $L(P_0)\cap M\le E(M)$, this gives

$$4|E(N)|\le |L(P_0)|\le 2|E(M)|,$$

a contradiction. This proves (1).

For a useful intrinsic hypothesis, let $\mathcal P(X)$ consist of
the noncentral involutions of breadth one that commute with every
involution of $X$, modulo its elementary centre. In $N$ it contains
$uW$. If this is the only coset, then on each $G_v$ the only coset
is $uR$: representatives lie in $I_2(N)$, a central representative
in $N$ fails F4 unless central in $G_v$, and of $u,uw$ only $u$
commutes with an exterior involution. Hence both $U$ and $Q_v$
are intrinsic there, so (1) applies. In particular this excludes
any exterior $a\in E(M)$ with $[a,t^2]\in U$, since it belongs to
$L(Q_{\nu(a)})$.

**Consequence for $e=3$ in either case.** Necessarily $E(M)\le D$
and $E(M),E(N)$ are elementary abelian. Otherwise first suppose
$a\in E(M)-D$. By Lemma E, $E(M)\cap D=S\langle x\rangle$.
The three basis vectors modulo $U$ are $w,x,a$. The first two are
commuting involutions and $x$ centralizes the whole layer; by §2
there must be an exterior involution in the layer, so choose $a$
involutory. Since $[a,w]\ne1$, the radical (centre) of this group
is exactly $U\langle x\rangle$. As $E(M)$ is generated by involutions,
every member of $\mathcal P(M)$ lies there, so $\mathcal P(N)$ is
the singleton just considered. Now $x^t\in xU$ by this uniqueness,
$[a,t]\in E(M)\cap D=S\langle x\rangle$, and $[S,t]\le U$.
This intersection is elementary; hence $[a,t^2]=[a,t][a,t]^t\in U$,
contrary to (1). With $E(M)\le D$, $w$ centralizes $E(M)$ as well;
the third basis vector commutes with the first two. The abelian
layer must be elementary by §2.

## 4. The point span in Case I (new)

Let $h$ be the dimension modulo the centre of the span of all
breadth-one representatives in a kernel. Such representatives belong
to $E$ in Case I by the CD inequality in §2. If representatives
$a_i$ form a basis, their binary commutator characters are independent:
the intersection of the kernels centralizes $\langle Z(X),a_i\rangle$,
so its index is at least $2^h$ by the full-top weight bound and at
most that by the characters. Thus a product has image exactly the span
of its contributing values. In particular the point classes partition
by value into the nonzero vectors of the corresponding independent
blocks.

Recall the corrected L5 §2 fibre count. Every breadth-one coset on a
line other than $wR$ restricts to a breadth-one coset in $N/W$ (meaning
representatives modulo $W$), because $E(G_v)\le N$. Each such coset
with at least one breadth-one lift gives exactly one lift modulo $R$
if its value differs from $z_v$, and two if equal: multiplying by $w$
adds $z_v$ to the exterior column. There is also $wR$ of value $z_v$.
In particular all-$z$ with $z\in Z$ is excluded, and more generally
**$z\in Z$ forces $h\ge3$**. Indeed at the direction $z_v=z$
there are at least three points of value $z$ from $u,w,uw$. If
$h\le2$ and there are two values in $N$, each occurs just once.
At least one of the other directions has $z_v$ different from both;
there every value has multiplicity at most one.

Suppose $e=h=3$. By §3 the layers are elementary and $E(M)\le D$.
Decompose $wU$ in a basis of point representatives. It must use at
least two values since $[w,M]=Z$. If exactly two, grouping by value
gives two rank-one elements, each centralizing $D$ since the values
are independent and $w$ centralizes $D$. These involutions would
belong to $S$, impossible. Thus there are three distinct values,
necessarily the three nonzero elements of $Z$, all used. Their
characters restrict to the same nonzero character on $D$, since
their weighted sum vanishes there and the unique relation uses all
three. In particular $[E(M),M]=Z$.

The three point values of $N$ are now exactly the nonzero vectors
of $Y=f(Z)$ and include $z$. The plane $Y=[E(N),N]$ is normal in
$P$, so $Y\le R$: a vector in $W-R$ would contribute all of $Z$
by conjugation, forcing $Y=Z\le R$. If $z\in Z$, the multiplicity
three on the matching direction forces **both** other $z_v$ to be
values in $N$ as well, by the fibre count. Thus $Y=Z$, and all line
value spans equal $Z$ (on the two other directions they already
contain $z,z_v$, and use uniform dimension on the first). Descent
excludes this.

Let $z\notin Z$. Every point representative $b$ of $N$ satisfies
$[b,P]\le R$: its coset modulo $W$ is fixed since it is the only
one of its value. The $w$-coordinate of $[b,g]$ for $g\in M$
therefore factors linearly through $V$. If nonzero it takes value one
on two directions, and $[b,g^2]=z_v$ on both, impossible as $g^2\in D$
and $b$ has rank one on $N$. Thus $E(N)\cap D\le E(M)$.
Choose $b_0\in(E(N)\cap D)-S$ by orders. Then
$1\ne[b_0,D]\le Y\cap Z$, so this intersection is a line, say
$\langle c\rangle$. In $N$ the characters of the two representatives
other than $u$ remain independent on $D$: the only nonzero binary
character vanishing on $D$ is the one belonging to $u$.
Hence $b_0$ is a point representative of value $c$ times an element
of $S$. In $M$ it is also a representative of value $c$ times an
element of $S$, by the common nonzero restriction and the three-value
relation. Multiplying the $M$ representative by $u$ if necessary
therefore gives the $N$ representative modulo $W$, without changing
its $M$ image. It has image $\langle c\rangle$ on $P=MN$, so is
visible on every line. The direction $z_v=c$ now has at least three
points of this value; the other two have no repeated value. This
contradicts uniformity. Consequently **$e=3$ forces $h\le2$ and
$z\notin Z$ in I**.

### 4a. A square test and the two-point span (new)

Here are two useful observation rules.

* If $q\in N_2-D$ is an involution with $[q,P]\le R$, then some
  $d\in D$ has $d^2\in wR$. Indeed, let $T(X)$ be generated by
  elements squaring into $B(X)$, and $T_0$ by elements of $D$
  squaring into $R$. Then $T(M)$ projects onto $V$: multiply each
  exterior involution supplied by F4 by $q$ if necessary to get an
  element of $M$, with square in $R$. But if no such $d$ exists,
  every generator of $T(N)$ is in $T_0\langle q\rangle$, by the
  same adjustment into $D$. This contradicts the equal orders.
  In particular, if $y\notin D$, we can then choose $t=f(d)$, so
  $t^2\in yW$ and $t$ is odd.
* If $b\in E(N)$ satisfies $[b,N]\le R$ and $[b,M]\le S$, then
  $[b,M]\le U$. Indeed for each exterior involution $k$ from F4,
  $[b,k]$ belongs to $S$ and is fixed by $k$ since $k^2=1$.
  Its $w$-coordinate is therefore zero, and $[b,N]\le R$ finishes.

Suppose $e=3$, $h=2$. Write $\mathcal A=E(M)$ and
$\mathcal B=E(N)$, elementary abelian by §3. Choose a second point
$a$ of $M$ independent of $x$ modulo $U$ and put $b=f(a)$.
Then $x,a,w$ are a basis modulo $U$: if $w$ were a product of two
points modulo $U$, they would have independent values and would
both centralize $D$, impossible. Thus $u,b,y$ are a basis modulo
$W$. Write $l,l',z'$ for the nonidentity values of $x,a,b$,
respectively; $f(l)=z$, $f(l')=z'$. Their binary characters on
$M$ for $x,a$ are denoted by $\chi,\chi'$. Both are nonzero on
$D$, and $[b,D]=\langle z'\rangle$ by independence from the parity
character on $N$.

Let $\rho$ be the rank of $(\chi,\chi')$ on $D$. Comparing the
centralizers of the two layers gives

$$4\cdot 2^\rho=[M:C_M(\mathcal A)]=[N:C_N(\mathcal B)]
 =2[D:C_D(y)\cap C_D(b)].$$

In particular when $\rho=2$ the restrictions of $y,b$ on $D$
are jointly onto $Y\times\langle z'\rangle$, so **every** element
of $yS\langle b\rangle$ has rank at least two on $D$.
Also $\mathcal A=\mathcal B$ is impossible: the centralizers would
be $C_D(\mathcal A)$ and $C_D(\mathcal A)\langle t^2\rangle$,
of different sizes.

In $N$ the action of $P$ preserves the span of the two points and
fixes $uW$, so $b^g\in bS$ and $z'\in R$ (the value is unchanged
also when the point values coincide). Thus $[b,M]\le U$ by the
second rule. If $z'\ne z$, then $bW$ is fixed individually and
$[b,P]\le R$. We use the following detection in that distinct-value
case. The only possible points in $G_v$ are $wR,uR$ and lifts of
$bW$ by the fibre count. A lift is called visible if it is a point.
If $z'\in Z$, visibility on the matching direction would give
multiplicity three against at most one elsewhere; hence $bW$ is
invisible everywhere by equal point counts. If $z'\notin Z$, it
is visible everywhere or nowhere. In all cases either $uR$ is the
unique point commuting with all involutions, detecting $z$, or
the two points with this property detect the plane
$\langle z,z'\rangle$ in all lines. This uses F4 to discard $wR$,
not an assumption that line maps preserve $N$.

**First suppose $b\notin D$.** For every $g\in P$ we have
$y^g\in yS\langle b\rangle$ by the invariant point span, and in
fact $y^g\in yS$ since $[y,g]\in D$. Hence $Y=[y,D]$ is normal
in $P$, giving $Y\le R$, and $[y,M]\le U$ by the second rule.
Consequently $\mathcal B\cap D\le\mathcal A$. If $z'=z$, then
$l'=l$ and $\rho=2$ (otherwise $xa$ centralizes $D$).
But $\mathcal B\cap D$ contains an element of $yS\langle b\rangle$
and all of $\mathcal A$ has rank at most one on $D$, impossible.

Now $z'\ne z$. Conjugation by $t$ fixes or swaps $xU,aU$.
In a swap $l'=lz$ with $l,l'\notin R$. An element of
$(\mathcal B\cap D)-S$ would have $D$-image in
$\langle l,l'\rangle\cap R=\langle z\rangle$. Yet
$z'\notin Y$ since $l'\notin Z$, so multiplying $y$ by $b$
cannot lower its rank on $D$ (project modulo $\langle z'\rangle$).
Thus both points are fixed modulo $U$.

For $c=x,a$ write $[c,t]\in u^{\epsilon_c}R$. Then
$[c,t^2]=z^{\epsilon_c}$ and $c\in\mathcal B$ exactly when
$\epsilon_c=0$. Write $b=t^2 d$, $d\in D$. If either exponent
vanishes, the corresponding point belongs to
$(\mathcal B\cap D)-S$, so $\rho=1$ by the rank comparison.
The other exponent is one since $\mathcal B\cap D$ has dimension
one modulo $S$. The two restricted characters coincide, and the
first vanishes at $d$ because that point commutes with $b$.
Thus the other point has commutator $z$ with $b$, contradicting
$[b,D]=\langle z'\rangle$.

Both exponents are therefore one. As in §2,
$x_*=f^{-1}([x,t])\in M'\cap xU$ commutes with $b$ since
$[b,P]\le R$. Hence $l=z$. Also $[a,b]=z(l')^{\chi'(d)}$
belongs to $\langle z'\rangle$, forcing $zl'=z'$ since $l'\ne l$.
Thus $f$ fixes both $z$ and the plane $\langle z,z'\rangle$
setwise, contradicting detection and descent.

**Now suppose $b\in D$.** Then $b\in\mathcal A$. Equal values
would force $z=l$ by restriction to $D$. On each line $z$ is
detected: it is either the unique repeated value or the value of
the unique point commuting with all involutions, according as
there is another visible lift or not. This gives descent.

Take distinct values. After multiplying $b$ by $w$ if necessary
it has $M$-image of rank at most one modulo $\langle z'\rangle$.
Indeed modulo $U$ we can arrange that it is $x,a$ or $xa$;
the last has image in $\langle l,l'\rangle$ containing $z'$.
This map modulo $\langle z'\rangle$ kills $D$, so has a nonzero
kernel direction in $V$. Hence $bW$ is visible somewhere and
therefore everywhere, with $z'\notin Z$. In fact we can choose
a single representative $b_*$ with $[b_*,P]=\langle z'\rangle$:
modulo $\langle z'\rangle$ its exterior map before adjustment has
each value either $0$ or $\bar z_v$. The three nonzero
$\bar z_v$ are distinct, so linearity gives either the zero map
or the entire $w$ map. Thus $b_*U$ is $xU$ or $aU$.

We claim $[\mathcal B,P]\le R$. First,
$Y^g=[y^g,D]\le Y\langle z'\rangle$ since $y^g\in yS\langle b_*\rangle$.
If $Y\not\le R$, this would put $Z$ in
$(Y\langle z'\rangle)\cap R$, of dimension at most two and
containing $z'\notin Z$. Thus $Y\le R$. In $[y,g]$ for exterior
involutions $g$ the $w$-coordinate vanishes: applying $g$ again
gives the product of the corresponding $z_v$ power with a member
of $\langle z'\rangle$ from $b_*$, so F4 gives
$[y,M]\le U\langle b_*\rangle$. The map $[y,-]$ modulo $R$
is now linear from $V$ to $U\langle b_*\rangle/R$. By equal
$E(G_v)$ sizes it is zero or injective, since all other basis
directions are already in every $E(G_v)$. In an injection a
pure $u$ shift forces $z\in Y$ by comparing $[y^g,N]$ and
$[yu,N]$; a pure $b_*$ shift forces $z'\in Y$ by comparing
$[y^g,D]$ and $[yb_*,D]$ pointwise on $D$ (both images lie
in $Y$). Thus both $l,l'$ belong to $Z$, whereas one is
$z'\notin Z$. This proves the claim.

It follows that $y\notin D$ since otherwise
$\mathcal B\le\mathcal A$. The point $b_*U$ is fixed by $t$;
so is the other point, say $cU$. As
$\mathcal B\cap D=S\langle b_*\rangle$, necessarily $[c,t]\in uR$.
Use the first observation with $q=y$ and choose $t^2\in yW$;
changing the odd generator does not alter $[c,t]\bmod R$ since
both point values are fixed by $t$ and hence in $R$. Thus
$[c,y]=[c,t^2]=z$ because $c\in D$. This puts $l$ in $Z$,
so $b_*U=aU$ and $cU=xU$. As in §2, the lift
$f^{-1}([x,t])\in M'\cap xU$ centralizes $y$. This contradicts
$[c,y]=z$, since $y$ centralizes $U$.

This excludes **$h=2$** at $e=3$ in I.

### 4b. The unique point when $[x,t]\in R$ (new)

Still in I, take $e=3$, $h=1$. Retain $\mathcal A,\mathcal B$
and the letter $l$ for the generator of $\ell$. The point
centralizers of $G_v$ are precisely $N,Q_v$. F4 distinguishes them,
so $N$, $N_2=N\cap Q_v$, $z$, and the other value $z_v$ are
intrinsically marked. In particular $l\ne z$ by descent, and
**any intrinsic subspace of $R$ common to the lines meets $Z$
trivially or contains it**, by testing membership of $z_v$.

We have $x^t\in xU$ and $l\in R$. Suppose $r=[x,t]\in R$. Then
$x\in\mathcal B$, and the images of $x,xu$ on $N$ are the two
distinct planes $\langle l,r\rangle,\langle l,rz\rangle$:
neither can have rank one, so $l,r,z$ are independent. Moreover
$x\notin yS$ since $[y,D]=Y$ has rank two. Hence
$\mathcal B=S\langle x,y\rangle$, and
$\mathcal A=S\langle x,a\rangle$ with $a=f^{-1}(x)$.

We first show $[\mathcal B,P]\le R$. Indeed
$Y^g\le Y\langle l\rangle$ for $g\in P$ by restriction to $D$.
If $Y\not\le R$, then $Z\le(Y\langle l\rangle)\cap R$, forcing
equality by dimension. In particular $l\in Z$, giving $z\in Y$,
impossible as $z\notin Z$. Hence $Y\le R$.
The exterior map $[y,-]$ modulo $R$ is linear on $V$ into
$S\langle x\rangle/R$ since $[x,P]\le R$. On an exterior
involution $g$ the double commutator is trivial, with contributions
from $w$ and $x$ in $\langle z_v\rangle$ and $\langle l\rangle$
respectively ($g$ is even). Thus the $w$-coordinate vanishes on
at least two directions, hence everywhere. As $x$ is in all
$E(G_v)$, the remaining map into $U\langle x\rangle/R$ is zero
or injective by sizes. A pure $u$ shift and a pure $x$ shift
would force $z,l\in Y$ respectively, as in §4a. But then
$[E(N),N_2]=Y\langle l\rangle=Y$ meets $Z$ in the line
$\langle l\rangle$, impossible. This proves the assertion.
Consequently $y\notin D$, since otherwise $\mathcal B\le\mathcal A$,
contrary to the centralizer comparison in §4a (the argument for
unequal centralizer orders when the layers coincide uses only
$\mathcal A\le D$). Choose $t$ with $t^2\in yW$ by the square
test. This changes $r$ at most by $l$.

Write $c=f^{-1}(l)$ and $p_*=f^{-1}(r)$. The image of $a$ on
$M$ is $\langle c,p_*\rangle$; on the kernel of the point
character $\chi$ of $x$ it is $\langle c\rangle$, by transport
from $N_2$. Now $a^t\in ax^i w^j U$. The kernel of $\chi$ is
$t$-invariant and projects onto $V$ since $\chi|_D\ne0$.
If $j=1$, comparison there would give $Z\le\langle c,c^t\rangle$,
impossible since $c^t$ equals $c$ or $cz$ and $z\notin Z$.
Thus $j=0$, $c\in R$, and we have two possibilities:

* If $i=0$, then $[a,t]\in uR$ since $a\notin\mathcal B$.
  This gives $z=[a,t^2]=[a,y]\in Y$, so $l\in Z$.
* If $i=1$, conjugation takes $\langle c,p_*\rangle$ to
  $\langle c,p_*l\rangle$, the image of $ax$ on $M$. These
  planes are distinct by independence of $l,r,z$ on the transported
  side. Thus $p_*^t=p_*z$ and $c=lz$.

If $l\notin Y$, the line $\langle l\rangle$ itself is intrinsic
in $N$. Among pairs of nonzero layer classes modulo $W$ differing
by $uW$, only $x,xu$ have distinct rank-two images: $y,yu$
agree on $D$ with rank two, and $xy,xyu$ already have rank at
least two there by projecting modulo $\langle l\rangle$. The
intersection of the two distinct images therefore detects $l$.
In the first possibility $l\in Z$, contradicting the direction
test. In the second, detection of $l,z$ gives descent because
$f(l)=z$ and $f(lz)=l$.

If $l\in Y$, then $Y=[E(N),N_2]$ is intrinsic. The first
possibility gives $z,l\in Y$ and $l\in Z$, again impossible.
In the second $lz\in Z$ since $f(lz)=l\in Y$. Then $l\notin Z$
and $Y\ne Z$; the direction test gives $Z\cap Y=1$. But
$Y\langle z\rangle$ now meets $Z$ in the line generated by $lz$,
also impossible. This completes the $r\in R$ cut.

### 4c. The unique point when $[x,t]\notin R$ (new)

Keep the markings and notation of §4b. This time $x\notin\mathcal B$,
and $x_*=f^{-1}([x,t])\in M'\cap xU$ satisfies $[x_*,t^2]=z$.
Consequently

$$
q\in\mathcal B,\ [q,M]\le U\quad\Longrightarrow\quad
q\in D\cap\mathcal A. \tag{*}
$$

Indeed $q$ centralizes $M'$ by the commutator homomorphism on $M$.
If $q=t^2d$ this forces $z\in[x_*,D]=\langle l\rangle$, impossible.
Thus $q\in D$ and the claim follows.

The action of $P$ on the plane $\mathcal B/S$ factors through $V$.
It is trivial or fixes exactly one nonzero vector and swaps the other
two (a 2-subgroup of the group of order six). For a representative
$q$ the space $[q,D]=[q,N_2]$ depends only on its class because
$S$ centralizes $N_2$. We claim $Y\le R$. Otherwise $Y$ is not
normal, so the class of $y$ is swapped. Its two image planes
$Y,Y^g$ are distinct, and both meet $R$ in the same line contained
in $Z$: indeed a nonzero direction fixing $yS$ stabilizes $Y$,
so its $z_v$ belongs to $Y$. The fixed class cannot have a
rank-two image outside $R$ since that image would be normal.
Thus the intrinsic collection of rank-two images $[q,N_2]$
not contained in $R$ consists of $Y,Y^g$ alone, and their
intersection violates the direction test. This collection can be
read by ranging over all of $E(N)$, without marking $S$.

Choose a fixed nonzero class $bS$ with $[b,N]\le R$: take $y$ if
fixed, otherwise take $b=y^g y$ for a swap. By §4a and $(*)$,
$b\in\mathcal A\cap\mathcal B$. Thus
$\mathcal A=S\langle x,b\rangle$ and
$\mathcal A\cap\mathcal B=S\langle b\rangle$. The exterior map
$[b,-]$ modulo $R$ goes from $V$ to $U/R$ and has a nonzero
kernel direction. Hence $E(G_v)>S$ everywhere by uniformity.
Each $E(G_v)/S$ is invariant under $P$; it cannot be the whole
plane on every line, for then $[\mathcal B,P]\le R$ contradicts
$(*)$. If the action is nontrivial there is just one invariant
line. If trivial, each visible class has $[q,M]\le S$ and
$[q,N]\le R$, hence lies in $\mathcal A$ by §4a and $(*)$.
In either event

$$
E(G_v)=S\langle b\rangle\text{ on all lines},\qquad [b,P]\le R .
$$

Write $\mathcal B=S\langle b,c\rangle$, $D_b=C_D(b)$,
$L_b=[b,D]$, and $C_*=[c,D_b]$. The spaces

$$L_b=[E(G_v),N_2],\qquad
C_*=[E(N),C_{N_2}(E(G_v))]$$

are intrinsic and common, since the centralizer on the right
is $D_b\langle t^2\rangle$. Comparing $C_M(\mathcal A)$ with
$C_N(\mathcal B)$ gives

$$4[D_b:C_{D_b}(x)]|L_b|=2|C_*||L_b|.$$

In particular $|C_*|\le4$. Being normal and contained in $W$,
$C_*\le R$ (otherwise it would contain $Z$ and more).

**We cannot have $C_*=Z$.** If $y\notin bS$, then
$Y\ge[y,D_b]=C_*$, giving $Y=Z$ and descent. If $y\in bS$,
$L_b=Y$, and $f(b)\notin bS$: modulo $W$ the images of $x,w,b$
are a basis. Then

$$C_*=[f(b),D_b]\le[f(b),f(D)]=f(L_b),$$

since $D_b\le C_N(y)=f(D)$. Consequently $f(Y)=Z$,
$f(Z)=Y$ and the intrinsic sum $L_b C_*$ descends.
The direction test therefore gives $C_*\cap Z=1$.

For $g\in M$ write

$$[c,g]\in b^{\delta(v)}u^{\alpha(g)}w^{\beta(g)}R,\qquad
v=\nu(g),$$

where $\delta$ is a linear functional on $V$ from the action on
$\mathcal B/S$. Take a nonzero direction in its kernel.
For every $d\in D$, $[d,g]\in D_b$, since $b$ centralizes $P'$.
Comparing $[c,d]^g=[c^g,d^g]$ gives
$[c,d]^g[c,d]^{-1}\in C_*$, as $[S,D]=1$.
If $[c,d]\notin R$ the difference is $z_v$, impossible.
Similarly $[t,g]\in D_b$, and
$[c,t]^g[c,t]^{-1}\in C_*\langle z\rangle$ since
$[S,N]\le\langle z\rangle$. But the common intrinsic space
$C_*\langle z\rangle$ cannot contain $Z$ (its image modulo $C_*$
has dimension at most one); by the direction test it misses every
$z_v$. This proves $[c,N]\le R$.

If $\delta=0$, §4a and $(*)$ would put $c$ in $\mathcal A$.
So $\delta\ne0$, and $\alpha,\beta$ now also factor linearly
through $V$ since $[S\langle b\rangle,P]\le R$ and $[c,N]\le R$.
On the nonzero kernel direction of $\delta$, F4 forces
$\beta=0$ by squaring the exterior involution as in §4a. Thus
$\beta=0$ or $\delta$; replacing $b$ by $bw$ if necessary we
have $[c,g]\in b^{\delta(v)}u^{\alpha(v)}R$. This replacement
changes neither $D_b,L_b,C_*$ nor the two layer bases.

On the nonzero kernel direction $\alpha=1$, since otherwise
$c\in E(G_v)$. Comparing the two sides of $[c,t]^g=[c^g,t^g]$
as before now gives
$[b,t]^{\delta(v)}z^{\alpha(v)}\in C_*$ on every direction.
Hence $z,[b,t]\in C_*$. For $\delta(v)=1$ we also have

$$[b,g]=[c,g^2]\in C_*,$$

because $g^2\in D_b$ and $g$ centralizes $U$. These elements
$g$ generate $M$, so $[b,M]\le C_*$. Since $bU$ is not the
unique point $xU$, this forces $[b,M]=C_*$ of rank two.

Finally if $y\notin bS$, then $Y\ge[y,D_b]=C_*$ and
$Y=C_*$. This gives $[\mathcal B,N]=C_*$ using $[b,t],z\in C_*$,
whereas $[\mathcal A,M]$ contains the two disjoint planes
$Z,C_*$, contrary to transport. If $y\in bS$, then
$Y=L_b\le[b,M]=C_*$, so $Y=C_*$. As above
$C_*\le f(L_b)=f(Y)$, giving $f(Y)=Y=f(Z)$, impossible since
$C_*\cap Z=1$. This excludes the last $e=3$ profile in I.

### 4d. Distinct point values on the next layer (new)

Suppose the $h$ independent kernel points all have **distinct**
values and $h\le4$. Every point value of $N$ is in $R$: one in
$W-R$ would have four distinct conjugates in addition to $z$.
Thus every point of $N$ is fixed modulo $W$ and its representatives
$p$ satisfy $[p,P]\le R$ by §4a. In particular $p^2\in R$. If
$p$ has value $z_i\in Z$ and is visible on the matching direction
$i$, it is visible either there alone or everywhere: the exterior
map modulo $Z$ vanishes on $i$ and on the other two directions
has equal values. In the all-visible case, modulo $\langle z_i\rangle$
the exterior map is zero or the $w$ map (its kernel contains $i$
and its image is in $Z/\langle z_i\rangle$). Hence $p$ can be
chosen with $[p,P]=\langle z_i\rangle$.

**Exclude $e=h=4$ with distinct values**, whether or not $z\in Z$.
Since $\mathcal B$ is spanned modulo $W$ by its points,
$[\mathcal B,P]\le R$. We cannot have $\mathcal B\le D$, for
then $\mathcal B\le\mathcal A$ and equality contradicts the
centralizer comparison of §4a (valid also for order-four
representatives). Some point of $N$ outside $D$ therefore has
value different from $z$.

The expansion of $wU$ in the four points of $M$ uses two or
three of the colours of $Z$. If just two, both representatives
centralize $D$ by independence and belong to $Z(D)$ since they
centralize $w$. Neither lies in $S$ by rank. But $Z(N_2)=S$:
the pair $(N_2,S)$ optimizes in $N$, so $C_N(N_2)=S$.
For either representative $a$, its colour is fixed by $t$ and
unique, giving $[a,t]\in U$ and $[a,t^2]=z$ since $a\notin S$.
It thus has commutator $z$ with any exterior point of $N$ (meaning
outside $D$), a contradiction.

So all three colours are used. As in §4 their characters have
the same nonzero restriction to $D$. Each representative $a_i$
centralizes $w$ by commutation between distinct colours, and
$[a_i,t]\in U$ by uniqueness. The three differences modulo $R$
sum to zero because the product is $w$ modulo $U$. For one index
$i$ we therefore have $[a_i,t]\in R$ and $a_i^2\in R$ (its square
is fixed by $t$). Thus $a_i\in\mathcal B\cap D$. In $N$ the
three point characters different from parity remain independent
on $D$. Hence an element of $\mathcal B$ with nonzero $D$-image
of rank one is a single non-parity point modulo $S$. Multiplying
$a_i$ by $u$ if necessary now gives a point of value $z_i$ on
all of $P$, not merely on $M$.

Consequently there is a repeated value on direction $i$, so on
every direction. By the fibre count all three colours of $Z$
occur in $N$ and are visible on their matching directions. At
least one colour other than $z$ is visible everywhere, as just
proved. Also $Y=Z$: the three nonzero colours of $Y$ occur in
$N$ by transport, and two different planes would need five
distinct colours. We check that $Z$ is intrinsic on all lines.
If $z\notin Z$, the four colours in $N$ are $z$ and the three
of $Z$; equality of counts forces all three to be visible
everywhere (a matching-only point would raise the count just
on its own direction). If $z\in Z$, $z$ and at least one other
colour are visible everywhere; on the remaining direction the
full triple of $Z$ occurs. Existence of a triple of distinct
values with product one is intrinsic, so such a triple occurs
on all lines, and the only possible triple among the four
colours is the one in $Z$. Thus $Z$ is intrinsic in both cases
and descends.

**Also exclude $e=4$, $h=3$, $z\in Z$ with distinct values.**
The matching multiplicity at $z$ forces all three values of $N$
to be the colours of $Z$, visible at least on their matching
directions. By equal counts both non-parity points are visible
everywhere (there is no fourth colour), so choose global
representatives $p_2,p_3$ as above, with values $z_2,z_3$.
The plane $Z$ is intrinsic in every line. Put $L=f^{-1}(Z)$,
the plane of point colours of $M$; $L=Z$ would give descent.
Thus $w$ lies outside the point span in $M$, since two independent
colours from $Z$ would already span it. It follows that
$[\mathcal A,D]\le L$.

Each $p_i$ lying in $D$ belongs to $\mathcal A$ and gives
$z_i\in L$. If both are outside $D$, their product lies in
$\mathcal A$ (they commute and their squares are in $R$);
its $D$-image is $Z$ by independence. Hence exactly one, say
$p_3$, belongs to $D$. The $t$-stable plane $L$ contains $z_3$;
it must lie in $R$, since otherwise it also contains $z$.
Thus each point representative $a$ of $M$ centralizes $w$
(the point $p_3$ does and the other colours are outside $Z$)
and has $[a,t]\in U$, $a^2\in R$. For the two colours $c$
outside $Z$, write $p_2=t^2d$. Then
$[a,p_2]=[a,t^2][a,d]\in\langle z_2\rangle$, with the factors
in $\langle z\rangle,\langle c\rangle$ respectively, forcing
$[a,t^2]=1$ and hence $[a,t]\in R$. The third point is already
represented by $p_3$. So $\mathcal A\le\mathcal B$, impossible.

Finally if $z\in Z$ and $N$ has exactly two point colours, the
$z$-block has dimension at least two: otherwise a direction with
$z_v$ different from both needs the second colour repeated, giving
three colours there but at most two on the matching $z$ direction.

### 4e. Repeated colours: finish $e=h=4$ in I (new)

Now allow repeated colours and suppose $e=h=4$. The all-distinct
case is §4d. The point blocks of §4 give a direct sum decomposition
of each kernel layer modulo its centre. In particular every colour
of $N$ is in $R$ (an orbit outside has size four). In a block
choose independent point representatives as needed. **Any**
one of the point classes fixed modulo $W$ by $P$ has
$[p,P]\le R$ by §4a and hence $p^2\in R$. Also, a class of
$\mathcal B$ having $D$-image of rank one is, modulo $S$, a
point of that colour: choose the point basis to contain $uW$,
then all the remaining characters are independent on $D$.

Group the expansion of $wU$ into nonzero components of distinct
colours, say the classes of $a_i$. Their colours span exactly $Z$
by §4. Thus there are two or three components, and each $a_i$
commutes with $w$ (different colours commute), hence lies in $D$.
Each $a_i U$ is fixed by $t$: the expansion is unique in blocks
and the colours in $Z$ are fixed. Thus $[a_i,t]\in U$,
$a_i^2\in R$, and $[a_i,t^2]\in\langle z\rangle$.

**Three components.** The colours of $M$ are exactly the three
of $Z$, with one doubled block, and those of $N$ are the three
of $Y$. As in §4d, the $a_i$ have the same nonzero character on
$D$; for at least one $i$ we have $[a_i,t]\in R$ since the
three shifts sum to zero modulo $R$. Thus $a_i\in\mathcal B$
and after multiplying by $u$ if necessary we have a global point
of that colour $z_i$. If $z_i=z$, then on the matching line the
three independent classes $u,w$ and this point give a colour
block of dimension at least three. Elsewhere the $z$-block has
dimension at most two and all other blocks also have dimension
at most two by the fibre count, impossible. So $z_i\ne z$.
If $z\in Z$, the two global colours $z,z_i$ span both $Y$ and
$Z$, and the line point spans detect $Z$, giving descent.
If $z\notin Z$, the line $i$ has point span in $Y$ whereas the
other lines have the additional colour $z_v\notin Y$, impossible.

**Two components.** Write them as $a_1,a_2$. They centralize
$D$ by independence of their colours, but do not belong to $S$.
Hence $[a_i,t^2]=z$ by $Z(N_2)=S$ as in §4d. Also
$a_1^2=a_2^2\ne1$ since their product equals $w$ modulo $U$.
Every point of $N$ outside $D$ must have colour $z$, by taking
its commutator with $a_1$.

First treat block dimensions $3,1$. The triple block in $M$ must
be that of $x$, since the singleton consists of a component
centralizing $D$ and $[x,D]\ne1$. Write $l$ for the nonzero
value of $x$, so $l\in Z$. The triple block of $N$ has colour
$z$ and its singleton has some colour $c\ne z$. Its representative
$p$ is fixed modulo $W$, hence $[p,P]\le R$. It lies in $D$ by
the exterior observation, so belongs to $\mathcal A$. But
$[\mathcal A,D]\le\langle l\rangle$ since the singleton of
$M$ centralizes $D$. Thus $c=l$. Multiplying $p$ by $w$ if
necessary removes the singleton component in $M$ without changing
its $N$-image, so $l$ is a global point colour. The two colours
of $N$ are those of the two components transported by $f$, so
$Y=\langle z,l\rangle$. If $z\in Z$ we have $Y=Z$ detected by
the common line point spans, giving descent. Otherwise the line
with $z_v=l$ has two colours and the others three, impossible.

It remains to treat $2,2$ and $2,1,1$. The action of $V$ on
$\mathcal B/W$ preserves each block. Its fixed spaces for single
nonzero directions have equal dimensions: the preimage of such
a space in $\mathcal B$ is exactly $E(G_v)$. In fact any element
$p$ fixed modulo $W$ by that direction satisfies $[p,k]\in W$
for an exterior involution $k$ there, and that commutator is fixed
by $k$ since $W$ is elementary. Hence it belongs to $R$; then
$p^2\in W$ is also fixed by $k$ and belongs to $R$. This gives
the assertion since $[\mathcal B,N]\le R$. A moving binary
two-dimensional block contributes a fixed-dimension deficit of
one on two directions and zero on the third. There are at most
two such blocks, so the total deficit over the three directions
cannot be divisible by three unless it is zero. Thus
$E(G_v)=\mathcal B$ and $[\mathcal B,P]\le R$.

As in §4d, $\mathcal B\not\le D$ and
$L_0=\mathcal B\cap D\le\mathcal A$ has index two in each layer.
Now $\mathcal A=L_0\langle a_1\rangle$ since $a_1$ does not
commute with $t^2$. As $a_1$ centralizes $L_0$ we have
$\mathcal A'=L_0'\le\mathcal B'$; equality by orders and descent
show both layers abelian. Likewise neither $\mathcal A^2$ nor
$\mathcal B^2$ equals $L_0^2$, since then both would equal that
nontrivial subgroup ($a_1^2\ne1$) and descend. It follows that
outside $L_0$ in either layer all squares lie outside $L_0^2$.

The points $p_i=f(a_i)$ have distinct colours and equal nontrivial
squares. At most one is outside $D$ by the exterior observation,
so actually both belong to $L_0$ by the square distinction. They
are independent modulo $S$ since $[p_1p_2,D]=[y,D]=Y$. Hence
$L_0=S\langle p_1,p_2\rangle$. An involution of $\mathcal A$
must be in $L_0$ and, modulo $S$, be either trivial or $p_1p_2$.
It therefore has rank zero or two on $D$, contradicting $x$.
This finishes $e=h=4$.

### 4f. Finish I.in at $e=4$ (new)

By §§4d–e only $h=3$ with a doubled $z$-block and singleton
colour $c$ remains. Write $i$ for the direction $z_i=z$. Choose
point classes $u,b$ of value $z$ in $N$ and $p$ of value $c$,
independent modulo $W$. We first pin down the full point profile:

* On $i$ the repeated colour is $z$, with block generated by
  $u,w$, and the singleton is a lift of $p$.
* On both remaining directions the repeated colour is $z$, with
  block generated by $u$ and a lift of $b$, and the singleton
  is $w$. Moreover $c\notin Z$.

Indeed on a direction with $z_v$ different from $z,c$ the only
possible repeat is $z$ with dimension at most two. Comparing
with $i$ forces dimension exactly two and exactly two colours:
the extra $z$ class $bW$ is invisible on $i$, and $pW$ is visible
there alone among those two directions. On a possible direction
$z_v=c$, a repeat of $c$ instead of $z$ would leave the singleton
$u$ commuting with every involution, unlike the singleton $w$
on the generic direction by F4. Thus on both directions other
than $i$ the singleton centralizer is $N$. An isomorphism between
these lines must match the singleton value $z_v$ and preserve
the singleton colour $c$ of $N$, so $c$ cannot equal either of
those $z_v$. This proves the profile. In particular the repeated
colour $z$ is detected on **all** lines.

The representatives $b,p$ are involutions: in one line the
repeated block consists of involutions ($u,w,uw$ modulo $R$),
in another the singleton does, and multiplication by $w$ within
$N$ preserves this property. Also $[p,P]\le R$ by its unique
colour and §4a; $[b,P]\le R$ since it is visible on two directions.
For a lift $g_i\in M$ of $i$ we have

$$[b,g_i]\in Z-\langle z\rangle,\qquad
[p,g_i]\in\langle c,z\rangle.$$

Indeed $[b,-]$ takes values in $Z$ on the other directions
by visibility, and the displayed restrictions are precisely
invisibility of $b$ and visibility of $p$ at $i$.

Write $a=f^{-1}(b)$, $d=f^{-1}(p)$ and let $l,l'$ be the
point values of $x,a$ and of $d$ in $M$ respectively. They are
in $R$ since the two block sizes differ. Put
$L=\langle l,l'\rangle$; $l\ne z$ by detection and descent.
The class $wU$ is outside the point span: a two-colour expansion
would have both components centralizing $D$ and therefore of
order four, whereas the singleton component $dU$ is involutory.
Thus $\mathcal A=\langle U,w,x,a,d\rangle$ and
$\mathcal B=S\langle b,p,y\rangle$, with $[\mathcal A,D]\le L$.
The representatives $x,a,d$ commute since $x$ centralizes the
layer and distinct colours commute.

If both $b,p$ belong to $D$, or both are outside, then
$bp\in D\cap\mathcal A$. Its $D$-image is $\langle z,c\rangle$
by independence of the two restricted characters, so
$L=\langle z,c\rangle$. But $bp$ or $bpw$ lies in the $M$
point span modulo $U$, and its value at $g_i$ lies outside $L$
by the display. Thus exactly one is outside. The square test
of §4a now puts $w$ in $D^2R$, so $w$ commutes with
$\mathcal A$, proving $\mathcal A\le D$. Both layers are
elementary abelian.

If $b\in D$, then $b\in\mathcal A$; $b$ or $bw$ is in the
$M$ point span, with image containing $z$ and a second colour
in $Z$ by the display. Therefore $L=Z$. Both colours $l,l'$
are needed in that product, and its $D$-image is the line $z$.
Each nonzero point class has nontrivial $D$-restriction since it
is involutory, so $ll'=z$. Now $p=t^2d_0$ with $d_0\in D$,
and $[d,t]\in U$ because $dU$ is the singleton. Thus
$[d,p]=[d,t^2][d,d_0]\in Z\cap\langle c\rangle=1$.
The factors lie in the distinct lines of $z$ and $l'$, so
$[d,t^2]=1$ and $[d,t]\in R$. This puts $d\in\mathcal B$,
impossible since $l'\notin[\mathcal B,D]=\langle z,c\rangle$
(here $Y=f(Z)=f(L)=\langle z,c\rangle$).

We have reduced to $p\in D$, $b=t^2d_0$, $d_0\in D$.
Then $p\in\mathcal A$; write $p_*=p$ or $pw$ in the $M$
point span. It is not an $M$ point, for its $D$-image is $c$
and that would give visibility everywhere. Hence

$$p_*\in a_0 dU,\qquad c=ll',$$

where $a_0U$ is a nonzero class in the $x,a$ block and
$a_0,d$ have the same nonzero character on $D$. This follows
by restricting their two independent colours to $D$. The two
characters of the $x,a$ block are independent on $D$, since a
nonzero combination would otherwise be an involution centralizing
$D$. Thus $[M:C_M(\mathcal A)]=4\cdot4$: the $w$ columns
give the first factor, the restricted characters the second.
Consequently the joint map on $D$ given by commutators with
$\mathcal B$ has image of order **eight**, by comparing in $N$
and removing the index two of $N_2$.

We have $[a_0,t],[d,t]\in u^\epsilon R$ with the same exponent:
$dU$ is fixed and $[p_*,t]\in R$. If $\epsilon=0$ then $a_0,d$
are in $\mathcal B\cap D$ and span it modulo $S$ by orders.
Their restricted characters coincide, so adjoining $b$ of rank
one could give joint image of order at most four on $D$, impossible.
Thus $\epsilon=1$. As $p_*$ commutes with $b$ and with $t^2$,
the common restricted character kills $d_0$. Hence

$$[a_0,b]=[d,b]=z.$$

But $x_*=f^{-1}([d,t])\in xU\cap M'$ centralizes $b$ since
$[b,P]\le R$. Thus $xU,a_0U$ are distinct, and $x^t\in xU$:
the other possible shift by $a_0$ would make $x_*^t\in M'$
fail to centralize $b$. It follows from $[x,b]=1$ that
$[x,t^2]\in\langle z\rangle\cap\langle l\rangle=1$.
So $x\in\mathcal B$. Now $x,p$ are independent modulo $S$
by their $D$-characters, and $b$ is exterior, giving the basis
$x,p,b$ of $\mathcal B/S$. Their three restricted characters
are independent by the order-eight calculation. All three have
commutators in $R$ on $P$, so $E(G_v)=\mathcal B$ everywhere.

Write $y\in xp^\eta b^\theta S$ (the coefficient of $x$ is
one since $y,p,b$ also form a basis). Then
$Y=\langle l,c^\eta,z^\theta\rangle$ by the independence just
proved. If $\theta=1$, then $z\in Y$, hence $l\in Z$ and
$Y=Z$. Thus $[x,t]\in Z$ by the expression for $y$. One of
$[x,t],[xu,t]$ belongs to $\langle l\rangle$, giving an $N$
point of colour $l\notin\{z,c\}$, impossible.

Finally $\theta=0$ forces $\eta=1$, $Y=\langle l,c\rangle=L$
and $l'\in Z$ since $c=f(l')$. On the two nonmatching lines,
$N$ is marked and the centralizer in $N$ of its doubled block
is $C_{N_2}(b)$. Commuting $\mathcal B$ with that centralizer
gives precisely $L$ by independence of the three restricted
characters. As $L\cap Z=\langle l'\rangle$, matching the two
singleton values $z_v$ forces $l'=z$. In this case
$[x,t]\in\langle z,c\rangle=\langle z,l\rangle$ by $y\in xpS$
and $[y,N]=Y=L$. Again one of $x,xu$ is an $N$ point of colour
$l\notin\{z,c\}$, impossible. This finishes I.in at $e=4$.

### 4g. Transfer of the three-dimensional cut to II (new)

In II use **only involutory** breadth-one representatives as
points, in the kernels and on the lines. They belong to $I_2$
by §2, independently of any full-top hypothesis. Every such
representative $a$ of $M$ belongs to $H$: otherwise the commuting
pair $(H\langle a\rangle,C_K(a))$ has weight at least $m$
because $[K:C_K(a)]\le2$, contradicting maximality of the CD
top. On the other hand $w\notin H$ since $[w,K]=Z$. Thus the
span of these points modulo $U$ has dimension at most $e-1$.

Suppose $e=3$. By §3 both layers are elementary, $\mathcal A\le D$,
and the point span has dimension one or two. In dimension one
the only kernel point in $N$ is $uW$. In dimension two choose
$x,a$ as before. If their characters are independent, the point
classes are precisely these two for distinct values or all three
nonzero vectors in their plane for equal values. In these cases
the entire fibre calculation of §4 applies to the involutory
points: lifts in $E(G_v)\le\mathcal B$ are involutions, and all
involutory points there lie in that layer. In particular $z\notin Z$:
if $z$ is the only value, the matching direction would have just
one colour versus at least two; with two distinct values use the
multiplicity-three comparison of §4. Now §§4a–c apply unchanged.
Explicitly, their only point inputs are this fibre count, the
independent characters in the two-dimensional case, and
$wU$ outside the point span. The square test, comparisons of
layer centralizers, and uses of $(*)$ require no full CD top.
Detection by **involutory** points is still intrinsic.

It remains to handle the two-dimensional case with identical
characters. The two values must be distinct, or the product would
be central, so the three points have three different values.
Their images in $N$ have the same character as $u$, killing $D$.
In particular $b=f(a)$ centralizes $D$ and lies outside $D$
(otherwise $b\in S$). The three point values in $N$ all belong
to $R$ since a value outside has four conjugates, so $bW$ is
fixed and $[b,P]\le R$ as in §4a. Since
$\mathcal B=S\langle b,y\rangle$, the action on the quotient by
the point span gives $y^g\in yS\langle b\rangle$, hence
$y^g\in yS$ because $[y,g]\in D$. Thus $Y=[y,D]$ is normal,
$Y\le R$, and $[y,M]\le U$ by §4a. It follows that
$\mathcal B\cap D\le\mathcal A$. But either $y$ or $yb$
belongs to this intersection and has rank two on $D$, whereas
all of $\mathcal A=S\langle x,a\rangle$ has rank at most one
there by the identical characters. This finishes II at $e=3$.

## 5. IIa: the whole order-eight acting quotient (new)

Suppose $p=1$ and $q_0=8$. The following uses $K,C,T$ additively
as elementary abelian groups. Put $s_*=f(w)$ and $Y=f(Z)$.
By the aligned data, $s_*$ is an even involution, $s_*\notin J$,
$[s_*,N]=[s_*,K_N]=Y\le W\cap C=R$. Choose $s_0\in D$
with $s_*\in s_0 C$; it acts as $s_*$ on both $K$ and $C$.
Then $s_0^2,[s_0,D]\le T$ by taking images modulo $T$ (here
$[C,N]\le T$). As $wF$ and $s_0 F$ give distinct central
involutions in $D/F$ (since $A=FW$), the group

$$
D/F\simeq M/H\simeq N/J
$$

is abelian of order eight with a central plane. These are the two
types $C_2^3,C_4\times C_2$. In the latter type $wF$ must be
the square involution: otherwise $DJ/J\simeq D/FW$ is cyclic
of order four, so its involution $s_*J$ is a square, contrary
to transport of $wH$.

Choose $d\in D$ so that $w,s_0,d$ generate modulo $F$,
with $d^2F=wF$ in the non-elementary case. Write $S_*,D_*,L_*$
for the differences (conjugation minus identity) of $s_*,d,t$
respectively, on the modules in question. The two $D$-operators
$S_*,D_*$ commute on $K$ and kill $U$, with

$$
S_*^2K=0,\quad S_*T\le Y\le R,\quad D_*^2 T=0,\quad
D_*T\le U.
$$

For the last assertion, $D_*T$ is killed by $D_*$ and $S_*$
and lies in $T$; the joint kernel there is $C_T(D)=U$ because
$w$ and $F$ centralize $T$ and $M=DK$. On $C$ all three operators
commute since the action factors through $N/J$; $S_* C=Y$,
$[C,N]\le T$, $N/J$ is generated by $s_*,d,t$ with
$DJ/J=\langle s_*J,dJ\rangle$ elementary of order four.
On $K$, $[K,N]\le T$; we **do not** assume $t$ commutes with $d$
on $K$.

Here is the intrinsic marker used in both types. For $X=G_v$
write $H_X=J\langle k_v\rangle$. We will exhibit an intrinsic
subgroup $B_X=H_X\langle s_*\rangle$. For any subgroup $L_X$
containing $H_X$,

$$
[B_X,H_X,L_X]=[\delta_v,L_X],\qquad
\delta_v=S_* k_v\in T. \tag{2}
$$

Indeed $[H_X,H_X]\le R$, $[s_*,J]\le R$, and $\delta_v$ centralizes
$H_X$ (it belongs to $C$) and $s_*$ (since $S_*^2=0$).
Thus modulo central terms the only generator of the first commutator
is $\delta_v$. Its further differences are independent of the lift
since $S_*T\le R$.

### Elementary type

In $M$ the only potentially nonzero double differences on $K$
are generated by $D_* S_* K$: the $w$ difference has image $Z$
and kills $T$, and the two other operators commute and square to
zero. The mixed product is nonzero, else $[K,M]\le U$.
In $N$ the corresponding double image on $K_N=CW$ is
$L_*D_* C$, since $S_*C\le R$ and the quotient is elementary.
Now $D_* C\le T$ is killed by $D_*$ and $S_*$, hence contained
in $U$. Thus

$$
0\ne [K_N,N,N]=L_*D_* C=\langle z\rangle,\qquad
\dim D_*S_* K=1. \tag{3}
$$

On $X/H_X\simeq N/J$ the radical of the double difference on
$K_X=C$ is precisely $\langle s_*H_X\rangle$:
the $d,t$ mixed product is nonzero, the two squares vanish and
the $s_*$ products vanish. Equivalently the preimage is
$B_X=\{g\in X:[[C,g],X]=1\}$, intrinsic. This argument uses that
$k_v$ centralizes $C$, so the action is unchanged.

For each $v$ put $\alpha(v)=D_*S_* k_v$, $\beta(v)=L_* S_* k_v$.
Both are linear on $V=K/T$, since $S_*T\le R$. By (3) $\alpha$
has rank one, say image $\langle a_0\rangle$. On its nonzero
kernel direction $v_0$, $\delta_{v_0}$ is in $U$ by the joint
kernel test. Thus $[\delta_{v_0},G_{v_0}]\le\langle z\rangle$.
On both other directions (2) with $L_X=X$ contains $a_0$.
Uniform orders force order two everywhere. Hence
$\beta(v_0)=z$ and on the other two directions $\beta(v)\in
\langle a_0\rangle$. Adding these last two values gives $z=a_0$.
So $[K,M,M]=[K_N,N,N]=\langle z\rangle$, and the latter is also
$[K_X,X,X]$ in every line. This is forbidden descent.

### Type $C_4\times C_2$

Now $t^2J=s_*J$, since $DJ/J$ is the entire two-torsion subgroup
and $s_*J$ is the nontrivial square. Thus $B_X$ is the preimage
of the squares of $X/H_X$. Take $L_X$ to be the preimage of the
two-torsion there. Formula (2) becomes precisely
$\langle D_* S_* k_v\rangle$ since $L_X=H_X\langle d,s_*\rangle$.
On $K$, $t^2$ acts as $s_*$ times possibly $w$, because $J=FWC$
and $F,C$ centralize $K$. The $w$ difference is central-valued, so

$$
D_*S_* K=D_*L_*^2 K\le D_*L_*T=L_*D_*T\le\langle z\rangle .
$$

Only commutation on $T\le C$ was used at the penultimate step.
This linear map factors through $V$, so has a nonzero kernel
direction. Uniformity of (2) now implies $D_*S_*K=0$.

Under $f$, the actions of $d,s_0$ on $K$ correspond on $C W$
to those of an order-four generator modulo $J$ and a non-square
involution modulo $J$, respectively. Their mixed difference is
$L_*D_*$ on $C$: the latter involution acts as $d$ times possibly
$s_*$; the former as $t$ times a product of $d,s_*$; all mixed
terms involving $S_*$ vanish, and $D_*^2 C=0$. Hence $D_*L_* C=0$.
But $L_*C\le T$ is also killed by $S_*$, so $L_*C\le U$. This
forces $L_*^2 C\le\langle z\rangle$, contradicting
$L_*^2 C=S_*C=Y$ of rank two. This completes the order-eight cut.

### 5a. The highest possible action degree for larger abelian quotients

Still in IIa, put $Q=D/F\simeq N/J$, now abelian of order at
least 16. Write $[K,{}_m M]$ for the subgroup generated by
$m$ successive differences on $K$, and likewise for $C$. Two
generalizations of the preceding marker are useful:

* If $wF$ is **not** a square in $Q$, split
  $Q=\langle wF,s_0F\rangle\times Q_0$, where
  $Q_0=\prod_i C_{n_i}$, $n_i\ge2$. Then
  $[K,{}_m M]=1$ for $m=1+\sum_i(n_i-1)$.
* If $Q=C_4\times C_2^{k-2}$ and $wF$ is a square, then
  $[K,{}_{k-1} M]=1$ as well.

For the first split, $wF$ is a direct factor and
$DJ/J\simeq Q/\langle wF\rangle$ is the complementary type in
$N/J\simeq Q$. Thus we can choose $tJ$ an involution outside
$DJ/J$: otherwise every involution of $N/J$ lies in $DJ/J$,
contradicting their different binary ranks. The involution
$s_*J$ is nonsquare in $N/J$ by transport, hence a direct factor
of $DJ/J$. Lift a complementary cyclic basis there to generators
$d_i F$ of the same orders in $Q$ using the splitting by $wF$.
The lift of $s_*J$ can be $s_0F$ by changing a lift by $wF$.
These choices prove the stated splitting. The module actions on
$K,C$ factor through $Q,N/J$ respectively, so differences on each
module commute; only the $d_i,s_0$ act on both in this assertion.

Let $D_i$ denote the differences of $d_i$, and set
$D_{\max}=\prod_i D_i^{n_i-1}$. We have $D_i^{n_i}=0$.
Products of length $m$ are generated on $K$ by $D_{\max}S_*$
and on $C$ by $D_{\max}L_*$: the $w$ difference on $K$ and the
$s_*$ difference on $C$ have central image and annihilate
first differences. Further $D_{\max}C\le U$ since it is in
$T$ and killed by all $D_i,S_*$, using $C_T(D)=U$.
Consequently if the $m$-th term is nonzero, it is $\langle z\rangle$
on $C$ and has order two on $K$ by transport.

In this event the double-difference radical on $C$ still identifies
$B_X=H_X\langle s_*\rangle$. To check it, on the direct factor
$Q_0\times\langle tJ\rangle$ the group algebra over $\mathbf F_2$
is the polynomial algebra in $D_i,L_*$ truncated by
$D_i^{n_i},L_*^2$ (the differences generate and dimensions agree).
Its action on $C$ is faithful **as an algebra**: any nonzero ideal
contains the top monomial, by multiplying a term of minimal total
degree by its complementary powers, killing every other term.
For a nonidentity group element of the factor, the difference
times the difference of any independent involution is a sum of
four distinct group elements; here it suffices to choose an
involution different from that element. Thus the double-difference
radical in the factor is trivial, as required.

Apply (2) followed by further commutations, using $m-1$ differences
on $\delta_v=S_*k_v$. The resulting intrinsic subgroup on $X$
is spanned by

$$
\alpha(v)=D_{\max}\delta_v,\qquad
\beta_i(v)=L_*\left(D_i^{n_i-2}\prod_{j\ne i}D_j^{n_j-1}\right)\delta_v .
$$

Indeed $\delta_v\in T$, $S_*\delta_v=0$, and all these operators
commute on $T$; the lists are precisely the top degree minus one
monomials. They are linear on $K/T$ since $S_*T\le R$.
On the kernel direction of the rank-one $\alpha$, the argument
inside each $L_*$ is killed by every $D_j,S_*$ and belongs to
$U$. Thus all $\beta_i$ there lie in $\langle z\rangle$.
Uniform sizes force a line everywhere and at least one
$\beta_i$ on the kernel to be $z$. Summing its two other values
gives $\operatorname{im}\alpha=\langle z\rangle$, forbidden
descent by the $m$-th bottom commutator.

For the second assertion choose lifts $d_1,\ldots,d_{k-2}$ with
$d_1^2F=wF$ and the others involutions modulo $F$, complementing
$s_0F$ in $Q$. In $N/J$ their images and $s_*J$ span the entire
two-torsion, $t^2J=s_*J$. In products of degree $k-1\ge3$ a
repeated $D_1$ on $K$ or $L_*$ on $C$ gives zero because the
square is central-valued. With $D_{\max}=\prod_iD_i$ the only
possible terms are again $D_{\max}S_*K,D_{\max}L_*C$, and the
latter lies in $\langle z\rangle$ as above. But now

$$D_{\max}S_*K=D_{\max}L_*^2K\le L_*D_{\max}T\le\langle z\rangle,$$

exactly as in the order-eight square case, using commutation with
$L_*$ only on $T$. Nonzero terms would coincide, giving descent.

## 6. Mechanical screens

The adjacent GAP scripts and logs are local checks, **not**
nonexistence searches; the proofs above do not assume the existence
of a small witness. Prefixes use CPU caps; counts below are from the
saved runs.

* `leaf_O7_shift.g`: cyclic sections in orders 16–128, testing the
  square shift, the matching commutator when a commuting $y$ is present,
  and detection by containing involutions. The order-64 run had 280
  matching pairs (80 at cyclic index four), 24 derived checks and
  47 groups with a unique detected value, including six with two
  point centralizers. No failures.
* `leaf_O7_even.g`: at orders 16,32,64,128 the plane test had
  23,282,1140,193 all-escaping controls, testing the full-plane
  inequality. The CD test at 64 had 101 elementary-centred nonabelian
  full tops, 456 support masks, 166 plane images. The dependent
  three-colour configuration had no such small-group controls, so
  the separate binary screen tested all 7,056 ordered character-basis
  and ordered independent colour-pair choices in a three-space.
  No failures.
* `leaf_O7_marker.g`: all 784 two-column choices in the indicated
  three-space gave 14 uniform profiles, all satisfying the asserted
  line equality. A concrete group of order 4096 with commuting
  operators on an elementary module realized (2) on three sections,
  with the three different nonzero binary functionals. The small-group
  module test used 52,728,1268,1172 operator pairs at orders
  16,32,64,128 respectively, including 62 nonzero operator squares.
  No failures. The constructed group tests the commutator formula,
  not the CD or kernel transport hypotheses.
* `leaf_O7_square.g`: parity-group controls at orders 16,32,64
  gave 16,1132,1180 instances of the square squeeze, respectively,
  including 168 and 56 with $W>R$ at 32 and 64. There were no
  controls for the square-exists alternative or in the capped 128
  run. The separate binary lift-normalization check tested 3072
  pairs, with 96 all-visible cases, 48 needing adjustment. No failures.
* `leaf_O7_cross.g`: at order 64, 6432 shifts gave 75008 mixed
  commutator comparisons as in §4c, including 26112 nonzero
  secondary commutators. Seven regular modules for abelian acting
  groups of orders 4 to 32 had top rank one, zero double radical
  on the acting factor, and the stated missing-factor identities
  of §5a. No failures.
* `leaf_O7_colours.g`: 1024 two-column maps for §4d (96 visible
  on their matching direction), 35 mask tuples after the stated
  filters, four uniform; 672 unique-pair rank checks for §4b
  and all 155 planes in a five-space for §4c, 24 in swapped orbits.
  No failures.
* `leaf_O7_blocks.g`: the §4e fixed-class test at order 64 had
  1240 sections, 88 with moving classes and 27756 fixed elements.
  Only the trivial deficit pair was uniform in 16 block tests.
  Of five uniform masks for §4f only the stated one survived the
  marking tests, and no endpoint with both $x,xu$ non-points
  survived the two-direction value match. No failures.
* `leaf_O7_CD.g`: on 68 proper tops at order 64 the fixed-index
  check covered 760 exterior representatives and the containment
  check covered 46 involutory points. All six identical-character
  pairs there had the stated three different values; likewise all
  three such pairs at order 32. No failures.

## 7. Exact residual list

Use the §1 reductions and all the tests above, negating every
exclusion. Write $h$ as in §4 only for I. In every remaining row
$|I_2(M)|>4|U|$; if $\mathcal P(N)$ is a singleton then (1) applies
and $E(M)-D$ contains no element with $[a,t^2]\in U$.
In every remaining row $e\ge4$. In II the involutory point span
in $M$ lies in $H/U$ and has dimension at most $e-1$ (§4g).

* **I.in.large**: $z\in Z$, $e\ge5$, $h\ge3$, more than one point
  value in $N$. For just two colours retain the last constraint
  of §4d.
* **I.out.large**: $z\notin Z$, $e\ge4$.
  At $e=4$ one has $h\le3$.

These two rows permit both $\lambda$; all L5 point-fibre profiles
must be uniform as multisets without fixing names of values.
For $\lambda=4$ retain L2's noncyclic $R[K_P,P]/R$ and
$[P:H_P]\ge8$ (the penultimate power in its cyclic argument is
**not** central, as corrected in the review).

* **IIa.larger**: $p=1$, $j=2$, $K,C$ elementary,
  $b_0\ge8$, $16\le q_0\le2b_0$, $D/F$ has the central plane
  exhibited in §5, $n=1$ or $n\ge4$. For abelian acting quotients
  retain the additional vanishing constraints of §5a.
* **IIb-3**: $p\ge2$, $b_0\ge4$, $8\le q_0\le2b_0$,
  $p\le\min(2b_0,jq_0/4)$, $n\ge p^2$, and the fixed-space and
  $FA=D$ constraints of §1.

In II every positive commutator iterate of the bottom and every
bottom power of exponent at least two has identical value in $N$
and all lines ($K_N=CW$, $k_v$ centralizes $C$). A nontrivial
value must therefore differ from that in $M$. In all rows
$[E(M):E(M)\cap D]\le2$ and no kernel isomorphism can fix $R$
setwise. These are necessary conditions, not sufficiency claims.
