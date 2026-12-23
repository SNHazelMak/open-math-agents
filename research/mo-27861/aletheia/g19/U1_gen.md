# U1 — A rank-two centre forces extra short factors within two steps

## Claim

Fix a nontrivial finite abelian $2$-group $A$ of exponent $m$. Let
$(P_i)_{i\in\mathbb Z/n}$ be a nonconstant periodic sequence of finite
$2$-groups with

$$
P_{i+1}\cong F_A(P_i)=\operatorname{Hom}(A,Z(P_i))\rtimes
\operatorname{Aut}(P_i)
$$

for postcomposition. Write $r_i$ for the number of nontrivial cyclic
factors of $Z(P_i)$ in its elementary-divisor decomposition, and $c_i$
for the number of these of order **at most** $m$ (counting multiplicity).

**Theorem.** Always $1\le c_i<r_i$. If $r_i=2$, then $A$ is cyclic and:

* If $\operatorname{Aut}(P_i)$ fixes $Z(P_i)[2]$ pointwise, then
  $m>2$ and $c_{i+1}\ge3$ (in particular $r_{i+1}\ge4$).
* Otherwise $c_{i+2}\ge2$. In fact $Y=P_{i+1}$ has a **unique** nonzero
  homomorphism $\theta:Y\to\mathbb F_2$ such that for every
  $z\in Z(Y)[2]$ there exists $y\in Y$ with $y^2=1$ and
  $[y,x]=z^{\theta(x)}$ for every $x\in Y$. This character is nonzero
  on some element of order dividing $m$.

In particular there is **no** such orbit with every centre of rank two.
More quantitatively,

$$
\sum_i(c_i-1)\ \ge\ \#\{i:r_i=2\},\qquad
\sum_i r_i\ \ge\ 5n/2.
$$

For $A=C_2$ two rank-two centres cannot occur two steps apart, even
modulo the period: in particular a twisted $2$-cycle for this twist
cannot have even one rank-two centre. There is no order bound or
enumerative hypothesis.

## Proof

Use $[x,y]=x^{-1}y^{-1}xy$, $S_G=Z(G)[2]$, and $D[m]=\{d:d^m=1\}$
for abelian $D$. Write $c(D)$ for its number of nontrivial cyclic
factors of order at most $m$. Equivalently,

$$
2^{c(D)}=|D[2]:D[2]\cap D^m|.
\tag{1}
$$

This follows on each cyclic factor: the involution is an $m$-th power
exactly when the factor has order greater than $m$. All uses of
decomposition below are just the fundamental theorem of finite abelian
groups. We repeatedly use that a $2$-group acting linearly on a nonzero
finite binary space fixes a nonzero vector: the set of nonzero vectors
has odd size, and all non-singleton orbits have even size. Likewise a
nontrivial normal subgroup of a finite $2$-group meets the centre
nontrivially, by the same argument on its nonidentity elements.

### 1. Setup and exponent (D1(c)1, T1 §1, with elementary proofs)

For an edge $G\to H$ put

$$
B=\operatorname{Aut}G,\quad M=\operatorname{Hom}(A,Z(G)),\quad
U=M^B,\quad W=Z(B)\cap C_B(M).
$$

Use $H=M\rtimes B$ throughout. Commuting with the two factors gives
$Z(H)=U\times W$. Here $C_B(M)$ consists precisely of automorphisms
fixing $Z(G)[m]$ pointwise: $A$ has a cyclic summand of order $m$,
so the union of all values of maps in $M$ is $Z(G)[m]$.
All $B$ are $2$-groups, being subgroups of successors. No member is
trivial since $F_A(1)=1$. Consequently $U\ne1$: there is a $B$-fixed
central involution of $G$, and all maps from $A$ to its subgroup
belong to $U$. This also gives $\dim U[2]\ge\dim A[2]$.

If $\rho\in W$, commutation with inner automorphisms implies
$\rho(x)=x f(x)$ for a homomorphism $f:G\to Z(G)$: conjugation by
$\rho(x)$ is conjugation by $x$, and centrality makes the displacement
multiplicative. Since $f$ kills $S_G$, applying $f$ to a central element
of order dividing $2^j$ gives order dividing $2^{j-1}$ for $j\ge1$.
If $\exp f(G)=2^j>1$, the displacement of $\rho^2$ is
$f(x)^2 f(f(x))$, of exponent at most $2^{j-1}$. Inducting on $j$
(zero displacement gives the identity) shows
$|\rho|\le\exp f(G)\le\exp Z(G)$, where $|\rho|$ means element order.
As $\exp U\le\exp Z(G)$ too, the central exponent cannot increase.
Thus it is constant, say $E$.

If $E\le m$, each $|M|\ge|Z(G)|$ and
$|H|/|G|=|M|\,|\operatorname{Out}G|/|Z(G)|$. Multiplying around the
cycle forces every automorphism inner. If some $G$ is nonabelian,
the nontrivial normal subgroup $\operatorname{Inn}G$ of $B$ contains
an involution $w\in Z(B)$; it fixes $M$. A nonzero $B$-invariant
character $\lambda:M\to\mathbb F_2$ exists by the fixed-vector argument
on the dual of $M/M^2$. In $H$, fixing $B$ and sending
$v\mapsto v w^{\lambda(v)}$ on $M$ is an automorphism: the images of
$M$ multiply correctly, conjugation by $B$ is respected, and the map
squares to the identity. It moves the normal subgroup $M$ off itself,
so is not inner, a contradiction. If all groups are abelian and have
only inner automorphisms, they are all $C_2$ (use inversion, then
linear automorphisms), also impossible.

Hence $E>m$, so $\exp W=E$ on every edge, giving $1\le c_i<r_i$.
Every $G$ is nonabelian: the displacement of an element of $W$ of
order $E$ must attain order $E$, whereas on $Z(G)$ its values have
order at most $E/2$. These arguments recover the needed parts of
[D1(c)1](../g14/D1_rev.md) and [T1 §1](../g15/T1_gen.md) without
any automorphism-order theorem.

### 2. The socle of the central automorphism factor

We need two facts on every edge $G\to H$:

1. Every $\rho\in W[2]$ is $x\mapsto x f(x)$ with
   $f:G\to S_G$ a $B$-equivariant homomorphism killing $Z(G)[m]$.
2. For every $\rho\in W$, the displacement of $\rho^m$ takes values
   in $Z(G)^m$. Moreover $\rho^m$ fixes every $x$ with $x^m=1$,
   even if $x$ is not central.

To see this write $Z=Z(G)$ and choose $\alpha\in W$ of order $E$,
with displacement $h$. By §1 $h(G)$ contains an element of order $E$.
Projection to a cyclic factor of $Z$ on which this value has order $E$
gives a surjection $\pi:G\to\mathbb Z/E$ with $\pi(Z)$ even, since
$h(Z)$ has exponent at most $E/2$. For any $z\in Z$,
$j_z:x\mapsto xz^{\pi(x)}$ is an automorphism. It is an endomorphism;
if $j_z(x)=1$, applying $\pi$ gives $(1+\pi(z))\pi(x)=0$, forcing
$\pi(x)=0$ and $x=1$.

For $\rho\in W$ with displacement $f$, commuting with every $j_z$ and
evaluating at $x_0$ with $\pi(x_0)=1$ gives
$f(z)=z^c$ on $Z$, where $c=\pi(f(x_0))$ is even. Thus the displacement
of $\rho^{2^j}$ is $f(x)$ raised to
$\prod_{i=0}^{j-1}(1+(1+c)^{2^i})$, by repeated squaring. This
exponent is divisible by $2^j$. For $2^j=m$ this proves both assertions
of fact 2, since $x^m=1$ implies $f(x)^m=1$.

Write $d$ for the corresponding scalar of $h$ on $Z$. It is divisible
by four: otherwise the first factor $2+d$ in the preceding product is
divisible by four, so $\alpha^{E/2}=1$ (recall $E\ge4$). Commutation
of $\rho$ and $\alpha$ gives $h(x)^c=f(x)^d$ for every $x$. Taking a
value $h(x)$ of order $E$ shows $4\mid c$, since the right side has
order dividing $E/4$. If $\rho^2=1$, we have $f(x)^{2+c}=1$ and
$2+c$ is twice an odd number, so $f(x)^2=1$. Equivariance follows from
centrality in $B$, and $f$ kills $Z[m]$ by definition of $W$. This
proves fact 1.

### 3. A small-order mover in a split group

Consider successive terms $R\to X\to Y\to T$ with $r(X)=2$. On the
incoming edge write $X=N\rtimes C$, $N=\operatorname{Hom}(A,Z(R))$,
$C=\operatorname{Aut}R$. By §1,

$$
Z(X)=U_0\times W_0,\quad U_0=N^C,\quad W_0=C\cap Z(X).
$$

Both factors are cyclic, $1<|U_0|\le m<E=|W_0|$, and $A$ is cyclic by
the lower bound for $\dim U_0[2]$. Let $u,w$ be the involutions of
$U_0,W_0$, respectively. Every automorphism of $X$ fixes $w$, the
unique nonidentity element of $Z(X)^{E/2}$. Hence the action on $S_X$
is encoded by a homomorphism $\chi:B=\operatorname{Aut}X\to\mathbb F_2$
with $b(u)=u w^{\chi(b)}$.

**If $\chi\ne0$, some $s\in B$ with $s^m=1$ has $\chi(s)=1$.**
Choose any $\beta\in B$ moving $u$. Then $N\cap\beta(N)=1$: otherwise
this normal intersection meets $Z(X)$ nontrivially, impossible since
$U_0$ and $\beta(U_0)$ have different unique involutions. The two
normal subgroups therefore commute. Also $N\cap\beta(C)$ is normal in
$X$: it is normalized by $\beta(C)$ and centralized by $\beta(N)$.
Its intersection with $Z(X)$ is $U_0\cap\beta(W_0)=1$ by the same
involution test, so $N\cap\beta(C)=1$.

For projection $p:X\to C$, $g=p\beta|_C$ is thus an automorphism, and
$\delta=g^{-1}p\beta|_N:N\to C$ is injective. Applying $p\beta$ to
conjugation by elements of $C$ shows $\delta$ is $C$-equivariant.
Consequently $\delta(N)$ centralizes $N$: conjugating any $v\in N$ by
$\delta(v')$ leaves its $\delta$-image unchanged since $\delta(N)$ is
abelian, and $\delta$ is injective. Fixing $C$ and sending
$v\mapsto v\delta(v)$ on $N$ now defines an endomorphism $s$ of $X$
by the two semidirect-product relations. Its $m$-th power is the
identity since $\exp N\mid m$, and it moves $u$ since $\delta$ is
injective. This proves the assertion.

### 4. The two alternatives

Use §1 notation $Y=M\rtimes B$, $U=M^B$, $W=Z(B)\cap C_B(M)$ for
$X\to Y$. Since $A$ is cyclic, identify $M$ with $Z(X)[m]$ by evaluation
at a generator, so $M[2]=S_X$. Distinguish this copy in $Y$ from $S_X$
inside $X$ when forming automorphisms of $X$.

**Trivial action.** If $\chi=0$, $U[2]=S_X$ has dimension two and both
factors of $U$ are short. Also $m\ne2$: otherwise $M=S_X$ is a direct
$C_2^2$ factor of $Y$, yielding an order-three automorphism, contrary
to §1. Choose a nonzero $B$-invariant $\lambda:X/Z(X)\to\mathbb F_2$
by the fixed-vector argument (a nontrivial finite $2$-group has a
quotient $C_2$, for instance by successively quotienting out central
involutions). The involution $x\mapsto x u^{\lambda(xZ(X))}$ belongs
to $W$: it fixes $Z(X)$ and commutes with $B$. It is not an $m$-th
power in $W$ by §2 fact 2 since $u\notin Z(X)^m$. Thus $c(W)\ge1$
by (1), and $c(Z(Y))\ge3$.

**Nontrivial action.** Now $\chi\ne0$ and $U[2]=\langle w\rangle$.
Inflate $\chi$ to $\theta:Y\to\mathbb F_2$ by projection onto $B$.
For $z=w$ in the module copy, the involution $u\in M$ witnesses
$[u,x]=w^{\theta(x)}$ for every $x\in Y$.

For an arbitrary $\rho\in W[2]$, let $f:X\to S_X$ be its displacement
as in §2. Regard $S_X$ as a binary space with basis $(u,uw)$.
Let $L$ project onto the first basis vector along the second. Since
$B$ acts by the identity or the swap in this basis,

$$
L+b^{-1}Lb=\chi(b)\operatorname{id}_{S_X}.
\tag{2}
$$

The shift $t:x\mapsto x(Lf)(x)$ is an automorphism of $X$ squaring to
the identity: $Lf$ is a central homomorphism killing $S_X$. It also
kills $M=Z(X)[m]$ as a displacement, so $t\in B$ centralizes $M$ in $Y$.
Conjugating a shift conjugates its displacement, and shifts into $S_X$
killing $S_X$ compose by addition. Thus equivariance of $f$ and (2)
give $[t,b]=\rho^{\chi(b)}$ for all $b\in B$. Hence $t$ witnesses the
required identity for $z=\rho$. Since $t$ commutes with $u$ and the
commutators are central, $ut$ witnesses it for $z=w\rho$. This covers
all of $S_Y=U[2]\times W[2]$, including the identity target.

For uniqueness suppose a nonzero character $\psi$ has the stated
property. Use a nonidentity target $\rho\in W[2]$ (one exists by §1).
Since $M$ is normal and $M\cap W=1$, every commutator against $M$ with
values in $\langle\rho\rangle$ is trivial, so $\psi(M)=0$. Now use the
target $w\in U[2]$ and write its witness as $v b$ with $v\in M,b\in B$.
It centralizes $M$, so $b$ centralizes $M$, and projection of its
commutators to $B$ gives $b\in Z(B)$. Thus $b\in W$ is central in $Y$,
and $(vb)^2=1$ gives $v^2=1$. On $M[2]=S_X$ the only noncentral
choices are $u,uw$, and each gives $\psi=\theta$. In particular
$\theta$ is fixed by every automorphism of $Y$, as the defining
property is intrinsic. It kills $Z(Y)$ by that property, and is
nonzero on the element $s$ of order dividing $m$ from §3.

Finally take any $\operatorname{Aut}Y$-fixed involution $z\in S_Y$,
which exists by §1. Then $x\mapsto xz^{\theta(x)}$ is an involution
in the $W$ factor for $Y\to T$: it fixes $Z(Y)$ and commutes with
every automorphism. It moves $s$, so by §2 fact 2 it is not an
$m$-th power in that factor. This supplies a short factor by (1),
besides the nontrivial short $U$ factor. Hence $c(Z(T))\ge2$.

### 5. Cyclic count

For each $i$ of rank two assign one unit to $i+1$ in the trivial-action
case and to $i+2$ otherwise. Each $j$ receives at most $c_j-1$ units:
one requires $c_j\ge2$, and two require the incoming trivial-action
case, so $c_j\ge3$. This proves the first sum inequality. If $k$
indices have rank two, then $\sum_i(r_i-2)\ge\sum_i(c_i-1)\ge k$;
also $\sum_i(r_i-2)\ge n-k$. Taking the larger gives the second
inequality. The $m=2$ assertion follows directly from §4. $\square$

## Formalisation notes

Use `IsPGroup 2`, `MulAut`, `MulAut.conj`, `Subgroup.center`, `MonoidHom`,
`SemidirectProduct`, `Nat.card`, `orderOf`, `Monoid.exponent` and the
elementary-divisor decomposition for finite abelian groups (in additive
notation via `Additive`). The short-factor predicates can instead use
the index in (1); rank two simply means `Nat.card` of the central
involutions including one equals four. The character target can be
`Multiplicative (ZMod 2)`; (2) needs only a swap of two basis vectors,
or a four-element check. Define the intrinsic character property by
quantification over $z,y,x$, avoiding characteristic-subgroup APIs;
transport by a `MulEquiv` proves invariance by uniqueness. No group
catalogue, external order bound, or non-inner-automorphism theorem
is required. This is an informal proof, not a Lean-checked file.

## Computational checks

These are consistency checks of the local assertions, **not** a finite
step in the proof. Both scripts use GAP 4.16.1 and the trusted
`../screenlib.g` self-test. From `g19` the command is
`timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g U1_check.g < /dev/null`
and likewise for `U1_check2.g`; the matching `.out` files record stdout
and stderr. Split products use the actual postcomposition action via an
isomorphic permutation copy of the automorphism group and are converted
to pc groups. Where an automorphism must itself act, the scripts keep
the group of maps, rather than replacing it by an abstract group.

* `U1_check.g` printed `U1 CHECK PASS`. For each of $C_2,C_4,C_2^2$
  it tested the displacement and squaring bounds on every element of
  $W$ for the 261 nontrivial groups of orders through 64 that are
  powers of two and have $2$-group automorphism group. It also tested
  the $m$-th power action on all elements of order dividing $m$. It
  built all products of order at most 4096 (215, 206, 125 respectively),
  checking the centre, the short count, the order and exponent
  inequalities, and the bound for $\dim U[2]$. For products of order
  at most 256 it also checked the outer-automorphism consequence when
  the input is nonabelian and the order-three obstruction when an
  elementary direct factor of rank at least two is present as the
  module. The script includes extra consistency checks on fixed
  Frattini shifts and second centres, not required by this proof.
* On the products of order at most 1024 with $c=1$ and $W\ne1$ it
  tested the §3 construction whenever a generator of the full
  automorphism group moved the short involution (two instances).
  Additional split models of order 256 and 8192 respectively used a
  given mover of order $4$ and $8$ and constructed one of order dividing
  $2$ and $4$. The two row controls take $C_m\times C_2$ acted on by
  $D_{16}*C_{2m}$ (central product identifying the central involutions),
  with reflections acting by the transvection of the short generator
  and rotations and the cyclic factor acting trivially. Their full
  automorphism groups had orders 4096 and 262144. These controls are
  local split models, not presumed twisted-orbit members.
* `U1_check2.g` (loading `U1_check.g` in library mode) printed
  `U1 CHECK2 PASS`. It computed the intrinsic property in §4 directly:
  for each nonidentity central involution, enumerate all involutions
  in the second centre, keep commutators into the specified line, then
  intersect the resulting sets of nonzero binary rows over all targets.
  This tested all 264 groups through order 64 with noncyclic centre;
  three had a nonzero row, each unique. The check also tests invariance
  of the set under the full automorphism group.
* On noncyclic inputs through 128 with $2$-group automorphism group
  and $m=2,4$, the second script tests the scalar and power-displacement
  argument whenever $E>m$, the abelianization has exponent at least $E$,
  and the long-coordinate test in the script ensures every map to
  $C_E$ sends the centre to even elements. There were respectively
  397 and 50 such inputs, including 23 and 2 with $\exp W=E$. For
  rank-two inputs of the indicated type it checks the short factor
  in $W$ in the fixed case (133 and 14 inputs) and the shift identity
  (2) for **every** $\rho\in W[2]$ in the moving case when all these
  displacements are elementary (51 and 16 inputs, including 17 and 2
  where a displacement was not confined to the long involution line).
  When a mover of order dividing $m$ exists and $|Y|\le4096$, all
  nine and six respective products passed the exact uniqueness and
  detection test. These are deliberately local tests, not assertions
  that the inputs satisfy all periodicity hypotheses.
* Additional controls in the second script include a non-simple
  displacement on $(D_8* C_4)\times C_2$ with an explicit order-eight
  subgroup of automorphisms, and the split groups of orders 128 and
  512 described above. Each had exactly one nonzero universal row.
  On the latter two the script checked the invariant shift and ruled
  out its $m$-th roots by computing the actual automorphism group.

## Relevance

The earlier rank-two constraints [T1 §2](../g15/T1_gen.md) and
[T2 §§2–4](../g16/T2_gen.md) gave local numerical bounds. Here the
character at the successor is recovered from its **abstract group
structure**, so it must survive every automorphism, not just those
preserving the displayed semidirect product. This gives an all-orders
obstruction for a family of centre patterns and an average rank bound.
It does not eliminate all higher-rank patterns, so `L_twist` remains
open. The link to the all-direct branch is [D1(b)](../g14/D1_rev.md).
