# L2p — A two-step exponent obstruction for class two with cyclic centre

## Claim

**No single member** of a nonconstant periodic automorphism orbit of finite
2-groups can have both nilpotency class at most two and cyclic centre.
There is no hypothesis on the other members' classes, centres, sizes or
the length of the period.

Here is the stronger local statement. Let $P$ be a finite nonabelian
2-group of class two with cyclic centre $Z$ of order $E$, and suppose
$A=\operatorname{Aut}(P)$ is a 2-group. If $E=2$, then $P\cong D_8$
and $A\cong P$. If $E\ge4$, then

$$
\min\{\exp Z(A),\,\exp(A/A')\}<E.
\tag{1}
$$

More precisely, for $E\ge4$ we have $\exp Z(A)\le E$, with equality **if and only if**
$P$ has the presentation

$$
M(E,m)=\langle x,y\mid x^{mE}=y^m=1,\quad y^{-1}xy=x^{1+E}\rangle
\qquad (4\le m\le E,\ m\text{ a power of }2).
\tag{2}
$$

For this family $|A|=m^3E/2$ and $\exp(A/A')=\max(2,E/4)$.
For example $(E,m)=(4,4)$ gives `SmallGroup(64,28)`, where the first
centre exponent does **not** drop, but the abelianization test works.

### Lean target

In `MO27861Skel` with `OnCycle` as in
[`Skeleton.lean`, lines 31–40](../../lean/Skeleton.lean):

```lean
theorem L_two_classTwo_cyclicCenter (G : Type) [Group G]
    (hc : OnCycle G) (hp : IsPGroup 2 G)
    (hcl : ∀ x y : G, x⁻¹ * y⁻¹ * x * y ∈ Subgroup.center G)
    (hz : IsCyclic (Subgroup.center G)) : False
```

The local inequality uses `Nat.card (Subgroup.center G)`,
`Monoid.exponent (Subgroup.center (MulAut G))` and
`Monoid.exponent (Abelianization (MulAut G))`. The proof below uses
internal ordered pairs of generators, not any SmallGroups classification.
In particular the plane arguments need only `Subgroup.centralizer`,
`QuotientGroup.mk'`, `orderOf` and uniqueness of collected coordinates;
the maps defined on generators can instead be defined on these unique
coordinates and converted to `MulEquiv`s by bijectivity. For the local
family the assertion “has presentation (2)” can equivalently be stated
as existence of generators $x,y$ with the indicated relations and
`Nat.card G = m^2 * E`.

## Proof

Use $[a,b]=a^{-1}b^{-1}ab$, and write function products as composition
(rightmost first). All exponents of finite 2-groups are powers of two.

### 1. Why (1) suffices

The reduction uses just the exponent argument from
[P3 §1, inequality (1)](../g14/P3_gen.md), recalled here. No group in
a nonconstant periodic orbit of 2-groups is cyclic: an automorphism
group that is cyclic has cyclic inner subgroup, so the preceding group
is abelian (a group modulo its centre cannot be nontrivially cyclic).
A noncyclic finite abelian 2-group has two cyclic factors with
noncommuting opposite shears: take the natural projection from the
larger factor to the smaller and an injection back, whose composition
on the larger is nonzero. Hence all predecessors would be cyclic, and
strict decrease by Euler's totient except at the trivial group rules
this out. The trivial group is fixed.

For any noncyclic finite 2-group $H$ and $\alpha\in Z(\operatorname{Aut}H)$,
commuting with inner automorphisms implies
$\alpha(g)=g f(g)$ for a homomorphism $f:H\to Z(H)$: conjugation by
$\alpha(g)$ equals conjugation by $g$, and central values make the
displacement multiplicative. Also $\alpha$ fixes every central
involution $t$. Indeed $\langle t\rangle$ is proper, hence contained
in a maximal subgroup $L$ of index two; the shift by the nontrivial
homomorphism $H/L\to\langle t\rangle$ is an automorphism (its square
is the identity), with displacement image exactly $\langle t\rangle$.
Commuting with the shift preserves that image. Thus $f$ kills central
involutions and takes central elements of order dividing $2^j$ to
elements of order dividing $2^{j-1}$ for $j\ge1$. If $\exp f(H)=2^j$
with $j\ge1$, the displacement of $\alpha^2$ is $f(g)^2 f(f(g))$,
of exponent at most $2^{j-1}$. Induction, with trivial displacement
as base case, gives

$$
\operatorname{ord}(\alpha)\mid\exp f(H)
\mid\gcd(\exp Z(H),\exp(H/H')).
\tag{3}
$$

Consequently centre exponents cannot increase, so on a cycle they
are constant. Applying (3) at $H=A$ forces **both** quantities on the
left of (1) to be at least $E$. The case $E=2$ is fixed and a fixed
point cannot lie on a nonconstant cycle. An abelian group with cyclic
centre is already cyclic.

For the Lean formulation, where only the initial group is explicitly a
2-group, the skeleton's `NilReduction.levelNil` gives nilpotence at
every level from nilpotence of the initial group. Induct using
`NilReduction.autPrimary` for a noncyclic binary level and
`NilReduction.autBinary` for a cyclic one to obtain 2-groups throughout.
This is also the binary case of [O2 §1](../g10/O2_gen.md).

### 2. Orthogonal planes and an odd automorphism

Put $V=P/Z$. The commutator is an alternating bilinear pairing
$V\times V\to Z$ with zero radical, by the class and the definition of
$Z$. The following splitting is also used in
[O2 §2, “Cyclic centre”](../g10/O2_gen.md). Take a vector of maximum
order $m$ in $V$. Its pairing character has order $m$ by injectivity
of the map to the character group; hence it pairs with some vector
to an element of order $m$. These two vectors span a copy of $C_m^2$:
pair a relation with each in turn. They split off orthogonally, since
all pairings have values in the unique subgroup of order $m$ in $Z$
and can be cancelled by subtracting multiples of these two vectors.
The orthogonal complement still has zero radical, so induction gives
a decomposition into planes $C_m^2$ of possibly different sizes with
$2\le m\mid E$. Use arbitrary lifts of each pair. Relations for $Z$,
centrality of $Z$, all mutual commutators, and the powers of each lift
at its order modulo $Z$ suffice: collecting words gives at most
$|Z||V|$ possibilities, exactly $|P|$. Hence preserving these relations
and acting invertibly on $V,Z$ suffices for an automorphism.

Write $t$ for the unique involution of $Z$. Suppose a pair $u,v$
has images of order $n$ in $V$ with $[u,v]$ of order $n$ and
$u^n=v^n=t$. It too splits off orthogonally, even if $n$ is not
maximal: all pairings with either vector are killed by $n$, so the
same subtraction works. Fix the preimage of the orthogonal complement
pointwise and send $u\mapsto v,\ v\mapsto(uv)^{-1}$. This preserves
the commutator and powers since

$$
(uv)^n=u^n v^n[v,u]^{\binom n2}=t.
$$

Here $n$ is even and $[v,u]$ has order $n$. The substitution cycles
$u,v,(uv)^{-1}$, so is an automorphism of order three. This is
impossible in $A$.

For $E=2$, all planes have $n=2$. In one plane either all three
nonzero vectors have lifts squaring to $t$, or exactly one does, by
the square formula and $Z^2=1$. The first case is excluded. In the
second case choose two involution lifts. If another plane exists,
multiply both lifts by the same lift of square $t$ from that other
plane. The new lifts have squares $t$ and their commutator is still
$t$, an excluded pair. Thus there is just one plane with two
involution lifts, giving $D_8$: their product has order four and each
inverts it. Its automorphisms send the rotation to itself or its
inverse and a reflection to any reflection, giving $C_4\rtimes C_2$
by inversion, again $D_8$.

### 3. A full-order central displacement forces one plane

Let $E\ge4$. By (3), $\exp Z(A)\le E$. If equality holds, choose an
element $\alpha\in Z(A)$ of order $E$ (orders are powers of two).
Its displacement $f:P\to Z$ is surjective by (3). Since $f$ kills $t$,
$f(Z)$ is proper, so some plane basis lift $x$ has $f(x)$ of order
$E$. Let $y$ be its partner, and let $m$ be their order modulo $Z$.
For every $\sigma\in A$, centrality of $\alpha$ gives
$f(\sigma(g))=\sigma(f(g))$.

**Half shear.** If $x^m$ had order less than $E$, the substitution
$y\mapsto yx^{E/2}$ fixing $x$, all other planes and $Z$ would be
an automorphism. The only power to check is

$$
(yx^{E/2})^m=y^m(x^m)^{E/2}[x,y]^{(E/2)\binom m2}=y^m,
$$

as $E/2$ is even. The action modulo $Z$ is a shear. Equivariance
would give $f(x)^{E/2}=1$, impossible. Thus $z=x^m$ generates $Z$;
write $f(x)=z^a$ with $a$ odd, so $f(z)=z^{ma}$.

**Mixing planes.** Suppose another plane has size $n^2$ and a basis
lift $w$ with $w^n=z^b$. Writing $f(w)=z^c$ gives
$nc\equiv mab\pmod E$. Since $n\mid E$ and $a$ is odd, $n\mid mb$.
Also $n\mid mE/2$ as $m$ is even. Hence

$$
k=\frac{m(E/2-b)}{n}\in\mathbb Z,\qquad
(wx^k)^n=t,
$$

because $x$ and $w$ commute. Apply this separately to both basis
lifts of the other plane. Their mutual commutator still has order
$n$; their new images modulo $Z$ have order exactly $n$, by the powers
and commutator. This gives the order-three automorphism of §2.
Thus there is only one plane.

Now $m=2$ is impossible: then for $g\in P$ the displacement of
$\alpha^2$ equals $f(g)^{2+2a}\in Z^4$, and (3) applied to
$\alpha^2$ would give order at most $E/4$, not $E/2$.
Write $y^m=z^b$, $[x,y]=z^{(E/m)c}$ with $c$ odd. Replacing $y$
by $yx^k$ changes $b$ to $b+k+(E/2)ck(m-1)$ modulo $E$; the
coefficient of $k$ is odd, so make this power trivial. Then raise
the new $y$ to an odd power to arrange $[x,y]=z^{E/m}=x^E$.
The new lifts still generate modulo $Z$, and $z=x^m$ gives generation
of $P$. This proves (2), since the presentation collects to at most
$m^2E$ words and $P$ has precisely that order.

### 4. The abelianization of the exceptional automorphism group

For clarity the calculation works for $2\le m\mid E$, $E\ge4$,
both powers of two. The group (2) exists with order $m^2E$ as a
semidirect product: the unit $1+E$ modulo $mE$ has order $m$ since
$(1+E)^j\equiv1+jE\pmod{mE}$. Unique normal forms are $x^a y^b$
with $a\bmod mE$, $b\bmod m$. The commutator $x^E$ is central of
order $m$, and commuting with $x,y$ shows $Z=\langle x^m\rangle$.

An automorphism sends $x\mapsto x^a y^b,\ y\mapsto x^c y^d$.
The relation $(x^c y^d)^m=1$ says $mE$ divides
$cm(1-dE(m-1)/2)$, so $E\mid c$. Thus invertibility on $P/Z$
forces $a,d$ odd. The commutator relation becomes

$$
x^{E(ad-bc)}=(x^a y^b)^E
=x^{aE(1-bE(E-1)/2)},\qquad d\equiv 1+Eb/2\pmod m.
$$

Conversely these choices work: they preserve the relations (also
$(x^a y^b)^{mE}=1$), act invertibly on $P/Z$, and send $x^m$ to an
odd power of itself. Counting gives $|A|=(mE/2)m^2$. Take maps

$$
\begin{array}{c|cc}
 & x & y\\ \hline
R_u\ (u\text{ odd}) & x^u & y\\
S & x & x^E y\\
T_b & x y^b & y^{d_b},\quad d_b=1+Eb/2 .
\end{array}
$$

They generate: $R_a T_b S^j$ has the desired image of $x$ and
sends $y$ to $x^{aEd_b j}y^{d_b}$, covering every $c$ divisible by
$E$ since $ad_b$ is odd. For $m\ge4$ the map
$\lambda:x\mapsto x^{1+m},\ y\mapsto y t$ is an automorphism by
the parametrization. Its displacement sends $x\mapsto z=x^m$,
$y\mapsto t$. This is equivariant under $R_u,S,T_b$:
$R_u$ sends $z$ to $z^u$, $S$ fixes $z$ and the displacement kills
$x^E$, while $T_b$ sends $z$ to $(xy^b)^m=z t^b$; all fix $t$.
Thus $\lambda\in Z(A)$. Its action on $\langle x\rangle$ has order
$E$ because $\nu_2((1+m)^{2^j}-1)=\nu_2(m)+j$ for $4\mid m$
(each squaring adds exactly one since the previous unit is $1\bmod4$).
Together with (3) this proves the converse in (2).

In $A$, direct substitution gives

$$
\begin{aligned}
R_{-1} S R_{-1}&=S^{-1},&
 S T_1&=R_{1+E} T_1 S,\\
R_{-1} T_b R_{-1}&=R_{1+Eb}T_{-b},&
 T_b T_c&=T_{b+c+Ebc/2}.
\end{aligned}
$$

For the second identity both sides send $x$ to $x^{1+E}y$ and
$y$ to $x^{E d_1}y^{d_1}$ as $m\mid E$; for the third use
$y^{-b}x=x^{1+Eb}y^{-b}$ and $d_b\equiv d_{-b}\pmod m$.
The last follows from $b+c d_b$ and $d_b d_c=d_{b+c d_b}$.

In the abelianization $S$ therefore has order at most two and
$R_{1+E}$ dies, as do all $R_{1+Eb}=R_{1+E}^b$. Hence the images
of $T_b,T_{-b}$ agree. Every even parameter $2j$ gives trivial
image: take $b$ solving $(1+Ej/2)b\equiv j\pmod m$, possible because
$1+Ej/2$ is odd. Then $T_{2j}T_{-b}=T_b$ by the product identity.
Since $2b+Eb^2/2$ is even, each $T_b$ has image of order at most two.
The images of the $R_u$ factor through the units modulo $E$, since
all $R_{1+Eb}$ die. That unit group has exponent $\max(2,E/4)$:
use $-1$ and the subgroup $1\bmod4$, generated by $5$ by the same
squaring valuation calculation. Restriction of $A$ to $Z$ surjects
onto those units via the $R_u$, so this upper bound for $\exp(A/A')$
is exact. It is strictly less than $E$. This proves (1) and the claim.

## Computational checks

Both checks ran in GAP 4.16.1 from this directory, reading only the
trusted `../screenlib.g` and GAP libraries. For each basename `name`:

```sh
timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g "$PWD/$name.g" < /dev/null > "$name.out" 2>&1
```

* [`L2p_check.g`](L2p_check.g), [output](L2p_check.out): `SELFTEST OK`,
  `L2p CHECK PASS`. The loop visited **all 58,761** groups of orders
  $1,2,\ldots,2^8$ (powers of two only). Of 32,840 class-two groups,
  37 had cyclic centre. On all 37 it constructed and checked the
  orthogonal decompositions (57 planes), tested 76 half shears, and
  tested 25 order-three substitutions, including 14 mixed-plane tests.
  Counts of substitutions are tests, not distinct groups. Exactly 12
  had 2-group automorphism group, computed directly. One was $D_8$;
  for the other 11, the code checked the displacement bound on all
  166 central automorphisms in total via the preimages of the centre
  under `IsomorphismPcGroup(AutomorphismGroup(G))`. Eight dropped
  centre exponent, and three preserved it:

  | `IdGroup(P)` | $E$ | $m$ | $\lvert A\rvert$ | $\exp Z(A)$ | $\exp(A/A')$ |
  |---|---:|---:|---:|---:|---:|
  | `[64,28]` | 4 | 4 | 128 | 4 | 2 |
  | `[128,130]` | 8 | 4 | 256 | 8 | 2 |
  | `[256,499]` | 16 | 4 | 512 | 16 | 4 |

  The code also checked generator images, generation, the four
  identities of §4, and the abelianization exponent for the eight
  instances of the presentation with $m\ge2$, including the five
  $m=2$ controls. The full-order central map was checked for $m\ge4$.
* [`L2p_check_family.g`](L2p_check_family.g),
  [output](L2p_check_family.out): `SELFTEST OK`, `L2p FAMILY PASS`.
  Independent semidirect-product constructions with
  $(E,m)=(8,8),(16,8),(16,16),(32,4),(32,8),(32,16),(64,8)$, of
  orders 512 through 8192, all matched the predicted automorphism
  orders and both exponents. This includes $m=E$ beyond the smallest
  case, where $d_b$ need not be $1$ modulo $m$.

These are checks of the local lemmas, not a finite substitute for the
periodic argument. No census bounds or enumeration enter the proof.

## Relevance

The extremal argument of O2 and P3 does not preclude a class-two
member on an increasing edge. Here even that possibility is excluded
for cyclic centres by one more exponent test, with an explicit account
of the groups for which the first test alone fails. This is not a proof
of `L_two` for noncyclic centres or for higher-class groups in general.
