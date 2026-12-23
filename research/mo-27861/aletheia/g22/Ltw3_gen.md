# Ltw3 — Strict elementary rank growth eliminates twisted binary orbits

## Claim

For a finite group $X$, write $a(X)$ for the **maximum dimension of an
elementary abelian 2-subgroup** (zero is allowed), not the generator
rank. For a finite abelian group $A$ of even order write

$$
 F_A(X)=\operatorname{Hom}(A,Z(X))\rtimes\operatorname{Aut}(X)
$$

with postcomposition action. Then:

* Always $a(F_A(X))\ge a(X)$. If $P$ is a nonabelian finite 2-group and
  $Y=F_A(P)$ is a nonabelian 2-group, then
  **$a(F_A(Y))\ge a(Y)+1$**. This last inequality does not require
  $F_A(Y)$ to be a 2-group.
* Therefore the only periodic $F_A$-orbits consisting of 2-groups,
  including fixed points, are $1$ and, when the Sylow 2-subgroup of $A$
  is cyclic, $C_2$. In particular **there is no nonconstant twisted
  2-orbit**.
* Consequently, if a finite group $G\cong K\times N$ with $K$ complete,
  $|K^{\rm ab}|$ even and $N$ nilpotent has $\operatorname{Aut}^nG\cong G$
  for $n\ge2$ but $\operatorname{Aut}G\not\cong G$, then **an odd
  $p$-group has a nonconstant periodic ordinary automorphism tower**.
  In fact the Sylow 2-subgroup of $N$ is trivial or $C_2$, and its odd
  Hall subgroup has a nonconstant periodic ordinary automorphism tower.
  This reduces `L_twist` to `L_odd` alone. The odd alternative matters:
  the Lean leaf is about the entire nilpotent factor, not just its
  binary part.

## Proof

### 1. Compensating exactly for the kernel of conjugation

Put $S=Z(X)[2]=\{z\in Z(X):z^2=1\}$, and let $E\le X$ be elementary
abelian of maximum order. Then $S\le E$, since $ES$ is also elementary
abelian. Write $c_x$ for conjugation by $x$. Then
$I_E=\{c_x:x\in E\}$ is elementary abelian of order $|E|/|S|$: the
kernel of conjugation on $E$ is precisely $E\cap Z(X)=S$.

Choose an epimorphism $\chi:A\to C_2$ (finite abelian structure theorem,
or project onto an even cyclic factor and reduce modulo two). Inside the
module of $F_A(X)$ we have a copy of $S$ consisting of the functions
$u_z(t)=z^{\chi(t)}$, $z\in S$, identifying $C_2$ with the binary
exponents. This map of $S$ is injective by surjectivity of $\chi$.
Every inner automorphism fixes $S$ pointwise, so this copy commutes with
$I_E$ and meets it trivially by the split coordinates. Their product
has order $|E|$. This proves weak growth. In fact using all of
$\operatorname{Hom}(A,S)$ gives

$$
 a(F_A(X))\ \ge\ a(X)+(k-1)\dim S,\qquad
 k=\dim_{\mathbb F_2}(A/2A).
$$

**Strictness criterion.** It suffices to exhibit an involution $\tau$
in $\operatorname{Aut}X$ which fixes $S$ pointwise, centralizes $I_E$,
and lies outside $I_E$. Adjoining it to the product just constructed
doubles the order of that elementary abelian subgroup. In particular
an outer involution inducing the identity on $X/Z(X)$ and fixing
$Z(X)$ pointwise suffices: $\tau c_x\tau^{-1}=c_{\tau(x)}=c_x$.
This use of elementary rank rather than group order is the key
difference from [Ltw2](../g21/Ltw2_rev.md).

### 2. A successor always provides the extra direction in the nonabelian case

Suppose $P$ and $Y=F_A(P)$ are nonabelian 2-groups. Write

$$
 B=\operatorname{Aut}P,\quad M=\operatorname{Hom}(A,Z(P)),\quad
 Y=M\rtimes B,\quad U=M^B,\quad W=Z(B)\cap C_B(M).
$$

Here $B$ is a 2-group as a subgroup of $Y$. Commuting with both
factors gives $Z(Y)=U\times W$. Both $U$ and $W$ contain an involution.
Indeed $M\ne1$ by the map $u_z$ and the nontrivial centre of $P$.
Also $\operatorname{Inn}P\ne1$ by noncommutativity, and it is normal in
$Y$: it is normal in $B$ and commutes with $M$. Every nontrivial normal
subgroup of a finite 2-group meets its centre in a subgroup containing
an involution (conjugation orbits on the nonidentity elements have odd
total size, and one can take a power of a fixed nonidentity element).
Apply this to $M$ and $\operatorname{Inn}P$, respectively.

We construct a nonzero character $\lambda:Y\to C_2$ killing $Z(Y)$,
and a central involution $z$, in one of two ways.

1. **$U<M$.** The subgroup $UB$ is proper in $Y$ by split coordinates.
   Choose a maximal subgroup of $Y$ containing $UB$ and let $\lambda$
   be its quotient character. It kills $Z(Y)$ since $W\le B$, and is
   nonzero on $M$ since $MB=Y$. Choose $z\in W$ of order two.
2. **$U=M$.** Then $Y=M\times B$ and $B$ is nonabelian since $Y$ is.
   Here $W=Z(B)<B$. Choose a maximal subgroup containing $MW$, with
   quotient character $\lambda$. It kills $Z(Y)$ and is nonzero on
   $B$. Choose $z\in M$ of order two.

The elementary fact used here is that a maximal subgroup of a finite
2-group has index two and is normal: if it contains a central involution
factor out that involution and induct, and otherwise adjoining that
involution gives the whole group by maximality.

In either case define $\tau(y)=y z^{\lambda(y)}$. This is a homomorphism
because $z$ is central; it fixes the centre, and applying it twice gives
the identity since $\lambda(z)=0$. It is nonidentity since $\lambda$
is nonzero. It induces the identity modulo $Z(Y)$. In case 1 it sends
some element of $M$ outside $M$; in case 2 it sends some element of
$B$ outside $B$. In each case the displaced subgroup is normal in $Y$,
so $\tau$ is outer. This is the centre-fixing version of the shear in
[T1 §2](../g15/T1_gen.md); merely having a shear without checking that
it fixes the central involutions would not suffice. Applying the
strictness criterion of §1 to $X=Y$ proves the local strict inequality.

### 3. Closing the binary orbit

On a periodic orbit the integer $a$ must be constant by §1.
An abelian member of exponent greater than two is impossible: inversion
is a nonidentity involution fixing $S$, and all inner automorphisms
are trivial, so §1 is strict. An abelian member of exponent two and
rank at least two is also impossible: an order-three linear map on a
two-dimensional summand, cycling its three nonzero vectors and extended
by the identity, would belong to the next 2-group. Thus any abelian
member is $1$ or $C_2$. The first is fixed and $F_A(C_2)=C_2^k$ with
$k\ge1$, forcing $k=1$ by the preceding argument; this is exactly the
stated cyclic Sylow condition. If all members are nonabelian, every
one has a nonabelian predecessor and §2 makes **every edge strict**,
contrary to periodicity. No restriction on orders, period, central
exponents, or number of generators is needed.

### 4. The actual direct leaf, including odd Sylows

For precision we give the reduction without assuming that a varying
component has to be binary. Set $A=K^{\rm ab}$. Starting at $N_0=N$,
iterate $N_{i+1}=F_A(N_i)$. By [D1(a)](../g14/D1_rev.md) and
[`Skeleton.lean`](../../lean/Skeleton.lean), `Direct.formula`,
`Direct.step_nil`, `Direct.loop_step`, `Direct.cancel`, all $N_i$
are finite nilpotent, $\operatorname{Aut}^iG\cong K\times N_i$, and
$N_n\cong N_0$ but $N_1\not\cong N_0$. Indeed at each input nilpotence
gives the product formula, and `step_nil` transports the loop and
proves nilpotence of its new factor **before** the next use of the
formula. At the return use cancellation; an isomorphism $N_1\cong N_0$
would already give $\operatorname{Aut}G\cong G$. The use of maps from
$K$ instead of $A$ in `Direct.Next` is equivalent by the universal
property of abelianization, equivariantly for postcomposition.

Write $N_i=P_i\times T_i$ for the Sylow 2-subgroup and the odd Hall
subgroup, both characteristic by nilpotence. Consequently

$$
 N_{i+1}\cong F_A(P_i)\times F_A(T_i):
$$

automorphisms separate on the two characteristic factors, maps to the
centre separate by projections, and postcomposition is coordinatewise.
Now $a(N_i)=a(P_i)$ since elementary binary subgroups project trivially
to $T_i$. The numbers $a(N_i)$ are constant by §1 and the return.
Therefore $F_A(T_i)$ is odd: an involution in this factor would give
an extra independent commuting involution alongside the elementary
subgroup of rank at least $a(P_i)$ in $F_A(P_i)$; use Cauchy's theorem.

Also $F_A(P_i)$ is a 2-group. Its module is a 2-group, and
$\operatorname{Aut}P_i$ is nilpotent as a subgroup of $N_{i+1}$,
hence a 2-group by `Direct.PrimeReduction.primaryTwo` in
[`Skeleton.lean`](../../lean/Skeleton.lean). Here is an elementary
justification as well. For a 2-group $P$ of order greater than two,
every central involution $z$ admits a nonzero character $P\to C_2$
killing it, by a maximal subgroup of $P/\langle z\rangle$. The
corresponding involutory shift has displacement set $\{1,z\}$.
An odd-order automorphism in a nilpotent automorphism group commutes
with these shifts and with $\operatorname{Inn}P$ by commutation of
distinct Sylows. Thus it fixes all central involutions and is the
identity modulo $Z(P)$. On $Z(P)$ it fixes each element by induction
on order: if it fixes the square, it multiplies the element by a
fixed element of order dividing two, which must be trivial by odd
order. Now on $P$ its central displacements are fixed, again trivial
by odd order. Cauchy's theorem proves the assertion; $|P|\le2$ is
immediate.

Hence $P_{i+1}\cong F_A(P_i)$ and $T_{i+1}\cong F_A(T_i)$, with both
returning at $n$. By §3 the $P_i$ are all isomorphic and of order at
most two. Moreover $\operatorname{Hom}(A,Z(T_i))$ is trivial. Otherwise
inverting that odd abelian module and fixing the complement is a
nonidentity involutory automorphism of $F_A(T_i)$ (inversion commutes
with postcomposition), contradicting oddness of $F_A(T_{i+1})$,
which contains $\operatorname{Aut}T_{i+1}$. Thus
$T_{i+1}\cong\operatorname{Aut}T_i$. Since the binary part is constant,
$N_1\not\cong N_0$ forces $T_1\not\cong T_0$. This proves `OnCycle`
for the odd nilpotent $T_0$. Finally the proof of
`Direct.PrimeReduction.nil_case` in `Skeleton.lean` extracts a
varying Sylow subgroup of $T_0$ (its index `p : Pr T₀` is a prime
dividing its order), with `OnCycle` by `piTower` and `extract`.
Such a prime is odd, as required. Equivalently apply the ordinary
prime separation of [D1(b)](../g14/D1_rev.md) to the odd tower.

### Lean interface

These are target signatures, not a claim of a Lean build. In
`MO27861Skel`, let `eaSize X` be the `Finset.univ.sup` over
`H : Subgroup X` of `Nat.card H` when `∀ x : H, x ^ 2 = 1`, and zero
otherwise, using `classical` and `[Finite X]`. Exponent dividing two
implies commutativity by inverting a product, so no linear algebra or
logarithms are needed. The strict inequality is between cardinalities.

```lean
open Direct
variable {K X : Type} [Group K] [Group X] [Finite K] [Finite X]

-- use a finite instance for Next as in Direct.finiteNext
theorem ea_next (he : Even (Nat.card (Abelianization K))) :
    eaSize X ≤ eaSize (Next K X)

theorem ea_next_strict (he : Even (Nat.card (Abelianization K)))
    (hp : IsPGroup 2 X) (hy : IsPGroup 2 (Next K X))
    (hx : ¬ ∀ x y : X, x * y = y * x)
    (hny : ¬ ∀ x y : Next K X, x * y = y * x) :
    eaSize (Next K X) < eaSize (Next K (Next K X))

theorem twist_to_odd (G K N : Type) [Group G] [Group K] [Group N]
    (hc : OnCycle G) (hd : DirectShape G K N)
    (he : Even (Nat.card (Abelianization K))) :
    ∃ (p : ℕ) (H : Type) (_ : Group H),
      p.Prime ∧ p ≠ 2 ∧ OnCycle H ∧ IsPGroup p H
```

Use `MulAut.conj` on the elementary subgroup, the
`SemidirectProduct.inl` and `inr` embeddings, `Subgroup.center`,
`Subgroup.centralizer`, and `Direct.PrimeReduction.shear` with $p=2$
for the shift. To obtain a binary character of $K$, map to
`Abelianization K` then use a cyclic even coordinate as in the
decomposition in `Direct.lift_shear`. To keep the prime in the last
step, retain the `p : Pr G` witness in the existing `nil_case`
proof rather than erasing its divisibility property. Given the
existing `L_odd` signature, the contradiction is then
`obtain ⟨p,H,inst,hp,hne,hc,h₂⟩ := twist_to_odd G K N hc hd he;
exact L_odd p H hp hne hc h₂`.

## Computational checks

The argument is algebraic; the tests check the local inequalities and
the two constructions rather than assuming a periodic example.

Run in this directory under GAP 4.16.1, using
`timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g Ltw3_check1.g < /dev/null`
inside the Cygwin login shell, and likewise for check 2. Both scripts
start with the trusted `ScreenSelfTest()`.

* [Check 1](Ltw3_check1.g) ([output](Ltw3_check1.out)): **SCREEN PASS**.
  For every SmallGroups 2-group $2\le |P|\le64$ with binary automorphism
  group, and twists $C_2,C_4,C_2^2$, retaining $|Y|=|F_A(P)|\le512$,
  the script built $Y$ from the actual automorphism group and its action
  on the central torsion. It checked the §1 inequality on **194** pairs,
  with just two ties (the cyclic twists of $C_2$). For all **163**
  pairs with $P,Y$ both nonabelian, it constructed the actual
  automorphism of §2, verified that it is outer of order two, centralizes
  the inners and fixes the centre, and checked that adjoining it to the
  image of a largest elementary subgroup of $Y$ yields an elementary
  group $J$ fixing $Z(Y)[2]$ with $|J||Z(Y)[2]|=2^{1+a(Y)}$.
  There were 28 nontrivial-action and 135 trivial-action cases.
  For instance with $C_2$ twist, `SmallGroup(16,3)` gives ranks
  $3,6,\ge7$ and $D_8$ gives $2,3,\ge4$.
  The rank routine adapts [Lop2's independent recursion](../g21/Lop2_v1_lib.g):
  in a current centralizer $C$, either a largest elementary subgroup
  is $Z(C)[2]$, or one of its noncentral involutions can be conjugated
  to a class representative, putting the conjugate subgroup in that
  representative's proper centralizer. Thus the recursion computes the
  maximum; the third ranks above are witnessed lower bounds, not computed
  by enumerating the whole second successor.
* [Check 2](Ltw3_check2.g) ([output](Ltw3_check2.out)): **SCREEN PASS**.
  Independently compute $\operatorname{Aut}(S_3\times N)$ via `AutSucc`
  for $N=P\times C_q$, $P$ one of $1,C_2,C_4,D_8$ and
  `SmallGroup(16,3)`, $q=1,3,5$ (15 cases). Here $S_3$ is complete
  (its three transpositions generate and conjugation realizes all six
  permutations of them), with abelianization $C_2$. Check the product
  order and recover the nilpotent factor from the upper central series:
  $S_3$ is centreless, so each upper central term lies in the other
  factor and a term of its order equals it. All ten cases with a
  nontrivial odd factor strictly increased binary rank, including
  $3\to7$ at $P=$ `SmallGroup(16,3)` for both $q=3,5$. The $D_8$
  test additionally computed the actual second successor (order 256),
  giving ranks $2,3,6$. An initial all-subgroup-class implementation
  timed out at 900 seconds on the last case. The completed rerun uses
  all subgroup classes through order 64 and above that an exact largest
  clique search among nonidentity involution cosets modulo $Z(G)[2]$,
  testing commutation of representatives in $G$. These properties are
  independent of representatives. A largest commuting collection of
  involutions, with identity adjoined, is an elementary subgroup since
  adjoining products preserves commutation and exponent dividing two;
  it contains all central involutions and is a union of these cosets.
  Thus one plus the clique size, times $|Z(G)[2]|$, gives its order.

## Relevance

The twisted branch of [D1(b)](../g14/D1_rev.md) is empty at every
order. In particular a nonconstant all-direct automorphism tower now
requires an ordinary $p$-group example, and in the even-abelianization
case an **odd** $p$-group example. This does not exclude ordinary
$p$-group examples.
