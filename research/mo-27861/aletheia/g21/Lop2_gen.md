# Lop2 — Elementary rank as a potential for odd automorphism towers

## Claim

Let $p$ be an odd prime, and write $a(P)$ for the largest dimension of an elementary
abelian $p$-subgroup of $P$ (**not** the minimum generator number). Consider
a periodic sequence of nontrivial finite $p$-groups
$P_{i+1}\cong\operatorname{Aut}P_i$, indexed modulo $n$. Put
$a_i=a(P_i)$, $d_i=d(P_i)$ (minimum generator number), and $c_i$ equal
to the nilpotency class. Then

1. $a_{i+1}\ge(1-p^{-d_i})a_i$. If $c_i<p$ then $a_{i+1}>a_i$;
   if $c_i=p$ then $a_{i+1}\ge a_i$. Strict growth also holds in
   **any class** if $(kx)^p=x^p$ for all $x\in P_i$ and
   $k\in\Omega_1 Z(\Phi(P_i))$; in particular this holds for regular
   $p$-groups.
2. If the ranks vary (in particular if **even one** $c_i<p$), **every**
   $a_i\ge p^2-1$, every $|P_i|\ge p^{p^2+1}$, and some $c_i\ge p+1$.
   More precisely, on a rank drop of $\delta=a_i-a_{i+1}>0$,
   every elementary abelian subgroup of maximum dimension in $P_i$
   lies in $\Phi(P_i)$, and
   $$
       \log_p|\Omega_1 Z(\Phi(P_i))|
           \ \ge\ r_i+\delta(p^{d_i}-1),
       \qquad r_i=\log_p|\Omega_1 Z(P_i)|.
   $$
3. If $b$ of the $n$ members have class at most two, then
   $$
   \left(2-\frac4{p^2-1}\right)^b(1-p^{-2})^{n-b}\le1 .
   $$
   In particular **no orbit of period at most four contains a class-two
   member**, with no restriction on the orders or classes elsewhere.

The local assertions in (1) and the drop assertion in (2) only require
$P$ a nontrivial finite $p$-group and $A=\operatorname{Aut}P$ without
involutions; the successor rank is $a(A)$. This does not exclude a
class-two member of an arbitrarily long orbit.

## Proof

### 1. Subgroups that give elementary abelian automorphisms

We use the conventions of [Loc, central shifts](../g20/Loc_gen.md) and
the Burnside basis theorem in the form proved there. Write
$F=\Phi(P)=P^p P'$, $V=P/F$, $d=\dim V$, $S=\Omega_1 Z(P)$,
$r=\dim S$. Since $A$ has no involution, $P$ is nonabelian and
$S\le F$ (otherwise split off and invert a central $C_p$). Thus $d\ge2$
and $r\ge1$. Write $a=a(P)$ and choose an elementary abelian subgroup
$M$ of dimension $a$. It contains $S$ by maximality. Let $U=MF/F\le V$,
$t=\dim U$. The elementary abelian subgroup
$E=\operatorname{Hom}(V,S)$ of central shifts has dimension $dr$ and
centralizes the inner group. The subgroup $I$ of inner automorphisms by
elements of $M$ has dimension $a-r$. All elements of $I$ fix $M$
pointwise, so $I\cap E$ has dimension at most $(d-t)r$. Consequently

$$
                       a(A)\ge a+(t-1)r.                    \tag{1}
$$

For $t\le1$ we use more shifts. Put $K=\Omega_1 Z(F)$ and
$L=K^U$, with the conjugation action of $V$ (well defined since $F$
centralizes $K$). Thus $L$ centralizes $M$, so $L\le M$ by maximality.
It is $V$-invariant since $V$ is abelian, and is a module for
$W=V/U$ with $L^W=S$. Put $k=\dim L$ and

$$
 h=\dim H^1(W,L).
$$

Here $H^1$ simply means cocycles modulo coboundaries. With right
conjugation, cocycles satisfy $f(xy)=f(x)^y+f(y)$ in additive module
notation; coboundaries $x\mapsto l^x-l$ have dimension $k-r$.
Inflate along $P\to W$. Each cocycle gives an automorphism
$x\mapsto x f(\bar x)$, multiplying by a member of $L$ on the right.
The identity for cocycles proves multiplicativity, and composition adds
cocycles since $L\le F$; in particular negation supplies inverses.
These automorphisms form an elementary abelian group $D$ of dimension
$k-r+h$ fixing $M$ and $F$ pointwise. They centralize $I$ and $E$
(the latter shifts fix $F$ and preserve cosets modulo $F$).

Complement the shifts vanishing on $U$ in $E$ by a subspace $E_0$ of
dimension $tr$. Restriction to $M$ is injective on $E_0$, so
$D\cap E_0=1$ and $I\cap DE_0=I\cap D$. The preimage $B$ of $I\cap D$
in $M$ contains $L$ by the coboundary construction. Moreover
$B\cap F=L$: such elements centralize $F$ and $M$ and have order
dividing $p$. Hence $\epsilon=\dim(B/L)\le t$ and
$\dim(I\cap D)=k-r+\epsilon$. Taking the dimension of $IDE_0$ gives

$$
              a(A)\ge a+(t-1)r+h-\epsilon.                 \tag{2}
$$

### 2. Two elementary module bounds

For any elementary abelian $W$ of dimension $m\ge1$ and module $L$
as above, we prove

$$
 k\ge r+(r-h)(p^m-1).                                      \tag{3}
$$

If $J$ is the augmentation ideal in $R=\mathbf F_p[W]$, then also

$$
 J^{p-1}L=0\quad\Longrightarrow\quad
 h\ge r,\ \text{strictly if }m\ge2.                       \tag{4}
$$

Here are proofs to specify exactly the cohomology and commutative
algebra needed. The regular module $R$ can be viewed as functions on
$W$, with $f^x(y)=f(xy)$ (delta functions permute regularly).
Each finite $W$-module $T$ embeds into functions $W\to T^W$ by
$u\mapsto(y\mapsto\pi(u^y))$ for any linear retraction $\pi:T\to T^W$.
The kernel has no nonzero invariant vector, hence is zero: every
nonzero module for a $p$-group in characteristic $p$ has a nonzero
fixed vector, by orbit counting.

Embed $L$ thus into $R^r$; it contains all constants. Set
$Q=R^r/L$. Then $Q^W\cong H^1(W,L)$: a fixed coset of $u$ maps to
the class of $x\mapsto u^x-u$, with zero kernel since the constants
are in $L$. Surjectivity follows because every cocycle $f$ into the
function module is such a coboundary: take $u(y)=f(y)(1)$ and apply
the cocycle identity at $xy$. Embed $Q$ in $R^h$ by the same construction.
Thus $L=\ker D_0$ for an $h$-by-$r$ matrix $D_0$ over

$$
 R=\mathbf F_p[X_1,\ldots,X_m]/(X_1^p,\ldots,X_m^p),
 \qquad X_i=w_i-1
$$

for a basis $w_i$ of $W$ (the indicated surjection has equal
dimensions). All entries are in $J=(X_1,\ldots,X_m)$ since $D_0$
kills the invariant vectors, generated in each copy by the top
monomial $\prod X_i^{p-1}$. Thus $r p^m-k\le h(p^m-1)$, proving (3).

For (4), suppose $h\le r$, and pad $D_0$ with zero rows to make it
square. Use the perfect symmetric pairing on $R$ taking the top
coefficient of the product (monomials pair with their complements),
summed in each coordinate. The orthogonal complement of $\ker D_0$
is $\operatorname{im}D_0^{\mathsf T}$ by ordinary linear algebra.
If $J^{p-1}L=0$, then $X_i^{p-1}R^r$ is in this orthogonal complement
for every $i$. Therefore there are matrices $B_i$ with
$D_0^{\mathsf T} B_i=X_i^{p-1}1_r$ over $R$. Lift all matrices to
polynomials, using one fixed lift of $D_0$ and keeping any zero rows.
Every error entry in this identity has degree at least $p$. In the
polynomial ring the determinant of the lifted product thus has
lowest homogeneous term $X_i^{r(p-1)}$. In particular no row was
padded, so $h=r$. The lowest homogeneous part of the determinant
of the lifted $D_0$ is a nonconstant polynomial (entries have no
constant term), dividing $X_i^{r(p-1)}$ for **every** $i$, since
lowest parts multiply in a polynomial domain. This is impossible
if $m\ge2$. This proves (4).

### 3. Growth in small class and the geometry of any drop

We will use the following involution observation twice. If
$P=Y\langle x\rangle$ with $Y$ normal elementary abelian and $P/Y$
nontrivial cyclic, $P$ has an involutory automorphism. Indeed,
conjugation $T$ by $x$ on $Y$ is unipotent. On each Jordan block of
length $l$ identify $Y_{\rm block}$ with
$\mathbf F_p[z]/(z-1)^l$ with $T$ multiplication by $z$.
The linear involution $u(z)\mapsto(-1)^l u(z^{-1})$ reverses $T$
and acts as $-1$ on the fixed line spanned by $(z-1)^{l-1}$.
Together these maps and $x\mapsto x^{-1}$ respect conjugation and
the power relation $x^{|P/Y|}\in Y^T$, hence define an automorphism
(normal forms $x^j y$, $0\le j<|P/Y|$). It has order two since the
quotient has odd order greater than one.

If $d=2,t=1$ then $\epsilon=0$. Otherwise some $y\in B\setminus F$
centralizes $F$ and has order $p$. Choose $x$ completing it to a
generating pair. Every conjugate of $y$ is $y$ times an element of
$F$, hence commutes with $y$, so all its conjugates commute pairwise.
Their normal closure $Y$ is elementary abelian, and the preceding
observation contradicts the absence of involutions.

If $c=\operatorname{cl}(P)<p$, then $J^{p-1}L=0$: products of
$p-1$ differences act as commutators of length $p$ starting in $L$.
The same vanishing follows from the stated power condition. Indeed,
moving the $K$-factors together in $(kx)^p$ shows the condition is
the vanishing on $K$ of all full sums of $p$ consecutive conjugations,
or $(x-1)^{p-1}$ in the module notation (one may replace $x$ by its
inverse). On $L$ these powers span $J^{p-1}$ modulo $J^p$: modulo $J^2$
the differences $x-1$ range over all linear forms in the $X_i$, and
products of $p-1$ linear forms are linear combinations of their sums'
$(p-1)$st powers by inclusion-exclusion and division by $(p-1)!$.
Thus $J^{p-1}L=J^pL$, which is zero by nilpotence of $J$.
For regular $p$-groups this power condition is immediate from the
definition: the correction to $k^p x^p$ is a product of $p$th powers
of elements of $\langle k,x\rangle'\le K$.

For $t=0$ apply (4) with $m=d\ge2$ in (2); for $t=1,d\ge3$ apply it
with $m=d-1\ge2$, and for $t=1,d=2$ use $h\ge r\ge1$ and $\epsilon=0$.
For $t\ge2$ use (1). In all cases $a(A)>a$.

Now suppose $\delta=a-a(A)>0$, with no class restriction. By (1)
every maximum $M$ is in $F$, so $t=0,L=K,W=V$. By (2),
$r-h\ge\delta$, and (3) gives

$$
 a\ge k\ge r+\delta(p^d-1)\ge\delta p^d.                   \tag{5}
$$

In fact $c\ge p+1$. For every nonzero linear form $\lambda:V\to\mathbf F_p$
let $H=\ker\lambda$, and choose $x$ with $\lambda(x)=1$.
Inflation $H^1(V/H,K^H)\to H^1(V,K)$ is injective: if an inflated
cocycle is a coboundary, its defining vector is fixed by $H$.
On $K^H$, a cocycle on the cyclic quotient is specified by its value
at $xH$, arbitrary in the kernel of
$N_x=1+x+\cdots+x^{p-1}=(x-1)^{p-1}$. Coboundaries have dimension
$\dim K^H-r$. Therefore $r-\operatorname{rank}(N_x|_{K^H})\le h<r$.
Choose $k_\lambda\in K^H$ with $s_\lambda=N_x k_\lambda\ne0$.
For $v_1,\ldots,v_{p-1}\in V$ we have

$$
 \prod_{j=1}^{p-1}(v_j-1)\,k_\lambda
   =\prod_{j=1}^{p-1}\lambda(v_j)\ s_\lambda .             \tag{6}
$$

Indeed $v_j$ acts on $K^H$ as $x^{\lambda(v_j)}$; all terms above
degree $p-1$ in $x-1$ vanish. If $c\le p$, every such product kills
$K\cap P'$ by commutator length. Take the $d$ coordinate forms and
the sum of the first two. Their $d+1$ chosen vectors are independent
modulo $K\cap P'$: evaluate a putative relation by (6) first on a
tuple containing both the first and second basis vectors and no
others (possible since $p-1\ge2$), then on each constant basis tuple.
This contradicts the embedding of $K/(K\cap P')$ into the $d$-generated
abelian $p$-group $P/P'$, whose $p$-torsion has rank $d$. This proves
the class restriction and all local assertions of (1)–(2) of the claim.

### 4. The class-two factor and telescoping

Suppose $P$ has class two. Then $a\le d+r$, by projecting $M$ into
the abelian $P/Z(P)$, and $a(A)\ge dr$ by central shifts.
We need $r\ge2$. Here is the cyclic-centre exclusion explicitly, a
special instance of the graded-data obstruction [Lop, part A](../g20/Lop_rev.md).

If $Z=Z(P)$ is cyclic of order $q$, then $C=P/Z$ has exponent dividing
$q$ by centrality of commutators, and the alternating pairing
$\beta:C\times C\to Z$ given by commutators identifies $C$ with
$\operatorname{Hom}(C,Z)$ (zero radical and equality of orders).
The map $v\mapsto\tilde v^q$ on $C$ is a well-defined homomorphism
since $q\mid\binom q2$; write it as $\beta(v,w)$.
Decompose $C$ orthogonally into hyperbolic planes: for a maximum-order
element $u$ of order $m$, the corresponding functional has order $m$,
so some $v$ pairs with it to order $m$. They span $C_m^2$, and
subtracting multiples of $u,v$ kills both pairings of any element
with this plane, giving an orthogonal direct complement. Continue on
the complement. In each plane choose a basis $x_i,y_i$ so the
projection of $w$ lies in $\langle y_i\rangle$ (divide coordinates by
their common $p$-power and extend a primitive vector to a basis;
if zero any basis works). Thus $\tilde y_i^q=1$. Writing $m_i=|y_i|$,
we have $\tilde y_i^{m_i}\in Z^{m_i}$, because in the cyclic $Z$ it
is killed by $q/m_i$. Adjust the lift to have order $m_i$.
Fix these lifts of $y_i$, invert all lifts of the chosen $x_i$ and
invert $Z$. This respects the power relations and inverts the only
possibly nontrivial commutators, within each plane. These relations
suffice by the ordered basis normal form modulo $Z$. The resulting
involution is impossible.

On an orbit with varying ranks choose an edge entering the minimum
rank from above. Equation (5) gives
$a_{\min}\ge\delta(p^d-1)\ge p^2-1$. An elementary abelian subgroup
of index $p$ would be normal and give the involution of §3, so each
member has order at least $p^{a_{\min}+2}$. At any class-two step
the ranks vary by §3, and therefore

$$
 \frac{a(A)}{a}\ \ge\ \frac{dr}{d+r}
 \ \ge\ 2-\frac4{d+r}\ \ge\ 2-\frac4{p^2-1},
$$

where $(d-2)(r-2)\ge0$. On all other steps the ratio is at least
$1-p^{-2}$ by (5). Multiplying around the orbit gives the claim.
For $n\le4,b\ge1$ the product is at least
$(3/2)(8/9)^3=256/243>1$.

### Lean target

One can state the short-period obstruction in `MO27861Skel` using the
existing `tower` and explicit prime-power hypotheses on the levels:

```lean
theorem L_odd_short_classTwo (p n : ℕ) (G : Type) [Group G]
    (hp : p.Prime) (ho : p ≠ 2) (hf : Finite G) (hnt : Nontrivial G)
    (hn : 1 ≤ n) (hn4 : n ≤ 4)
    (hc : ∀ x y : G, x⁻¹ * y⁻¹ * x * y ∈ Subgroup.center G)
    (hlevels : ∀ i : ℕ, i < n →
      letI := (OMA.S_mo_27861.tower G i).2
      IsPGroup p (OMA.S_mo_27861.tower G i).1)
    (hreturn : letI := (OMA.S_mo_27861.tower G n).2
      Nonempty ((OMA.S_mo_27861.tower G n).1 ≃* G)) : False
```

This is a proposed signature, not a checked Lean proof. Rank $a$ can
be defined as the maximum `Nat.log p (Nat.card M)` over `M : Subgroup G`
with `IsMulCommutative M` and `∀ x : M, x ^ p = 1`. For the class
induction the local contradiction is `a (MulAut P) ≤ a P` together
with `Group.nilpotencyClass P < p` and the stated odd hypotheses.

## Computational checks

The proof does not rely on finite enumeration. Scripts and their `.out`
logs are in this directory. Each run used GAP 4.16.1 with `-q -b -o 8g`,
a 900-second wall-clock limit and the self-tests in `../screenlib.g`.
The input groups are the nontrivial SmallGroups entries of orders $3^j$
for $1\le j\le7$ and $5^j$ for $1\le j\le5$. The identity, not covered
by the theorem, is fixed by Aut.

* `Lop2_check1.g` and wrappers `1a`, `1b`, `1c`, `1e` screen for
  $p$-group automorphism groups, skipping abelian groups and $S\not\le F$
  by §1. Actual successors use `Image(IsomorphismPcGroup(A))` with
  `A:=AutomorphismGroup(G)`. For order 2187, use complete `TOTAL` rows
  from `1a` (1–3500), `1b` (3501–6500), `1c` (6501–9250) and `1e`
  (9251–9310). `1c` timed out during its last block; ignore its three
  partial `CASE` lines after the last total. The repeated last block
  `1e` additionally skips the three cyclic-centre class-two groups
  9275, 9308, 9309 by §4. The action and exponent diagnostics in this
  exploratory screen are not used as exclusions.
* `Lop2_check2.g` tests the proof's numerical module constraints on
  **all** nonabelian inputs with $S\le F$, including every input whose
  automorphism group is a $p$-group. For $L=K$, $W=V$ it computes
  $h$ from the cocycle equations on a basis: for matrices
  $X_i=w_i-1$, the assigned row vectors satisfy
  $v_i X_j=v_j X_i$ and $v_i X_i^{p-1}=0$. These are exactly the
  commuting and order-$p$ relations. The script checks (3), the
  short-module obstruction (4) by products of differences when $h\le r$,
  and $h<r\Rightarrow c\ge p+1$ from (6). Totals:

| prime | nonabelian, $S\le F$ | $h=r$ | $h<r$ | $p$-group Aut | class two with $p$-group Aut |
|---|---:|---:|---:|---:|---:|
| 3 | 9295 | 75 | 0 | 2149 | 670 |
| 5 | 70 | 0 | 0 | 1 | 0 |

* `Lop2_check3.g` directly checks ranks on all 75 borderline inputs
  $h=r$ that survive the first two cheap filters, testing the 21 with
  $p$-group Aut against $a(A)\ge a(P)$. It recursively searches
  centralizers of representatives of noncentral order-$p$ conjugacy
  classes; every elementary subgroup larger than the central socle
  is conjugate into one such centralizer. The target search stops when
  a sufficient witness is found. Additionally it computes the source
  rank and constructs the shifts of §1 on these five class-two samples:

| SmallGroup | $a(P)$ | witnessed $a(A)\ge$ |
|---|---:|---:|
| (729,135) | 3 | 9 |
| (729,467) | 3 | 8 |
| (2187,6516), (2187,6524), (2187,6567) | 4 | 12 |

* `Lop2_check4.g` uses 27 separate test modules, the nonzero powers
  $J^l$ (including $l=0$) of the augmentation ideal in the regular
  module for $C_p^2$, $p=3,5,7$. It computes $r=1$ and
  $h=\min(l,2p-l)$ throughout. In particular the $l=0$ cases have
  $h<r$, attain equality in (3), and satisfy the norm bound in §3 on
  every line. These are tests of the module argument, not asserted
  examples of rank drops for actual group towers.

## Relevance

The class-two edge need not be extremal in order. Instead of comparing
orders or requiring equality at the next step, this argument bounds
how much of the **elementary rank** gained on that edge can ever be
lost in a single step. A class-two member requires a later drop at
class at least $p+1$ and an unusually large elementary abelian
subgroup throughout the orbit. This also obstructs the next classes
uniformly up to class $p-1$, but leaves higher-class returns open.
