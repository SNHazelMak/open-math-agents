# T1 — Small outer groups and the minimum order of a twisted 2-orbit

## Claim

Let $A\ne1$ be a finite abelian $2$-group, $\exp A=2^a$, and suppose that

$$
N_{i+1}\simeq F_A(N_i)=\operatorname{Hom}(A,Z(N_i))\rtimes\operatorname{Aut}N_i
$$

is a **nonconstant periodic** sequence of finite $2$-groups. The action is
postcomposition. Then **every member has order at least $2^{17}=131072$**.
No bound on the orders of the other members is assumed.

More precisely, every member $X$ is nonabelian, $d(X)\ge3$, and the common
central exponent $2^e$ satisfies $e\ge\max(3,a+1)$. Here $d$ is the minimum
number of generators. For any edge $X\to Y$ with $|Y|\le |X|$, if the
centre of $X$ has rank two, $A$ is cyclic, $X$ has no nontrivial abelian
direct factor, and

$$
Z(X)\simeq C_{2^k}\times C_{2^e},\qquad 1\le k\le a<e.
$$

If $k=1$ then $e\ge4$. In particular, for $A=C_2$ and central exponent
eight, every nonincreasing edge must start at a group of centre rank
at least three.

## Proof

All logarithms are to base two. For an abelian $2$-group $D$, write
$D[m]=\{x:x^m=1\}$. We use $Z_2$ for the second centre and $\Phi$ for
the Frattini subgroup. We use the Burnside basis theorem in the form
$d(G)=\dim_{\mathbf F_2}G/\Phi(G)$ and $\Phi(G)=G^2G'$ for finite $2$-groups.

### 1. What propagates

By [D1(c)1–2](../g14/D1_rev.md) (using [O5 §5](../g11/O5_gen.md)), every
automorphism group is a $2$-group, every centre is noncyclic with common
exponent $2^e>2^a$, and the elementary-divisor orders of $A$ are distinct.
In particular $a=1$ implies $A=C_2$. With three consecutive terms
$P,X,Y$, put

$$
m=2^a,\quad B=\operatorname{Aut}P,\quad M=\operatorname{Hom}(A,Z(P)),
\quad X=M\rtimes B,\quad U=M^B,\quad W=Z(B)\cap C_B(M).
$$

Here $C_B(M)$ denotes the kernel of the action on $M$. Commuting with $M$
and $B$ separately gives $Z(X)=U\times W$. Thus $\exp W=2^e$ since
$\exp U\le m$. The same argument on $X\to Y$ gives an automorphism of
order $2^e$ in $Z(\operatorname{Aut}X)$.

We recall why this implies

$$
\exp(Z(X)\cap\Phi(X))=2^e,\qquad \exp(X/X')\ge 2^e.                 \tag{1}
$$

As in [P3 §1](../g14/P3_gen.md), for any noncyclic $2$-group $G$,
each $\alpha\in Z(\operatorname{Aut}G)$ fixes both $G/\Phi(G)$ and
$Z(G)[2]$ pointwise. Indeed if $D$ is maximal and $z\in D\cap Z(G)$
has order two, the automorphism multiplying the nontrivial coset of $D$
by $z$ has fixed subgroup $D$ and displacement subgroup $\langle z\rangle$.
Commutation preserves both. Every $D$ contains such a $z$ by the
nontrivial intersection of a nontrivial normal subgroup of a finite
$2$-group with its centre (conjugacy-class counting), and each $z$ is
in some maximal subgroup by noncyclicity. Preserving every hyperplane
over $\mathbf F_2$ fixes the quotient pointwise.

Commutation with inners gives $\alpha(x)=xf(x)$ for a homomorphism
$f:G\to Z(G)\cap\Phi(G)$. It kills $Z(G)[2]$, so on central elements it
lowers order by at least a factor two until triviality. If $\exp f(G)=2^j$
then $\alpha^{2^j}=1$: in the binomial expansion of the displacement,
the term $f^i(x)^{\binom{2^j}{i}}$ vanishes since $f^i(G)$ has exponent
at most $2^{\max(0,j-i+1)}$ and $v_2\binom{2^j}{i}\ge j-v_2(i)\ge j-i+1$.
The expansion follows inductively by centrality of all corrections.
Taking $G=X$ and $|\alpha|=2^e$ proves (1). In particular $X$ cannot be
abelian, since then $\Phi(X)=X^2$. This holds also for $P$.

Now $B$ contains the noncyclic $\operatorname{Inn}P=P/Z(P)$, so $d(B)\ge2$.
Write $C=M/[M,B]$. This is nontrivial: the action on
$\operatorname{Hom}(M,C_2)$ has a nonzero fixed vector by orbit counting.
Since $X_{\rm ab}=C\times B_{\rm ab}$, we have $d(X)\ge3$.
Also $d(M)=d(A)d(Z(P))\ge2$, and $d(U)\ge d(A)$ by taking all maps
into one fixed central subgroup of $P$ of order two (again by orbit
counting).

### 2. Outer automorphisms from the split module

Write $Z=Z(X)$, $n=\log|Z|$, $r=d(Z)$, $s=\log|\operatorname{Out}X|$,
$\ell=\log|\operatorname{Hom}(A,Z)|$, $w=d(W)$ and $c=d(C)$. Every
$f:C\to W$ gives an automorphism of $X$ fixing $B$ pointwise and sending
$x\in M$ to $xf(\bar x)$. Indeed the correction is a homomorphism into
the centre killing $B$, with inverse correction $-f$. These automorphisms
form a subgroup disjoint from the inners since a nonzero correction
does not preserve $M$. In particular

$$
s\ge cw,\qquad \ell\ge r+a-1.                                      \tag{2}
$$

The second inequality counts maps from just a $C_m$ summand of $A$
into $Z$, which has a factor of order $2^e$ and $r-1$ further factors.

For $a=1$ we have the stronger $s\ge cw+1$. Indeed $M=Z(P)[2]$ and
$Z(B)$ acts trivially on $M$ by §1. There is a nontrivial $B$-equivariant
automorphism of $M$: take a nonidentity central element of the image
of $B$ on $M$ if that image is nontrivial, and otherwise use $d(M)\ge2$.
Extend it by the identity on $B$. If this were inner by an element
$xb$ with $x\in M,\ b\in B$, centralizing $B$ would force $b\in Z(B)$
by projection, so conjugation on $M$ would be trivial. Moreover the
extended automorphism is outside the product of the inners and the
preceding corrections: among that product only the inners preserve $M$.
The extra factor of two follows since $\operatorname{Aut}X$ is a $2$-group.

If $|Y|\le|X|$ then $s\le n-\ell$ by the exact order formula. If $e=2$
then $a=1$ and $n-\ell$ is the number of order-four factors of $W$,
at most $w$, impossible. Such an edge exists by periodicity, proving
$e\ge3$ throughout.

**Rank two.** Suppose $r=2$. Then $U,W$ are cyclic of orders $2^k,2^e$
respectively, $1\le k\le a$, and $A$ is cyclic because $d(U)\ge d(A)$.
Thus $\ell=a+k$ and on a nonincreasing edge $s\le e-a$.
Moreover $U[2]\le X'$: the action on $M$ is nontrivial since $M$ is
noncyclic and $U$ cyclic, and the nontrivial normal subgroup $[M,B]$
meets $Z(X)$ nontrivially, necessarily in $U$.

There is no nontrivial abelian direct factor. A cyclic direct factor
would have order $2^k$ or $2^e$ by the elementary divisors of $Z$.
The latter contradicts (1), since the other central factor has smaller
exponent. In the former case projection to the direct factor must map
$U$ onto it: a generator of the direct factor lies in $U W[2^k]$ and
$W[2^k]\le W^2$ projects into the squares. This contradicts $U[2]\le X'$.

Let $T$ denote the central automorphisms of $X$, i.e. those inducing
the identity on $X/Z$. They fix $X'$ pointwise because central corrections
do not change commutators. Hence $T$ fixes $U[2]$; it fixes $W[2]$ too
because this is the characteristic order-two subgroup $Z^{2^{e-1}}$.
Thus $T\operatorname{Inn}X$ fixes $Z[2]$. If $a=1$, not every automorphism
can do so: otherwise $Y=Z[2]\times\operatorname{Aut}X$ has a direct
$C_2^2$, admitting an automorphism of order three. This gives

$$
[\operatorname{Aut}X:T\operatorname{Inn}X]\ge2\quad(r=2,\ a=1).       \tag{3}
$$

In this case the split-module automorphism just constructed fixes $U$
and $W$ pointwise ($|U|=2$); the corrections from $C$ to $W$ belong to
$T$. Thus the preceding count $s\ge cw+1$ takes place inside the
pointwise stabilizer of $Z[2]$, giving $s\ge cw+2\ge3$. Consequently
$e\ge4$ on a nonincreasing edge of this type.

For $a=2,\ k=1$, suppose $e=3$ on a nonincreasing edge. Then $s\le1$
and (2) gives $s=1$. The order-two subgroup of corrections given by
one nonzero $C\to W[2]$ complements $\operatorname{Inn}X$. It centralizes
the inners since every element of $T$ does, so
$\operatorname{Aut}X\simeq\operatorname{Inn}X\times C_2$. It fixes
$U\le X'$ and $W\le B$, hence all of $Z$. Now
$Y=Z[4]\times\operatorname{Aut}X$ has a direct $C_2^2$ from $U$ and
the complement, again impossible. For $a\ge3$, $e\ge4$ already. This
proves the stated rank-two structure.

### 3. Two order estimates

Write $d=d(X)$, $I=X/Z$, $Q=I/Z(I)$, $v=\log|Q|$, $t=\log|T|$.
Let the cyclic factors of $X_{\rm ab}$ have orders
$2^{b_1},\ldots,2^{b_d}$ in descending order, so $b_1\ge e$ by (1).
Set

$$
L=\sum_{j=2}^d(\min(b_j,e)-1).
$$

Split $X=H\times D$ with $H$ having no nontrivial abelian direct
factor and $D$ abelian, by repeatedly splitting off cyclic factors.
Put $\delta=d(D)$. These cyclic factors have distinct orders, since
two equal factors admit the order-three matrix
$\left(\begin{smallmatrix}0&1\\-1&-1\end{smallmatrix}\right)$.
By (1) at least one order-$2^e$ factor of $Z$ is contributed by $Z(H)$:
$\Phi(X)=\Phi(H)\times D^2$. In particular

$$
\delta\le r-1,\qquad n-\delta\ge e+r-2.
$$

Indeed each further cyclic factor contributes at least one to $n-\delta$
except possibly one direct factor of order two. For $r=2$ we have
$\delta=0$ by §2.

We have the lower bound

$$
t\ge\log|\operatorname{Hom}(X_{\rm ab},Z)|-\delta
  \ge n-\delta+(d-1)r+L.                                          \tag{4}
$$

For the first inequality, consider central corrections $f:X\to Z$
whose $D\to D$ block has even diagonal entries. This costs exactly
$\delta$ binary choices. The identity plus this block is invertible on
$D$: modulo squares it is triangular with diagonal ones, by distinct
orders, so apply the Burnside basis theorem. To see that $x\mapsto xf(x)$
has trivial kernel, solve the $D$ equation for the $D$ coordinate as
a homomorphism of the $H$ coordinate. Substitution into the $H$ equation
gives $h g(h)=1$ with $g:H\to Z(H)$ a homomorphism. Such a $g$ is
nilpotent under composition: for a large power $g^j$ its image stabilizes
and $g^j$ restricts to an automorphism there, so the image is a central
direct factor complementary to the kernel, hence trivial. Iterating
$g(h)=h^{-1}$ now gives $h=1$. This proves injectivity, hence bijectivity.
The second inequality of (4) counts maps out of the largest cyclic
factor using (1), then counts at least $r$ bits per remaining factor
plus its extra bits mapping to a factor of order $2^e$.

The intersection $T\cap\operatorname{Inn}X$ identifies with $Z(I)$:
conjugation by $x$ is central precisely when $xZ$ is central in $I$.
Thus if $g=1$ for $r=2,\ a=1$ and $g=0$ otherwise, (3) gives

$$
q:=\log|Y|\ \ge\ \ell+t+v+g.                                      \tag{5}
$$

For the second estimate suppose $v>0$, and write $2^h=\exp Q$.
Then $Q$ is noncyclic (a group cyclic modulo its centre is abelian),
so $1\le h\le v-1$. We claim

$$
\log|I|\le h+\sum_{j=h}^{v-1}j+b_2+\sum_{j=2}^d b_j.                \tag{6}
$$

First, $|I'|\le 2^{\sum_{j=h}^{v-1}j}$. Start with the abelian preimage
in $I$ of a cyclic subgroup of $Q$ of order $2^h$ and ascend by
index-two steps to $I$ (the normalizer condition for finite $2$-groups).
At a step $J\lhd K$ with $|J/Z(I)|=2^j$, take $x\in K\setminus J$.
Modulo $J'$, $K'$ is the image of conjugation by $x$ minus the identity
on $J/J'$: this image kills all the remaining commutators upon quotienting,
as $K=\langle x,J\rangle$. It has size at most $|J/Z(I)|$, since the
map kills $Z(I)$. Multiplication proves the bound.

Next choose lifts $x_1,\ldots,x_d$ of a cyclic basis of $X_{\rm ab}$;
they generate $X$ by Burnside. Since $x_1^{2^h}\in Z_2(X)$, its
commutator with a variable element defines a homomorphism to $Z$.
This homomorphism kills $x_1$ and $X'$, hence has exponent at most
$2^{b_2}$ in its image. Thus $x_1^{2^{h+b_2}}\in Z$, and the image
of $x_1$ in $I_{\rm ab}$ has order at most $2^{h+b_2}$. The other
generators have orders there at most $2^{b_j}$. This proves (6).

### 4. The edge entering the minimum

Choose $Y$ of minimum order. Then $|X|\ge|Y|$, so
$|\operatorname{Aut}X|<|X|$ because $\ell>0$. By the class-two lemma
of [O2 §2](../g10/O2_gen.md), every finite group of class two and
prime-power order has automorphism group at least as large as itself.
Thus $X$ has class at least three and $v\ge2$. In particular (6) applies.

Suppose $q\le16$. By (2), (4), (5), $e\ge3$, and $d\ge3$,

$$
q\ge (r+a-1)+(e+r-2)+(d-1)r+L+v+g.
$$

This excludes $r\ge4$. For $r=3$ it gives
$q\ge13+3(d-3)+L+v$. For $r=2$ we use $\delta=0$, $n=e+k$,
$\ell=a+k$ instead, giving

$$
q\ge e+2k+a+4+g+2(d-3)+L+v
   \ge12+2(d-3)+L+v.
$$

The last inequality uses $e\ge4$ if $k=1$, and $a\ge k$ otherwise.
For $r=2$ and $e=3$ the constant is at least 13 since $k\ge2$.
It follows that in every remaining case $L\le2$, and $L\le1$ if
$e=3$. Thus $b_j<e$ for $j\ge2$: a single $b_j\ge e$ would cost
$e-1$ bits. We have $\sum_{j=2}^d b_j=d-1+L$ and $b_2\le1+L$.

Finally $\log|I|=\log|X|-n\ge q-n$. By (4)–(5), this is at least
$\ell+g+(d-1)r-\delta+v+L$, where $\ell+g\ge3$ in either rank.
In (6) the maximum of $h+\sum_{j=h}^{v-1}j$ for $1\le h<v$ is
$1+v(v-1)/2$. The resulting bounds are incompatible:

| $r$ | $d$ | $v$ | allowed $L$ | lower bound on $\log|I|$ | upper bound on $\log|I|$ |
|---|---|---|---|---|---|
| 2 | 3 | 2 | 0–2 | $9+L$ | $5+2L$ |
| 2 | 3 | 3 | 0–1 | $10+L$ | $7+2L$ |
| 2 | 3 | 4 | 0 | 11 | 10 |
| 2 | 4 | 2 | 0 | 11 | 6 |
| 3 | 3 | 2 | 0–1 | $9+L$ | $5+2L$ |
| 3 | 3 | 3 | 0 | 10 | 7 |

This exhausts the cases by the two displayed bounds on $q$. Therefore
$q\ge17$ at the minimum, proving the claim. $\square$

## Computational checks

The proof is analytic; no census is used as a hypothesis. These are
actual GAP 4.16.1 runs. Each script and its `.out` transcript are in this
directory. Run with `timeout -s KILL 555 gap -q -b -o 8g <script>` and
standard input from the null device.

* `T1_check.g` → `T1_check.out`, **T1 CHECK PASS**. The two bounds
  making up (6) were checked on every class-at-least-three $2$-group
  through order 128: counts 0, 3, 18, 139, 1366 at orders 8 through
  128. All 2,624 nonabelian groups in this range were visited. Aut was
  computed for every nonabelian input through 64 and, at 128, every
  nonabelian input with noncyclic centre of exponent at least four.
  Among these, the counts with $2$-group Aut were 1, 7, 33, 207, 380.
  On those groups the script checked the fixed-involution property and
  the central count in (4) combined with the inner group. It also
  checked (1) and the resulting stronger count when the central
  exponent did not drop, and the extra index on cases with two unequal
  central factors, both socle lines in the derived group and nontrivial
  action on the central involutions. Through 64 it computed $T$ itself
  as the centralizer of the inner group and tested the count with
  equality as well as the intersection formula.

  For this check a direct cyclic factor of order $j=2^b$ is detected
  by a central element $z$ of that order with
  $z^{j/2}\notin G'G^j$. Indeed its image then has full order in the
  abelian group $G/(G'G^j)$ of exponent dividing $j$, so projection to
  a cyclic coordinate gives a retraction after rescaling. The converse
  follows from the direct projection. Distinct orders can thus be counted
  using Krull–Remak–Schmidt, since repeated ones are impossible for
  $2$-group Aut.
* `T1_check2.g` → `T1_check2.out`, **T1 CHECK2 PASS**. This independently
  enumerates the possible central and twist partitions, with the short
  abelianization exponents truncated at $e$, using the full Hom count
  in (4). The short exponents never reach the truncation in an admissible
  small row. It finds exactly the six $(r,d,v)$ rows above; none of
  54 comparisons survives. Increasing the upper bound by a single bit
  would leave four comparisons unresolved.
* `T1_check3.g` → `T1_check3.out`, **T1 CHECK3 PASS**. Positive controls
  for the rank-two argument use the split group with abelian kernel
  $\langle y,z,m,u\rangle\simeq C_j^2\times C_2^2$ acted on by a cyclic
  generator $x$ of order $j$ sending $y\mapsto yz$, $m\mapsto mu$ and
  fixing $z,u$. Here the module is $\langle m,u\rangle$ and the
  complement is $\langle x,y,z\rangle$. The script adjoins to the inner
  group successively the two shears $m\mapsto mz^{j/2}$, $m\mapsto mu$,
  then the simultaneous shear $m\mapsto my^{j/2},\ u\mapsto uz^{j/2}$.
  The outer subgroup orders are 2, 4, 8 for each $j=4,8,16$.
  The full outer orders were 1024, 16384, 262144, and the extra-index
  estimate held in all three. These are local models, not purported
  periodic inputs.
* `T1_screen.g` → `T1_screen.out`, **SCREEN PASS**, 199 seconds wall
  time. This stand-alone script checks (6) on noncyclic inputs through
  128, tests the central bounds and independently enumerates the relaxed
  final inequalities. For every noncyclic $P$ through 128 with noncyclic
  centre of exponent $2^e\ge4$ and $2$-group Aut, it considers every
  possible twist with distinct orders below $2^e$; through 32 it also
  tests the boundary $\exp A=2^e$. It constructs the actual split
  successor whenever its order is at most 1024 **or** the central
  automorphisms fixing $Z(P)[m]$ reach exponent $2^e$ with $m<2^e$.
  Thus no candidate passing the exponent filter is omitted. Tests
  include the split ranks, outer divisibility by $|\operatorname{Hom}(C,W)|$
  with the extra factor two for $m=2$, and the strengthened action
  estimate when applicable. All 11 exponent-filter survivors fail at
  the next step: Aut is not a $2$-group or its centre loses exponent.

## Relevance

The [D1 residual branch (R2)](../g14/D1_rev.md) previously had a
per-member bound of 256 and a maximum-member bound of 512. Here even a
single twisted member below 131072 is impossible regardless of the other
orders. This is not an exclusion of all twisted cycles, nor does it bound
ordinary untwisted cycles. The estimate uses the incoming split module
twice: it forces the third generator and supplies outer automorphisms
which constrain the exponent at any nonincreasing step.
