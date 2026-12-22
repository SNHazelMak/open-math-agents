# O2 — A class-two and prime-centre obstruction for nilpotent towers

## Claim

Let $G_i$ be a finite periodic sequence of finite nilpotent groups, with
$G_{i+1}\cong\operatorname{Aut}(G_i)$ (indices modulo the period). If every
nontrivial Sylow $p$-subgroup $P$ at every level satisfies

$$
\operatorname{cl}(P)\le 2\qquad\text{or}\qquad |Z(P)|=p,
$$

then the sequence is constant up to isomorphism, either $1$ or the dihedral
group $D_8$ of order eight. **In fact each nonconstant Sylow orbit in any
nilpotent cycle must pass through a group of class at least three with centre
of order at least $p^2$.** The two alternatives can vary with the prime and
the level.

The key local step below sharpens the class-two order bound to a strict
inequality, with just two types of exception: $D_8$ and the modular
$2$-groups. In the latter case the next group has noncyclic centre and
class two, so the following step is strictly increasing.

## Proof

### 1. Separation of primes

The Sylow factors of a finite nilpotent group are characteristic, so taking
automorphisms takes their direct product to the direct product of their
automorphism groups. We use G. T. Helleloid,
[*A survey on automorphism groups of finite p-groups*, Theorem 5.1](https://arxiv.org/abs/math/0610294v2):
if $P$ is a finite noncyclic $p$-group and $\operatorname{Aut}(P)$ is
nilpotent, then $\operatorname{Aut}(P)$ is a $p$-group. Nilpotence holds
here since the factor is a subgroup of the next level. Also this automorphism
group is noncyclic: for nonabelian $P$ its inner group $P/Z(P)$ cannot be
cyclic; for noncyclic abelian $P$ the two shears between any two cyclic
summands in opposite directions do not commute (choose the natural
surjection from the larger to the smaller, and an injection back; the
composition on the larger is nonzero).

Thus a prime with a noncyclic Sylow subgroup anywhere has one everywhere.
If any other prime occurs, take the largest such prime $q$. Its Sylow factors
are cyclic or trivial throughout; no smaller cyclic prime-power factor can
contribute a $q$ in its automorphism group, nor can any noncyclic factor of
another prime. Thus a nontrivial cyclic $q$-factor loses a factor $q$ in
order at each step, by $\varphi(q^a)=q^{a-1}(q-1)$, and cannot recur.
This contradiction gives independent orbits of noncyclic $p$-groups.

### 2. A local class-two lemma

**Lemma.** If $P$ is a finite $p$-group of class exactly two, then
$|\operatorname{Aut}(P)|>|P|$ except for $D_8$ and

$$
M_a=\langle x,y\mid x^{2^{a+1}}=y^2=1,\quad y^{-1}xy=x^{1+2^a}\rangle,
\qquad a\ge 2.
$$

In both exceptions the orders are equal. Moreover $\operatorname{Aut}(M_a)$
has class two and noncyclic centre.

**Preliminaries.** For a finite $p$-group $H$ and $C=C_{p^t}$, both
nontrivial, we have

$$
|\operatorname{Aut}(H\times C)|\ \ge\
|\operatorname{Aut}(H)|\,\varphi(p^t)\,
|\operatorname{Hom}(H,C)|\,|\operatorname{Hom}(C,Z(H))|.
\tag{1}
$$

Indeed compose an upper shear $(h,c)\mapsto(h\,u(c),c)$, a diagonal
automorphism $(\alpha,\beta)$, then a lower shear
$(h,c)\mapsto(h,c\,v(h))$. From the image of $H$ recover $\alpha,v$,
then from the image of $C$ recover $u,\beta$. Each Hom factor has order
at least $p$, and the first at least $p^2$ for noncyclic $H$ by the
Burnside basis theorem. Thus by induction on order it suffices for the lemma
to treat groups without any nontrivial abelian direct factor: otherwise
split off $C$, apply the lemma's weak inequality to the smaller class-two
complement, and (1) gives strict growth. Also (1) gives
$|\operatorname{Aut}(P)|\ge |P|$ for every **noncyclic abelian** $P$:
for two cyclic summands the order ratio is at least $(p-1)^2$, and each
additional summand increases the ratio.

Now suppose $P$ has no nontrivial abelian direct factor. Put

$$
Z=Z(P)=\prod_{j=1}^r C_{p^{a_j}},\quad a=a_1\ge a_2\ge\cdots\ge a_r,\quad
D=P',\quad V=P/Z,\quad W=P/D,\quad A=\operatorname{Aut}(P).
$$

Let $n=p^e=\exp D=\exp V$: the equality follows from
$[g^m,h]=[g,h]^m$ in class two, with $[g,h]=g^{-1}h^{-1}gh$.
Some commutator has order $n$, since they generate the abelian group $D$.
The corresponding pair of elements of $V$ spans $C_n^2$ (pair a putative
relation with each element). Hence $W$ has at least two cyclic factors of
order at least $n$ by the structure theorem for finite abelian groups.

The kernel $T$ of $A\to\operatorname{Aut}(V)$ has size
$|\operatorname{Hom}(W,Z)|$. Indeed its maps are precisely
$g\mapsto g f(g)$ with $f:P\to Z$ a homomorphism. These endomorphisms
are all invertible: for large $k$, $f^k(P)=f^{2k}(P)$, so $f^k$ restricts
to a bijection on its image, giving $P=\ker(f^k)\times f^k(P)$ since the
image is central. Hence $f^k(P)=1$, and $g f(g)=1$ forces $g=1$.

We will specify automorphisms on lifts of a cyclic basis of $V$ and on $Z$.
It suffices to preserve the central relations, pairwise commutators and
the power of each lift at its order modulo $Z$, and to act invertibly on
$Z$ and $V$. Indeed these relations give a presentation: collection bounds
the number of words in normal form by $|Z||V|=|P|$. Invertibility follows
by checking the kernel first modulo $Z$, then on $Z$.

**Noncyclic centre.** Write $b=a_2$, $s=\sum_{j\ge 2}\min(a_j,e)$,
and $\Omega_e(Z)=\{z:z^n=1\}$. We have

$$
W^{p^a}\ \le\ Z^{p^{a-e}}D/D\ \le\ \Omega_e(Z)/D,
$$

because $P^n\le Z$ and $D\le\Omega_e(Z)$. Thus
$|\operatorname{Hom}(W,C_{p^a})|=|W/W^{p^a}|\ge |P|/p^{e+s}$.
The other cyclic factors of $Z$ contribute at least $p^{2s}$ to
$|\operatorname{Hom}(W,Z)|$ by the two large factors of $W$. Therefore

$$
|T|\ \ge\ |P|p^{s-e}. \tag{2}
$$

If $b<e$, the image of $A$ on $V$ contains at least $p^{e-b}$ determinant-one
shears on a direct summand $C_n^2$, fixing a complement. Here are the details.
Project the commutator pairing onto the first cyclic factor of $Z$;
some pair has projected commutator of order $n$ since $b<e$.
The pair splits off an orthogonal plane for this projection: subtract
appropriate multiples of the pair from any vector to kill both projected
pairings, uniquely since their mutual pairing generates the order-$n$
subgroup. On this plane taking $n$th powers and projecting to the first
factor modulo its $p^{e-b}$th powers is linear. It is well defined on
lifts and additive because the commutator correction has exponent
$\binom n2$, divisible by $p^{e-b}$, even for $p=2$.
Choose a primitive vector in its kernel and complete to a basis $xZ,yZ$:
for a row of two entries over $\mathbb Z/p^{e-b}$ one entry divides the
other, so a kernel vector can have a unit coordinate. Then
$(x^n)^{p^b}\in Z^n$ (all shorter components die). Send
$y\mapsto y x^{p^b}z$ with $z\in Z$ cancelling this $n$th power, fixing
everything else. The cross term vanishes since $n\mid p^b\binom n2$;
all commutators are preserved because the short components are killed and
the complement is orthogonal for the first. This induces a shear of order
$p^{e-b}$, as asserted.

Together with (2), or simply (2) when $b\ge e$, this gives $|A|\ge|P|$.
Suppose equality. Necessarily $s=\min(b,e)$, so $r=2$, and $W$ has exactly
two cyclic factors (a third would contribute strictly more to the second
Hom factor). Also $Z^{p^{a-e}}D=\Omega_e(Z)$ by equality in the first
Hom bound. Now $V=C_n^2$; any lifts of a basis generate $P$ by the Burnside
basis theorem, since $W/W^p\cong P/\Phi(P)$ has rank two and maps
onto $V/V^p$ of rank two. Thus $D$ is cyclic of order $n$, generated by
the mutual commutator, and $Z/D=W^n$ since $V=C_n^2$.

* If $b<e$, then $Z/D$ is cyclic. For $a=e$ the generator of $D$ is
  primitive on the first factor. For $a>e$ it must be primitive on the
  second factor, by $Z^{p^{a-e}}D=\Omega_e(Z)$ and $b<e$. In either case
  one cyclic generator of $Z$ can be eliminated. Choose basis lifts $x,y$
  with $y^nD$ generating $Z/D$, $x^n\in D$ (subtract a multiple of $y$
  from the other basis vector). Such a $y$ exists since $Z/D=W^n$.
  The group $Z$ is generated by $D$ and $y^n$, with intersection of
  order at most $p^{e-b}$: indeed $|Z/D|=p^{a+b-e}$ and $|y^n|\le p^a$.
  Set $\lambda=1+p^{e-b}$. Scaling $D$ by $\lambda$ and fixing $y^n$
  defines an automorphism of $Z$ because they agree on the intersection.
  It extends by $x\mapsto x^\lambda$, $y\mapsto y$ since $x^n\in D$.
  The determinant $\lambda\ne 1\bmod n$ gives an image outside the shears,
  contradicting equality.
* If $b\ge e$, we may write $Z=\langle z_1\rangle\times\langle z_2\rangle$
  of orders $p^a,p^b$ with $D\le\langle z_2\rangle$. Indeed if $a>b$,
  $Z^{p^{a-e}}D=\Omega_e(Z)$ forces a generator of $D$ to project to an
  element of order $n$ on the second factor. If $a=b$ interchange factors
  if necessary. In either case write this generator as $z_2^{p^{b-e}}$
  by taking a root with primitive second coordinate (the first coordinate
  is a $p^{a-e}$th power). Choose $y$ with $y^n$ primitive on the first
  factor, possible since $Z/D=W^n$, and take $z_1=y^n$.
  Complete to basis lifts $x,y$ with $x^n\in\langle z_2\rangle$ by
  multiplying $x$ by a suitable power of $y$; the correction lies in $D$.
  Sending $y\mapsto yx$, fixing $x,z_2$, and sending $z_1\mapsto(yx)^n$
  preserves the presentation: $(yx)^n$ equals $z_1$ times an element of
  $\langle z_2\rangle$, whose exponent divides $p^a$. This nonidentity
  action on $V$ contradicts equality in (2).

This proves strict growth for noncyclic centre.

**Cyclic centre.** Let $Z=\langle z\rangle$ of order $p^a$. Here
$\Omega_e(Z)=D$, so $|T|=|W|=|P|/n$. Split $V$ into mutually orthogonal
planes $C_{p^f}^2$ by repeatedly splitting off a pair with commutator of
maximum order as above: the pairing is nondegenerate by definition of
$Z$, hence so is the remaining orthogonal complement. At least one plane
has $f=e$.

On each plane of size $n^2$ choose basis lifts $x,y$ with

$$
y^n=\epsilon,\qquad
\epsilon=\begin{cases}1&p\text{ odd},\\
\text{the involution of }Z&p=2.\end{cases}
$$

Indeed on that plane the power map modulo $Z^n$ is linear for $p$ odd
or $a>e$ (the binomial correction is then in $Z^n$), and $\epsilon\in Z^n$
in these cases. Choose a primitive kernel vector as before and adjust its
lift by a central element. In the remaining case $p=2,a=e$, in exponent
coordinates the power is $u r+v s+(n/2)rs\bmod n$ for a vector $(r,s)$.
If $u,v$ are multiples of $n/2$, one of $(1,0),(0,1),(1,1)$ has value
$n/2$. Otherwise arrange that $v$ has minimal $2$-adic valuation, less
than $e-1$; set $r=1$ and solve $(v+n/2)s=n/2-u$, possible by divisibility.
In all cases the mutual commutator still generates $D$.

Now $x\mapsto xy$ fixing the other lifts and $Z$ is an automorphism since
$(xy)^n=x^n$ by the choice of $\epsilon$. It induces a shear of order
$n$, so $|A|\ge |P|$, strictly if there are two maximal planes. With only
one maximal plane and $n>2$, choose a unit $\lambda$ not $1\bmod n$
but $1\bmod p^{e-1}$ (use $2$ if $e=1$). Send $z\mapsto z^\lambda$,
$x\mapsto x^\lambda$, $y\mapsto y$. This preserves the powers and
commutator on the maximal plane. On smaller planes the commutators are
fixed, and for each lift $w$ of order $p^f$ modulo $Z$, multiply it by
the central element $(w^{p^f})^{(\lambda-1)/p^f}$ to adjust its power.
This is an automorphism with different action from every shear. Thus
equality requires $p=2,e=1$ and $V=C_2^2$.

If $a=1$ this leaves $D_8,Q_8$; the quaternion group admits an additional
action swapping the two generators with square $z$, whereas $D_8$ has
automorphism group $D_8$ (send a rotation to itself or its inverse and
a reflection to any reflection, giving $C_4\rtimes C_2$ by inversion).
For $a>1$, if both squares are in $Z^2$, adjust both lifts to involutions;
swapping them fixes $Z$ and gives a further action beyond the shear fixing
$yZ$. Otherwise choose $x^2$ generating $Z$ and $y$ an involution after
adjusting by a central element (the previous $y^2=\epsilon$ is a square).
Then $[x,y]=d=x^{2^a}$ and $P=M_a$. The square map modulo $Z^2$ is a
nonzero linear form on $V$ fixed by every automorphism, so its stabilizer
has order two and $|A|=|P|$.

For clarity, $A$ here is generated by
$s:x\mapsto xy$, $t:y\mapsto yd$, and $b_u:x\mapsto x^u$ for odd $u$
modulo $2^{a+1}$, other generator fixed in each case. These maps preserve
the relations; the $b_u,t$ give $2^{a+1}=|T|$ distinct kernel elements,
and $s$ induces the shear. All fix $d$. Put $c=b_{1+2^a}$, which is central
in $A$ since $(xy)^{1+2^a}=x^{1+2^a}y$. The $b_u,t$ commute pairwise;
$st$ and $ts$ differ by $c$, and $sb_u$ and $b_us$ differ by
$c^{(u-1)/2}$ by $(xy)^u=x^uyd^{(u-1)/2}$. Hence $A$ has class two.
Both $c$ and $b_{-1}t$ are distinct central involutions. This proves the lemma.

### 3. Prime centres and closing the orbit

Suppose $P$ has class at least three, $|Z(P)|=p$ and $A=\operatorname{Aut}(P)$
is a $p$-group. Use Müller's theorem, in the precise form restated and
proved in M. Singh and R. Garg,
[*A direct proof of Müller's result on automorphisms of finite p-groups*,
Arch. Math. 119 (2022), 563–567](https://doi.org/10.1007/s00013-022-01792-4):
for $P$ neither elementary abelian nor extraspecial,
$\ker(A\to\operatorname{Aut}(P/\Phi(P)))/\operatorname{Inn}(P)$
is a nontrivial $p$-group. Both exceptions are excluded by the class.
As $|\operatorname{Inn}(P)|=|P|/p$, we get $|A|\ge |P|$, and equality
forces **all** of $A$ to act trivially on $P/\Phi(P)$. It also acts
trivially on $Z(P)$, whose automorphism group has order prime to $p$.
Since $1\ne Z(P)\cap P'$ (take the last nonzero lower central term),
$Z(P)\le P'\le\Phi(P)$. Therefore the maps
$g\mapsto g f(g\Phi(P))$ for $f\in\operatorname{Hom}(P/\Phi(P),Z(P))$
form an elementary abelian subgroup of $Z(A)$ of rank at least two:
they fix $\Phi(P)$, compose by addition of the maps, and conjugation by
$A$ fixes each map by the two trivial actions. In particular equality
forces **noncyclic** successor centre.

In a Sylow orbit satisfying the claim, all orders are thus nondecreasing,
so all are equal by periodicity (equivalently the product of
$|\operatorname{Out}(P)|/|Z(P)|$ is one). No member can be abelian:
its predecessor would have abelian automorphism group, hence class at most
two since its inner group is abelian. A noncyclic abelian predecessor has
nonabelian automorphism group by the two shears, and both equality cases
of the lemma have nonabelian automorphism groups. Every remaining member
has cyclic centre, by the lemma or the prime-centre hypothesis. Thus the
prime-centre case of class at least three and the modular equality case
are impossible, since their successors would have noncyclic centre.
Only $D_8$ remains. This applies separately to any Sylow orbit with the
stated local restriction; if it holds throughout the tower there can be
at most the single prime $2$. This proves the claim.

## Computational checks

Run under GAP 4.16.1 with `timeout -s KILL 900` inside the Cygwin shell,
using `gap -q -b -o 8g` and each script as input file. The adjacent
`O2_check.out` and `O2_check_extra.out` are the actual transcripts. These
tests are sanity checks, not assumptions in the proof.

* `O2_check.g` checks **every** class-two group at each listed order and
  computes the successor and second order in the equality cases. Output
  below gives the local SmallGroups ID, centre invariants of the successor,
  its class and the second automorphism-group order for each equality.

```text
GAP 4.16.1
n=8 class2=2 noncyclicZ=0 equality [id,Z(A),class(A),|Aut A|]=[ [ 3, [ 2 ], 2, 8 ] ]
n=16 class2=6 noncyclicZ=4 equality [id,Z(A),class(A),|Aut A|]=[ [ 6, [ 2, 2 ], 2, 64 ] ]
n=32 class2=26 noncyclicZ=22 equality [id,Z(A),class(A),|Aut A|]=[ [ 17, [ 2, 4 ], 2, 768 ] ]
n=64 class2=117 noncyclicZ=110 equality [id,Z(A),class(A),|Aut A|]=[ [ 51, [ 2, 8 ], 2, 1536 ] ]
n=128 class2=947 noncyclicZ=938 equality [id,Z(A),class(A),|Aut A|]=[ [ 160, [ 2, 16 ], 2, 3072 ] ]
n=27 class2=2 noncyclicZ=0 equality [id,Z(A),class(A),|Aut A|]=[  ]
n=81 class2=6 noncyclicZ=4 equality [id,Z(A),class(A),|Aut A|]=[  ]
n=243 class2=28 noncyclicZ=24 equality [id,Z(A),class(A),|Aut A|]=[  ]
n=729 class2=133 noncyclicZ=126 equality [id,Z(A),class(A),|Aut A|]=[  ]
n=125 class2=2 noncyclicZ=0 equality [id,Z(A),class(A),|Aut A|]=[  ]
n=625 class2=6 noncyclicZ=4 equality [id,Z(A),class(A),|Aut A|]=[  ]
n=343 class2=2 noncyclicZ=0 equality [id,Z(A),class(A),|Aut A|]=[  ]
PASS
```

* `O2_check_extra.g` checks all noncyclic abelian and class-at-least-three
  prime-centre groups at the listed orders, testing the local conclusions
  when the automorphism group is nilpotent. It also constructs $M_a$ as a
  semidirect product independently of the catalogue for $2\le a\le 11$.

```text
GAP 4.16.1
n=4 eligible=1 nilAut=0 equality IDs=[  ]
n=8 eligible=2 nilAut=1 equality IDs=[ 2 ]
n=16 eligible=7 nilAut=4 equality IDs=[ 5, 8 ]
n=32 eligible=14 nilAut=10 equality IDs=[ 16 ]
n=64 eligible=37 nilAut=25 equality IDs=[ 50 ]
n=9 eligible=1 nilAut=0 equality IDs=[  ]
n=27 eligible=2 nilAut=0 equality IDs=[  ]
n=81 eligible=8 nilAut=0 equality IDs=[  ]
n=243 eligible=18 nilAut=0 equality IDs=[  ]
n=25 eligible=1 nilAut=0 equality IDs=[  ]
n=125 eligible=2 nilAut=0 equality IDs=[  ]
n=625 eligible=8 nilAut=0 equality IDs=[  ]
modular n=16 |Aut|=16 Z(Aut)=[ 2, 2 ]
modular n=32 |Aut|=32 Z(Aut)=[ 2, 4 ]
modular n=64 |Aut|=64 Z(Aut)=[ 2, 8 ]
modular n=128 |Aut|=128 Z(Aut)=[ 2, 16 ]
modular n=256 |Aut|=256 Z(Aut)=[ 2, 32 ]
modular n=512 |Aut|=512 Z(Aut)=[ 2, 64 ]
modular n=1024 |Aut|=1024 Z(Aut)=[ 2, 128 ]
modular n=2048 |Aut|=2048 Z(Aut)=[ 2, 256 ]
modular n=4096 |Aut|=4096 Z(Aut)=[ 2, 512 ]
modular n=8192 |Aut|=8192 Z(Aut)=[ 2, 1024 ]
PASS
```

## Relevance

Searching for a nonconstant all-nilpotent orbit is equivalent to searching
for a nonconstant single-prime orbit. One can start that search at a
class-at-least-three group with centre of order at least $p^2$, even when
some other levels have class two or centre of order $p$. This does not
exclude higher-class large-centre orbits or orbits leaving nilpotent groups.
