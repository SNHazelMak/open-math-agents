# O7 — A one-member bound for arbitrary finite periods

## Claim

**Computer-assisted theorem.** Let $G$ be finite, $|G|\le511$. If
$\operatorname{Aut}^{n}(G)\cong G$ for **any** $n\ge1$, then
$\operatorname{Aut}(G)\cong G$. In particular this covers $n=3,4$
without bounding either the orders or the centres of the other groups.

## Proof

### 1. The last step back into the small range

Suppose a nonconstant periodic tower contains $G$. By the computational
corollary of [O5, §6](../g11/O5_gen.md), $G$ is nilpotent; by the
Fitting-quotient invariance of [O1(A)](../g10/O1_rev.md), all members
are nilpotent. By [O2, §1](../g10/O2_gen.md), each prime occurring in the
tower occurs throughout, each Sylow subgroup is noncyclic, and the Sylows
of that prime form a periodic tower of $p$-groups. Here the input in O2
is [Helleloid, Theorem 5.1](https://arxiv.org/abs/math/0610294v2):
a noncyclic finite $p$-group with nilpotent automorphism group has
$p$-group automorphism group.

No noncyclic odd $p$-group of order at most 511 has $p$-group
automorphism group: for $p=3,5,7$ see the direct check below, and for
$p\ge11$ the only possible noncyclic type is $C_p^2$, with inversion
of order two. Thus the tower consists of noncyclic 2-groups.
The census check below excludes a nonconstant cycle wholly within
orders $\le256$. Going round the tower, take an edge

$$
X\longrightarrow A=\operatorname{Aut}(X),\qquad
|X|\ge512,\quad |A|\le256.
\tag{1}
$$

We need not locate this edge in relation to $G$. By the order bounds
of [O2, §2](../g10/O2_gen.md), a noncyclic abelian group or a class-two
group in this tower cannot decrease. In particular $X$ has class at
least three.

For each member $Y$ the exponent bound of
[O4r2, §2 (E)](../g13/O4r2_gen.md) gives

$$
\exp Z(\operatorname{Aut}Y)\mid
\gcd(\exp Z(Y),\exp Y^{\rm ab}).
\tag{2}
$$

To include abelian $Y$ explicitly, put $V=Y/\Phi(Y)$ and
$W=\Omega_1(Z(Y)\cap\Phi(Y))$. Here $W\ne1$: for nonabelian $Y$
use the last nontrivial lower central term, and for abelian $Y$
use the squares, since elementary abelian groups of rank at least
two admit an automorphism of order three. The central shifts from
$\operatorname{Hom}(V,W)$ are automorphisms (the corrections are
central and in $\Phi(Y)$). Commuting with every such shift forces
$\alpha\in Z(\operatorname{Aut}Y)$ to act trivially on $V,W$: the
two induced maps intertwine every matrix unit, hence are the same
nonzero scalar over $\mathbb F_2$. Commuting with all inners makes
$f(y)=y^{-1}\alpha(y)$ central, so $f$ is a homomorphism with image
in $Z(Y)\cap\Phi(Y)$ and kills $W$. If the gcd in (2) is $2^e$, then
$f(y)$ is killed by $2^e$, and each further application of $f$ reduces
the order of a nontrivial value by at least a factor two, by applying
$f$ to its involutory power. Expanding
$\alpha^u(y)=y\prod_{i=1}^u f^i(y)^{\binom ui}$ by induction, for
$u=2^e$ we have $v_2\binom ui\ge e-v_2(i)\ge e-i+1$, giving (2).
By periodicity the centre exponents are all equal. In particular

$$
\exp X^{\rm ab}\ \ge\ \exp Z(X).
\tag{3}
$$

### 2. Bounding the possible kernel and quotient

Write $Z=Z(X)$, $I=X/Z=\operatorname{Inn}(X)$, $B=X^{\rm ab}$,
$d=d(I)$, $r=d(Z)$, $2^a=\exp Z$, $J=|I:Z(I)|$, and
$h=|\operatorname{Hom}(I^{\rm ab},Z)|$. Here $d$ denotes minimum
generator number. By Gaschütz's outer automorphism theorem
(*Nichtabelsche p-Gruppen besitzen äußere p-Automorphismen*,
J. Algebra **4** (1966), 1–2), $|I|\le |A|/2\le128$.
The group $I$ is nonabelian, so $J\ge4$ and $d\ge2$.
Also $\exp Z(I)\mid 2^a$: a lift $x$ of an element of $Z(I)$
defines the homomorphism $y\mapsto[x,y]\in Z$, and its $2^a$-th
power $x^{2^a}$ therefore commutes with all $y$.

We claim

$$
|A|\ \ge\ J\max\{h,\ 2^{a+rd-1}\}.
\tag{4}
$$

In fact $C=C_A(I)$ consists of the invertible shifts $x\mapsto xf(x)$
with $f\in H=\operatorname{Hom}(B,Z)$: centralizing $I$ is precisely
acting trivially on $X/Z$. Since $C\cap I=Z(I)$, $|A|\ge J|C|$.
The $h$ shifts killing $Z$ are invertible (negate the correction).

For the other bound, put $V=X/\Phi(X)$, $E=Z\Phi(X)/\Phi(X)$ and
$b=\dim E=d(X)-d$. These equalities follow from the Burnside basis
theorem, $\Phi(X)=X^2 X'$ and $\Phi(I)=\Phi(X)Z/Z$. Each shift is an
endomorphism, invertible exactly when its induced map on $V$ is,
equivalently on $E$ since its action on $V/E$ is the identity.
In coordinates on the vector space $H/2H$, the induced shift on $E$
is the identity plus a matrix of linear forms, since the induced
correction is additive in $f$ and killed by 2. Its determinant is a
polynomial of degree at most $b$, equal to one at zero. At least the
fraction $2^{-b}$ of the inputs give value one: reduce squares of
variables to the variables themselves, choose a monomial of highest
degree $t\le b$, and fix all variables outside it arbitrarily. The
sum over the $2^t$ assignments of the remaining variables is one in
$\mathbb F_2$, because only that monomial contributes. Lifting the
inputs back to $H$ gives $|C|\ge |H|/2^b$.

There are $d+b$ cyclic factors of $B$ and $r$ of $Z$. Each pair
contributes at least 2 to $|H|$, and one contributes $2^a$ by (3)
(the contribution is the gcd of the orders). Thus
$|C|\ge 2^{a+r(d+b)-1-b}\ge2^{a+rd-1}$, proving (4).

In particular $a+2r\le7$. Thus the entire search is over nonabelian
$I$ of orders $8,16,32,64,128$, and the following lists of cyclic
factor orders of $Z$:

* $[2],[4],[8],[16],[32]$;
* $[2,2],[2,4],[4,4],[2,8],[4,8],[8,8]$;
* $[2,2,2]$.

Retain only pairs with $|I||Z|\ge512$, $\exp Z(I)\mid\exp Z$ and
the right side of (4) at most 256. This leaves **908 pairs**.

### 3. Counting central extensions with exactly the specified centre

Fix such a pair $(I,Z)$. Write $M=H_2(I,\mathbb Z)$ for the Schur
multiplier, $m=|\operatorname{Hom}(M,Z)|$ and
$q=|\operatorname{Aut}I|\,|\operatorname{Aut}Z|$. Take a Schur cover
$S\twoheadrightarrow I$, so its kernel is $M\le Z(S)\cap S'$.
Define

$$
b_*=\#\{\phi:M\to Z\text{ homomorphism}:
        Z(S/\ker\phi)=M/\ker\phi\}.
$$

Then $b_*\le m-1$ since the zero map fails ($Z(I)\ne1$). For any
group $X$ with this exact centre and quotient,

$$
q\le |\operatorname{Aut}X|\,b_*,
\quad\text{strictly if there are two nonisomorphic such groups.}
\tag{5}
$$

Here is a proof including the counting detail. Count central extensions
with fixed identifications of both end groups, modulo isomorphisms
inducing their identities. Choose a finite-rank free presentation
$I=F/R$. Lifting the free generators gives a map
$R/[F,R]\to Z$. Conversely any such map $f$ gives the extension
$(F\times Z)/\{(s,f(s)^{-1}):s\in R\}$; the graph is normal since
$f$ kills $[F,R]$. This recovers the original extension by evaluating
the chosen lifts and multiplying by the central coordinate. The only
ambiguity is changing generator lifts by elements of $Z$, i.e. adding
restrictions of maps $F^{\rm ab}\to Z$.

By the Hopf formula ([Brown–Ellis, Theorem 1, $n=1$](https://groupoids.org.uk/pdffiles/brown-ellis.pdf)),
$T=(R\cap F')/[F,R]\cong M$. The quotient of $R/[F,R]$ by $T$
is the lattice $L=\ker(F^{\rm ab}\to I^{\rm ab})$, free abelian of
the same rank as $F^{\rm ab}$. The sequence splits as abelian groups,
so every map on $T$ extends. For each fixed restriction to $T$ there
are exactly $h$ marked extension classes: divide
$|\operatorname{Hom}(L,Z)|$ by the size of the image of restriction
from $\operatorname{Hom}(F^{\rm ab},Z)$, whose kernel has order $h$
and whose domain has the same order as $\operatorname{Hom}(L,Z)$.

Identify $T$ with the actual cover kernel using lifts $F\to S$.
They map onto $S$: the image times the central kernel is $S$, so
the image contains $S'$, hence the kernel. Thus $R\cap F'$ maps
onto the kernel, giving the asserted isomorphism by equal orders.
For $xR\in Z(I)$ and $y\in F$, $[x,y]\in R\cap F'$. Its image in
any extension is determined just by the restriction $\phi$ to $T$.
Thus $xR$ has a central lift precisely when its lift in $S/\ker\phi$
is central. As every central element projects into $Z(I)$, exactly
$h b_*$ marked classes have centre equal to the specified kernel.

Changing the markings by $\operatorname{Aut}I\times\operatorname{Aut}Z$
has one orbit for each isomorphism type of middle group: the centre
is characteristic. The stabilizer consists of the pairs induced by
automorphisms of $X$. Those inducing both identities are precisely the
$h$ shifts killing $Z$ from §2. The orbit therefore has size
$qh/|\operatorname{Aut}X|$, at most $h b_*$ and strictly smaller if
another orbit exists. This proves (5).

### 4. Ruling out the final pairs

The weak test $q<256m$ leaves 37 pairs. Computing $b_*$ by the kernel
test above gives $q>256b_*$ for 35 of them. For the remaining two,
$q=6144$, $m=64$, $b_*=24$, so (1) and (5) would force just one
isomorphism type. To test this, for each admissible $\phi$ take

$$
P_\phi=(S\times Z)/\{(s,\phi(s)^{-1}):s\in M\}.
$$

The group contains $S/\ker\phi$ and $Z$, which commute and generate it.
Its centre is exactly the displayed $Z$: centrality forces the
$S/\ker\phi$ component into $M/\ker\phi$, already in $Z$. Its
central quotient is $I$. Its exponent is the lcm of the two subgroup
exponents, and its lower central terms from the second on are those
of $S/\ker\phi$. The following distinct profiles occur:

| SmallGroups ID of $I$ | $Z$ | $(\exp P_\phi,\lvert\gamma_3(P_\phi)\rvert)$ |
|---|---|---|
| $(32,2)$ | $C_2\times C_8$ | $(8,2),(8,4)$ |
| $(128,2)$ | $C_2^2$ | $(8,16),(16,16)$ |

Thus both inequalities are strict after all. This contradicts (1)
and proves the claim.

## Computational checks

All computations are exact, in GAP 4.16.1, with scripts and transcripts
beside this file. From this directory run `O7_check.g`, then
`O7_check2.g`; `O7_check3.g` is independent. Use `gap -q -b -o 8g`
with stdin closed and `timeout -s KILL 900` inside the GAP bash shell.
The stdout files are named after the scripts with `.out` in place of
`.g`. `O7_check.g` also checkpoints `O7_check_pairs.out`; move that file
aside to force fresh calculations, or leave it in place to resume.

| Order of $I$ | IDs | Nonabelian | Pairs after §2 | $q<256m$ |
|---:|---:|---:|---:|---:|
| 8 | 5 | 2 | 2 | 0 |
| 16 | 14 | 9 | 9 | 1 |
| 32 | 51 | 44 | 30 | 7 |
| 64 | 267 | 256 | 144 | 14 |
| 128 | 2328 | 2313 | 723 | 15 |

* `O7_check.g` enumerates all these IDs and the 12 kernel types,
  computing the multiplier by `AbelianInvariantsMultiplier` and
  automorphism orders by `Size(AutomorphismGroup(...))`. The checkpoint
  columns are order, ID, kernel factors, $|Z(I)|$, $h$, the maximum
  in (4), $|\operatorname{Aut}I|$, $m$, $q$.
* `O7_check2.g` uses GAP's `SchuMu(I,2)` (the entire group is its
  Sylow 2-subgroup), checking the quotient ID, centrality, stem condition
  and multiplier invariants. For each $K\le M$ it counts injections of
  $M/K$ into $Z$. For cyclic generators in descending order, the $j$-th
  of order $x$ has $|Z[x]|-2^{j-1}|Z[x/2]|$ choices: its involutory
  power must avoid the span of the preceding ones, all in the image
  of $Z[x]\to Z[2]$ by powering to $x/2$. Here $Z[t]$ means the
  elements killed by $t$. Injectivity on involutions suffices since
  every nontrivial kernel has an involution. The script checks that
  the counts sum to $m$, and adds only the admissible counts to $b_*$.
  Output: order, ID, kernel factors, $q,m,b_*$, equality flag,
  admissible quotient types with multiplicities, and profiles.
* `O7_check3.g` reuses the raw `../../search/out/ag_*.txt` order data
  underlying [O4r2](../g13/O4r2_gen.md) and checks every expected index
  against `NrSmallGroups` at orders $4,8,\ldots,256$ (powers of two;
  58,759 IDs). It checks the one cyclic skip per order. No noncyclic
  source decreases. Of the 17 equalities, recomputing both steps gives
  15 strict second increases, one fixed group $(8,3)$, and $(8,2)$
  mapping to that fixed group. An internal cycle can only use equality
  edges. Separately it scans all 103 IDs at orders
  $9,27,81,243,25,125,49,343$, recomputing each noncyclic automorphism
  order; no odd candidate survives.
* **Mechanical screen.** `O7_screen.g` is self-contained. It generates
  the kernel types by the rank/exponent inequality, re-enumerates every
  quotient and all 908 pairs, and independently computes the refined
  test by constructing **all 824 pushouts** for the 37 pairs from the
  individual maps on independent generators of $M$, not by counting
  kernels. It tests their actual centre orders and distinguishes the two
  equality profiles using the actual groups. It also scans 442 IDs at
  binary orders 4 through 64 and the listed odd prime powers, checking
  the local determinant and weak multiplier bounds against actual
  automorphism orders in binary class at least three, and (2) on
  binary noncyclic inputs with 2-group automorphism order at most
  65,536. It does not read or reconstruct the 128/256 source census;
  that separate check is in `O7_check3.g`. Run with `timeout -s KILL
  570` as above; the run finished in under four minutes with the single
  line `SCREEN PASS` in `O7_screen.out`.

## Relevance

The new obstruction concerns the **incoming** edge, not iterating an
unmanageably large outgoing one. A 2-group $X$ with $|X|\ge512$ and
$\exp X^{\rm ab}\ge\exp Z(X)$ cannot have $|\operatorname{Aut}X|\le256$
when noncyclic, by §§1–4. Consequently on a nonconstant finite periodic
tower **every** member has order at least 512. This leaves the problem
open when all members are larger than 511.
