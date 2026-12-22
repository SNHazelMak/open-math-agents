# P7 — The minimum-order edge at 1024 for periodic 2-groups

## Claim

In a nonconstant periodic sequence of finite 2-groups with
$G_{i+1}\cong\operatorname{Aut}G_i$, the minimum order cannot be $2^{10}$.
Combined with [P3](../g14/P3_gen.md), [P4, revised](../g15/P4_rev.md),
[P6](../g16/P6_gen.md) and [P5](../g16/P5_gen.md), this gives the
lower bound **$2^{11}$ at every member**. The proof is computer-assisted.
It does not bound the orders of the other members in advance.

## Proof

### 1. Necessary conditions on a selected edge

Suppose the minimum is 1024. If orders vary, choose an edge entering the
minimum from a strictly larger group. Otherwise choose its source $P$
with largest centre. Use base-two logarithms and write

$$
A=\operatorname{Aut}P,\quad |A|=2^{10},\quad Z=Z(P),\quad
I=P/Z=\operatorname{Inn}P,\quad C=Z(I),\quad W=I/I',\quad U=P/P',
$$
$$
m=\log|I|,\quad n=\log|Z|,\quad E=\exp Z,\quad u=\log|C|,
\quad v=m-u,\quad o=10-m,\quad d=d(I)=d(W).
$$

The identification of $I$ with the inner group uses conjugation; use
$[x,y]=x^{-1}y^{-1}xy$ for commutators. By [P3 §1](../g14/P3_gen.md)
the exponent of the centre is constant, and every member $G$ has
$\exp(Z(G)\cap\Phi(G))=E\le\exp(G/G')$. The elementary-centre case of
P3 forces order at least $2^{11}$ *even at the minimum*, so $E\ge4$.
The local conditions at the end of [P2, statement (C)](../g13/P2_gen.md)
hold: $|A|\le|P|$, equality implies constant orders with
$|Z(A)|\le|Z|$ and $|\operatorname{Aut}A|=|P|$, and there are neither
cyclic members nor $D_8$. Thus $P$ has class at least three, $I$ is
nonabelian, $d,v\ge2$ and $m\ge3$. Webb's centre-fixing form of
Gaschütz's theorem ([Fernández-Alcober–Thillaisundaram, Thm 3.3](https://arxiv.org/pdf/1508.00725))
gives $1\le o\le n$, hence $m\le9$. For $m\le4$ the main theorem of
[Davitt](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/on-the-automorphism-group-of-a-finite-pgroup-with-a-small-central-quotient/1DC21147C813BA83952DD42A3AFAA27A)
gives $|P|\mid |A|$ (noncyclic, order greater than four), so $n=o$.

Let $T$ be the kernel on $I$, $t=\log|T|$, and $X$ the subgroup of
$T$ fixing $Z$ pointwise. We have $T=C_A(I)$ since
$\alpha\iota_x\alpha^{-1}=\iota_{\alpha(x)}$. Hence $T\cap I=C$,
and $C\le X$. By [P2 (A)](../g13/P2_gen.md),

$$
 C\hookrightarrow X\cong\operatorname{Hom}(W,Z),\qquad
 h=\log|X|< n+u. \tag{A1}
$$

The embedding sends $b\in C$ to its commutator character on $I$,
computed with any lift to $P$ (up to inversion). Put $W_0=W$ with
its largest cyclic factor order replaced by $\max(\exp W,E)$, and
$t_0=\log|\operatorname{Hom}(W_0,Z)|$. Then

$$
 n+1\le t_0\le t\le u+o,\qquad v+t_0\le10,\qquad n\le7.
 \tag{B}
$$

Indeed the top factor contributes $n$ and another contributes at least
one. The upper bound on $t$ follows from $|IT|=2^{v+t}$. For $t_0\le t$
we use [P4 revised, Step 1b](../g15/P4_rev.md), which does not require
purity or a particular order cutoff. To recall the details, write
$P=H\times B$ with $B$ abelian and $H$ having no nontrivial abelian
direct factor, and put $S=H/H'$. We have

$$
 |T|\ge|\operatorname{Hom}(S,Z)|\,|\operatorname{Hom}(B,Z(H))|
                 \,|\operatorname{Aut}B|. \tag{D}
$$

Shifts of $H$ by a homomorphism into $Z$ fixing $B$ pointwise are
automorphisms by the purely nonabelian argument of [O2 §2](../g10/O2_gen.md)
on the $H$-component. Compose a diagonal automorphism of $B$, then a
shear $B\to Z(H)$, then such a shift. Restriction to $H$ recovers the
shift; cancelling it recovers the remaining two maps. All act trivially
on $I$. If $\exp S\ge E$, the cyclic factors of $S$ dominate those
of $W_0$ termwise because $S$ surjects onto $W$. Otherwise $\exp B=E$
by the bound on $\exp U$. Then $|\operatorname{Hom}(B,Z(H))|\ge|Z(H)|$
and $|\operatorname{Aut}B|\ge|B|/2$ by multiplying a generator of a
top factor by any element of the complement and taking any odd power
on that factor. The last two factors in (D) give at least $|Z|/2$,
enough for the increase from $W$ to $W_0$ since the original top factor
already contributes at least two maps.

Here are the analogues of (F1), (N1) and (N2), including a cyclic-centre
strengthening beyond the outer-index-two case.

* For cyclic $Z$, [P3 §1](../g14/P3_gen.md) gives $Z\le\Phi(P)$ and
  $\exp W\ge4$.
* Webb gives $t_0-h\le t-h\le o-1$: the image of $T$ on $Z$ has
  order $2^{t-h}$, and the kernel of $A$ on $Z$ contains $I$ and at
  least one more coset. In particular if $o=1$, then $T=X$, all of
  $A$ fixes $Z$, and $\exp W\ge E$ (otherwise $t_0>h$).
  Always $u\le h\le u+o$; equality $h=u$ gives $C=X$.
* If $h=u+o$, then $A=IX$, $T=X$, $Z(A)=X$. As $I,X$ commute,
  $\Phi(A)=\Phi(I)X^2$ by the square-and-commutator formula. Thus
  $Z(A)\cap\Phi(A)=(C\cap\Phi(I))X^2$. Since $\exp X^2\le E/2$,
  P3 at $A$ forces $\exp(C\cap\Phi(I))\ge E$. This is the argument
  of [P6 (a)5](../g16/P6_gen.md), without requiring $o=1$.
* Suppose $Z$ is cyclic and $t_0=u+o$. Then $A=IT$ and
  $\Phi(A)=\Phi(I)\Phi(T)$. Every element of $T$ induces the identity
  on $P/\Phi(P)$, and fixes the unique involution in $Z$. Thus all the
  shifts by maps $P/\Phi(P)\to\Omega_1Z$ are central in $A$ (conjugation
  acts on the source and target of the map). They have rank at least
  two. Since $\exp Z(A)=E=|Z|$, this contradicts $|Z(A)|\le|Z|$ if
  $n=o$. In all cases $\exp(C\cap\Phi(I))\ge E$ is necessary: choose
  $\alpha\in Z(A)\cap\Phi(A)$ of order $E$. As $Z(A)\le T$, we can
  write $\alpha=\beta\gamma$ with $\beta\in C\cap\Phi(I)$ and
  $\gamma\in\Phi(T)$. For $\sigma\in T$ the displacement
  $f_\sigma(x)=x^{-1}\sigma(x)$ is a homomorphism into $Z$.
  Reduction of the displacement modulo $Z^2$ defines a homomorphism
  from $T$ to the elementary abelian $\operatorname{Hom}(P,Z/Z^2)$
  since $T$ acts trivially on $Z/Z^2$. It kills $\gamma$. But
  $f_\alpha$ is onto $Z$ by the order-of-displacement bound of P3 §1.
  Therefore $f_\beta$ is onto $Z$ too; since $\beta\in X$ it has order
  $E$.

### 2. The large-rank obstruction at $m=9$

We prove **$m=9$ implies $d\le3$**, so that no scan of the ten million
groups of higher rank is needed. Assume $m=9$, $d\ge4$. We have
$o=1$, $T=X$, $h=u$ or $u+1$, and $\exp W\ge E$. If $Z$ were noncyclic,
$h\ge n+2(d-1)\ge9$, impossible since $h\le u+1=10-v\le8$.
Thus $Z$ is cyclic. In particular $h\ge d+1$, and $X$ has rank $d$.

Let $z$ be the central involution of $P$. For $b\in\Omega_1 C$, a lift
$y$ to $P$ has $y^2\in Z$ and $[y,x]=z^{\theta_b(xZ)}$ for a binary
character $\theta_b:I\to\mathbb F_2$. The character map is linear and
injective by (A1)'s embedding. The map $b\mapsto y^2Z^2$ into $Z/Z^2$
is well-defined and linear: cross commutators belong to
$\langle z\rangle\le Z^2$. Let $D$ be its kernel of dimension $l$,
so $l\ge d(C)-1$. For each nonzero $b\in D$ choose a lift $y$ with
$y^2=z$, possible by multiplying by a suitable central element.
There is an automorphism

$$
 \tau_b(x)=x y^{\theta_b(xZ)}. \tag{T}
$$

Indeed $x$ inverts $y$ when the character is one and centralizes it
otherwise. For bits $a,b'$ the integer $(-1)^{b'}a+b'$ is their
exclusive-or, proving multiplicativity. The map fixes the kernel of
the character pointwise and induces the identity on the quotient of
order two, so is bijective.

Here $l\ge d-2\ge2$ since $[X:C]\le2$. We claim $D\le\Phi(I)$.
Otherwise at least two distinct $b$ of $D$ are outside $\Phi(I)$:
the complement of a proper subspace has at least $2^{l-1}$ elements.
On $I/\Phi(I)$ their transformations
$x\mapsto x+b\theta_b(x)$ (bars suppressed) are nonidentity and
distinct, since their nonzero differences from identity have distinct
kernels. But the action of $A$ on $I/\Phi(I)$ factors through $A/I$
of order two. This proves the claim.

On $I$ the maps (T) now compose by addition of the central
displacements $b\theta_b$, since every $\theta_b$ kills $D$.
These displacements span dimension $l(l+1)/2$: using a basis
$b_1,\ldots,b_l$ of $D$ and the independent characters $\theta_{b_j}$,
the coefficient matrices are $ww^{\mathsf T}$ over $\mathbb F_2$,
where $w$ runs through the binary columns of length $l$. Basis vectors
and their pairwise sums span the symmetric matrices this way. If $h=u$,
then $l\ge d-1\ge3$ but $A/T$ has log-order $10-h\le5$, a contradiction.

Thus $h=u+1$, $A=IT$. Each (T) induces an inner automorphism on $I$,
so for every nonzero $b\in D$ choose $y_b\in I$ with
$[y_b,x]=b^{\theta_b(x)}$ for $x\in I$ (the values are central of
order at most two). All of $C$ and every $y_{b'}$ lie in $\ker\theta_b$:
for distinct nonzero $b,b'$ the commutator of the two conjugators lies
in $\langle b\rangle\cap\langle b'\rangle=1$, and self-commutators
are trivial. Consequently

$$
 H=\langle C,y_b:0\ne b\in D\rangle\le\bigcap_{b\in D}\ker\theta_b,
 \qquad \log|H:C|=l(l+1)/2 .
$$

The equality follows from the calculated span, since the inner action
on $I$ has kernel $C$. Hence $5\ge 9-d\ge v\ge l+l(l+1)/2\ge5$.
We have $d=4$, $l=2$, $u=4$, $h=5$, and $H$ equals the intersection
on the right, of index four. In particular $I/H\cong C_2^2$.
The Hom count implies $E=4$ and $W$ has type $(2^s,2,2,2)$ with
$s\ge2$: the sum of the four log-orders truncated at $\log E$ is five,
with the top one reaching $\log E$.

For any $k\in H$ we have $[k,I]\le D$ and

$$
 \theta_{[k,x]}(y)=\theta_{[k,y]}(x)\qquad(x,y\in I). \tag{S}
$$

Indeed for a generator $y_b$ both sides are $\theta_b(x)\theta_b(y)$;
for $C$ they vanish, and the identities extend to products by centrality.
By Section 1 take $c\in C\cap\Phi(I)$ of order four. Its commutator
character into $Z$ has order four. Choose $x\in I$ lifting a basis
generator of the long factor of $W$. Then $[\tilde c,\tilde x]$
has order four in $P$ (tildes denote lifts), since the short factors
have order two. But $c=x^{2j}d_0$ with $d_0\in I'$ since its image in
$W$ is a square, so $[d_0,x]=1$ in $I$.

Choose $p,q$ mapping to a basis of $I/H$, taking $p=x$ if $x\notin H$.
Set $a=[p,q]$. As $H$ is central modulo $D$, $I'\le\langle a,D\rangle$:
modulo $D$ the group is generated by $p,q$ and central elements, with
their commutator in $H/D$. Also
$[p^2,q]=a^2[a,p]$ shows $a^2\in D$ because $p^2,a\in H$.
If $d_0\in D$, then $[\widetilde d_0,\tilde x]$ has order at most two.
Otherwise $d_0\in aD$, so $[a,x]=1$. If $x\in H$ then
$\theta_{a^2}(x)=0$ by the description of $H$. If $x\notin H$ then
$p=x$, $a^2=[x^2,q]$, and (S) gives
$\theta_{a^2}(x)=\theta_{[x^2,x]}(q)=0$. Thus in either case
$[\tilde a,\tilde x]^2=[\tilde a^2,\tilde x]=1$ since
$[\tilde a,\tilde x]\in Z$. Multiplying by a lift from $D$ still gives
a commutator of order at most two. As $\tilde c$ differs from
$\tilde x^{2j}\widetilde d_0$ by a central element this contradicts order
four, completing the rank obstruction.

### 3. The multiplier test

Here is the marking argument of [P3 §5](../g14/P3_gen.md) and
[P5 §§1–2](../g16/P5_gen.md), spelling out the two representations
of the relation group used by the computations. Present $I=F/N$
with $F$ free on $r$ letters. The central kernel $L=N/[F,N]$ in
$F/[F,N]$ fits in the exact sequence

$$
 0\longrightarrow M\longrightarrow L\longrightarrow
 \ker(\mathbb Z^r\longrightarrow W)\longrightarrow0,
 \qquad M=(N\cap F')/[F,N].
$$

Indeed abelianization gives the last map, and the kernel is the Schur
multiplier by Hopf's formula. The lattice on the right is free, of
rank $r$, so $M$ is exactly the torsion subgroup of $L$.
For $b\in C$, the commutators of its lift with lifts of generators
belong to $M$; lifts differ by central elements. For a homomorphism
$\chi:M\to Z$ the resulting commutator characters after applying
$\chi$ give a homomorphism $C\to\operatorname{Hom}(W,Z)$ by the
central commutator identities. Call $\chi$ good if this homomorphism
is injective; equivalently it has trivial kernel on $\Omega_1C$.
Write $R$ for the number of good maps.

For a central extension with kernel $Z$ and quotient $I$, fixing these
identifications (the markings) and choosing generator lifts gives
a map $L\to Z$. Conversely any such map gives the extension by
quotienting $(F/[F,N])\times Z$ by the central graph of the negative
of the map. The kernel embeds, and the quotient by it is $I$.
This construction recovers the original extension via the chosen
lifts, since the induced map is onto and the orders agree.
The centre is precisely the specified kernel if and only if the map
on $M$ is good: an extra central element is exactly a nonidentity
element of $C$ with a central lift. In particular a good map requires
$\exp M\ge\exp C$, since the commutator characters take values in
the image of $M$.

There are $R|Z|^r$ choices of relation map. Changing the lifts acts by
adding restrictions of homomorphisms $F\to Z$, with kernel
$\operatorname{Hom}(W,Z)$. This accounts exactly for equivalence with
both markings fixed: an isomorphism preserving the markings must send
lifts to lifts differing by elements of $Z$. Thus the number of marked
classes is $2^hR$. Forgetting the markings takes orbits under the two
automorphism groups, since an abstract isomorphism preserves the full
centre. For an orbit of length $b$ corresponding to $P$, the stabilizer
consists of precisely the pairs induced by automorphisms of $P$, with
kernel $X$ on the latter group. Consequently for
$Q=|\operatorname{Aut}I|\,|\operatorname{Aut}Z|$,

$$
 |\operatorname{Aut}P|=\frac{2^hQ}{b},\qquad
 Q\le1024R<1024|\operatorname{Hom}(M,Z)|. \tag{M}
$$

The second assertion uses $|A|=1024$, $b\le 2^hR$, and the fact
that the zero map is not good since $C\ne1$.

For the exact count, let $M_D$ be generated by the lift commutators
for a basis of $D\le\Omega_1 C$ and a generating set of $I$. The
restrictions vanishing there number $|\operatorname{Hom}(M/M_D,Z)|$.
Subspace Möbius inversion gives

$$
 R=\sum_{D\le\Omega_1 C}(-1)^j2^{j(j-1)/2}
           |\operatorname{Hom}(M/M_D,Z)|,\qquad j=\dim D.
$$

Indeed the sum of these weights over all subspaces of a fixed
$k$-space is $\prod_{i=0}^{k-1}(1-2^i)$ by the finite binary
binomial theorem, hence is one for $k=0$ and zero otherwise. Apply
this to the kernel on the central involutions of each map.

### 4. Enumeration and direct factors

Use each nonabelian $I$ of order $2^m$, $3\le m\le8$, and for $m=9$
only those with $d\le3$ by Section 2. These latter groups are all
among indices 1 through 60903 by the rank intervals in SmallGroups
`small7/smlgp7.g`, `SMALL_GROUPS_512_TYPES`. For each use all abelian
types of $Z$ with $2\le n\le7$, $E\ge4$, $n\ge o$, imposing equality
$n=o$ for $m\le4$. Test (B), the embedding and (A1), and (F1) of
Section 1. Hom factors are the pairwise gcds of cyclic orders; an
embedding of abelian 2-groups requires termwise domination of the
descending invariant lists (compare the involution ranks of all
power subgroups). Apply the Webb, cyclic tie and Frattini tests of
Section 1 and then the three multiplier tests: exponent, strict raw
bound, exact bound. This produces the pairs in the table in Section 5.

One can already exclude abelian direct factors before the final
orbit calculation. If $P=H\times C_{2^a}$ with $a\ge1$, the complement
is nonabelian and has the same central quotient. The diagonal and two
shear subgroups give, as in [O2 §2 (1)](../g10/O2_gen.md),

$$
 |A|\ge|\operatorname{Aut}H|\,2^{a-1}
     |\operatorname{Hom}(H,C_{2^a})|\,|\operatorname{Hom}(C_{2^a},Z(H))|
 \ge 2^{m+1+a+2}.
$$

Here Webb gives the factor $2^{m+1}$, and the Hom factors are at
least four and two. Thus $m\le6$. Cyclic $Z$ is impossible in a
nontrivial such decomposition. In every remaining row with $m\le6$
and noncyclic $Z$ there are exactly two unequal cyclic factors of $Z$,
and $v+t_0=10$ (the $(v,t_0)$ entries in row order are
$(2,8),(2,8),(2,8),(3,7),(3,7),(4,6),(4,6),(3,7),(4,6)$).
Hence $Z(H)$ is cyclic, so $H$ is purely nonabelian. Since
$\Phi(P)=\Phi(H)\times C_{2^a}^2$, the condition
$\exp(Z\cap\Phi(P))=E$ forces $Z(H)$ to have exponent $E$ and
$2^a<E$. Therefore $\exp(H/H')\ge E$ by the exponent bound on $U$.
Now (D) gives $t\ge t_0+1$ from the first two factors alone, a
contradiction to (B). This also excludes any larger abelian direct
factor by splitting off one cyclic summand.

### 5. Exact extension orbits

For the residual pairs we use the finite model of [P5 §§1–2](../g16/P5_gen.md).
Choose cyclic basis orders $w_j$ of $W$ and lifts in $I$ as generators
(Burnside's basis theorem); use this presentation for the notation of
Section 3. Take a Schur cover $S\to I$ with central kernel $K\le S'$.
Lifting the chosen generators maps $F$ onto $S$: the image times $K$
is $S$, so the image contains $S'$ and hence $K$. The induced map
$M\to K$ is onto since $F'$ surjects onto $S'$; it is an isomorphism
by equality of orders. Set $D_0=\prod_j C_{Ew_j}$, mapping its basis
to that of $W$. In all rows $\exp K\mid E$. Send the free generators
to their lifts paired with the basis of $D_0$. The image is the fibre
product $Y=S\times_W D_0$, with kernel over $I$ given by
$K\times\prod_j C_E$ using the $w_j$-th powers of the basis elements
on the second side. Indeed $N\cap F'$ supplies $K\times1$ and $N$
maps onto the lattice with diagonal entries $w_j$ in the abelianization
of $F$. Thus the induced relation group is exactly $L/EL$: the map
kills $EL$ and the orders agree. All relation maps into $Z$ factor
through it.

The coordinates for $K$ are all homomorphisms into $Z$, and the
remaining coordinates are taken modulo $w_j Z$ (additive notation)
because of changes of lifts. Enumerate the good matrices and compute
the permutations induced by generators of $\operatorname{Aut}I$ and
$\operatorname{Aut}Z$. The former are computed by sending the paired
generators of $Y$ to lifts of the transformed generators of $I$: the
map exists since $Y$ has central kernel killed by $E$. It is invertible:
the kernel over $I$ is contained in $\Phi(Y)$ since $Y$ is generated by
$d(I)$ elements and surjects onto $I$, so the transformed lifts generate
by Burnside. The script checks invertibility as well.
Restrict to the relation group, precompose the relation map,
and reduce the coordinates. For the latter action postcompose with
the given automorphism of $Z$ and reduce. These implement the two
marking changes, with inverses giving the same orbits. The program
checks the size of the set against $2^hR$ and that the actions are
permutations.

Here $I=\mathrm{SmallGroup}(2^m,i)$, the $Z$ column lists cyclic
orders, $M_0$ counts marked classes and $N_0$ counts orbits.
The last columns are the maximum orbit length and the length required
for automorphism order 1024 by (M).

| $m$ | $i$ | $Z$ | $M_0$ | $N_0$ | max | required |
|---:|---:|:---|---:|---:|---:|---:|
| 4 | 3 | 16,4 | 576 | 52 | 64 | 512 |
| 4 | 3 | 32,2 | 288 | 42 | 32 | 64 |
| 4 | 3 | 64 | 8 | 4 | 4 | 8 |
| 5 | 2 | 16,2 | 1536 | 56 | 96 | 768 |
| 5 | 9 | 8,4 | 576 | 78 | 32 | 512 |
| 5 | 9 | 16,2 | 288 | 60 | 16 | 64 |
| 5 | 9 | 32 | 8 | 5 | 4 | 8 |
| 5 | 24 | 32 | 64 | 7 | 16 | 64 |
| 6 | 8 | 8,2 | 288 | 80 | 8 | 64 |
| 6 | 8 | 16 | 8 | 6 | 2 | 8 |
| 6 | 12 | 8,2 | 288 | 42 | 32 | 256 |
| 6 | 21 | 8,2 | 1536 | 144 | 32 | 512 |
| 6 | 38 | 8,2 | 288 | 60 | 16 | 128 |
| 6 | 67 | 16 | 128 | 23 | 32 | 128 |
| 7 | 2 | 4,2 | 768 | 94 | 32 | 256 |
| 7 | 5 | 4,2 | 3072 | 34 | 192 | 3072 |
| 7 | 8 | 4,2 | 1024 | 43 | 128 | 1024 |
| 7 | 65 | 8 | 32 | 7 | 16 | 32 |
| 7 | 75 | 8 | 16 | 12 | 2 | 16 |
| 8 | 16 | 4,2 | 2560 | 88 | 128 | 2048 |
| 8 | 94 | 4 | 32 | 10 | 4 | 32 |
| 8 | 103 | 4 | 32 | 14 | 4 | 32 |
| 8 | 192 | 4 | 64 | 12 | 16 | 64 |
| 8 | 194 | 4 | 64 | 7 | 32 | 64 |
| 8 | 332 | 4 | 16 | 10 | 4 | 16 |
| 8 | 333 | 4 | 16 | 5 | 8 | 16 |
| 8 | 396 | 4 | 16 | 12 | 2 | 16 |

There are 13,592 marked classes and 1,007 abstract types in these
27 pairs. **In every row the largest orbit is at most half the required
length**. Thus every group with one of these exact centre and quotient
types has at least 2048 automorphisms, and the bound is attained.
This contradicts the selected edge. Smaller minima are excluded through
256 by P3, and at 512 by P4 and P6 reducing to the 21 pairs excluded
by P5. This proves the claim. $\square$

## Computational checks

GAP 4.16.1, with SmallGroups, polycyclic and autpgrp, run in `g17`.
The computation uses the catalogue classification and the usual GAP
algorithms as in P4–P6. Each command used a separate timeout of 900 s:
`timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g SCRIPT.g < /dev/null`.

* `P7_check_controls.g` (`P7_check_controls.out`) checks the rank
  intervals and verifies the actual abelianization ranks at both ends
  of every interval. It constructs (T) as a group homomorphism, checks
  bijectivity and the character injection, and checks the symmetric
  span dimension when $D\le\Phi(I)$. On nonabelian groups with cyclic
  centre of order at least four at orders 16, 32, 64, 128 respectively,
  the triples (groups, nonzero transvections, groups with $D\le\Phi(I)$)
  are $(2,4,0),(5,7,3),(21,59,14),(85,227,70)$. These are controls,
  not a substitute for Section 2.
* `P7_check.g` uses the invariant utilities and `GoodCount` in
  `../g15/P4_core.g`. It computes $F/[F,N]\to I$ by the polycyclic
  package's `SchurExtensionEpimorphism` on a pcp copy of $I$
  (`gap/pcpgrp/schur.gi`), takes the torsion subgroup of the kernel
  and evaluates the lift commutators there. `GoodCount` uses Smith form
  for the quotient invariants in Section 3. For orders up to 256 the
  automorphism orders of $I$ come from column four of the verified
  `../../search/out/ag_*` census as in `../g16/P6_ver1_census.g`;
  the script checks unique complete index coverage and positivity of
  each used order. For order 512 it calls `Size(AutomorphismGroup(I))`
  directly whenever the raw multiplier bound needs it.
* The script defaults to $m=3,\ldots,7$ (`P7_check_small.out`).
  Use environment variables `P7_M`, `P7_LO`, `P7_HI` for a single
  inclusive index interval. For $m=8$ the logs `P7_check_8a.out`,
  `P7_check_8b.out`, `P7_check_8c.out` use 1–8200, 8201–20000 and
  20001–56092. For $m=9$ the logs `P7_check_9a.out` through
  `P7_check_9d.out` use 1–2044, 2045–22000, 22001–41400 and
  41401–60903. `KEEP` gives $m,i,Z,W,C,M,|\operatorname{Aut}I|,Q$,
  the raw number of multiplier maps and $R$, with abelian types
  given by cyclic orders. `AT` reports counts **before** the stated
  index, so a range can be resumed there; `DONE` includes both ends.
* `P7_check_orbits.g` reads `../g16/P5_check.g` for `P5Cover` and
  `P5Orbits`, including `../screenlib.g` controls. Set `P7_FILE=small`
  or `P7_FILE=8a` to process the two logs containing survivors.
  `P7_check_orbits_small.out` and `P7_check_orbits_8a.out` contain
  the table rows above followed by the number of hits (always zero).
  Each run checks the marking mass and $Q$ against the previous scan.
  A second run with `P7_DIRECT=1` (`P7_check_direct_small.out`,
  `P7_check_direct_8a.out`) constructs a representative of a largest
  orbit in each row by `P5Build`, checks the exact centre, quotient ID
  and order, and verifies the predicted minimum by a direct call to
  `Size(AutomorphismGroup(P))`. All 27 agree. For instance
  `PcGroupCode(22323884420291078593605869299931491779217398,1024)`
  has $I=\mathrm{SmallGroup}(16,3)$, $Z=C_{64}$, and 2048 automorphisms.

The `DONE` statistics below count nonabelian quotients, then pairs
passing through (B), embedding, (A1), (F1) and the size conditions,
then successive **eliminations** and the residual pairs.

| $m$ | nonabelian | pairs | Webb | tie | Frattini | multiplier exp | raw | exact | left |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 4 | 9 | 12 | 0 | 0 | 0 | 4 | 3 | 2 | 3 |
| 5 | 44 | 67 | 0 | 3 | 18 | 30 | 8 | 3 | 5 |
| 6 | 256 | 267 | 0 | 31 | 84 | 99 | 35 | 12 | 6 |
| 7 | 2313 | 1440 | 13 | 369 | 458 | 354 | 192 | 49 | 5 |
| 8 | 56070 | 9779 | 163 | 0 | 4458 | 2139 | 2814 | 197 | 8 |
| 9 (rank $\le3$) | 60891 | 23858 | 1193 | 0 | 12328 | 7524 | 2783 | 30 | 0 |

## Relevance

The obstruction concerns **arbitrary period and unbounded other orders**.
In particular it treats strict drops into 1024 as well as constant-order
cycles. The rank argument addresses the index-two case without iterating
over 10,494,213 order-512 quotients. This does not exclude higher
2-group minima or settle the full finite-group problem.
