# Lp5b — A derived-closure potential and the normal-maximum case

## Claim

**There is no finite $p$-group on a nonconstant periodic automorphism
orbit, for any prime $p$.** More precisely, if $P$ is a finite $p$-group,
$n\ge1$ and $\operatorname{Aut}^n P\cong P$, then
$\operatorname{Aut}P\cong P$. The intermediate groups need not be
assumed to be $p$-groups.

The second potential is as follows. Write $a(P)$ for the largest dimension
of an elementary abelian subgroup, call subgroups attaining this dimension
*maxima*, and put

$$
 q(P)=\min_{M\text{ a maximum in }P}
       \log_p |(\langle M^P\rangle)'|.
$$

If $P$ and $A=\operatorname{Aut}P$ are finite $p$-groups with $a(A)=a(P)$,
then

$$
 q(A)\le\max(0,q(P)-1). \tag{1}
$$

Thus $f=-q$ is nondecreasing on the equality locus, strictly so unless
there is a **normal** maximum. The rest of the proof excludes a nonconstant
cycle on the zero locus. In particular the strictness of (1) alone is
not being asserted on every nonfixed edge.

## Proof

Write $k=\mathbf F_p$, $S=Z(P)[p]$, $r=\dim S$, $a=a(P)$, and $I_X$
for the inner image of $X\le P$. All module dimensions are over $k$.
Every maximum contains $S$, since adjoining $S$ preserves elementary
abelianness. In particular $\dim I_M=a-r$. We use left modules and
left conjugation $c_x(g)=xgx^{-1}$. We write $\Phi$ for the Frattini
subgroup and $d(B)=\dim B/\Phi(B)$ for a finite $p$-group $B$.

First, a cycle containing a $p$-group consists of nilpotent groups:
nilpotence propagates backwards since $G/Z(G)$ embeds in
$\operatorname{Aut}G$ and a central extension of a nilpotent group
is nilpotent. There is no cyclic member on a nonconstant cycle:
if $\operatorname{Aut}G$ is cyclic then $G/Z(G)$ is cyclic and $G$
abelian. A noncyclic finite abelian group has a Sylow subgroup with
two nontrivial cyclic factors, and shears in opposite directions
between them do not commute (use a surjection one way and an
injection back). So cyclicity propagates backwards and the order
would decrease at every nontrivial member.

For a noncyclic $p$-group $P$ with $A$ nilpotent we have $A$ a
$p$-group. Here are details, also compare
[Skeleton, `autPrimary`](../../lean/Skeleton.lean). If $P$ is abelian
and $p$ odd, inversion on just one of two cyclic factors is an
involution not commuting with a nontrivial shear between them, which
has $p$-power order. This is impossible in a nilpotent group. For
elementary abelian $P$ at $2$, $\mathrm{GL}_2(k)$ embeds in $A$,
also impossible. Otherwise $S\cap\Phi(P)\ne1$ because $\Phi(P)$
is nontrivial and normal. Any element $\alpha$ of prime order
$q\ne p$ in $A$ would commute with $I_P$ and with all elementary
shifts from $P/\Phi(P)$ into $S\cap\Phi(P)$. Commutation with the
shifts makes its two induced linear maps the same scalar (apply
to matrix units). At $2$ this is $1$; for nonabelian $P$ it is
also $1$, since commuting with $I_P$ fixes the nonzero quotient
$P/Z(P)\Phi(P)$ pointwise (it is nonzero by the Burnside basis
theorem). An automorphism of prime order $q\ne p$ acting trivially
on $P/\Phi(P)$ fixes some tuple of lifts of a fixed basis, by counting
orbits on the $|\Phi(P)|^{d(P)}$ tuples, and hence is the identity.
This proves the assertion by Cauchy's theorem. Thus all successors
on our purported nonconstant cycle are $p$-groups for this same $p$.

### 1. Rank tools and a splitting consequence

Here are the exact inputs from [L2p4, §§1–5](../g23/L2p4_gen.md)
([verification](../g23/L2p4_ver1.md)). For nonabelian $P$,
$a(A)\ge a(P)$, strictly if $P$ has a nontrivial abelian direct factor.
On a nonconstant periodic orbit of $p$-groups all members are nonabelian
of class at least three, have no abelian direct factor, and the ranks are
constant. In particular $S\le\Phi(P)$ on every nonabelian equality
edge: a central element of order $p$ outside $\Phi(P)$ splits off
using a maximal subgroup missing it.

Recall also why, on such an edge,

$$
 a\ge d(P)r,\qquad
 \dim M\Phi(P)/\Phi(P)\le1\quad\text{for every maximum }M. \tag{2}
$$

The elementary shifts $\operatorname{Hom}(P/\Phi(P),S)$, acting by
$g\mapsto f(g)g$, centralize $I_P$ and have rank $d(P)r$. Those in
$I_M$ must vanish on $M$; if its projection has dimension $t$, the
intersection has dimension at most $(d(P)-t)r$. Their product with
$I_M$ has rank at least $a-r+tr$, proving (2). In particular $a>r$.

We recall the obstruction calculation from L2p4 precisely, including
the extra consequence we will need. For a finite $p$-group $V$, a
$kV$-module $L$ with fixed space $S$, and a scalar normalized
2-cocycle $\beta$, set

$$
 h=\dim H^1(V,L),\qquad j=\dim H^2(V,L),\qquad
 U_\beta:S\longrightarrow H^2(V,L),\quad s\mapsto[\beta s].
$$

L2p4 §§1–2,4 give $\operatorname{rank}U_\beta\le h$ and, on equality,
$j=h$. In these statements $H^i$ is ordinary group cohomology. To see
the identification of $j$ and of the kernel, take the function module
$R=k^V$ with $(x u)(t)=u(tx)$ and the exact-at-the-middle sequence

$$
 0\longrightarrow L\longrightarrow R^r
 \xrightarrow{D_0}R^h\xrightarrow{B_0}R^j
$$

of L2p4 §1 (we rename its $D,B$). Each successive cokernel embeds in
the next function module with all the constants in its image. The
function module has zero higher cohomology (coinduced from the trivial
subgroup; the explicit degree-one and degree-two contractions are in
L2p4 §§1–2). The long exact sequences thus identify $j$ with
$\dim H^1(V,R^r/L)=\dim H^2(V,L)$. The matrix in L2p4 §1 has kernel
precisely the $s$ for which $\beta s$ is a coboundary.

**Splitting lemma.** If $\operatorname{rank}U_\beta=h$ and $H\le V$
is cyclic of order $p$ with $[\beta]|_H=0$, then $L$ is **free on
restriction to $H$**.

Here are details of the extension of the matrix argument. If $h=0$,
$L=R^r$ and the conclusion is immediate. Otherwise $j=h$. Use the
twisted opposite group ring $\mathcal T$ of L2p4 §§2,4: coefficients
in $\mathcal O=\mathbf Z[\zeta]_{(\pi)}$, $\zeta$ a primitive $p$th
root of unity, $\pi=\zeta-1$, and $[b][a]=\zeta^{\beta(a,b)}[ab]$.
This includes $p=2$ with $\pi=-2$. Modulo $\pi$ this is $k[V]^{op}$.
The reduction identifies its right regular module with $R$ via
$[a]\mapsto\delta_{a^{-1}}$: left multiplication by $[b]$ evaluates
functions at $bt$, and right multiplication by $[x]$ gives the stated
$x$-action.

For clarity, lift the coefficient matrices $B_0,D_0$ to
$\widetilde B,\widetilde D$ over $\mathcal T$. Their product is
$\pi C$ since $B_0D_0=0$. The augmentation modulo $\pi$ of $C$ is
the obstruction matrix: the untwisted coefficient sums multiply to
zero modulo $\pi^2$ because both maps kill constants, and
$\zeta^i\equiv1+i\pi\bmod\pi^2$ gives the formula in L2p4 §1.
Choose $h$ columns giving an invertible augmented minor $C_1$; the
minor is invertible over $\mathcal T$ by L2p4 §2 (invert modulo the
nilpotent augmentation ideal, then use the determinant of the
underlying finite free $\mathcal O$-linear map). With $D_1$ the same
columns of $\widetilde D$ multiplied on the right by $C_1^{-1}$,

$$
 \widetilde B D_1=D_1\widetilde B=\pi I_h.
$$

The reverse product follows after scalar extension to the fraction
field and then by torsion-freeness. Consequently
$\operatorname{im}\bar D_1=\ker B_0$: if $\widetilde B u=\pi v$,
then $u=D_1 v$ by cancellation. After a change of columns $D_0$ has
first block $\bar D_1$; its other columns lie in $\ker B_0$ and can
therefore be cleared. Thus $L\cong\ker\bar D_1\oplus R^{r-h}$.

Over $H$ the twist is removed by rescaling $[x]$ by powers of $\zeta$,
since $\beta|_H$ is a coboundary. This change is the identity modulo
$\pi$. By coset representatives $\mathcal T$ is free as a right
$\mathcal O[H]$-module for this embedding. Regard the two square maps
above as matrices on these free modules. The ring $\mathcal O[H]$ is
local, with units exactly the elements with nonzero augmentation mod
$\pi$ (same lifting argument). If either matrix has a unit entry,
independent basis changes in source and target isolate a $1$ block
with off-diagonal blocks zero; the two product equations isolate the
matching $\pi$ block in the other matrix. Repeat on the complement.
A nonempty remainder with neither matrix having a unit is impossible:
ordinary augmentation would give two matrices divisible by $\pi$ with
product $\pi I$. Thus after reduction the kernel of $\bar D_1$ is
free over $kH$, as asserted.

### 2. A normal subgroup containing a maximum

Assume $P$ nonabelian and $a(A)=a$. Let $N\lhd P$ contain a maximum
$M$, put $L=Z(N)[p]$, $\ell=\dim L$, $V=P/N$ and

$$
 K=[P,N]N^p L,\qquad U=N/K,\qquad m=\dim U.
$$

Here $L\le M$ by maximality, $N$ centralizes $L$, and $L^V=S$.
If $N>L$ then $m>0$: a nonzero $P$-fixed character of $N/L$ exists
by the fixed-point property on nonzero modules of a $p$-group. We use
this also in the form: a $P$-normal subgroup of $N$ containing $L$ and
surjecting onto $U$ must equal $N$ (apply the same argument to the
remaining quotient).

Let $\mathcal D$ consist of shifts $g\mapsto c(g)g$, where $c:P\to L$
is a cocycle with restriction to $N$ in $\operatorname{Hom}(U,S)$.
It vanishes on $L$, so the shifts compose by addition and form an
elementary abelian group. It centralizes $I_N$ since the shifts move
elements of $N$ only by central elements. It is normal in $A$ whenever
$N$ is characteristic. For a character $\lambda\in U^*$ let
$\mathcal D_\lambda$ impose restriction $\lambda s$ for some $s\in S$.
For nonzero $\lambda$, writing $\beta_\lambda$ for the scalar factor
set from a section of $P\to V$ followed by $\lambda$, we get

$$
 \dim\mathcal D_\lambda=\ell-r+h+r-
       \operatorname{rank}U_{\beta_\lambda}\ \ge\ell. \tag{3}
$$

Indeed for representatives $t_v$ and $c(nt_v)=\lambda(n)s+f(v)$ the
cocycle law becomes $f(v)+v f(w)-f(vw)=\beta_\lambda(v,w)s$.
The kernel of restriction has dimension $\dim Z^1(V,L)=\ell-r+h$.
For arbitrary restrictions $U\to S$ the obstruction is the linear
sum of these classes in $H^2(V,L)$, using a basis of $U^*$.

Suppose the projection $\bar M\le U$ is nonzero. Take $\lambda$
nonzero there. Then $I_M\cap\mathcal D_\lambda=I_L$: such an inner
automorphism fixes $M$ pointwise, forcing $s=0$, hence its inducing
element centralizes $N$ and belongs to $L$. Conversely elements of
$L$ give principal shifts. Thus $I_M\mathcal D_\lambda$ has rank
at least $a$, and equality forces $\operatorname{rank}U_{\beta_\lambda}=h$,
so $j=h$. Now $\dim\mathcal D\ge\ell-r+h+mr-j=\ell+(m-1)r$.
The restrictions of $I_M\cap\mathcal D$ vanish on $\bar M$ and have
kernel $I_L$. Counting in $I_M\mathcal D$ gives

$$
 a\ \ge\ (a-r)+\ell+(m-1)r-
       \big(\ell-r+(m-\dim\bar M)r\big).
$$

Consequently $\dim\bar M=1$, and all the bounds are equalities. In
particular we have the following **realization rule**:

> Every linear map $U\to S$ vanishing on $\bar M$ is realized on $N$
> by conjugation displacement of some $x\in M$ with $[x,P]\le L$.
> Such realizers are unique modulo $L$.

This argument does not require $N$ to be generated by conjugates of
the particular $M$.

For comparison we will also use the **normal-maximum construction**
of L2p4 §§2–4, (4)–(6). If $M\lhd P$ is itself a maximum, choose a
nonzero $P$-invariant character $\lambda:M\to k$ killing $S$, and
put $L_0=\ker\lambda$. Then the shifts with cocycles in $L_0$
restricting to $\lambda s$ on $M$ form a maximum $D$ in $A$ containing
$I_M$. Indeed the dimension in (3) is now
$a-1+h_0-\operatorname{rank}U_\beta$, where
$h_0=\dim H^1(P/M,L_0)$; L2p4 (4) gives rank at most $h_0-1$
because the factor set lifts to the $M$-valued factor set and
$M^{P/M}=S\le L_0$. In particular **if $\lambda$ extends to $P$
then $h_0=1$**, by taking the section in its kernel. When $M$ is
characteristic choose $\lambda$ fixed by the $p$-group $A$ on
$(M/S)^*$, making $D$ normal in $A$.

### 3. Proof of the second monotonicity (1)

Choose a subgroup $N$ minimal by inclusion among characteristic
subgroups containing some maximum of cost $q(P)$, where cost means
the logarithm in the definition of $q$. Then $N$ is generated by all
such maxima contained in it, by characteristicity of their join.
If $N$ is abelian it is elementary abelian and equals a characteristic
maximum, so the normal-maximum construction gives $q(A)=0$.
Otherwise use §2. Each of these minimizing maxima has nonzero
projection to $U$, since $K$ is proper characteristic. Their lines
span $U$.

If $m=1$, any one such $M$ normally generates $N$, by the normal
generation observation in §2. The normal subgroup $I_N\mathcal D$
of $A$ contains a maximum $I_M\mathcal D$ and has derived subgroup
$I_{N'}$ because $\mathcal D$ is abelian and centralizes $I_N$.
As $N'\ne1$ is normal in the $p$-group $P$, it meets $Z(P)$
nontrivially. Thus $q(A)\le\log_p|I_{N'}|\le q(P)-1$.

Suppose $m\ge2$. Fix one minimizing maximum $B\le N$. Realizers
from $B$ of maps killing $\bar B$ form, modulo $L$, a space of
dimension $(m-1)r$. Its projection to $\bar B$ is injective. Indeed,
if a nonzero map has realizer $y\in B\cap K$, choose another minimizing
maximum $M\le N$ on which the map is nonzero. Then $y$ centralizes
$K$ but not $M$. Hence

$$
 M_0=(M\cap K)\langle y\rangle
$$

is elementary abelian of dimension $a$ inside $K$. Its cost is at most
that of $M$: its normal closure lies in
$\langle(M\cap K)^P\rangle L\langle y\rangle$, since $[y,P]\le L$.
The last two factors centralize the first and each other, so the
derived subgroup lies in $(\langle M^P\rangle)'$. This contradicts
minimality of $N$. Injectivity gives $(m-1)r\le1$, so $m=2$, $r=1$.
Choose two independent lines and nonzero realizers $x,y$ from
their respective maxima. They project onto the two lines,
$[x,y]\ne1$ lies in $S$, and $[x,P],[y,P]\le L$. Therefore
$N=L\langle x,y\rangle$ by normal generation. It follows that
$Z(N)=L$, $N/L\cong C_p^2$, and each chosen maximum has size
$p|L|$ (it contains $L$ and cannot contain both directions).
Here $I_N$ itself is a normal elementary abelian maximum in $A$,
of order $|N|/p=p|L|$. This proves (1).

For completeness if $P$ is abelian and $a>1$, then $d(P)=r=a$.
The image of $S$ modulo $\Phi(P)$ has dimension $s\le1$: otherwise
two direct $C_p$ factors give an automorphism of order prime to $p$
by $\mathrm{GL}_2(k)$. All shifts $P/\Phi(P)\to S$ killing $S$
form a normal elementary subgroup of $A$ of rank $(a-s)a$; equality
of ranks forces this to be $a$. If $a\le1$, a maximum in the
$p$-group $A$ can be taken in its centre. Thus (1) holds also here.

On the purported nonconstant cycle we now have $q=0$ throughout.
This means there exists a normal maximum at every level: an abelian
normal closure of a maximum is elementary since generated by elements
of order $p$, so equals that maximum.

### 4. Centralizers of normal maxima

Continue on a nonabelian equality edge, with a normal maximum $M$.
Write

$$
 C=C_P(M),\quad W=P/M,\quad
 D_M=Z^1(W,M)\ \le A
$$

where the last group is realized as shifts, fixing $M$ pointwise
and inducing the identity on $W$; conversely these two conditions
characterize it by the displacement cocycle. In particular it contains
$I_M$, and is normal in $A$ if $M$ is characteristic.

**If $C>M$**, choose $T\le Z(W)\cap(C/M)$ of order $p$ (a nontrivial
normal subgroup of a $p$-group meets the centre). Let $N$ be its
preimage and $V=W/T$. Then $N$ is abelian since $M$ is central in it
with cyclic quotient, and $N[p]=M$ by maximality. In §2, $L=M$,
$U=T$, and $\mathcal D_\lambda=D_M$ for any nonzero character of
$T$: a cocycle on $W$ takes $T$ into $S$ by centrality and trivial
action of $T$. By (3) and equality of ranks,

$$
 \dim D_M=a,\qquad
 \operatorname{rank} U_\beta=h=j,\qquad
 \dim H^1(W,M)=r, \tag{4}
$$

where $h,j$ refer to $(V,M)$ and $\beta$ represents the central
extension $T\to W\to V$. Thus for **every** order-$p$ subgroup
$H\le W$ different from $T$, $M$ is free over $kH$: its image in
$V$ splits the extension, so apply the splitting lemma. In particular
$C/M$ contains no such subgroup, since it acts trivially.

We claim $M$ is the unique normal maximum if **either** $r\ge2$
**or** $C>M$. Suppose $B$ is a distinct normal maximum. Apply §2
to $N_0=MB$, with $L=Z(N_0)[p]=M\cap B$ (an element of $L$ belongs
to both maxima, and conversely). Then $N_0/L$ is the direct product
of $M/L$ and $B/L$, since $[M,B]\le M\cap B$. Both summands have
nonzero coinvariants under $P$, so $\bar M,\bar B$ are independent
lines in $U$. The realization rule in $B$ gives, for every $s\in S$,
an element $y_s\in B$ with displacement on $M$ equal to a fixed
nonzero functional on $\bar M$ times $s$. The subgroup generated
by these elements for basis vectors of $S$ commutes with $M\cap K$
and has dimension $r$ modulo $M$ (use those displacements).
Thus $a-1+r\le a$, forcing $r=1$.

If $C>M$, take a nonzero such $s$, and $y=y_s$. Then $yM$ generates
an order-$p$ subgroup $H\ne T$ because $y$ does not centralize $M$.
Freeness implies that the kernel of the cyclic norm on $M$ equals
$(y-1)M$ (on $kH$ this is the augmentation ideal). Thus for every
$d\in D_M$, $d(yM)\in(y-1)M\le S$. Hence $c_y$ centralizes $D_M$,
and as $y^p=1$ it belongs to the maximum $D_M$. But this fixes $M$
pointwise, a contradiction. This proves uniqueness, and hence
characteristicity, in both cases.

**If $r\ge2$ and $C=M$**, take the normal maximum $D$ in $A$ from
the normal-maximum construction of §2. Then

$$
 I_P\cap D=I_M. \tag{5}
$$

Otherwise $c_x\in D$ for some $x\notin M$. With $L_0$ as in that
construction, $[x,P]\le L_0$, $x^p\in S$, and $[x,M]$ is a
nonzero line in $S$ with kernel $L_0$ on $M$. For $N=M\langle x\rangle$
we have $Z(N)[p]=L_0$ by maximality and this kernel description.
Also $[P,M]\le L_0$ by invariance of $\lambda$, so $K=L_0$ in §2,
and $U$ has dimension two. The realization rule for $M$ now forces
$[M,x]=S$, contradicting $r\ge2$.

### 5. The large-centralizer alternative cannot persist

We show that on a nonconstant cycle it is impossible that **at every
level a normal maximum $M$ has $C>M$**. By §4 such a maximum is
unique and characteristic. Hence at the next level the unique
normal maximum is $D_M$. Use $W,T$ from §4. The map

$$
 W\longrightarrow W_*:=A/D_M,\qquad xM\longmapsto c_xD_M
$$

has kernel $J=Z(W)\cap(C/M)$ by the two defining conditions of $D_M$.

Suppose $H=\langle w\rangle\le W$ has order $p$ and $H\ne T$. It acts
freely in the module sense on $M$, so $w\notin C/M$. There is a
lift $x\in P$ of $w$ of order $p$: the $p$th power of any lift lies
in $M^H$, the image of the norm by freeness, and multiplying the
lift by a suitable element of $M$ cancels it. Thus $c_x$ has order $p$
and its image generates an order-$p$ subgroup $H_*$ in $W_*$. It
cannot centralize $D_M$, since then maximality would put it in $D_M$.
Consequently $H_*$ is not the central order-$p$ subgroup $T_*$ of §4
at the next level; $D_M$ must be free over $kH_*$.

But evaluation $d\mapsto d(w)$ on $D_M$ has image $(w-1)M$: the
norm bounds the image above and principal cocycles give the reverse
inclusion. This image has dimension $a-a/p$ and contains $S$
(the fixed space on a free cyclic module is in the augmentation
ideal). The fixed points of $c_x$ on $D_M$ are precisely those with
$d(w)\in S$, by conjugating $c_x$ by a shift. Their dimension is
$a/p+r$, whereas a free module would give $a/p$. This contradiction
shows that **$T$ is the unique subgroup of order $p$ in $W$** at
every level.

In particular $W/J$, which embeds in $W_*$, has at most one subgroup
of order $p$. This forces $W$ cyclic. Indeed otherwise take a
noncyclic subgroup $B\le W$ minimal by inclusion. It is nonabelian,
since a noncyclic abelian $p$-group contains $C_p^2$. Its distinct
maximal subgroups are cyclic, so $\Phi(B)$ is central (it lies in
each, and two generate $B$). Hence $B$ has class two and its
commutators have order dividing $p$ since $b^p\in\Phi(B)$. Thus
$B'\le T\le J$. The abelian group $B/(B\cap J)$ cannot be cyclic
because $B\cap J$ is central and $B$ nonabelian. This is impossible
inside $W/J$.

Write $W=\langle xM\rangle$ of order $p^k$. The conjugation action
of $x$ on $M$ is nontrivial by nonabelianness and has order dividing
$p^{k-1}$ since $T$ centralizes $M$; thus $k\ge2$. Fixing $M$
pointwise and replacing $x$ by $x^{1+p^{k-1}}$ defines an automorphism:
it respects the action and the relation $x^{p^k}\in M$ (of order
dividing $p$), which suffice by the normal forms $m x^i$, and the
images generate. The group $W_*$ embeds in
$\operatorname{Aut}W\times\operatorname{Aut}M$ by definition of
$D_M$. The displayed automorphism has image of order $p$ supported
on the first factor, whereas $c_x$ has nontrivial $p$-power order
supported on the second. This contradicts uniqueness of the subgroup
of order $p$ in $W_*$. The large-centralizer alternative is excluded.

If all centres were nonelementary we would always have $C>M$, since
$Z(P)\le C$. Thus some centre is elementary abelian, and **all are**,
by [P1, §1](../g12/P1_gen.md) (an element of $Z(A)$ fixes
$P/\Phi(P)$ and $Z(P)$ pointwise on an elementary-centre level, so
its central displacement has exponent dividing $p$).

### 6. Orders cannot drop on this remaining locus

Now $S=Z(P)$ throughout. When $r=1$, $|A|\ge |P|$ by the existence
of an outer $p$-automorphism of a nonabelian finite $p$-group
(Gaschütz; equivalently use the class-at-least-three case of
Müller's theorem cited in [P1, §1](../g12/P1_gen.md)).
Suppose $r\ge2$. There is a unique normal maximum $M$. If $C=M$,
(5) gives $|I_P D|=|P|$. In fact $|A|>|P|$: otherwise $A=I_PD$
so $D$ maps onto the elementary abelian quotient $A/I_P$ of rank
$r$, contradicting (2) at $A$.

Suppose $C>M$. Set $D=D_M$. In §5 the kernel $J$ now equals $T$:
for a lift $x$ of any member of $J$, $[x,P]\le M$ and $x$ centralizes
$M$, so $x^p\in Z(P)=S\le M$. The only order-$p$ subgroup of
$C/M$ is $T$ by §4. With $N$ the preimage of $T$ and $V=W/T$,

$$
 I_P\cap D=I_N=N/S,\qquad |I_PD|=|P|/p. \tag{6}
$$

We record that $d(V)\ge2$. First $W$ cannot be cyclic: a lift of
the generator of $T$ centralizes $M$ and, chosen as a power of a
lift of a generator of $W$, is then central in $P$, impossible.
If $V$ were cyclic, $T$ would therefore be outside $\Phi(W)$
by the Burnside basis theorem. A maximal subgroup missing $T$ would
split the central extension and give $\beta=0$ in (4), so $h=0$.
But $I_N$ consists of cocycles in $D$ vanishing on $T$ since $N$ is
abelian; thus $I_N\le Z^1(V,M)$, and $I_N/I_M$ has order $p$,
where $I_M$ is precisely the principal cocycles. Hence $h\ge1$.

If $|A|<|P|$, (6) forces $A=I_PD$. Then $D$ maps onto $A/I_P$
of rank $r-1$; (2) implies $r=2$. Put $L_1=I_N$, a hyperplane
of $D$, and $F=I_M=M/S$. The character on $D$ with kernel $L_1$
extends to $A$ via $A/I_P$ and kills $Z(A)[p]$ since the latter
lies in $\Phi(A)$. By the normal-maximum construction in §2
at $A$,

$$
 \dim H^1(V,L_1)=1,\qquad V\cong A/D.
$$

Here the isomorphism is induced by inner automorphisms, so the
module structures on $F,L_1$ are the natural ones from $P$.
Also $L_1/F=T$ is trivial as a $V$-module.

For transparency the following cohomology count is given in detail.
Put $b=\dim F^V$, $d=d(V)$ and $e=\dim H^2(V,k)$. We have $e\ge d$:
the long exact sequence for trivial coefficients
$0\to k\to\mathbf Q/\mathbf Z\xrightarrow{p}\mathbf Q/\mathbf Z\to0$
embeds $\operatorname{Hom}(V,\mathbf Q/\mathbf Z)/p$ in $H^2(V,k)$,
and the former has dimension $d$ by finite abelian decomposition.
All long exact sequences used here follow by applying ordinary
inhomogeneous group cochains (functions on $V^i$), which are exact
on coefficient sequences, and the cohomology exact sequence of
complexes. In $0\to S\to M\to F\to0$, $M^V=S$ so $F^V$ injects
as the kernel of $H^1(V,S)\to H^1(V,M)$. Thus $b\ge rd-h$.
Moreover

$$
 \dim H^1(V,F)\ge h-(rd-b)+re-j=b+r(e-d)\ge b
$$

by exactness through $H^2(V,M)$ and $h=j$ in (4). The sequence
$0\to F\to L_1\to k\to0$ loses at most one dimension from
$H^1(V,F)$ upon mapping to $H^1(V,L_1)$. Thus

$$
 2\ge b\ge rd-h\ge2d-2\ge2.
$$

Here $h\le r$ by (4). Equality gives $h=r=2$, and the map
$H^1(V,S)\to H^1(V,M)$ is surjective. Since $h=r$, all of $D$
comes by inflation from $Z^1(V,M)$ by dimensions. Thus $D$ is
generated by $I_M$ and shifts from $\operatorname{Hom}(V,S)$.
The latter commute with $I_P$ and $D$, hence are central in $A$.
One of them is outside $I_P$ since $|A/I_P|=p$. Being of order $p$,
it splits off a direct factor in $A$, impossible. This excludes
the drop.

### 7. End of the cycle argument

All orders are therefore constant. Some member has $r\ge2$, by
[P1, §1, conclusion $r\ge2$ at the maximum with largest centre](../g12/P1_gen.md).
For clarity, if all centres had order $p$, all outer groups would
have order $p$; Müller's theorem (Singh–Garg, *Arch. Math.* **119**
(2022), 563–567, [DOI](https://doi.org/10.1007/s00013-022-01792-4),
as applied in P1 §1) supplies a noninner automorphism acting trivially
on $P/\Phi(P)$ for our class-at-least-three groups. Then all of $A$
acts trivially there and on $S$, so the rank-$d(P)$ shifts in (2)
are central in $A$, a contradiction.

At a level with $r\ge2$ we must have $C>M$, since (5) forced strict
order growth otherwise. By (6), $|A/I_PD|=p$. The normal elementary
group of shifts $\operatorname{Hom}(W,S)\le D$ is centralized by
$I_PD$. The action of $A$ on it is the natural action on
$\operatorname{Hom}_k(W/\Phi(W),S)$; both argument modules are
modules for $A/I_PD$ (inner automorphisms act trivially on both,
and $D$ fixes $M$ and $W$). For a cyclic group of order $p$, the
space of module maps between two such modules has dimension at
least the minimum of their dimensions: on a pair of unipotent
Jordan blocks of lengths $i,j$ the dimension is $\min(i,j)$
by identifying the blocks with $k[t]/(t^i)$ and $k[t]/(t^j)$,
and summing over pairs gives the bound. Thus

$$
 \dim Z(A)[p]\ \ge\ \min(d(W),r)\ \ge 2,
$$

using $d(W)\ge d(V)\ge2$. This propagates around the entire cycle.
Consequently every member has a normal maximum with strictly larger
centralizer, contrary to §5. This proves the claim.

## Computational checks

The proof uses no enumeration. The following are discriminating sanity
checks, run in this directory with GAP 4.16.1 under the requested
`timeout -s KILL 900`, null stdin, `-q -b -o 8g`. Each log begins
with the Cygwin PID and has `SELFTEST OK` and `SCREEN PASS`.
Successors use `AutSucc` from [screenlib.g](../screenlib.g).

* [Small orders](Lp5b_check.g) ([log](Lp5b_check.out)) loops over
  every SmallGroups ID at $8,16,32,64,128,243,729$ and checks the
  automorphism order directly. The numbers with $p$-group automorphism
  group at $64,128,243,729$ are respectively $211,2067,0,30$
  (including cyclic sources). **None** at those four orders has equal
  rank. The control equality sources at order eight are IDs 2 and 3.
* [Order-256 common code](Lp5b_check256.g) with drivers
  [a](Lp5b_check256a.g), [b](Lp5b_check256b.g), [c](Lp5b_check256c.g)
  ([logs a](Lp5b_check256a.out), [b](Lp5b_check256b.out),
  [c](Lp5b_check256c.out)) scans all $9778+23323+21362=54463$ binary
  IDs from [Ltw2's list](../g21/Ltw2_ids256.g). I separately compared
  this list with the recorded orders in all 56,092 rows of
  `../../search/out/ag_256_*.txt`, retaining the cyclic group and
  positive powers of two: empty symmetric difference. **Only IDs
  328 and 330** have equal rank, both $a=5$, $|A|=4096$.

The filters are certificates, not probabilistic exclusions. On a
nonabelian equality edge $S\le\Phi(P)$ and (2) implies
$dr\le a\le 1+a(\Phi(P))\le 1+\log_p|P|-d$. At order 256 this
excludes $d\ge5$ and $d(r+1)>9$. With $Q=P/Z(P)$ and
$b=\dim Z(Q)[p]$, a maximum of $Q=I_P$ commutes with the elementary
shifts of rank $dr$ and intersects them in rank at most $b$.
Thus $a(A)\ge a(Q)+dr-b$ and $a(Q)\ge a-r$ gives $b\ge(d-1)r$
on equality. The small-order driver also uses that an elementary
abelian subgroup of index two in a 2-group forces class at most two:
the outside action satisfies $(x-1)^2=0$ on it. Exact rank uses
centralizer recursion: every noncentral elementary subgroup is in
the proper centralizer of one of its order-$p$ elements. Conjugate
centralizers give the same rank, and contained ones can be skipped.
The greedy search only accepts a directly checked elementary subgroup
of strictly larger rank; otherwise the exact recursion is used.

* [Potential and normal maxima](Lp5b_checkcore.g)
  ([log](Lp5b_checkcore.out)) reruns all four equality examples with
  no greedy step, enumerating maximum subgroups up to conjugacy
  (possibly redundant) by keeping ties in centralizer recursion and
  evaluating the actual derived orders of normal closures. The triples
  are $(a,q,\#\text{normal maxima})$:

  | SmallGroup | source | successor |
  |---|---|---|
  | (8,2) | (2,0,1) | (2,0,2) |
  | (8,3) | (2,0,2) | (2,0,2) |
  | (256,328) | (5,0,2) | (5,0,3) |
  | (256,330) | (5,1,0) | (5,0,3) |

  Thus (1) is **strict and sharp** on (256,330). For (256,328)
  neither normal maximum is characteristic, and the automorphism
  closure found has order 64 and centre order 16, as in the exceptional
  case of §3. So just assuming that a normal maximum is characteristic
  would fail even in this small sample.

* [Module test](Lp5b_checkmodule.g) ([log](Lp5b_checkmodule.out))
  tests the new splitting and fixed-space arguments without the severe
  small-group equality filter. Use $V=C_p^2$, commuting matrices
  $X,Y$ of order dividing $p$ in a Sylow $p$-subgroup of
  $\mathrm{GL}_n(k)$, and central extensions by $T=\langle t\rangle$
  with $x^p=t^e,\ y^p=t^f,\ xy=yx t^g$ for all $e,f,g\in k$.
  The script solves the cocycle equations on $x,y,t$ with values
  $u,v,w$: norms of $u,v$ are $ew,fw$, $w$ is fixed, and
  $(1-Y)u+(X-1)v=gw$. When the solution space has dimension $n$
  (the condition in (4)), each split line is checked for freeness by
  norm rank and for fixed dimension $n/p+r$ by evaluation modulo
  the simultaneous fixed space, as in §5. For $(p,n)=(2,2),(2,3),
  (2,4),(3,3)$ there were respectively $32,224,3584,8019$ tests,
  $12,0,960,2592$ equalities and $12,0,936,2592$ split lines tested
  on equality. Off equality the same script detects respectively
  $24,336,3552,6804$ nonfree split lines.

## Relevance

This gives the mathematical statements of both `L_two` and `L_odd`
in [Skeleton.lean](../../lean/Skeleton.lean). The key two transitions
are (1), which supplies normal maxima without assuming uniqueness,
and §5, where the same cyclic line would have to act freely twice
although its successor has too many fixed vectors. In combination
with the previously proved reductions (in particular
[Lnd3b §4](../g22/Lnd3b_gen.md) for the nondirect case), this would
give the negative answer to the finite problem. This file is an
informal proof, not a Lean certificate.
