# L2p4 — No elementary-rank drop on a nonabelian binary edge

## Claim

Write $a(X)$ for the largest dimension of an elementary abelian
2-subgroup of a finite group $X$. **For every nonabelian finite
2-group $P$ one has**

$$
a(\operatorname{Aut}P)\ \ge\ a(P).
$$

No restriction on the automorphism group is needed. In particular,
if $P_i$ are nonabelian finite 2-groups indexed modulo $n\ge1$ and
$P_{i+1}\cong\operatorname{Aut}P_i$, then **all $a(P_i)$ are equal**.
The drop alternative of [Lpg3, part D](../g22/Lpg3_gen.md) is impossible,
even for groups in its locus $\Delta$.

Here is a strictness test as well. Put $S=Z(P)[2]$, $r=\dim S$, let $M$
be any elementary abelian subgroup of dimension $a(P)>r$, and let
$N=\langle M^P\rangle$ be its normal closure. If $N\ne M$, set
$L=Z(N)[2]$, $W=P/N$, and

$$
h=\dim H^1(W,L),\qquad
m=\dim\{\lambda:N\to\mathbf F_2\text{ homomorphism}:
       \lambda(L)=0,\ \lambda\text{ invariant under }P\}.
$$

Then $m\ge1$ and

$$
a(\operatorname{Aut}P)-a(P)
   \ \ge\ h-r+m\max(0,r-h).
\tag{1}
$$

In fact **if such a cycle has even one such $M$ with $h>r$ or
with $m>1$, then False**. A second criterion, also covering
normal $M$, is given in (6) below. These results do not exclude all
constant-rank orbits. Strict two-step growth without exceptions is
false for $D_8$.

The same theorem holds at every prime with elementary $p$-rank and
$p$-torsion in place of elementary 2-rank and 2-torsion (Section 4).
In particular **no member of a nonconstant periodic automorphism
orbit of finite $p$-groups has class at most two or a nontrivial
abelian direct factor** (Section 5).

## Proof

The new point is a rank bound for a *single scalar extension class*
acting on all central directions at once. Ordinary cocycles inflated
from $P/N$ can fall short. We also lift some characters on $N$.
Everything about modules and extensions used below is proved here.

### 1. A binary obstruction matrix

Let $W$ be a finite 2-group, $k=\mathbf F_2$, and $R$ the space of
functions $W\to k$ with left action $(x u)(t)=u(tx)$. For a finite
dimensional left $kW$-module $L$, let $S=L^W$, $r=\dim S$. Embed
$L\hookrightarrow R^r$ by $l\mapsto(t\mapsto\pi(tl))$, where
$\pi:L\to S=k^r$ is any linear retraction. Its kernel is a submodule
without fixed vectors, hence zero: any nonzero binary module of a
2-group has a nonzero fixed vector, by counting orbits on its odd
number of nonzero elements. The image contains all constants.

Apply this same construction to $R^r/L$ and then to the next
cokernel, obtaining equivariant maps

$$
R^r\xrightarrow{D}R^h\xrightarrow{B}R^j,\qquad
\ker D=L,\quad \ker B=\operatorname{im}D.
$$

Both $D$ and $B$ kill constants. Here
$h=\dim (R^r/L)^W=\dim H^1(W,L)$: by definition $H^1$ is the space
of cocycles $f(xy)=f(x)+x f(y)$ modulo $f(x)=xu-u$ for $u\in L$.
Every cocycle in the function module is of this latter form there,
by taking $u(t)=f(t)(1)$ and using the cocycle identity at $(t,x)$.
Thus a fixed coset $u+L$ gives the class of $xu-u$, surjectively,
with zero kernel since constants already lie in $L$.

Write $D u(t)=\sum_a D_a u(at)$ and $B v(t)=\sum_b B_b v(bt)$ with
ordinary binary matrices: these formulas follow by evaluating at $1$
and using equivariance. Hence $\sum D_a=\sum B_b=0$. Let
$\beta:W\times W\to k$ be any normalized scalar 2-cocycle, i.e.
$\beta(1,x)=\beta(x,1)=0$ and
$\beta(x,y)+\beta(xy,z)=\beta(y,z)+\beta(x,yz)$.
Define the $j$-by-$r$ matrix

$$
U=\sum_{a,b\in W}\beta(a,b)B_bD_a.
$$

For $s\in S=k^r$, consider the equation in $f:W\to L$

$$
f(x)+x f(y)-f(xy)=\beta(x,y)s.
\tag{2}
$$

**It is solvable exactly when $Us=0$.** Indeed in $R^r$ a solution
is $f_0(x)(t)=\beta(t,x)s$, by the scalar cocycle identity. Then
$D f_0$ is a cocycle, so $D f_0(x)=xv-v$ for
$v(t)=D f_0(t)(1)=\sum_a D_a\beta(a,t)s$. Thus $Bv$ is constant
and its value at $1$ is $Us$. If $Us=0$, write $v=D u$ and subtract
$xu-u$ from $f_0$. Conversely any solution in $L$ differs from
$f_0$ by a coboundary in $R^r$, so $v$ belongs to $\operatorname{im}D$
up to a constant, and $Bv=0$. This **necessary** direction needs
only $BD=0$ and that both matrices kill constants, not exactness.

### 2. The rank bound, including the one-unit improvement

We prove

$$
\operatorname{rank} U\le h.
\tag{3}
$$

Use the ring $T$ free over the rational numbers with odd denominator
($\mathbf Z_{(2)}$), with basis $[a]$ for $a\in W$ and multiplication
$[b][a]=(-1)^{\beta(a,b)}[ab]$. Associativity is precisely the
cocycle identity; the unit is $[1]$. Modulo 2 this is the opposite
group algebra, with the multiplication order of the matrices above.
In particular evaluating $\sum T_a[a]$ modulo 2 as the operator
$u(t)\mapsto\sum T_a u(at)$ respects composition and is faithful
(evaluate at $1$ on delta functions). Write $\epsilon$ for reduction
modulo 2 followed by augmentation, i.e. summing coefficients.

Any square matrix over $T$ whose $\epsilon$-image is invertible is
itself invertible. In fact the augmentation ideal of $k[W]^{op}$
is nilpotent: induct on $|W|$, quotient by a central involution $z$
(which exists by the class equation for $W\ne1$), and note that the
kernel ideal $([z]-1)$ has square zero. Thus the matrix is invertible
modulo 2 by a finite geometric series after multiplying by a lift of
its inverse augmentation. As an operator on columns over $T$, it
therefore has odd determinant over $\mathbf Z_{(2)}$, a unit. Its
inverse is right $T$-linear by bijectivity, hence also a matrix over $T$.

Lift $B,D$ coefficientwise to matrices $\widetilde B,\widetilde D$
over $T$, using integer coefficients 0 and 1. Since $BD=0$, write
$\widetilde B\widetilde D=2C$. Then

$$
\epsilon(C)=U.
$$

Indeed without the signs, the sum of the product coefficients would
be $(\sum_b\widetilde B_b)(\sum_a\widetilde D_a)$, divisible by 4
since each sum is even. The signs subtract exactly twice the sum
over $\beta(a,b)=1$. This proves the identity after division by 2.
An invertible minor of $U$ of size $q$ now gives an invertible
$q$-by-$q$ submatrix of $C$. Over $\mathbf Q$ the corresponding
submatrix of $2C$ is invertible and factors through $h$ copies of
$T\otimes\mathbf Q$, so $q |W|\le h |W|$. This proves (3).

We need a sharper fact. Suppose $L$ lies in a $W$-module $M$ with
$M/L=k$ trivial, $M^W\subseteq L$, and $\beta$ is the image of an
$M$-valued 2-cocycle $\alpha$ (so
$x\alpha(y,z)-\alpha(xy,z)+\alpha(x,yz)-\alpha(x,y)=0$). Then

$$
\operatorname{rank}U\le h-1.
\tag{4}
$$

Pick $v_0\in M$ over $1\in k$. The $L$-valued cocycle $xv_0-v_0$ is
not a coboundary in $L$ since no fixed vector maps to $1$. Write it
as $xu-u$ in $R^r$. Thus $b=Du$ is a **nonzero constant** in $R^h$:
if $Du=0$, $u\in L$. The map $M\to R^r$ equal to inclusion on $L$
and sending $v_0$ to $u$ is equivariant, by this very equation.
It sends $\alpha$ to a 2-cocycle $A$ with $DA=\beta b$. Every
2-cocycle in the function module is a coboundary: take
$f(x)(t)=A(t,x)(1)$ and apply its identity at $(t,x,y)$. Hence
$Df$ solves (2) with right side $\beta b$ and values in
$\operatorname{im}D$.

Suppose for contradiction that $U$ has rank $h$. Choose $h$ rows and
$h$ columns giving an invertible minor, and let $B_0$ denote the
corresponding rows of $\widetilde B$, $D_0$ the corresponding columns
of $\widetilde D$, $C_0$ the corresponding submatrix of $C$. Then
$B_0 D_0=2 C_0$, with $C_0$ invertible over $T$. Put $D_1=D_0 C_0^{-1}$.
We have $B_0 D_1=2I$ and also $D_1 B_0=2I$: after tensoring with
$\mathbf Q$ the square operators are invertible, and $T$ is torsion-free.
Reduce modulo 2. The new pair of successive maps **in reversed order**,
$D_{\rm new}=\overline{B_0}$ and $B_{\rm new}=\overline{D_1}$,
kill constants, have zero product and
$\operatorname{im}D\subseteq\ker D_{\rm new}$.
Their obstruction matrix is $I_h$, by the same signed-product
calculation applied to $D_1 B_0=2I$ (it works for arbitrary lifts
with even coefficient sums, also over $\mathbf Z_{(2)}$).
The necessary direction of (2) applied to $Df$ gives $b=0$,
a contradiction. This proves (4).

We record one more consequence of the same calculation, **without**
the extra hypotheses of (4). If $\operatorname{rank}U=h$, then $j=h$.
Indeed, for $h=0$ this follows from the definition of $j$. Otherwise
form the same $B_0,D_1$ as above. Write $\widetilde B D_1=2V_1$,
possible since $\widetilde B D_0$ consists of columns of $2C$.
Multiplying on the right by $B_0$ gives $\widetilde B=V_1B_0$ by
cancellation of 2. Consequently projection to the chosen $h$ rows is
injective on $\operatorname{im}B$, which contains every constant
vector in $R^j$ by construction. Thus $j\le h$, and $j\ge h$ by rank.

### 3. Applying the obstruction to a maximum elementary subgroup

If $a(P)=r$, take a nonzero character $P\to k$ killing $Z(P)$
(the nontrivial 2-group $P/Z(P)$ has a quotient $C_2$). Shifting
by every $s\in S$ along that character gives rank $r$ in
$\operatorname{Aut}P$. Assume henceforth $a=a(P)>r$. Maximality
gives $S\le M$, and $Z(N)[2]\le M$ since it centralizes $M$.
Use the following choices:

* If $N\ne M$, take $L=Z(N)[2]$. Then $N/L\ne1$, so a nonzero
  $P$-invariant character $\lambda:N/L\to k$ exists: the space
  of characters is nonzero (every nontrivial 2-group has an
  index-two subgroup), and $P$ acts on it with a nonzero fixed
  vector. Put $e=0$.
* If $N=M$, first take any nonzero $P$-invariant character
  $\lambda:M/S\to k$, by the same argument. Put $L=\ker(\lambda:M\to k)$,
  $e=1$.

In both cases view $\lambda$ on $N$. Its restriction to $M$ is
nonzero since the conjugates of $M$ generate $N$. We have
$S\le L\le M$, $L$ normal elementary abelian, centralized by $N$,
and $L^W=S$ for $W=P/N$ acting by conjugation. Choose representatives
$t_x\in P$ of $x\in W$ with $t_1=1$. Write
$\alpha(x,y)=t_x t_y t_{xy}^{-1}\in N$ and
$\beta(x,y)=\lambda(\alpha(x,y))$. Associativity and invariance of
$\lambda$ give the scalar cocycle identity. When $N=M$, associativity
also gives the $M$-valued cocycle identity for $\alpha$, and
$M^W=S\le L$, so (4) applies. Thus in all cases

$$
\operatorname{rank}U\le h-e.
\tag{5}
$$

Each solution of (2) yields a cocycle $c:P\to L$ by
$c(nt_x)=\lambda(n)s+f(x)$. Indeed multiplying $nt_x$ by $n't_y$
gives normal part $n(t_xn't_x^{-1})\alpha(x,y)$, and $N$ centralizes
$L$. This verifies $c(gg')=c(g)+g c(g')$ directly. Conversely these
are all such cocycles restricting to $\lambda s$ on $N$. Their
dimension is $\ell-r+h+r-\operatorname{rank} U$, where
$\ell=\dim L$: the kernel of restriction consists of the cocycles
on $W$, of dimension $\ell-r+h$, and the image has dimension
$r-\operatorname{rank}U$ by (2).

These cocycles all vanish on $L$. Thus $g\mapsto c(g)g$ (multiplicative
notation in $P$) gives automorphisms forming an elementary abelian
group $D_c$ of the same dimension: the cocycle identity gives a
homomorphism, and composition adds cocycles since $L$ is fixed
pointwise. They centralize the group $I_M$ of inner automorphisms
by $M$, since on $M$ they shift only by $S$. Here $\dim I_M=a-r$.
If conjugation by $m_0\in M$ belongs to $D_c$, its action on $M$
is trivial, forcing $s=0$ by $\lambda|_M\ne0$. Hence it centralizes
$N$, so $m_0\in Z(N)[2]$. Conversely, every $m_0\in Z(N)[2]$ gives
such an inner cocycle: its displacements lie in $L$ (in the case
$N=M$, use invariance of $\lambda$) and vanish on $N$.
Thus the intersection has dimension $\ell+e-r$. It follows that

$$
a(\operatorname{Aut}P)\ \ge\ \dim I_M D_c
  =a+h-e-\operatorname{rank}U\ \ge\ a.
\tag{6}
$$

In particular on a periodic orbit (5) must be an equality for
**every** permitted choice. In the case $N\ne M$ one may use all $m$
basis characters simultaneously. For each the liftable restrictions
have dimension at least $\max(0,r-h)$ by (3); these spaces are
independent by independence of the characters. All the shifts still
fix $L$, centralize $I_M$, and have the same intersection with $I_M$:
a $P$-invariant homomorphism $N\to S$ vanishing on $M$ vanishes on
$N$. Counting as above gives (1).

If $N\ne M$ and equality of the successive ranks holds, (6) forces
$\operatorname{rank}U=h$, hence $j=h$ by Section 2. For a basis of
characters $\lambda_i$ choose the same $t_x,D,B$ throughout, and let
$U_i,\beta_i$ be their matrices and cocycles. The restriction
$\sum_i\lambda_i s_i$ lifts precisely when $\sum_i U_i s_i=0$:
apply the linear calculation of Section 1 to the sum of right sides
$\sum_i\beta_i s_i$. This gives at least $mr-j=mr-h$ independent
restrictions at once. The rank gain is at least
$h-r+(mr-h)=(m-1)r$, so equality requires $m=1$.
Finally a weakly increasing integer on a finite cycle is constant.
This proves the claim.

One useful special case of (6) needs no obstruction matrix to test:
if the chosen $\lambda$ extends to a character on $P$, choose all
$t_x$ in its kernel by adjusting them by elements of $N$. Then
$\beta=0$, so equality forces $h=e$. For instance, if $N\ne M$,
$M\not\le\Phi(P)$ but $Z(N)[2]\le\Phi(P)$, restricting a character
nonzero on $M$ gives this case. It forces $h=0$, hence $L=R^r$ in
Section 1, and $a(P)\ge r[P:N]+1$ since $L<M$ (otherwise $M=L$
would be normal).

### 4. Extension to odd primes

Here are the required changes for an arbitrary odd prime $p$.
Use $k=\mathbf F_p$ and always use the indicated additive signs in
the formulas for cocycles. The function-module proof is unchanged:
the number of nonzero vectors in a nonzero module is prime to $p$.
The rank argument uses a primitive $p$-th root $\zeta$ and the ring
$\mathbf Z[\zeta]$ localized at the ideal generated by
$\pi=\zeta-1$. Its residue field is $\mathbf F_p$: the minimal
polynomial $1+X+\cdots+X^{p-1}$ (irreducible by Eisenstein after
replacing $X$ by $X+1$) evaluates to $p$ at 1. Replace the sign in
the twisted product by $\zeta^{\beta(a,b)}$ and the divisor 2 by
$\pi$. All assertions about invertibility remain valid: the
augmentation-ideal proof now quotients by a central element $z$ of
order $p$ with $([z]-1)^p=0$, and determinant a unit modulo $\pi$
means a unit in this local ring. For any lifts, the unsigned product
of coefficient sums is zero modulo $\pi^2$ because each sum vanishes
modulo $\pi$. The expansion $\zeta^i\equiv1+i\pi\bmod\pi^2$ gives
exactly $\epsilon(C)=U$ after division by $\pi$. The fraction-field
argument and reversed-pair proof are unchanged. Section 3 works
literally with $p$ instead of 2, using $Z(N)[p]$ and characters with
values in $\mathbf F_p$. In particular the normal case still has
$e=1$: this is codimension one, not an order.

### 5. Two strictness consequences

By [P3, claim and Section 1](../g14/P3_gen.md), every member of a
nonconstant periodic automorphism orbit of finite $p$-groups is
nonabelian. Thus the elementary $p$-rank is constant, by Sections 1–4.

First suppose $P=H\times A$ with $A\ne1$ abelian, chosen as large
as possible, so $H$ is nonabelian with no abelian direct factor.
Then $S_H=Z(H)[p]\le\Phi(H)$: otherwise a maximal subgroup missing a
central order-$p$ element is its direct complement. Write
$d_H=\dim H/\Phi(H)$, $r_H=\dim S_H$, $s=\dim A[p]$.

In this situation the rank $a(H)$ inside $\operatorname{Aut}H$ can
be realized **acting trivially on $H/\Phi(H)$**. Indeed, if a maximum
elementary subgroup $M$ is contained in $\Phi(H)$, use (6), since
the displacements of its cocycle automorphisms lie in $L\le M$
and inner automorphisms act trivially on this quotient. If $M=S_H$,
use the central shifts from the start of Section 3. Otherwise, for
$M\not\le\Phi(H)$ choose a character $\chi:H\to\mathbf F_p$ nonzero
on $M$. The shifts $x\mapsto xz^{\chi(x)}$, $z\in S_H$, give rank
$r_H$, fix $\Phi(H)$ pointwise, act trivially modulo $\Phi(H)$ and
centralize all inner automorphisms. They meet $I_M$ trivially because
only the identity among them fixes $M$ pointwise. Adjoining $I_M$
therefore gives the desired rank. Here and below we use the Burnside
basis theorem $\Phi(H)=H^pH'$ as in [P3, notation](../g14/P3_gen.md).

Extend these automorphisms by the identity on $A$. They commute with
all shifts from $H$ to $A[p]$, which factor through $H/\Phi(H)$, and
meet that shift group trivially by the two coordinates. Consequently

$$
a(\operatorname{Aut}P)\ge a(H)+d_H s
   >a(H)+s=a(P),
$$

since $d_H\ge2$ and elementary ranks add on direct products (project
to one factor and bound the kernel by the rank of the other).

Now suppose $P$ has class two. For cyclic centre, this is already
impossible on a nonconstant binary orbit by
[L2p, claim and proof](../g20/L2p_gen.md); for odd $p$, see
[Lop2, Section 4](../g21/Lop2_gen.md), which produces an involution
in $\operatorname{Aut}P$. Otherwise $r\ge2$. We have $S\le\Phi(P)$
by the direct-factor exclusion, so all shifts from $P/\Phi(P)$ into
$S$ together give rank $dr$, for $d=\dim P/\Phi(P)$. Also
$a(P)\le d+r$ since $M/S$ embeds in the abelian $d$-generated group
$P/Z(P)$. Thus $dr\le d+r$ by rank constancy. As $d,r\ge2$, this
forces $d=r=2$ and $a(P)=4$.

Choose generators $x,y$ and let $q$ be the order of $[x,y]$.
The quotient $P/Z(P)$ is $C_q^2$ on the images of $x,y$: the class-two
commutator identities give that $x^i y^j$ is central exactly when
$q$ divides both $i,j$. Therefore $Z(P)$ is generated by
$x^q,y^q,[x,y]$, by collecting words. The image of $M$ has rank two,
so is all of $(P/Z(P))[p]$. In particular $x^{q/p}$ and $y^{q/p}$
each have a central multiple of order $p$, which implies
$x^q,y^q\in Z(P)^p$. Hence $Z(P)/Z(P)^p$ is generated by the single
image of $[x,y]$, contradicting $r=2$. This completes the exclusion.

## Computational checks

The proof above does not depend on a search. All scripts are in this
directory; run from here with GAP 4.16.1, `timeout -s KILL 900`,
`-q -b -o 8g`, and null stdin. They read `../screenlib.g` and call
`ScreenSelfTest()` first.

**Direct construction.** [L2p4_check3.g](L2p4_check3.g) /
[output](L2p4_check3.out) independently solves the cocycle equations
on Cayley graphs. For each input it takes representatives of all
conjugacy classes of maximum elementary abelian subgroups $M$ with
$a>r$ and all admissible kernels $H=\ker\lambda$ in $N$. If $d_0,d_1$
are the dimensions of the spaces of cocycles $P\to L$ vanishing on
$N,H$, respectively, then $h=d_0-\ell+r$ and
$\operatorname{rank}U=r-(d_1-d_0)$. Indeed equivariance of the
restriction to $N$ follows from the cocycle law and $N$ acting
trivially on $L$, so vanishing on $H$ forces the restriction to be
of the form $\lambda s$. The script tests (5), (6), (1) and the
$m>1$ criterion by actually building the automorphisms and checking
their product with $I_M$ for elementary abelianness and predicted rank.

Coverage: all groups of orders 8, 16, 32, 64, 27, 81 after the
nonabelian and $a>r$ filters, plus the 17 binary $\Delta$ sources of
order 128 from [Lpg3 verification](../g22/Lpg3_ver1.md). The log
ends in `SCREEN PASS`: 264 groups, 671 kernel tests (152 nonnormal
and 519 normal), 90 equalities for the constructed bound, 39 nonzero
obstruction ranks, 15 nonnormal cases with $m>1$. In **108** tests
inflation alone gave rank below $a$ before adding the restrictions
on $N$. Equality for a constructed subgroup does not certify equality
of the full ranks.

**Two-step check.** For a finite 2-group $Y$, put
$d=\dim Y/\Phi(Y)$, $r=\dim Z(Y)[2]$, and
$s=\dim Z(Y)[2]\Phi(Y)/\Phi(Y)$. The following are three separate
lower bounds on $a(\operatorname{Aut}Y)$:

$$
(d-s)r,\qquad d(r-s),\qquad \lfloor s^2/4\rfloor .
$$

For the first use all shifts into $Z(Y)[2]$ killing that subgroup,
and for the second use all shifts into $Z(Y)[2]\cap\Phi(Y)$. Each
family separately has zero pairwise composites as displacement maps.
For the last, $Y$ has a direct $C_2^s$ factor: lift a basis of the
indicated central image by central involutions, and pull a vector
space complement back from $Y/\Phi(Y)$. Use all shifts from one half
of that factor to the other (dimensions as equal as possible).

[L2p4_check1.g](L2p4_check1.g) / [output](L2p4_check1.out) computes
$a(P)$ by centralizer recursion, takes the actual $Y=\operatorname{Aut}P$
via `AutSucc`, and applies these bounds. The recursion is exact:
any elementary abelian subgroup not in the centre lies in the proper
centralizer of one of its noncentral involutions, and conjugate
centralizers have the same rank. A nonabelian subgroup needs at least
twice the order of any elementary abelian subgroup it contains.
If $Y$ is nonabelian and $s>0$, Section 5 gives strict growth at $Y$
and Section 3 gives weak growth at $P$.

[L2p4_check2.g](L2p4_check2.g) / [output](L2p4_check2.out) treats the
31 listed residual inputs: each $Y$ is nonabelian, so it suffices
to witness $a(Y)>a(P)$. For 18 inputs the first-step central-shift
bound suffices; for 12 further inputs it finds a strictly larger
elementary subgroup in $Y$ by centralizer recursion with early exit.
The final case is $D_8$, a known fixed point checked by the self-test.

[L2p4_check4.g](L2p4_check4.g) / [output](L2p4_check4.out) independently
recomputes the full noncyclic binary-Aut lists used in check1, from
the GAP SmallGroups library at orders 8, 16, 32, 64, 128. Counts
2, 8, 35, 210, 2066, respectively, with empty differences throughout.
The parser's forward-reference warning concerns the loop variable
`n4`, assigned before the callback is invoked.

Thus, conditional on GAP/SmallGroups, **among all 2,310 nonabelian
2-groups $P$ of order at most 128 with 2-group automorphism group,
the only failure of $a(\operatorname{Aut}^2P)>a(P)$ is $D_8$**.
In the `TOTAL` lines of check1, code 0 skips 11 abelian groups,
code 1 certifies strict growth over two steps for 2,279 groups, and
code 2 records the 31 residues. The triples (order, ID, source rank)
match exactly between check1 and check2. All four logs end in
`SCREEN PASS`.

## Relevance

For the Lean leaf `L_two`, the obstruction can be used as the
integer inequality `a P ≤ a (MulAut P)` under just nonabelianness
and `IsPGroup 2 P`. Periodicity and any strict edge now yield
`False` without a separate hypothesis about $\Delta$. In particular
there is no exceptional later rank loss to compensate for an abelian
factor or a noncyclic-centre class-two member. The same applies to
`L_odd`. The remaining question is whether an orbit of equal ranks
in class at least three, without abelian direct factors and satisfying
the equality conditions at every maximum elementary subgroup, can be
nonconstant. The theorem does not decide that question.

Locally, if $P$ and $Y=\operatorname{Aut}P$ are nonabelian 2-groups,
failure of $a(\operatorname{Aut}Y)>a(P)$ requires equality on **both**
edges. In particular, neither $P$ nor $Y$ can have a nontrivial abelian
direct factor or have class two with noncyclic centre; both must attain
equality in (5) for every permitted choice and have $m=1$ at each
nonnormal maximum. No assumption on the prime divisors of
$|\operatorname{Aut}Y|$ is needed for these local tests.
