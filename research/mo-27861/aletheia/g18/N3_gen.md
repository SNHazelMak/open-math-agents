# N3 — Two relative automorphism steps and the non-prime-power frontier

## Claim

Let $G_{i+1}\cong\operatorname{Aut}(G_i)$ be a periodic sequence of finite
groups. Put $K=G_i/Z_\infty(G_i)$, $Q=K/\gamma_\infty(K)$ and
$P_i=G_i/\gamma_\infty(G_i)$, where $Z_\infty$ and $\gamma_\infty$
denote the terminal upper and lower central terms. Use the canonical
map $P_i\to Q$ with kernel $N_i$, identifying the bases around the
cycle as below. A component at $p$ is **nondirect** if the induced
surjection of Sylow subgroups $P_{i,p}\to Q_p$ is not isomorphic over
$Q_p$ to the first projection $Q_p\times N_{i,p}\to Q_p$.

**Theorem N3.** If there is a nondirect component, **every** member has
order at least **147,456**. More precisely, at each such prime, with
$d=d(Q_p)$ the minimum number of generators, every local kernel satisfies
$$
 |N_{i,p}|\ \ge\ p^{2d^2+1},\qquad
 |N_{i,2}|\ \ge\ 2^{10}\quad(p=2),\qquad
 |N_{i,2}|\ \ge\ 2^{11}\quad(p=2,\ |Q_2|=8).
$$
The nondirect bound holds even for constant periodic sequences. For a
**nonconstant** periodic sequence the resulting global bound, using the
verified ordinary and direct-component results, is: **every member not
of prime-power order has order at least 118,098**. There is no upper
bound hypothesis on any other member, nor a restriction on the period.

For a testable **local** form, (2) below holds for any two steps
$P\to Y=T_Q(P)\to X=T_Q(Y)$ of finite $p$-group covers over a nonabelian
$p$-group $Q$, provided $\ker(X\to Q)$ is noncentral in $X$. It uses the
actual $m$ of $P$, not the orbit lower bound (1).

## Proof

### 1. Local coordinates

We use [O5 §§1–4](../g11/O5_gen.md), [N1f (a)–(d),(f)](../g13/N1f_rev.md)
and the recap in [S1 §§1–2](../g15/S1_gen.md). In particular the base is
centreless and invariant; $G_i=K\times_Q P_i$ with $P_i$ nilpotent,
$N_i\cong Z_\infty(G_i)$, and $|G_i|=|K|\,|N_i|$. These conclusions do
**not** assume $K$ complete. In transported coordinates a local step,
now suppressing the prime subscript and writing $Q$ for $Q_p$, is
$$
  (P\xrightarrow{\pi} Q)\ \longmapsto\
  Y=T_Q(P)=\{(q,\beta)\in Q\times\operatorname{Aut}P:
                  \pi\beta=c_q\pi\}\xrightarrow{\pi_Y}Q.
$$
Here $c_q$ is conjugation by $q$, and $\pi_Y$ is first projection.
The covers are $p$-groups and periodic over $Q$ (if necessary after
repeating the original period to remove the closing base twist).
Directness propagates, and a central kernel would give a direct successor.
On a nondirect component $Q$ is nonabelian, $d\ge2$, and the kernel is
noncentral at every level. We now use only these local properties.

Write $N=\ker\pi$, $C=N\cap Z(P)$, $V=\ker\pi_Y=R(P)$, where
$R(P)=\{\beta\in\operatorname{Aut}P:\pi\beta=\pi\}$, and $B=V\cap Z(Y)$.
Identify the relative automorphisms with their copies in $Y$. Put
$\Delta_P(x)=(\pi x,c_x)$. Then $\ker\Delta_P=C$ and
$Y=\Delta_P(P)V$. We write $W[p]$ for the $p$-torsion of an abelian
$p$-group $W$; all logarithms in the local argument are to base $p$.

### 2. A lower bound on the full space of shifts

Use the parameters
$$
 D=d(P),\quad r=d(C),\quad S=C[p]\cap\Phi(P),\quad s=\dim S,\qquad
 U=P/\Phi(P),\quad E=\operatorname{Hom}_{\mathbf F_p}(U,S),\quad m=Ds .
$$
Here $\Phi(P)=P^pP'$ and dimensions are over $\mathbf F_p$. We prove
$$
 r\ge d,\qquad m\ge d(d+1).                                      \tag{1}
$$

First, the elementary shears $A=\operatorname{Hom}(Q,C[p])$ embed in
$V$ by $x\mapsto x f(\pi x)$: corrections are central and kill $N$, so
composition adds them. They commute with $\Delta_P(P)$, and $V$ acts on
them by postcomposition. If $f_0=\dim C[p]^V$, then
$A\cap B=A^V$ has rank $d f_0$. The nonzero $p$-module $C[p]$ has a
nonzero fixed vector by orbit counting. Thus $b=d(B)\ge d$, and by
applying this to the preceding edge we also have $r\ge d$.

If $b<2d$, necessarily $f_0=1$. Since $r\ge d\ge2$, the action is
nontrivial. The nonzero invariant subspace $[C[p],V]$ contains the
unique fixed line, again by orbit counting. Consequently
$A^V\le[A,V]\le Y'$: the module $A$ is a direct sum of $d$ copies of
$C[p]$. Also the action of $Y$ on $A$ has nontrivial $p$-group image
supplied entirely by $V$, since $\Delta_P(P)$ centralizes $A$. Combining
this action with $\pi_Y$ gives a surjection to the direct product of
$Q$ and that image (the kernel $V$ of the first map surjects onto the
second factor). Hence $d(Y)\ge d+1$ by the Burnside basis theorem.
Applied to the preceding edge, this proves that if $r<2d$, then
$s\ge d$ and $D\ge d+1$.

In general $s\ge r-1$. Indeed if two elements of $C[p]$ are independent
modulo $\Phi(P)$, project $U$ onto their plane and lift back to the
central elementary abelian subgroup they generate. This is a retraction
whose kernel complements the plane in a direct product. Since the plane
lies in $N$, its entire $\mathrm{GL}_2(p)$ extends by the identity into
$R(P)$, impossible for a $p$-group. If $D=d$ then $N\le\Phi(P)$ by
the surjection of Frattini quotients, so $s=r$. For $r\ge2d$ we
therefore have either $m\ge2d^2$ when $D=d$ or
$m\ge(d+1)(2d-1)$ otherwise. This completes (1).

### 3. Cost two steps later

The space $E$ embeds as an elementary abelian normal subgroup of $Y$
via $x\mapsto x f(x\Phi(P))$. The correction kills $S$, so the inverse
uses $-f$, and its image lies in $N$. Conjugation by $(q,\beta)$ acts
on $E$ by $f\mapsto\beta_S f\beta_U^{-1}$, since $\beta$ preserves
$N$, $C$, and $\Phi(P)$. In particular $\Delta_P(P)$ centralizes $E$.
This is the relative version of the tensor in
[T2 §2](../g16/T2_gen.md). Write
$$
 H=V/C_V(E),\qquad g=\log|H|,\qquad t=\dim E^H.
$$
Thus $E^H=E\cap B$ and $t\le b$. Also $m\le t p^g$: take a linear
map $E\to\mathbf F_p^t$ injective on $E^H$ and use it on all $H$-translates.
The common kernel is invariant and, if nonzero, would contain a nonzero
fixed vector, a contradiction.

Let $X=T_Q(Y)$, $W=R(Y)$ its kernel, and $q=\log|W|$. Put
$$
 M=\{v\in Z(V):[v,Y]\le B\},\qquad
 J=\operatorname{Hom}(Q,B)\le W
$$
using the shear embedding at $Y$. As in [N1f (f)](../g13/N1f_rev.md),
$J\cap\Delta_Y(V)=\Delta_Y(M)$: conjugation by $v\in V$ is a shear
exactly when its commutator displacement lies in $B$ and kills $V$,
since a central displacement is a homomorphism. Thus
$|W|\ge |J|\,[V:M]$. Also $W\ne J$, since otherwise $W$ is central
in $X=\Delta_Y(Y)J$. Now $M\le C_V(E)$ and
$M\cap E=B\cap E$: elements of $E$ centralizing $V$ already centralize
$Y$. Therefore $EM\le C_V(E)$ and
$$
 [V:M]\ge [V:C_V(E)]\,[EM:M]=p^{g+m-t}.
$$
Since $|J|\ge p^{db}$ by taking just maps into $B[p]$, we obtain
the main local inequality
$$
 q\ \ge\ db+\max(1,m-t+g)\ \ge\ (d-1)b+m+g.                       \tag{2}
$$
In particular $q\ge2d^2+1$ if $g\ge1$ by (1). If $g=0$ then $b\ge m$
and $q\ge dm+1\ge2d^2+1$. As every member has two predecessors, this
proves the general assertion.

For $p=d=2$ suppose $q\le10$. Then $g\ge1$ (otherwise $q\ge13$),
$b\ge2$, $m\ge6$, $m+g+b\le10$ and $m\le t2^g\le b2^g$.
For $b=2$ one needs $g\ge2$; for $b\ge3$ necessarily $b=3,g=1$.
In both cases $m=6$, $t=b$ by (2), $q=10$ and $(D,s)=(3,2)$ by
§2. The only rows are
$$
 \text{A}: (b,g,t)=(2,2,2),\qquad
 \text{B}: (b,g,t)=(3,1,3).
$$
In particular every binary kernel has order at least $2^{10}$
(for $d\ge3$ the general assertion is stronger). Both rows force equality:
$$
 W=J\Delta_Y(V),\quad |J|=2^{2b},\qquad C_V(E)=EM.                 \tag{3}
$$

### 4. Row A is impossible

The action of $H$ on $E$ identifies it with a subgroup of
$\mathrm{GL}(U)\times\mathrm{GL}(S)$: if every rank-one map is fixed,
its image line is preserved, so over $\mathbf F_2$ the action on $S$
is trivial and then the action on $U$ is trivial as well. On $U$ the
action is trivial on its quotient $Q/\Phi(Q)$ and on the one-dimensional
kernel. Such transformations add a linear functional on the quotient
times a fixed kernel vector, hence form an elementary abelian group.
The image on $S$ has order at most two and is nontrivial, since
otherwise all four dimensions of maps $Q/\Phi(Q)\to S$ would be fixed.
Thus $H$ is elementary abelian of order four. As $Y$ surjects onto
$Q\times H$, we get $d(Y)\ge4$. Also $B[2]=E^H$ lies in $\Phi(Y)$
by §2 ($b<2d$ gives two independent fixed shears in $Y'$).

We claim $[V:V\cap Z_2(Y)]\ge8$, where $Z_2$ denotes the second
centre. An element of $Z_2(Y)$ acting as $h$ must have
$(h-1)E\subseteq E^H$. If $h_S\ne1$, choose a row $u$ with
$u h_S\ne u$. The two rows are independent, so
$u h_S f h_U^{-1}-u f$ runs through $U^*$ by varying $f$. Thus the
image has dimension at least three, impossible. If $h_S=1$ but
$h_U\ne1$, the image contains all maps $v\mapsto\lambda(v)y$ for
a fixed nonzero row $\lambda$ of $h_U^{-1}-1$ and arbitrary $y\in S$.
Fixing all these maps would make every line in $S$ invariant under $H$,
also impossible. Therefore $V\cap Z_2(Y)\le C_V(E)$. Moreover $E$ is
not contained in $Z_2(Y)$, by the same rank-three image for an element
moving $S$. Since $E\le C_V(E)$ this gives the claimed extra factor two.

Now the full shift group at $Y$ from §3 has order
$2^{2d(Y)}\ge2^8$. Its intersection with $\Delta_Y(V)$ comes only
from elements of $V\cap Z_2(Y)$ since these corrections are central.
Multiplying it by $\Delta_Y(V)$ gives $|W|\ge2^8\cdot8$, a contradiction.

### 5. Row B over a quotient of order eight

In row B, $H$ has order two, so $(h-1)^2=0$ on $E$ for its generator.
Thus $[Y,E]\le E^H\le B$, and $EM/B$ is central in $Y/B$ by definition
of $M$. By (3), $X=J\Delta_Y(Y)$ with $J$ central (it is abelian and
centralizes the other factor). Set $L=J\Delta_Y(EM)$. This is central
elementary abelian: $J$ has rank six and order $2^6$, $\Delta_Y(M)\le J$
and $E$ is elementary abelian. Also
$$
 |L|=|J|\,[EM:M]=2^6\,2^{6-3}=2^9,\qquad
 X/L\cong Y/EM\cong Q\times C_2.
$$
Indeed $J\cap\Delta_Y(Y)=\Delta_Y(M)$ by projection to $Q$ and the
inner-shear criterion; the second isomorphism uses the projection
and action on $E$, with kernel $C_V(E)=EM$. All maps respect $Q$.
For $z_0\in Z(Q)$ the element $(z_0,1)$ in $Y$ is central, so its
image by $\Delta_Y$ lifts $(z_0,1)$ centrally in $X$ with the same order.

If $|Q|=8$, then $Q=D_8$ or $Q_8$. We use the central presentation
argument of [S1 §5](../g15/S1_gen.md), now with a larger central space.
Choose lifts $a,b_0,x$ of two generating reflections (quaternion
generators for $Q_8$) and the extra involution in $Q\times C_2$.
Then $z=[a,b_0]$ differs by an element of $L$ from the central
involutory lift of the nonidentity centre element of $Q$; hence $z$ is
a central involution outside $L$. For $\epsilon=0,1$ respectively,
$$
 a^2z^\epsilon,\quad b_0^2z^\epsilon,\quad x^2,\quad [a,x],\quad[b_0,x]
$$
belong to $L$. These relations with their actual five values, together
with $[a,b_0]=z$ and central elementary abelian $\langle z\rangle\times L$,
present $X$: collection gives at most $2^3\,2^{10}=8192$ words and
the group they generate has exactly that order. The five values span
at most five of the nine dimensions of $L$. An order-three map on
two complementary dimensions fixing the rest and all $a,b_0,x,z$
therefore defines an automorphism over $Q$ (the inverse respects the
same relations). This contradicts $R(X)$ being a $2$-group. Hence
$|Q|=8$ requires $q\ge11$.

### 6. Orders of the original groups

Restore the global notation. For odd $p$ a nondirect prime gives
$|K|\ge2p^3$ since $Q_p$ is nonabelian and nontrivial $K$ is
centreless and cannot be a $p$-group. Thus $|G_i|\ge2p^3p^9\ge1,062,882$.
For $p=2$ we have $|K|\ge9|Q_2|$. Indeed the kernel of $K\to Q_2$,
if smaller than nine, must have order $3,5,6$ or $7$. In prime order
a Sylow $2$-subgroup $T$ maps isomorphically onto $Q_2$ and $T'$
centralizes the kernel since its automorphism group is abelian. A
nonidentity element of $T'\cap Z(T)$ then centralizes $K$, impossible.
For a cyclic kernel of order six its characteristic involution is
central. A kernel $S_3$ instead splits as a direct factor, since it
is centreless with all automorphisms inner: multiply each element
by a kernel element to centralize the kernel. The other factor is
isomorphic to $Q_2$, again impossible. Therefore
$$
 |G_i|\ge\min(9\cdot8\cdot2^{11},9\cdot16\cdot2^{10})=147456.
$$

For completeness, on a nonconstant orbit the other branches of
[S1 §§2,6](../g15/S1_gen.md) update as follows:

* A nilpotent mixed order has a varying ordinary Sylow orbit. If it
  is odd, its order is at least $3^9$ by [O8](../g17/O8_rev.md)
  and [P3](../g14/P3_gen.md) ($5^8>3^9$). The companion has order
  at least eight by prime separation: it is noncyclic, and $C_2^2$
  has automorphism group $S_3$. If the varying orbit is binary it
  contributes $2^{11}$ by [P7](../g17/P7_gen.md), and an odd
  companion contributes more than 511 by [O7 §1, Check 3](../g14/O7_gen.md)
  (noncyclic, with $p$-group automorphism group). The lower bound
  is thus at least $8\cdot3^9=157464$.
* In the non-nilpotent all-direct case, $K$ is nontrivial complete
  of order at least six. By [D1 (b)–(c)](../g14/D1_rev.md) some varying
  component is ordinary with $Q_p=1$, or is a nontrivial twist at
  two. A varying twist contributes at least $2^{22}$ by
  [T2](../g16/T2_gen.md). An ordinary odd component gives
  $|G_i|\ge6\cdot3^9=118098$. A varying ordinary binary component
  requires $K$ to have odd abelianization ($Q_2=1$), hence $|K|\ge128$
  by the O5 small-base census, repeated below. This gives at least
  $128\cdot2^{11}$.

This proves the combined assertion. The only computer-assisted inputs
needed are in these last two branches; the nondirect bound is analytic.

## Computational checks

All scripts in this directory use GAP 4.16.1, the supplied
`screenlib.g` and its known-answer `ScreenSelfTest()`. Each runs under
`timeout -s KILL 900` with flags `-q -b -o 8g` and null stdin. Transcripts
have the same names with `.out` in place of `.g`.

* `N3_check1.g`: the SmallGroups census through order 143 found 104
  nontrivial centreless bases. Only `(72,40)` and `(72,41)` have
  nonabelian $Q_2$, of types `(8,3)` and `(8,4)` respectively. Of the
  centreless bases through 127, 14 have odd abelianization and none of
  those is complete. The integer check of (2) gives exactly rows A and B.
* `N3_check2.g`: 1,949 covers with nontrivial kernel and nonabelian
  quotient, using orders 16 and 32 without other filters, then orders
  64, 81, 243 and the first 80 IDs of order 128 with $r\ge2$
  (none at 81). For the 1,758 with $p$-group relative successor the
  script constructs $Y$ in a product of permutation groups, generates
  $E$ via actual shifts and tests its order, normality, centralization,
  fixed-space and $[V:M]$ bounds. Of these, 550 had nontrivial $H$,
  196 had both $m\ge6$ and $g>0$, and 269 tested the small-rank argument
  with $r\ge d$ and $b<2d$. For all 79 with $|Y|\le64$ it computes
  $R(Y)$ as well, checking both product bounds and the obstruction from
  a split central plane. An initial off-cycle check incorrectly applied
  (1) at $Y$ without excluding split planes when $R(Y)$ need not be a
  $p$-group; the final check imposes that exclusion.
* `N3_check3.g`: all 16 subgroups of the eight possible triangular
  tensor actions on the six-dimensional shift space. The four row-B
  actions gave semidirect groups `(128,1578)` with second-centre index
  one; the six row-A actions gave `(256,16888)` with index eight.
  Six small central extension models over $D_8,Q_8$ with $|L|=16$ and
  relation ranks zero, one and two all admitted the order-three relative
  automorphism. These test the presentation mechanism, not the existence
  of any cycle or the order-8192 hypothetical group.
* `N3_check4.g`: independently filtering actual automorphisms for all
  225 nontrivial kernels with nonabelian quotient at orders 16, 32 and
  81, there were 211 relative $p$-groups $W$. All passed the inner-shear
  and second-centre product bounds. Exactly 61 were noncentral in $X$;
  all 61 had $V=M$, and 15 attained $|W|=p|J|$, testing the strict branch
  in (2). Centrality is checked by commutation with both $W$ and
  $\Delta_Y(Y)$, i.e. abelianness and central displacement.

## Relevance

Replacing the inherited shears by the full tensor of central shifts
counts both their nonfixed directions and the group moving them.
This raises the nondirect one-member bound from 18,432 to 147,456
without assumptions on completeness, constant kernel order, or other
levels. The smallest remaining non-prime-power branch numerically is
an ordinary $3$-group orbit over a complete base of order six. No
existence at any of the bounds is asserted.
