# T2 — A tensor of central shifts forces large twisted orbits

## Claim

Let $A\ne1$ be any finite abelian $2$-group. If a nonconstant periodic
sequence of finite $2$-groups satisfies

$$
N_{i+1}\cong F_A(N_i)=\operatorname{Hom}(A,Z(N_i))\rtimes\operatorname{Aut}N_i
$$

with the postcomposition action, **every** $N_i$ has order at least
$2^{22}=4\,194\,304$. There is no upper bound assumption on any member.
This is a computer-assisted necessary condition, using only a short
integer enumeration, not a census of candidate groups.

The main new local estimate is as follows. Write $d(G)$ for generator
number, $r(G)=d(Z(G))$, $v(G)=\log_2|G:Z_2(G)|$, with $Z_j$ the upper
central series. On any edge $P\to X$ of this orbit put

$$
m=d(P)\log_2|\Omega_1(Z(P)\cap\Phi(P))|,\qquad
h_0=\min\{j\ge0:(r(X)-1)2^j\ge m\}.
$$

If $r(X)\le3$ then

$$
v(X)\ \ge\ h_0+\max\{0,m-(r(X)-1)d(X)\}+\log_2|P:Z_3(P)|.
\tag{1}
$$

If $r(X)=2$ we also have $v(X)\ge m-1+\log_2|P:Z_3(P)|\ge5$.
The proof includes a local version **not requiring any orbit** in §2,
to make the estimate testable on small groups.

## Proof

All logarithms are base two. Write $Z=Z(G)$, $Z[k]=\{z\in Z:z^k=1\}$,
$V_G=G/\Phi(G)$ and $S_G=Z[2]\cap\Phi(G)$, both vector spaces over
$\mathbb F_2$. Write $d=d(G)$, $r=r(G)$, $n=\log|Z|$, $v=v(G)$,
and $s=\dim S_G$. We use the Burnside basis theorem, including
$\Phi(G)=G^2G'$.

### 1. Orbit facts and notation

We use the following earlier results from [T1, §§1–4](../g15/T1_gen.md)
and [D1(c)1–2](../g14/D1_rev.md). Every member is nonabelian, has
$d\ge3$, $r\ge2$, order at least $2^{17}$, and $2$-group automorphism
group. There are common parameters

$$
2^a=\exp A,\qquad
2^e=\exp Z=\exp(Z\cap\Phi(G))\le\exp(G/G'),\qquad e\ge\max(3,a+1).
$$

If $a=1$ then $A=C_2$. When $r=2$, the centre has type
$(2^e,2^k)$ with $1\le k\le a$, and there is no nontrivial abelian
direct factor. In this rank, the group $T_G$ of central automorphisms
(identity on $G/Z$) fixes $Z[2]$ pointwise. These rank-two facts hold
at **every** member: in T1 §2 the two factors $U,W$ of the centre are
cyclic, $U[2]\le G'$, and $W[2]=Z^{2^{e-1}}$ is characteristic.
This proves the assertion about $T_G$, which fixes commutators. The
exclusion of a direct cyclic factor there uses only these facts and
the exponent in $\Phi(G)$, not the nonincreasing-edge assumption.
In particular $s\ge2$: at most one dimension of $Z[2]$ can lie outside
$\Phi(G)$, since two independent images would split off $C_2^2$
(project $V_G$ onto their span), contradicting the $2$-group automorphism
condition. Even one such dimension gives a direct $C_2$.

For an edge $P\to X$ put $B=\operatorname{Aut}P$,
$M=\operatorname{Hom}(A,Z(P))$ and identify $X=M\rtimes B$. Then

$$
Z(X)=U\times W,\quad U=M^B,\quad W=Z(B)\cap C_B(M),\quad
d(X)=d(B)+d(M/[M,B]).
\tag{2}
$$

These follow by testing commutation with the factors separately and
abelianizing the split product. We have $d(B)\ge2$ since it contains
the noncyclic $\operatorname{Inn}P$, and $M$ is noncyclic since $r(P)\ge2$.
Moreover $U\ne1$ and $M/[M,B]\ne1$ by the fixed-vector property for a
$2$-group on a nonzero binary vector space (apply it to $M[2]$ and the
dual of $M/M^2$). The property follows by orbit counting.

### 2. A local second-centre inequality

In this section let $P$ be **any** finite $2$-group with
$d=d(P)$ and $s=\dim S_P$ positive. Write $V=V_P$, $S=S_P$. The
elementary abelian group

$$
E=\operatorname{Hom}_{\mathbb F_2}(V,S),\qquad m=\dim E=ds,
$$

embeds normally in $\operatorname{Aut}P$ by $x\mapsto x f(x\Phi(P))$.
The corrections kill $S$, so composition adds them, and conjugation by
$b$ acts by $f\mapsto b_S f b_V^{-1}$. Let $B$ be **any** $2$-subgroup
of $\operatorname{Aut}P$ containing $E$ and $I=\operatorname{Inn}P$.
Put $H=B/C_B(E)$, $h=\log|H|$, $t=\dim E^B$. The action on $E$ has
the same kernel as the simultaneous action on $V,S$: fixing every
rank-one map forces each factor to fix all lines in the relevant
space or dual, hence to act identically over $\mathbb F_2$.

For any finite $2$-group $X$ surjecting onto $B$, suppose

$$
t<\min(d,s)\qquad\text{or}\qquad
t=s<d\ \text{ and }B\text{ acts nontrivially on }S .
\tag{3}
$$

Then

$$
m\le t\,2^h,\qquad
v(X)\ge h+\max\{0,m-t(1+\min(h,d(B)))\}+\log|P:Z_3(P)|.
\tag{4}
$$

In fact the first inequality always holds. Choose a linear map
$E\to\mathbb F_2^t$ injective on $E^B$. Taking this map on all $H$-translates
embeds $E$ into a product of $|H|$ copies of $\mathbb F_2^t$: the kernel is invariant and if
nonzero would contain a nonzero fixed vector.

For the second inequality we first show $Z_2(B)\le C_B(E)$. For
$b\in Z_2(B)$ the image of $b-1$ on $E$ lies in $E\cap Z(B)=E^B$.
If $b_S\ne1$, choose a linear functional $u$ on $S$ with $u b_S\ne u$;
these two functionals are independent. As $f$ varies, the row
$u b_S f b_V^{-1}-u f$ takes all values in $V^*$, by prescribing the
two rows $u b_S f$ and $u f$ independently. This implies $t\ge d$,
impossible. If $b_S=1$ and $b_V\ne1$, the image contains all maps
$v\mapsto\lambda(v)y$ for a single nonzero $\lambda\in V^*$ and
arbitrary $y\in S$ (take $\lambda$ in the row space of $b_V^{-1}-1$).
Thus $t\ge s$, and since all these tensors are fixed by $B$, it fixes
$S$ pointwise: the image line of each nonzero such map must be fixed.
This too contradicts (3).

Set $E_2=E\cap Z_2(B)$. Mapping $f\in E_2$ to the differences
$(b_i-1)f$ for lifts $b_i$ of $d(H)$ generators of $H$ has kernel
$E^B$ and values in $(E^B)^{d(H)}$. Hence
$\dim E_2\le t(1+\min(h,d(B)))$.
Put $J=EI\le C_B(E)$; here $I$ centralizes $E$ since inners fix
$V,S$ pointwise. In particular $E\le Z(J)$. Then

$$
\begin{aligned}
|B:Z_2(B)|&\ge 2^h\,|J:J\cap Z_2(B)|\\
&= 2^h\,|E:E_2|\;|J:E(J\cap Z_2(B))|\\
&\ge 2^h\,|E:E_2|\;|P:Z_3(P)|.
\end{aligned}
$$

Indeed $E(J\cap Z_2(B))\le Z_2(J)$, and $J/Z_2(J)\cong I/Z_2(I)$
because $J=EI$ with $E$ central (test double commutators against
$I$). Finally $I\cong P/Z(P)$ and a surjection $X\to B$ maps $Z_2(X)$
into $Z_2(B)$. This proves (4).

### 3. Why (4) applies to small centres on the orbit

On an orbit edge $P\to X$ one has **$E^B\le W$**. To see this, let
$z\in Z(P)[2^a]$, and take an abelianization coordinate of order
$2^b\ge2^e$. Define a correction $j:P\to Z(P)$ by sending its basis
element to $z$ and all other coordinates to $1$. This kills $Z(P)[2]$
since $b>a$. Also $j(z)$ is an even power of $z$, since its coordinate
in $C_{2^b}$ is even. Thus the correction induces a square-zero map on
$V_P$, and $x\mapsto xj(x)$ is an automorphism by Burnside. Each
$f\in E^B$ commutes as a shift with this automorphism, so $fj=jf=0$
in additive notation for corrections, the latter vanishing since
$f$ takes values in $S_P$. In particular $f(z)=0$. Fixing
$Z(P)[2^a]$ pointwise suffices to fix $M$, proving the assertion.
Consequently $t\le d(W)\le r(X)-1$.

If $r(X)\le3$, the only possibility not immediately covered by the
strict inequality in (3) is $s=t=2$. In that case $d(U)=1$, so
$B$ cannot fix $S$ pointwise: otherwise the maps from one $C_{2^a}$
summand to $S$ would give rank two in $U$. This proves (3), and (1)
follows from (4) and $d(B)\le d(X)-1$. If $r(X)=2$, use $t=1$ and
$\min(h,d(B))\le h$ in (4) to get $v(X)\ge m-1+\log|P:Z_3(P)|$.
Here $m\ge6$. If $r(X)=3$ then $h_0\ge2$, so $v(X)\ge2$.

Another consequence we will use is

$$
d(X)=3,\quad r(X)\le3\quad\Longrightarrow\quad Z(X)\le\Phi(X).
\tag{5}
$$

Indeed $B$ cannot be abelian since that would put all of $E$ in $W$.
Now $d(B)=2$ by (2), so $Z(B)\le\Phi(B)$: otherwise one central element
and one further element generate $B$. Similarly no element of $U$
can be outside $\Phi(X)$, since then it and $B$ would generate $X$ by
(2) and Burnside, making $M$ cyclic. This gives (5).

### 4. Cost of an edge

Return to notation for any member $G$, with successor $X$. Write
$I_G=\operatorname{Inn}G$, $T=T_G$, and define

$$
g=\log[\operatorname{Aut}G:I_GT],\quad
c=\log[T:T\cap I_G],\quad
\ell=\log|\operatorname{Hom}(A,Z)|.
$$

Since $T\cap I_G\cong Z(G/Z)$, the exact order formulas are

$$
\log|X|=\ell+\log|T|+v+g
       =\log|G|-n+\ell+c+g.
\tag{6}
$$

If $r=2$ and $a=1$, then $g\ge1$ (T1 §2 (3)): otherwise all
automorphisms fix $Z[2]$, and the direct $C_2^2$ in $X$ is impossible.
If $r=2$ and either $d=3$ or $k=1$, we also have $g\ge h_0$ of (1)
with $P=G$, **regardless** of $r(X)$. Indeed $Z\le\Phi(G)$ by (5)
or, for $k=1$, because the incoming $U$ lies in $G'$ and an element of $Z\cap\Phi(G)$
of order $2^e$ projects to a generator of the long cyclic factor.
Thus $T$ acts trivially on $V_G$ and also on $S_G$ by §1. So $I_GT$
centralizes $E$, and $g\ge h\ge h_0$ by the first part of (4).

Write $G=G_0\times D$ with $D$ abelian and $G_0$ having no nontrivial
abelian direct factor. Let $\delta=d(D)$. If $\delta>0$, take one
cyclic direct factor and write $G=J\times C$. Then
**$c\ge d+r-2$**: the central shears from $J$ to $C$ give at least
$2^{d-1}$ choices and those from $C$ to $Z(J)$ give at least $2^{r-1}$.
The two subgroups have trivial intersection modulo inners: compare
the images of $C$, then the $C$-coordinate on $J$. Their product set
in $T/(T\cap I_G)$ thus has at least the product size.

If $\delta=0$, write $G=M\rtimes B$ using its predecessor, and let
$C=M/[M,B]$. As in T1 §2, corrections from $C$ to $W$ fixing $B$
give $c\ge1$ (they are central and move $M$ off itself when nonzero).
When $a=1$ we have the stronger **$c\ge r$**: use *all* maps $C\to Z$.
These are valid central corrections since there is no abelian direct
factor. Indeed any homomorphism $f:G\to Z$ is nilpotent under composition:
its stabilized image would otherwise split off, since a high power is
invertible on that central image and has complementary kernel.
Hence $1+f$ is invertible. If two of these automorphisms differ by an
inner, that inner fixes $B$ pointwise, so its conjugator projects into
$Z(B)$. But $Z(B)$ fixes $M=Z(P)[2]$ for the predecessor $P$ by
T1 §1 (central elements of $\operatorname{Aut}P$ fix the central
involutions), and $M$ is abelian. Thus the inner is trivial. This
counts $2^{r d(C)}$ distinct cosets as $C$ is elementary.

### 5. Remaining numerical data

Let $z=(e,z_2,\ldots,z_r)$ be the descending logs of the cyclic
factors of $Z$, and $\beta_1,\ldots,\beta_d$ those of $G/G'$;
$\beta_1\ge e$. Use $b_i=\min(\beta_i,e)$ for $i\ge2$. We use

$$
\ell\ge L:=\sum_j\min(a,z_j),\qquad
\log|T|\ge D_0:=n-\delta+\sum_{i=2}^d\sum_j\min(b_i,z_j).
\tag{7}
$$

The first counts just one summand of $A$; the second is
[T1 §3 (4)](../g15/T1_gen.md), counting central corrections with
even diagonal on the abelian direct factors. Their orders are distinct
since $\operatorname{Aut}G$ is a $2$-group, and at least one long
central factor comes from $G_0$:
explicitly $\exp Z(G_0)=2^e$ since $\exp(Z\cap\Phi(G))=2^e$
and $\Phi(D)=D^2$. Thus
$\delta\le\min(d-2,\#\{z_2,\ldots,z_r\})$.

The following bounds are for $p=\log|G|$. If $v=0$, then
$p\le n+b_2+\sum_{i=2}^d b_i$: in class two $G/Z$ has exponent
dividing $2^e$ by central commutation. Lifts of a cyclic basis of
$G/G'$ generate $G$, and the commutators of the first lift with all
the others have order at most $2^{b_2}$. This bounds the first
generator modulo $Z$ too.

If $v>0$ and $b_2<e$, so no short exponent is truncated, then
by [T1 §3 (6)](../g15/T1_gen.md)

$$
p\le n+1+\tbinom v2+b_2+\sum_{i=2}^d b_i.
\tag{8}
$$

If moreover $G$ has class at most three, we also have

$$
p\le n+2b_2+\sum_{i=2}^d b_i+\sum_{i=2}^d(i-1)b_i .
\tag{9}
$$

Indeed $J=G/Z$ has class at most two, and in $J$ each commutator
of generators $i<j$ has order at most $2^{b_j}$ since the $2^{b_j}$-th
power of generator $j$ is in $J'$. They generate $J'$ centrally,
giving the last sum. Also $\exp(J/Z(J))\le 2^{b_2}$ by the same
commutator bound. Thus the first lift raised to $2^{b_2}$ lies in
$Z_2(G)$; commutation with it defines a homomorphism to $Z$ killing
the first generator, hence with image of exponent at most $2^{b_2}$.
So the first lift has order at most $2^{2b_2}$ modulo $Z$, which
bounds $|J/J'|$ as required. If $v>0$ and $b_2=e$ we use **no**
upper bound (8) or (9).

### 6. Finite elimination

Choose a minimum-order member $Y$, with $q=\log|Y|$, and follow the
orbit backwards three steps, writing $R\to P\to X\to Y$. Repeated
isomorphism types are permitted. Suppose $17\le q\le21$.
As $|X|\ge|Y|$, we have $|\operatorname{Aut}X|<|X|$ by $\ell>0$,
so $v(X)>0$ by the class-two order theorem used in T1 §4
([O2 §2](../g10/O2_gen.md)).

Here is the full finite search specification; `T2_check_arith.g`
implements it. On each backward step $G\to J$, suppose we have an
upper bound $C$ on $\log|J|$, initially $C=q$. Choose
$3\le e\le q$, $1\le a<e$ once for the three steps. The upper bound
on $e$ holds since $Y$ has the common central exponent.

* Enumerate all $z,d,b,v$ above with $v=0$ or $v\ge2$ (a nontrivial
  central quotient cannot be cyclic), $v\ge5$ for rank two and
  $v\ge2$ for rank three. At rank two require $z_2\le a$.
  Use two branches: no abelian direct factor, or a positive number
  of them. In the latter use the upper bound for $\delta$ in §5
  throughout (only the lower bound $D_0$ needs its magnitude).
  Disallow this branch for $r=2$ or $r=d=3$ by §1 and (5).
* Use lower bounds $g_0=1$ if $r=2,a=1$, otherwise zero, and
  $c_0=d+r-2$ in the direct-factor branch, otherwise $r$ for
  $a=1$ and $1$ for $a>1$. Keep only
  $L+D_0+v+g_0\le C$. These ranges are finite:
  $D_0\ge e+(d-1)r$, $D_0\ge n$, $L\ge r$, and
  $D_0\ge n-\delta+\sum_{i\ge2} b_i+(d-1)(r-1)$.
  Thus $d\le C$, $3r\le C-e$ (the script allows three extra units),
  $n\le C$, and the last inequality bounds the sum of the $b_i$.
* Denote by $p_{\max}$ the applicable general order bound in §5
  (infinity if absent). If (9) applies to a hypothetical class-three
  group and gives less than $q$, use $\lambda=2$; otherwise use zero.
  Indeed in the former case $G$ has class at least four, so
  $G/Z_3(G)$ is noncyclic and $\log|G:Z_3(G)|\ge2$.
* On backward steps two and three, the successor row is known.
  Use $m_0=dr$ except in the positive direct-factor branch with
  $1\in\{z_2,\ldots,z_r\}$, where we use
  $m_0=d(r-1)$; this is a lower bound for $m$ by §1. Compute
  $h_0$ with $m_0$ in place of $m$. When $r(J)\le3$, impose
  (1) with $m_0$ and $\lambda$ in place of $m$ and the last term.
  When $r=2$ and either $d=3$ or $z_2=1$, raise $g_0$ to
  $\max(g_0,h_0)$ by §4. All these replacements relax necessary
  inequalities, as both terms involving $m$ in (1) are nondecreasing.
* Test $L+D_0+v+g_0\le C$ with the updated bound, and pass backwards
  the new cap
  $\min(p_{\max},\,C+n-L-c_0-g_0)$, discarding it if less than $q$.
  Both tests follow from (6). This uses only upper bounds on preceding
  orders, so introduces no assumption of monotonicity elsewhere.

The resulting counts of parameter lists (not isomorphism types) are:

| $q$ | one edge | two edges | three edges |
|---:|---:|---:|---:|
|17|5|0|0|
|18|18|0|0|
|19|46|0|0|
|20|105|0|0|
|21|209|73|0|
|22 (control)|392|714|1590|

In particular the minimum cannot be below $22$ bits, proving the
claim. The control does not assert any actual group exists. $\square$

## Computational checks

All three scripts were run in GAP 4.16.1, with `timeout -s KILL 900`
and GAP flags `-q -b -o 8g`, stdin from the null device. Each `.out`
file in this directory is the transcript for its namesake `.g` file.
Only the first check is needed in the proof.

* `T2_check_arith.g`: the exact enumeration in §6 printed
  `T2 ARITHMETIC PASS`. It needs no group database. A separate Python
  traversal during development also reproduced all eighteen counts.
* `T2_check.g`: `T2 GROUP CHECK PASS`. The script forms $E$ explicitly
  by shifts of individual generators. It uses all noncyclic inputs of
  orders $4,8,16,32,64$ with $S\ne0$, and also order $128$ with
  noncyclic centre, catalogue index $1\bmod 11$ and $S\ne0$.
  It takes $B=\operatorname{Aut}P$ if this is a $2$-group and a Sylow
  $2$-subgroup otherwise, checking that $E,I\le B$. Among 525 actions,
  93 met (3): 37 strict and 56 in the second case. Of the 93, 87 had
  $m\ge6$, one had $P/Z_3(P)\ne1$, and eight gave equality in the
  second inequality of (4) with $X=B$. For example, for
  `SmallGroup(64,85)` it found $(|B|,m,t,h,v(B))=(1024,6,1,3,5)$.
  Thus increasing the local lower bound by one bit would be false.

  For the inputs through 64 with noncyclic centre and $2$-group
  automorphism group, it constructs the split successors for
  $C_2,C_4,C_2\times C_4$ with $\exp A\le\exp Z(P)$ and output order
  at most $2^{14}$. Of 278 products checked for (2), 134 satisfy
  $\exp A<\exp(P/P')$ and were tested for $E^B\le W$; 12 of these
  satisfy the small-rank hypotheses used for (1).
  The script checks the Frattini assertion with $d=3$ and nonabelian
  complement, and computes successor automorphisms when the order
  is at most 1024 and $W\ne1$. It checks the central and outer counts
  on nonabelian groups with $2$-group automorphism group (74 with and
  368 without a nontrivial abelian direct factor, including 19 split
  output tests). The general quotient bounds are checked on every
  noncyclic input of orders $4$ through $128$ that are powers of two
  and on the split products, 2,939 tests in all, 2,637 of class at most
  three.

  As in T1, a direct cyclic factor of order $j=2^b$ is detected by
  a central element $z$ of that order with $z^{j/2}\notin G'G^j$:
  the image has full order $j$ in the abelian quotient of exponent
  dividing $j$, so some cyclic coordinate yields a retraction after
  rescaling, and the converse follows from projection. Distinct orders
  suffice by uniqueness of direct decomposition and the absence of
  repeated cyclic factors when $\operatorname{Aut}G$ is a $2$-group.
* `T2_check_action.g`: `T2 ACTION CHECK PASS`. Independently constructs
  the simultaneous permutation action on $V,S$ and counts fixed maps
  by enumerating *every* linear map. It tests all groups of orders
  $32,64,128$ with $2$-group automorphism group, centre of rank two
  with unequal cyclic orders contained in $\Phi$, and a derived
  central involution outside the last power of the long factor.
  These imply the pointwise $T$-action used in §4. Of 167 cases,
  135 had nontrivial $H$, 148 had $g=h$, and 45 moved a central
  involution. All satisfied $g\ge h$ and $m\le t\,2^h$.

## Relevance

This raises the lower bound in the twisted branch of
[D1(b)](../g14/D1_rev.md) by a factor of 32 over T1. It also restricts
the second centre at every small-rank member, not just a maximum.
It does not settle unrestricted twisted orbits or ordinary automorphism
cycles.
