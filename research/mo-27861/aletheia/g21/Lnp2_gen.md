# Lnp2 — Strict descent of relative displacements for class-two bases

## Claim

Let $Q$ be a finite group satisfying $Q'\le Z(Q)$. A cover is a
surjection $\pi:P\to Q$ from a finite group. Put $c_q(x)=qxq^{-1}$,
and define the successor with its first projection by

$$
T_Q(P)=\{(q,f)\in Q\times\operatorname{Aut}P:\pi f=c_q\pi\}.
$$

**Every periodic orbit of these covers is direct at every level.**
That is, if the $L$-fold successor of a cover, $L>0$, is isomorphic
to the cover by an isomorphism commuting with projection to $Q$, then
at each level $P$ there is an isomorphism $P\cong Q\times\ker\pi$
over $Q$. In particular, at every prime there is **no NDL over a
class-two base**, even allowing unbounded cover orders, or even a
constant nondirect orbit. The proof needs neither a bound nor a
$p$-group hypothesis on the kernels.

Here is a **local version** of the new strict inequality. It is useful
for checking the argument without constructing a periodic orbit.
Write $[a,b]=aba^{-1}b^{-1}$. Suppose $\pi:P\to Q$ has a homomorphic
section $s$ with $s(Q')\le Z(P)$ and $C=Z(N)\le Z(P)$ for $N=\ker\pi$.
Set $F=C_N(s(Q))$. Let $J\trianglelefteq N$ be contained in $F$ and
satisfy

$$
   t\in N,\quad [t,F]\le J\quad\Longrightarrow\quad t\in F.       \tag{1}
$$

For $g\in R(P)=\{g\in\operatorname{Aut}P:\pi g=\pi\}$ and $B\le N$ put

$$
 r_B(g)=|\{g(b)b^{-1}C:b\in B\}|.
$$

If $g$ moves a member of $s(Q')$, there exist $\epsilon=\pm1$ and
$x\in Q$ such that $t=g^\epsilon(s(x))s(x)^{-1}\notin F$, and for
**every** such choice

$$
          |\{[t,j]:j\in J\}|\ \le\ r_J(g)\ <\ r_N(g).              \tag{2}
$$

These are cardinalities of **sets**, not necessarily subgroups. The
choice of $F$, rather than $N$, in (1) is important.

## Proof

### 1. The local strict inequality

For $h=g$ or $g^{-1}$ write $d_h(b)=h(b)b^{-1}C$ and
$t_h(x)=h(s(x))s(x)^{-1}$. All the latter elements lie in $N$.
Since $N$ is preserved by $h$, so is $C$. For $b,b'\in B$ we have

$$
 d_h(b)=d_h(b')\quad\Longleftrightarrow\quad
             h(b'^{-1}b)C=b'^{-1}bC .
$$

Thus $r_B(h)$ is the index in $B$ of the inverse image of the fixed
subgroup of $h$ on $N/C$, intersected with $B$. In particular it is
unchanged on replacing $h$ by $h^{-1}$, even if $h$ does not preserve $B$.

If all $t_h(x)$ for both signs were in $F$, then
$$
 [g(s(x)),s(y)]=s([x,y])= [s(x),g^{-1}(s(y))]
$$
for all $x,y$: the extra factors commute with the section and the
section commutator is central. Applying $g$ to the right-hand
commutator proves that $g$ fixes every $s([x,y])$, contrary to the
hypothesis. Choose an active $t=t_h(x)\notin F$.

If $r_J(g)=r_N(g)$, the two displacement sets for $h$ are equal by
inclusion and finiteness. For any $a\in F$ choose $j\in J$ with
$d_h(j)=d_h(a)$. Then $k=j^{-1}a$ belongs to $F$ and $h(k)=kc$ for
some $c\in C$. Since $s(x)$ commutes with $k$, its image $t s(x)$
commutes with $kc$. As $c$ is central, $t$ commutes with $k$. Modulo
$J$, the elements $k$ and $a$ agree. Thus $[t,F]\le J$, contradicting
(1). This proves strictness.

For the other bound, $s(x)$ centralizes $J$, whence
$$
 [t,j]=[h(s(x)),j]
       =h\big([s(x),h^{-1}(j)]\big)
       =h\big([s(x),h^{-1}(j)j^{-1}]\big).
$$
This depends only on $d_{h^{-1}}(j)$, since $C\le Z(P)$. Its number
of values is at most $r_J(h^{-1})=r_J(g)$, proving (2).

### 2. Why every sufficiently late cover supplies (1)

We use the split coordinates of [Lnc, proof §§1–2](../g20/Lnc_gen.md).
The following details specify the coordinates at successive levels and
check the properties we need, including for arbitrary finite kernels.
In a successor the kernel is $1\times R(P)$, identified with $R(P)$,
and the projection is onto by $y\mapsto(\pi y,c_y)$.

Start at any level of a periodic orbit and iterate forward. After two
steps there is a section killing the centre in its conjugation action:
on $Y=T_Q(P)$ use the automorphisms $(v,b)\mapsto(qvq^{-1},b)$.
They preserve $Y$ because $c_{qvq^{-1}}=c_v$, and pairing with $q$
gives the section of $T_Q(Y)$. In particular the section lifts
$Z(Q)$ into the centre. From now on, given such a section $s$ of $P$,
use the section of $P^+=T_Q(P)$
$$
 s^+(q)=(q,\psi_q),\qquad
 \psi_q(ns(x))=n s(qxq^{-1})\quad(n\in N).
$$
Indeed conjugation on $N$ by $s(x)$, denoted $\alpha_x$, is unchanged
on replacing $x$ by $qxq^{-1}$ since $\alpha$ kills $Q'$. Hence these
are automorphisms, forming an action and again lifting $Z(Q)$ centrally.

Write $N^+=R(P)$, and put
$$
 J^+=\{c_n:n\in N\}\trianglelefteq N^+,\qquad
 F^+=C_{N^+}(s^+(Q)).
$$
Normality holds since relative automorphisms preserve $N$; $J^+\le F^+$
since $\psi_q$ fixes $N$ pointwise. A relative automorphism $u$ has
$u(s(x))=b_u(x)s(x)$ with $b_u(x)\in N$. Commuting with $\psi_q$ for
all $q$ is exactly the condition that $u$ fix $s(Q')$ pointwise.
Indeed $\psi_q u$ and $u\psi_q$ agree on $N$; on $s(x)$, the former
gives $s([q,x])u(s(x))$ and the latter $u(s([q,x]))u(s(x))$.
Thus

$$
              u\notin F^+\quad\Longleftrightarrow\quad
              u\text{ moves some member of }s(Q').                 \tag{3}
$$

For every $y\in Q$, $a_y=c_{s(y)}\psi_y^{-1}$ acts as $\alpha_y$
on $N$ and fixes $s(Q)$ pointwise, hence belongs to $F^+$.
If $u\in Z(N^+)$, its restriction to $N$ commutes with every
$\alpha_y$ by commuting with $a_y$. Applying $u$ to
$s(y)n s(y)^{-1}=\alpha_y(n)$ now gives $b_u(y)\in Z(N)$.
Commuting with all $a_x$ on $s(y)$ shows $\alpha_x(b_u(y))=b_u(y)$.
Comparing $u(s(yz))$ with $u(s(y))u(s(z))$ gives $b_u(yz)=b_u(y)b_u(z)$.
Thus $u$ fixes $s(Q')$ and is in $F^+$ by (3). We have proved
$Z(N^+)\le Z(P^+)$, since $P^+$ is generated by $N^+$ and the section.

Suppose now that the input also has $Z(N)\le Z(P)$, automatic from
the third level on. To prove (1) at the output, let $u\in N^+$ satisfy
$[u,F^+]\le J^+$. In $\operatorname{Aut}P$ we have
$[u,c_{s(y)}]=c_{u(s(y))s(y)^{-1}}\in J^+$, and $[u,a_y]\in J^+$.
Both $\psi_y$ and $c_{s(y)}$ normalize $J^+$ because both preserve $N$.
Hence, working in the normalizer modulo $J^+$ and using
$c_{s(y)}=a_y\psi_y$, we get $[u,\psi_y]\in J^+$. But $[u,\psi_y]$
acts trivially on $N$, since $\psi_y$ does and $u$ preserves $N$.
The only element of $J^+$ acting trivially on $N$ is the identity:
if $c_n$ does, then $n\in Z(N)\le Z(P)$. Consequently $u\in F^+$.
This proves (1) at every level from the fourth onwards.

### 3. A strictly increasing integer along nondirect edges

Index the covers and the chosen sections by $i$, and use $N_i,C_i,J_i,F_i$
as above. Assume all covers are nondirect. Then $F_i\ne N_i$ at every
level with a section, since otherwise multiplication of the section
and kernel gives a direct product over $Q$. For $u\in N_i$ define
$$
          b_i(u)=|\{[u,j]:j\in J_i\}|,\qquad
          b_i=\min_{u\in N_i\setminus F_i} b_i(u).
$$
If $g\in N_{i+1}\setminus F_{i+1}$ then (3) makes it a mover at $i$.
Moreover,
$$
 b_{i+1}(g)
   =|\{[g,c_n]:n\in N_i\}|
   =|\{c_{g(n)n^{-1}}:n\in N_i\}|=r_{N_i}(g),
$$
because $N_i\cap Z(P_i)=C_i$. By (2) we obtain $t\in N_i\setminus F_i$
with
$$
 b_i\le b_i(t)\le r_{J_i}(g)<r_{N_i}(g)=b_{i+1}(g).
$$
Taking the minimum over $g$ proves $b_i<b_{i+1}$ for every $i\ge4$.
This is impossible: $1\le b_i\le |N_i|$, and these orders are bounded
by periodicity. Indeed an isomorphism over $Q$ transports successors
by conjugation on the automorphism coordinate. We need no assertion
that the chosen sections return with the period.

Finally, a direct cover has a direct successor: with the product section
the maps $\psi_q$ are conjugations by $s(q)$, and every relative
automorphism sends $s(q)$ to $s(q)$ times an element of $Z(N)\le Z(P)$
because $s(Q)$ centralizes $N$. Thus all $\psi_q$ commute with the
relative automorphisms. This gives directness at the successor, and by
periodicity at every level once it occurs anywhere. The contradiction
therefore proves the claim.

### Lean interface

The local contradiction can avoid minimum-choice API. Use
`π : P →* Q`, `s : Q →* P`, `Function.Surjective π`,
`Function.LeftInverse π s`, `N := π.ker`, `Subgroup.center`,
`Subgroup.centralizer`, `MulAut`, `MulAut.conj`, `Subgroup.Normal`,
`QuotientGroup.mk'` and `Set.image` with `Set.ncard` (or `Finset.image`
and `Finset.card` after `classical`). In an alleged bounded nondirect
tail choose a mover at a level more than the order bound past the
fourth. Applying (2) backwards that many times gives a strictly
decreasing sequence of positive naturals starting at most at the bound,
hence `False`. The hypotheses need only finite groups, a bounded tail,
and `∀ x y : Q, x*y*x⁻¹*y⁻¹ ∈ Subgroup.center Q`. This is an
obstruction lemma, not a claim that `Skeleton.lean` has been changed.

## Computational checks

GAP 4.16.1; run from `g21` with `timeout -s KILL 900` **inside** the
Cygwin shell for each script. All reported runs start with
`ScreenSelfTest()` from `../screenlib.g`. The proof above is independent
of these computations. Two exploratory image-first enumeration attempts
(2 and 4) hit the time limit; the completed screens 5 and 7 replace
them by enumerating the fixed subgroups first.

**All-cover screening by necessary conditions.** [Check 5](Lnp2_check5.g)
([output](Lnp2_check5.out)) covers every surjection of a $2$-group of
order at most $256$ or a $3$-group of order at most $729$ to a
nonabelian $Q$ of order $p^3$ or $p^4$. It screens *families of covers*
by their possible kernel and fixed subgroup, not a separate call to
`AutomorphismGroup(P)` for each epimorphism. Here is why the pruning
is exhaustive, without using the strict inequality to conclude the test:

* For the seven class-three bases use the earlier
  [N3, §§1–3](../g18/N3_gen.md) necessary kernel bound
  $p^{2d(Q)^2+1}$ on a nondirect periodic component. The maximal kernel
  here is $p^{e-4}$ for $e=8,6$ respectively, far below that bound.
* The other sixteen bases have $Q/Z(Q)\cong C_p^2$ (checked separately
  for every base). By [Lnc §§1–2,4](../g20/Lnc_gen.md), in the canonical
  coordinates on a periodic nondirect component the action fixes $Z(N)$,
  has kernel $D\ge Z(Q)$ with $|Q:D|\ge p^2$, is faithful modulo $D$
  in $\operatorname{Out}N$, and $\exp Z(N)>\exp(Q/Q')\ge p$.
  Thus $D=Z(Q)$.
* In these coordinates $|F:Z(N)|\ge p^2$: at an output the map
  $y\mapsto a_y\in F^+$ is a homomorphism because on the kernel it
  acts by $\alpha_y$ and it fixes the section. If $a_y\in Z(N^+)$,
  the same normalizer argument as in §2 gives $[u,\psi_y]=1$ for all
  $u\in N^+$, so $y\in D$ at the output. Here we use the constant
  outer kernel of Lnc: starting with its periodic coordinates, the
  canonical outputs still have section action kernel $D$ by its (5).
  Since $F<N$, the index $|N:Z(N)|$ is at least $p^3$.
* Enumerate **all** kernel isomorphism types up to the order bound.
  In the only surviving case $|N:Z(N)|=p^3$, so $F$ is maximal.
  Enumerate every maximal subgroup containing $Z(N)$. Check
  $C_N(F)\le F$ by (1), and then that the pointwise stabilizer of
  $F$ in $\operatorname{Aut}N$ has image in $\operatorname{Out}N$ of
  order divisible by $p^2$, necessary because it contains the action.

| $p$ | $\lvert Q\rvert$ | kernel types | long centre | index test | possible maximal $F$ | stabilizers passing |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 8 | 74 | 28 | 3 | 9 | 0 |
| 2 | 16 | 23 | 9 | 0 | 0 | 0 |
| 3 | 27 | 9 | 3 | 0 | 0 | 0 |
| 3 | 81 | 4 | 1 | 0 | 0 | 0 |

**Independent action screen without the long-centre filter.**
[Check 7](Lnp2_check7.g) ([output](Lnp2_check7.out)) drops the
central-exponent condition altogether until after all actions have been
eliminated. Since $|N:Z(N)|\le p^4$, all possible $F$ are maximal or
maximal in a maximal subgroup (every maximal subgroup in a finite
$p$-group has index $p$). For each $F$ passing the size and centralizer
tests, let $B$ be its pointwise stabilizer in $\operatorname{Aut}N$.
In a Sylow $p$-subgroup of $B$, try all commuting pairs of independent
order-$p$ automorphisms generating an image disjoint from
$\operatorname{Inn}N$. Every admissible action image is conjugate in
$B$ to one of these, by Sylow conjugacy. Check its common fixed subgroup
is exactly $F$, and that its commutator subgroup with $N$ is abelian
and fixed pointwise (Lnc §1, equation (3) and the shear calculation).
Finally, the homomorphism $y\mapsto a_y$ above kills $Z(Q)$ and
is injective modulo $Z(N^+)$ on $Q/Z(Q)$. So $F$ must itself contain
a commuting pair of order-$p$ elements independent modulo $Z(N)$.
At $p=2$ through order $32$ for $N$, the counts were $312$ possible
$F$, $241$ passing the centralizer test, $113$ passing the image-order
test, $68$ distinct images within the chosen Sylows with exactly these
fixed subgroups, all $68$ passing the commutator test, **none** passing
the internal pair test. At $p=3$ no kernel reached the first index
threshold. This is another full family screen for the class-two rows.

As an additional raw census, [check 1](Lnp2_check1.g)
([output](Lnp2_check1.out)) counts the normal kernels separately for
every catalogue source through order $128$ at $2$ and $729$ at $3$,
counting each kernel once regardless of quotient labelling. At order
$128$ there were $12097$ kernels with nonabelian quotient of order $8$,
and $24454+1669$ with nonabelian quotient of order $16$ (classes two
and three respectively). At $729$ the analogous counts were $3013$
and $3409+958$. The raw enumeration does not include order $256$;
the family screen above does.

**Positive and negative local controls.** [Check 3](Lnp2_check3.g)
([output](Lnp2_check3.out)) constructs actual automorphisms moving
the derived lift over $D_8$, with $J=1$. In the positive case
$N=D_8^4$, with involutory generators $x_i,y_i$ of the four factors.
The first base involution multiplies $y_j$ by the product of the
central commutators selected by column $j$ of the matrix below; the
second acts likewise on $x_j$. The other generators are fixed.
$$
 \begin{pmatrix}
 0&1&0&1\\1&1&1&0\\0&1&0&1\\1&0&1&1
 \end{pmatrix}.
$$
The tested automorphism cycles the kernel factors and multiplies each
section generator by its diagonal kernel copy. GAP checks the map,
its bijectivity and its effect on the quotient and derived lift.
Here $|P|=32768$, $|F|=256$, $C_N(F)\le F$ and (2) reads
$1\le1<64$. The negative control has $N=D_8\times C_2$, action by
the commutator pairing into the extra $C_2$, and fails (1). It has
a mover with $r_N=1$, so omitting (1) would give a false statement.

**Successor coordinates.** [Check 6](Lnp2_check6.g)
([output](Lnp2_check6.out)) constructs the relative groups as actual
automorphisms and the $\psi_q$ by generator images. It compares (3)
element by element, checks $J\le F$ and the output centre on six
inputs, and additionally (1) and the active-rank identity on the two
central twists where the kernel centre is central in the input. For
each twist over $D_8,Q_8$ the orders $(|P|,|R|,|J^+|,|F^+|)$ are
$(128,512,4,256)$; all $256$ movers have commutator-set size one.
The other four controls use cyclic kernels with a nontrivial action
over both nonabelian groups of orders $8$ and $27$; no derived lift
moves there.

## Relevance

By [U2(C)](../g19/U2_gen.md) an NDL would produce a genuine
nonconstant finite automorphism cycle. This rules out that entire
route for class-two quotients, including both nonabelian bases of
order $p^3$ at every prime. Combined with the obvious direct
successor for an abelian base, **any remaining NDL must have base
class at least three**. In that setting $qvq^{-1}$ need not induce
the same inner automorphism as $v$ on $Q$; the canonical section
used in the proof is not available by the same argument. The
general `L_nondirect` leaf is not asserted here.
