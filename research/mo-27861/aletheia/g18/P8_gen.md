# P8 — The minimum-order edge at 2048

## Claim

In every periodic sequence of **finite 2-groups** satisfying
$G_{i+1}\cong\operatorname{Aut}(G_i)$ that is nonconstant up to
isomorphism, every member has order at least
$2^{12}=4096$. The new exclusion is a minimum of 2048. Neither the period
nor the orders of the other members are bounded in advance. This is a
computer-assisted result.

## Proof

### 1. Selecting the edge

By [P7](../g17/P7_gen.md) it suffices to exclude minimum order 2048.
If orders vary choose an edge entering the minimum from a larger group.
Otherwise take as source a member of largest centre order. Use base-two
logarithms and put

$$
A=\operatorname{Aut}P,\quad |A|=2^{11},\quad Z=Z(P),\quad E=\exp Z,
\quad I=P/Z=\operatorname{Inn}P,\quad C=Z(I),\quad J=I/C,
\quad W=I/I',\quad V=J/J'.
$$
$$
m=\log|I|,\quad n=\log|Z|,\quad u=\log|C|,\quad v=\log|J|=m-u,
\quad o=11-m,\quad d=d(I),\quad r=d(Z).
$$

Here $d(G)$ is the minimum generator number. Use $[x,y]=x^{-1}y^{-1}xy$.
By [P3 §1](../g14/P3_gen.md), $E$ is constant on the cycle and
$\exp(Z(G)\cap\Phi(G))=E\le\exp(G/G')$ at each member. The selection
meets the local hypotheses of [P2 (C)](../g13/P2_gen.md), as in P7 §1:
$P$ has class at least three, $d,v,n\ge2$, $o\le n$, and $o=n$ implies
$|Z(A)|\le |Z|$. Webb's centre-fixing version of Gaschütz's theorem
([Fernández-Alcober–Thillaisundaram, Thm 3.3](https://arxiv.org/pdf/1508.00725))
gives $o\ge1$, so $3\le m\le10$. For $m\le4$, $o=n$ by
[Davitt's main theorem](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/on-the-automorphism-group-of-a-finite-pgroup-with-a-small-central-quotient/1DC21147C813BA83952DD42A3AFAA27A).

### 2. The elementary-centre endpoint

Suppose $E=2$ and write $F=\Phi(P), B=Z_2(P), L=Z_3(P)$,
$s=\log|L:B|$, $a=\log|P:L|$. The elementary argument of P3 §1
applies [P1 §§1–5](../g12/P1_gen.md) to exactly this edge, using only
the outer bound and centre tie-break. In particular $Z\le B\le F$,
$d(P)=d$, $r=n\ge2$, $C$ is elementary of rank $u\ge r(d-1)+1$,
$s\ge2$, $a\ge3$, and

$$
11=u+o+s+a\ge rd+5.
$$

The case $d=3,r=2$ has $s\ge5$ by P1 (1), impossible. Thus $d=2$
and $r=2$ or $3$. Put $b=\log|F:ZF^2[F,P]|$. Since $I$ has two
generators and noncyclic centre, $b\ge2$ by the observation and proof
in P3 §1 applied to $I$ (the indicated Frattini quotient is nonzero
by nilpotence). P1 (5) with its parameter $D=Z$ gives a subgroup
fixing $P/F$ and $Z$ pointwise of log-order at least $2u+rb-r$.
Its intersection with $I$ has log-order at most $u+s$ because it acts
trivially modulo $B$. Hence $u+r\le s+o\le8-u$. This forces $r=2$,
$u=3$, $s+o=5$, $a=3$ and equality in the subgroup estimate.
Together with $I$ this subgroup generates $A$, so all four independent
shifts $P/F\to Z$ are central in $A$ by conjugation. Thus $o=2=n$
is impossible. Now $o=1$ and $s=4$.

But $J=P/B$ is two-generated, $Z(J)=L/B$ is elementary of rank four
(P1 §4), and $J/Z(J)$ is nonabelian of order eight. The centre of a
nonabelian two-generator group of prime-power order lies in its Frattini
subgroup: otherwise one basis generator could be chosen central.
Thus lifts of two standard generators of $D_8$ or $Q_8$ generate $J$.
These quotients have three defining relations
$x^4=1,\ y^2=x^{2i},\ x^y=x^{-1}$ for $i=0,1$, respectively (collect
normal forms). Their lifts normally generate the kernel and, being
central, generate it as a group. This contradicts rank four. Hence $E\ge4$.

### 3. Numerical and marking filters

Write $T=C_A(I)$ for the kernel on $I$ and $X$ for the kernel on both
$I$ and $Z$. Then $T\cap I=C\le X$ and $X\cong\operatorname{Hom}(W,Z)$
by central shifts. In particular $C$ embeds in that Hom group via
$c\mapsto\chi_c$, where $\chi_c(x)=[\widetilde c,\widetilde x]$
in $P$, with arbitrary lifts. For abelian types use descending **orders**
of cyclic factors. Let $W_0$ be $W$ with largest order raised if needed
to $E$. Set $h=\log|\operatorname{Hom}(W,Z)|$ and
$t_0=\log|\operatorname{Hom}(W_0,Z)|$. Use the following tests:

* $h<n+u$, $n+1\le t_0\le\log|T|\le u+o=11-v$, so $n\le8$;
  $t_0-h<o$.
* If $Z$ is cyclic then $\exp W\ge4$, $Z\le\Phi(P)$, and
  $t_0=11-v$ is impossible when $n=o$.
* If $h=11-v$, or if $Z$ is cyclic and $t_0=11-v$, then
  $\exp(C\cap\Phi(I))\ge E$. Call this the **Frattini test**.
  If $o=1$ we always have $\exp C\ge E$: either the Frattini test
  applies or $h=u$ and $C=X$ with $\exp W\ge E$.

These are [P7 §1](../g17/P7_gen.md), with the log target changed
from 10 to 11: the proofs there depend only on the displayed edge
hypotheses, not the numerical cutoff. In particular the count
$t_0\le\log|T|$ is the direct-factor-safe inequality P7 (D), not an
assumption of pure nonabelianness; $t_0-h<o$ follows from Webb on
restricting to $Z$. The Frattini test uses $A=IT$ in those equality
cases, $\Phi(A)=\Phi(I)\Phi(T)$ and the exponent condition at $A$.

Here is the extension procedure used twice below. For a quotient $Q$
and abelian kernel $D$, let $M=M(Q)$ be the Schur multiplier.
In a Schur cover, evaluate the commutators of lifts of $b\in Z(Q)$
with lifts of generators. A map $\lambda:M\to D$ is **good** when
these commutator characters after $\lambda$ separate the elements of
$Z(Q)$, equivalently every nonidentity central involution gives a
nonzero row. Write $R$ for the number of good maps, $H=|\operatorname{Hom}(Q,D)|$
and $S=|\operatorname{Aut}Q||\operatorname{Aut}D|$. With **exact** centre
$D$, there are $HR$ marked extensions, and for the abstract group
associated to an orbit of length $b$ under the two automorphism groups,
its automorphism order is $HS/b$. Indeed, for a free presentation
$Q=F_0/N$, the relation group $N/[F_0,N]$ is the direct sum of the
multiplier (Hopf formula) and the free lattice of abelian relations.
Mapping it into $D$ gives the extension by central pushout; generator
changes by central elements identify precisely the maps differing by
restrictions from $F_0$. Goodness expresses that no central element of
the quotient other than 1 lifts centrally. The kernel of the action
of the extension automorphisms on both markings has size $H$, and its
image is the marking stabilizer. See [P7 §3](../g17/P7_gen.md) and
[P5 §§1–2](../g16/P5_gen.md) for the full construction, including the
action on matrices. Thus for $(Q,D)=(I,Z)$ we require

$$
  \exp M(I)\ge\exp C,\qquad S\le2048R<2048|\operatorname{Hom}(M(I),Z)|.
$$

The zero map is not good. Counts $R$ are by subspace Möbius inversion
on the kernel on $\Omega_1 Z(Q)$, exactly as in P7 §3.

For $3\le m\le8$ the computation below gives 59 pairs after these
filters. Eight have $m=7$, $Z=(8,2)$, $W=(4,2,2)$, $C=(2,2,2,2)$.
They have $n=o$, $v+t_0=11$, hence $A=IT$. Here $\Omega_1Z\le\Phi(P)$:
otherwise $P=H_0\times C_2$ by a maximal subgroup avoiding a central
involution. The two shears and diagonal automorphisms as in P7 §4
give $|A|\ge 2^{m+1}2^d 2=2^{12}$ by Webb on $H_0$ and $d(H_0)\ge d$.
An element of order eight in $Z\cap\Phi(P)$ together with $\Omega_1Z$
generates $Z$, so $A=IT$ acts trivially on $P/\Phi(P)$. It fixes some
central involution by the 2-group orbit count. Shifts to this line give
rank at least three in $Z(A)$, hence $|Z(A)|\ge 8\cdot4>16$ by its
exponent, a contradiction. The other 51 pairs yield 56,504 marked
classes, 3,647 abstract types, all with at least 4096 automorphisms.

### 4. Two large quotient orders: reduction to smaller groups

Now $m=9$ or $10$. We use no catalogue of order 512 or 1024. We first
bound the invariants and then use the extension procedure on $(J,C)$
before applying it to $(I,Z)$. In this range $P$ has no abelian
direct factor: a cyclic factor of order $2^a$ would give
$|A|\ge2^{m+1}2^{a-1}2^2 2$ by the same two shears and Webb.
Consequently $|T|=|\operatorname{Hom}(P/P',Z)|$ by the purely nonabelian
argument of [O2 §2](../g10/O2_gen.md). In fact $Z\le\Phi(P)$:
otherwise the extra generator contributes at least $r$ to
$\log|T|-h<o\le2$, forcing cyclic $Z$, already dealt with in §3.
We identify the Frattini vector spaces of $P$ and $I$.

By Müller's theorem (Singh–Garg, [*A direct proof of Müller's result
on automorphisms of finite p-groups*](https://doi.org/10.1007/s00013-022-01792-4),
also used in P1 §1), the kernel on this space contains a noninner
automorphism, since the class is at least three. Thus the image has
order at most two. If $n=o$, necessarily $Z=C_4$ and $Z(A)$ is cyclic
by exponent and tie-break. The fixed space on the shifts to the central
involution has dimension at least $\lceil d/2\rceil$ since the square
of the difference from identity of a binary involution vanishes. These
fixed shifts are central, so $d=2$.

Put $\delta=11-v-t_0$. The action on $I$ modulo inner automorphisms has
order at most $2^\delta$ since its kernel in $A$ is $IT$.
For cyclic $Z$, let $f=d(C)$ and $\ell=f-1$. The following arguments
use the transvections of [P7 §2](../g17/P7_gen.md). For $b\in\Omega_1 C$
write $\chi_b=z^{\theta_b}$ with $z$ the involution of $Z$ and $\theta_b$
a binary character. The map $b\mapsto\tilde b^2 Z^2$ is linear:
cross commutators belong to $\langle z\rangle\le Z^2$. Its kernel $D$
has dimension at least $\ell$. For $b\in D$ take a lift $y$ with $y^2=z$.
Then $x\mapsto xy^{\theta_b(x)}$ is an automorphism: $x$ inverts $y$
when the bit is one, otherwise centralizes it, and the kernel of the
character is fixed pointwise.

If $\ell\ge2$, or $\delta=0$, or $o=1$, then $D\le\Phi(I)$.
In the last two cases the action on the Frattini space is trivial;
in the first, a proper intersection would give at least two distinct
nonidentity transvections there, distinguished by their kernels. The
displacements on $I$ now compose additively. On any $\ell$-space in
$D$ they span the symmetric binary matrices of dimension
$s_0=\ell(\ell+1)/2$, using the corresponding independent $\theta_b$
as coordinate functionals: the matrices $ww^{\mathsf T}$ span by
basis vectors and pair sums. Thus $s_0\le11-t_0$. If equality holds,
all inner automorphisms of $I$ belong to this elementary group, so
$J$ is elementary abelian.

Write $K=C\cap I'$, $k=\log|K|$, $j=d(J)$ and $s=d(Z(J))$.
At least $s_0-\delta$ dimensions of this matrix space act by inner
automorphisms of $I$. Their conjugators modulo $C$ lie in
$\Omega_1 Z(J)$, so $s\ge s_0-\delta$. Their displacement images
lie in $\Omega_1K\cap\Phi(I)$. If $a$ is least nonnegative with
$a(a+1)/2\ge s_0-\delta$, these images together span at least $a$
dimensions, since symmetric matrices with images inside a fixed
$b$-space have dimension at most $b(b+1)/2$ by change of basis.
In particular $a\le k,d(M(J)),j$: $K$ is an image of $M(J)$, and
its commutator characters kill $C$ since lifts from $P'Z$ centralize
the lifts of $C$. Use $a=0$ when not applying the transvection test.

When $\delta=0$, choose conjugators $y_b\in I$ for all the individual
transvections of the chosen $\ell$-space; let $H$ be generated by them
and $C$. Then $|H:C|=2^{s_0}$, and all the corresponding $\theta_b$
kill $H$: commutators of conjugators with distinct outputs lie in the
intersection of distinct lines, and self-commutators vanish. Thus
$v\ge s_0+\ell$ and $\exp V\le 2^{v-s_0-\ell+2}$, since $J/(H/C)$
has an elementary quotient of rank $\ell$ and $H/C$ has exponent at
most two (the bound is automatic for $\ell=0$). Also for $y\in H$,

$$
 [y,I]\le D,\qquad
 \theta_{[y,x]}(t)=\theta_{[y,t]}(x) \quad(x,t\in I).                  \tag{1}
$$

This holds for each generator by the symmetric matrices and extends
by centrality. More generally (1) holds for any conjugator whose action
is given by such a symmetric matrix.

### 5. Additional invariant tests

The abelian type of $W$ has order at most $2^{m-1}$. If $v=2$, then
$I/C=C_2^2$ gives $|I'|=2$ by the alternating commutator, so
$|W|=2^{m-1}$. When $d=2$, $C\le\Phi(I)$, hence
$u\le\log|W^2|+m-\log|W|$. Together with §3 and the symmetric dimension
test this is `P8_check_profiles.g`. Its output gives $d\le4$ for
both orders and $2\le v\le7$ for $m=9$, $2\le v\le8$ for $m=10$.

For each possible $J$ of order $2^v$ with $j\le d$ use

$$
 K\cong\operatorname{im}(M(J)\to C),\qquad C/K\hookrightarrow W,
 \qquad W/(C/K)\cong V,\qquad k=u+\log|V|-\log|W|.
$$

The first equality follows by restricting the relation map to the
commutator relators in Hopf's formula. Thus $K\ne1$ by normality of
$I'\ne1$ in a 2-group. Its type embeds in $C$, $M(J)$ and
$\operatorname{Hom}(V,Z)$. Commutators in $I$ give
$Z(J)\hookrightarrow\operatorname{Hom}(V,K)$. We require these
embeddings, allowing every possible type of $K$ of the specified order.
In particular $\exp Z(J)\le\min(2^k,\exp C,\exp V)$.
Also $d(C)\le d(K)+d$, $d\le j+d(C)$, and $W$ is a quotient of
the product of $C$ with cyclic factors of orders $b_i\exp C$, where
$(b_i)$ is the type of $V$, by lifting generators. All abelian
embedding and quotient tests compare descending cyclic orders termwise
(apply the involution rank inequalities to power subgroups).
These are the tests of `P8_check_j.g`.

`P8_check_filter.g` adds the following to some batches, together with
the $J$-dependent symmetric tests above:

1. The alternating commutator on lifts of $C$ factors through $C/K$.
   If that quotient is cyclic, $C$ embeds in $\operatorname{Hom}(V,Z)$.
   This applies if $u-k\le1$, $C$ is cyclic, or $d=j$ and the second
   factor of $W$ has order two: in the last case $C/K\le W^2$ is cyclic.
   If $C$ has second cyclic order two, the character of a first generator
   has restriction to $C$ of order at most two, so $\exp C\le2\exp V$.
2. Under the Frattini test take $c\in C\cap\Phi(I)$ of order $E$;
   the embedding forces $\exp C=E$. Such $c$ is a cyclic direct summand
   generator. On a complementary factor of order $b$, $\chi_c$ has
   order at most $b/2$ by alternation, since the character in the other
   direction is evaluated at an element of $\Phi(I)$. Hence
   $E\le\exp V$ if $C$ is cyclic or has second order two, and otherwise
   $E\le(\exp V)c_2/2$ for second order $c_2$.
3. If such $c$ exists and $W$ has only one long factor (order $>2$),
   take $x$ lifting its generator. Then $c=x^{2i}b$ with $b\in I'$
   and $[\tilde b,\tilde x]$ has order $E$. So $b$ has order at least
   $E$ in $I$, since its lift commutes with $\tilde x$ modulo $Z$.
   If $|I'|=E$, then $P'Z$ is abelian generated by $\tilde b$ and $Z$,
   and conjugations on it commute. Thus if $\tilde b^g=\tilde b^a z_0$
   with $z_0\in Z$, commuting with conjugation by $\tilde x$ gives
   $a\equiv1\bmod E$. This makes $I'\le C$. But in class two commutators
   factor through $W$ and have exponent at most two with just one long
   factor. This also rules out abelian $J$. Thus $|I'|>E$ and $J$ is
   nonabelian. The same test applies when $d=j$ and $\exp C=E$,
   since then $C\le\Phi(I)$.
4. Put $F=\Phi(P)$, let $B_0$ be the preimage of
   $\Omega_1 C\cap\Phi(I)$, and set $b_0=\log|B_0:Z|$,
   $L_0=\Phi(I)/[\Phi(I),I]$, $g=\log|\operatorname{Hom}(L_0,Z)|$.
   We have $b_0\ge\max(a,d(C)-d+j)$ by projecting to the Frattini space.
   As $[B_0,P]\le\Omega_1 Z$, $B_0$ centralizes $F$ and is abelian.
   Apply the presentation argument of P1 §3: shift the $d$ generators
   by arbitrary elements of $B_0$ and correct $F$ by any homomorphism
   $L_0\to Z$. The conjugation relations are automatic; the square
   relations give $d$ homomorphism equations into $Z$, and the basic
   commutator relations give $\binom d2$ equations into $\Omega_1 Z$
   since $I'/[\Phi(I),I]$ is elementary. The assignments satisfying
   them are automorphisms (invertible on $F$ and identity modulo it);
   they form a subgroup by composition since $B_0$ is characteristic
   and $Z$ fixed. Their log-order is at least $d b_0+g-r\binom d2$.
   Their kernel on $I$ lies in $X$, and their inner actions on $I$
   have conjugators modulo $C$ in $\Omega_1 Z(J)$, by the displacement
   condition. Hence

   $$
   d b_0+g-r\binom d2\le h+s+\delta.
   $$

   Use $g\ge\log|\operatorname{Hom}(W^2,Z)|$ via the quotient,
   increasing the bound by one if $\exp W\le E$: the nonzero kernel
   $I'/[\Phi(I),I]$ is elementary, so $\exp L_0\le\exp W$ and
   the top factor of $Z$ detects the increased order. Nonvanishing
   follows since modulo $\gamma_3(I)$ the derived subgroup is nontrivial
   and $[\Phi(I),I]$ maps into its squares. For $d=2$ and noncyclic
   $C$, also $g\ge2r$ by the P3 §1 observation used in §2 above.

### 6. Constraints on the commutator rows for $(J,C)$

For an exact-centre extension $I$ of $J$ by $C$, record, for each
nonidentity central involution of $J$, the commutators of its lift
in $I$ with the chosen generators. This is a map $V\to\Omega_1 C$,
depending only on the multiplier map, not on the abelian relation
parameters. Record a rank-one map as $(b,\theta)$ for the map
$x\mapsto b^{\theta(x)}$. Use binary coordinates on involutions.
For cyclic $Z$ and $\delta=0$, §4 requires a rank-one map if $\ell\ge1$,
and when $\ell\ge2$ requires three rows

$$
 (b,\alpha),\qquad (b',\alpha'),\qquad(b+b',\alpha+\alpha'),
$$

with distinct first and distinct second components. These come from
two independent elements of $D$ and their sum. The characters in
question kill $C$ since the transvections are inner on $I$.

Here is a stronger test used by `P8_check_pattern.g`. Suppose
$Z=C_4$, $W=(w,2,\ldots,2)$, $w\ge8$, and $C=(4,2,\ldots,2)$.
Take $c$ of order four in $C$, $b=c^2$, and let $\lambda$ be parity
on the long factor of $W$. Then $\theta_b=\lambda$ by injectivity
of the commutator character and the unique long factor. Let $x$
lift the long generator, $x_i$ the short generators, and $y$ lift $c$
in $P$. There are the following additional shifts:

* Always there is a shift inducing $b\lambda$ on $I$ (notation for
  the displacement). Shift $x$ by $y^2$, and leave all $x_i$ fixed.
* If $b\in D$, one can shift $x$ by $y$ and the $x_i$
  by $v_0^{\epsilon_i}$, where $[y,x_i]=z^{\epsilon_i}$ with $z$ the
  involution of $Z$, and $v_0$ lifts $b$ with $v_0^2=1$.

Both constructions fix $P'Z$ pointwise. Indeed the shifts are crossed
homomorphisms on $W=P/(P'Z)$ into $\langle y,Z\rangle$ under
conjugation; the action factors through $W$ since $[y,P]\le Z$.
For a generator $t$ shifted by $a$, the power equation at order $q$
is $a^q[a,t]^{\binom q2}=1$. In the first construction this holds
since $|y^2|\mid 8$ and $[y^2,x]$ has order two. In the second,
$y^4\in Z^2$ gives $y^8=1$, $4\mid\binom w2$, and $v_0$ centralizes
the short generators. The commuting-generator equations require
$[a,t']=[a',t]$ for shifts $a,a'$ of $t,t'$; these hold since
$[v_0,x]=z$, and since all other relevant commutators are trivial.
These are all the relations of $W$, so the crossed homomorphism
exists (equivalently, use the semidirect product). The resulting
endomorphisms are invertible on $P/\Phi(P)$: $b$ is a square and
$\lambda(c)=0$ by alternation, so even the shift by $c$ there is
unipotent. Burnside's basis theorem gives automorphisms.

Thus when $\delta=0$, the rank-one row $(b,\lambda)$ is required.
In the coordinates of $C$, $b$ is the involution of the unique long
factor. In $V$, $\lambda$ is parity on its unique long factor:
$V$ is a quotient of $W$ and $\exp V\ge4$ by §5(2). If $K$ is
elementary, then $b\notin D$, since the second construction would
give an inner action on $I$ with displacement $c\notin K$. Thus
$D$ has dimension $f-1$, and its nonzero rank-one outputs together
with $b$ number at least $f$. In fact all these inner actions
generate a group of dimension $1+f(f-1)/2$: the $b$-output is
independent of the outputs in $D$. The argument of §4 with distinct
output lines shows that the conjugators and $C$ lie in the common
kernel of all $f$ independent characters. Therefore

$$
 v\ \ge\ 1+f(f-1)/2+f. \tag{2}
$$

In particular if $m=10$, $C=(4,2,2)$, $K$ elementary and $d=4$,
then $h=5$, $\delta=0$ and (2) contradicts $v=6$.

The remaining optional `P8_DEEP` test is restricted to $m=10$,
$C=(4,2,2)$, $K$ elementary, $d=j=3$ in the same long-factor setting.
For the profiles surviving §5 and $k\le3$, the inventory check below
gives only $V=(4,2,2)$, $s=3$, $w=8$ or $16$. We show neither is
possible. Here $C\le\Phi(I)$, $o=1$, $T=X=C$, $\delta=1$. In
particular at most one binary dimension of the shifts on $I$ can
be lost on intersecting with inner automorphisms.

For $w=16$ there is a shift by a generator $c$ of order four even
without $b\in D$. Since $C=X$, we may choose $c$ so that $\chi_c$
vanishes on the short generators and has order four on $x$. The
choice does not change $b$. Shift only $x$ by $y$; the power equation
holds since $y^{16}=1$ and $4\mid\binom{16}2$. For either $w=16$
or $b\in D$ the shift by $c$ is not inner on $I$. All the shifts
from $D$ and $b\lambda$ must then be inner on $I$: otherwise the
product of one noninner such shift with the shift by $c$ would be inner, but its
displacement on $x$ still has order four, impossible in $K$.
Here the displacements add because $C\le\Phi(I)$ and the induced
shifts fix $C$. For $w=16$, $C/K$
has order four and equals the kernel of $W\to V$, which is cyclic
of order four (the fourth powers of $W$). Hence $b\notin K$,
contradicting the inner shift $b\lambda$.

For $w=8$, $K=\Omega_1 C$ by order. When $b\in D$ we have at least
three inner dimensions from $D$, as just proved. If $b\notin D$,
the three dimensions from $D$ together with $b\lambda$ give four
dimensions before intersecting, hence at least three inner ones again.
The conjugators for the three inner dimensions centralize lifts of
$K$ in $P$. Indeed every shift
used here fixes $P'Z$, as does the difference between it and a lift
of the same inner action, which belongs to $X$. The three characters
from $\Omega_1 C$ span the dual of $I/\Phi(I)$, so these conjugators
lie in $\Phi(I)$. They generate, together with $C$, a subgroup of
order at least $2^{4+3}=|\Phi(I)|$. Hence $[\Phi(I),I]\le K$,
$|L_0|\ge16$ and $\exp L_0\le8$ by §5(4). Thus $g\ge3$ (even a
factor of order eight contributes two and there must be a further
factor in that case). Now §5(4) gives $9+3-3\le4+3+1$, impossible.

### 7. Five large second-quotient rows omitted from the lifting loop

The audit below isolates exactly the following rows after §§3–5.
Here every row has $m=10$, $Z=C_4$, $d=j=4$, $C\le\Phi(I)$,
$h=u+1$, $A=IX$ and $\delta=0$. The identifier of $J$ is the
SmallGroups pair. Each parenthesis gives cyclic orders, not logarithms.

| JROW number | $J$ | $C$ | possible $W$ |
|---|---|---|---|
|355, 359|[32,46], [32,47]|(4,4,2)|(4,4,2,2), (8,4,2,2)|
|936, 937|[64,193], [64,194]|(4,2,2)|(8,2,2,2), (16,2,2,2)|
|938|[64,195]|(4,2,2)|(4,2,2,2), (8,2,2,2), (16,2,2,2)|

**355 and 359.** Here $V=C_2^4$, $|J'|=2$, and $\ell=2$. The
subgroup $H$ in §4, using a plane $D_0\le D$, has $|H:C|=8$,
$|I:H|=4$ and contains the kernel of $I\to J$; $I/H=C_2^2$ by
the two independent characters. In fact $H/C=Z(J)$ by the recorded
centre order, so $I'\le H$. Pick $p,q$ lifting a basis of $I/H$ and
set $a=[p,q]$. Then $[H,I]=D_0$ by the output lines of the
transvections. Modulo $D_0$ the subgroup $H$ is central and $a$ lies
in $H$, so $I'=\langle a,D_0\rangle$, $a^2\in D_0$ by $p^2\in H$.
As $a$ maps onto the nontrivial generator of $J'$, we obtain
$K=I'\cap C=D_0$. In particular $|W|=128$.

For every $c\in C$, $\theta_{c^2}$ vanishes on $H$ (extend $\theta$
by zero at the identity). To see this, a lift of each conjugator
defining $H$ acts on $P$ by the corresponding shift of §4 up to a
factor in $T=X$. The shift fixes every lift of $c$ since $c\in\Phi(I)$,
and an $X$-displacement on such a lift is in $Z^2$. Squaring kills
it. Conjugation by lifts of $C$ itself also belongs to $X$.
Thus both $C^2$ and $D_0$ map into the two-dimensional space of
characters of $I/H$. Injectivity forces $C^2=D_0=K$. But $W^2$
lies in $C/K$ since $V$ is elementary. This forces $\exp W\le4$,
contradicting the only type of order 128.

**936–938.** Here $V=(4,2,2,2)$ and $C/K\le W^2$ has index
$|V|$ in $W$. If $\exp W=8$ or $16$, the kernel of $W\to V$
is $W^4$ by order. For exponent 16 this gives a cyclic quotient
$C/K$ of order four, so $K$ is elementary and (2) applies. For
exponent 8 the kernel has order two, and $K$ is elementary for
936 and 937 by the recorded elementary multiplier $M(J)$, so again
(2) applies. For **all** types of 938 we have $s=3$ and
$\Phi(J)\le\Omega_1 Z(J)$ (checked below). The subgroup of §4 from
a plane $D_0\le D$ has $H/C=\Omega_1 Z(J)$ by order, so
$\Phi(I)\le H$ and $[\Phi(I),I]\le D_0$. Hence $|L_0|\ge16$.
For $W$ of exponent four, $\exp L_0\le4$, giving $g\ge4$, and
for exponent eight $g\ge3$ as in §6. Both contradict §5(4), which
requires $12+g-6\le5+3$. This disposes of every case in the table.

### 8. Finishing the two extension enumerations

For the other second-quotient rows, enumerate exact-centre marked
extensions of $J$ by $C$ up to the two changes of marking. The
presentation, action and pushout are those of [P5](../g16/P5_gen.md).
In particular the matrix of a marked extension has a **head** giving
the map on $M(J)$, and a **tail** giving the abelian relation
parameters, one row per factor of $V$. For a cyclic factor of order
$d_i$ of $V$ and a cyclic factor of order $c_j$ of $C$, that tail
entry runs modulo $\gcd(d_i,c_j)$ because the lift of a generator can
be changed by an arbitrary central element. The Smith computation of
$W$ imposes the head images as zero in $C$, the power relations for
the generators of $V$ with the tail entries as central corrections,
and the orders of $C$. Reversing all tail signs gives the same type.
It is checked again on the actual group whenever constructed.

In the staged version one first enumerates good heads. The marking
generators act in block form on a head $M$ and tail $N$ by

$$
 (M,N)\longmapsto (B M U,\ (L M+D' N)U)
$$

with the coordinate reductions just described, because the multiplier
is characteristic in the relation group (its torsion part). The
implementation uses generators of one marking group at a time.
For each head orbit traverse the directed edges from a root,
remembering the induced permutation of the tail set along each
tree path. For an edge between visited heads, compose the first path,
the edge, and the inverse second path. These permutations generate
the action of the stabilizer on the root tail set: along any loop
the intermediate paths cancel, and inverses can also be used since
the graph actions are permutations of finite sets. Thus the full
orbit length is the product of head orbit length and stabilizer tail
orbit length. The head tests of §6 and $|W|=|V||C/K|$ are necessary
independently of the tail and may be applied at the root.

For each resulting $I$ with admissible $W$, its automorphism order
is obtained by §3. Test the actual Frattini intersection, multiplier
exponent and the two marking bounds in §3 for $(I,Z)$. The surviving
14 rows are enumerated once more, now lifting $I$ by $Z$, taking the
largest marking orbit in each row to minimize the automorphism order.
The smallest result is 4096, again impossible. Together with §3 and
the five analytic rows this proves the claim.

## Computational checks

GAP 4.16.1 in `g18`, with the SmallGroups, polycyclic and autpgrp
packages, using time-limited runs (`timeout -s KILL 900
/opt/gap-4.16.1/gap -q -b -o 8g SCRIPT.g < /dev/null`, or shorter
timeouts). Redirect stdout to the named log. Start each invocation
with a fresh environment apart from the specified `P8_` variables.
The scripts and logs are adjacent to this file; row numbers are
one-based among lines starting with the indicated label. The
computation assumes the GAP catalogue and group algorithms as in P7.

1. `P8_check.g` and `P8_check_orbits.g` specialize the P7 scripts.
   The scan uses column four of the same verified `../../search/out/ag_*`
   census as [P7, computational checks](../g17/P7_gen.md), with unique
   index coverage and positivity checks. Default scan to
   `P8_check_small.out`; `P8_M=8` with inclusive `P8_LO,P8_HI`
   respectively `1,10000`, `10001,26000`, `26001,56092` to
   `P8_check_8a.out`, `P8_check_8b.out`, `P8_check_8c.out`.
   The orbit runs use `P8_DIRECT=1`, `P8_FILE=small` or `8a`,
   to `P8_check_orbits_small.out` or `P8_check_orbits_8a.out`.
   They check the marking mass and automorphism order directly on
   a largest-orbit representative for every non-tie pair.

   | $m$ | nonabelian $I$ | `KEEP` | `TIE` | enumerated pairs |
   |---|---:|---:|---:|---:|
   |3|2|0|0|0|
   |4|9|3|0|3|
   |5|44|5|0|5|
   |6|256|7|0|7|
   |7|2313|25|8|17|
   |8|56070|19|0|19|

2. `P8_check_profiles.g` to `P8_check_profiles.out` gives 702 and
   611 rows `[m,Z,W,C,v,t0,h]`. `P8_check_j.g` to
   `P8_check_j2.out` uses the torsion part of the central kernel of
   `SchurExtensionEpimorphism` on a pcp copy, as in P7. The resulting
   `JROW` format is `[v,SmallGroups index,V,Z(J),M(J),C,raw,profile indices]`,
   with `raw` the number of marked extensions before testing exact
   centre. The counts at $v=2,\ldots,8$ are respectively
   19, 35, 75, 240, 620, 858, 150. `P8_check_stats.g` to
   `P8_check_stats.out` applies `P8_check_filter.g`: 935 of 1997
   rows remain. No catalogue above order 256 is used.

3. The table gives the exact inclusive environment ranges
   `P8_LO P8_HI P8_DJ P8_MIN P8_RAW` for `P8_check_lift_X.out`.
   These specify `JROW` number, $j$, and the range of `raw`. The
   first five and `j` use `P8_check_lift.g` without the optional
   filters; `f,g` use the same script with `P8_FILTER=1`.
   The staged runs use `P8_check_stage.g` with
   `P8_FILTER=1 P8_PC=1 P8_PATTERN=1 P8_DEEP=1`. The pcp switch uses
   `P8_check_pc.g` to select the pcp Schur-cover algorithm in P5
   before converting the finite cover to pc form; it preserves P5's
   checks on the kernel, derived subgroup, order and lift actions.
   For direct runs `P8_PC=1` may likewise be used to avoid large
   coset enumerations. Choice of cover can change representative IDs
   but not orbit lengths or minima. An interval can be split at
   arbitrary row boundaries.

   | X | LO | HI | DJ | MIN | RAW | rows | `LKEEP` |
   |---|---:|---:|---:|---:|---:|---:|---:|
   |a|1|369|2|1|8192|153|5|
   |b|370|989|2|1|8192|148|0|
   |c|990|1847|2|1|8192|261|2|
   |d|1848|1904|2|1|8192|57|0|
   |e|1|1847|2|8193|32768|16|0|
   |f|1|989|3|1|8192|74|0|
   |g|990|1847|3|1|8192|143|0|
   |j|1905|1997|2|1|8192|93|0|
   |h|1|1847|2|32769|50000000|4|0|
   |i|990|1499|3|8193|131072|41|0|
   |k|1500|1847|3|8193|3000000|102|1|
   |l|1|525|3|8193|20000000|15|6|
   |m|526|989|3|8193|1048576|47|0|
   |n|990|1499|3|131073|3000000|8|0|
   |o|526|989|3|1048577|300000000|8|0|

   The 1170 distinct rows include 240 extra rows from runs without
   the optional numerical filters. The exact-centre mass at the
   $(J,C)$ stage across these rows is 383,408,468; the staged
   routine need not visit every tail of a discarded head. Of 65,020
   orbit representatives visited, 24,833 match an admissible $W$,
   23,386 survive the Frattini test, and 7,988 survive the multiplier
   exponent test. Counting pairs with $Z$, 109 survive the strict raw
   bound and 14 survive the exact marking bound. Each
   `LKEEP` includes an explicit pc code of $I$. Only row numbers
   38 (six cases), 138 (five), 1051, 1075 and 1746 (one each) remain.

4. For the last lifts use `P8_check_final.g` (ordinary marking orbits)
   or `P8_check_stage.g` with `P8_ONLY=1 P8_PC=1` (staged orbits,
   also building a minimizing representative and checking
   `Size(AutomorphismGroup(group))`). `P8_BATCH` is a comma-separated
   list of the corresponding lift log suffixes, e.g. `a,b,c,d,e,f,g,h,j`,
   `k,m` and `i,l,n,o` for `P8_check_final_a.out`,
   `P8_check_final_k.out`, `P8_check_final_l.out`. The `FINAL` entries
   are `[ID,marked,orbits,largest orbit,minimum Aut order]`.
   The 14 rows have **3,156,016** exact-centre marked classes and
   **6,239** orbits, minimum **4096**. I also reran all 14 cases
   with the staged direct check (`P8_ONLY=1 P8_PC=1 P8_BATCH=a,c,k,l`,
   `P8_check_final_direct.out`), including a full automorphism group
   computation on a minimizing representative in each case.

5. `P8_check_audit.g` to `P8_check_audit.out` reconciles the catalogue
   intervals, 59 small pairs and eight ties, marking masses and
   extrema, verifies the two inventory sizes and the scope of the
   deep test (17 rows for each long order), checks the Frattini
   inclusion in row 938, reconciles lift batches, recomputes the
   exact five omissions of §7, and matches all final survivor IDs and
   masses. It also reconstructs a minimizing order-2048 group from
   the small scan (centre $C_{128}$, central quotient [16,3]) and
   computes its order-4096 successor via `AutSucc`. The success
   sentinel is `AUDIT COMPLETE`.

## Relevance

This rules out the next minimum without assuming a bound on the other
orders or the period. The second-quotient method replaces enumeration
of order 512 and 1024 catalogues by much smaller catalogues plus
central extension orbits. It does not settle the existence question
for higher minima or arbitrary finite groups.
