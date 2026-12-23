# Lnc — A kernel-only recursion and a smaller base for class-two covers

## Claim

All groups are finite. Use left conjugation $c_a(x)=axa^{-1}$ and
$[a,x]=axa^{-1}x^{-1}$. Fix a nonabelian class-two $p$-group $Q$,
put $d=d(Q)$ (minimum number of generators), $m=\exp(Q/Q')$, and
consider covers $\pi:P\twoheadrightarrow Q$ by $p$-groups. Isomorphisms
of covers commute with projection to the **fixed** $Q$. Write

$$
 R(P)=\{f\in\operatorname{Aut}P:\pi f=\pi\},\qquad
 T_Q(P)=\{(q,f)\in Q\times\operatorname{Aut}P:\pi f=c_q\pi\}
 \xrightarrow{\mathrm{pr}_1}Q .
$$

**Theorem.** Suppose a periodic orbit under $T_Q$ consists of $p$-group
covers, none isomorphic over $Q$ to a direct projection. The period
need not be minimal or even greater than one. Then:

1. Every cover admits coordinates $P=N\rtimes_\alpha Q$, where
   $N=\ker\pi$, $\alpha$ kills $Z(Q)$, acts trivially on $Z(N)$, and
   $[[N,s(Q)],s(Q)]=1$ for the indicated section $s$. The subgroup
   $D=\pi(C_P(N))$ is independent of the level, and
   $D=\ker\alpha=\ker(Q\to\operatorname{Out}N)$ in these coordinates.
   It is proper, $|Q:D|\ge p^2$, and
   $Z(Q/[D,Q])=D/[D,Q]$.
2. Quotienting every $P$ by $[C_P(N),P]$ yields a periodic nondirect
   orbit **of the same least period** over $Q_0=Q/[D,Q]$, with kernels
   unchanged. The new actions are faithful in $\operatorname{Out}N$
   modulo $Z(Q_0)$. The original covers are their pullbacks. In
   particular, for $Q=D_8,Q_8$ or either nonabelian group of order
   $27$, the action of $Q/Z(Q)$ must already be faithful in
   $\operatorname{Out}N$.
3. The explicit kernel-and-action test below, using only automorphisms
   of the kernels, is necessary and sufficient for a nonconstant
   nondirect periodic orbit over **some** class-two $p$-group. Every
   successful test gives a counterexample to `L_nondirect`.
4. At **each** level, $Z(N)$ has constant exponent strictly greater
   than $m$, $d(Z(N))\ge d+1$, and
   $$
                     |N|\ \ge\ p^{\,2d^2+d+4}.
   $$
   In particular $|N|\ge 16384$ over $D_8$ or $Q_8$. This bound is
   on each member, not merely on a largest one.

The theorem concerns the class-two local quotient; it does not assume
that every nondirect component of a general tower varies, or that all
nonabelian quotients have class two. An abelian quotient (in particular
$C_2$ or $C_3$) gives a direct successor straight from the definition.

### The kernel-and-action test

Choose a nonabelian class-two $p$-group $Q$ and a $p$-group $N$, with
an action $\alpha:Q\to\operatorname{Aut}N$ killing $Z(Q)$, trivial on
$Z(N)$, faithful modulo $Z(Q)$ in $\operatorname{Out}N$, and satisfying
$[[N,s(Q)],s(Q)]=1$ in the semidirect product. Form a group $F$ of
pairs $(u,t)$, $u\in\operatorname{Aut}N$, $t:Q\to N$, by solving

$$
 t(xy)=t(x)\alpha_x(t(y)),\qquad
 u\alpha_xu^{-1}=c_{t(x)}\alpha_x.                         \tag{1}
$$

Multiply by $(u,t)(v,b)=(uv,x\mapsto u(b(x))t(x))$. Replace the
state by

$$
      N^+=F,\qquad
      \alpha^+_q(u,t)=(u,x\mapsto t(q^{-1}xq)).             \tag{2}
$$

Require every state to meet the same hypotheses, including being a
$p$-group. To compare $(N,\alpha)$ to $(M,\beta)$, ask for an
isomorphism $u:N\to M$ and $t:Q\to M$ satisfying (1) with $\beta$
on the right of both equations (the left still uses $\alpha$).
Require a return under this comparison after $L\ge2$ steps and no
return at step one. This is a finite test for proposed data and $L$:
for each $u$ the second equation on generators prescribes either no
choice or one coset of $Z(N)$ per generator in the self case; extend
using the first equation and check the multiplication table. No search
over $\operatorname{Aut}P$, arbitrary extension classes, or a complete
base is necessary.

## Proof

### 1. Two steps force a section

For any cover the projection of $T_Q(P)$ is onto by
$x\mapsto(\pi x,c_x)$, and its kernel is $R(P)$. In
$Y=T_Q(P)$ the map $j:z\mapsto(z,1)$ centrally lifts $Z(Q)$.
For $q\in Q$ the map
$$
       (v,b)\longmapsto(qvq^{-1},b)
$$
preserves $Y$, since $c_{qvq^{-1}}=c_v$ by class two. These maps
are an action of $Q$ on $Y$ by automorphisms, kill $Z(Q)$ and cover
conjugation. Pairing each with $q$ gives a section of $T_Q(Y)$.
Conjugation by the section kills $Z(Q)$. Every periodic cover is a
second successor up to isomorphism, so admits a split description
with $\alpha$ killing $Z(Q)$.

Now take **any** such split input $P=N\rtimes_\alpha Q$. Use
$ns(x)$ for its normal form. Since $\alpha$ kills $Q'$, the
automorphism $\psi_q$ fixing $N$ pointwise and taking $s(x)$ to
$s(qxq^{-1})$ is well-defined: the action of $x$ on $N$ is unchanged.
Thus $(q,\psi_q)$ is a section of the successor. An automorphism over
$Q$ must have the form $f(ns(x))=u(n)t(x)s(x)$. Multiplying two
normal forms and comparing the semidirect relations gives exactly
(1); conversely these equations give a homomorphism, bijective on
each fibre. The same reasoning gives the comparison rule for two
kernels. Composition and conjugation by $\psi_q$ give precisely
(2). In particular the test is the actual successor and actual
over-base isomorphism, not just an order test.

For $z\in Q'$, $s(z)$ is central, so
$t_f(z)=f(s(z))s(z)^{-1}\in C:=Z(P)\cap N$. Consequently

$$
     t_f(q^{-1}xq)=t_f(q^{-1}xqx^{-1})t_f(x).               \tag{3}
$$

The correction as a function of $x$ is a homomorphism $Q\to C$,
because the commutators in $Q$ are central and $t_f|_{Q'}$ is
multiplicative. Thus $(\psi_q f\psi_q^{-1})f^{-1}$ is a shear
$ns(x)\mapsto n\,b(x)s(x)$ with $b:Q\to C$. All these shears
are fixed by every $\psi_y$, since $b$ kills $Q'$. This proves the
double commutator assertion at the output. It also shows the exact
criterion

$$
 q\in\ker\alpha^+
 \quad\Longleftrightarrow\quad
 R(P)\text{ fixes }s([q,Q])\text{ pointwise}.               \tag{4}
$$

Here $[q,Q]$ denotes the subgroup generated by those commutators;
in class two replacing $q$ by $q^{-1}$ does not change it.

### 2. Fixed implementers and the monotone subgroup

Call the following the fixed-implementer property: whenever
$\alpha_q=c_n$ on $N$, **every** such $n$ is fixed by $\alpha(Q)$.
It includes fixation of $Z(N)$ by taking $q=1$.

Every output of (2) has this property, with no fixed-implementer
hypothesis on the input. Indeed for $x\in Q$ let $a_x\in R(P)$ act
as $\alpha_x$ on $N$ and fix $s(Q)$ pointwise; this works since the
$\alpha_x$ commute. Each $\psi_q$ commutes with every $a_x$.
If conjugation by $f=(u,t)\in R(P)$ implements $\alpha^+_q$ on
$R(P)$, then $f$ commutes with every $a_x$. On $N$ this says $u$
commutes with $\alpha_x$, and on $s(y)$ it says $t(y)$ is fixed by
every $\alpha_x$. By (1), $t(y)\in Z(N)$; the first equation of (1)
now makes $t$ a homomorphism into an abelian group. Hence $t$ kills
$Q'$, so (2) fixes $f$ for every $q$. This proves the property.
Periodicity permits us to use such coordinates at each input: start
with the split form of its predecessor from §1 and use (2).

In these coordinates $D=\pi(C_P(N))$ is the kernel of the outer
action: $ns(x)$ centralizes $N$ exactly if $c_n\alpha_x=1$.
For $a\in D$, choose $n$ implementing $\alpha_a$. Then
$v=n^{-1}s(a)$ centralizes $N$ and
$[v,s(x)]=s([a,x])$, since $n$ is fixed by $s(Q)$ and $s(Q')$
is central. For any $f\in R(P)$, $f(v)$ differs from $v$ by an
element of $Z(N)\le Z(P)$, and $f(s(x))$ differs from $s(x)$ by
an element of $N$. The commutator is unchanged: $v$ centralizes
$N$ and $[v,s(x)]$ is central. Therefore $f$ fixes $s([D,Q])$
pointwise. By (4),
$$
                D\ \le\ \ker\alpha^+\ \le\ D^+.            \tag{5}
$$
The ends are intrinsic over $Q$, so around a periodic orbit they
are equal and constant. Using (2) from a predecessor satisfying the
property gives coordinates with $\ker\alpha=D$ and all properties
asserted in part 1. If $D=Q$ this action is trivial, contrary to
nondirectness.

Put $B=[D,Q]\le Q'$. Certainly $D/B\le Z(Q/B)$. If $[q,Q]\le B$,
all the lifts $s([q,Q])$ are fixed by $R(P)$ as just shown, so (4)
and (5) give $q\in D$. Hence $Z(Q/B)=D/B$. The quotient $Q/B$ is
nonabelian because $D<Q$; its quotient by the centre cannot be cyclic
(a central subgroup and one element generate an abelian group).
Thus $|Q:D|\ge p^2$. For $|Q|=p^3$ the nonabelian group $Q$ has
centre of order $p$ by the same cyclic-quotient argument, and
$Z(Q)\le D$, proving the special assertion.

### 3. Descent, period, and realisation

We now have $C_P(N)=Z(N)s(D)$ with $Z(N)$ central and $s(D)$
centralizing $N$. Thus $[C_P(N),P]=s(B)$, an intrinsic subgroup
for over-base isomorphisms. The descended cover is
$\bar P=P/s(B)=N\rtimes(Q/B)$ with the factored action. By §2
every pair in (1) satisfies $t|_B=1$, so $t$ factors through
$Q/B$; conversely every solution there inflates. The group law and
(2) commute with this bijection. At the output the canonical section
has kernel of action exactly $D$ and fixes the centre of the new
kernel, so its copy of $B$ is again the intrinsic subgroup above.
This proves that descent commutes with the successor up to
over-base isomorphism and that the descended action is faithful in
the outer group modulo $D/B=Z(Q/B)$. In particular the new cover
is nondirect: a direct projection has trivial outer action.

The original cover is recovered as $Q\times_{Q/B}\bar P$ via
$y\mapsto(\pi y,y\,s(B))$ (injective since $s(B)\cap N=1$,
and the orders agree). Isomorphisms over $Q/B$ pull back, and
isomorphisms over $Q$ descend by intrinsicness. The least period is
therefore preserved. This proves necessity of the kernel test; for
sufficiency (1)–(2) already give a periodic orbit of split covers,
nondirect by the faithful outer action. Even if the chosen coordinates
change at a return, over-base isomorphisms transport successors by
conjugation on their second coordinate.

For the link to the original question use [N1f, (a0)–(a3) and
Lemma R in (d)](../g13/N1f_rev.md): choose complete $K$ with
$K/\gamma_\infty(K)=Q$ for the successful test, and set
$G=K\times_Q P$. The kernels of the projections to $K$ and $P$
are respectively $Z_\infty(G)$ and $\gamma_\infty(G)$: for the
first, the kernel embeds in the nilpotent coordinate, hence is
hypercentral, and $K$ is centreless; for the second, the residual
maps onto $\gamma_\infty(K)$ and is killed in the nilpotent coordinate.
The same facts hold at every tested step. Therefore automorphisms
act on both coordinates compatibly, and conversely compatible
automorphisms act on the fibre product. Completeness of $K$ gives
$\operatorname{Aut}G\cong K\times_Q T_Q(P)$. An isomorphism of two
such products induces an automorphism of $K$, hence inner; composing
with an inner automorphism of the target cancels it by surjectivity
to $K$. The induced isomorphism of the $P$ coordinates is now over
$Q$. This proves nonreturn at one and return at $L$ for $G$.
It is non-nilpotent since it maps onto a nontrivial centreless group.
For a complete group times a nilpotent group the same intrinsic
quotients give a direct cover (the first factor contributes its
nilpotent quotient, the second the kernel). An isomorphism of groups
transports this property, even if it relabels the base. Thus $G$
has no such direct shape.

### 4. Cost of the outer action and the moved derived lift

In the periodic coordinates put $C=Z(N)=N\cap Z(P)$, $r=d(C)$,
$R=R(P)=N^+$, and let $h$ be the size of the orbit under $R$ of
the **ordered** tuple $(s(z))_{z\in Q'}$. By (4)–(5), $h\ge p$:
otherwise $\alpha^+$ is trivial. We have the local divisibility
$$
   |\operatorname{Hom}(Q,C)|\, |N:C|\, |Q:D|\,h
                          \quad\mid\quad |R| .              \tag{6}
$$
Indeed restriction of the tuple stabilizer to $N$ contains
$\operatorname{Inn}N$ by conjugations by $N$, and $\alpha(Q)$ by
the maps $a_x$ of §2. These generate a group of order
$|N:C|\,|Q:D|$ by definition of $D$. The restriction kernel consists
exactly of the shears $\operatorname{Hom}(Q,C)$ by (1), since the
action on $Z(N)$ is trivial; each fixes $s(Q')$. Orbit-stabilizer
gives (6). The same proof applies to any split class-two input
with $\alpha$ killing $Z(Q)$ and fixing $Z(N)$, even without
periodicity, using the actual $D,h$.

We detail the exponent issue because fixation of the kernel centre
is essential here. Write $\exp C=p^e$, $C^+=Z(R)$, using that the
successor section centralizes $Z(R)$. Thus $w\in C^+$ centralizes
the entire successor, in particular $(\pi y,c_y)$ for $y\in P$.
It follows that $w(y)=y\,b(y)$ with $b:P\to C$ a homomorphism:
$c_{w(y)}=c_y$ and the displacement is in $N$. Commutation with
the shears implies $w$ fixes $C[m]$ pointwise (the subgroup killed
by $m$), since the shear values fill this subgroup via a cyclic
quotient of $Q^{\rm ab}$ of order $m$. Hence $b$ kills $C[p]$,
and $b^j(y)$, denoting iterated application, has order dividing
$p^{e-j+1}$ for $1\le j\le e$, with $b^{e+1}=1$ in the sense of
the trivial map. Indeed $b$ on $C$ lowers nontrivial orders by
at least one power of $p$. Centrality and Pascal's identity give
$$
    w^k(y)=y\prod_{j=1}^e b^j(y)^{\binom{k}{j}}.
$$
For $k=p^e$, each coefficient is divisible by $p^{e-j+1}$ since
$j\binom{k}{j}=k\binom{k-1}{j-1}$ and $v_p(j)\le j-1$.
Thus $\exp C^+\le\exp C$, with equality around the orbit. This
adapts the direct-case argument of [O5 §5](../g11/O5_gen.md).
If $p^e\le m$ then $|\operatorname{Hom}(Q,C)|\ge|C|$, and (6)
would give $|N^+|\ge p^3 |N|$ throughout, impossible. So $p^e>m$.

Let $f=\dim_{\mathbf F_p}C[p]^R$. This is positive by orbit counting:
the nontrivial $p$-group $N$ has nontrivial centre, and the action
of a $p$-group on $C[p]$ has a multiple of $p$ fixed points.
Set $A=\operatorname{Hom}(Q,C[p])\le R$, an elementary abelian
group of rank $dr$. Conjugation by $R$ acts by postcomposition, so
$A\cap Z(R)$ has rank $df$. There is an independent order-$p$
element in $Z(R)$: take $w$ of order $p^e$ there. In the notation
above, $b(s(x))\in C[m]$ is fixed by $w$, hence $w^m$ fixes
$s(Q)$ pointwise. Thus $w^{p^{e-1}}$ is nonidentity and fixes
$s(Q)$ pointwise, unlike any nonidentity shear. This gives
$$
                       r^+\ge df+1\ge d+1 .                \tag{7}
$$
Also $A Z(R)$ fixes $s(Q')$ (for $Z(R)$ use the homomorphism
$b$). Consequently
$$
           |N^+:Z(N^+)|\ge h\,p^{dr-df}\ge p^{dr-df+1}.   \tag{8}
$$

Write $r_-, f_-$ for the preceding level's parameters. Using (6)
at the present level, (8) at the preceding level, and (7) twice,
$$
\begin{aligned}
 \log_p |N^+|
 &\ge dr+3+dr_- -df_-+1\\
 &\ge (d-1)r+dr_-+5\\
 &\ge (2d-1)(d+1)+5=2d^2+d+4 .
\end{aligned}
$$
Every level is an output. This completes the proof.

## Computational checks

The algebraic theorem does not depend on a census. Scripts use GAP
4.16.1, `ScreenSelfTest()` from `../screenlib.g`, and a separate
`timeout -s KILL 900` per invocation. GAP acts on the right; `x^q`
corresponds to reversing the conjugation convention consistently.

* [Lnc_check1.g](Lnc_check1.g) / [output](Lnc_check1.out): compares
  the generator lift search in (1) with the actual subgroup of
  `AutomorphismGroup(P)` inducing the identity on the quotient.
  It checks the section against the subgroup generated by the kernel
  and diagonal inner lifts, the double commutator, fixed implementers
  and (4) on 14 split inputs over the four nonabelian groups of
  orders 8 and 27. The two binary central twists have $|R|=512$ and
  nontrivial section action, but the action becomes inner.
* [Lnc_check2.g](Lnc_check2.g) / [output](Lnc_check2.out): checks a
  concrete complete base $K=S_4\wr C_2$ of order 1152 with residual
  $A_4^2$ and quotient $D_8$. Inflating an inversion action on $C_4$
  gives a nondirect group of order 4608. Its actual `AutSucc` has
  order 18432, and the nilpotent quotient grows from order 32 to 128.
* [Lnc_check3.g](Lnc_check3.g) / [output](Lnc_check3.out): tests
  the two-step construction on all 120 choices of normal subgroup
  in SmallGroups of orders 16, 32 and 81 with nonabelian quotient
  of order 8 or 27. Of these, 106 have first successor a $p$-group
  of order at most 512. Among those 106, the second canonical
  section action is nontrivial in 45 cases; no second edge is
  nonincreasing. The high-order line is also checked on three
  direct controls.
* [Lnc_check4.g](Lnc_check4.g) / [output](Lnc_check4.out): independently
  computes the restriction kernel, tuple orbit, action kernels,
  implementers, and descent. Here $D_0^+=\ker\alpha^+$, and slack
  is $|R|$ divided by the left side of (6).

| input | $\lvert Q\rvert$ | $\lvert N\rvert$ | $\lvert D\rvert$ | $\lvert B\rvert$ | $\lvert R\rvert$ | $h$ | $\lvert D_0^+\rvert$ | $\lvert D^+\rvert$ | slack |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| inner cyclic image | 8 | 8 | 8 | 2 | 96 | 1 | 8 | 8 | 6 |
| central twist | 8 | 16 | 2 | 1 | 512 | 2 | 2 | 8 | 1 |
| inflated twist | 32 | 16 | 8 | 2 | 2048 | 2 | 8 | 32 | 1 |
| negative control | 27 | 27 | 27 | 3 | 3888 | 2 | 3 | 27 | 24 |

  The inflated twist has $1<B<Q'$ and tests genuine nonabelian
  descent to a quotient of order 16. For each of the first three
  rows the relative automorphisms descend and the independently
  computed relative groups have equal orders. In the last row
  $N=Q$ is the exponent-three group of order 27 acting by inner
  automorphisms. The fixed-implementer hypothesis fails; the derived
  lift moves and (5) fails. Thus that hypothesis cannot simply be
  omitted for split inputs.

## Relevance

The smallest nonabelian quotients have a much narrower constructive
search space than arbitrary covers: only split actions faithful in
the outer group modulo the centre, with nontrivial movement of the
derived lift at every step, need be tried. The bound improves
[N3](../g18/N3_gen.md) for all class-two quotients, including for
constant local components. The test gives a sufficient route to
an actual nondirect witness without the other Lean leaves as
hypotheses. None of the small examples is claimed to be periodic.
