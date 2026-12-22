# S1 — A minimal-witness trichotomy and a bound at the bottom of a twisted orbit

## Claim

All groups are finite. A **witness** is a group $G_0$ whose sequence
$G_{i+1}=\operatorname{Aut}G_i$ returns up to isomorphism but is not constant.
“Minimal” means of least order among **all** witnesses, not least period
or least order among non-nilpotent witnesses. The following is a
computer-assisted structure theorem, not a claim that a witness exists.

**Theorem S1.** On any nonconstant periodic tower, every member has order
at least **512**. In fact:

| Type of member | Lower bound on its order |
|---|---:|
| $2$-group | $2^9$ |
| odd $p$-group | $p^8$ |
| $p$-group, one centre on the orbit elementary abelian | $p^{11}$ |
| nilpotent but not a $p$-group | $52\,488$ |
| non-nilpotent, all components direct | $39\,366$ |
| some component nondirect | $18\,432$ |

Thus **below 18,432 every member is a 2- or 3-group**, and the whole
cycle then has that same prime. All bounds are one-member bounds:
no limit is imposed on any other order or on the period. They are
necessary bounds, not claims of sharpness.

Here are the structure and the exhaustive alternatives. Use
$H_i=Z_\infty(G_i)$ (last upper central term), $D_i=\gamma_\infty(G_i)$
(last lower central term), $K=G_i/H_i$, $P_i=G_i/D_i$ and
$Q=K/\gamma_\infty(K)$. The base $K$ is centreless and independent of
$i$ up to isomorphism, $D_i\cap H_i=1$, and

$$
G_i\simeq K\times_Q P_i,\qquad
\pi_i:P_i\twoheadrightarrow Q,\qquad N_i=\ker\pi_i\simeq H_i.
$$

The fibre product means pairs with equal images in $Q$. The covers
$P_i$ are nilpotent. Subscripts $p$ on nilpotent groups denote their
Sylow subgroups. A component is **direct** if
$P_{i,p}\simeq Q_p\times N_{i,p}$ over $Q_p$ (first projection).
This property is independent of $i$. We include the case $Q_p=1$.
Write $d(U)$ for the minimum number of generators and $U^{\rm ab}=U/U'$.

For a **minimal** witness precisely one of the following cases applies.

1. **Ordinary.** $K=1$, and the tower is one nonconstant orbit of
   $p$-groups. Every member $X$ is nonabelian and
   $$\exp(Z(X)\cap\Phi(X))=\exp Z(X)=p^e\le\exp X^{\rm ab}$$
   with constant $e$. At a maximum-order member, breaking ties by
   maximum centre order, the class is at least three and the centre
   has order at least $p^2$; if $e=1$ the class and coclass there are
   both at least five. Further extremal inequalities are given below.
2. **Direct twisted.** $G_i\simeq K\times X_i$, where $K\ne1$ is
   complete (centreless with only inner automorphisms), the $X_i$ are
   $2$-groups, and for $T=(K^{\rm ab})_2\ne1$,
   $$
   X_{i+1}\simeq F_T(X_i):=\operatorname{Hom}(T,Z(X_i))\rtimes\operatorname{Aut}X_i
   $$
   by postcomposition. This orbit is nonconstant. The cyclic summands
   of $T$ have pairwise distinct orders. $K$ has least possible order
   among complete groups with this same $2$-primary abelianization.
   For every $X=X_i$, $\operatorname{Aut}X$ is a $2$-group, $d(X)\ge3$,
   $Z(X)$ is noncyclic, and its constant exponent $2^b$ satisfies
   $$
   \exp T<2^b=\exp(Z(X)\cap\Phi(X))\le\exp X^{\rm ab}.
   $$
   **New bound:** at any edge $X\to Y$ entering a minimum-order member,
   $|\operatorname{Aut}X|\ge2^{11}$. In particular at **every** level
   $$
   |X_i|\ge 2^{11}|T|\,2^{d(T)}\ge8192,\qquad |G_i|\ge49\,152.
   $$
   At a maximum $X^*$, $|\operatorname{Aut}X^*|\le
   |X^*|/|\operatorname{Hom}(T,Z(X^*))|\le |X^*|/4$.
   These local bounds hold for **any** nonconstant periodic $F_T$-orbit
   of $2$-groups for a nontrivial abelian $2$-group $T$, even without
   assuming minimality or supplying a base.
3. **Nondirect.** At least one $Q_p$ is nonabelian with a nondirect
   component. For every such prime put $d=d(Q_p)\ge2$. Then
   $$
   d(Z(G_i)_p)\ge d,\qquad |N_{i,p}|\ge p^{2d^2-d+1}
   $$
   at all levels. For $K=(72,40),(72,41)$ in SmallGroups notation
   the $2$-component is necessarily nondirect and $|N_{i,2}|\ge256$.
   The weaker threshold $9216$ from N1f is improved here by proving
   the equality obstruction suggested in its **verifier report**.
   $K$ need not be assumed complete. No nontrivial constant direct
   kernel or ordinary component remains in a minimal witness. A varying
   direct twisted component is not excluded alongside a nondirect one.
   Some component varies as a cover over its fixed base; we do not
   infer that every nondirect component varies.

In particular every non-nilpotent minimal witness has noncyclic centre
at every level. The set of prime divisors of the centre is **constant**
on any periodic Aut-tower. On any nonconstant tower it is nonempty.
The quotient, lifting and extremal restrictions in the proof below
are part of the theorem.

## Proof

### Sources and scope

For precision, the following labels refer to the indicated final
statements in `research/mo-27861/aletheia`, with their final audits.
The proofs below use these as prior theorems; the new deductions,
including the two improved thresholds, are proved here. The list also
distinguishes independent checks and superseded bounds from premises.

| Label | Final text; final verifier | Statement used |
|---|---|---|
| O1 | `g10/O1_rev.md`; `O1_ver2.md` | Lemma 1, (A)–(D), minimal-solution corollary |
| O2 | `g10/O2_gen.md`; `O2_ver1.md` | §§1–3, especially §2 lemma and (1); see audit finding 3 on the adjusted shear |
| O3 | `g10/O3_rev.md`; `O3_ver2.md` | prime-centre two-cycle theorem, §6 |
| C1 | `g11/C1v_rev.md`; `C1v_ver2.md` | (i)–(v), Lemmas 1–7, 10 |
| O4 | `g11/O4_rev.md`; `O4_ver2.md` | Lemma S, Corollary T, Theorem A, Corollary C |
| O5 | `g11/O5_gen.md`; `O5_ver1.md` | §§1–6, (1)–(4), `O5_check_bounds` |
| P1 | `g12/P1_gen.md`; `P1_ver1.md` | Claim, (1), §§1–6, at the specified extremum |
| N1f | `g13/N1f_rev.md`; `N1f_ver2.md` | (a0)–(g), in particular (d), (f), Check 1; audit finding 9 is separately proved below |
| O4r2 | `g13/O4r2_gen.md`; `O4r2_ver1.md` | one-member two-cycle theorem and §2 (E) |
| P2 | `g13/P2_gen.md`; `P2_ver1.md` | (A)–(C), not the inaccurate empirical totals corrected in findings 2–4 |
| C3 | `g13/C3_gen.md`; `C3_ver1.md` | precise two-generator census, not an unrestricted order bound |
| P3 | `g14/P3_gen.md`; `P3_ver1.md` | Claim, §1 (1) for a single step, §§2–5 for the minimum bound |
| D1 | `g14/D1_rev.md`; `D1_ver2.md` | (a)–(c), not the unrevised induction |
| O7 | `g14/O7_gen.md`; `O7_ver1.md` | arbitrary-period theorem; §2 determinant estimate and §§3–4 |
| C4 | `g14/C4_rev.md`; `C4_ver2.md` | (1)–(4) and exponent-drop observation in finding 7; **not** the false generator claim |

### 1. Common structure and propagation

An isomorphism induces an isomorphism of automorphism groups by
conjugation. Thus the sequence of types is deterministic; one equal
adjacent pair on a cycle would make the whole cycle constant. Every
member of a nonconstant cycle is a witness, so the order of a globally
minimal witness is also a minimum on its own orbit.

Write $Z_i=Z(G_i)$, $I_i=\operatorname{Inn}G_i$, $F_i=F(G_i)$ for the
Fitting subgroup and $R_i$ for the soluble radical. By O1(A)–(C),
$G_{i+1}=I_iF_{i+1}$, the quotients by $F_i$ and by $R_i$ are invariant
separately, and the action on $G_i/R_i$ has image the inner group and
kernel $R_{i+1}$. Solubility and, in the soluble case, Fitting height
are constant. The last derived subgroup is invariant and meets $Z_i$
trivially. The outer group is nilpotent and, writing $O_p$ for the
largest normal $p$-subgroup and $|U|_p$ for the $p$-part,
$$
 |O_p(G_{i+1})|=|O_p(G_i)|\,|\operatorname{Out}G_i|_p/|Z_i|_p .
 \tag{1}
$$
This uses **Fitting** equality, not just radical equality. By O1(D)
each nontrivial radical-free direct factor is complete and cannot occur
twice simultaneously in a direct decomposition. In a minimal cycle
none is perfect: a perfect such factor splits off along the entire
tower with periodic nonconstant complement, in particular at the
minimum-order level. This excludes nonabelian simple direct factors.

Here is the more precise mechanism of O5 §§1–2. Intersecting the
upper central series of $G_{i+1}$ with $I_i$ gives
$I_i\cap H_{i+1}\le Z_\infty(I_i)=H_i/Z_i$. Hence
$|G_i/H_i|\le |G_{i+1}/H_{i+1}|$. Equality around the cycle makes
the map $xH_i\mapsto c_xH_{i+1}$ an isomorphism, where $c_x$ denotes
conjugation. Thus $G_{i+1}=I_iH_{i+1}$. Conjugating inner
automorphisms shows that $H_{i+1}$ acts trivially on $K$, and the
kernel is exactly $H_{i+1}$ since $K$ is centreless. Also
$D_{i+1}=\gamma_\infty(I_i)=c(D_i)$: modulo $\gamma_\infty(I_i)$
the group is nilpotent modulo a hypercentral subgroup, hence nilpotent
by further commutation. The reverse containment follows by inclusion
of lower central series. Periodicity gives $D_i\cap Z_i=1$, hence
$D_i\cap H_i=1$ (a nontrivial normal subgroup in the hypercentre
meets the centre). The two projections now embed $G_i$ into the
stated fibre product, onto by counting. In particular
$$
 |G_i|=|K||N_i|,\qquad Z_i\simeq Z(P_i)\cap N_i.
 \tag{2}
$$

Transport $K$ by the above isomorphisms. Acting on the two characteristic
quotients gives the recursion of O5 (1), N1f(a),(d):
$$
 P_{i+1}\simeq T_Q(P_i):=
 \{(q,\beta)\in Q\times\operatorname{Aut}P_i:
       \pi_i\beta=c_q\pi_i\}\longrightarrow Q,\qquad(q,\beta)\mapsto q .
 \tag{3}
$$
Indeed the action on $K$ is $c_k$ for unique $k$, and the compatible
pairs act invertibly on the fibre product. Quotienting by the next
residual $\gamma_\infty(K)\times1$ gives (3). In particular
$Z(Q)$ has a central section $q\mapsto(q,1)$ at each successor.
By N1f(b),(c), with $r_K:\operatorname{Aut}K\to\operatorname{Aut}Q$
induced and $\Lambda_i$ the automorphisms of $Q$ lifting along $\pi_i$,
$$
 \Lambda_i=\Lambda_{i+1},\qquad r_K^{-1}(\Lambda_i)=\operatorname{Inn}K.
 \tag{4}
$$
Indeed a lift conjugates the second coordinate in (3), giving inclusion;
closing up to conjugacy gives equal orders. The preimage is exactly the
action on $K$ by compatibility. The image-intersection condition alone
would miss $\ker r_K$. A return after $\ell$ steps need only return
the cover up to a base automorphism $\lambda$: if the closing action
on $K$ is $\alpha$, the projection is twisted by
$\lambda=r_K(\alpha)^{-1}$. Changing $q$ to $\lambda^{-1}q$ in (3)
identifies the successor for $\lambda\pi$ with the $\lambda$-twist
of the old successor. After $\ell\,\operatorname{ord}(\lambda)$ steps
the cover returns **over** $Q$. All iterates here are nilpotent
because they are the actual residual quotients on the cycle.

By O5 §3, (3) separates into cycles of $p$-group covers over $Q_p$.
To recall the prime issue, for $Q_p\ne1$ the local successor is
nilpotent and generated by $\Delta(P)=\{(\pi x,c_x)\}$ and
$R=\{\beta:\pi\beta=\pi\}$, now writing $P,Q,N$ locally.
A coprime-order element $\beta$ of $R$ centralizes $\Delta(P)$
and the shears $x\mapsto x u(\pi x)$, $u:Q\to C=Z(P)\cap N$.
The former makes its displacement a homomorphism to $C$; the latter
fixes $C[p]$ pointwise since $Q$ maps onto $C_p$. A nontrivial
displacement image would contain an element of order $p$, incompatible
with the order of $\beta$ by iteration on its preimage. For $Q_p=1$
use O2 §1 (Helleloid, *A survey on automorphism groups of finite
p-groups*, Thm. 5.1 as cited there): a noncyclic $p$-group with
nilpotent Aut has $p$-group Aut, again noncyclic. Any remaining
cyclic-only primes outside $Q$ are impossible: the largest such prime
cannot be supplied by smaller cyclic factors and strictly decreases
whenever present by Euler's totient formula. Nilpotence of a single
successor alone would not suffice; $T_1(C_3)=C_2$.

One can also verify the noncyclic-input fact directly. For a noncyclic
$p$-group $P$ with nilpotent Aut, a $p'$-automorphism centralizes
every $p$-automorphism. Every maximal subgroup $L$ contains a
central group of order $p$ (normal-subgroup centre property), so it
is the fixed subgroup of the shift obtained by mapping $P/L$
isomorphically into that group. The $p'$-automorphism thus preserves
all hyperplanes of $P/\Phi(P)$, so acts there by a scalar. For
nonabelian $P$ it acts trivially on $P/Z(P)$ by commutation with
inners, and $P/(\Phi(P)Z(P))\ne1$ by Burnside, so that scalar is 1.
It is also 1 for $p=2$. The kernel of the action on $P/\Phi(P)$ is
a $p$-group: it acts freely on the ordered lifts of a basis, all
generating tuples, a set of $p$-power size. For abelian noncyclic
$P$ and odd $p$, inversion on just one cyclic summand does not
commute with a nonzero shear into it from a different summand,
contradicting nilpotence. Finally the inner group is noncyclic for
nonabelian $P$; for abelian noncyclic $P$ opposite shears using a
surjection from the larger summand and an injection back do not
commute. This supplies the separation step without any dependence
on the precise wording of the survey (see O5 verifier finding 1).

When $Q_p\ne1$, nontriviality of the kernel propagates by the shears
since a nontrivial normal subgroup of a $p$-group meets its centre.
For $Q_p=1$ this follows from the preceding prime separation.
Consequently (2) gives
$$
 \pi_{\rm primes}(Z_i)=\pi_{\rm primes}(N_i)
 \quad\text{independent of }i.
 \tag{5}
$$
If empty, $G_i=K$ and all automorphisms are inner, a fixed point.
Thus (5) strengthens O4 Corollary T for ordinary cycles. Telescoping
(1) gives $\prod_i|\operatorname{Out}G_i|_p=\prod_i|Z_i|_p$; outer
primes are confined to (5) and the complementary part of the order
is constant. In particular the support restrictions of O4 Theorem A
hold, including the cases $p^a,p^2,pq$ for the centre order.
O4 Lemma S allows primes dividing $s-1$ from a centre prime $s$
off-cycle; (5) does not claim support invariance off-cycle.

### 2. Direct components and minimality

For $Q_p\ne1$ and nontrivial kernel, O5 (2) gives
$d(C_i)\ge d(Q_p)$, $C_i=Z(P_{i,p})\cap N_{i,p}$: the $p$-group
$R$ fixes an element of order $p$ in $C_i$, and shears into its
span are central in the successor, providing $d(Q_p)$ independent
involutions or order-$p$ elements. A direct component stays direct
by O5 (3), with next kernel $F_{Q_p^{\rm ab}}(N_{i,p})$; an abelian
base or central kernel also makes the successor direct (O5 §4).
Thus on a cycle directness holds everywhere or nowhere. If all are
direct, (4) makes $K$ complete and $G_i=K\times N_i$ up to
isomorphism. D1(a),(b) give the same recursion by cancellation:
$\operatorname{Aut}(K\times N)\simeq K\times F_{K^{\rm ab}}(N)$
for nilpotent input $N$, not unconditionally for the next input.
In the shared-prime direct case, odd $p$ is impossible for a
nontrivial kernel: inversion of the shear group commutes with
postcomposition and gives an involution of the successor's Aut
(O5 §5). Thus any varying direct component is ordinary or twisted
at two, since $Q^{\rm ab}=K^{\rm ab}$.

If all local covers were fixed over their bases then (3) would give
an isomorphism of consecutive groups. Conversely a varying ordinary
component is itself a witness, ruling out every larger group at the
global minimum. A nontrivial **constant direct kernel** can always
be deleted, even in the presence of nondirect components. Replace
that cover by the identity $Q_p\to Q_p$. This does not change
$\Lambda_i$ (both components lift all of $\operatorname{Aut}Q_p$,
and lifts split by primes). By N1f(a0) and (4) the smaller products
still have only inner actions on $K$, so the compatible-pair formula
gives $K\times_Q T_Q(P)$ for their successors too. The identity
component remains the identity, and the reduced sequence returns
over $Q$ by (3). If constant, restoring the fixed direct factor
would make the original groups constant. This contradicts minimality.
These arguments prove the claimed pruning without assuming the
incomplete base can be discarded.

They leave exactly the three alternatives stated. In case 2 any
smaller complete base with the same $T$ works by D1(a) at every
nilpotent input and cancellation, proving base minimality. A cyclic
centre forces all shared components direct by the rank bound and
the Burnside basis theorem (a one-generator $p$-group is cyclic).
By O5 §§5–6 only a constant shared factor $1$ or $C_2$ is possible
then, leaving a nonconstant ordinary nilpotent tower with primes
outside $Q$. This also proves the noncyclic assertion in the theorem.

For clarity about existence: N1f(a1)–(a4),(d) give an exact local
reduction. A nonconstant periodic orbit **over a fixed** $p$-group
$Q_p$ of (3) on $p$-group covers suffices: realize $Q_p$ as the
nilpotent quotient of a complete base by N1f Lemma R (proof incorporated
from `g12/N1_rev.md` §(d)); (a2) gives nonconstancy and (a1) iteration.
The converse uses the possibly lengthened period above. For direct
orbits D1(b) supplies the sharper equivalence: a non-nilpotent
all-direct witness exists iff there is an ordinary $p$-group witness
or a nonconstant twisted $2$-orbit. The ordinary direction can use
Lemma R at $Q=1$; for $T=\prod C_{2^{a_j}}$ take the product of
$\operatorname{Hol}(C_{q_j})$ at distinct primes with
$v_2(q_j-1)=a_j$ as in D1(b), by Dirichlet's theorem.

More generally C1(i)–(iii), Lemmas 1–6, realize step-dependent twists
$T_i$ for groups $L_i$ when the effective groups $T_i/e_iT_i$,
$e_i=\exp Z(L_i)$, agree after reduction at each pairwise gcd, and
the glued twist modulo $E=\operatorname{lcm}_i e_i$ is trivial,
$E$ is odd, or all its nontrivial invariant factors are even.
The holomorph primes there exceed every $|L_i|$, $E$ and 3, with
the prescribed gcds against $E$ and no prime dividing another minus
one. The reverse implication takes all twists trivial. This is not
an assertion about arbitrary incompatible twists or extra solutions;
C1 Lemmas 7 and 10 give nontrivial centres and constant largest centre
prime even without compatibility.

### 3. Ordinary components

The order, class and exponent conclusions in case 1 are exactly
P3 Claim and §1, applied to a **nonconstant** $p$-group orbit by
O2 §1. P3 takes an edge entering a minimum from above if orders
vary; this is why its order bounds apply to every member. O2 alone
only forces a visit to class at least three with $|Z|\ge p^2$
(otherwise the entire nilpotent tower is $1$ or $D_8$).
At the specified maximum $X$, put $Z=Z(X)$, $B=Z_2(X)$,
$W=X/(ZX')$, $r=d(Z)$, $d=d(X)$, $n=\log_p|Z|$,
$u=\log_p|B:Z|$. By P2(A),(C), the automorphisms trivial on $Z$
and $X/Z$ are $\operatorname{Hom}(W,Z)$ via central shifts,
$B/Z\hookrightarrow\operatorname{Hom}(W,Z\cap X')$, and
$$
 |\operatorname{Hom}(W,Z)|\le p^{n+u-1},\qquad
 |X|\ge p\,|\operatorname{Hom}(W,Z)|\,|X:B|\ge p^{2r+3}.
$$
Indeed $|\operatorname{Aut}X|\le|X|$ with successor centre no larger
in the equality case, the H2 tie-break required for strictness.
If $Z[p]\le\Phi(X)$ and $dr>n$, P2(B) gives
$|\{x\in B:[x,X]\le Z[p]\}:Z|\ge p^{dr-n+1}$.
For elementary $Z$, P1 Claim and (1) give $r\ge2$,
$u\ge r(d-1)+1$, $B\le\Phi(X)=C_X(B)$ and
$|Z_3(X)\cap\Phi(X):B|\ge p^2$, as well as the class and coclass
bounds. **We do not move the extremal class or centre-rank bounds
to an arbitrary member.**

Consequently O3's hypothetical prime-centre nonconstant pair (same
prime, pointwise fixed nonsplit centres, outer orders $(p,p)$ or
$(1,p^2)$ up to order) is in fact impossible at **any** order.
More generally, if every centre has squarefree order, it is cyclic.
In the O5 splitting a varying ordinary component would have a
centre of order at least $p^2$ at its extremum, impossible. Also the
C4 family of `g14/C4_rev.md` (C4.1), $m\ge4$, cannot occur anywhere:
with $q=2^{m-2}$ its centre exponent $2q$ falls to $q$ in
$D_8\times C_q\times C_2=\operatorname{Aut}P_m$ despite equality
of orders. P3 §1 excludes any period, as noted in C4 verifier finding
7, not merely period two ($|\operatorname{Aut}^2 P_m|=64|P_m|$).

### 4. New minimum bound for the twisted case

Here $T\ne1$ is a fixed abelian $2$-group, $l=\exp T$, and the
nonconstant periodic sequence consists entirely of $2$-groups. By
D1(c)1–2, at every $X$ the centre $Z$ is noncyclic of constant
exponent $2^b>l$, $A=\operatorname{Aut}X$ is a $2$-group, and
$$
 W_l(X)=\{\alpha\in Z(A):\alpha|_{Z[l]}=\mathrm{id}\}
 \quad\text{has exponent }2^b.
$$
Indeed O5 (4) writes the next centre as
$\operatorname{Hom}(T,Z)^A\times W_l(X)$ with nontrivial first
factor of exponent at most $l$. Precomposition yields
$\operatorname{Aut}T\hookrightarrow\operatorname{Aut}F_T(X)$
since maps into $C_l\le Z$ separate points; repeated equal summands
would allow an order-three matrix. Further, P3 §1 (1) is a **local**
inequality for a noncyclic group with $p$-group Aut, independent
of ordinary periodicity. Applied to $W_l(X)\le Z(A)$, it gives
$$
 2^b\le\exp Z(A)\le
 \min\{\exp(Z\cap\Phi(X)),\exp X^{\rm ab}\}.
 \tag{6}
$$
Thus equality holds for the Frattini term. In particular $X$ cannot
be abelian, since then $\Phi(X)=X^2$.

To make the use of P3 explicit, any $\alpha\in Z(A)$ commutes with
all the order-two shifts just described. Hence it fixes all
hyperplanes of $X/\Phi(X)$ and fixes every central involution (each
belongs to a maximal subgroup and occurs as the unique nonidentity
displacement of such a shift). It therefore acts trivially on the
binary Frattini quotient. Commuting with inners now gives
$\alpha(x)=x f(x)$ with $f:X\to Z\cap\Phi(X)$ a homomorphism.
It kills the involutions of $Z$, so at least halves the order of
every nonidentity central input. If the image exponent is $2^j>1$,
the displacement of $\alpha^2$ is $f(x)^2f(f(x))$, killed by
$2^{j-1}$. Iterating with the squared central automorphisms gives
$|\langle\alpha\rangle|\le\exp f(X)$, proving the upper bound in
(6) also in this twisted application.

In the presentation of $X$ as the *preceding* twisted output $M\rtimes B$,
$M\ne1$ is abelian and $B$ contains the noncyclic inner group of the
nonabelian preceding term. Hence $d(B)\ge2$, and $d(X)\ge3$:
the $2$-group $B$ fixes a nonzero element of
$\operatorname{Hom}(M,C_2)$ by orbit counting. This character extends
by zero on $B$, independently of the characters factoring through $B$.
We use the Burnside basis theorem in the form
$d(U)=\dim_{\mathbf F_2}\operatorname{Hom}(U,C_2)$.

Take **any** edge $X\to Y$ entering the minimum. Put $M_X=\operatorname{Hom}(T,Z)$.
All logs to the end of this section are base two. Write
$$
 q=\log|A|,\quad n=\log|Z|,\quad
 I=X/Z,\quad m=\log|I|,\quad v=\log|I:Z(I)|,\quad
 r=d(Z),\quad d=d(X),\quad t=d(I).
$$
Each cyclic summand $C_{2^a}$ of $T$ contributes $|Z[2^a]|\ge2^{a+1}$
since $b>a$ and $r\ge2$. Thus
$$
 |M_X|\ge |T|\,2^{d(T)}\ge4,\qquad
 m+n\ge q+\log|M_X|,\qquad m\le q-1 .
 \tag{7}
$$
The last step is Gaschütz's noninner $p$-automorphism theorem for
nonabelian $p$-groups (*J. Algebra* **4** (1966), 1–2).
In particular $|A|<|X|$, so $X$ has class at least three by O2 §2
(only the weak inequality in class two is needed). Thus $I$ is
nonabelian, $v\ge2$ and $t\ge2$.

We will contradict $q\le10$. For $U=X^{\rm ab}$, $W=I^{\rm ab}$, the
central-shift estimate from O7 §2 gives
$$
 q\ge v+\log|\operatorname{Hom}(U,Z)|-(d-t)
   \ge v+n+r(d-1)-(d-t).
 \tag{8}
$$
For completeness, central shifts $x\mapsto xf(x)$ with $f:U\to Z$
that are invertible form $C_A(I)$, meeting $I$ in $Z(I)$.
Invertibility is equivalent by Burnside to invertibility on $X/\Phi(X)$,
and there the map is the identity modulo the image of $Z$, a subspace
of dimension $d-t$ by $\Phi(I)=\Phi(X)Z/Z$. On this subspace its
determinant, as a function of $f$ modulo twice the Hom group, is a
polynomial over $\mathbf F_2$ of degree at most $d-t$ taking value 1
at zero. Reduce it to a multilinear polynomial. Fixing all variables
outside a highest-degree monomial arbitrarily, the sum of its values
over the monomial's variables is 1, so at least a fraction $2^{-(d-t)}$
work. This proves the first bound by multiplying by $|I:Z(I)|$.
By (6) the largest cyclic factor of $U$ contributes $|Z|$, each
other one at least $2^r$, proving the second.

Now $n\ge r+1$ and $r(d-1)-(d-t)=(r-1)(d-1)+t-1$.
For $r\ge3$ (8) gives $q\ge2+4+5=11$. Hence $r=2$, $n\le5$.
We show $t=d$. Otherwise some central element is outside $\Phi(X)$.
Write $Z=C_{2^a}\times C_{2^b}$ with $a\le b$. By the preceding
centre formula and rank two, the two factors are exactly the
nontrivial cyclic fixed shear factor and the cyclic $W_l$ factor,
respectively; in particular $2^a\le l<2^b$.

* If $a=1$, the full-order element of $Z\cap\Phi(X)$ supplied by
  (6), together with $Z[2]$, generates $Z$. Thus a central involution
  is outside $\Phi(X)$ and splits off by choosing a maximal subgroup
  $H$ missing it. Then $X=H\times C_2$, $H$ nonabelian and
  $|H:Z(H)|=2^m$. By O2 §2 (1), the two shear groups give
  $|A|\ge 8|\operatorname{Aut}H|$ (at least four maps $H\to C_2$
  and two maps $C_2\to Z(H)$). Gaschütz gives $q\ge m+4$,
  so (7) forces $n\ge6$.
* If $a\ge2$, $l\ge4$ and $|M_X|\ge|Z[4]|=16$. Also
  $Z[2]\le\Phi(X)$. For a central element outside $\Phi(X)$,
  choose a linear functional on $X/\Phi(X)$ taking value 1 there.
  Shifting by this functional times any element of $Z[2]$ gives four
  automorphisms with distinct restrictions to $Z$, since the shifts
  are trivial modulo $\Phi(X)$. Thus $q\ge m+2$ and (7) again gives
  $n\ge6$.

Both contradict $n\le5$. With $t=d$, (8) now gives
$d=t=3$, $3\le n\le4$, $v\le3$, $q\in\{9,10\}$. Since $a<b$,
$a=1$ and $b=n-1$. Write $W$ as three cyclic factors of orders
$2^{w_1}\ge2^{w_2}\ge2^{w_3}$. A quotient decreases each ordered
cyclic factor (compare the dimensions of $2^{j-1}U/2^jU$ and its
quotient for each $j$). So (6), (8) imply
$$
 q\ge v+n+\sum_{j=2,3}(1+\min(w_j,n-1)).
 \tag{9}
$$
Also $\exp Z(I)\le2^{n-1}$: lifting a central coset gives a commutator
homomorphism to $Z$ killed by $2^{n-1}$. Therefore
$\exp W\le 2^{n-1}\exp(I/Z(I))$.

* If $v=2$, $I/Z(I)=C_2^2$, so $|I'|=2$ by the alternating
  commutator pairing on two generators, and $w_1\le n$.
  By (9) the possible $(q,n)$ are $(9,3),(10,3),(10,4)$.
  In the first and last cases $w_2=w_3=1$; in the middle case
  $w_3=1$. Thus $\log|W|\le5,7,6$, respectively. But
  $\log|W|=m-1\ge q+1-n$ gives $7,8,7$, respectively.
* If $v=3$, (9) forces $(q,n)=(10,3)$, $w_2=w_3=1$ and
  (7) gives $m=9$. For $I/Z(I)=C_2^3$, $|I'|\le8$ by the
  three basic commutators of order at most two, and $w_1\le3$.
  Thus $\log|W|\ge6$ but $\log|W|\le5$. Otherwise this noncyclic
  order-eight quotient has exponent four and $|I'|\le4$, giving
  $\log|W|\ge7$ but $w_1\le4$, hence $\log|W|\le6$.
  To see the derived bound: $C_4\times C_2$ gives one commutator
  of order at most two. For $D_8$ take lifts $x,y$ of generating
  reflections. Their squares are central, so each inverts
  $c=[x,y]$, whose square is central. Thus $c^4=1$ and $I'=\langle c\rangle$.
  For $Q_8$ use lifts $x,y$ of its usual generators; $c$ equals
  both $x^2$ and $y^2$ modulo $Z(I)$, so centralizes both, impossible
  since its image is nontrivial in $I/Z(I)$.

This proves $q\ge11$. Multiplying by the shear weight in (7) proves
the uniform twisted bound. The maximum inequality follows from
$|Y|=|M_X||A|$ at an outgoing edge from a maximum. This improves
D1(c)3–4 without using the binary order census or assuming an
ordinary Aut-orbit of the $X_i$.

### 5. Nondirect components: the equality issue

Work locally, suppressing $p$. Put $C_i=Z(P_i)\cap N_i$,
$r_i=d(C_i)$, $d=d(Q)$, and
$$
 M_i=\{u\in Z(N_i):[P_i,u]\le C_i\},\qquad
 S_i=\{\tau_f:x\mapsto x f(\pi_i x)\mid f:Q\to C_i
       \text{ a homomorphism}\}.
$$
Use $R_i$ **locally** for the kernel in (3), not the soluble radical.
By N1f(f), $S_i\simeq\operatorname{Hom}(Q,C_i)$ is normal in the
successor and centralizes $\Delta(P_i)$, $R_i=N_{i+1}$ under (3),
and $S_i\cap\Delta(P_i)=\Delta(M_i)$ by the inner-shear criterion.
Here $\ker\Delta=C_i$. Hence
$$
 |N_{i+1}|\ge |S_i|\max(p,[N_i:M_i])
 \ge p^{1+d r_{i-1}+(d-1)r_i}\ge p^{2d^2-d+1}.
 \tag{10}
$$
Indeed $R_i=S_i$ would give central kernel at the successor and
then directness. For the second inequality $A=S_{i-1}[p]$ has rank
$d r_{i-1}$ and centralizes $\Delta(P_{i-1})$, which together with
$N_i$ generates $P_i$. Thus $A\cap M_i=A\cap C_i$. If $N_i$ is
nonabelian, $AM_i$ is abelian proper; otherwise $A\le C_i$.
In both cases the maximum is at least $p[A:A\cap C_i]$. Now
$|S_i|\ge p^{d r_i}$ and $r_i\ge d$.

By N1f(g), a level below 18,432 would have order exactly 9216, with
$K=(72,40)$ or $(72,41)$, $Q=D_8$ or $Q_8$ respectively, and local
$|N_{i,2}|=128$. Indeed for odd $p$ one already has
$|K|\ge2p^3$, $|N_i|\ge p^7$; for $p=2,d\ge3$ the kernel order
alone is at least $2^{16}$. For $p=2,d=2$ one needs $|K|<144$,
and the N1f Check 1 census below applies. For either exceptional
base $r_K$ is onto, so (4) forces $\Lambda_i=\operatorname{Inn}Q$,
excluding directness.

Here is the further argument of **N1f verifier finding 9**, not part of
the originally verified N1f(g) bound. Suppose $|N_{j+1,2}|=128$ over
either exceptional base. Work at $2$ and write $B=P_j$, $U=N_j$,
$D=C_j$, $M=M_j$, $A=S_{j-1}[2]$. Equality in (10) gives
$r_{j-1}=r_j=2$, $|A|=16$, $|S_j|=16$. Since $|A\cap D|\le4$,
$U$ is nonabelian. Consequently $[U:M]\ge2[A:A\cap D]\ge8$,
and equality is forced throughout:
$$
 |A\cap D|=4,\quad H=AM,\quad [U:H]=2,\quad R_j=S_j\Delta(U).
$$
The action of $U$ on $A$ has kernel $H$, since $H$ centralizes $A$
and $A$ is not central in $U$. The action of $B$ has this same image
of order two since $\Delta(P_{j-1})$ centralizes $A$. In characteristic
two an involution minus the identity has square zero, so
$[B,A]\le A\cap D$. Also $[B,M]\le D$ and $M/D$ embeds in
$S_j\simeq C_2^4$. Thus $H/D$ is central elementary abelian in $B/D$.
The projection and the action together give $B/H\simeq Q\times C_2$:
the kernel of the first supplies the full second factor.

The successor $P_{j+1}=S_j\Delta(B)$ has $S_j$ central, and
$L=S_j\Delta(H)$ is central elementary abelian of order
$16[H:M]=64$. Indeed $S_j\cap\Delta(B)=\Delta(M)$.
Then $P_{j+1}/L\simeq B/H=Q\times C_2$ compatibly with the
projection to $Q$. The central involution of $Q$ lifts centrally
with order two in $B$ by (3); its image under $\Delta$ gives such
a lift of $(z_Q,1)$ in $P_{j+1}$.

Take lifts $a,b,x$ of the standard generating reflections (respectively
quaternion generators) of $Q$ and the extra involution. Then
$z=[a,b]$ differs from this central lift by an element of $L$, so is a
central involution outside $L$. With $\epsilon=0$ for $D_8$ and 1 for
$Q_8$, the following five vectors belong to $L$:
$$
 a^2 z^\epsilon,\quad b^2 z^\epsilon,\quad x^2,\quad [a,x],\quad [b,x].
$$
These relations, $[a,b]=z$ and central elementary abelian
$\langle z\rangle\times L$ present the group: collection gives at most
$2^3 2^7=1024$ words and the actual order is $8\cdot128=1024$.
If the vectors span dimension at most four, an order-three map on
two complementary coordinates of $L$, fixing all other generators,
preserves the relations and acts trivially on $Q$. This contradicts
the $2$-group property of $R_{j+1}$. Otherwise they are independent.
Swap $a,b$, fix $x,z$, interchange vectors 1 and 2 and vectors 4 and
5, and fix vector 3 and a complement. This preserves the relations
and lifts an automorphism nontrivial on $Q^{\rm ab}$, contradicting
$\Lambda_{j+1}=\operatorname{Inn}Q$. This rules out even a **single**
kernel of order 128 on these bases and proves the nondirect bound.

### 6. Combining the order bounds

O7 gives 512 directly for every member, and the following independent
combination explains which branches can approach it.

* With $K=1$, O2 §1 supplies at least one varying Sylow component.
  Apply P3 to it, not to a fixed Sylow factor. If it is odd and a
  second prime occurs, that factor has order at least eight (it is
  noncyclic and $C_2^2$ has Aut of order six), giving $3^8\cdot8=52\,488$.
  If it is binary, an odd companion is noncyclic with $p$-group Aut,
  hence larger than 511 by O7 §1 and Check 3. This gives at least
  $512^2$.
* With $K\ne1$ and all components direct, a varying direct twist
  gives at least $6\cdot8192=49\,152$ since a nontrivial centreless
  group has order at least six. A varying ordinary odd component gives
  at least $6\cdot3^8=39\,366$. A varying ordinary binary component
  needs $Q_2=1$, hence $K$ complete with odd abelianization. O5
  `O5_check_bounds` yields $|K|\ge128$, giving at least $128\cdot512$.
* Otherwise §5 applies. Finally $5^8>18\,432$. This proves the table
  and its asserted consequence. $\square$

## Computational checks

### What the previous exact calculations certify

The citations refer to the scripts and transcripts beside the final
texts in the source table. They are GAP/SmallGroups calculations,
not Lean certificates. Only the O5/N1f small-base censuses, the
ordinary minimum bound P3 (or O7 at two), and the small odd-factor
check are needed computationally for the table. The other results
clarify the scope of earlier exclusions.

* **Closed windows.** The plain census covers 92,804 IDs through
  511 (O3 §6 and C1(v) audit); identified internal edges have no
  nontrivial cycle. This alone bounds the **maximum**, not the
  minimum. C1(v), Parts A/B, supersedes a finite list of cyclic
  twists: **arbitrary** step twists, without compatibility, give no
  nonconstant cycle entirely through 511 (2,044 sources, 4,353
  arrows, 2,613 singleton strongly connected components), and no
  two-cycle with one order at most 200 and the other at most 2000
  (2,869 sources, 9,134 first-step choices, seven hits all loops).
  The second search has 1,399 final filtered partner computations;
  16 extra old-format records are not additional completed decisions.
* **Two-cycles with unrestricted partner.** O3 checked the
  prime-centre boundary: 555 prime-multiple outward rows, 164 with
  required source centre, 46 with required partner centre, 27 passing
  the unique-kernel test, no order return even among the 164.
  O4 Corollary C had 6,367 nonexceptional numerical survivors,
  3,484 after partner-centre tests, then zero, leaving 53,015
  order-256 and 16,778 order-384 residues. O4r2 eliminated both
  sets (221 and zero sent to GAP respectively), and also treated
  the unrestricted two-cycle case: 56,642 binary sources with
  binary image above 511, 671 extra partner tests, no survivors.
  O7 supersedes this for **every** period.
* **Ordinary towers.** O7 §1, Check 3 and P3 §5 use the order data at
  $4,8,\ldots,256$ (powers of two): 58,759 IDs, seven cyclic skips,
  no noncyclic shrinkage, 17 equalities, not 18. Fifteen strictly
  increase on the next step, $(8,3)$ is fixed, and $(8,2)$ maps to it.
  O7 §§2–4 resolves a possible incoming step from order at least
  512 to at most 256 by 908 quotient/centre pairs, then 37 weak
  multiplier survivors and two ties, both strict by distinct marked
  extension profiles. P3 independently uses the sharper central-map
  filter in its §5; the last pair $I=(32,2)$,
  $Z=C_8\times C_2$ violates $v+t\le8$ in **P3's** notation.
  The odd bound in P3 is theoretical. O7 Check 3 covers all 103
  IDs at $9,27,81,243,25,125,49,343$: no noncyclic $p$-group
  has $p$-group Aut there. For larger odd primes through 511 only
  $C_p^2$ can be noncyclic and inversion suffices.
* **Independent probes, not stronger premises.** C3 `C3_check9`
  tested 504 and 9,310 groups of orders $3^6,3^7$; respectively
  56 and 262 had two generators, class at least three and centre
  order at least nine. Exactly 6 and 43 also had $3$-group Aut,
  each with $|\operatorname{Aut}P|\ge3|P|$. These data alone
  do not exclude an excursion out of the family. C4's genuine Aut
  calculations for $4\le m\le8$ gave second orders $2^{m+8}$;
  `AutomorphismGroupPGroup(G).group` is **not** an Aut construction.
  D1(c)4 leaves exactly 11 first-filter survivors through 128,
  all at 128: indices 45, 46, 47, 54, 55, 62, 70, 107, 109, 841, 846.
  For the forced twist $C_2$, four successors fail the binary Aut
  test and seven the $W_2$ exponent test. D1's old lower bounds
  were 256 at every member, 512 at a maximum, not 512 everywhere.
* **Bases.** O5 `O5_check_bounds` found 95 nontrivial centreless
  bases through 127, 14 with odd abelianization and none of those
  complete. N1f(e), Check 1: 90 nontrivial centreless bases through
  120, ten passing the base filters, including eight complete with
  abelian quotient. Of 104 through 143 the only nonabelian nilpotent
  quotients are $(72,40)\mapsto D_8$, $(72,41)\mapsto Q_8$; induced
  image orders 8 and 24, both full, with inner orders 4. The older
  `N1f_check1` printed a **one-step** minimum 2304; 9216 is deduced
  from the two-step (10), not from that printout. The exclusion of
  equality in §5 goes beyond N1f(g).

### Fresh GAP 4.16.1 runs in this directory

* `S1_check.g` → `S1_check.out`: supplementary independent search
  for a twisted descent to 2048 with $|\operatorname{Aut}X|=512$.
  Here $|M_X|=4$, $r=2$, $3\le n\le5$, $6\le m\le8$ by (7)–(8);
  we deliberately allow all five rank-two centre types of these
  sizes. Even without the three-generator argument, (8) permits
  replacing $U$ by $W$ with its largest cyclic order raised to at
  least $\exp Z$: the extra $d-t$ factors contribute at least
  $2^{r(d-t)}$, covering the determinant loss. Thus $t\le3$,
  $v\le4$. Among 267, 2,328 and 56,092 possible quotient IDs at
  orders 64, 128 and 256, respectively 5, 8 and 4 pairs pass these
  size and exponent filters; 0, 0 and 1 survive the multiplier
  exponent filter (P3 §5), and zero survive the weak orbit count
  of O7 §3 with 512 in place of 256. This is not used in §4.
* `S1_check2.g` → `S1_check2.out`: re-read all 58,759 binary census
  indices from `../../search/out/ag_*.txt`, verified cyclic skips,
  and constructed genuine Aut and second Aut for **all** equality
  cases. Totals `[15,1,1]` as above, and no non-elementary centre
  exponent persists across an equality. This is an audit, not a
  fresh construction of all 58,759 images.
* `S1_check3.g` → `S1_check3.out`: fresh O7 incoming-edge search.
  For quotient orders $8,16,32,64,128$ the pair counts were
  $2,9,30,144,723$; the weak survivors $0,1,7,14,15$. Using
  `SchuMu(I,2)` we tested all 824 multiplier maps on commutator
  rows of lifts of central involutions against a generating set.
  A row annihilated by the map is precisely a central involution
  with central lift; a nontrivial excess centre in a $2$-group
  always gives such an involution in the quotient. This is P3 §5's
  test for O7 §3's $b_*$. Both ties had
  $|\operatorname{Aut}I||\operatorname{Aut}Z|=6144$, 64 maps and
  $b_*=24$. Actual pushouts gave $(\exp,|\gamma_3|)$ equal to
  $(8,2),(8,4)$ for $((32,2),C_2\times C_8)$ and
  $(8,16),(16,16)$ for $((128,2),C_2^2)$. Thus each has multiple
  isomorphism types, making O7 (5) strict. An earlier implementation
  with generic `EpimorphismSchurCover` timed out after order 16;
  only the completed specialized run is counted and retained.
* `S1_screen.g` → `S1_screen.out`: self-contained, no data files.
  The screen re-enumerates the centreless bases through 143, computes
  the exceptional quotient actions and repeats the odd-abelianization
  test. It checks the forbidden actions in §5 using the central
  multiplication cocycle on **all** $8^2$ pairs of normal-form
  representatives for each quotient type and each binary relation
  matrix up to row operations. The 374 row spaces in dimension five
  have ranks 0–5 with counts $1,31,155,155,31,1$; thus 748 cases.
  Changing basis of $L$ is exactly left row operations on the
  six-by-five matrix. The correction for swapping $a,b$ is the
  product of their two bits times $z$. It also enumerates the
  arithmetic alternatives in §4 and tests the index-four/eight
  derived bounds on all nonabelian binary groups through 128.
  It visits 339 binary IDs at orders 4 through 64 and the 103 odd
  IDs above, computes noncyclic Aut, checks the shift estimate,
  (6)'s local upper bound on nonabelian binary inputs with binary
  Aut of size at most 65,536, and constructs twists by $C_2,C_4$
  for nonabelian binary inputs through 32 with binary Aut to test
  generator gain and exponent monotonicity. The six larger binary
  equalities at 128/256 are recomputed. Positive and negative
  controls include $(8,3)\to(8,3)$ and
  $(64,31)\to(64,196)$ with second order 4096. Result: `SCREEN PASS`
  (65.44 seconds including startup in the final run).
  The screen is evidence for computable steps, not an enumeration
  of unknown cycles.

To reproduce, from this directory pass each `.g` file to GAP 4.16.1
with `-q -b -o 8g` and closed stdin under `timeout -s KILL 900`
(570 for the screen). No `Read` is needed. Only `S1_check2.g`
reads the earlier raw census. Require `DONE` or the unique final
`SCREEN PASS`, not merely process exit status.

## Relevance

The small plain and twisted graphs do not justify reducing an unrestricted
period to a bounded graph. The minimum argument in §4 instead uses the
**previous** semidirect product to force three generators and the
**next** one to force a large order drop. It raises the twisted
one-member bound from 256 to 8192, and combines with the exceptional
cover obstruction to isolate ordinary $2$- and $3$-groups below
18,432. Neither a cycle nor a general impossibility proof is obtained.

