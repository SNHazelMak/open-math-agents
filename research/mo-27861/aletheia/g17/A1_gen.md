# A1 — The $2$-group and global order barriers for periodic Aut-towers

## Claim

Let $H_{i+1}\cong\operatorname{Aut}(H_i)$ be a nonconstant periodic
sequence of finite groups, so that $H_{r+i}\cong H_i$ for some $r\ge2$
and $H_{i+1}\not\cong H_i$. Then:

1. If all the $H_i$ are $2$-groups, every $|H_i|$ is divisible by
   $2^{10}$ (in particular $|H_i|\ge1024$).
2. For an arbitrary such orbit of finite groups, every member has order at
   least $1024$. Every member of order below $18432$ is a $p$-group, and
   its prime is $2$ or $3$.

Here “member of a $2$-group orbit” means exactly a group in a cycle of
finite $2$-groups; no bound on the other members or on the period is
being assumed in deriving a bound for one member.

## Proof

### 1. The selected edge and the residual order-$512$ case

We use the verified extremal theorem P3
([g14/P3_gen.md](../g14/P3_gen.md), audited in
`g14/P3_ver1.md`) as follows. A nonconstant periodic Aut-orbit of
$p$-groups has no abelian member and every member has order at least
$2^9$ when $p=2$; the exponent of $Z(H)\cap\Phi(H)$ is constant around
the orbit. P3 also proves that this exponent is at least $2^2$ in the
case $p=2$ unless the centre is elementary abelian; in the latter
case it gives the much stronger bound $|H|\ge2^{11}$.

Suppose, for a contradiction, that a nonconstant $2$-group orbit has a
member of order $512$. Choose $P$ exactly as in P3 §1:

* if orders are not all equal, $P$ is the source of an edge entering a
  minimum-order member from a strictly larger member; then
  $A:=\operatorname{Aut}P$ has minimum order and $|A|<|P|$;
* if all orders are equal, choose a member $P$ with centre of maximum
  order, breaking further ties as in P3, so that
  $|Z(\operatorname{Aut}P)|\le|Z(P)|$.

In either convention the local hypotheses P2(C), used in P4, hold.
Since $|P|\ge512$ and the orbit contains a member of order $512$, the
chosen successor has $|A|=512$. Put
\[
 Z=Z(P),\quad I=P/Z,\quad |I|=2^m,\quad |Z|=2^n,\quad W=I^{\rm ab}.
\]
P3/P4 give:
\[
 \exp Z\ge4,\qquad 4\le m\le8,\qquad 16\le |I|\le256,
\]
and $I$ is nonabelian. The lower bound $m\ge4$ follows from the full
P4 finite reduction; the upper bound follows from Webb's
centre-fixing form of Gaschütz's theorem: a nonabelian finite
$p$-group has a noninner $p$-automorphism fixing its centre
pointwise, so $|A:I|=[\operatorname{Aut}P:\operatorname{Inn}P]\ge2$.

No unproved “no abelian direct factor” hypothesis is hidden here.
P4's Step 1a proves that $P$ has no nontrivial abelian direct factor.
Equivalently, only for the purpose of its numerical filter, P4 Step
1b proves directly the weaker estimate actually used:
\[
 |\,\{ \alpha\in\operatorname{Aut}P:\alpha\text{ is trivial on }P/Z\}\,|
 \ge |\operatorname{Hom}(U',Z)|,
\]
where $U'$ is $I^{\rm ab}$ with one largest cyclic factor replaced by
$\operatorname{lcm}(2^{e_1},\exp Z)$. Thus the finite search does not
depend on the stronger equality
$|T|=|\operatorname{Hom}(P^{ab},Z)|$ for an input with an abelian
direct factor.

### 2. Audit of the finite reduction

The revised P4 theorem
([g15/P4_rev.md](../g15/P4_rev.md), audited in
`g15/P4_ver2.md`) applies the following necessary conditions:

* P2(A) and P2(A1): $Z(I)$ embeds in
  $\operatorname{Hom}(W,Z)$, with the strict inequality
  \[
  |\operatorname{Hom}(W,Z)|<|Z|\,|Z(I)|.
  \]
* The raised-Hom count
  $|I:Z(I)|\,|\operatorname{Hom}(U',Z)|\le512$.
* Davitt's small-central-quotient theorem, Ban–Zhang–Yu/Webb
  hypotheses exactly as stated in P3, and the cyclic-centre exponent
  condition (F1).
* The Schur-cover condition
  \[
  |\operatorname{Aut}I|\,|\operatorname{Aut}Z|
     \le512\,R,
  \]
  where $R$ counts maps $M(I)\to Z$ for which every nontrivial involution
  of $Z(I)$ has a noncentral lift. The zero map is never counted, so the
  preliminary “raw” inequality is strict.

The $m\le6$ search runs over every SmallGroups ID. The $m=7$ search runs
over every group of order $128$; P4 handles IDs $1$–$1090$, and P6
handles IDs $1091$–$2328$. The $m=8$ search runs over every group of
order $256$: P4 excludes IDs $1$–$332$ and $28047$–$56092$, and P6
handles IDs $333$–$28046$. This is all $1$–$56092$ IDs, not a sample.

For $m=8$, P6
([g16/P6_gen.md](../g16/P6_gen.md), audited in
`g16/P6_ver1.md`) closes a genuine gap in the cheaper P4 calculation.
Here $|A:I|=2$. Webb gives a noninner centre-fixing automorphism, and
therefore **every** automorphism fixes $Z$. Thus the central
automorphism group $T$ is exactly $\operatorname{Hom}(W,Z)$ and
$|T|=2^h$. The P3 counting conditions give
\[
 h\in\{u,u+1\},\qquad u=\log_2|Z(I)|.
\]
If $h=u$, then
$Z(I)\cong\operatorname{Hom}(W,Z)$; if $h=u+1$, then
$A=\operatorname{Inn}P\cdot T$ is a central product with $Z(A)=T$.
Applying P3's centre-exponent rigidity to the *successor* $A$ yields,
in the latter case,
\[
 \exp\bigl(Z(I)\cap\Phi(I)\bigr)\ge\exp Z.
\]
P6 also proves $\exp W\ge\exp Z$. These are necessary invariant tests,
not assumptions on a hypothetical cycle. They leave exactly five raw
Schur-cover candidates at $m=8$:
\[
 I=\mathrm{SmallGroup}(256,i),\quad
 i\in\{1984,2198,3922,14369,14843\},\quad Z\cong C_4.
\]
The exact good-map computation gives $R=0$ for all five. Hence no
$m=8$ pair survives, and no $m=7$ pair survives outside IDs
$2,65,75$.

The P4 and P6 reductions together therefore leave exactly the
following 21 pairs $(I,Z)$:

* $(16,3)$ with
  $Z\in\{C_8\times C_4,C_{16}\times C_2,C_{32}\}$;
* $(32,2)$ with $C_8\times C_2$;
* $(32,6)$ with $C_{16}$;
* $(32,9)$ with $C_8\times C_2$ or $C_{16}$;
* $(32,24)$ with $C_{16}$;
* $(64,i)$ with $C_8$, for
  $i\in\{8,18,32,34,35,67,90,91,99,123\}$;
* $(128,2)$ with $C_4\times C_2$;
* $(128,65)$ with $C_4$;
* $(128,75)$ with $C_4$.

This proves, without another census step, that every possible
order-$512$ edge has one of these 21 central-quotient/centre pairs.

### 3. Exhaustion and exclusion of the 21 pairs

P5 ([g16/P5_gen.md](../g16/P5_gen.md), audited in
`g16/P5_ver1.md`) is the exact extension-theoretic calculation for
these pairs. We recall why it is exhaustive.

For fixed $I$ and $Z$, take a Schur cover $C\twoheadrightarrow I$
with stem kernel $K$ and set $W=I^{\rm ab}$. If $2^e=\exp Z$, form the
fibre product
\[
 Y=C\times_W\prod C_{e d_j},\qquad
 R=\ker(Y\twoheadrightarrow I),
\]
where $d_j$ are the cyclic factors of $W$. Every central extension of
$I$ by $Z$ of exact centre $Z$ is a quotient
\[
 (Y\times Z)/\{(r,\lambda(r)^{-1}):r\in R\},
 \qquad \lambda\in\operatorname{Hom}(R,Z),
\]
for a homomorphism $\lambda$. Testing each involution of $Z(I)$ on
commutators of a lift is equivalent to having exact centre $Z$.
Changing lifts and changing automorphisms of $I$ and $Z$ define the
isomorphism actions on the resulting marked extensions.

For these 21 pairs the calculation leaves precisely:
\[
 4248\ \text{marked classes},\qquad 469\ \text{isomorphism classes}.
\]
The count is certified by the mass identity
\[
 \sum_{[P]} \frac{|\operatorname{Aut}I|\,|\operatorname{Aut}Z|}
 {|\operatorname{Aut}P|}=g,
\]
where $g$ is independently obtained by enumerating all
Schur-cover pushouts with exact centre. Positivity, verification of all
displayed representatives, and pairwise non-isomorphism prevent either
omission or duplication. The actual calculations give the universal
lower bound
\[
 |\operatorname{Aut}P|\ge1024
\]
for every one of the 469 groups, with equality for exactly six.
All 469 actual automorphism groups are $2$-groups. More strongly, if
$E(X)=\exp Z(X)$, then 357 have $E(\operatorname{Aut}P)<E(P)$, and the
remaining 112 have
$E(\operatorname{Aut}P)=E(P)$ but
$E(\operatorname{Aut}^2P)<E(P)$. P3's exponent propagation therefore
also excludes all 469 from every periodic orbit. Only the automorphism
order bound is needed for the contradiction at the selected edge.

Thus a selected edge $P\to A$ with $|A|=512$ cannot exist. The minimum
order of a nonconstant $2$-group orbit is consequently at least
$1024=2^{10}$, proving (1).

### 4. Arbitrary finite groups

We now combine part 1 with the audited global structure theorem S1
([g15/S1_gen.md](../g15/S1_gen.md), audited in
`g15/S1_ver1.md`). S1 is a one-member theorem: every member of a
nonconstant periodic Aut-orbit satisfies one of the following:

| structure of the member | bound |
|---|---:|
| ordinary $2$-group | $2^9$ before part 1 |
| odd $p$-group | $p^8$ |
| $p$-group, elementary centre on the orbit | $p^{11}$ |
| nilpotent but not a $p$-group | $52488$ |
| non-nilpotent, all covers direct | $39366$ |
| at least one nondirect cover | $18432$ |

The first line is now replaced by the proved bound $2^{10}$. For odd
primes, the smallest value $p^8$ is $3^8=6561$; for $p\ge5$ it exceeds
$18432$. The remaining three bounds in the table are respectively
greater than or equal to $18432$. Therefore every member has order at
least $1024$ (the minimum is the $2$-group case), and a member below
$18432$ can only be a $2$-group or a $3$-group. This proves (2).

## Computational checks

All fresh checks in this directory used GAP 4.16.1 and were bounded by
900 seconds and 8 GB.

* `A1_check1.g` / `A1_check1.out` reconstruct the six P5 equality
  cases from their recorded PC codes and checks exact quotient/centre,
  first-successor order $1024$, and the exponent obstruction at the
  first or second successor. Output ends `SCREEN PASS`.
* `A1_check2.g` / `A1_check2.out` re-runs the P6 structural/action
  screen. It checks centre fixing at outer index two, the
  $T=\operatorname{Hom}(W,Z)$ actions, the N1/N2a/N2b branches, the
  three surviving $128$ pairs, and the five named $256$ exceptions with
  exact $R=0$. Output ends `SCREEN PASS`.
* `A1_check3.g` / `A1_check3.out` re-runs the P4 mechanical screen:
  260 Möbius/brute-force comparisons, 53 actual automorphism-order
  inequalities, all 18 small-quotient survivors, the P2(A1) reduction
  to 21 pairs, and 51 raised-Hom checks. Output ends `SCREEN PASS`.

The completeness census is computer-assisted, not purely theoretical:
the P4/P6 scripts use GAP's SmallGroups catalogue and actual
automorphism/Schur-cover operations over all stated ID ranges; P5 is
the complete 469-class extension calculation and its mass certificate.
P3's theorem for $p=2$ also uses the audited 2-group census through
order $256$, while its odd-prime argument is theoretical. S1's
structural alternative and its numerical table are partly
computer-assisted through the cited prior censuses. In contrast, the
conclusion that an exact $2^9$ minimum would have to select one of the
21 pairs, and the argument that then $|\operatorname{Aut}P|\ge2^{10}$,
follow from the exact checked enumeration rather than from an
unverified heuristic screen.

## Relevance

This is a necessary condition for the open MO 27861 witness problem.
It raises the previous unconditional order floor from $512$ to $1024$
and sharpens the previous one-member trichotomy: below $18432$ any
prospective member is necessarily a $2$-group or a $3$-group. No claim
of sharpness and no existence claim is made.
