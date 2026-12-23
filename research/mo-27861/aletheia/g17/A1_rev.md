# A1 (revised) — The $2$-group and global order barriers for periodic Aut-towers

Revision of `A1_gen.md`, responding to `A1_ver1.md` (verdict *fixable*). The numerical theorem is unchanged. The repairs are in the proof:

* The extension construction uses cyclic factors of order $E\cdot d_j$ with $E=\exp Z$, as in P5. The generator text used $e\cdot d_j$ with $2^e=\exp Z$. That formula misses actual extensions.
* The 21 pairs classify the P3-selected edge into a hypothetical minimum of order $512$, not an arbitrary automorphism edge of target order $512$.
* The centre search is exactly the abelian $2$-groups with $2\le n\le 6$ and exponent at least $4$. No source-order cutoff is hidden in that range.
* The five raw order-$256$ survivors are the output of P6 on ids $333,\ldots,28046$ after its new tests. Three earlier ids passed P4's raw test and failed its exact test; they are not deferred to P6.

## Claim

Let $H_{i+1}\cong\operatorname{Aut}(H_i)$ be a nonconstant periodic
sequence of finite groups, so that $H_{r+i}\cong H_i$ for some $r\ge 2$
and $H_{i+1}\not\cong H_i$. Then:

1. If all the $H_i$ are $2$-groups, every $|H_i|$ is divisible by
   $2^{10}$ (in particular $|H_i|\ge 1024$).
2. For an arbitrary such orbit of finite groups, every member has order at
   least $1024$. Every member of order below $18432$ is a $p$-group, and
   its prime is $2$ or $3$.

The bound in (1) is a one-member bound: it is derived for each member of
a cycle of finite $2$-groups, with no bound assumed on the other members
or on the period. It is proved by excluding one selected edge into a
minimum of order $512$, in the sense of P3 §1. It does not say that every
group $P$ with $|\operatorname{Aut}P|=512$ has central quotient among the
21 pairs below. No sharpness claim and no existence claim is made.

## Proof

### 1. The selected edge and the finite centre search

We use the verified extremal theorem P3
([g14/P3_gen.md](../g14/P3_gen.md), audited in `g14/P3_ver1.md`).
A nonconstant periodic Aut-orbit of $p$-groups has no abelian member.
Every member has order at least $2^9$ when $p=2$, and at least $p^{11}$
if any centre on the orbit is elementary abelian. The exponent of
$Z(H)\cap\Phi(H)$ equals $\exp Z(H)$ and is constant around the orbit.
For $p=2$ that exponent is at least $4$ unless the centre is elementary
abelian, in which case the order bound is already $2^{11}$.

Thus the only way a nonconstant $2$-group orbit can fail (1) is to have
minimum order exactly $512$, with no elementary centre. Suppose that
happens. Choose $P$ exactly as in P3 §1, and write
$A=\operatorname{Aut}P$:

* if the orders are not all equal, $P$ is the source of an edge entering
  a minimum-order member from a strictly larger member, so $|A|$ is the
  minimum and $|A|<|P|$;
* if all orders are equal, choose a member $P$ of maximum centre order,
  with the further tie-break of P3, so that $|Z(A)|\le|Z(P)|$. The
  second iterate then also has order $512$.

In either case the local hypotheses P2(C) hold, and the chosen successor
has order $512$. This is the only edge to which the list below applies.
An arbitrary group with automorphism group of order $512$ need not have
one of these central quotients. The direct product of the dihedral group
of order $16$ with $C_4$ has automorphism order $512$, central-twist
group of order $64$, and central quotient of order $8$. It is not one of
the 21 pairs. The varying-order case uses a descent into the minimum; the
constant-order case uses the maximum-centre tie-break. Neither case
bounds an arbitrary predecessor.

Put
\[
 Z=Z(P),\quad I=P/Z,\quad |I|=2^m,\quad |Z|=2^n,\quad W=I^{\rm ab},
\]
and write $2^{e_1}=\exp W$, $v=\log_2|I:Z(I)|$ and
$u=\log_2|Z(I)|$. P3 and P2(C) give $\exp Z\ge 4$, class at least $3$,
$I$ nonabelian, $n\ge 2$ and $v\ge 2$. Webb's centre-fixing form of
Gaschütz's theorem supplies a noninner automorphism fixing $Z$ pointwise,
so $|A:I|\ge 2$ and therefore $m\le 8$. The minimum order gives
$m+n\ge 9$. Before the finite filters the range is $3\le m\le 8$, not
$m\ge 4$.

P4 Step 1a
([g15/P4_rev.md](../g15/P4_rev.md), audited in `g15/P4_ver2.md`)
proves that this selected $P$ has no nontrivial abelian direct factor.
Adney–Yen then gives $|T|=|\operatorname{Hom}(P^{\rm ab},Z)|$, where $T$
is the group of automorphisms trivial on $I$. Let $U'$ be $W$ with its
largest cyclic factor replaced by a cyclic factor of order $\exp Z$, and
set $t_0=\log_2|\operatorname{Hom}(U',Z)|$. The abelianization dominates
$U'$, so $\log_2|T|\ge t_0$. Since $T\cap\operatorname{Inn}P\cong Z(I)$,
\[
 |I:Z(I)|\,|\operatorname{Hom}(U',Z)|\le |A|=512,
\]
hence $v+t_0\le 9$. Here $W$ needs at least two generators. The raised
largest factor contributes
$|\operatorname{Hom}(C_{\exp Z},Z)|=|Z|=2^n$, and the remaining factors
contribute at least $2$ together. Thus
\[
 9\ge v+t_0\ge 2+n+1,
\]
so $2\le n\le 6$. The centre search is exactly the abelian $2$-groups of
order $2^n$ in that range with exponent at least $4$. It does not assume
$|P|=512$. In particular the pair $(128,2)$ with $Z\cong C_4\times C_2$
has source order $1024$ and is included: it is a possible drop onto a
minimum of order $512$.

The weaker estimate $|T|\ge|\operatorname{Hom}(U',Z)|$ from the redundant
P4 Step 1b is not equivalent to the absence of an abelian direct factor.
The search uses Step 1a. Step 1b is not used. If it is consulted, the
shears are separated only after cancelling the central shift on the
purely nonabelian factor, as in `P4_ver2.md`, finding 4.

The filters actually applied to each admissible centre, all necessary for
the selected edge, are:

* the counting bound $v+t_0\le 9$;
* the termwise embedding $Z(I)\hookrightarrow\operatorname{Hom}(W,Z)$;
* P2(A1): $|\operatorname{Hom}(W,Z)|<|Z|\,|Z(I)|$;
* the multiplier test $\exp M(I)\ge\exp Z(I)$;
* (F1): if $Z$ is cyclic, then $e_1\ge 2$, that is $\exp W\ge 4$;
* (F2): if $m\le 4$, Davitt's theorem forces $|P|$ to divide $|A|$, hence
  $m+n=9$;
* the Schur-cover inequality of §2.

Ban–Zhang–Yu is an odd-prime theorem and is not used in this $2$-group
search. At $m=3$ the only pair that reaches F1 is
$I=\mathrm{SmallGroup}(8,3)$ with $Z\cong C_{64}$ and $W\cong C_2\times C_2$.
It has cyclic centre and $\exp W=2$, so F1 removes it. The lower bound
$m\ge 4$ is this reduction, not an a-priori constraint.

### 2. The quotient search, including the raw survivors

Write $h=\log_2|\operatorname{Hom}(W,Z)|$. The revised P4 theorem runs
the filters of §1 over every SmallGroups id for $3\le m\le 6$, over ids
$1,\ldots,1090$ for $m=7$, and for $m=8$ over ids $1,\ldots,332$ and
$28047,\ldots,56092$. P6
([g16/P6_gen.md](../g16/P6_gen.md), audited in `g16/P6_ver1.md`)
covers the complementary ranges: order-$128$ ids $1091,\ldots,2328$, and
order-$256$ ids $333,\ldots,28046$. These intervals meet and do not
overlap. There are $2328$ groups of order $128$ and $56092$ groups of
order $256$, so the union is the whole catalogue, not a sample.

For the Schur-cover test, let $R$ be the number of homomorphisms
$M(I)\to Z$ for which every nontrivial involution of $Z(I)$ has a
noncentral lift. The zero map fails that test, because $Z(I)$ has an
involution. The preliminary raw inequality is therefore strict,
\[
 |\operatorname{Aut}I|\,|\operatorname{Aut}Z|
   < 512\,|\operatorname{Hom}(M(I),Z)|,
\]
while the exact inequality $|\operatorname{Aut}I|\,|\operatorname{Aut}Z|\le 512\,R$
is not strict. Webb's theorem fixes the centre pointwise; it does not say
that an automorphism acts trivially modulo the centre.

On the selected edge with $m=8$ one has $|A:I|=2$. The centre-fixing
subgroup contains the inner automorphisms and a noninner automorphism, so
it is all of $A$. The automorphisms trivial on $I$ are then exactly the
shifts $x\mapsto xf(x)$ for $f\in\operatorname{Hom}(W,Z)$, with additive
composition, because each such shift fixes $Z$. They centralize $I$ and
meet it in $Z(I)$, so $h-u\in\{0,1\}$. If the largest cyclic factor of
$W$ were smaller than $\exp Z$, replacing it by a factor of order
$\exp Z$ would strictly increase the Hom order and contradict
$t\ge t_0$. This is P6's test (N1): $\exp W\ge\exp Z$.
If $h=u$, then $T=Z(I)$. If $h=u+1$, then $A=IT$ is a central product
with $Z(A)=T$, and
\[
 Z(A)\cap\Phi(A)=\bigl(Z(I)\cap\Phi(I)\bigr)T^2.
\]
Since $\exp T^2<\exp Z$, P3 applied to the successor $A$ forces
$\exp(Z(I)\cap\Phi(I))\ge\exp Z$. These are necessary tests on the
selected edge, not assumptions about a hypothetical cycle.

After those tests, P6's range $333,\ldots,28046$ leaves exactly five raw
Schur-cover candidates, all with $Z\cong C_4$:
\[
 I=\mathrm{SmallGroup}(256,i),\qquad
 i\in\{1984,2198,3922,14369,14843\}.
\]
The exact count is $R=0$ for each, so none survives. This statement is
only about that P6 range. In P4's completed prefix, ids $192$, $193$ and
$332$ with $Z\cong C_4$ pass the raw inequality and fail the exact one,
with $R=4,0,2$ respectively. They are excluded by P4; they are not claimed
to survive P6's extra tests. Id $333$ with $Z\cong C_4$ likewise fails
the exact test, with $R=2$, and it lies in the P6 range, so the hand-off
at $332/333$ leaves no gap. The upper run $28047,\ldots,56092$ has no
survivor. For $m=7$, P6 needs no new theory: P4's Schur test already
rejects every cheap pair in $1091,\ldots,2328$.

P4 and P6 together leave exactly 21 pairs $(I,Z)$ for the selected edge:

* $(16,3)$ with
  $Z\in\{C_8\times C_4,\ C_{16}\times C_2,\ C_{32}\}$;
* $(32,2)$ with $C_8\times C_2$;
* $(32,6)$ with $C_{16}$;
* $(32,9)$ with $C_8\times C_2$ or $C_{16}$;
* $(32,24)$ with $C_{16}$;
* $(64,i)$ with $C_8$, for
  $i\in\{8,18,32,34,35,67,90,91,99,123\}$;
* $(128,2)$ with $C_4\times C_2$, necessarily of source order $1024$;
* $(128,65)$ with $C_4$;
* $(128,75)$ with $C_4$.

Every other central quotient is incompatible with a selected edge onto a
minimum of order $512$.

### 3. The 21 pairs, with the corrected fibre product

P5 ([g16/P5_gen.md](../g16/P5_gen.md), audited in `g16/P5_ver1.md`)
enumerates the central extensions for these pairs. The construction
below is P5 §1. The generator text of A1 replaced it by a different
formula, which is not used.

Fix one pair. Let $E=\exp Z$, not its base-$2$ logarithm, and let
$W=\prod_j C_{d_j}$. Take a Schur cover $C\twoheadrightarrow I$ with stem
kernel $K$. For these 21 pairs the recorded `BASE` rows have $\exp K$
dividing $E$. Form
\[
 D=\prod_j C_{E d_j},\qquad
 Y=C\times_W D,\qquad
 R=\ker(Y\twoheadrightarrow I).
\]
Then $R=K\times\prod_j C_E$. By the Hopf formula, as proved in P5 §1, the
relation module maps isomorphically onto the multiplier subgroup of $R$
and reduces its free lattice quotient modulo $E$. Every homomorphism from
the relation module to $Z$ therefore factors through $R$. Every central
extension of $I$ by $Z$ with exact centre $Z$ arises as
\[
 (Y\times Z)/\{(r,\lambda(r)^{-1}):r\in R\},
 \qquad\lambda\in\operatorname{Hom}(R,Z).
\]
Changing lifts changes the free coordinates by elements of $d_j Z$, so
those rows are the quotients $Z/d_j Z$. An extra centre would project onto
a nontrivial $2$-subgroup of $Z(I)$ and hence contain an involution of
$Z(I)$. Testing the commutators of one lift of each such involution is
necessary and sufficient for the centre to be exactly $Z$.

The formula with factors $C_{e d_j}$, where $2^e=E$, is not this
construction. It fails on a group that the census contains. The third
equality case, PC code `83249150839585634398777855942198262`, has order
$512$, quotient $(16,3)$, centre $C_{32}$ and $W\cong C_2\times C_4$, but
abelianization $C_2\times C_{64}$. Here $e=5$, so the incorrect factors
are $C_{10}\times C_{20}$. That group splits over $W$ with kernel
$C_5^2$. The cover is stem, so its abelianization is $W$. Every quotient
of the resulting fibre product times $C_{32}$ has $2$-primary
abelianization of exponent at most $32$, and cannot be this group. The
corrected factors are $C_{64}\times C_{128}$. The census counts do not
depend on the misprinted formula.

For the mass certificate, fix a pair and write
$H=|\operatorname{Hom}(W,Z)|$ and
$q=|\operatorname{Aut}I|\,|\operatorname{Aut}Z|$. Let $g$ be the number
of homomorphisms $K\to Z$ that give exact centre, not the number of
distinct unmarked pushouts. There are $Hg$ marked classes. The marking
action has orbit length $Hq/|\operatorname{Aut}P|$ on the class of $P$.
Summing over the isomorphism types of that pair gives the mass identity
\[
 \sum\frac{q}{|\operatorname{Aut}P|}=g.
\]
It is an identity for each pair separately. Positivity of the summands,
the explicit representatives, and the separate non-isomorphism test are
all required: the identity alone does not distinguish omitted types from
duplicated ones. Across the 21 pairs these data give
\[
 4248\ \text{marked classes and}\ 469\ \text{isomorphism types}.
\]
Of the 469 groups, 375 have order $512$ and 94 have order $1024$; the
latter are exactly the extensions of $(128,2)$ by $C_4\times C_2$.
Every automorphism group has order at least $1024$, and the bound is
attained by six types. All 469 first successors are $2$-groups. This
contradicts $|A|=512$ on the selected edge. The exponent drop is not
required for that contradiction.

The same 469 groups are excluded from every periodic Aut-orbit, not only
from the selected edge, by P5 §3 rather than by a claim that every
computed second successor is a $2$-group. On a hypothetical periodic
tower through one of them, nilpotence propagates backwards along inner
groups, and a noncyclic $2$-group with nilpotent automorphism group has
$2$-group automorphism group. The centre exponent is then nonincreasing,
hence constant. The recorded successors have a strictly smaller centre
exponent at the first step for 357 types and at the second step for the
other 112. P5's audit records five second successors that are not $2$-groups,
including one of order $24576$. The uniform obstruction is the exponent
drop on the hypothetical cycle, not an identification of those five
groups with $2$-groups.

### 4. Arbitrary finite groups

Combine (1) with S1
([g15/S1_gen.md](../g15/S1_gen.md), audited in `g15/S1_ver1.md`).
S1 is a one-member theorem. On a nonconstant periodic Aut-orbit the
centreless quotient $G/Z_\infty(G)$ is independent of the member, and the
set of primes dividing the centre is constant. The order bounds are:

| structure of the member | bound |
|---|---:|
| ordinary $2$-group | $2^9$ before (1), hence $2^{10}$ after (1) |
| odd $p$-group | $p^8$ |
| $p$-group, elementary centre on the orbit | $p^{11}$ |
| nilpotent but not a $p$-group | $52488$ |
| non-nilpotent, all covers direct | $39366$ |
| at least one nondirect cover | $18432$ |

If any member is a $2$-group, its upper central series reaches the group,
so the invariant centreless quotient is trivial and every member is
nilpotent. The constant centre-prime set is then $\{2\}$. A nontrivial
Sylow subgroup of a nilpotent group meets the centre, so every member is
a $2$-group. Part (1) applies to the whole orbit.

If no member is a $2$-group, the remaining bounds are at least $3^8=6561$.
For $p\ge 5$, $p^8>18432$. The three non-$p$-group bounds are at least
$18432$. Therefore every member has order at least $1024$, and a member
of order below $18432$ is a $2$-group or a $3$-group. The restriction to
these two primes was already in S1; (1) raises the $2$-group floor from
$512$ to $1024$. This proves (2).

## Computational checks

The numerical theorem depends on the audited computer-assisted censuses
P3, P4, P5, P6 and S1. This revision does not repeat those GAP searches.

Five `gap` processes were already running on the shared machine. None was
started for this revision, and none was stopped.

The independent Python audit `A1_ver1_check.py` was re-run with
`python -B`. The transcript is `A1_rev_audit.out`. It passed:

* dihedral controls, including $D_{16}\times C_4$ with automorphism order
  $512$ and central-twist order $64$;
* P4's 58 raw survivor records, reduced by F1/F2 and strict (A1) to the
  same 21 pairs, with ids $192,193,332,333$ and $Z\cong C_4$ passing the
  raw test and failing the exact test at $R=4,0,2,2$;
* P6's four contiguous order-$256$ runs on $333,\ldots,28046$, leaving
  five raw candidates, all with exact good-map count $0$, and all 68
  order-$128$ rejections in $1091,\ldots,2328$;
* all 21 mass identities, giving $4248$ marked classes and $469$ types,
  of which $375$ have order $512$ and $94$ have order $1024$;
* centre types of all 469 PC codes, and automorphism orders $1024$ for all
  six equality cases, with first-centre exponents $16,16,32,16,4,4$ in
  the recorded order;
* the exponent drops, 357 at the first successor and 112 at the second.

`A1_rev_fibre.py`, with transcript `A1_rev_fibre.out`, checks the repair
itself. The only $m=3$ raw survivor is $(8,3)$ with $Z\cong C_{64}$ and
$W\cong C_2^2$, removed by F1. Every one of the 21 centres satisfies
$2\le n\le 6$, exponent at least $4$, and $m+n\ge 9$. On each `BASE` row,
$\exp K$ divides $\exp Z$. For the third equality case the incorrect
factors $C_{10}\times C_{20}$ cannot produce $2$-exponent $64$; the
corrected factors are $C_{64}\times C_{128}$.

The earlier scripts `A1_check1.g`, `A1_check2.g` and `A1_check3.g` remain
the generator's GAP screens. They test successors, the P6 screen and the
P4 screen. They do not encode the misprinted fibre product, and they were
not re-run, because starting another GAP process would have exceeded the
shared cap. Their saved transcripts end `SCREEN PASS`. Those screens are
consistency checks. The one-member bound rests on the verified censuses
and on the mass and PC-table audit above, not on a partial orbit screen.

## Relevance

This is a necessary condition for the open MO 27861 witness problem, and
a consolidation of the round-16 deduction from P3–P6 and S1. It is not a
sharper bound than that deduction. The order floor for a cycle member is
$1024$, and below $18432$ any prospective member is a $2$-group or a
$3$-group. The selected-edge qualification, the centre range
$2\le n\le 6$, and the corrected fibre product are part of the statement
of the proof, not extra exclusions.
