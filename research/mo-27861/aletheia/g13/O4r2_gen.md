# O4r2 — A one-member bound for finite automorphism two-cycles

## Claim

**Computer-assisted theorem.** If $G$ is finite, $|G|\le 511$ and
$\operatorname{Aut}^2 G\cong G$, then $\operatorname{Aut}G\cong G$.
In particular **none** of the 53,015 order-256 or 16,778 order-384
residues of [O4, Corollary C](../g11/O4_rev.md) survives. The theorem
does not require a restriction on either centre or an upper bound on
the partner order.

## Proof

### 1. Reduction to a pair of nonabelian 2-groups

Suppose there is a counterexample. Put $P=\operatorname{Aut}G$,
$n=|G|$, $s=|P|$. By the verified induced-graph census through 511
([journal, Free compute log](../../LEARNINGS.md), also rerun for
[O4](../g11/O4_rev.md)), $s>511$: two distinct vertices in that
range do not have opposite edges.

By [O5, computational corollary and §6](../g11/O5_gen.md), $G$ is
nilpotent. By [O1, Fitting-quotient rigidity](../g10/O1_rev.md), so is
$P$. We use the prime separation in [O2, §1](../g10/O2_gen.md):
in a finite nilpotent periodic tower each occurring Sylow subgroup is
noncyclic, and each prime gives a separate orbit of $p$-groups under
$\operatorname{Aut}$. In particular a nilpotent group of order 384
is impossible already because its Sylow 3-subgroup has order 3.

For clarity, the separation uses the theorem that a noncyclic finite
$p$-group with nilpotent automorphism group has $p$-group automorphism
group (G. T. Helleloid, [*A survey on automorphism groups of finite
p-groups*, Theorem 5.1](https://arxiv.org/abs/math/0610294v2)).
Automorphism groups of the characteristic Sylow factors multiply;
a noncyclic Sylow factor thus produces a noncyclic factor of the same
prime (use its inner group, or noncommuting shears in the abelian
case). Such a prime is noncyclic throughout by periodicity. The largest
remaining prime cannot be supplied from any other factor, and a cyclic
Sylow at that prime strictly loses prime part. This proves separation.

For odd $p$ the census check below finds no noncyclic $p$-group of
order at most 511 with $p$-group automorphism group for $p=3,5,7$.
For larger primes the only noncyclic possibility is $C_p^2$, whose
automorphism group has an involution. Thus $n=2^k$ with $2\le k\le8$,
and $s=2^m$ with $m\ge9$. Neither member is abelian: the other would
have abelian inner group, hence class at most two, and the class-two
cycle theorem [O2](../g10/O2_gen.md) would make the orbit constant.
Also $P$ has class at least three, since for class exactly two
$|\operatorname{Aut}P|\ge |P|$ by O2, §2, whereas $n<s$.

### 2. Two local bounds

Let $X$ be a nonabelian finite 2-group with $A=\operatorname{Aut}X$
a 2-group. Write $Z=Z(X)$, $F=\Phi(X)$, $V=X/F$, and
$W=\Omega_1(Z\cap F)$, the elements killed by 2 in $Z\cap F$.
Write $d=\dim V$, $t=\dim W$ and $r=\dim\Omega_1(Z)$. Here $d\ge2$
by the Burnside basis theorem ($F=X^2[X,X]$); $t\ge1$ because the
last nontrivial lower central term lies in $Z\cap [X,X]$.

**Exponent.** We have

$$
\exp Z(A)\ \mid\ \gcd(\exp Z,\exp X^{\rm ab}). \tag{E}
$$

Indeed $T=\{\tau_b:x\mapsto x b(xF)\mid b\in\operatorname{Hom}(V,W)\}$
is elementary abelian of order $2^{dt}$: the values are central and
in $F$, so multiplication of maps adds their corrections. For
$\alpha\in Z(A)$, conjugating these maps gives
$\alpha_W b=b\alpha_V$ for every $b$. Applying this to the matrix
units in bases of $V,W$ shows the two linear maps are the same
scalar, necessarily 1 over $\mathbb F_2$. Commuting with all inner
automorphisms also gives $f(x)=x^{-1}\alpha(x)\in Z$, since the
conjugators $x,\alpha(x)$ induce the same inner map. Thus $f$ is a
homomorphism ($f(xy)=y^{-1}f(x)y f(y)$), with image in $Z\cap F$,
and kills $W$.

Let $2^b=\gcd(\exp Z,\exp X^{\rm ab})$. All $f(x)$ are killed by
$2^b$. For $y\in Z\cap F$ killed by $2^j$, $j\ge1$, we have
$y^{2^{j-1}}\in W$, so $f(y)$ is killed by $2^{j-1}$.
Consequently $f^i(x)$ is killed by $2^{b-i+1}$ for $1\le i\le b$
and $f^{b+1}=1$ (trivial map). By induction using Pascal's identity,

$$
\alpha^u(x)=x\prod_{i=1}^u f^i(x)^{\binom ui}.
$$

For $u=2^b$, the identity $i\binom ui=u\binom{u-1}{i-1}$ gives
$v_2\binom ui\ge b-v_2(i)\ge b-i+1$. Hence $\alpha^{2^b}=1$,
as claimed. This combines the shift argument of [P1, §1](../g12/P1_gen.md)
with the power argument of [O5, §5](../g11/O5_gen.md), here for the
ordinary untwisted tower and also using the abelianization exponent.
In a two-cycle both centre exponents are therefore equal, say $2^a$,
and this divides both abelianization exponents.

**Rank.** If $X$ has class at least three then

$$
|A|\ \ge\ 4\cdot 2^{dt}\frac{\exp Z(A)}2,\qquad
dt\ \ge\ \min\{2r,3(r-1)\}. \tag{R}
$$

For the first assertion let $I=\operatorname{Inn}X$ and
$C=C_A(I)$. Since $I\cong X/Z$ is nonabelian, $I/Z(I)$ is noncyclic;
thus $|A:C|\ge |I:I\cap C|=|I:Z(I)|\ge4$. Now $T\le C$ since its
maps act trivially modulo $Z$, and $Z(A)\le C$. A cyclic subgroup
of $Z(A)$ of order $\exp Z(A)$ meets the elementary abelian $T$ in
at most two elements. This proves the first inequality.

For the second, the image of $\Omega_1(Z)$ in $V$ has dimension
$r-t$. If the dimension were at least two, two independent images
would lift to a central $C_2^2$ direct factor: project $V$ onto the
span of the two images and invert the restriction to the chosen
lifts' subgroup to obtain a retraction of $X$. The kernel is a direct
complement. An automorphism of order three on the factor would
extend to $X$, impossible. If $t=r$ use $d\ge2$; otherwise $t=r-1$
and the same retraction splits off $C_2$, leaving a nonabelian
complement. The Frattini quotient of a direct product of 2-groups
is the product of their Frattini quotients, so $d\ge3$. This proves (R).

### 3. Applying the bounds before constructing the partner

Put $c=|Z(P)|$. By Gaschütz's theorem (W. Gaschütz, *Nichtabelsche
p-Gruppen besitzen äußere p-Automorphismen*, J. Algebra 4 (1966),
1–2), $|\operatorname{Out}P|\ge2$. Since
$n=s|\operatorname{Out}P|/c$,

$$
2s/n\le c\le h=|\operatorname{Hom}(G^{\rm ab}, Z(G))|. \tag{H}
$$

The upper bound holds by the injective assignment $\alpha\mapsto f$
in (E) for $X=G$. For cyclic summand orders $u_i,v_j$ on the two
sides, $h=\prod_{i,j}\gcd(u_i,v_j)$ by counting generator images.

If $a=1$, apply verified [P1, claim and (1)](../g12/P1_gen.md) at
the strictly larger member $P$. Denote its centre dimension by $r$.
In the notation of P1, $m\ge11$, $d\ge2$, $B=Z_2(P)\le F=\Phi(P)$,
$u=\log_2 |B:Z(P)|\ge r(d-1)+1$, and
$v=\log_2 |Z_3(P)\cap F:B|\ge2$. Consequently

$$
m\ge d+r+u+v\ge 2r+5,\qquad
k\ge m-r+1\ge (m+7)/2\ge9,
$$

where the second line of inequalities uses (H) with $c=2^r$.
This contradicts $k\le8$. In particular the elementary-centre
obstruction concerns the **smaller** member here, not just the
maximum in P1.

Suppose $a\ge2$. For the O4 problem alone, if $Z(G)$ is noncyclic
then $Z(P)$ must be cyclic: order four with exponent at least four
is cyclic, and order $pq$ for distinct primes is impossible. Hence
$c=2^a$ and (H) gives $s\le n2^{a-1}$. This removes most of the
non-elementary O4 residues.

To drop the O4 hypothesis entirely, put

$$
R=\left\lceil\frac{m-k+1}{a}\right\rceil .
$$

Since $2^{m-k+1}\le c\le 2^{ar}$ for $r$ the rank of $Z(P)$,
$r\ge R$. Apply (R) to $X=P$, $A\cong G$. Both linear functions of
$r$ in the minimum are increasing, so a necessary test is

$$
\min(2R,3(R-1))+a-1\ \le\ k-2. \tag{B}
$$

### 4. Tests on constructed partners

For a remaining $G$, construct $P$, reject an abelian $P$, and
check equality of the two centre exponents and $nc\ge2s$.
We also use the following divisor of $|\operatorname{Aut}P|=n$,
the test of [O4, §5 (I)](../g11/O4_rev.md), writing $Q=P/Z(P)$:

$$
D(P)=\frac{|Q|\cdot|\operatorname{Hom}(Q^{\rm ab},Z(P))|}{|Z(Q)|}.
\tag{I}
$$

Indeed each such homomorphism defines an automorphism multiplying
each $x\in P$ by its central correction at $xZ(P)$, with inverse the
negative correction. These form a subgroup isomorphic to the Hom
group, centralizing the inner group of order $|Q|$. An inner map
belongs to this subgroup exactly when its conjugator is central
modulo $Z(P)$: its correction then lies in $Z(P)$, is a homomorphism
as above, and kills $Z(P)$. Thus the intersection has size $|Z(Q)|$.
The product subgroup has order $D(P)$, proving divisibility.
When all tests pass we compute $|\operatorname{Aut}P|$ directly.
The exhaustive arithmetic and group computations below leave no
possible pair. This finishes the computer-assisted proof.

## Computational checks

All files here use the prefix `O4r2_`. The earlier inputs are the
verified census `../../search/out/ag_*.txt`, the verified centre and
abelianization elementary divisors and nilpotence flags
`../g11/O4_check3_p{0,1,2}.out` (recomputed in the O4 revision), and
the O4 lists. **No negative decision of round 12 is assumed.**

**Requested residues.** `O4r2_filter.py` checks that the two
`../g12/O4r_*.txt` lists for 256 and 384 agree ID by ID, including
orders and roles, with `../g11/O4_stage2.txt` and that all 69,793
orders match the census. It reads the old four partial output shards.
Of the 1,411 `SURV` rows, 1,393 fall to the cheap tests, and 18
are recomputed. In fact the GAP pass recomputes **all** rows left
by those tests, including 81 not previously reached; the 140
overlapping centre orders all agree.

| Order | Disjoint decisions in order | Sent to GAP |
|---|---|---:|
| 384 | 16,662 non-nilpotent (O5); 116 nilpotent (cyclic Sylow 3) | 0 |
| 256 | 4 abelian; 48,097 elementary centre; 764 fail (E) against abelianization; 3,929 fail the cyclic-partner order bound | 221 |

`O4r2_input.txt` gives the 221 rows as `ID s |Z(G)| expZ(G) expGab`.
`O4r2_check0.g` and `O4r2_check1.g` use `O4r2_check.g` and output
112 and 109 rows respectively, `ID s c expZ(P) tag value`, to the
corresponding `.out` files. There are 1 abelian partner, 159 unequal
exponents, 6 failures of the O4 centre role, 21 failures of the outer
order inequality, 31 failures of (I), and just 3 direct tests:

| SmallGroups ID of $G$ | $s$ | $c$ | $\lvert\operatorname{Aut}P\rvert$ |
|---|---:|---:|---:|
| (256,499) | 512 | 16 | 12,288 |
| (256,501) | 512 | 16 | 12,288 |
| (256,6631) | 1,024 | 8 | 65,536 |

`O4r2_filter.out` records the audit. **O4 survivors: none.**

**Unrestricted extension.** `O4r2_expand.py` checks complete census
ID sets against the `nr_*.txt` counts for $2^2,\ldots,2^8$,
$3^2,\ldots,3^5$, $5^2,5^3,7^2,7^3$. For each noncyclic source it
removes all powers of its prime from the recorded automorphism order
and tests whether the result is 1. There are no odd hits. For 2 it
keeps all hits with $s>511$, **regardless of O4 roles**. There are
56,642. Of these, 575 have no recorded `O4_check3` invariant row; rather
than discard them, we recomputed $h$ in GAP for every one; all fail
(H). The `Hom` column includes these (2, 35, 538 in orders 64, 128,
256 respectively). The `base` column reuses only the unconditional
decisions in the preceding pass.

| $n$ | Sources | Hom | Abelian | Elementary | (E) vs abelianization | Base | (B) fails | Extra partners |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 | 3 | 0 | 0 | 3 | 0 | 0 | 0 | 0 |
| 64 | 140 | 4 | 1 | 102 | 7 | 0 | 11 | 15 |
| 128 | 2,040 | 118 | 3 | 1,495 | 62 | 0 | 205 | 157 |
| 256 | 54,459 | 1,444 | 4 | 48,097 | 764 | 215 | 3,436 | 499 |

`O4r2_extra.txt` gives `n ID s expZ(G)` with exponent 0 denoting a
Hom recheck only. `O4r2_check2.g` and `O4r2_check3.g` use
`O4r2_check_extra.g`; the outputs have 622 and 624 rows, in the
preceding output format with $n$ prepended. The 671 partner tests
reject 9 abelian partners, 574 unequal exponents, 34 violations of
the outer order bound and 54 violations of (I). In particular the six
earlier role-only rejections are retested: IDs 322, 323, 350, 351
give $D(P)=2048$ and 368, 381 give $4096$, all at order 256.
`O4r2_expand.out` records the audit. **Unrestricted survivors: none.**

**Replay.** From this directory use `python O4r2_filter.py`, GAP on
`O4r2_check0.g` and `O4r2_check1.g`, then `python O4r2_filter.py --audit`;
next `python O4r2_expand.py`, GAP on `O4r2_check2.g` and `O4r2_check3.g`,
then `python O4r2_expand.py --audit`. Use ordinary Python with assertions
enabled. The two pairs ran successively, each pair in parallel under
GAP 4.16.1, `timeout -s KILL 1500` and `timeout -s KILL 1800`
respectively, `gap -q -b -o 8g` with stdin closed. Every row is
checkpointed by `AppendTo`; a repeated run skips recorded IDs. For a
fresh replay set aside the four numbered `.out` files first. Both
audits check the exact partition, `# DONE` markers, uniqueness,
input orders, rejection predicates and empty residual sets.

**Mechanical screen.** `O4r2_screen.g` is self-contained and
does not read these files. It checks all SmallGroups at orders
4, 8, 16, 32, 64, 9, 27, 81, 243, 25, 125, 49, 343 and embeds
the 157 order-128 and 714 distinct order-256 IDs needing partner
tests. This covers all 886 distinct partner computations above.
It tests (I) against actual automorphism orders of nonabelian
sources, the odd-prime exclusion, (E) and the stronger $dt$ version
of (R) on applicable binary sources (skipping the latter two checks
above automorphism order 16,384 outside the embedded sets), and
tests for a two-cycle after the filters without an O4 role restriction.
The full run under `timeout -s KILL 570` exited 0 in 205 seconds
including startup; `O4r2_screen.out` records `SCREEN PASS`.

## Relevance

The induced graph through 511 alone bounds only the **largest**
member of a nonconstant cycle. For period two the theorem bounds the
**smallest** member as well, without a centre hypothesis. The local
bounds (E) and (R) are independent of the search radius. This does
not address longer cycles in general or pairs entirely above 511.
