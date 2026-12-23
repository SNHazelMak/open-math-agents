# A2 (revised) — global integration after the 2-group and 3-group frontier eliminations

Revision of `A2_gen.md` after `A2_ver1.md` (verdict: fixable). The numerical
bounds are unchanged. The repairs are:

* an all-direct member is \(K\times N_i\) with \(N_i\) nilpotent, and D1
  supplies a varying Sylow component of \(N_i\), not the equality \(N_i=X_i\);
  fixed Sylow factors are retained, and global minimality is not assumed;
* a mixed nilpotent member need not have a binary companion: any
  complementary Sylow has order at least 8, and a varying prime at least 5
  is already large by itself;
* P3 is quoted only for nonconstant orbits.

## Claim

Call a finite sequence \((G_i)_{i\in\mathbb Z/r\mathbb Z}\) a
**nonconstant periodic Aut-orbit** if
\[
G_{i+1}\cong\operatorname{Aut}(G_i),\qquad r\ge2,\qquad
G_{i+1}\not\cong G_i .
\]
Then every member of every such orbit has order at least
\[
  2^{11}=2048.
\]
More precisely, the following one-member lower bounds hold:

| type of a member \(G_i\) | lower bound on \(|G_i|\) |
|---|---:|
| \(2\)-group | \(2^{11}=2048\) |
| \(3\)-group | \(3^9=19683\) |
| \(p\)-group, \(p\ge5\) | \(p^8\) |
| \(p\)-group with an elementary-abelian centre somewhere on its nonconstant \(p\)-group orbit | \(p^{11}\) |
| nilpotent, not a \(p\)-group | \(8\cdot3^9=157464\) |
| non-nilpotent, all components direct | \(\min(6\cdot3^9,128\cdot2^{11},6\cdot2^{22})=118098\) |
| at least one component nondirect | \(18432\) |

The three all-direct alternatives are lower bounds coming from **some
varying Sylow component** \(X_i\) of the nilpotent radical
\(N_i=Z_\infty(G_i)\), not from the assumption \(N_i=X_i\). They are,
respectively, an ordinary varying odd component (smallest bound at three),
an ordinary varying binary component, and a nonconstant twisted binary
component. Fixed Sylow factors of \(N_i\), and several varying primes, are
allowed. In every case
\[
|G_i|=|K|\prod_q|N_{i,q}|\ge|K|\,|X_i|.
\]
The alternatives need not be exclusive. The twisted alternative applies at
every level of that component: \(|X_i|\ge2^{22}\), hence
\(|G_i|\ge6\cdot2^{22}=25165824\).

Consequently, in every nonconstant periodic Aut-orbit, a member of order
\(<18432\) is necessarily a \(2\)-group, and the whole orbit then consists
only of \(2\)-groups. Thus 2048 is the global lower bound, and below the
next threshold 18432 the only possible member type is an ordinary
nonconstant orbit of finite \(2\)-groups.

No assertion of existence is made. The bounds constrain one member without
assuming a bound on any other member, on the period, or on global
minimality. Constant Sylow factors are not deleted.

## Proof

We use the following verified premises, with their computer-assisted
statements understood exactly as proved:

* S1 (`g15/S1_gen.md`, `g15/S1_ver1.md`) gives the centreless-base
  decomposition \(G_i\cong K\times_QP_i\), prime separation, the
  direct/nondirect dichotomy, and the improved nondirect bound 18432.
  Its deletion of constant direct kernels uses global minimality and is
  **not** used here.
* D1 (`g14/D1_rev.md`, `g14/D1_ver2.md`) (b)1–3: a non-nilpotent
  all-direct orbit satisfies \(G_i\cong K\times N_i\) with \(K\) complete
  and \(N_i=Z_\infty(G_i)\) nilpotent; at each prime
  \(N_{i+1,p}\cong F_{A_p}(N_{i,p})\) with \(A_p=(K^{\rm ab})_p\); and some
  prime has nonconstant \((N_{i,p})\). For every such prime, either
  \(A_p=1\) and the component is an ordinary nonconstant periodic
  Aut-tower of \(p\)-groups, or \(A_p\ne1\), in which case \(p=2\) and the
  component is a nonconstant periodic twisted \(2\)-orbit. D1 does not
  assert that \(N_i\) itself is a single Sylow group.
* P3 (`g14/P3_gen.md`, `g14/P3_ver1.md`), applied only to a
  **nonconstant** periodic \(p\)-group orbit, gives \(|P|\ge p^8\) for odd
  \(p\), and \(|P|\ge p^{11}\) at every member if any centre on that orbit
  is elementary abelian. The fixed group \(D_8\) is not a counterexample
  to this quotation.
* P7 (`g17/P7_gen.md`, `g17/P7_ver1.md`) strengthens the nonconstant
  \(p=2\) case to \(|P|\ge2^{11}\) at every member.
* O8 (`g17/O8_rev.md`, `g17/O8_ver2.md`) strengthens the nonconstant
  \(p=3\) case to \(|P|\ge3^9\) at every member.
* T2 (`g16/T2_gen.md`, `g16/T2_ver1.md`) gives \(|X_i|\ge2^{22}\) for
  every member of every nonconstant periodic twisted \(2\)-orbit.
* O7 (`g14/O7_gen.md`, `g14/O7_ver1.md`) §1 and Check 3: no noncyclic odd
  \(p\)-group of order at most 511 has \(p\)-group automorphism group.
  This is a property of the group, so it applies to a fixed companion as
  well as to a varying one.
* O5 `O5_check_bounds` (`g11/O5_check_bounds.g`, `.out`), as cited by S1
  §6: of the 95 centreless groups of order \(2\) through \(127\), 14 have
  odd abelianization and none of those is complete. The test
  `ForAll(AbelianInvariants(K), x->x mod 2=1)` is true for the empty list,
  so trivial abelianization is included. The saved transcript lists 14
  triples and `complete among them: [  ]`.
* N1f's verified equality obstruction, as audited in
  `g13/N1f_ver2.md` and proved in S1 §5 from verifier finding 9, improves
  the exceptional nondirect minimum from 9216 to 18432. N1f(g) alone
  isolates the order-9216 possibility; it is not the whole argument.

The headline conclusions do not depend on the two product rows. S1 already
implies that a member of order below 18432 forces a pure \(2\)-group or
\(3\)-group orbit. O8 excludes three, since \(19683>18432\). P7 gives
2048 at two. Prime separation then makes the whole orbit a nonconstant
orbit of \(2\)-groups. The product rows below are a synthesis of prior
theorems, not an independent census.

### 1. \(p\)-group members

If one member is a \(p\)-group, its centreless quotient
\(K=G/Z_\infty(G)\) is trivial. S1's prime-separation theorem, which does
not use minimality, puts every member in the same ordinary nonconstant
\(p\)-group orbit. P7 gives 2048 for \(p=2\), O8 gives \(3^9=19683\) for
\(p=3\), and P3 gives \(p^8\) for \(p\ge5\). P3's elementary-centre
alternative is the uniform bound \(p^{11}\) at every member of that
nonconstant orbit. This proves the first four rows. P3, P7 and O8 bound
the minimum, not merely a maximum, and no order or period cutoff is used.

### 2. Nilpotent mixed members

Suppose a member is nilpotent but not a \(p\)-group. Then \(K=1\). By S1
§§1 and 6, every prime occurs throughout, every Sylow subgroup is
noncyclic and has same-prime automorphism group, and at least one Sylow
sequence varies. A complementary Sylow may be fixed or varying, and it
need not be binary. Let \(S\) be the nonempty set of varying primes, and
write \(X_i\) for the corresponding Sylow component of \(G_i\).

* If some \(p\in S\) satisfies \(p\ge5\), P3 applied to that nonconstant
  component gives \(|X_i|\ge p^8\ge5^8=390625>157464\).
* If \(3\in S\), O8 gives \(|X_i|\ge3^9\). Any complementary Sylow \(Q\)
  is noncyclic with same-prime automorphism group, whether or not that
  Sylow varies. A binary one has order at least 8. Indeed every group of
  order 4 is isomorphic to \(C_4\) or to \(C_2^2\): a nonidentity element
  has order 2 or 4, and if some element has order 4 the group is cyclic,
  while if every nonidentity element has order 2 it is \(C_2^2\). The
  cyclic group is excluded, and \(\operatorname{Aut}(C_2^2)\cong S_3\) is
  not a \(2\)-group. An odd complementary Sylow has order at least
  \(q^2\ge9\). Thus \(|Q|\ge8\) in either subcase, and
  \[
  |G_i|\ge8\cdot3^9=157464.
  \]
  In particular a fixed odd companion is allowed; it only makes the
  product larger. The group \(Q_8\) is not an eligible order-8 example,
  because \(|\operatorname{Aut}Q_8|=24\). The bound 8 is realised by
  \(D_8\), whose automorphism group is isomorphic to \(D_8\), and also by
  \(C_4\times C_2\).
* If \(S=\{2\}\), P7 gives \(|X_i|\ge2^{11}\). Mixedness supplies an odd
  complementary Sylow. It is noncyclic with same-prime automorphism group
  even if that Sylow is fixed, so O7 §1 and Check 3 give it order greater
  than 511, hence at least 512. Therefore
  \[
  |G_i|\ge2048\cdot512=1048576>157464.
  \]

Every mixed case falls under one of these three bullets, so the row
\(8\cdot3^9=157464\) holds without assuming that a binary companion exists
or that any companion is fixed.

### 3. Non-nilpotent all-direct members

By D1(b), and without deleting fixed factors, every non-nilpotent
all-direct orbit is \(G_i\cong K\times N_i\) with \(K\ne1\) complete and
\(N_i\) nilpotent. Some Sylow component \(X_i=N_{i,p}\) varies, and
\[
|G_i|=|K|\prod_q|N_{i,q}|\ge|K|\,|X_i|.
\]
Several primes may vary. Choose any varying prime \(p\), and write
\(A_p=(K^{\rm ab})_p\).

* If \(A_p=1\) and \(p\) is odd, then
  \(\operatorname{Hom}(A_p,Z(X_i))\) is trivial, so
  \(F_{A_p}(X_i)\cong\operatorname{Aut}(X_i)\). D1 therefore makes
  \((X_i)\) an ordinary nonconstant periodic Aut-tower of \(p\)-groups.
  An odd varying prime cannot fall into the twisted branch, because D1
  forces \(p=2\) whenever \(A_p\ne1\). O8 at three and P3, not P7, at
  \(p\ge5\) give
  \[
  |X_i|\ge\min(3^9,5^8)=19683
  \]
  at every level. A nontrivial complete group is centreless, and no
  centreless group has order \(2,3,4\) or \(5\), so \(|K|\ge6\). Thus
  \[
  |G_i|\ge6\cdot19683=118098.
  \]
  This is the ordinary varying odd component, with the smallest bound at
  three. It is not a claim that \(N_i\) is a \(3\)-group.
* If \(A_2=1\) and \(p=2\), the same identification
  \(F_1(X_i)\cong\operatorname{Aut}(X_i)\) produces an ordinary
  nonconstant binary orbit, and P7 gives \(|X_i|\ge2048\). Here \(K^{\rm ab}\)
  has odd order. The O5 census through 127, including trivial
  abelianization, finds no complete example, so \(|K|\ge128\). Hence
  \[
  |G_i|\ge128\cdot2048=262144.
  \]
  The integer 128 is only the census threshold: order 128 is a \(2\)-power,
  so no group of that order is centreless. The inequality does not assert
  that a complete group of order 128 exists.
* Otherwise \(A_p\ne1\). D1 forces \(p=2\), and T2 applies to this fixed
  nontrivial abelian twist, at every level of the component:
  \(|X_i|\ge2^{22}\). Again \(|K|\ge6\), so
  \[
  |G_i|\ge6\cdot2^{22}=25165824.
  \]

Each varying prime falls into one bullet. The resulting lower bounds need
not be exclusive: an orbit may carry both an ordinary odd component and a
twisted binary component, in which case every displayed alternative that
applies is a lower bound. In all cases
\[
|G_i|\ge\min(118098,262144,25165824)=118098.
\]
Extra fixed Sylow factors multiply the order and cannot undercut this
estimate. This proves the all-direct row.

### 4. Nondirect members and the final threshold

For a nondirect component, S1 §5 and the N1f equality obstruction give the
two-step shear inequality. The only level below
\(2\cdot72\cdot2^7=18432\) compatible with that inequality would be the
equality case over one of the order-72 bases \((72,40)\) or \((72,41)\),
with a cover of order \(1024\) and kernel of order \(128\). N1f(g) isolates
that order-9216 possibility. The additional argument is N1f verifier
finding 9, as written in S1 §5, not N1f(g) alone. Over either exceptional
base, equality forces a six-dimensional central elementary abelian kernel
part with five relation vectors. Rank at most four leaves a complementary
plane admitting the forbidden order-three action; rank five permits the
swap inducing a non-inner quotient action. Both violate the cycle
conditions. Thus no such member exists, and the nondirect lower bound is
18432. The next admissible threshold is \(2\cdot72\cdot128=18432\).

The first six row minima are now
\[
 2048,\quad19683,\quad p^8\ (p\ge5),\quad p^{11},\quad157464,\quad
 118098,
\]
all strictly at least 2048. The nondirect row is 18432. Since
\(2^{11}=2048<18432<3^9=19683\), only the \(2\)-group row can occur below
18432. The common-base argument in Step 1 then forces the entire orbit to
consist of \(2\)-groups. Combined with the opening reduction from S1, P7
and O8, this proves the claim.

## Computational checks

The new bounds depend on the audited GAP/SmallGroups censuses in P7, O8,
O7 and O5. This revision does not rerun those censuses. At the time of
the revision, six `gap` processes were already running (PIDs 8852, 14228,
17016, 30964, 32228, 34856), above the four-process cap. No GAP process
was started and none was stopped. The checks below are Python re-runs of
the local controls and of the repaired arithmetic.

* `python -B A2_rev_cases.py` → `A2_rev_cases.out`. Generator-image
  enumeration gives \(|\operatorname{Aut}(C_2^2)|=6\),
  \(|\operatorname{Aut}(D_8)|=|\operatorname{Aut}(C_4\times C_2)|=8\),
  \(|\operatorname{Aut}(Q_8)|=24\) and \(|\operatorname{Aut}(C_3^2)|=48\).
  It checks that \(S_3\) has trivial centre and derived subgroup of order
  3. It recomputes
  \[
  2048<18432<19683<118098<157464<262144<25165824,
  \]
  together with \(5^8=390625\), \(9\cdot3^9=177147\) and
  \(2048\cdot512=1048576\), all strictly above \(157464\), and checks that
  an extra factor at least 1 cannot undercut a component bound. It re-reads
  `g11/O5_check_bounds.out`: 95 centreless groups, 14 odd-abelianization
  triples, no complete example, and no noncyclic odd \(p\)-group through
  order 85 with \(p\)-group automorphism group.
* `python -B A2_ver1_products.py` → `A2_ver1_products.out`, rerun for this
  revision. It enumerates all automorphisms as maps for
  \(N=X\times C_p\), \(X\in\{C_2,C_4,C_2^2,D_8,Q_8\}\) and \(p\in\{3,5\}\),
  and at \(p=3\) compares \(\operatorname{Aut}(S_3\times N)\) with the
  predicted component maps. These test the local direct-product formula on
  mixed inputs, not periodicity and not the deletion of fixed factors.
* `python -B A2_ver1_check.py` → `A2_ver1_check.out`, rerun for this
  revision. It repeats the \(S_3,D_8,C_8,C_2^2,Q_8\) controls and reads
  92,804 catalogue records through 511, including the noncyclic odd
  prime-power inputs with no same-prime automorphism group. This is a
  bounded data check of the O7 companion fact, not an unrestricted-period
  argument. The g18 orbit screens are not used as premises.

## Relevance

This is a necessary condition for MO 27861. It moves the unconditional
one-member floor from 1024 to 2048 and removes the former 3-group
possibility below 18432. Any future search or proof for a small member
can now be restricted, below 18432, to pure 2-group Aut-orbits. No
mixed-nilpotent, all-direct non-nilpotent, or nondirect candidate lies
strictly below that threshold, and the product bounds no longer depend on
collapsing the nilpotent radical to a single Sylow group or on the
existence of a binary companion.
