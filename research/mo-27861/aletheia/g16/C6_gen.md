# C6 — Bounded cyclic-extension census after the split \(C_2\) family

## Claim

Fix \(9\le m\le12\).  Let \(\mathcal E_m\) be the union of the following
families of groups of order \(2^m\):

1. all extensions \(1\to A\to P\to C_q\to1\), where \(q=2\) or \(4\),
   \(A=C_{2^a}\times C_{2^b}\), \(1\le b\le3\), \(a\ge b\), and
   \(a+b+\log_2q=m\); and
2. all extensions \(1\to C_{2^a}\to P\to C_q\to1\), with
   \(q\in\{2,4,8,16\}\) and \(a+\log_2q=m\).

Among the \(P\in\mathcal E_m\) with nilpotency class at least three,
\(\exp Z(P)\ge4\), and \(|P:Z(P)|\ge16\), no group has
\(\operatorname{Aut}P\) a \(2\)-group of order \(|P|\).  In particular,
none of these families can supply the requested equal-order first edge
of a constructive witness.  The weaker hypotheses in the statement
deliberately omit the additional “no abelian direct factor” condition;
hence this census also excludes every group in these families satisfying
all of P2/P3/S1.

This is an exact bounded census claim, not a classification of all
two-groups of the stated orders.  The 3,134 extension presentations
enumerated below are not asserted to be pairwise nonisomorphic; the
assertion is the stated absence over the exhaustive set of presentations.

## Proof

Write \(E(A,\theta,z,q)\) for
\[
 \langle A,t\mid t^{-1}xt=\theta(x)\ (x\in A),\quad t^q=z\rangle.
\]
Choose a lift \(t\) of a generator of \(C_q\) in an extension
\(1\to A\to P\to C_q\to1\).  Conjugation by \(t\) is an automorphism
\(\theta\) of \(A\), and \(\theta^q=1\).  Moreover
\[
 z=t^q\in A^\theta
 :=\{x\in A:\theta(x)=x\}.
\]
Conversely, for such \(\theta,z\), the displayed presentation has order
\(|A|q\): every element has a unique normal form \(at^i\) with
\(a\in A, 0\le i<q\).

Replacing \(t\) by \(ta\) replaces \(z\) by \(zN_\theta(a)\), where
\[
 N_\theta(a)=a\theta(a)\cdots\theta^{q-1}(a).
\]
Thus the extension class is determined by a coset
\(zN_\theta(A)\) in \(A^\theta/N_\theta(A)\).  Conjugating \(\theta\) by an
automorphism of \(A\) transports the entire extension isomorphically.
Consequently it is exhaustive to take one representative of each
\(\operatorname{Aut}A\)-conjugacy class of elements \(\theta\) of order
dividing \(q\), and then one representative of each coset in
\(A^\theta/N_\theta(A)\).  This covers split and nonsplit extensions
without using `SemidirectProduct`.

The scripts apply this lemma literally.  For a rank-two \(A\), GAP
enumerates the indicated conjugacy classes of
\(\operatorname{Aut}(A)\), the fixed subgroup \(A^\theta\), and the norm
subgroup \(N_\theta(A)\); `IsomorphismPcGroup` converts every finite
polycyclic presentation to a genuine pc group.  Each produced group is
checked to have the predicted order.  The three structural tests are
then exact GAP computations.

For the remaining test, `AutomorphismGroupPGroup(P).size` is the full
automorphism-group order (AUTPGRP manual, §3.1-1).  Since every input
is a \(2\)-group, equality with \(|P|\) is exactly the required
“\(\operatorname{Aut}P\) a \(2\)-group of order \(|P|\)”.  The search
records:

| kernel type / quotient | extension presentations | structural survivors | equal \(\operatorname{Aut}\)-orders |
|---|---:|---:|---:|
| \(C_{2^a}\times C_{2^b}\), \(C_2\), \(1\le b\le3\) | 486 | 146 | 0 |
| \(C_{2^a}\times C_{2^b}\), \(C_4\), \(1\le b\le3\) | 2,168 | 908 | 0 |
| metacyclic, quotient \(2,4,8,\) or \(16\) | 480 | 104 | 0 |
| total | 3,134 | 1,158 | **0** |

The row totals are derived from the explicit per-\((a,b,q)\) records in
the output files, rather than by sampling.  Since the extension lemma
is exhaustive, this proves the displayed census.

The checked equality is the constructive first edge requested in the
brief.  The hypotheses class \(\ge3\), central exponent
\(\ge4\), and central-index \(\ge16\) are exactly necessary restrictions
used for a minimum ordinary \(2\)-group orbit in
[P2](../g13/P2_gen.md), [P3](../g14/P3_gen.md), and
[S1](../g15/S1_gen.md).  The absence result is stronger than needed
locally because the direct-factor condition was not used. \(\square\)

## Computational checks

All GAP programs were run with GAP 4.16.1 and AUTPGRP using the
time-limited command specified in the task.

* `C6_check1.g` / `C6_check1.out`: \(q=2,b=1\), four orders; 22
  presentations per order, 3 structural survivors per order, 0
  equal-order hits.
* `C6_check2.g` / `C6_check2.out`: \(q=2,b=2\), 44, 12, 0 per row.
* `C6_check3.g` / `C6_check3.out`: \(q=2,b=3\); presentation counts
  \(54,56,56,56\), structural counts \(20,22,22,22\), all with 0 hits.
* `C6_check4.g` / `C6_check4.out`: \(q=4,b=1\); 62, 23, 0 per row.
* `C6_check5.g` / `C6_check5.out`: \(q=4,b=2\); 194, 79, 0 per row.
* `C6_check6.g` / `C6_check6.out` and
  `C6_check6_last.g` / `C6_check6_last.out`: \(q=4,b=3\).  The
  combined row totals are \(262,286,298,298\) presentations and
  \(101,125,137,137\) structural survivors.  The first 900-second process
  was killed only after completing the first three rows; the final row
  was rerun independently in the `_last` check and completed.
* `C6_check7.g`–`C6_check10.g` with
  `C6_check_meta2.out`, `C6_check_meta4.out`,
  `C6_check_meta8.out`, `C6_check_meta16.out`: metacyclic census.
  The respective totals for \(q=2,4,8,16\) are \(24,56,128,272\)
  presentations and \(0,8,24,72\) structural survivors; all final
  equal-order counts are zero.

The trusted screen `C6_screen.g` reads `screenlib.g`, passes its
known-answer controls, reconstructs the equal-order order-512 C4 group
from C5, and verifies its complete first three tower orders:
\[
 512\longrightarrow512\longrightarrow32768.
\]
It confirms that the C4 group is excluded exactly by
\(|P:Z(P)|=8\), and ends with `SCREEN PASS`.

## Relevance

C5 closed split \(C_{2^a}\times C_{2^b}\)-by-\(C_2\) extensions only.
C6 now covers the missing nonsplit \(C_2\)-quotient parameter and the
same rank-two kernels under \(C_4\), as well as the indicated metacyclic
slices, at the first four relevant orders.  Thus a constructive witness with the equal-order first edge
specified in the task cannot be found at orders \(512\)–\(4096\) in
either of these common two-generator/cyclic-quotient families after
imposing the verified necessary conditions.
