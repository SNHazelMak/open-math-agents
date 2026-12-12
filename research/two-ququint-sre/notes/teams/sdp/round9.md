# SDP team — Round 9

**Verified unconditional lower bound: \(L=1/13\).** This round concerns
the normalized, pinned degree-six characteristic Gram SDP (the
necessary relaxation in the Round 8 [notebook](../../notebook.md#pinned-degree-six-characteristic-gram-sdp)).
**This relaxation has an exactly certified strictly feasible point
after the known pin quotient.** Thus this degree-six test cannot
exclude the SIC face. This is a pseudomoment, not a physical state.

## Exact sparse pivots and first rational lift

1. `team_sdp_r9_assemble.py` regenerates the Galois-split rational
   rows from the two exact partial Fourier equations per swap. The
   homogeneous matrix includes the normalization coordinate and has
   177,549 rows, 9,638 columns, and 10,081,767 nonzeros. The maximum
   absolute coefficient is 60,840 (`team_sdp_r9_assemble.out`).
2. `team_sdp_r9_lift.py mod` calls the single-threaded integer
   elimination kernel `team_sdp_r9_eliminate.ps1`. It processes short
   rows first, then prioritizes rows violated by a trial modular
   kernel vector. Such a row cannot lie in the current row span.
   Screening alone supplies only independent pivots, not a rank
   upper bound. Unscreened scans at 1009, 1021, and 1031 were stopped
   or hit their budgets; the screened discovery at 1033 and 1039
   gave 9,586 independent pivots at each prime.
3. In a separate deterministic check (`team_sdp_r9_rank1033.out`,
   `team_sdp_r9_rank1039.out`), back-substitution with the 52 free
   coordinates equal to each standard unit vector gives 52
   independent kernel vectors. Each passes every rational row
   modulo the prime, so both **modular** ranks are exactly 9,586.
   A nonzero 9,586-by-9,586 minor modulo 1033 also gives an exact
   lower bound of 9,586 on the rational rank.
4. To lift a particular normalized point, the free coordinates
   other than normalization were taken from a dyadic refinement of
   the Round 8 seed. The refinement is numerical only. For the
   selected square pivot matrix \(B\), let \(b\) be the negation of
   the contribution of the fixed free coordinates, with a common
   power of two cleared. Starting with \(x_0=0\), solve
   \(B d_k=r_k\bmod p\) using the stored triangular factors,
   where \(r_k=(b-B x_k)/p^k\). Set \(x_{k+1}=x_k+p^k d_k\).
   The next residual \((r_k-B d_k)/p\) is checked to be integral.
   Euclidean rational reconstruction at a 401-bit modulus did not
   reconstruct 3,762 entries, so no PSD check was attempted for
   that run (`team_sdp_r9_adic.out`).
5. The 192-digit run over 1033 reconstructed every entry at a
   1,923-bit modulus. After undoing dyadic scaling and deriving the
   orbit vector in \(\mathbb Q(\sqrt5)\), its common denominator is
   256 bits. The normalized lift satisfies all 177,549 rational
   rows by integer evaluation. It also satisfies all **1,953,433**
   original lifted cosine swap equations by an independent
   evaluation of both numerator components
   (`team_sdp_r9_adic192.out`).

For the latter replay, multiply each old row by the common
denominator and \(26^3\). If \(C\) is the maximum absolute orbit
numerator in either field component, the absolute value of either
integer numerator is at most \(313\cdot112\cdot26^3 C\):
each row has at most 313 terms, the rational coefficient is at
most 102 in magnitude, the radical coefficient at most 2, and
field multiplication contributes a factor at most 5 to the
radical-by-radical product. The verifier checks zero modulo
pairwise coprime moduli whose product exceeds this bound. The
signed 64-bit intermediate products are bounded by
\(\max(26^3,313\cdot112)\,2^{44}<2^{63}\).
An integer of absolute value smaller than that modulus product
and divisible by it is zero. This verification is exact.

## Rational rank and affine coordinates

The 52 unit-free-coordinate lifts are stored in
`analysis/team_sdp_r9_basis.json.gz`. The exact replay
(`team_sdp_r9_basis.out`) checks all 177,549 rows for **every**
basis vector after clearing its denominator. Their restriction to
the free columns is the identity, so they are independent over
\(\mathbb Q\). The nonzero minor modulo 1033 gives the matching
rank lower bound: the rational rank is **9,586**, the homogeneous
nullity is **52**, and setting the free normalization coordinate
to 1 leaves **51** affine parameters. This provides an exact
parametrization, not just a particular feasible lift.

## Interval PSD check

`team_sdp_r9_psd.py` rechecks all original affine rows before
examining the cones. It uses the exact construction in the Round 8
[audit](../conference_8.md#sdp--exact-compression-not-a-certificate):
the swap and opposite-pair relations annihilate the removed
directions, and incidence with the shear characters reduces PSD on
the quotient to the 15 reported representative blocks. The lift has
real orbit coefficients, so conjugate sectors require no additional
check. The interval calculation does not assume that the positive
floating-point Cholesky factors are accurate.

Specifically, enclose the real and imaginary parts of each fifth
root and of \(\sqrt5\) times those parts using integer square roots.
Use the resulting bounds to produce a Hermitian center \(M_0\)
for each exact cone \(M\), with error at most \(2/2^{75}\) in each
real or imaginary entry component. A floating-point Cholesky
proposes a dyadic preconditioner \(B\). The verifier multiplies the
dyadic matrices exactly and bounds the row norm of
\(B^*M_0B-I\). If \(s_j=\sum_i(|\operatorname{Re}B_{ij}|
+|\operatorname{Im}B_{ij}|)\), adding
\((4/2^{75})\max_j s_j\sum_j s_j\) bounds the total row norm
for \(B^*MB-I\). A bound below \(1/2\) implies \(B^*MB\succ I/2\)
by Hermiticity and Gershgorin. Consequently \(B\) is invertible
and \(M\succ I/(2\|B\|_F^2)\). Every reported inequality uses
integer numerators, including the error budget and the lower
eigenvalue bound.

`team_sdp_r9_psd.out` certifies positive margins in **15/15** cones
for the exact same lift that passes all affine equations. The
smallest printed eigenvalue lower bound is
\(1208925819614629174706176/539404536110438197485234657129366192916\),
at charge 5, sector 25. The pins
give value \((1+624/26^2)/25=1/13\) to its purity functional.
Thus no valid separating certificate for this pinned relaxation
exists, and no bound strictly greater than \(1/13\) can be certified
by the same constraints with the pins removed: their feasible set
already contains this point. This cutoff does not apply to a larger
family of PSD tests or to physical states.

## Next step

Reuse the pinned affine coordinates but add genuinely different
positivity constraints: test six-copy amplitude Gram matrices for
the unbalanced bidegrees \((6,0),(5,1),(4,2)\), beginning with
small Clifford-reduced principal blocks against the frozen
pseudomoment. The existing test uses the balanced \((3,3)\) form.
No higher moment degree is needed for this test: the product of
a monomial of bidegree \((r,s)\) and the conjugate of a second
one has bidegree \((6,6)\), so its factors can be paired into six
entries of \(\rho=\psi\psi^*\). Expanding each entry in the Weyl
basis expresses the Gram entry using the current moments.
Alternatively, extend the characteristic Gram to degree eight.
There is no reason to tune positive-margin tolerances or seek a
separating dual for the present test. A larger numerical bound
would require an exact quantitative dual of a strengthened unpinned
test.

## Replay

Run from `research\two-ququint-sre` with `py`. Replaying the
frozen PSD witness (`analysis/team_sdp_r9_candidate.json.gz`)
needs no affine elimination or SDP solver:

```powershell
py -m analysis.team_sdp_r9_psd
```

For the exact rank checks and rational parametrization, regenerate
the indexed system and replay the frozen profiles and basis:

```powershell
py -m analysis.team_sdp_r9_assemble
py -m analysis.team_sdp_r9_lift rank --prime 1033 --strategy 3
py -m analysis.team_sdp_r9_lift rank --prime 1039 --strategy 3
py -m analysis.team_sdp_r9_basis --replay
```

For regeneration rather than replay, `mod` in place of `rank`
discovers the pivot profiles, `team_sdp_r9_basis --digits 48`
regenerates the rational parametrization, and
`team_sdp_r9_lift adic --prime 1033 --strategy 3 --digits 192 --bits 85 --refine 60`
recreates the normalized affine trial before an independent PSD check.

## Global bound

The 625 Weyl matrices are Hilbert–Schmidt orthogonal with squared
norm 25: distinct shifts give no diagonal entries in the relative
Weyl, and when the shifts coincide the trace is the sum of a
character of the 25 positions, vanishing unless the frequencies
coincide. Expanding the pure-state projector in this basis and
using its squared Hilbert–Schmidt norm 1 gives
\(\sum_z |c_z|^2=25\). Since \(c_0=1\),
Cauchy–Schwarz on the other 624 terms gives
\(\sum_{z\ne0}|c_z|^4\ge24^2/624=12/13\).
Adding the identity term and dividing by 25 proves \(P\ge 1/13\).
No quantitative unpinned dual has been certified.
