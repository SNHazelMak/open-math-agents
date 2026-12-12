# SDP team — Round 10

**Verified unconditional lower bound: \(L=1/13\).** We added genuinely
different unbalanced amplitude positivity tests at the existing moment
degree. The normalized exact Round 9 pseudomoment passes the **entire**
\((6,0),(5,1),(4,2)\) cones, in addition to its already verified
\((3,3)\) cone. Hence even the full spherical amplitude SOS relaxation
through total degree twelve cannot improve \(1/13\).

## Cut and symmetry reduction

1. Write \(W_{u,v}|x\rangle=\omega^{v\cdot(x+u/2)}|x+u\rangle\)
   and \(c_{u,v}=\operatorname{tr}(\rho W_{u,v})\). For any \(a,b\)
   the finite Fourier inverse is
   \[
   \rho_{a,b}=25^{-1}\sum_{v}c_{b-a,v}\omega^{-v\cdot(a+b)/2}.
   \]
   Indeed, substitution and summation over \(v\) retains just \(x=a\)
   in the trace. Let \(f_i\) be monomials of bidegree \((r,s)\) with
   \(r+s=6\). The matrix \(M_{ij}=\mathcal L(f_i\bar f_j)\)
   is a necessary PSD cut, since for a move from actual point
   evaluations to a convex combination it is a sum of positive
   outer products. To compute its entry, pair the six
   unconjugated positions \(a\) and six conjugated positions \(b\)
   in any order and substitute the inverse in the six factors
   \(\rho_{a_i,b_i}\). The pairing does not affect the answer for
   the witness: the already verified swaps descend to the
   degree-\((6,6)\) amplitude space by the
   [pairing-independence argument](../conference_9.md#the-sdp-witness-also-excludes-macaulay-identities-through-total-degree-twelve).
2. Clifford averaging is allowed for these tests too. A unitary acts
   linearly on the space of bidegree \((r,s)\) monomials, so it acts on
   the full moment matrix by congruence; antiunitary conjugation
   acts by complex conjugation followed by such a congruence.
   Conjugation of the state sends \(c_{u,v}\) to
   \(\bar c_{u,-v}\); complex conjugation of the Weyl moments has
   the same effect as simultaneously negating all their labels,
   already a symplectic symmetry. All swaps, pins and the objective
   are preserved, and averages of PSD matrices are PSD. Thus it is
   safe to average by this conjugation as well as Clifford. This
   gives real spatial moments: in the inverse expansion the term
   with all \(v_i\) negated has the same real orbit value and
   opposite phase.
   For the real affine coordinates used in Round 9, let \(S\)
   denote the permutation of labels induced by \((u,v)\mapsto
   (u,2v)\). The averaging just justified gives \(S^2y=y\);
   it does not impose \(Sy=y\). Consequently write
   \(y=a+\sqrt5 b\) with \(Sa=a,\ Sb=-b\), where the coordinates
   of \(a,b\) may be arbitrary real numbers. A cosine swap row
   with coefficients \(A+\sqrt5 B\) has a partner with coefficients
   \(A-\sqrt5 B\) on the \(S\)-permuted labels: scaling the
   frequencies scales the symplectic phases by 2, which interchanges
   the two nontrivial cosines, and preserves the pins.
   Adding and subtracting the partner and original real equations
   gives \(A a+5 B b=0\) and \(B a+A b=0\). This explains why the
   rational split applies to arbitrary real invariant moments,
   not just field-valued trial points.
3. In the computational basis, the diagonal \(Z\) and arbitrary
   quadratic chirps split the Gram into blocks indexed by
   \[
   \ell=\sum_{\rm left} x-\sum_{\rm right}x,\qquad
   Q=\sum_{\rm left}xx^T-\sum_{\rm right}xx^T
   \]
   over \(\mathbb F_5\); different characters give zero matrix
   entries. Translation by \(t\) shifts \(\ell\) by \((r-s)t\).
   Since \(r-s\) is a unit for all three splits, only \(\ell=0\)
   is needed. In the full spatial basis, the computational
   permutation \(x\mapsto A x\) for \(A\in{\rm GL}_2(\mathbb F_5)\)
   maps \(Q\) to \(A Q A^T\). Over this field the congruence
   representatives are \(0,\operatorname{diag}(1,0),
   \operatorname{diag}(2,0),\operatorname{diag}(1,1),
   \operatorname{diag}(1,2)\). To see completeness, first
   diagonalize a nonzero symmetric form by choosing a vector with
   nonzero value (polarization in odd characteristic rules out
   identically zero values). Each nonzero diagonal entry can be
   scaled to 1 or 2. Swapping the entries identifies the two mixed
   choices. The columns \((1,1),(1,-1)\) change the identity into
   \(\operatorname{diag}(2,2)\). Rank and determinant square class
   distinguish the resulting cases, using the nonzero one-variable
   value class in rank one. On the computational line the same
   charge argument uses a scalar quadratic label from 0 through 4.
   The exact enumeration in `team_sdp_r10_spatial_counts.out`
   gives the following orders in the representative order above:

   | Bidegree | Representative block orders |
   |---|---|
   | \((6,0)\) | 159, 218, 173, 179, 204 |
   | \((5,1)\) | 775, 1095, 845, 905, 1010 |
   | \((4,2)\) | 2659, 1801, 2457, 2193, 2021 |

4. To evaluate entries efficiently, let \(U\) consist of the six
   shifts \(b_i-a_i\) and let \(m_i=(a_i+b_i)/2\). Translation
   invariance of the Weyl moments enforces \(\sum_i v_i=0\);
   the equal linear charges already enforce \(\sum_i U_i=0\).
   The simultaneous six-pair permutation and spatial changes of
   basis preserve the sum. Normalize \(U\) by the row space of
   its first five columns, with the last determined by zero sum.
   `team_sdp_r10_spatial.py` enumerates the row spaces, and uses
   the transposition and six-cycle to form the permutation orbits.
   There are 13 and 77 shift types for ranks one and two,
   respectively. Calculations for a given entry also check the
   resulting normalized shifts directly.
5. The symplectic shear \(v_i\mapsto v_i+H U_i\) for symmetric
   \(H\) preserves the orbit value. It also preserves the phase:
   \(\sum_i m_i^TH U_i=\frac12\sum_i(b_i^THb_i-a_i^THa_i)=0\)
   because the quadratic charges agree. At a pivot column \(e_1\)
   of \(U\) this shear can set both frequency coordinates to zero.
   At an additional pivot \(e_2\) it can also set the second
   frequency coordinate to zero, independently of the first two
   settings. Thus an entry needs \(5^8\) or \(5^7\) frequency
   representatives, with multiplicity 25 or 125 respectively.
   In rank zero, frequencies with the same row space have the same
   moment value. In a one-dimensional frequency space the sum over
   the 24 ordered coefficient pairs other than \((0,0)\) is 24
   for a zero pairing with \(m\), otherwise \(-1\) by orthogonality.
   In a two-dimensional space, the sum over ordered basis choices
   is 480 for pairing of rank zero, \(-20\) for rank one, and
   \(5\) for rank two. Indeed changes of basis reduce the trace
   pairing matrix to \(0,\operatorname{diag}(1,0),I\).
   For the middle case, each nonzero first row has 20 independent
   second rows, and the character sum over nonzero first rows is
   \(-1\). For the last case, for each fixed nonzero first row
   subtract the character sum over its span from the zero
   unrestricted sum over second rows; the span sum is nonzero
   only when the first row has second component zero, where its
   value is 5. The remaining character sum over nonzero first
   components is \(-1\), giving 5.

## Certificates

`team_sdp_r10_amplitude.py` and its `.out` verify positive definiteness
of all 15 representative computational-line blocks, orders 8–44, on
the exact frozen point. This includes all principal restrictions to
that line and its Clifford images, but not arbitrary mixed-position
blocks. The line evaluator simplifies rank one further: after
fixing both first-pivot frequency coordinates to zero, the second
frequency row is free modulo multiples of the first frequency row
and nonzero rescalings. These transformations are spatial basis
changes fixing the line pointwise. For first row zero the unused
shear multiplicity is 25; otherwise it is 25 times 5 for additions
of the first row. Nonzero projective representatives have an
additional multiplicity 4. All line sums are exact in
\(\mathbb Q(\sqrt5)\); the script uses the cosine coefficients of
the fifth roots after cancellation of opposite phases.

For general positions `team_sdp_r10_interval.py` runs seven or eight
separable length-five transforms in the finite fields of primes
\(p\equiv1\bmod 5\). If \(w\) is a primitive fifth root, then
\(s=1+2(w+w^{-1})\) is a square root of 5. Evaluate with \(w\) and
the coefficient embedding \(+\!s\), and also with \(w^2\) and
\(-s\). These give the two residues of the real Fourier sum;
their half-sum and difference divided by \(2s\) give its
rational and radical parts. Each transform computes five-term
dot products with \(5p^2<2^{63}\). If \(A,B\) are the integer
dyadic input component vectors already multiplied by the cleared
pin factors, then the bounds on the components of four times the
Fourier sum are \(4\|A\|_1+5\|B\|_1\) and
\(\|A\|_1+4\|B\|_1\). The code accumulates moduli until their product
exceeds twice the larger bound, making signed reconstruction unique.
Rounding each normalized orbit component down to denominator
\(2^{80}\) introduces entry error less than
\((1+\sqrt5)/(25\cdot 2^{80})<2^{-75}\). This uses at most
\(25^5\) original terms, each pin factor at most one, and inverse
factor \(25^{-6}\). Integer square root intervals for \(\sqrt5\)
then give total entry error at most \(3/2^{75}\) about the stored
centers (at most \(2/2^{75}\) for the direct full-field line sums).

For the PSD decision use a dyadic preconditioner \(B\), proposed by
floating-point Cholesky. Integer multiplication checks the maximum
row norm of the centered \(B^T M B-I\) plus the entry-error term
\(\varepsilon\max_i s_i\sum_j s_j\), where \(s_i\) is the sum of
absolute entries in column \(i\) of \(B\). A result less than
\(1/2\) proves \(B^TMB\succ I/2\) by Gershgorin and implies
invertibility of \(B\), hence \(M\succ0\). For rejection one can
instead use a dyadic vector \(v\) with the exact upper bound
\(v^TM_{\rm center}v+\varepsilon\|v\|_1^2<0\).
Floating-point spectral diagnostics alone are not certificates.
The large-matrix multiplication implementation may split both
integer operands into signed base-\(2^{25}\) limbs. The check
on dimension ensures each limb dot product and every partial
sum fits signed 64 bits; powers of \(2^{25}\) are restored by
arbitrary-precision integer arithmetic.

The rigorous `team_sdp_r10_interval_r6.out` gives positive
definiteness of **all five** full \((6,0)\) representative blocks.
Together with Clifford symmetry, this checks the entire \((6,0)\)
Gram cone, not just a restriction to small supports.
The full \((5,1)\) cone likewise passes: all 20 sign-character
blocks are certified strictly positive in
`team_sdp_r10_interval_all_r5.out`.
The general \((5,1)\) and \((4,2)\) order-160 principal blocks at
zero charge also passed strictly (`team_sdp_r10_interval_r5.out`
and `team_sdp_r10_interval_r4.out`).

## Sign characters and the \((4,2)\) pin kernel

The two independent coordinate sign changes preserve each
diagonal charge representative. For a character \(\chi\) of
this four-element group define \(e_i^\chi=\sum_g\chi(g)f_{gi}\).
On each monomial orbit this is nonzero exactly when the
stabilizer acts trivially by \(\chi\), and in that case it spans
a one-dimensional character space: the coefficient at any
monomial is fixed by its coefficient at the representative.
Distinct characters pair to zero by invariance. Dividing the
character Gram by four gives entries
\(\sum_g\chi(g)M_{i,gj}\). Hence its center error is bounded by
\(12/2^{75}\) and the four signs are an exact decomposition.

The \((4,2)\) cut has genuine kernel vectors on the pins. The
inverse Fourier transform in \(v\) of the pinned residual at
fixed \(u\) gives the polynomial
\[
H_{u,w}
=\sum_x\psi_x\psi_{x+u-w}\bar\psi_{x+u}\bar\psi_{x-w}
-\frac{\delta_{u,0}+\delta_{w,0}}{26}N^2.
\]
In detail the phase of \(c_{u,v}c_{-u,-v}\) with input
positions \(x,y\) is \(v\cdot(x-y)\). The \(v\)-transform at
\(w\), divided by 25, sets \(y=x-w\). The off-origin pin
\(N^2/26\) contributes \(\delta_{w,0}N^2/26\); the correction
at \(u=v=0\) contributes \(\delta_{u,0}N^2/26\).
Multiplying by \(\psi_i\psi_{-i}\) gives a \((4,2)\) kernel
vector: pairing with any \(\bar f\) in that Gram leaves
a \((4,4)\) multiplier of the pinned \((2,2)\) residual.
Its linear character is zero and its quadratic character
is \(2ii^T-uw^T-wu^T\), by expanding the squares termwise.
The subtraction term has the same character when its
coefficient is nonzero.

`team_sdp_r10_pins.py` generates these vectors with 26
cleared, projects onto each sign character and divides the
representative coordinates by their stabilizer orders, as
dictated by the coefficient of \(e_i^\chi\) at \(i\).
These orders divide four, so their inverses exist modulo 101.
An independent pivot minor modulo 101 is nonzero in
characteristic zero (the rational denominators are powers of
two). Its pivot coordinate projection is surjective on the
selected exact kernel vectors. The remaining coordinate
unit vectors therefore span a complement; the corresponding
principal matrix is PSD if and only if the whole character
block is PSD. A strictly positive complement also proves
that the exhibited kernel rank is exact. This is not an
assumption that numerically small eigenvalues are zero.

The numerical whole \((4,2)\) zero-character Gram calculation
(`team_sdp_r10_spatial_full_r4.out`) saw a smallest eigenvalue
about \(-2.49\cdot10^{-22}\) at matrix scale
\(3.86\cdot10^{-6}\). It is not a negative certificate; the
pin quotient is what permits a rigorous decision.

**All 20** \((4,2)\) parity complements certify strictly positive.
The exact kernel ranks, in sign order \((++),(-+),(+-),(--)\),
and the corresponding output files, are:

| Quadratic charge | Kernel ranks | `analysis` output |
|---|---|---|
| \(0\) | 24, 0, 0, 12 | `team_sdp_r10_pins.out` (first charge) |
| \(\operatorname{diag}(1,0)\) | 4, 0, 0, 0 | `team_sdp_r10_pins_100.out` |
| \(\operatorname{diag}(2,0)\) | 23, 0, 0, 12 | `team_sdp_r10_pins_200.out` |
| \(\operatorname{diag}(1,1)\) | 9, 0, 0, 9 | `team_sdp_r10_pins_101.out` |
| \(\operatorname{diag}(1,2)\) | 9, 0, 0, 6 | `team_sdp_r10_pins_102.out` |

Together these verify the full \((4,2)\) cone. The initial `--all`
pin run was stopped after completing charge zero; the four
nonzero charges have their own completed transcripts.

## Scope of the separation test

The exact trial point already lies in the full 51-parameter
pinned affine space, so all these cuts together are feasible
with all parameters free; there is no reason to run a solver
on this pinned test. No corresponding unpinned dual can prove
\(L>1/13\): removing the pins still admits this point, at
objective \((1+624/26^2)/25=1/13\).

More explicitly, suppose an ordinary spherical SOS certificate
for \(P-L\) uses squared real polynomials of degree at most six
on \(N=1\) (norm-constraint multiples vanish there). In \(\psi,\bar
\psi\) write each such polynomial as a sum of global phase
characters. The phase average of its absolute square is the
sum of the absolute squares of those components, because the
integral of every nontrivial phase character is zero. Each
component has terms with total degrees of the same parity,
since \(r+s\equiv r-s\bmod 2\). Homogenize each even component to
degree six by multiplying its lower-degree terms by appropriate
powers of \(N\); similarly homogenize odd components to degree
five. On \(N=1\) none of these changes their values. Replace
each odd square \(|g|^2\) by \(N|g|^2=\sum_i|\psi_i g|^2\).
Each resulting square has bidegree \((6,6)\), and its factor
belongs to one of the four checked cones or its conjugate.
The balanced cone was completely verified in
[Round 9](round9.md#interval-psd-check).
On the sphere these squares sum to \(P-L\). Homogeneous
extension by scaling then makes their sum equal to
\(N^2P-LN^6\) everywhere, where \(P\) on the right is the raw
degree-\((4,4)\) polynomial. Applying the exact descended
functional gives a nonnegative right-hand sum of square
evaluations, whereas the objective side is \(1/13-L\).
This proves the claimed SOS cutoff. It does not rule out
separate inequalities with extra localizing constraints,
higher levels, or physical SICs.

## Replay and next step

Run from `research\two-ququint-sre` with the tracked Round 9
candidate in `analysis`. The scripts use one thread.

```powershell
py -m analysis.team_sdp_r10_amplitude
py -m analysis.team_sdp_r10_spatial --counts
py -m analysis.team_sdp_r10_interval --r 6 --all
py -m analysis.team_sdp_r10_interval --r 5 --all --parity
py -m analysis.team_sdp_r10_pins --quad 0 0 0
py -m analysis.team_sdp_r10_pins --quad 1 0 0
py -m analysis.team_sdp_r10_pins --quad 2 0 0
py -m analysis.team_sdp_r10_pins --quad 1 0 1
py -m analysis.team_sdp_r10_pins --quad 1 0 2
```

The promising next test is a degree-seven amplitude extension
(total degree fourteen), imposing partial-trace consistency
with the degree-six data. Start with small charge-form blocks
and known pin kernels; only after screening at the frozen point
should the degree-six affine variables and extension variables
be freed together. One must retain all translation charge
representatives for splits where \(r-s=0\bmod 5\).
Seek an exact unpinned dual only if an actually stronger test
separates the full pinned face.

## Global bound

The Weyls form an orthogonal matrix basis with squared norms 25:
the trace of a relative Weyl vanishes when the shift is nonzero
and otherwise is a character sum. Therefore the unit
Hilbert–Schmidt norm of the pure-state projector gives
\(\sum_z |c_z|^2=25\). With \(c_0=1\), Cauchy–Schwarz gives
\(\sum_{z\ne0}|c_z|^4\ge 24^2/624=12/13\); adding one and
dividing by 25 proves the claimed \(L=1/13\).
