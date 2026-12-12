# Conference 8 — lower-bound audit

**Verified unconditional lower bound: $L=1/13$, unchanged.** Weyl
orthogonality gives $\sum_z q(z)=25$ for $q(z)=|c(z)|^2$ on a unit
state, with $q(0)=1$. Thus $\sum_{z\ne0}q(z)^2\ge 24^2/624$ by
Cauchy–Schwarz, with equality only at $q(z)=1/26$ off the origin.
No submission excludes that face for arbitrary physical states or
certifies a larger unconditional constant.

## SDP — exact compression, not a certificate

- **Accept the pin quotient.** On the affine set, replacing a nonzero
  opposite pair by two zeros multiplies the entry by $1/26$ in every
  column, so each pin vector belongs to the Gram radical without a PSD
  assumption. In pair coordinates the opposite Weyls act as one relative
  Weyl $U_z=W_{u,2v}$, and pair swap is relative parity $J$. The even
  projector has trace 13. For $z\ne0$, $\operatorname{tr} U_z=0$ and
  $\operatorname{tr}(JU_z)=1$ (the sole fixed input is $-u/2$, with phase
  one), so $\operatorname{tr}((I+J)U_z/2)=1/2$. Thus $26U_z-I$ after
  even compression is traceless. Tensoring with the fixed third Weyl
  and projecting onto symmetric triples gives a linear image of a
  168-dimensional traceless matrix space. The shear projections split
  it into a direct sum. The modular pivots over $\mathbb F_{101}$ give
  168 independent directions at each charge and hence attain the
  upper bound in characteristic zero; the same pivot tests certify
  complementary monomials. The resulting maximum cone order is 209.
  This is an exact quotient of the necessary test, not a test equivalent
  to physical-state existence.
- **Accept sparse swap equations and the coefficient-field reduction.**
  For each spectator multiset let $F(u,v)$ be the even opposite-pair
  coefficient around the fixed pair center. Put
  $H=\sum_{u,v}F(u,v)U_{u,v}/25$. The trace
  $\operatorname{tr}(U_a^\dagger JU_b)$ has fixed input
  $-(u_a+u_b)/2$ and phase $\omega^{v_a\cdot u_b-u_a\cdot v_b}$.
  Combining $b,-b$ gives the cosine swap kernel. Thus the old
  equation is $JH=H$. With $u=d'-d,\ r=d'+d$, the entries of $25H$
  are $D(u,r)=\sum_v\omega^{v\cdot r}F(u,v)$; in $25JH$ they are
  $D(-r,-u)=D(r,u)$ by evenness. This proves equivalence in
  characteristic zero, independently of the modular cross-check.
  The real and imaginary rows are scaled by nonzero factors and
  exact powers of 26; orbit deduplication uses the verified
  row-space/alternating-form records of Conference 7.
  Inserting identity labels restricts the cubic Gram equations to the
  degree-four pinned equations. The real and radical parts of those
  equations must separately vanish for rational-only moments; exact
  elimination gives coefficient/augmented ranks 29/30. This does not
  obstruct real moments. The similitude $S:(u,v)\mapsto(u,2v)$
  doubles the swap exponents, conjugating the real coefficient
  field. Its square is anti-symplectic and permutes the raw Gram
  under complex conjugation of the Weyls, preserving strict positivity
  on the quotient. Average a putative strict point with its $S^2$
  image. Writing it as $a+\sqrt5 b$ with $Sa=a$ and $Sb=-b$ splits
  the affine equations into $Aa+5Bb=r$ and $Ba+Ab=0$. Rational
  free parameters are dense in this rational affine space by
  elimination, and strict positivity is open. Therefore it suffices
  to search the 9,637 nonconstant rational parameters **for a strict
  witness**; the same density argument does not cover an unknown face.
- **Accept only the interval PSD check on the submitted rounded
  vector, and reject feasibility or separation.** Exact outward
  enclosures of fifth roots give each real and imaginary entry
  within $2/2^{75}$ of its Hermitian center. For the dyadic
  preconditioner $B$, the row norm of the congruence error is bounded
  using $4/2^{75}$ times the product of the largest column one-norm
  and the sum of column one-norms of $B$. The integer comparison of
  the total defect with $1/2$ then proves all 15 matrices positive
  definite. The same rounded vector fails **122,163 of 122,704**
  affine rows over $\mathbb Q(\sqrt5)$. Positive matrices off the
  affine set, floating eigenvalues, and small LSQR residuals prove
  neither primal feasibility nor a separating dual. Do not list the
  entire degree-six relaxation as a dead end.

## Analytic — exact optimum zero for local DPS(4) + 2|2 PPT

Write $N=\sum_x|\psi_x|^2$. For every local nonorigin label
let $R_z=|c(z)|^2-N^2/26$. On the monomials $m_{ab}=\psi^a\bar\psi^b$
with $|a|=|b|=2$, each $R_z=r_z^\top m$ is real-valued. Hence
$L(R_z^2)=r_z^\top M_{22}\overline{r_z}\ge0$; equality in the sum
requires $M_{22}\overline{r_z}=0$ for all $z$. The submitted witness
is real, so this is equivalent to $M_{22}r_z=0$ there.
The normalized symmetric occupation bases only add positive
diagonal factors (square roots of orbit sizes) to these moment
matrices by congruence. In the four-copy matrix the resulting
trace is exactly $L(N^4)$ by the multinomial theorem.

The symmetry and lift are exact, not inferred from random trials.
Row phases cancel for $u_1=0$. Multiplying by
$\omega^{\beta x+\gamma x^2+\delta kx}$ multiplies each term of
$c(0,u,v_1,v_2)$ by
$\omega^{-\beta u-\gamma u^2-\delta ku-2\gamma xu}$, relabeling
$(v_1,v_2)$ and introducing only a common phase. An affine
permutation $(k,x)\mapsto(ck+e,sx+bk+a)$ substitutes the inverse linear
map on shifts and the transpose on modulations, up to translation
phase; the inverse preserves shifts with $u_1=0$. Conjugation
negates the modulation labels and conjugates $c$. Thus the objective
is invariant. These permutations normalize the diagonal action:
substitution into $x,x^2,kx$ gives those same three types of terms
plus functions of $k$, which are row phases. Conjugation inverts
the diagonal phases. Equal diagonal characters give the moment
blocks; all unequal-character entries vanish. Permutations and
conjugation identify blocks by permuting their rows (conjugation
is represented by swapping holomorphic and antiholomorphic labels
in the real moment functional).

The [independent exact checker](../../analysis/team_conference_r8_local_exact.py)
reads the frozen text witness directly. It expands its 55 disjoint
orbits, checks coverage of all 67,625 equal-character ordered
moments, and enumerates the block orbits covering the full 8,200
four-copy and 16,075 PPT blocks. Thus the 18 and 23 representative
PSD checks suffice for the full matrices. It rebuilds normalization
and objective by finite Fourier orthogonality: in the second
moment the position pair must agree; in the fourth, the two
position sums must agree; otherwise the modulation sums vanish.
All coefficients in these character-summed formulas are integers
apart from the explicit powers of $1/26$. It checks normalization
one and objective zero with integers, and PSD with fraction-free
Schur complements. A positive pivot reduces PSD to the trailing
Schur complement, scaled by a positive integer; a zero pivot
requires its entire trailing row to vanish by the $2\times2$
principal minors. The result is exact, without the floating SDP
data or solver. The paper face calculation has 22 distinct
integer equations of rank 14 in 55 real variables; 41 is the
homogeneous nullspace dimension, **before** normalization.
Splitting the cyclotomic coefficients is justified even for
real moments, not by rational linear independence alone. For
each row, replacing $(v_1,v_2)$ by $j(v_1,v_2)$ for
$j=1,2,3,4$ replaces $\omega$ by $\omega^j$ in the residual
coefficient vector. All those labels are included at the same
row. The polynomial of degree at most three after reduction
must vanish at four distinct roots, so each real coefficient
vanishes. Residuals are closed under the block symmetries,
so the representative-row equations imply the others. These
are zero-objective conditions within the PSD cone, not a
replacement for testing PSD. The four nontrivial PPT kernels
have dimensions 12, 2, 2 and 1. All four-copy blocks are full rank.

The Haar check can also be made exact. For complex standard
Gaussian $g$, the direction is Haar and independent of the radius
by radial symmetry. Coordinate phases force matched monomial
counts in $\mathbb E[g^{\otimes k}\bar g^{\otimes k}]$; the
nonzero entries are products of factorials
($\mathbb E|g_i|^{2m}=m!$), counted by permutations of the $k$ slots.
Multinomial expansion gives $\mathbb E\|g\|^{2k}=
k!\binom{D+k-1}{k}$, so the Haar $k$-copy moment is the sum of
copy permutations divided by $D(D+1)\cdots(D+k-1)$. For a
nonidentity Weyl, $W^{\pm1},W^{\pm2}$ all have zero trace.
At fourth order only the two balanced pairings and six four-cycles
survive the trace against $W,W,W^\dagger,W^\dagger$: contracting
indices along each permutation cycle traces the product on that
cycle. Thus
$\mathbb E q^2=(2D^2+6D)/[D(D+1)(D+2)(D+3)]$ and
$\mathbb E q=1/(D+1)$ by the one balanced two-cycle.
In dimension 25 this gives $\mathbb E V=124(2/(26\cdot27)-1/26^2)
=775/4563>0$. Both Haar moment matrices are positive definite:
a nonzero linear combination of their distinct homogeneous row
monomials is a nonzero polynomial in the real coordinates, and
cannot vanish on the whole sphere since it is homogeneous. Its
squared modulus thus has positive Haar mean. This confirms that
no sound convex moment constraint should exclude the Haar point.
Reject floating solver values or “unknown” duals as certificates;
the exact witness and SOS identity decide this relaxation. In
particular, the displayed dual-identity diagnostic in `solve.py`
divides the cone duals by the normalization scale. Changing the
right-hand side of $L(N^4)=1$ to that scale changes the dual
objective, not the stationarity equation, so that division does
not check the stated identity.

The proposed addition of raw $2\times2$ minors of
$\psi\psi^\dagger$ would also be redundant in this amplitude moment
model. Each minor is the zero polynomial:
$\psi_i\bar\psi_j\psi_k\bar\psi_l
-\psi_i\bar\psi_l\psi_k\bar\psi_j=0$ by commutation. Multiplying or
squaring it cannot add an equation. This does not say that imposing
a nonconvex rank condition on a lifted moment matrix is redundant.

## Algebraic — scoped exclusions and a negative linear screen

Accept the proofs in the [algebraic report](algebraic/round8.md)
with the following scope. In the cyclic argument $F^5=I$ first
gives $(F-I)^2=0\bmod5$ and then $5(F-I)=0\bmod25$ by the binomial
expansion. The phase character is trivial on $5D$ by iterating
conjugation five times. In the joint basis of $5D$, the order-five
symmetry is a diagonal fifth-root phase with affine-linear finite
differences, hence a nonconstant polynomial of degree at most two.
Its level sets have at most 10 points, whereas a cyclic SIC line
has collision $1/13$ there by Fourier Parseval and needs support
at least 13. So the line stabilizer in the cyclic normalizer has
no element of order five. The normalizer therefore has 5-part
625, and the normalizer condition inside a finite 5-group makes
$D$ Sylow in the *full* unitary symmetry group. An elementary
abelian group of order 625 cannot be another Sylow subgroup since
it has exponent five, unlike $D$. This rules out cyclic-to-
elementary covariance transfer even after unitary conjugacy.

For the involution test, the SIC projectors form an operator basis
and sum to $25I$. A Hermitian involution $U$ has odd trace; its
off-fixed-line expectations are $\pm1/\sqrt{26}$. Irrationality
cancels their signed sum, so the number of fixed lines is at least
$25|\operatorname{tr}U|$. Conjugation permutes the operator basis
and its trace is $|\operatorname{tr}U|^2$, forcing a scalar.
This excludes even projective **unitary** orders only. The
polynomial replay also verifies the four narrower parity eliminants:
the squared sum of the nonidentity coefficients at parity
$\epsilon$ would be both $(\epsilon d-1)^2$ and $4k^2/26$ for an
integer $k$, which is impossible for $d=5,25$.

For projective order three with a fixed plane, the direct sum of the
fixed and moving symplectic planes follows from the averaging
projection $(I+F+F^2)/3$. The character phase vanishes on the fixed
plane by the cube relation and is removed on the moving plane
by displacement conjugation since $I-F$ is invertible there.
On the moving ququint the implementation has trace of squared
magnitude 1, because conjugation permutes its Weyl basis with only
the identity fixed. The three eigenvalue multiplicities therefore
sum to 5 with their squares summing to 9, forcing $(1,2,2)$.
The unmoved marginal of an eigenstate has rank at most two, so
its purity is at least $1/2$. Weyl Parseval gives a sum of residuals
on its 24 nonidentity labels of at least $5/2-1-24/26=15/26$.
Squaring by Cauchy–Schwarz and dividing by 25 in the global
variance identity proves the restricted bound $1/13+3/5408$.

For the tested fixed-point-free permutation, freeing all quartic
monomials gives consistent rank-57 systems with quartic
normalization in both types of eigenmode (the two nontrivial ones
are conjugate). The exact script checks the solutions on the original
rows. This excludes only a linear contradiction using these rows;
neither factorization into amplitudes nor absence of a fiducial
follows. No mandatory symmetry of an arbitrary elementary Weyl
SIC was shown, so none of the algebraic exclusions raises global $L$.

## Replay records

`py -m analysis.team_conference_r8_replay` takes `structural`,
`analytic`, `resolve`, or `verify`. Its four `.out` logs record
successful exits for all ten submitted scripts (eleven invocations,
including both Galois modes). Each subprocess is single-threaded
and time-limited, and regenerated artifacts do not overwrite
submissions. The analytic rerun again had solver status `unknown`
with PPT; its regenerated rational witness nevertheless passed all
41 exact block checks.
The independently verified local witness and face rank are recorded
in `analysis/team_conference_r8_local_exact.out`.

## Round 9 directions

1. **SDP:** Compute a sparse pivot basis of the 9,638-column rational
   affine system, starting modulo several primes. Lift and verify
   the pivot solve on all original rows before attempting the 15
   interval PSD checks. If near-singularity persists, seek an exact
   facial or separating certificate rather than tuning floating
   tolerances. To claim a numerical bound from separation, prove
   and verify a quantitative unpinned dual.
2. **Analytic:** Test for a bidegree-$(6,6)$ lift with the
   four-copy point free in the whole zero face. Start with small
   localizing blocks from the rational three-matrix residual
   entries $R_i$ times
   $\psi_a\bar\psi_b$. Their squared norms sum over $a,b$ to
   $N^2|R_i|^2$, so zero forces each such product into the
   relevant Gram kernel. Contract by $N^2$ to the four-copy
   moment and require a checked rational witness or dual. Failure
   of one selected witness to lift does not exclude the face.
3. **Algebraic:** Screen the degree-six Macaulay span of the full
   rational product-column Gram residuals times $\psi_i\bar\psi_j$.
   Use the 8/9-amplitude order-three slice only to pilot the
   implementation; for an unconditional result use the unrestricted
   equations, with translations and affine coordinate permutations
   for sparse reductions. Lift any modular indication and verify
   the coefficient identity over the rationals, not only at sampled
   states. For a verified identity $N^3=\sum_i A_i R_i$, where
   $R_i$ are the unweighted full Gram entries, take $C_i$ to be
   the coefficient one-norm bounds for $|A_i|$ on the sphere.
   Cauchy–Schwarz gives $\sum_i|R_i|^2\ge1/\sum_i C_i^2$ there;
   the notebook's weighted Gram norm dominates the unweighted one,
   so this would give an explicit rational gap.
