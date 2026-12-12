# Conference 9 — lower-bound audit

**Verified unconditional lower bound: $L=1/13$, unchanged.** Distinct
Weyl shifts give zero trace for the relative Weyl; for equal shifts
the trace is a character sum, zero for distinct frequencies. Each
Weyl has squared Hilbert–Schmidt norm 25. Expanding the normalized
rank-one projector (squared norm 1) in this basis therefore gives
$\sum_z q(z)=25$ for $q(z)=|c(z)|^2$. As $q(0)=1$, Cauchy–Schwarz
gives $P\ge(1+24^2/624)/25=1/13$, with equality only at
$q(z)=1/26$ off the origin. No team checked a stronger global bound.

## SDP — accept the exact feasibility cutoff

1. The [Round 8 quotient](conference_8.md#sdp--exact-compression-not-a-certificate)
   removes actual radical directions under the exact pins and
   swaps; it is not a projection onto a merely positive principal
   minor. Charge and shear characters give the 15 representative
   blocks. The new witness is normalized, real in its orbit values,
   and uses the same pin-normal indexing (each nonzero opposite pair
   contributes a factor $1/26$).
2. For the lifted swap equations, verify both integer numerator
   components in $\mathbb Q(\sqrt5)$ after clearing the common
   denominator and $26^3$. For the largest absolute input numerator
   $C$, each result has absolute value at most
   $313(102+5\cdot2)26^3 C$ by the width and coefficient checks.
   The moduli are pairwise coprime and their product exceeds the
   bound. Zero at each modulus implies exact zero. The modular
   operations fit signed 64 bits: the multiplication before
   reduction is bounded by $26^3 2^{44}$, and the accumulated row
   by $313(102+5\cdot2)2^{44}$. This checks all 1,953,433 indexed
   original cosine rows on the same point used below.
3. For each quotient block, the dyadic intervals use integer square
   roots and the fifth-root real parts $(\sqrt5-1)/4$ and
   $(-1-\sqrt5)/4$; the corresponding positive imaginary parts
   square to $(5+\sqrt5)/8$ and $(5-\sqrt5)/8$. The interval products
   with $\sqrt5$ use all endpoint products. Each real and imaginary
   entry is within $2/2^{75}$ of its Hermitian dyadic center $M_0$.
   For the proposed dyadic matrix $B$, let $s_j$ be the sum of
   $|\operatorname{Re}B_{ij}|+|\operatorname{Im}B_{ij}|$ over $i$.
   By the triangle inequality the error in entry $(j,k)$ of
   $B^*(M-M_0)B$ is at most $(4/2^{75})s_j s_k$. Add the maximum
   row sum of these bounds to the exactly evaluated row norm of
   $B^*M_0B-I$. Each result is below $1/2$, so $B^*MB\succ I/2$
   by Hermiticity and Gershgorin. In particular $B$ is invertible
   and each exact block is positive definite. Floating-point
   Cholesky proposes $B$ but establishes none of these inequalities.
4. The pins evaluate the purity functional to
   $(1+624/26^2)/25=1/13$. The exact pseudomoment precludes
   separation of the SIC face by this relaxation, and also any
   better bound by the otherwise identical relaxation with the
   pins removed. It proves neither existence of a SIC nor
   feasibility of other positivity cuts.
5. In the **Galois-split rational affine system** the nonzero
   modular pivots certify a minor of order 9,586, hence a rational
   rank lower bound. The 52 submitted rational kernel vectors check
   against all 177,549 rows and restrict to the identity on the
   free columns, so rank is at most $9638-52$. Normalization is
   itself a free coordinate: setting it to one leaves 51 affine
   parameters in this split system. A modular rank alone, or
   failed rational reconstruction at a smaller modulus, would not
   establish this claim.

### The SDP witness also excludes Macaulay identities through total degree twelve

1. Treat the 625 entries of a formal matrix $\rho$ as independent,
   and let $c_z=\operatorname{tr}(\rho W_z)$; the Weyl basis gives
   an invertible linear change of variables. Homogenize the
   witness by interpreting zero labels as $c_0=\operatorname{tr}\rho$.
   The exact orbit values define a linear functional on all
   products of six such variables, set to zero at nonzero total
   charge. Its value on $c_0^6$ is 1.
2. For the copy swap $S$, Weyl orthogonality and the identity
   $\operatorname{tr}[(A\otimes B)S]=\operatorname{tr}(AB)$ give
   $S=25^{-1}\sum_w W_w\otimes W_{-w}$. Thus
   $\operatorname{tr}[(W_a\otimes W_{p-a})S(\rho\otimes\rho)]$
   is the sum of $c_{a+w}c_{p-a-w}/25$ with phases
   $\omega^{3([a,w]-[p-a,w])}$, by the Weyl product rule.
   With $r=a-p/2$ and $r'=r+w$, the exponent is $[r,r']$ in
   $\mathbb F_5$. Pairing $r'$ and $-r'$ gives the verified cosine
   swap equations after subtracting the original product.
   For four given spectator labels $z_3,z_4,z_5,z_6$ in a
   zero-charge equation, take $b=-z_3$ and column
   $(z_4,z_5,z_6)$, and negate the first three labels for the row.
   This is exactly a lifted equation checked by the indexed
   representative blocks. A nonzero-charge equation vanishes
   identically under the witness since every summand keeps its
   charge. Thus the functional kills every pair-swap difference
   times each product of four spectators.
3. By linearity in the Weyl basis, choose the two matrix units
   in this difference to get
   $\rho_{ij}\rho_{k\ell}-\rho_{kj}\rho_{i\ell}$, times arbitrary
   quartic matrix-entry multipliers. These differences generate
   the kernel in degree six of the substitution
   $\rho_{ij}\mapsto\psi_i\phi_j$: two monomials with equal images
   have the same row and column multisets, so after aligning rows
   one can permute the columns into place by transpositions.
   The telescoping difference is a sum of these multiplied
   minors. Any polynomial in the kernel is a linear combination
   of differences within such classes, since the distinct amplitude
   monomials are linearly independent. Also every $(6,6)$ amplitude
   monomial is an image, by pairing its factors. Therefore the
   functional descends to all $(6,6)$ amplitude forms.
4. Now $c_0=N$. The pins annihilate each
   $(c_zc_{-z}-N^2/26)$ times every product of four Weyl
   variables. These products span the $(4,4)$ amplitude
   forms by the same matrix-entry pairing and Weyl change of
   basis. Weyl inversion for the relative Gram matrix identifies
   the full rational Gram residual span with these residuals
   (the origin difference is identically zero); the local
   characteristic residuals are a subset. Hence the descended
   functional annihilates the $(6,6)$ part of either residual
   ideal, but takes value 1 on $N^6$. If either ideal contained
   $N^j$ for $j\le 6$, multiplying by $N^{6-j}$ would contradict
   this. This consequence only uses the exact affine witness.
   It does not give positivity on any untested cut.

## Analytic — accept the linear reduction, not infeasibility

1. In the local model let $N=\sum_a\psi_a\phi_a$, with $\phi$ an
   independent formal conjugate, and let $I$ be the ideal of the
   normalized-target residuals. The [two Fourier transforms](../notebook.md#equivalent-three-matrix-rational-variance-formula)
   are invertible (Fourier in $v_1$, then Weyl expansion on the
   relative coordinate). Include the identically zero origin
   residual and homogenize the targets by $N^2$; these same linear
   transformations identify the span of the residuals with that
   of the rational entries $E_{m,d,d'}$. Extension to the
   cyclotomic field does not change rational ideal membership:
   write a solution in a field basis containing 1 and take the
   coefficient of 1 in the polynomial identity.
2. In the four-copy zero face, each Hermitian residual $R_i$ has
   $L_4(R_i^2)=0$, since the values are nonnegative by $M_{22}$
   positivity and sum to zero. Its Gram row vanishes by
   Cauchy–Schwarz, so $L_4$ annihilates $I_{4,4}$. Since
   $L_4(N^4)=1$, this also excludes $N^4$ from $I_{4,4}$.
   For a six-copy lift with full
   $M_{33}\succeq0$, put $q_{iab}=R_i\psi_a\phi_b$. Then
   $\sum_{a,b}q_{iab}\overline{q_{iab}}=N^2R_i^2$ and applying
   $L_6$ gives zero by contraction. Each diagonal is nonnegative
   and hence zero; testing any $2$-by-$2$ principal Gram matrix
   gives zero cross terms with every $(3,3)$ monomial. Every
   $(4,4)$ monomial factors as $\psi_a\phi_b$ times a conjugated
   $(3,3)$ monomial, so $L_6\perp I_{6,6}$.
3. After imposing **that full linear kernel condition**, the
   principal block on the $q_{iab}$ and $N$ times $(2,2)$ monomials
   is $\operatorname{diag}(0,M_{22})$. The contraction prescribes
   $L_6(N^2 f)=L_4(f)$. These prescribed values and the zero values
   on $I_{6,6}$ agree on the intersection exactly when $L_4$
   annihilates $(I_{6,6}:N^2)_{4,4}$. In that case the induced
   functional on the sum extends to the ambient space by choosing
   any complement, then averaging with its Hermitian conjugate.
   This proves sufficiency for the linear constraints and the
   **small block only**. The small block on its own does not
   justify the kernel condition against monomials outside it.
4. For $N\nu\in I_{k,k}$, $k\le 5$, and $m$ of bidegree
   $(5-k,5-k)$, $N^2\nu m=(N\nu)(Nm)\in I_{6,6}$, which
   gives the stated sub-colon tests. The invariant projection
   commutes with multiplication by $N$ and preserves $I$:
   the diagonal characters act homogeneously on each generator,
   and $(k,x)\mapsto(ck+e,sx+bk+a)$ sends generator labels
   $(m,d,d')$ to $(cm,sd+bm/2,sd'+bm/2)$. This follows by using
   the transformed common coordinate $sx+bk+a+bm/2$ as the new
   center. The diagonal and opposite-label targets are unchanged
   under this substitution (the opposite-label term only occurs
   at $m=0$). Thus for invariant $L_4$ only the invariant colon
   projection is needed. The known face has 41 homogeneous
   dimensions **before** normalization.
5. The first two colon screens are in $\mathbb F_{2^{31}-1}$,
   not tests over $\mathbb Q$. The replays give zero excess
   across 16,075 $(2,2)$ sectors and 60 orbits of $(3,3)$ sectors,
   respectively. The submitted invariant third
   screen additionally uses a seeded random right compression;
   its computed ranks are not by themselves upper bounds on the
   full modular ranks. The conference checked this third colon
   independently over $\mathbb Q$, without random projection.
   After diagonal projection only charge-zero products survive.
   For the permutation projection, take one generator per orbit
   of the label action in step 4 but retain **all** compatible
   multipliers for that representative: $\pi(gE\cdot m)=
   \pi(E\cdot g^{-1}m)$ for each permutation $g$.
   Summing coefficients within each monomial orbit gives
   coordinates on the invariant space, with no divisions needed
   because the corresponding invariant basis vectors are orbit
   averages. `analysis/team_conference_r9_colon_exact.py` enumerates
   the 67 and 725 orbit coordinates in degrees four and five,
   forms these complete integer columns after clearing 26 from
   the residual denominators, and eliminates over the rationals.
   It obtains $\operatorname{rank}\pi(I_{4,4})=15$,
   $\operatorname{rank}\pi(I_{5,5})=115$ and
   $\operatorname{rank}[\pi(I_{5,5})\mid N R_{4,4}^{\rm inv}]=167$.
   Thus the inverse image of $\pi(I_{5,5})$ under multiplication
   by $N$ in $R_{4,4}^{\rm inv}$ has dimension $67-(167-115)=15$.
   It equals the projected colon: one inclusion follows by
   commuting $\pi$ with multiplication by $N$; for the other,
   an invariant preimage belongs to the colon itself because
   $\pi(I_{5,5})\subset I_{5,5}$.
   It contains $\pi(I_{4,4})$ by the ideal property, so they are
   equal. This also makes every earlier sub-colon product in
   step 4 redundant on the invariant four-copy face:
   $N(\nu m)\in I_{5,5}$, so $\pi(\nu m)\in\pi(I_{4,4})$.
   In particular $N^5\notin I_{5,5}$ for this local ideal:
   otherwise its invariant quotient $N^4$ would be in
   $\pi(I_{4,4})\subset I_{4,4}$, contrary to step 2.
6. Neither a nominal zero excess nor nonlinear least-squares
   residuals prove physical infeasibility. The dimension
   heuristic does not determine membership of $N^6$; the
   affine SDP witness does, by the separate proof above.
   The full double colon and positivity of the untested lift
   blocks remain open.

## Algebraic — accept the bounded-degree obstructions and reduction

1. The full product-column generators have bidegree $(2,2)$,
   so a homogeneous identity for $N^j$ needs only multipliers of
   bidegree $(j-2,j-2)$. The formal substitution between
   $(\psi,\phi)$ and the real/imaginary coordinates is invertible
   over $\mathbb C$. Weyl averaging fixes each residual: translation
   reindexes its center and the two pair sums agree. At total
   degree six the averaged multipliers are multiples of $N$,
   since modulation keeps only matched single indices and
   translation is transitive. Cancelling $N$ reduces to the
   quartic test. The exact quartic functional takes 2 on a matched
   repeated pair, 1 on a matched distinct pair and 0 on mismatches.
   It has value 650 on $N^2$, and values 50, 25 and 0 on the
   repeated diagonal, other diagonals and off diagonals of the
   unscaled Gram generators. This gives zero on every integer
   residual after the factor 26 and norm subtraction.
2. The degree-six slice restriction is not used to infer a global
   symmetry. In each tested eigenmode the cyclic orbit gives the
   8 nonzero-coordinate representatives (and the origin in the
   trivial mode). The exact check verifies the field phase on an
   8-step wrap and the quadratic charge covariance. Discarding
   nonzero charges and quotienting the remaining monomials by
   cyclic translate differences are linear maps, hence preserve
   any putative identity with its target; inverse phases act on
   the conjugate variables. In the nontrivial mode multiplying
   rows by the primitive cube root includes their full field
   span over $\mathbb Q$. The two rational duals evaluate
   identically to zero on all projected rows and nonzero on the
   projected norm target; conjugation covers the other
   nontrivial eigenvalue. This rules out the proposed sextic
   identities, not SICs on the slices.
3. At total degree eight, modulation leaves equal pair sums.
   Dividing by two determines the common center, and translating
   both pairs averages to their Gram generator divided by 25.
   Each Gram generator is the corresponding residual plus its
   norm correction, divided by 26. Thus one needs only
   $N^2R_{de}$ and unordered products of two residuals. Averaging
   over $\mathrm{GL}(2,5)$ yields exactly $6+109$ orbit sums
   (not necessarily independent). The five fixed integer weights
   in the report vanish on every unweighted orbit sum and give
   338 on $N^4$. Each selected coefficient is obtained by summing
   over distinct ordered splits into two unordered pairs per
   side, which enumerates precisely the monomial products. The
   functional is zero on unselected monomials, so the partial
   coefficient screen needs no exact rank assertion for the
   omitted columns.
4. At total degree ten, use equal triple sums and divide by
   three to translate to center zero. Translation bijects the
   25 center classes of multisets of size three, leaving
   $\binom{27}{3}/25=117$ multiplier shapes on each side.
   A group element with $a$ fixed relative labels and $b$ fixed
   triple shapes fixes $(ab)^2$ ordered residual–multiplier labels.
   Burnside's count is 5,426 orbit sums. This is a finite
   reduction of this degree-ten **certificate search only**.
   The team's matrix was not tested, but the exact SDP witness
   already implies nonmembership at this degree and at degree
   twelve. Bounded-degree nonmembership cannot decide existence
   of a SIC.

## Replay records

From the project directory, `py -m analysis.team_conference_r9_replay`
takes `algebraic`, `analytic`, `colon`, `colon-exact`, `sdp-rank`,
`sdp-psd`, or `sdp-lift`. Each suite saves an adjacent
`analysis/team_conference_r9_replay_<suite>.out`. Exact
certificate tests are separate from exploratory numerical
diagnostics. Reconstructed files go in a disposable subdirectory
under `analysis/`, not over the submitted witnesses.

## Round 10 directions

1. **SDP:** Add Clifford-reduced unbalanced amplitude Gram cuts
   $(6,0),(5,1),(4,2)$ at the existing moment degree. Each entry
   has bidegree $(6,6)$, so pair its factors into six entries of
   $\rho=\psi\psi^*$ and expand each entry in the Weyl basis.
   Evaluate small principal blocks on the frozen point first, then test
   promising cuts with all affine parameters free (verify any
   symmetry restriction for the new cuts). A failed frozen point
   is not separation. Aim for an exact quantitative dual of a
   strengthened unpinned test.
2. **Analytic:** Compute the invariant double colon directly by
   adjoining $N^2 R_{4,4}$ to the projected $I_{6,6}$ column
   span. Use generator–multiplier orbit representatives and
   split the column construction into bounded jobs. Verify
   ranks or kernel relations over $\mathbb Q$; if there are new
   constraints, impose them on the entire local zero face and
   seek an exact positive local variance bound $\delta_0$,
   which would give $P\ge 1/13+(156/775)\delta_0$.
3. **Algebraic:** Skip degrees ten and twelve; screen $N^7$ in
   the unrestricted ideal at total degree fourteen. Start with
   Weyl averaging on degree-$(5,5)$ multipliers: keep equal
   index sums and enumerate common translation orbits directly
   (division by five is invalid). Screen sparse orbit coefficients
   modulo primes, then lift and verify the full polynomial
   identity exactly, or verify a separating coefficient
   functional for nonmembership. For verified multipliers with
   coefficient one-norms $C_i$, $1=|\sum_i A_i R_i|$ on the
   unit sphere gives $\sum_i|R_i|^2\ge1/\sum_i C_i^2$ by
   Cauchy–Schwarz. The full Frobenius residual dominates
   $26^{-2}\sum_i|R_i|^2$, giving a rational improvement.
