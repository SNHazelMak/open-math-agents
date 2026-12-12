# Conference 10 — lower-bound audit

**Verified unconditional lower bound: $L=1/13$, unchanged.**
Write $q(u,v)=|c(u,v)|^2$ and $N=\sum_x|\psi_x|^2$. In the
expansion of $q$, summing over $v$ keeps only equal input positions,
giving $\sum_v q(u,v)=25\sum_x|\psi_x|^2|\psi_{x+u}|^2$.
Summing in $u$ gives $25N^2$. For $N=1$, the origin contributes 1,
so the remaining 624 values sum to 24. Cauchy–Schwarz gives
$P\ge(1+24^2/624)/25=1/13$, with equality exactly when all
624 nonorigin values equal $1/26$. None of the certificates
below improves this bound or decides whether a physical SIC exists.

## SDP — accept the degree-twelve spherical SOS cutoff

1. The [Round 9 exact witness](conference_9.md#sdp--accept-the-exact-feasibility-cutoff)
   is the same normalized $\mathbb Q(\sqrt5)$ input as in all new
   cuts. The already verified swaps descend to a functional $F$ on
   all $(6,6)$ amplitude forms by the
   [pairing-independence proof](conference_9.md#the-sdp-witness-also-excludes-macaulay-identities-through-total-degree-twelve).
   The $(3,3)$ Gram is the balanced Round 9 test: products of
   three Weyl coordinates span all $(3,3)$ amplitude forms, by
   pairing factors into matrix entries and taking the invertible
   Weyl change of basis. The pins kill the full residual ideal
   in $(6,6)$ and $F(N^6)=1$.
2. For $(r,s)=(6,0),(5,1),(4,2)$ the charge decomposition in the
   [team proof](sdp/round10.md#cut-and-symmetry-reduction) is
   exhaustive. Linear and quadratic diagonal characters force
   all cross-charge entries to vanish. Translation sends the
   linear charge to zero since $r-s$ is a unit mod 5, after
   which each quadratic form is carried to one of the five
   representatives by an invertible spatial change of basis.
   Indeed diagonalization uses a vector of nonzero value,
   rescaling reduces nonzero entries to 1 or 2, and
   $(1,1),(1,-1)$ transform $\operatorname{diag}(1,1)$ into
   $\operatorname{diag}(2,2)$. The exact point is invariant
   under frequency negation as checked on both witness
   components; thus the spatial Gram entries are real.
3. In the inverse Weyl sums the six frequencies sum to zero.
   The shift RREF and simultaneous permutations preserve the
   entries. The symmetric frequency shears at the pivot columns
   remove two or three free coordinates, with a phase shift of
   zero because the quadratic charges agree. For the rank-zero
   shift, group frequencies by row space. In rank one the sum
   over nonzero coefficient vectors is 24 at the trivial
   character and $-1$ otherwise. In rank two sum over two
   independent rows: the trivial sum counts $24\cdot20=480$;
   a rank-one pairing gives $20\cdot(-1)=-20$; a rank-two
   pairing gives 5 by subtracting the sum over the span of the
   first row from the unrestricted second-row sum. In the last
   case the span sum is nonzero only when the first row has
   second entry zero, and the character sum over its nonzero
   first entries is $-1$.
4. The interval code performs exact finite-field transforms.
   Evaluations at $w,w^2$ with opposite square-root embeddings
   separate the two components of the real Fourier sum. The
   CRT product exceeds twice the component bound, so reconstruction
   as signed integers is unique. Each witness component is
   rounded down to denominator $2^{80}$.
   Its change affects each spatial entry by less than
   $(1+\sqrt5)/(25\cdot2^{80})<2^{-75}$, since there are at most
   $25^5$ terms before the inverse factor $25^{-6}$ and each
   pin factor is at most one. Adding the integer square-root
   enclosure gives error at most $3/2^{75}$ per entry, and hence
   $12/2^{75}$ for each sum of four sign-translated entries.
   For the proposed dyadic congruence $B$ the check adds
   $\varepsilon\max_i s_i\sum_j s_j$ to the exactly computed
   row norm of $B^T M_{\rm center}B-I$, with $s_i$ the column
   one-norms. Below $1/2$, this proves $B^TMB\succ I/2$;
   then $B$ is invertible and $M\succ0$. Cholesky and the reported
   eigenvalues only propose or diagnose the certificates.
5. In $(4,2)$ the Fourier transform of the pins gives
   $\sum_x \psi_x\psi_{x+u-w}\bar\psi_{x+u}\bar\psi_{x-w}
   -(\delta_{u,0}+\delta_{w,0})N^2/26$.
   The origin correction and the constant pin contribute
   the two deltas, respectively. Multiplying by
   $\psi_i\psi_{-i}$ gives a Gram kernel vector: pairing against
   any conjugated $(4,2)$ monomial leaves a $(4,4)$ multiplier
   of that residual. Its quadratic charge is
   $2ii^T-uw^T-wu^T$ by expansion. Coordinate sign averaging
   splits each representative into the four characters; each
   orbit contributes one basis vector to exactly the characters
   trivial on its stabilizer. For $e_i^\chi=\sum_g\chi(g)f_{gi}$,
   invariance collapses the double sum for the Gram of the
   $e_i^\chi$ to four times the single signed sum of entries.
   Projection to pivot coordinates
   of the selected rational kernel vectors is surjective by a
   nonzero minor modulo 101. Thus the unpivoted coordinate
   vectors span an actual complement, not an assumed numerical
   kernel. Positive definiteness there proves PSD of every
   original block. The checks cover five full $(6,0)$ blocks,
   20 sign blocks for $(5,1)$, and 20 sign-complement blocks for
   $(4,2)$. The restricted line and sampled checks are not needed
   for this conclusion. The tiny negative floating-point
   eigenvalue reported on the unquotiented $(4,2)$ block is
   **not** a negative certificate.
6. A spherical SOS with factors of degree at most six cannot
   improve the bound. Average it over global phase; the average
   of a squared modulus is the sum of squares of its phase
   components. Each component has fixed degree parity. By
   multiplying lower-degree terms by powers of $N$, homogenize
   even components to degree six and odd ones to degree five,
   without changing values on $N=1$. Replace each odd square
   $|g|^2$ by $\sum_i|\psi_i g|^2=N|g|^2$. A degree-six
   component with fixed phase has one bidegree, hence every
   resulting square is checked by one of the four cones or
   by conjugation. Homogeneity extends the equality on the
   unit sphere to the polynomial identity with left side
   $N^2 P_{\rm raw}-L N^6$. Applying $F$ makes this $1/13-L$
   by the pins, while the sum of square evaluations is
   nonnegative. Conversely, on $N=1$ expanding squares and
   using $\sum_{z\ne0}q(z)=24$ gives
   $P-1/13=25^{-1}\sum_{z\ne0}(q(z)-1/26)^2$, itself a
   degree-eight SOS on the sphere. The cutoff is exactly
   $1/13$. This does not cover higher levels or adding
   inequalities valid only on restricted regions.

## Analytic — accept the exact double colon; also a full local lift exists

1. Use the local ideal $I$ of the [three-matrix residuals](../notebook.md#equivalent-three-matrix-rational-variance-formula).
   Invariant projection $\pi$ first keeps matching row counts and
   the three diagonal charges, then averages the 2,000
   permutations $(k,x)\mapsto(ck+e,sx+bk+a)$. The permutation
   group normalizes the diagonal action: substituting its map
   into $x,x^2,kx$ gives combinations of these characters and
   row-only phases. Each generator is a diagonal eigenvector,
   and the permutations move its labels as in the
   [Round 9 proof](conference_9.md#analytic--accept-the-linear-reduction-not-infeasibility).
   The character test therefore discards exactly the zero
   projections. For a representative generator one keeps every
   compatible multiplier; the other generator labels give the
   same projected span by $\pi(gE\cdot m)=\pi(E\cdot g^{-1}m)$.
   Transport of the first multiset to its representative, then
   minimization of the second within the first's stabilizer, is
   an exact orbit key. Summing orbit coefficients expresses the
   projection in the orbit-average basis. Taking primitive
   columns and removing duplicates within each job preserves
   the rational span. The 2,290 figure is a count of retained
   columns, not a global distinct count: for example
   $E_{0,1,1}=E_{0,1,4}$ since at $m=0$ changing the sign of the second
   relative label merely swaps its two conjugated factors, and
   leaves the target unchanged.
2. The 10,265 $(6,6)$ orbit coordinates and nine jobs give
   2,290 columns in $A$; $B$ has the 67 projected
   $N^2$-multiple columns from $(4,4)$. Modulo $2^{31}-1$ the
   ranks of $A$ and $[A\mid B]$ are 1,912 and 1,964, giving
   rational lower bounds by nonzero minors. Each of the 378
   reconstructed integer relations is checked on every row
   and has a nonzero entry at its own nonpivot column and
   zero at the other nonpivot columns. These are independent,
   so $\operatorname{rank}_{\mathbb Q}A=1912$. Consequently
   the preimage of $\operatorname{span}A$ under multiplication
   by $N^2$ in the invariant $(4,4)$ space has dimension at
   most $67-(1964-1912)=15$. This preimage equals
   $\pi((I_{6,6}:N^2)_{4,4})$: $\pi$ commutes with multiplication
   by $N^2$, and a projected ideal element belongs to the
   ideal itself. It contains $\pi(I_{4,4})$ by the ideal
   property, whose dimension is exactly 15 by the small
   rational rank replay. Thus the two spaces coincide.
3. The [small-block reduction](conference_9.md#analytic--accept-the-linear-reduction-not-infeasibility)
   now gives zero extra linear restrictions on the invariant
   four-copy face. The proposed test of full $M_{33}$ for
   *existence of some local lift* is also settled, independently
   of the colon and without a new SDP: the global witness $F$
   annihilates the local ideal in $(6,6)$, since every local
   characteristic residual is one of the global pins. It is
   normalized and positive on all six-copy bidegree cones,
   including $M_{33}$. Restrict to the local problem and twirl
   by the local symmetry; the twirl keeps the local ideal,
   $N$, and every bidegree, so annihilation, normalization,
   and PSD persist. Use the contraction $F_4(f)=F_6(N^2 f)$
   of this twirled functional, so $F_4(N^4)=1$. If $g$ is a four-copy Gram
   row, $N^2|g|^2=\sum_{i,j}|\psi_i\psi_j g|^2$, proving
   the required four-copy PSD constraints as restrictions
   of the six-copy cones. The same identity for the local
   $(2,2)$ residuals proves nonnegativity of the objective
   in this relaxation, while ideal annihilation gives value
   zero. Thus standard single-line six-copy positivity is
   feasible at local variance zero. This does not claim a
   lift of each point or of the **specific** Round 8 witness,
   nor imply existence of a physical point at local variance zero.

## Algebraic — accept the finite reduction and low-defect cutoff

1. The homogeneous ideal identity for $N^7$ needs only
   $(5,5)$ multipliers of the full $(2,2)$ Gram residuals.
   Linear and quadratic phase projections leave exactly
   the moment-difference condition in the
   [team reduction](algebraic/round10.md#1-exact-reduction):
   the paired quadratic phase is $2(q(d)-q(e))$ and
   the diagonal norm correction has zero phase. Affine maps
   and the simultaneous label/side exchange preserve that
   projected set and fix $N^7$. Averaging any identity gives
   an identity in the reduced system; conversely each column
   is an integer orbit sum of actual residual products.
   Rational coefficients suffice by rational row elimination.
   This is an equivalence for **this certificate degree**,
   not a decision procedure for the full inequality.
2. In the Burnside count, invariance makes the multiplicity
   constant on each point cycle. For a fixed difference
   $\delta$, the fixed compatible pair count is
   $\sum_m h(m)h(m-\delta)$ for the cycle histogram $h$.
   For an affine map followed by exchange, one multiset is
   forced to be the image of the other and the first is
   fixed by the square of the map; the pair of residual
   labels must also be exchanged for a column. This gives
   187,205 rows and 65,887 candidate columns before exchange,
   and 94,518 rows and 33,496 columns after exchange.
   Off-diagonal rows strip the common multiset and then use
   a point, line, or plane frame to meet each affine orbit;
   the stabilizers account for the second multiset and
   common part. For a coefficient, every distinct two-point
   monomial split of each side gives exactly one multiplier
   and relative-pair label contribution when centers agree.
   The norm subtraction counts distinct two-point monomials
   twice and squares once. Orbit identification is by the
   labelled affine stabilizer, including non-free orbits.
   The forward-orbit audit independently checks sample
   coefficients and a non-free translation orbit.
3. Before transpose averaging, the exact defect-at-most-four
   subsystem has 22,654 rows. Each of 20,523 singleton
   removals contributes one to both the coefficient and
   augmented ranks, since its pivot column is zero in all
   remaining rows. On the 2,131-row core a modular minor
   gives coefficient rank at least 2,117; 14 reconstructed
   rational dependencies annihilate every touched column
   and the target exactly. Their distinct last nonzero
   coordinates give independence, bounding augmented rank
   above by 2,117. Both ranks of the original slice are
   therefore exactly 22,640: no separating functional can
   be supported on these rows. Averaging a slice solution
   under exchange preserves the equations since exchange
   preserves defect, so the cutoff also holds in the
   transpose formulation. The smaller-prime screen alone
   does not verify all 14 dependencies.
4. Over $\mathbb Q$ the off-diagonal singleton sweep fixes
   2,163 variables to zero. Allowing homogeneous two-term
   substitutions eliminates 4,681 variables in total,
   leaving 28,815 from the original 33,496. Substitution
   preserves equivalence by back-substitution at each
   nonzero pivot; rows whose equations became redundant
   need not be stored. The 94,518 figure describes the
   original row slots, not a count of nonredundant rows
   after elimination. The transpose coefficient is the sum of
   the two affine-column coefficients when exchange pairs
   distinct columns, and is unchanged on a fixed column.
   The 301 matched rows are consistent
   with those substitutions by a full-row-rank modular
   minor, but this ignores other off-diagonal equations.
   **Full membership and full nonmembership remain
   unverified.** A full verified identity would improve
   the lower bound: on $N=1$, if $C_i$ bounds the coefficient
   one-norm of multiplier $A_i$, then
   $1=|\sum_i A_iR_i|^2\le(\sum_i C_i^2)(\sum_i|R_i|^2)$.
   The [full Frobenius residual identity](../notebook.md#full-sic-face-as-a-rational-matrix-residual)
   gives $P-1/13\ge\sum_i|R_i|^2/26^2$. No such identity
   was found in this round.

## Replay records

From the problem directory, run
`py -m analysis.team_conference_r10_replay <suite>` for `sdp-base`,
`sdp`, `pins`, `analytic`, and `algebraic`, then `check`. The
runner saves adjacent `analysis/team_conference_r10_replay_<suite>.out`
records, caps each child calculation at 1,150 seconds and sets
numerical-library thread counts to one. The analytic replay
rebuilds all nine column files and the norm columns in a
disposable project-local directory instead of trusting cached
inputs. The `check` suite requires the exact certificate counts
and ranks, not just successful process exit or numerical spectra.
All five suites completed; `analysis/team_conference_r10_replay_check.out`
records the final pass.

## Round 11 directions

1. **SDP:** Build degree-seven amplitude lifts with exact
   contraction to the degree-six affine space. Start with
   symmetry-reduced $(4,3)$ and $(7,0)$ blocks and known
   pin kernels. In constructing $(6,1)$ keep the nonzero
   linear charges as well as zero, since translation cannot
   shift the charge there. If the frozen point fails, free
   the lower and upper moments together before declaring
   separation. Seek an exactly verified unpinned dual for
   $N^3P_{\rm raw}-LN^7$.
2. **Analytic:** Do not retest ordinary full single-line
   six-copy positivity. Try validated interval exclusion in
   pure-row coordinates, not in averaged moments: for a
   chosen rational $\delta>0$, $V_{\ell_0}\le\delta$
   restricts the two weight Fourier coefficients to
   $\left|\ |\widehat r(j)|^2-1/26\right|\le\sqrt{\delta}$. In each row
   divide by a largest-magnitude amplitude and use the four
   complex ratios of modulus at most one; the row projector
   is rational in those ratios and its denominator is at
   least one. Use the three rational matrix residuals with
   interval contractors. A certified cover excluding every
   box at some $\delta>0$ gives
   $P\ge1/13+(156/775)\delta$.
3. **Algebraic:** Work on the transpose-reduced remainder
   after exact substitutions, prioritizing the defect-seven
   off-diagonal layer (before substitution it touches only
   defect-five multipliers). Use sparse modular pivots to
   choose an elimination order, then verify either a
   reconstructed identity against every coefficient or
   a lifted rational separating functional against every
   column. Do not rerun the defect-at-most-four search.
