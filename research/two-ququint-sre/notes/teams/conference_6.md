# Conference 6 — lower-bound audit

**Verified lower bound: $L=1/13$, unchanged.** No certificate excludes this value
for physical states. The exact characteristic SDP witness is not a physical state.

## SDP — accept the exact cutoff, not a positive gap

- Use $W_z=\omega^{3u\cdot v}X^u Z^v$ for $z=(u,v)$. In a product the extra
  exponent relative to $W_{z+w}$ is $v\cdot u'-3(u\cdot v'+u'\cdot v)=3[z,w]$
  modulo 5; $W_z^\dagger=W_{-z}$. Zero displacement and zero modulation are
  both required for a nonzero trace, giving the orthogonal Weyl basis.
  Twirling over Weyl translations kills Gram entries of unequal total label
  by character orthogonality. Twirling over the symplectic action is legitimate
  by the matrix automorphism argument in the [notebook](../notebook.md).
  The action of $-I$ gives real averaged entries, and each charge has
  $(625+1)/2=313$ pairs (one fixed point of $a\mapsto q-a$).
- The orbit code is sound. In rank 1 it normalizes a row spanning the row space;
  in rank 2 it normalizes the normal vector obtained from a nonzero row cross
  product modulo 5; in ranks 0 and 3 the row space is unique. Equal row spaces
  mean identical column relations; equal alternating Grams make the induced
  map of column spans an isometry. To extend this map, split each span into
  symplectic pairs and its radical by successively removing nondegenerate
  pairs. In the orthogonal complement of those pairs, a radical basis $r_i$
  has partners $s_i$ with $[r_i,s_j]=\delta_{ij}$ by nondegeneracy.
  Replacing $s_i$ by $s_i-\frac12\sum_j[s_i,s_j]r_j$ makes the partners
  mutually orthogonal without changing their pairings with the radical.
  Complete the resulting symplectic basis on the remaining complement
  by pairing nonzero vectors. Matching the completed bases extends the
  isometry. The fourth column is determined by total label zero; minimizing
  the ordered code over permutations therefore classifies the unordered labels.
- In the expansion $\rho=(1/25)\sum_a c(a)W_{-a}$, the coefficient equation
  from $\rho^2=\rho$ at $W_{-q}$ is
  $\sum_a\omega^{3[a,q]}c(a)c(q-a)=25c(q)$.
  Pairing $a,q-a$ yields the real cosine null relation.
  For the minors, $F=\sum_{ij}E_{ij}\otimes E_{ji}$ is the swap; changing
  Hilbert–Schmidt orthonormal basis gives $F=(1/25)\sum_s W_s\otimes W_{-s}$.
  The entries of $F(\rho\otimes\rho)-\rho\otimes\rho$ are exactly the
  $2\times2$ minors. In the coefficient at $(W_{-a'},W_{a'-q})$ the necessary
  shift is $s=a-a'$ and the exponent is $3[s,q-2a]=[a'-q/2,a-q/2]$.
  Summing over pair representatives gives the reported cosine kernel $K$,
  including the half-weight at $a=q/2$. Thus $Kf=f$ for a pure state and
  $(K-I)M_q=0$ after lifting and twirling.
- `team_sdp_r6_exact.py` replayed successfully: its rational/algebraic
  residuals vanish, the objective is exactly $1/13$, and the two real
  symmetric charge blocks pass exact PSD checks. The representative-column
  shortcut is valid: each implemented transvection preserves the pairing
  and fixes $q$; the orbit matrices, purity weight and minor operator are
  invariant under the induced simultaneous permutations. Hence verifying
  the equations on one column per generated orbit suffices, without
  needing the transvections to generate the entire little group.
  The annihilating polynomial for each negative scaled block is checked
  on full representative columns; commutation extends the check to all
  columns. The monic polynomials of degrees 2 and 12 have nonnegative exact
  coefficients, so are strictly positive on the positive real axis.
  Consequently the negative scaled blocks have no positive eigenvalues.
  The zero-charge purity row and PSD principal minor give the matching
  lower bound, as shown in the notebook.
- Reject the positive objectives from the numerical solves as bounds:
  the exact witness already rules out those gaps for the stated formulation.
  The supplemental $(4,0)$ and $(3,1)$ amplitude tests remain numerical.
  Their sum-block decomposition is consistent with zero total Weyl label:
  transposing factor 4 reverses its displacement in the sum; uniform
  shift changes the sum by 4 or 2 times the shift, which is invertible
  modulo 5 in either sector. The replay reproduced the reported minimum
  eigenvalues near $4.67\cdot10^{-5}$ and $1.00\cdot10^{-5}$, but these
  positive numerical values do not establish exact PSD for those cones.

## Analytic — accept the local reduction, not infeasibility

- Accept Lemmas A–D with the block understood as
  $\rho_k=r_k|\phi_k\rangle\langle\phi_k|$, not a vector-valued density
  matrix. The [notebook](../notebook.md) proves the count, Clifford
  transitivity, Fourier split, and the factor $156/775$, and gives a
  three-matrix rational formulation of the same 44-dimensional problem.
- The cross-ambiguity equivalence follows by Weyl expansion: for each
  $m$, $\sum_k\operatorname{tr}(\rho_{k+m}W_x\rho_k W_x^\dagger)
  =(1/5)\sum_w A_m(w)\omega^{[x,w]}$. This is constant in $x$ iff
  every nonorigin $A_m(w)$ vanishes, by invertibility of the Fourier
  transform. At zero variance, Parseval for $r$ gives
  $\sum_k r_k^2=(1+4t)/5=3/13$; since the characteristic coefficients
  of $\sum_k\rho_k$ at nonzero $w$ have squared magnitude $t$ (set
  $v_1=0$), Weyl Parseval gives its purity $(1+24t)/5=5/13$.
  The proposed diagonal cancellation is correct conditional on the
  common row state being an exact ququint SIC: the displayed $r$
  has nonzero Fourier magnitudes $\sqrt{t}$, is positive by
  $1-4\sqrt{t}>0$, and then $A_0(w)=(3/13)(1/6)=t$ for $w\ne0$.
  The report supplies no exact row fiducial; the conditional example
  is not needed for the reduction or a local SIC witness.
- Reject exact feasibility for up to four Lagrangians and exact
  infeasibility for five or six. Small positive residuals, failed
  searches, and the equation count certify neither. A multistart
  residual is an objective at a candidate, not a lower bound on $V_*$;
  in particular it does not imply $P\ge 0.077042$. The replay did
  observe approximately $4.09\cdot10^{-5}$ for five Lagrangians and
  $5.91\cdot10^{-4}$ for six in the best cited runs.
- The uncentered local-fourth-moment failure and the two scalar
  Wigner-moment failures now have exact counterexamples in
  [dead ends](../dead_ends.md). The named canonical cubic Alltop state
  has Wigner third moment 4, not 1. The near-$49/625$ endpoint with
  third moment close to 1 in the team log is not an exact witness.
  The `fakesic` helper only compares two Fourier representations:
  it does not run the feasibility search mentioned in its docstring.

## Literature — accept replay as exploratory evidence only

- The scan is not a proof of even local minimality: the code records
  returned L-BFGS endpoints, not certified critical points, and the
  profile check compares only the first 60 sorted rounded entries and
  thresholded support sizes. The replay reproduced 109 of 1500
  endpoints below 0.0790, all within $10^{-8}$ of $49/625$, with the
  next observed value near 0.08134. Reject the exclusion of other
  minima and the Clifford-orbit uniqueness claim. A sorted overlap
  profile alone does not verify a Clifford map or identify the zero set.
- Even for the already-known canonical Alltop profile, the vertical
  Lagrangian has the *minimum* possible mass (the origin mass alone),
  not a high-mass concentration. Other Lagrangians sharing a line with
  it have four additional zeros and 20 nonzero-label entries of mass
  $1/625$, since a line has four nonzero labels. For example take the
  span of the first-ququint $Z$ label and the second-ququint $X$ label.
  Only transverse Lagrangians have all 24 nonorigin entries at $1/625$.
  To check the canonical profile, $\psi(x)=\omega^{\operatorname{Tr}_{25/5}(x^3)}/5$
  gives zero for $u=0,v\ne0$ by character orthogonality. For $u\ne0$,
  the character phase is quadratic in $x$ with polarization
  $-\operatorname{Tr}_{25/5}(6u x h)$ at difference $h$. In the absolute
  square of the character sum, the sum over $x$ vanishes for every
  $h\ne0$ (take $x=(uh)^{-1}$ to see that the linear form is nonzero).
  The $h=0$ term gives $25/25^2=1/25$ for $|c(u,v)|^2$; dividing by 25
  gives the claimed mass. This establishes the profile only for this
  construction, not uniqueness.
- No literature theorem was audited by the team. The proposed
  concentrated/balanced split does not address the balanced region
  and supplies no improved bound.

## Replay records

`py -m analysis.team_conference_r6_rerun` from the research directory
replays the cited team scripts (including all three SDP flags/configurations)
with one BLAS thread per worker and at most four numerical workers.
All 15 replays exited successfully; the full output is
`analysis/team_conference_r6_rerun.out`. The independent
exact Wigner check is `py -m analysis.team_conference_r6_wigner_exact`
with output saved alongside it. Numerical replay is not certification.

## Round 7 directions

1. **SDP:** Build the degree-six characteristic Gram SDP on the SIC
   face. Multiply the twisted purity and swap-minor equations by one
   characteristic variable before lifting, preserve the charge
   decomposition, and require an exact infeasibility certificate or
   an exact extension witness. If infeasible, unpin the objective and
   verify a dual giving a concrete positive gap.
2. **Analytic:** Use the three $5\times5$ relative-coordinate matrices
   in the notebook. Start at exact zero variance with the two-circle
   $r$-parameterization; exploit rank-one blocks to rule out the three
   matrix targets, then certify a positive residual bound by rational
   SOS or interval branch-and-bound over the four-dimensional weight simplex.
3. **Literature:** Check the exact Godsil–Roy and Zhu covariance results
   against the projective label group $\mathbb F_5^4$, including the
   hypotheses on extra symmetry and the distinction from cyclic
   dimension-25 Weyls. Bring back a theorem with verified hypotheses
   and a quantitative inequality, or an explicit account of which
   hypothesis fails; do not repeat multistart scans.
