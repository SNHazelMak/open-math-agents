# Conference 7 — lower-bound audit

**Verified lower bound: $L=1/13$, unchanged.** No team has excluded a physical
fiducial on the SIC face or certified a positive numerical gap. Weyl
Parseval gives $\sum_z |c_z|^2=25$; $c_0=1$ and Cauchy–Schwarz give
$\sum_{z\ne0}|c_z|^4\ge24^2/624=12/13$. Dividing the full fourth sum
by 25 gives the verified bound.

## SDP — exact reduction, no certificate

Accept the exact reduction of the specified pinned cubic Gram test.
It is a necessary test, not a characterization of physical states.

1. Use the rephased Weyls and verified swap kernel in
   [conference 6](conference_6.md#sdp--accept-the-exact-cutoff-not-a-positive-gap).
   In total label $q$ take the products of three characteristics,
   padding by $c_0=1$. On ordered triples summing to $q$ the identity,
   each transposition, and each three-cycle fix $625^2$, $625$, and one
   triple respectively (2 and 3 are invertible modulo 5). Burnside
   gives $(625^2+3\cdot625+2)/6=65417$ unordered triples per charge.
   Weyl twirling eliminates unequal charges, and the
   symplectic twirl preserves PSD and the equations by Weyl relabeling.
   Conjugation of $y(-T\cup U)$ negates its labels; $-I$ in the
   symplectic group makes it real. Hence $M_q[T,U]=y(-T\cup U)$ is real
   symmetric. A true SIC multiplies a moment by $t=1/26$ for each
   opposite nonzero pair removed. Repeated removal is independent
   of order because the count is the smaller sign multiplicity
   for each opposite pair of labels.
2. For a chosen multiplier $c_b$, order each pair $\{a,p-a\}$ at
   $p=q-b$ by its smaller representative. The lifted row relations
   are $(K-I)M_q[\{a,p-a,b\},:]=0$ with the Round 6
   $K_{a'a}=(2-\mathbf 1_{a=p/2})\cos(2\pi[a'-p/2,a-p/2]/5)/25$.
   The $a'=0$ row has exponent $[a,p]/2$ and is the multiplied
   twisted-purity equation. The code checks this row exactly for
   every multiplier in both charge representatives. For the affine
   reduction, checking all rows for one column in each stabilizer
   orbit suffices by covariance; the map between column records
   fixes the prepended $q,b$. Affine blocks are assembled with
   integer coefficients for $100(K-I)$ in $\mathbb Q(\sqrt5)$
   and exact powers of 26 from the pins.
3. A row space determines precisely the relations between the labeled
   columns. The alternating Gram determines the pairing on their
   span. Equal records give a span isometry, which extends using
   symplectic pairs and dual partners to the radical, as in
   conference 6. With a zero sum, the last label is determined.
   Thus $S_6$ slot permutations of the five-column records give
   exactly the unordered classes. For rank 0–2 all alternating
   forms occur, for rank 3 the form cannot vanish (the maximum
   isotropic dimension is 2) and a symplectic pair plus one
   radical vector realizes each nonzero form. In rank 4 exactly
   the nondegenerate forms occur. The Burnside calculation enumerates
   fixed RREF spaces for each cycle type, uses the pivot columns
   to recover the induced matrix, and counts its invariant forms
   (excluding the forbidden ranks). The fast lookup takes row-space
   orbits and the induced form orbits of their stabilizers.
   Both calculations give 18,207 orbits and pin-normal degree counts
   $[1,0,0,4,18,318,17023]$. The identity is fixed, leaving 17,363
   nonconstant variables and 1,953,433 represented scalar equations,
   not claimed independent.
4. To check the exact PSD compression, map a formal monomial to
   $\Pi_{\rm sym}(W_a\otimes W_b\otimes W_c)\Pi_{\rm sym}$.
   A functional on monomials specifies a permutation-invariant ordered
   Weyl coefficient array. Its associated operator, expanded in the
   dual Weyl tensors, therefore commutes with copy swaps. The local
   swap equations say that each left swap fixes this operator.
   Commutation then gives the right equations as well, so the operator
   has symmetric support on both sides. Conversely every such supported
   operator gives a functional satisfying all swap equations by the
   same trace pairing. Thus the annihilator of the swap relations
   is the dual of the projected operator space, and the relations
   generate exactly the kernel. The Gram descends to that quotient
   by the imposed row relations and Hermiticity.
5. Put $s=(x_1+x_2+x_3)/3$ and $d_i=x_i-s$.
   Copy permutations fix $s$ and permute the centered triples.
   There are 117 unordered centered triples: the identity on
   ordered triples fixes $25^2$, each transposition fixes 25,
   and each three-cycle fixes one. Simultaneous Weyls translate
   $s$ and modulate it by $3v\cdot s$, so at fixed adjoint
   charge there is one center operator factor by Weyl orthogonality
   and $117^2=13689$ relative coordinates. Projection is onto this
   space because one can extend an operator by zero outside the
   symmetric cube and expand in the full Weyl-tensor basis.
6. A symmetric shear matrix $B$ acts by the phase
   $\omega^{x^\top Bx/2}$, and fixes the center label of both
   representative charges ($u=0$). Relative matrix coordinates
   have the character obtained by subtracting the phase of their
   input centered triple from that of their output triple. Invariance
   kills Gram cross terms between different characters. Exact
   enumeration gives sector sizes $88,89,122,130,221$ with
   multiplicities $40,12,60,12,1$, respectively, per charge.
   The selected monomials span each sector: projection selects
   the indicated matrix coordinates; their unnormalized coefficients
   lie in $\mathbb Z[\omega]$. A primitive fifth root modulo 101
   defines a ring map, and full rank after reduction certifies
   a nonzero minor over $\mathbb Q(\omega)$. The dimension counts
   and modular checks agree in all 250 sectors.
7. The shear character can be written as $\operatorname{tr}(BC)$.
   Coordinate changes $(u,v)\mapsto(Au,A^{-\top}v)$ act by
   congruence on $C$. Fixing the representative $q$ identifies
   PSD cones by congruence, and reality further identifies
   conjugate characters. The exact enumeration gives five cones
   at zero charge and ten at nonzero charge, all of order at
   most 221. The cone entry is obtained from
   $\langle e_T,M_q P_\chi e_U\rangle$ because the character
   projection is self-adjoint, idempotent and commutes with $M_q$.
   The exact entry formula and symmetry of $M_q$ prove
   Hermiticity across the whole cone, not just the sampled entries.

Reject any sign or feasibility conclusion from the numerical
trace screen, affine solve, eigenvalues or polish. The affine solve
does not impose PSD; the spectral/polish scripts use approximate affine
residuals and approximate eigenvalues in possibly singular cones.
A near-extension is neither an exact witness nor a separation. This
is **not** a dead end for degree six.

## Analytic — accept the scoped obstructions

- Accept Lemmas E and H as corrected in the [notebook](../notebook.md).
  The inverse Fourier blocks require trace normalization; rank one is
  forced at exact zero by the positive weights. The Weyl trace proof
  uses finite character orthogonality, not the replay script's
  numerical recognition via `nsimplify`. The two-copy Haar
  witness is a convex average of real feasible points. It blocks only
  relaxations that take the variance of the averaged characteristic
  squares. Reject the claim that any sound four-copy constraint must
  cut off the genuine four-copy Haar moment: all pure-state moments
  satisfy such convex constraints, hence their Haar average does too.
  Evaluation of the averaged degree-eight objective does not commute
  with squaring the averaged residuals.
- The bare symmetric four-copy failure and the classical six-MUB
  failure now have **exact** proofs, not just numerical replays. See
  [dead ends 10–11](../dead_ends.md#round-7): an explicit symmetric
  vector attains the exact lower eigenvalue $-4675/169$; an explicit
  positive flat Fourier distribution meets the classical constraints
  and all five row collision identities. Neither result excludes
  quantum PSD or PPT constraints.
- Reject the LM number as a lower bound on $V_*$, the inferred
  $P\ge0.0769726$, and claims of certified stationarity, strict local
  minimality or order-four symmetry. The tangent Hessian and
  near-zero gradient came from floating-point differentiation at a
  floating-point candidate. The lower observed residual supersedes
  the Round 6 numerical estimate as a search target only. Separately,
  Gaussian-integer rounding and exact recomputation certify only an
  **upper** bound $V_*<1/4000$, which caps what the single-line
  lower-bound formula can prove (dead end 12).

## Literature — scope checks, no new bound

- [Zhu](https://arxiv.org/abs/1003.3591) requires prime dimension
  (and excludes 3 in the uniqueness result), so does not apply.
  The cyclic dimension-25 projective Weyl group has a shift of
  order 25: every nontrivial shift $X^j$ for $0<j<25$ moves basis
  vectors and is not scalar. Every element of the projective
  $\mathbb F_5^4$ group has order dividing 5. Thus an identification
  of these two covariance groups is invalid.
- Reject “Godsil–Roy gives constructions only.” Their
  [§3, Lemma 3.1](https://arxiv.org/html/quant-ph/0511004v3#S3)
  explicitly restricts a Hoggar-type orbit built from tensor powers
  of the **qubit** Pauli matrices. Its sign/Hadamard argument uses
  order-two projective labels, not the order-five labels here.
  The cited difference-set and MUB constructions also do not give
  a two-ququint lower bound.
- The [Busoni et al.](https://arxiv.org/abs/2603.09155) abstract
  concerns conjectured minima over local unitaries of non-local magic.
  [Erew–Goldstein](https://arxiv.org/abs/2512.19657) restricts the general
  extremality statement to variations orthogonal to the stabilized
  subspace; it is not a global bound. Reject using it for arbitrary
  Alltop fiducials without checking their hypotheses. The
  [KRMM abstract](https://arxiv.org/abs/2607.07197) explicitly labels
  the two-ququint result numerical. None of these checks claims an
  exhaustive negative literature search or decides elementary-abelian
  SIC existence in dimension 25.
- The [full rational relative-matrix residual](../notebook.md#full-sic-face-as-a-rational-matrix-residual)
  avoids cyclotomic coefficients when testing that covariance problem.
  If its exact zero set on the unit sphere were excluded, continuity
  on the compact sphere would give a positive minimum; this would
  not by itself supply a numerical value for the gap.

## Replay records

From the research directory run `py -m analysis.team_conference_r7_rerun`
with `sdp`, `analytic`, or `lm`. The first two suites use one numerical
thread apiece. The `lm` suite uses four one-thread workers and should
run alone. All 14 cited scripts exited successfully (9 SDP and 5
analytic); the literature report cited no scripts. The polish replay
ended with a scaled minimum eigenvalue near $-1.642\cdot10^{-10}$,
and three of four LM workers reproduced the smaller residual. These
numbers remain diagnostics, not certificates. Each suite writes its
`analysis/team_conference_r7_rerun_*.out`;
the SDP candidate is regenerated and the submitted LM artifact is
preserved. The exact MUB positivity replay is
`py -m analysis.team_conference_r7_mub_exact`, with output alongside it.
For the exact local-variance upper witness run
`py -m analysis.team_conference_r7_local_witness`; its exact output
is saved alongside it.

## Round 8 directions

1. **SDP:** Remove the pin-implied nullspace over the exact coefficient
   field and reconstruct an affine point over $\mathbb Q(\sqrt5)$ from
   the polished candidate. Verify all 15 remaining PSD cones by exact
   factorization over $\mathbb Q(\omega)$ or interval margins. An
   exact witness fixes the fourth-moment objective at $1/13$ for
   this formulation, so add stronger constraints instead of tuning
   it. If there is an exact separating dual, unpin and certify a
   quantitative gap with an exact dual bound.
2. **Analytic:** Add a $2|2$ partial transpose to the local symmetric
   four-copy SDP, testing the exact zero face first. The
   [verified block decomposition](../notebook.md#exact-block-sizes-for-the-proposed-local-four-copy-ppt-test)
   gives maximal order 125 for the original moment and 295 for
   its partial transpose. The latter uses signed row charges and
   the conjugate action on the transposed factors.
   Seek an exactly verified dual bound on $V_*$, not a new multistart.
3. **Literature:** Check exponent-five covariance in primary SIC
   sources, starting with the group and fiducial hypotheses rather
   than catalog dimension labels. In parallel with that source check,
   use the rational $25$-by-$13$ product-column system to test
   a low-degree real Nullstellensatz certificate after fixing the
   global phase at a largest component (a Weyl shift moves it to
   the origin). Verify the coefficient identity exactly and use a
   quantitative version only if the resulting gap can be certified.
