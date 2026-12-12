# Dead ends (do not repeat)
1. Linear/QP relaxations in q(z) = |c(z)|^2/25 (normalisation, symplectic-Fourier self-duality, per-Lagrangian
   collision s_L): the uniform q on z != 0 satisfies all of them and gives P = 1/13. No improvement possible.
2. Lagrangian frame bound P >= g(s_L): the average of s_L over the 156 Lagrangians is exactly 1/13 (2-design), so
   balanced states defeat it.
3. Level-4 symmetric relaxation: P = <psi^{x4}|T|psi^{x4}>, lambda_min(Pi_sym T Pi_sym) = -1 on Sym^4(C^25)
   (analysis/sym_level4.py). Useless without product-state (DPS/PPT) constraints.
4. P is NOT affine in the stabilizer 8th moment m4 = sum_S |<S|psi>|^8 (fit residual 0.019,
   analysis/stab_moments.py); for p = 5 = 1 mod 4 the Clifford t=4 commutant has extra elements. m2 = 12 constant.
5. Disproof by local search (round 0 and evolve rounds): every method reaches 49/625 and none goes below.

## Round 6

6. **Degree-four characteristic Gram SDP, even with lifted rank-one minors.**
   An exact flat-face pseudomoment satisfies both charge cones, twisted purity, and all lifted
   $2\times2$ minors at $1/13$. Hence this formulation cannot improve the bound; do not chase its
   positive floating-point solver gaps. See `analysis/team_sdp_r6_exact.py` and the
   `sdp_exact` section of `analysis/team_conference_r6_rerun.out`. The numerical supplementary
   amplitude-cone test is not part of this exclusion.
7. **Uncentered local fourth-moment averaging on $\ell^\perp$.**
   In the five rows of the line-perp reduction, take equal weights $r_k=1/5$ and five second-ququint
   states $\phi_k(x)=\omega^{k x^2}/\sqrt5$ for $k\in\mathbb F_5$.
   Direct substitution gives characteristic $e_k(u,v)=\omega^{-ku^2}$ if $v=2ku$ and zero
   otherwise, by summing $\omega^{(v-2ku)x}$. For each $u\ne0$ and $v$ exactly one row
   contributes, so all five $v_1$ values have $q=1/25$. For $u=0,v\ne0$ all rows give zero,
   and for $u=v=0$ uniform $r$ leaves only the origin. Thus the nonorigin local fourth sum
   is exactly $4\cdot5\cdot5/625=4/25<124/676$. Averaging minima of these uncentered
   sums cannot improve $1/13$; this does not exclude the centered variance.
8. **Scalar Wigner third-moment Hankel and mana/Hölder bounds, as tested.**
   Write $f(a,b)=\sum_y\overline{\psi(a-y)}\psi(a+y)\omega^{-2b\cdot y}$.
   It is real by $y\mapsto-y$. Character orthogonality gives $\sum f=25$
   and $\sum f^2=25\sum_{a,y}|\psi(a-y)\psi(a+y)|^2=25$ (the two positions form a bijection).
   For the fourth moment, summing over $b$ sets $\sum_i y_i=0$. Set $x_i=a+y_i$, so
   $a=\sum_i x_i/4$ and the conjugate positions are $2a-x_i$.
   In $\sum_{u,v}|c(u,v)|^4$, summing over $v$ enforces $p_1+p_2=p_3+p_4$ for the
   two $c$ and two $\bar c$ input positions. The unconjugated positions are
   $x=(p_1,p_2,p_3+u,p_4+u)$; these determine $u=(x_3+x_4-x_1-x_2)/2$
   and all $p_i$. The conjugate positions are $(x_1+u,x_2+u,x_3-u,x_4-u)$, which are
   $(2a-x_i)_i$ permuted by $(12)(34)$. Both expansions therefore agree, giving $\sum f^4=25P$.
   The Gram matrix of $1,f,f^2$ has leading block $\left(\begin{smallmatrix}625&25\\25&25\end{smallmatrix}\right)$
   and final off-diagonal vector $(25,\sum f^3)$, so its Schur complement yields
   $P\ge[1+(\sum f^3-1)^2/24]/25$. Hölder gives
   $25=\sum |f|^2\le(\sum|f|)^{2/3}(\sum f^4)^{1/3}$.
   Neither bound uniformly improves $1/13$: for the explicit cubic Alltop state
   $\psi(x)=\omega^{\operatorname{Tr}_{25/5}(x^3)}/5$, the phase in $f(a,b)$ has cubic part
   $\operatorname{Tr}_{25/5}(2y^3)$ and linear part
   $\operatorname{Tr}_{25/5}(6a^2y)-2b\cdot y$. At each $a$, varying $b$ runs through
   all linear forms. In coordinates $y=y_1+y_2\sqrt2$, the cubic part is
   $4(y_1^3+6y_1y_2^2)$ modulo 5. Thus `analysis/team_conference_r6_wigner_exact.py`
   counts the 25 unnormalized Fourier sums $S_b$ over $\mathbb Q(\sqrt5)$:
   $\sum f^3=25\sum_b(S_b/25)^3$ and $\sum|f|=25\sum_b|S_b/25|$.
   Its accompanying `analysis/team_conference_r6_wigner_exact.out`
   verifies $\sum f^3=4$ and $2\sum|f|=140+30\sqrt5$. The respective lower bounds at
   this state are $11/200$ and $625/(70+15\sqrt5)^2$, both strictly below $1/13$.

## Round 7

9. **Branching on the weights with convex two-copy plug-in bounds.**
   The product-Haar witness in the [notebook](notebook.md#flat-row-fourier-matrices-and-the-haar-obstruction)
   exists for every weight on the two-circle torus. Any box meeting the
   torus returns zero if the inner objective squares the residuals of
   averaged second-order block moments. Subdivision alone cannot remove
   the witness. This does not exclude higher moments or nonconvex inner bounds.
10. **Bare symmetric four-copy local relaxation (no PPT).** Its exact
    minimum eigenvalue is $-4675/169$. For the proof use unphased Weyls
    $O_z$ and include $z=0$ in the operators
    $S_4=\sum_{u_1=0} O_z^{\otimes2}\otimes(O_z^\dagger)^{\otimes2}$
    and $S_2=\sum_{u_1=0} O_z\otimes O_z^\dagger\otimes I\otimes I$.
    Write $\alpha_i,x_i$ for the first and second coordinates of four
    inputs. Summing $v_1$ in $S_4$ enforces
    $\alpha_1+\alpha_2=\alpha_3+\alpha_4$, and summing $v_2$ gives the
    unique shift $u_2=(x_3+x_4-x_1-x_2)/2$. This sends
    $x$ to $(x_1+u_2,x_2+u_2,x_3-u_2,x_4-u_2)$ and yields coefficient 25.
    The map is involutive (the second application reverses $u_2$) and
    leaves the first coordinates fixed, so $S_4\succeq-25I$.
    In $S_2$ the same sums enforce $\alpha_1=\alpha_2$ and
    $u_2=x_2-x_1$; the resulting swap of copies 1 and 2 has
    coefficient 25, so $S_2\preceq25I$. The homogenized variance
    operator is $S_4-2t S_2+(124t^2+2t-1)I$ after removing the identity
    label. These inequalities bound its symmetric compression below by
    $-25-48t+124t^2-1=-4675/169$. Equality: take all first coordinates
    zero and the difference of the normalized symmetric orbit vectors
    for second-coordinate multisets $(0,0,0,1)$ and $(3,3,3,2)$.
    The shift map sends every ordering of the first multiset to a
    distinct ordering of the second (the single 1 becomes 2 and
    every 0 becomes 3); involution gives the reverse. The difference
    has $S_4$ eigenvalue $-25$ and $S_2$ eigenvalue $25$.
11. **Classical six-MUB statistics with the pure-row collision identity
    but without quantum compatibility.** An exact zero is feasible.
    Use $s=\sqrt{t}$, $a=(1-s)/5$, $b=(1+4s)/5$, and weights $r_0=b$,
    $r_{k\ne0}=a$. For $c=1-25a^2/(12s^2)$, set
    $z=c+i\sqrt{1-c^2}$, $h_0=s(z+4)/5$ and $h_{k\ne0}=s(z-1)/5$.
    Use the same joint distribution in all six bases:
    $$p(k,x)=\big[r_k+2\operatorname{Re}(-i h_k\omega^{-x}
                                      -h_k\omega^{-2x})\big]/5.$$
    Positivity (and $-1<c<1$) is checked by rational outward bounds
    in `analysis/team_conference_r7_mub_exact.py` and its `.out`;
    the smallest lower bound is $72/100000>0$.
    For the interval calculation, $\omega+\omega^{-1}$ satisfies
    $u^2+u-1=0$ by the fifth-root sum and is positive; thus
    $\operatorname{Re}\omega=(\sqrt5-1)/4$ and
    $\operatorname{Im}\omega=+\sqrt{1-(\operatorname{Re}\omega)^2}$.
    The Fourier coefficients in $x$ are $r_k,-i h_k,-h_k$ and the
    two conjugates. The $k$-transform of $r$ is 1 at zero and
    $b-a=s$ elsewhere. That of $h$ is $sz$ at zero and $s$ elsewhere,
    so each joint distribution is flat off the Fourier origin.
    The $x$-marginal sum at row $k$ is $r_k$. By construction
    $|h_{k\ne0}|^2=s^2(2-2c)/25=a^2/6$.
    Parseval in $k$ gives $\sum_k|h_k|^2=s^2$; as
    $\sum_k r_k^2=(1+4t)/5=6s^2$, it follows that $|h_0|^2=b^2/6$.
    Finally Parseval in $x$ gives $\sum_x p(k,x)^2=(r_k^2+4|h_k|^2)/5
    =r_k^2/3$, so the six collisions sum to $2r_k^2$ as required.
    The construction does not give five quantum row states.
12. **Reaching the full target by the single-line minimum alone.**
    `analysis/team_conference_r7_local_witness.py` gives explicit
    Gaussian integers $z$ and takes $\psi=z/\sqrt N$ for
    $N=\sum_x |z_x|^2$. For each $m=0,1,2$ the numerator of
    $B_m(d,e)$ over denominator $N^2$ is the sum over $k,s$
    of $z_{k+m,s+d}z_{k,s-d}\overline{z_{k+m,s+e}z_{k,s-e}}$,
    by expanding the relative-coordinate partial trace. The check
    scales each residual by $26N^2$ to use only integers, then
    applies the Round 6 Frobenius formula. The saved output certifies
    $V_* \le V(\psi)<1/4000$. Thus the specific bound
    $1/13+(156/775)V_*$ is strictly below
    $775507/10075000<49/625$ even if $V_*$ is solved exactly.
    A positive certificate for this method can still improve $1/13$;
    this cutoff does not apply to bounds combining several lines
    before taking a minimum.

## Round 8

13. **Local symmetric four-copy relaxation with 2|2 PPT, as tested.**
     The objective is a sum of squares of $(2,2)$ residuals, and its
     exact optimum is zero. The frozen rational witness is normalized
     and has zero objective; an independent integer and fraction-free
     check covers all block orbits, including the four PPT kernels.
     See `analysis/team_conference_r8_local_exact.py` and its `.out`,
     and the [proof of the lift](teams/conference_8.md#analytic--exact-optimum-zero-for-local-dps4--22-ppt).
     This does not exclude higher-degree localizers, other cuts, or
     several lines combined before minimization.
14. **Rational-only affine rounding on the pinned characteristic
     SDP.** The rational-only equations already contradict each
     other at degree four (ranks 29 and 30), so purely rational
     moments cannot repair the degree-six candidate. The particular
     dyadic coefficient rounding over $\mathbb Q(\sqrt5)$ tested
     in Round 8 has positive definite compressed matrices but fails
     122,163 affine rows and is not a witness. See the
     [SDP audit](teams/conference_8.md#sdp--exact-compression-not-a-certificate).
     The full real relaxation and exact $\mathbb Q(\sqrt5)$
     reconstruction are **not** ruled out.
15. **Linearizing only the quartic Gram equations on the tested
     fixed-point-free order-three permutation slice.** With quartic
     normalization, the linearized equations have rank 57 and are
     consistent in every eigenmode. Exact row substitution is
     recorded in `analysis/team_conference_r8_replay_structural.out`.
     This is a cutoff for scalar linear combinations of those rows,
     not for nonlinear amplitude constraints or higher-degree
     multiples; it is not an existence result.
16. **Using a cyclic dimension-25 SIC as an elementary-abelian SIC.**
     The cyclic covariance group is Sylow in the full projective
     unitary symmetry group of any such cyclic SIC. A group of order
     625 and exponent 5 cannot be conjugate there to the cyclic
     group of exponent 25. See the
     [Sylow proof](teams/algebraic/round8.md#1-audit-of-cyclic-sics-without-assuming-the-full-group-is-clifford).
     This does not rule out other SICs.
17. **Adding raw amplitude rank-one minors as localizing equations.**
     In the amplitude moment model the entries are already
     $\rho_{ij}=\psi_i\bar\psi_j$, and
     $\rho_{ij}\rho_{kl}-\rho_{il}\rho_{kj}$ is identically zero:
     the two terms have the same commuting amplitude factors.
     Every polynomial multiple and modulus square of such a minor is
     also zero. This does not exclude rank constraints on lifted
     matrices with additional independent entries.

## Round 9

18. **Full product-column Macaulay identities at total degrees six and
    eight.** Exact coefficient duals annihilate the unrestricted
    residual span with the allowed multipliers and are nonzero on
    $N^3$ and $N^4$, respectively. The sextic identity is also excluded
    on the tested order-three trivial and nontrivial eigenmodes.
    Do not repeat those degrees with the same generators. This
    is not a cutoff for higher-degree identities or positivity
    certificates. See [the proof audit](teams/conference_9.md#algebraic--accept-the-bounded-degree-obstructions-and-reduction).
19. **Separate the SIC face using the unchanged degree-six
    characteristic Gram SDP.** An exact normalized pseudomoment
    satisfies every pinned affine constraint and is positive
    definite on the 15 quotient blocks. Its objective is $1/13$.
    The same point is feasible with the pins removed, so no
    separating dual or stronger bound can follow from the unchanged
    formulation. This completes the test left open in Round 8.
    See [the exact witness audit](teams/conference_9.md#sdp--accept-the-exact-feasibility-cutoff).
    The same affine point excludes **all** norm-power identities
    $N^j$ with $j\le 6$ in the full Gram-residual ideal and in the
    local ideal. In particular do not screen $N^5$ or $N^6$ again:
    the [amplitude functional proof](teams/conference_9.md#the-sdp-witness-also-excludes-macaulay-identities-through-total-degree-twelve)
    covers both, without using positivity.
20. **Single-$N$ colon through bidegree $(5,5)$ on the invariant
    local face.** Exact rational elimination gives
    $\pi((I_{5,5}:N)_{4,4})=\pi(I_{4,4})$, so this condition
    and lower single-colon products of the indicated degree
    give no new constraint. It also excludes the degree-ten
    identity $N^5\in I_{5,5}$ in the local ideal. This does not
    decide the full double colon $(I_{6,6}:N^2)_{4,4}$, the
    unrestricted Gram ideal, or full lifted positivity.
    See [the rational rank check](teams/conference_9.md#analytic--accept-the-linear-reduction-not-infeasibility).

## Round 10

21. **Standard spherical amplitude SOS through total degree twelve.**
    The exact global pinned point is PSD on all four degree-six
    amplitude Gram splits, not just the balanced characteristic
    Gram cone. It evaluates purity to $1/13$, ruling out stronger
    bounds from any degree-twelve SOS of squared factors on the unit
    sphere. Do not retry those same cuts or interpret the near-zero
    numerical $(4,2)$ eigenvalue as infeasibility. See
    [the proof audit](teams/conference_10.md#sdp--accept-the-degree-twelve-spherical-sos-cutoff).
22. **Invariant local double colon and ordinary full single-line
    six-copy positivity.** The exact double colon adds no linear
    restriction to the four-copy zero face. In addition, a locally
    twirled restriction of the global witness has zero variance and
    passes full $3|3$ and the other six-copy Gram cones. So testing
    for a lift of *some* point of that face cannot give a positive
    local gap at this level. No claim about lifting the specific
    Round 8 witness is needed. See
    [the local-lift proof](teams/conference_10.md#analytic--accept-the-exact-double-colon-also-a-full-local-lift-exists).
23. **Degree-fourteen coefficient separation supported only on
    defect-at-most-four rows.** Exact equal ranks of the coefficient
    and augmented matrices rule out this support, even over the
    rationals. Exact one- and two-term substitutions plus the matched
    rows are also consistent, so those substitutions are useful
    preprocessing but not a separation test on their own. Retain
    the other off-diagonal equations; neither full membership nor
    full nonmembership has been shown. See
    [the slice audit](teams/conference_10.md#algebraic--accept-the-finite-reduction-and-low-defect-cutoff).
