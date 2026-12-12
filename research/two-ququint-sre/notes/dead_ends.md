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
