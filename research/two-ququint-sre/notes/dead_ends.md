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
