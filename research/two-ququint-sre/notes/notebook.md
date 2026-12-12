# Shared notebook (VERIFIED results only; maintained by the conference agent)
Current rigorously proven lower bound: L = 1/13 = 0.0769230769 (trivial; Cuffaro–Fuchs / Wang–Li). Target 49/625 = 0.0784.

## Standard facts (seeded by the coordinator; easy to re-derive)
- Write q(z) = |c(z)|^2 for z = (u,v) in F_5^4, with c as in the problem. Then q(0) = 1, sum_z q(z) = 25, and
  P = (1/25) sum_z q(z)^2 = (1/25)(1 + S) where S = sum_{z != 0} q(z)^2. Target: S >= 24/25. Cauchy–Schwarz gives
  S >= 24^2/624 = 12/13, which is the 1/13 bound.
- Equality cases: an Alltop/MUB fiducial has q = 1/25 on 600 points and q = 0 on a Lagrangian minus the origin, so
  S = 24/25. A WH(Z_5^2)-covariant SIC would have q = 1/26 on all 624 points.
- Self-duality: for pure states sum_z q(z) omega^{[z,w]} = 25 q(w). The uniform q = 1/26 satisfies this, so linear
  and quadratic constraints in q alone cannot beat 1/13 (see dead_ends.md).
- Lagrangian structure: there are 156 Lagrangians, and each nonzero z lies in exactly 6 of them. For each Lagrangian
  L, let p^L be the outcome distribution of psi in L's stabilizer basis (25 outcomes). Then q restricted to L equals
  |p^L-hat|^2 (the squared characteristic function of p^L on the dual group of L), and
  sum_{z in L} q(z) = 25 sum_j (p^L_j)^2. Numerically checked: sum_L sum_j (p^L_j)^2 = 12, the 2-design value.
  So S = (1/6) sum_L sum_{z in L, z != 0} |p^L-hat(z)|^4. The difficulty lies in the consistency of the 156
  distributions p^L, which must all come from one pure state.
- The full pure-state constraint in c is twisted convolution: rho^2 = rho is equivalent to
  sum_w c(w) c(z-w) tau^{[w,z]} = 25 c(z) (up to the phase convention in engine/core.py; verify before use).

## Round 6 — verified reductions and SDP cutoff

### A line-perpendicular local variance

Use $q(z)=|c(z)|^2$, $t=1/26$, and $V_\ell=\sum_{z\in\ell^\perp\setminus\{0\}}(q(z)-t)^2$.
Parseval gives $\sum_{z\ne0}q(z)=24$. Expanding the square gives
$\sum_{z\ne0}(q(z)-t)^2=S-12/13$.
Every line is isotropic for the alternating form. There are $624/4=156$ lines, and for any nonzero $z$,
$z^\perp$ has $5^3-1=124$ nonzero vectors, so exactly 31 lines lie in $z^\perp$. Thus
$\sum_\ell V_\ell=31(S-12/13)$.

All lines are symplectically equivalent: pair a nonzero generator with a vector of pairing 1,
then complete to a symplectic basis in the orthogonal complement of their span.
Use the rephased Weyls $W_{u,v}=\omega^{3u\cdot v}X^u Z^v$. They form an orthogonal matrix basis
and satisfy $W_zW_w=\omega^{3[z,w]}W_{z+w}$ and $W_z^\dagger=W_{-z}$ by direct multiplication.
Consequently $W_z\mapsto W_{Tz}$ for symplectic $T$ extends linearly to a trace-preserving
matrix $*$-automorphism. It maps a trace-one orthogonal projection to another such projection,
hence maps pure states to pure states and relabels their $q$ values.
For $\ell_0=\langle(0,0,1,0)\rangle$, $\ell_0^\perp=\{u_1=0\}$, let $V_*=\min_\psi V_{\ell_0}$.
The minimum exists by continuity on the unit sphere, and each $V_\ell$ is at least $V_*$.
Combining the count and $P=(1+S)/25$ gives
$$P\ \ge\ 1/13+(156/775)V_*.$$

Write the five rows of $\psi$ as $\sqrt{r_k}\phi_k$, where $r$ is a probability vector and $\phi_k$
is a unit ququint vector (arbitrary when $r_k=0$). The $u_1=0$ characteristic function depends only
on the blocks $\rho_k=r_k|\phi_k\rangle\langle\phi_k|$. The parameter count is at most
$4+5\cdot8=44$ real dimensions: each normalized row has 9 real dimensions before its
irrelevant phase is removed. For a second-ququint label $w$, define
$a_k(w)=\operatorname{tr}(\rho_k W_w)$ and $A_m(w)=\sum_k a_{k+m}(w)\overline{a_k(w)}$.
The Weyl rephasing is common across $k$ and does not affect $q$. Block diagonality gives
$q(0,u_2,v_1,v_2)=|\sum_k\omega^{v_1k}a_k(w)|^2=\sum_m\omega^{v_1m}A_m(w)$.
Subtract the constant target $t$ for $w\ne0$ and apply Fourier Parseval in $v_1$.
Since $A_{-m}(w)=\overline{A_m(w)}$ and $a_k(0)=r_k$, this proves the team's formula:
$$V_{\ell_0}=\sum_{j\ne0}(|\widehat r(j)|^2-t)^2+
\sum_{w\ne0}\big[5(A_0(w)-t)^2+10(|A_1(w)|^2+|A_2(w)|^2)\big].$$

### Equivalent three-matrix rational variance formula

On two ququint copies define a basis permutation $C|x,y\rangle=|(x+y)/2,(x-y)/2\rangle$
over $\mathbb F_5$. Write $s,d$ for the two new coordinates, and set
$B_m=\sum_k\operatorname{tr}_s[C(\rho_{k+m}\otimes \rho_k)C^\dagger]$. Let $J|d\rangle=|-d\rangle$.
Then, with the Frobenius norm,
$$
V_{\ell_0}=25\left(\|B_0-t(I+J)\|_F^2+2\|B_1-tI\|_F^2+2\|B_2-tI\|_F^2\right).
$$
Proof:
1. $W_{u,v}\otimes W_{-u,-v}$ shifts $d$ by $u$, keeps $s$ fixed, and has phase
   $\omega^{uv+2vd}$. Thus conjugation by $C$ gives $I\otimes W_{u,2v}$, and
   $A_m(u,v)=\operatorname{tr}(B_m W_{u,2v})$.
2. Include the origin in the variance with target 1 (it adds zero). The inverse Fourier transform
   of the target in $v_1$ is $A^*_0(0)=(1+4t)/5=6t$, $A^*_{m\ne0}(0)=(1-t)/5=5t$,
   and for $w\ne0$ it is $A^*_0(w)=t$, $A^*_{m\ne0}(w)=0$.
3. The single-ququint Weyls have Hilbert–Schmidt squared norm 5 and are mutually
   orthogonal by the same shift and character sum as in dimension 25.
   Also $\sum_w W_w=5J$: summing the modulation label on $|d\rangle$ enforces
   $d+3u=0$ and sends $d$ to $-d$. Therefore the prescribed Fourier targets are the
   Weyl coefficients of $B^*_0=t(I+J)$ and $B^*_{m\ne0}=tI$.
4. Parseval in $v_1$ followed by Weyl Parseval gives $25\sum_m\|B_m-B_m^*\|_F^2$.
   Swapping the input copies conjugates the relative factor by $J$ and gives
   $B_{-m}=JB_mJ$, yielding the stated formula.

All three residual matrices are rational polynomials in the real and imaginary parts of the
unscaled row amplitudes of $\psi$, since $C,J$ are permutations and $\rho_k$ is the outer product
of row $k$. At exact zero variance the $r$-profile needs only two circle parameters:
$\widehat r(0)=1$, $\widehat r(-j)=\overline{\widehat r(j)}$, and
$|\widehat r(1)|=|\widehat r(2)|=\sqrt t$. Inverse Fourier transform gives
$r_k\ge(1-4\sqrt t)/5>0$ by the triangle inequality. This does not prove that the three
matrix equations are infeasible.

Two exact checks on the scope of the obstruction:
- The weight and coherence terms alone can vanish. Choose $\widehat r(0)=1$ and
  $\widehat r(j)=\sqrt t$ for $j\ne0$; the inverse is real, positive by the preceding
  bound, and normalized. For the five distinct chirps used in dead end 7,
  at most one $a_k(w)$ is nonzero for each $w\ne0$, so $A_1(w)=A_2(w)=0$.
  Thus the obstruction must exploit the simultaneous diagonal and coherence targets.
- Exact zero is impossible when the five row states belong to one single-ququint
  Weyl orbit, $\phi_k=W_{d_k}\phi$. Indeed at zero the diagonal equation and
  $\sum r_k^2=3/13$ force $|e(w)|^2=1/6$ for the common state's characteristic
  function at $w\ne0$. Weyl conjugation then gives
  $A_1(w)/|e(w)|^2=\sum_k r_{k+1}r_k\omega^{[w,d_{k+1}-d_k]}$.
  Vanishing off the origin forces the weighted measure of the five differences to be
  constant on all 25 labels by Fourier inversion. It has positive total mass by
  $r_k>0$ but is supported on at most five labels, a contradiction. This does not
  exclude independent row states.

### Exact characteristic SDP at degree four

The two charge PSD blocks with the lifted twisted purity equation and all lifted $2\times2$
rank-one minors have optimum exactly $1/13$, not a positive improvement. See the formulation
in [the SDP report](teams/sdp/round6.md) and the [conference audit](teams/conference_6.md).
In the zero-charge block, the purity equation in the origin row and $M_0[0,0]=1$ give
$624 M_0[0,z]=24$ for all $z\ne0$ by symplectic invariance (counting both $z,-z$).
The corresponding principal minor gives $M_0[z,z]\ge (1/26)^2$, proving the SDP lower bound.
The matching witness is independently replayed by `py -m analysis.team_sdp_r6_exact`;
`analysis/team_conference_r6_rerun.out` records the exact equality and PSD checks over
$\mathbb Q(\sqrt5)$ with annihilators of degrees 2 and 12. This is a pseudomoment,
not an actual SIC fiducial; the result does not include the two supplementary amplitude cones.
