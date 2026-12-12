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

## Round 7 — exact pinned SDP and local obstructions

### Degree-six characteristic SDP on the SIC face

The pinned relaxation reduces exactly to 15 Hermitian cones of order at most 221.
In charge $q=0$ the orders are $88,89,122,130,221$; for a nonzero charge
representative they are $88$ twice, $89$ twice, $122$ three times,
$130$ twice, and $221$ once. There are 17,363 nonconstant moment variables
after the opposite-pair substitutions and before the affine equations.
The reduction is of the **necessary** SDP, not an equivalence to existence
of a physical fiducial. Neither feasibility nor infeasibility is certified.
See the [conference proof audit](teams/conference_7.md#sdp--exact-reduction-no-certificate)
and the exact SDP computations replayed there.

### Flat row Fourier matrices and the Haar obstruction

Let $t=1/26$, and set $X_j=\sum_k\omega^{jk}\rho_k$ for the local blocks
in Round 6. With the unphased second-factor Weyl $O_w=X^{u_2}Z^{v_2}$,
the corresponding local characteristic is exactly $\operatorname{tr}(X_j O_w)$.
This follows by writing the trace on each row, where the first-ququint
modulation contributes $\omega^{jk}$. Thus exact zero variance is equivalent
to $|\operatorname{tr}(X_j O_w)|^2=t$ for all $(j,w)\ne(0,0)$, with
$\operatorname{tr}X_0=1$ and inverse-Fourier blocks
$\rho_k=5^{-1}\sum_j\omega^{-jk}X_j$ PSD of rank one. The weights are strictly
positive by the two-circle argument in Round 6, so rank one (not merely rank
at most one) is necessary. Conversely these inverse blocks factor as weighted
pure rows and assemble a unit $\psi$ giving the prescribed characteristics.
Weyl Parseval gives $\|X_j\|_F^2=5t$ for $j\ne0$ and
$\|X_0\|_F^2=(1+24t)/5=5/13$. Fourier-transforming
$\rho_k^2=\operatorname{tr}(\rho_k)\rho_k$ and multiplying by $5$ gives
$\sum_{b+c=j}X_b X_c=\sum_{b+c=j}\operatorname{tr}(X_b)X_c$.
The $j=0$ trace is the consistent identity
$5/13+4\cdot5t=1+4t=5\sum_k r_k^2$; this is not a contradiction.

For Haar unit vectors $\varphi$ in dimension $d$,
$\mathbb E[(\varphi\varphi^\dagger)^{\otimes2}]=(I+F)/(d(d+1))$.
Indeed coordinate-phase invariance kills entries unless the two
coordinate multisets agree. Permutation invariance leaves one diagonal
fourth moment $\alpha$ and one distinct-index moment $\beta$.
Replacing one coordinate by the normalized sum of two coordinates yields
$\alpha=(2\alpha+4\beta)/4$; expanding the square of the unit norm gives
$d\alpha+d(d-1)\beta=1$. These determine the displayed matrix.
A nonidentity Weyl has zero trace (no fixed points if it shifts, and
otherwise a nontrivial character sum), and its squared
Hilbert–Schmidt norm is $d$. Hence the two-copy Haar average gives
$\mathbb E|\langle\varphi|O_z|\varphi\rangle|^2=1/(d+1)$ at every
nonidentity Weyl.

In dimension 25 this is precisely the flat local target. More strongly,
fix any weight profile on the two-circle torus and take independent
dimension-5 Haar unit vectors in the five rows. Phase and permutation
invariance and unit trace give a one-copy mean of $I/5$. Thus for
nonzero $w$ the one-row characteristic has mean zero and squared
absolute mean $1/6$.
Independence makes all cross-row terms vanish, so the squared local
characteristic averaged at every $(j,w)$ with $w\ne0$ is
$\sum_k r_k^2/6=(1+4t)/30=t$. For $w=0$ the weight Fourier
magnitudes already equal the target, with value 1 at the origin.
These are averages of actual two-copy points, so they belong to any
convex feasible set containing those points. If the relaxation
evaluates the squared residuals of the **averaged** characteristics,
it has value zero at this moment, including at every fixed weight
on the torus. This is not an obstruction to averaging the squared
residuals themselves or to nonconvex use of the two-copy variables.

### Full SIC face as a rational matrix residual

On two copies of the 25-dimensional space use
$C|x,y\rangle=|(x+y)/2,(x-y)/2\rangle$, with coordinates $s,d\in\mathbb F_5^2$.
For $\xi=C(\psi\otimes\psi)$ put $B=\operatorname{tr}_s|\xi\rangle\langle\xi|$
and $J|d\rangle=|-d\rangle$. The shift and phase of
$C(W_{u,v}\otimes W_{-u,-v})C^\dagger$ are $d\mapsto d+u$ and
$\omega^{u\cdot v+2v\cdot d}$, so it equals $I\otimes W_{u,2v}$.
Thus $q(u,v)=\operatorname{tr}(B W_{u,2v})$. Summing over $v$ in
$\sum_{u,v}W_{u,v}$ enforces $d+3u=0$ and sends $d$ to $-d$; the
sum is $25J$. Weyl orthogonality then shows that the coefficients of
$t(I+J)$ are 1 at the identity and $t$ elsewhere. Applying Weyl
Parseval to $B-t(I+J)$ and using the Round 6 global variance identity gives
$$P-1/13=\|B-t(I+J)\|_F^2.$$
The copy swap becomes $J$, so $\xi$ uses only the 13-dimensional even
relative space. There $B$ must be $I_{13}/13$ for a SIC. Equivalently,
the $25$-by-$13$ array with columns $\psi(s)^2$ and
$\sqrt{2}\,\psi(s+d)\psi(s-d)$ for the 12 nonzero pairs $\{d,-d\}$
must have Gram matrix $I_{13}/13$ (the Gram is the transpose of $B$
in these coordinates). Equivalently remove the $\sqrt2$ factors
and use target Gram diagonal $(1/13,1/26,\ldots,1/26)$.
The resulting equations have rational coefficients in the real and
imaginary amplitudes. No
infeasibility follows just from the isometry condition without enforcing
the displayed product structure.

### Exact block sizes for the proposed local four-copy PPT test

Let $Y$ be a positive trace-one moment on $\operatorname{Sym}^4(\mathbb C^{25})$
with $Y^\Gamma\succeq0$, where $\Gamma$ transposes the last two factors.
Pure-copy projectors satisfy both PSD requirements, as transposition
on those factors replaces their vector by its conjugate. The local
objective operator in dead end 10 is invariant under simultaneous row
phases and second-ququint Weyls: row phases commute with every local
$O_z$, and Weyl conjugation multiplies $O_z$ by a phase canceled in
each term. Twirling preserves feasibility and the objective: a twirl
conjugation $U^{\otimes4}$ becomes $U^{\otimes2}\otimes\overline U^{\otimes2}$
on $Y^\Gamma$.

- On $Y$, a row multiplicity $m$ with $\sum m_i=4$ has dimension
  $D_m=\prod_i\binom{m_i+4}{4}$ by counting symmetric monomials
  in each row's five amplitudes. On such a sector the collective
  second-ququint shift and modulation obey $ZX=\omega^4 XZ$ and
  $X^5=Z^5=I$. Shifting the $Z$ eigenspaces with $X$ cycles all five
  eigenspaces; choosing one basis and its four translates identifies
  the action with a five-dimensional Weyl factor times a multiplicity
  space. A commuting matrix has the same block on every eigenspace
  and no entries between different eigenspaces. Thus the PSD
  orders are $D_m/5$. The multiplicity patterns $4,31,22,211,1111$
  yield orders $14,35,45,75,125$ with counts $5,20,10,30,5$.
- The partial-transpose support is contained in
  $\operatorname{Sym}^2(\mathbb C^{25})\otimes\operatorname{Sym}^2(\mathbb C^{25})$:
  the projector onto this larger space factors across the cut and
  is real in the computational basis, so it still bounds the support
  after partial transpose. Row characters are differences
  $\delta=a-b$ of two multiplicity vectors of weight two. Each factor
  is a five-dimensional Weyl module (the same cycle argument with
  $\omega^2$) times a space of dimension $D_a/5=3$ for a double row
  or 5 for two different rows. On the Weyl module tensored with its
  conjugate, the action is conjugation on its matrix space. The Weyl
  operators are a joint eigenbasis giving each character once. Therefore for
  each $\delta$ each Weyl character has order
  $\sum_{a-b=\delta}(D_a/5)(D_b/5)$. For $\delta=0$ the order is
  $5\cdot3^2+10\cdot5^2=295$. For $\delta=e_i-e_j$ the shared unit
  can be in row $i$, row $j$, or any of three other rows, giving
  $2\cdot3\cdot5+3\cdot5^2=105$. Otherwise the positive weight of
  $\delta$ is two and the two supports are disjoint, giving order
  9 (two double rows), 15 (one double row), or 25 (two split rows).
  Their respective counts are $5\cdot4=20$,
  $2\cdot5\binom42=60$, and $\binom52\binom32=30$.
  These are exact block sizes, not a solution of the PPT test.

  An integer-amplitude witness, normalized by the square root of its
  integer squared norm, proves $V_*<1/4000$ by the Round 6 three-matrix
  formula. The exact fraction and cross-multiplication check are in
  `analysis/team_conference_r7_local_witness.py` and its `.out`. This is
  an **upper** bound on $V_*$, not a lower bound on $P$; see dead end 12
  for the resulting limit on the line-averaging method.

The exact cutoff for a bare symmetric four-copy bound and the explicit
zero of the classical six-MUB relaxation are proved in
[dead ends 10–11](dead_ends.md#round-7).

## Round 8 — exact quotient and scoped cutoffs

### Pinned degree-six characteristic Gram SDP

The opposite-pair pins remove exactly 168 directions from each
Round 7 charge space. The compressed two-copy pin $26U_z-I$
is traceless on the 13-dimensional even relative space (for
$z\ne0$, its Weyl part has compressed trace $1/2$). Tensoring
with the third, fixed Weyl and projecting onto symmetric triples
bounds the dimension of the pin span by $13^2-1$. The shear-sector
modular ranks sum to 168, attaining that bound; selected
complementary monomials extend the modular bases. The exact
reduced orders are
`[209,128,88,120,88]` at charge zero and
`[209,128,88,120,128,120,88,88,88,120]` at nonzero charge.

The swap equations are equivalently $D(u,r)=D(r,u)$ for the
partial Fourier transform $D(u,r)=\sum_v\omega^{v\cdot r}F(u,v)$
of the even opposite-pair moment at fixed spectators. This is
left parity invariance of the relative Weyl expansion. There are
1,654 spectator orbits and 122,704 distinct normalized nonzero
rows of width at most 50 (4,431,209 nonzero entries); these counts
are not ranks. The similitude/Galois reduction for a **strict**
witness has 9,638 rational coefficients including normalization.
It gives 177,549 distinct rational rows of width at most 90.
The rounding tested in Round 8 gives positive definite matrices
but fails the affine equations, so feasibility and separation
both remain open. See the
[proof and exact replay](teams/conference_8.md#sdp--exact-compression-not-a-certificate).

### Local symmetric four-copy + 2|2 PPT cutoff

This relaxation of $V_{\ell_0}$ has optimum **exactly zero**.
The lower bound is $\sum_z L(R_z^2)\ge0$ from 2|2 PPT, where
$R_z=q(z)-N^2/26$ and $N=\sum_x|\psi_x|^2$. An independently
checked rational functional has normalization one, objective
zero, and all PSD blocks. The diagonal characters and affine
coordinate symmetries reduce the full matrices to 18 four-copy
and 23 PPT representative blocks with 55 real moment variables.
The zero-objective kernel equations have rank 14, yielding 41
homogeneous dimensions before normalization. All four-copy
blocks are full rank at the witness; the nontrivial PPT kernels
have dimensions 12, 2, 2 and 1. The actual Haar four-copy
functional is strictly feasible and has exact mean variance
$775/4563>0$. See the
[proof and independent checker](teams/conference_8.md#analytic--exact-optimum-zero-for-local-dps4--22-ppt).
This does not address higher-degree localizing constraints or
coupled lines.

### Symmetry exclusions for possible SICs

- In dimension 25, no cyclic Weyl SIC can also have elementary-
  abelian Weyl covariance, even after unitary conjugacy. The
  cyclic group is Sylow in the full projective unitary symmetry
  group of its SIC, and its exponent 25 rules out conjugacy to
  the elementary-abelian group of exponent 5.
- Any dimension-25 SIC has no nontrivial even-order projective
  **unitary** symmetry. This makes no claim about antiunitaries.
- For a two-ququint state fixed projectively by an order-three
  unitary Clifford with a nonzero symplectic fixed plane, the
  unmoved marginal has rank at most two. The 24 nonidentity
  Weyls on that plane give a verified restricted bound
  $P\ge 1/13+3/5408$, excluding elementary-abelian SICs in
  that class. An arbitrary fiducial need not have this symmetry.

See [the algebraic proofs](teams/algebraic/round8.md)
and the [scope audit](teams/conference_8.md#algebraic--scoped-exclusions-and-a-negative-linear-screen).

## Round 9 — exact cutoffs and certificate reductions

### Pinned degree-six characteristic Gram SDP is feasible

The repaired $\mathbb Q(\sqrt5)$ pseudomoment passes all
1,953,433 indexed original affine rows exactly and all 15
quotient PSD blocks have certified strictly positive margins.
Its pins give purity $1/13$. This cutoff applies to the same
constraints with the pins removed, not to stronger positivity
tests or physical existence. The 177,549-row Galois-split
rational system has homogeneous rank 9,586: a modular minor
gives the lower bound and 52 exactly checked independent kernel
vectors give the upper bound. Normalization leaves 51 affine
parameters in this system. See the
[certificate audit and replays](teams/conference_9.md#sdp--accept-the-exact-feasibility-cutoff).

The exact affine witness also gives an obstruction to pure ideal
certificates. The lifted pair-swap equations annihilate each
rank-one minor times any degree-four product of matrix entries.
These generate the degree-six kernel of substituting $\rho_{ij}=\psi_i\phi_j$
in that degree, by transposing column labels in any two monomials
with the same row and column multisets. Thus the witness defines a
functional on all $(6,6)$ amplitude forms. The pins make it zero
on the full Gram-residual ideal in that bidegree (and hence the
local ideal), but $N^6$ evaluates to 1. Multiplication by powers
of $N$ shows that neither ideal contains $N^j$ for $j\le 6$.
See the [proof](teams/conference_9.md#the-sdp-witness-also-excludes-macaulay-identities-through-total-degree-twelve).

### Local six-copy small-block reduction

For the rational local Gram-residual ideal $I$, full $3|3$ moment
positivity at local variance zero implies $L_6\perp I_{6,6}$:
the squared norms of $R_i\psi_a\bar\psi_b$ sum to $N^2R_i^2$
for each $i$, so their positive Gram rows vanish. With this linear
annihilation imposed, the small block using these rows and
$N$ times $(2,2)$ monomials is $\operatorname{diag}(0,M_{22})$.
The remaining linear compatibility with the four-copy contraction
is exactly $L_4\perp(I_{6,6}:N^2)_{4,4}$ by consistency on
$I_{6,6}\cap N^2 R_{4,4}$, where $R_{4,4}$ denotes the full
polynomial space of bidegree $(4,4)$. This does not test full
$3|3$ positivity or resolve the double colon. See the
[proof and scope](teams/conference_9.md#analytic--accept-the-linear-reduction-not-infeasibility).

For the invariant projection $\pi$ of the same local model, an
independent rational calculation gives
$\pi((I_{5,5}:N)_{4,4})=\pi(I_{4,4})$: the rank of the projected
ideal columns in bidegree $(5,5)$ is 115, adjoining $N$ times
the 67 invariant $(4,4)$ coordinates gives rank 167, and the
projected $(4,4)$ ideal already has rank 15. All sub-colon products with
$N(\nu m)\in I_{5,5}$ are therefore redundant on the invariant
four-copy zero face. In particular $N^5\notin I_{5,5}$ in this
**local** ideal, since $N$ and $N^4$ are invariant and the
four-copy witness annihilates $I_{4,4}$ but has $L_4(N^4)=1$.
See `analysis/team_conference_r9_colon_exact.py` and
`analysis/team_conference_r9_replay_colon-exact.out`. This does
not by itself decide the unrestricted degree-ten test.

### Full product-column Macaulay spans

For the full rational Gram residuals, exact coefficient duals
exclude $N^3$ and $N^4$ from the unrestricted total-degree-six
and total-degree-eight Macaulay spans. The sextic identity is
also excluded on both tested order-three eigenmodes (the second
nontrivial eigenvalue is conjugate). Weyl and
$\mathrm{GL}(2,5)$ averaging reduce the unrestricted degree-ten
$N^5$ membership test to 5,426 orbit sums, possibly dependent.
That particular matrix was not tested; nonmembership follows
instead from the SDP witness above. See the
[proof and exact replay](teams/conference_9.md#algebraic--accept-the-bounded-degree-obstructions-and-reduction).
None of these cutoffs shows that a physical SIC exists.

## Round 10 — degree-twelve SOS cutoff and degree-fourteen reduction

### All degree-six amplitude Gram cones pass at the pinned point

The exact Round 9 functional on $(6,6)$ forms is PSD on the
$(6,0),(5,1),(4,2)$ Gram cones as well as the balanced
$(3,3)$ cone. The independent checks are of five full blocks,
20 sign blocks, and 20 sign-complement blocks, respectively.
In $(4,2)$ the excluded directions are actual Fourier-pin
kernel vectors; the complements are certified by exact integer
bounds. Averaging a degree-twelve spherical SOS over global
phase and homogenizing its factors reduces it to these four
cones and their conjugates. Since the functional gives
$F(N^2P_{\rm raw})=1/13$ and $F(N^6)=1$, such an SOS cannot
prove $L>1/13$. See the [certificate and proof audit](teams/conference_10.md#sdp--accept-the-degree-twelve-spherical-sos-cutoff).

### Exact invariant double colon and a full single-line six-copy cutoff

For the local Gram-residual ideal $I$, the invariant projection
satisfies $\pi((I_{6,6}:N^2)_{4,4})=\pi(I_{4,4})$. The projected
$(6,6)$ ideal has rank 1,912, proved by a modular minor and
378 independent exact integer relations; adjoining the 67
invariant $N^2R_{4,4}$ columns gives rank 1,964. The colon
therefore has dimension 15, equal to its known subspace
$\pi(I_{4,4})$. The six-copy linear kernel condition adds no
constraint to the invariant four-copy face.

Existence of a lift with full $3|3$ positivity follows separately:
restrict the global pinned functional to the local problem and
twirl by local symmetries. It kills the local ideal, has PSD
Gram matrices, and its four-copy contraction lies on the local zero
face. Thus the standard single-line six-copy relaxation has
optimum zero. This does not lift every point of the four-copy
face or decide feasibility for physical pure rows. See the
[rank and restriction proofs](teams/conference_10.md#analytic--accept-the-exact-double-colon-also-a-full-local-lift-exists).

### Exact unrestricted Macaulay reduction at degree fourteen

For the full Gram-residual ideal, $N^7$ membership is equivalent
to an integer orbit-coefficient system with 94,518 row slots and
33,496 candidate columns after the phase, affine and transpose
projections. Exact singleton and two-term substitutions leave
28,815 variables. Before transpose the full defect-at-most-four
slice has both coefficient and augmented rank 22,640: a modular
minor and 14 independent core row dependencies checked
against every column and the target give equality. Consequently
no coefficient functional supported only on these rows separates
the target. Full degree-fourteen membership is still open. See
the [reduction and exact elimination audit](teams/conference_10.md#algebraic--accept-the-finite-reduction-and-low-defect-cutoff).
