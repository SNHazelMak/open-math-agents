# Team analytic, round 8: symmetry-reduced DPS(4) + 2|2 PPT relaxation of $V_{\ell_0}$

**Result: rigorous dead end.** The relaxation has value **exactly 0**. An exact rational witness is
verified, so this relaxation cannot give $\delta_0>0$.

**Claimed bound: $L = 1/13$.** There is no improvement.

## Setup (conference 7, direction 2)

The local problem is $V_{\ell_0}$ on $\ell_0^\perp=\{u_1=0\}$, where $t=1/26$. Its homogenised degree-(4,4) objective is

$$V_h = F_4 - N^4 - 2tN^2(F_2-N^2) + 124t^2N^4 = \sum_{z\in\ell_0^\perp\setminus 0} R_z^2, \qquad R_z=|c(z)|^2-tN^2 .$$

Here $c(z)=\sum_x \overline{\psi(x+u)}\,\omega^{v\cdot x}\psi(x)$ for $z=(u,v)$, and each $R_z$ is a bidegree-(2,2) form. The relaxation works with a linear functional $L$ on monomials $\psi^I\bar\psi^J$ with $|I|=|J|=4$, subject to:

* $L(N^4)=1$;
* the symmetric 4-copy moment matrix $Y[I,J]=L(\psi^I\bar\psi^J)\succeq 0$;
* the 2|2 partially transposed matrix $M_{22}[(a,b),(a',b')]=L(\psi^{a+b'}\bar\psi^{b+a'})\succeq0$, with $|a|=|b|=2$.

A positive value $\delta_0$ would have given $P\ge 1/13+(156/775)\delta_0$.

## What was built (all scripts in `analysis/`, outputs saved next to them)

1. **`team_analytic_r8_build.py`** (output `.out`) reduces the problem by symmetry.
   * Twirling group: all symmetries fixing $\ell_0=\langle Z_1\rangle$ that leave $V$ invariant. These are:
     * the diagonal group: row phases $U(1)^5$, $\omega^{bx}$, $\omega^{cx^2}$ and CZ $\omega^{ckx}$;
     * the permutations $(k,x)\mapsto(ck+e,\,sx+bk+a)$, a group of order 2000;
     * complex conjugation.
   * Invariance of $V$ was checked numerically to $2.8\times10^{-16}$.
   * The 67625 raw moments reduce to **55 real canonical variables**.
   * The diagonal characters split $Y$ into 8200 blocks (at most 10×10) and $M_{22}$ into 16075 blocks (at most 325×325). These reduce to 18 + 23 = 41 orbit-representative blocks. The 70 row-phase charge sectors are refined by the qudit-2 characters.
   * Validation: for random states, the twirled $L(V)$ matches the directly computed $V$ to about $10^{-14}$.
   * **Haar check (done first, as instructed).** At the Haar 4-copy moment, $E_{\rm Haar}[V]=0.16984>0$. Every block is strictly positive definite there, so Slater's condition holds. This confirms the conference-7 correction: sound constraints cannot exclude the Haar moment, because it is a mixture of pure states. The relaxation can therefore only be positive if PPT rules out every $V=0$ pseudo-moment, not the Haar moment.
2. **`team_analytic_r8_solve.py`** (CVXOPT, rescaled by $SC=25\cdot26\cdot27\cdot28$; output `.out`). Floating-point results:
   * Without PPT, the value is $-27.6627218925\approx-4675/169$. This reproduces the known exact value in dead end 10 and validates the reduction.
   * With PPT, the primal value is $4\times10^{-14}$ and the dual diverges. This suggests the value is 0.
3. **`team_analytic_r8_zeroface.py`** (output `.out`, witness `team_analytic_r8_zeroface_witness.txt`) proves the value is exactly 0. The argument is given in the next section.

## Rigorous statement and proof

**Proposition.** $\min\{L(V_h)\ :\ L(N^4)=1,\ Y\succeq0,\ M_{22}\succeq0\}=0$.

*Proof.*

*Lower bound (≥ 0).* Since $V_h=\sum_z R_z^2$ and $R_z=\sum_{(a,b)}r_{z,(a,b)}\psi^a\bar\psi^b$, we have $L(V_h)=\sum_z r_z^{T}M_{22}\,\overline{r_z}\ge0$ whenever $M_{22}\succeq0$. The certificate is simply $\lambda=0$.

*Upper bound (≤ 0).* It suffices to exhibit one feasible $L$ with $L(V_h)=0$. By the fact above, such an $L$ must satisfy the linear equations $M_{22}r_z=0$ for all 124 labels $z$. The script does the following:

* It builds these equations exactly over $\mathbb Z[\omega]$, after multiplying by 26 and reducing with $\omega^4=-1-\omega-\omega^2-\omega^3$. It uses all 646 representative PPT rows and all 124 labels. Restricting to representative rows is enough because $L$ is invariant and $\{R_z\}$ is closed under the group.
* This gives 22 distinct integer equations of **rank 14** in the 55 variables, so the face has dimension 41.
* As a consistency check, it verifies exactly that obj restricted to this face is identically 0.
* It projects the interior SDP solution onto the face. The distance is $8.5\times10^{-8}$.
* It rounds the 41 coordinates to rationals with denominator $10^6$ and normalises exactly to $L(N^4)=1$.
* It checks **all 41 representative blocks** for positive semidefiniteness in exact `Fraction` arithmetic. The test is symmetric Gaussian elimination, where a zero pivot is accepted only together with a zero row.

All blocks pass.

* The Y blocks have full rank.
* The large PPT blocks have small kernels:
  * 325 → rank 313;
  * 50 → 48, for two different 50×50 blocks;
  * 25 → 24.
* The smallest nonzero pivot is $1.8\times10^{-7}$.

The exact objective is $L(V)=0$.

The other blocks are permutations or conjugates of the representatives. Off-block entries vanish by character invariance. Hence the exact rational $L$ in the witness file is feasible for the full, unreduced relaxation, with value 0. ∎

The reduction relies on group invariance, which was verified numerically to machine precision and exactly by construction of the group action. The final PSD test and the objective evaluation are exact rational computations.

## Why it fails

Here is the exact reason this relaxation cannot work. $V_h$ is itself a sum of squares of (2,2)-forms. So the PPT cone pushes $L(V_h)$ toward 0 only through the 14 linear conditions $M_{22}r_z=0$. These conditions leave a 41-dimensional face that still meets the interior of the Y-cone: all Y blocks have full rank at the witness.

The 2|2 PPT condition is therefore too weak. Its kernels absorb all of the $R_z$, while symmetric 4-copy positivity still sees a "generic-looking" pseudo-state. This is a sharpened version of Lemma H. Adding block moments (Lemma H) or the 2|2 partial transpose (this round) at degree 4 gives nothing.

Practical lesson for solvers: Clarabel builds a dense KKT system for a 325-sized PSD cone, and cvxpy's dense reshape needs more than 11 GB. Use CVXOPT in LMI form with rescaling.

## Claims

| claim | status |
|---|---|
| Symmetry reduction: 55 variables, 41 blocks; matches direct V on random states | numerical validation (1e-14) |
| Haar moment strictly feasible, $E[V]=0.16984$ | numerical |
| Without PPT, value $=-4675/169$ | numerical replay of a known exact result (dead end 10) |
| **DPS(4) + 2\|2 PPT value is exactly 0** | **rigorous** (exact rational witness + SOS identity) |
| Best rigorous $L$ | $1/13$ |

## Proposed dead end (for the conference to add)

> 13. Symmetric 4-copy + 2|2 PPT relaxation of $V_{\ell_0}$ has value exactly 0. $V_h=\sum_z R_z^2$ with $R_z$ a (2,2) form, so PPT only imposes $M_{22}r_z=0$ (rank 14 of 55 reduced variables). An exact rational feasible point with $L(V)=0$ exists: all Y blocks have full rank, and the PPT blocks have kernels of dimension 12, 2, 2 and 1. Witness: `analysis/team_analytic_r8_zeroface.*`.

## Most promising next step

The relaxation must see more than (2,2)-forms. In order of preference:

1. **Degree 6 with a 3|3 PPT, or with localizing products $R_z\cdot(\text{quadratic})$.** At degree 6, the equations $L(R_z^2 q\bar q)=0$ for all quadratics $q$ would be implied, and these are not implied at degree 4. Before building the full SDP, first test whether the 41-dimensional face extends to a feasible degree-6 functional. The cheap check is whether the face point lifts.
2. **Rank or "purity" constraints.** A real pure state satisfies $\psi\psi^\dagger$ rank 1, so for example $L((\text{2×2 minor})\cdot\overline{(\dots)})=0$. The witness Y blocks have full rank, so constraints that force low rank would likely cut it off.
3. **Combining several lines $\ell$ before minimising.** Dead end 12 caps the single-line bound below $49/625$, so a positive single-line certificate improves $1/13$ only marginally.
