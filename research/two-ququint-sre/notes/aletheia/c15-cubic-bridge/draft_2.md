# c15 — Quantitative cubic bridge: draft 2

**Changes from draft 1 (responding to review_1).**
1. Issue 1: all printed decimal thresholds are now tested as *exact rationals* against the balls (`certify2.py`). The $\ell_1$ radius is now $3\cdot10^{-24}$. The cubic lower bound is $96214674810288478/10^{17}$, with no rounded-up digits.
2. Issue 2: draft 1 claimed a strict/isolated local maximum, an "exact stationary point" and "(R6) does not change the supremum". These claims are **retracted**. The certified dyadic witness is not itself stationary. The only certified (R6) statement is now a *lower bound* (hence a ceiling on admissible $\delta$) for both domains. The draft also now records explicitly that $\mathcal F\cap(\mathrm{R6})$ is **not** a valid bridge domain without further argument. A counterexample to the naive transfer is included.
3. Issue 3: the "limitation" statements are scoped to the **displayed** formulas of Prop. 2, Prop. 3(4) and c14 Prop. 5. They say nothing about strengthened bridges. The grid count is no longer called a lower bound for adaptive branch-and-bound. The order-13 locus is corrected to 24 phase pairs, with a proof.
4. Issue 4: the index in the proof of Cor. 5 is fixed.
5. Issue 5: Prop. 3(6) is now called a *sufficient condition*, not a reformulation. Alltop's exact magnitudes are now proved, not interval-enclosed. "Alltop is not a local maximum of $\ell_1$" is proved. Run counts are corrected, and evidentiary claims are weakened.
6. Issue 6: the citation for the existence of cyclic $\mathbb Z_{25}$ SICs is corrected.

**Status (headline).**

| quantity | value | status |
|---|---|---|
| $\texttt{proven\_L}$ (best rigorous **global** lower bound on $P$) | $1/13$ | **unchanged** |
| explicit certified $\delta>0$ with $\max_{\mathcal F}\operatorname{tr}\sigma^3\le1-\delta$ | none | **not obtained**; this is equivalent to "no $\mathbb F_5^2$-Weyl SIC" (Prop. 1) |
| certified $(\mathrm R5)+(\mathrm R6)$ infeasibility | none | **not obtained** |
| numerical best value of $\operatorname{tr}\sigma^3$ on $\mathcal F$ | $0.9621467481029$ ($\delta_{\rm num}\approx0.0378532519$) | numerical (best value found; **no** upper bound on the true max) |
| certified lower bound on $\max_{\mathcal F}\operatorname{tr}\sigma^3$, and on $\max_{\mathcal F\cap(\mathrm R6)}\operatorname{tr}\sigma^3$ | $>96214674810288478/10^{17}$ | **interval-certified** (Thm. 4(i)) |
| conditional bound if $\max_{\mathcal F}\operatorname{tr}\sigma^3$ equalled the numerical value | $P\gtrsim0.077804689147$ (Prop. 2); $0.076929200294$ (c14 Prop. 5) | **conditional/numerical only**, not proven |
| ceiling of the *displayed* Prop. 2 formula for any admissible $\delta$ | $<0.0778046891470<49/625$ | interval-certified (Cor. 4′) |
| $M_1=\max_\psi\sum_{z\ne0}\lvert\langle\psi\rvert D_z\lvert\psi\rangle\rvert$ | $\approx120.6142793462$ numerically; $>120.6142793461521741$ certified | ceiling of the displayed Hölder formula $<0.0780098595<49/625$ (certified) |

**Verdict.** The numerical best value $\approx0.96215$ is clearly below $1$, so the cubic bridge is *not* numerically hopeless. No explicit $\delta$ was certified, however, and the global bound stays at $1/13$. The certified content is limited to the following:
- (i) the conditional bridges, which are correct theorems;
- (ii) exact or interval-certified witnesses, which bound admissible $\delta$ from above and so cap what the displayed bridge formulas could ever give;
- (iii) a scoped degree-six certificate obstruction.

---

## 0. Setting and conventions

As in c14:
- $z=(a_1,a_2,b_1,b_2)\in\mathbb F_5^4$ and $D_z=D_{a_1,b_1}\otimes D_{a_2,b_2}$, with $D_{a,b}=\omega^{3ab}X^aZ^b$ and $\omega=e^{2\pi i/5}$.
- $D_{-z}=D_z^\dagger$ and $\operatorname{tr}(D_z^\dagger D_{z'})=25\,\delta_{zz'}$.
- For Hermitian $\sigma$, put $d(z)=\operatorname{tr}(\sigma D_z)$. Then $\sigma=\frac1{25}\sum_z d(z)D_z^\dagger$ and $d(-z)=\overline{d(z)}$.
- $r=26^{-1/2}$.

**Flat set.** $\mathcal F=\{\sigma=\sigma^\dagger:\ d(0)=1,\ |d(z)|=r\ (z\ne0)\}$. This is a real torus $T^{312}$, with one phase per pair $\{z,-z\}$. For $\sigma\in\mathcal F$, $\operatorname{tr}\sigma^2=\frac1{25}(1+624/26)=1$.

**Parity values.** $A_w=D_{-2w}\Pi$, where $\Pi\lvert x\rangle=\lvert-x\rangle$, is a Hermitian unitary involution (c14 Lemma 1). Put $f_\sigma(w)=\operatorname{tr}(\sigma A_w)$. Condition (R6) is $f_\sigma(w)\le1$ for all $w$; it holds for every density matrix.

**Purity.** For a unit vector $\psi$ put $c(z)=\langle\psi\rvert D_z\lvert\psi\rangle$, $t_z=|c(z)|$ and $P=\frac1{25}\sum_zt_z^4$. Then $\sum_{z\ne0}t_z^2=24$. Write $\varepsilon=P-1/13$.

**Hypothesis.** $H_{\rm cub}(\delta)$ is the statement $\operatorname{tr}\sigma^3\le1-\delta$ for all $\sigma\in\mathcal F$.

## 1. What a certified $\delta$ would mean

**Proposition 1.** $H_{\rm cub}(\delta)$ holds for some $\delta>0$ iff no $\mathbb F_5^2$-Weyl SIC exists.

*Proof.* Let $\lambda_i$ be the eigenvalues of $\sigma\in\mathcal F$.
- Since $\sum\lambda_i^2=1$, $|\lambda_i|\le1$, so $1-\operatorname{tr}\sigma^3=\sum_i\lambda_i^2(1-\lambda_i)\ge0$.
- Equality holds iff every $\lambda_i\in\{0,1\}$. Since $\sum\lambda_i^2=1$, this means exactly one eigenvalue equals $1$, i.e. $\sigma=\psi\psi^\dagger$.
- In that case flatness says $\psi$ is an $\mathbb F_5^2$-Weyl SIC fiducial. Conversely, a fiducial $\psi$ gives $\psi\psi^\dagger\in\mathcal F$ with $\operatorname{tr}\sigma^3=1$.

Since $\mathcal F$ is compact, the maximum is attained. $\square$

So any explicit $\delta$ would be a quantitative no-SIC theorem. The accepted barrier: exact SICs in dimension 25 exist for the **cyclic** Weyl–Heisenberg group. Scott–Grassl, *J. Math. Phys.* **51**, 042203 (2010), arXiv:0910.5784, give a numerical $d=25$ SIC. Bengtsson–Grassl, arXiv:2512.13201, §1 (Eqs. (1)–(3) and its statement on exact solutions in all dimensions $\le57$), cover the exact cyclic case. Any argument for $\delta>0$ must therefore fail for the cyclic $\mathbb Z_{25}$ system, i.e. use $\mathbb F_5^2$-specific structure.

## 2. The bridges (rigorous, conditional on their hypotheses)

**Proposition 2 (refined cubic bridge).** Let $\rho=\psi\psi^\dagger$, $\|\psi\|=1$, $P(\psi)=1/13+\varepsilon$.

Let $\tilde\rho\in\mathcal F$ have $\tilde d(z)=r\,c(z)/|c(z)|$ whenever $c(z)\ne0$, and arbitrary admissible phases otherwise. Put $\Delta=\rho-\tilde\rho$ and $\eta=\|\Delta\|_F$. Then
$$
\text{(a)}\ \eta^2\le26\varepsilon,\qquad \text{(b)}\ 1-\operatorname{tr}\tilde\rho^3=\tfrac32\eta^2-3\operatorname{tr}(\rho\Delta^2)+\operatorname{tr}\Delta^3\le\varphi(\eta):=\tfrac32\eta^2+\eta^3 .
$$
Hence $H_{\rm cub}(\delta)\Rightarrow P\ge\frac1{13}+\frac{\eta(\delta)^2}{26}\ge\frac1{13}+\frac{\delta}{91}$, where $\varphi(\eta(\delta))=\delta$.

*Proof.* The proof is unchanged from draft 1; the verifier checked it.
- (a) $25\varepsilon=\sum_{z\ne0}(t_z^2-r^2)^2\ge r^2\sum_{z\ne0}(t_z-r)^2=\frac{25}{26}\eta^2$.
- (b) Expand $(\rho-\Delta)^3$ using $\rho^2=\rho$ and cyclicity of the trace. Then use $\operatorname{tr}(\rho\Delta)=1-\operatorname{tr}\rho\tilde\rho=\eta^2/2$, $\operatorname{tr}(\rho\Delta^2)\ge0$ and $\operatorname{tr}\Delta^3\le\eta^3$.
- $\varphi$ is increasing, and $\eta\le2$ gives $\varphi(\eta)\le\frac72\eta^2$. $\square$

**Domain caveat (new).** Prop. 2 needs the hypothesis on **all** of $\mathcal F$, or at least on every possible flat replacement $\tilde\rho$. A bound proved only on $\mathcal F\cap(\mathrm R6)$ cannot be inserted, because $\tilde\rho$ need not satisfy (R6).

For example, take $\rho=|0\rangle\langle0|$ and choose all free phases $+1$. Then $\tilde\rho=(1-r)\mathbb 1/25+r\,\Pi$, using $\sum_zD_z=25\Pi$. This gives $f_{\tilde\rho}(0)=(1+624r)/25\approx4.94>1$.

In general we have only $|f_{\tilde\rho}(w)-f_\rho(w)|\le\|\Delta\|_F\|A_w\|_F=5\eta$. A usable (R6)-restricted bridge would need either a controlled choice of the free phases or a bound on a $5\eta$-relaxation of (R6). Neither is supplied here.

**Proposition 3 ($\lambda_{\max}$, $\ell^1$ and $\ell^3$ bridges).** Let $\ell_1(\psi)=\sum_{z\ne0}t_z$ and $\ell_3(\psi)=\sum_{z\ne0}t_z^3$ (for normalized $\psi$), and let $M_1=\max\ell_1$.
1. For $\sigma\in\mathcal F$: $\operatorname{tr}\sigma^3\le\lambda_{\max}(\sigma)$.
2. $\Lambda:=\max_{\mathcal F}\lambda_{\max}=(1+rM_1)/25$.
3. $\ell_1\le24\sqrt{26}$, with equality iff $\psi$ is a SIC fiducial.
4. $P(\psi)\ge\frac1{25}(1+24^3/\ell_1(\psi)^2)$; hence $P\ge\frac1{25}(1+24^3/M_1^2)$.
5. $P(\psi)\ge\frac1{25}(1+\ell_3(\psi)^2/24)$.
6. Both 4 and 5 are tight at Alltop ($\ell_1=120$, $\ell_3=24/5$, $P=49/625$). So "$M_1=120$" and "$\min\ell_3=24/5$" are each a **sufficient condition** for $P\ge49/625$. No converse is claimed.

*Proof.* Items 1–5 are as in draft 1; the verifier checked them. Item 6 uses the exact Alltop magnitudes of Lemma 3′ below. $\square$

**Lemma 3′ (Alltop, exact; replaces the interval check).** Let $\alpha(a,b)=\omega^{2(a^3+6ab^2)}$ on $\mathbb F_5^2$, with $\|\alpha\|^2=25$, and let $c(z)=\frac1{25}\langle\alpha\rvert D_z\lvert\alpha\rangle$.
- Then $|c(z)|=1/5$ for the $600$ labels $z$ with nonzero shift $(a_1,a_2)$.
- $c(z)=0$ for the $24$ labels with zero shift and nonzero modulation.

*Proof.*
- **Zero shift.** $c(z)$ is a nontrivial character sum and vanishes.
- **Nonzero shift $s$.** The phase difference $\alpha(x+s)\overline{\alpha(x)}$ is $\omega$ raised to a quadratic polynomial in $x$. Up to sign, its quadratic part has matrix $\left(\begin{smallmatrix}a&2b\\2b&2a\end{smallmatrix}\right)$, where $s=(a,b)$. Its determinant is $2(a^2-2b^2)$, which is nonzero because $2$ is a nonsquare in $\mathbb F_5$. So the sum is a nondegenerate Gauss sum over $\mathbb F_5^2$, with modulus $5$. Equivalently: square the modulus, sum over the base point, and every nonzero difference is killed.

Hence $\ell_1=600/5=120$, $\ell_3=600/125=24/5$ and $P=\frac1{25}(1+600/625)=49/625$. $\square$

**Lemma 3″ (Alltop is not a local maximum of $\ell_1$).**
- Take a zero label $z_0$ and perturb along $\psi_s=(\psi+sD_{z_0}\psi)/\|\cdot\|$. The direction $D_{z_0}\psi$ is orthogonal to $\psi$.
- The magnitudes $t_{\pm z_0}$ have one-sided derivative $|1+c(2z_0)|=1>0$ at $s=0^+$, and the other zero labels have nonnegative one-sided derivatives.
- Since $\sum_{z\ne0}t_z^2=24$ is constant, the nonzero magnitudes, all equal to $1/5$, satisfy $\sum_{t_z=1/5}t_z\,\dot t_z=-\sum_{t_z=0}t_z\dot t_z=0$. Hence $\sum_{t_z=1/5}\dot t_z=0$.
- So $\frac{d}{ds}\ell_1|_{0^+}\ge2>0$. $\square$

## 3. Numerical exploration (not proof)

Scripts: `analysis/aletheia_c15-cubic-bridge_explore{,2,3}.py`, with `.out` files alongside. All runs are single-threaded, with 270 s, 220 s and 95 s CPU respectively. The first (cheap) run is within the 5-min budget. The CPU-time budgets make start counts vary slightly between replays (review_1 replay record).

Method: an L-BFGS ascent on the 312 phases, using the analytic gradient $\partial_{\theta_z}\operatorname{tr}\sigma^3=-\frac{6r}{25}\operatorname{Im}(e^{i\theta_z}\operatorname{tr}(\sigma^2D_z^\dagger))$. *Correction:* no script prints a gradient-vs-objective finite-difference check. The formula follows from $\partial\operatorname{tr}\sigma^3=3\operatorname{tr}(\sigma^2\partial\sigma)$ and is stated as derived, not tested.

- **Best value found:** $0.9621467481029$.
  - In `explore`, 9 of 273 random starts reached it.
  - In `explore3`, 4 of 112 Haar-flat starts exceeded $0.9621$.
  - In `explore3`, 24 basin-hopping restarts *seeded at the same optimum* returned it. These restarts are not independent evidence of global optimality.
  - Typical local maxima are $0.91$–$0.94$. Flat replacements of Alltop ascend to $0.96079$.
- **Verdict on the requested test.** The numerical value is not near $1$, so the certification attempt was not abandoned as hopeless. Multistart gives **no upper bound** on the true maximum.
- **Retracted:** "strict isolated local maximum / exact stationary point". The finite-difference Hessian of the analytic gradient at the floating optimum had largest eigenvalue $-1.35\cdot10^{-3}$. This is a numerical diagnostic only. The certified dyadic witness $\sigma^\sharp$ (Thm. 4) has directional phase derivative in $(7.75,7.77)\cdot10^{-12}$ in one direction (review_1), so it is not itself a local maximum. A nearby strict local maximum is plausible but unproved.
- **Structure (numerical, and for the witness point only).**
  - Spectrum $0.98610,\,0.14983,\dots$, with $\lambda_{\min}=-0.03280$ and negative mass $\approx0.213$.
  - $f$ ranges over $[-0.35675,0.51558]$.
  - The verifier showed that the 625 parity values form 100 six-point clusters, 8 triples and 1 singleton. The candidate affine (anti)symplectic cluster-stabilizer has order 6, but **none** of its nonidentity elements is an exact symmetry of the dyadic witness. No claim about the symmetry of true maximizers is made.
- **Penalized (R6) runs** ($\mu=10,1000$) return the same best value.
- **$\ell^1$.** The best value is $\approx120.6142793462$, from 3 of 102 starts (100 random and 2 seeded), with $P=0.0797602$.
- **$\ell^3$.** The best value found is $4.8$ (Alltop value). It was found in 15 of 195 runs in our archive and in 16 of 214 runs in the replay. Whether the endpoints are Alltop up to equivalence, and whether $4.8$ is the global minimum, were not established.

## 4. Certified statements

Script: `analysis/aletheia_c15-cubic-bridge_certify2.py`, output `…_certify2.out`. It uses python-flint `arb`/`acb` at 200 bits, single thread, and takes 0.2 s CPU. Every decimal threshold quoted below is tested as an exact rational (lines prefixed `certified:`). The Weyl matrices are rebuilt from $D_{a,b}\lvert x\rangle=\omega^{3ab+bx}\lvert x+a\rangle$. The cubic and parity values were independently re-derived by the verifier from character sums (`…_review1_interval.py`).

**Theorem 4.**

(i) Let $\theta_z\in2^{-40}\mathbb Z$ be the explicit dyadic phases in the script, with $\theta_{-z}=-\theta_z$, and put $\sigma^\sharp=\frac1{25}(\mathbb 1+\sum_{z\ne0}re^{i\theta_z}D_z^\dagger)$. Then $\sigma^\sharp\in\mathcal F$ exactly, and
$$
\operatorname{tr}(\sigma^\sharp)^3\in[0.9621467481028847807686442\pm4.3\cdot10^{-27}],\qquad
\operatorname{tr}(\sigma^\sharp)^3>\tfrac{96214674810288478}{10^{17}},\qquad
-0.3568<f_{\sigma^\sharp}(w)<0.5156\ \ (\forall w).
$$
Hence $\max_{\mathcal F}\operatorname{tr}\sigma^3\ge\max_{\mathcal F\cap(\mathrm R6)}\operatorname{tr}\sigma^3>0.96214674810288478$. Every $\delta$ for which $H_{\rm cub}(\delta)$, or its (R6)-restricted analogue, holds satisfies
$$\delta<\delta_{\max}:=1-\tfrac{96214674810288478}{10^{17}}=0.03785325189711522 .$$
Also $\lambda_{\max}(\sigma^\sharp)>0.98609629846$ (Rayleigh quotient).

(ii) For the explicit Gaussian-dyadic vector $\phi$, $\ell_1(\phi)\in[120.6142793461521741546664\pm3\cdot10^{-24}]$. Hence $M_1>120.6142793461521741$ and $\Lambda>0.98617625231$.

(iii) $\ell_1(\text{Alltop})=120$ and $P(\text{Alltop})=49/625$ are re-enclosed as a consistency check. The proof is Lemma 3′.

**Corollary 4′ (ceilings of the displayed formulas; certified).**
- **Prop. 2.** For any admissible $\delta$, the displayed bound satisfies $\frac1{13}+\frac{\eta(\delta)^2}{26}<0.0778046891470<\frac{49}{625}$. This follows from the exact test $\varphi(0.151399860704254)>\delta_{\max}$ together with monotonicity of $\varphi$.
- **Weaker forms.** $\frac1{13}+\frac{\delta}{91}<0.0773390468$, and c14 Prop. 5 gives $\frac1{13}+\frac{\delta^2}{234}<0.0769292003$.
- **Prop. 3(4).** With the true $M_1$, the displayed bound is $<0.0780098595<49/625$.
- **$\lambda_{\max}$.** In "$\lambda_{\max}\le1-\delta'$" we need $\delta'<0.0139$.

**Scope (corrected).** These are ceilings on **these displayed inequalities only**. They do **not** rule out the following:
- (a) a sharper inequality in place of Prop. 2(b), for example one using $\operatorname{tr}(\rho\Delta^2)$, positivity of $\rho$, or more spectral data of $\tilde\rho$;
- (b) bridges using (R6) or other constraints, once the domain caveat of §2 is resolved;
- (c) entirely different bridges, for instance the $\ell^3$ sufficient condition, which is tight at Alltop.

The (R6)-witness only shows that adding (R6) to the hypothesis class cannot push admissible $\delta$ above $\delta_{\max}$. It does **not** show that (R6) leaves the constrained maximum unchanged.

## 5. A scoped degree-six certificate obstruction (corollary of accepted Rounds 9/10)

Let $F$ be the pinned $(6,6)$ functional of conferences 9/10. It satisfies:
- $F(N^6)=1$;
- $F$ kills $(c_zc_{-z}-N^2/26)\cdot(4,4)$;
- $F\ge0$ on $Q\bar Q$ for $Q$ in the $(3,3)$, $(6,0)$, $(5,1)$ and $(4,2)$ cones.

Let $T(c)=\operatorname{tr}(\frac1{25}\sum_zc_zD_z^\dagger)^3$.

**Corollary 5.** For no $\delta>0$ is there an identity of forms
$$
c_0^3\bigl((1-\delta)c_0^3-T(c)\bigr)=\sum_k|q_k|^2+\sum_{z\ne0}(c_zc_{-z}-\tfrac{c_0^2}{26})h_z+\sum_{w,k}c_0(c_0-f_w(c))|p_{w,k}|^2
$$
with $q_k$ cubic, $h_z$ quartic and $p_{w,k}$ quadratic in the Weyl coordinates, where $f_w(c)=\frac1{25}\sum_z\overline{\operatorname{tr}(A_wD_z)}c_z$.

*Proof.* Substitute $c_z=\langle\psi\rvert D_z\lvert\psi\rangle$. The left side becomes $-\delta N^6$, with $F$-value $-\delta<0$. On the right:
- the $|q_k|^2$ terms have $F\ge0$;
- the ideal terms are killed;
- since $A_w^2=\mathbb 1=A_w^\dagger$, we have $N-\langle\psi\rvert A_w\lvert\psi\rangle=\frac12\|(\mathbb 1-A_w)\psi\|^2$, so the localizer sum becomes
$$\tfrac12\sum_{w,k}\sum_{i,j}\bigl|((\mathbb 1-A_w)\psi)_i\,\psi_j\,P_{w,k}\bigr|^2 ,$$
where $P_{w,k}$ is the $(2,2)$ image of $p_{w,k}$, and the multiplier index $k$ is independent of the coordinates $i,j$. Each summand is $Q\bar Q$ with $Q$ a $(4,2)$ form, so $F\ge0$.

This is a contradiction. $\square$

This is only about certificates of exactly this shape and degree. It is consistent with dead ends 19/21 and is not new strength.

## 6. Gap analysis

1. **Missing.** A certified $\max_{\mathcal F}\operatorname{tr}\sigma^3\le1-\delta$. By Prop. 1 this is a quantitative no-SIC theorem for $\mathbb F_5^2$. The numerics suggest $\delta\approx0.0379$ but give no bound. An alternative would be certified infeasibility of (R5)+(R6). Neither is achieved.
2. **Obstacles (not impossibility proofs).**
   - The domain is $T^{312}$ with many local maxima. Uniform interval grids are astronomically large. Adaptive branch-and-bound is not ruled out, but nothing here suggests it is tractable.
   - Convex relaxations through degree 12 are dead (dead ends 19/21; Cor. 5 for this degree-6 shape with (R6)).
3. **Order-13 locus (corrected).**
   - A nontrivial order-13 $g\in\operatorname{Sp}(4,5)$ acts fixed-point-freely on $\mathbb F_5^4\setminus0$. The reason:
     - Over $\mathbb F_5$, $X^{13}-1=(X-1)\Phi_{13}(X)$, with coprime factors. Since $\operatorname{ord}_{13}5=4$, $\Phi_{13}$ splits into three irreducible quartics.
     - Hence $V=\mathbb F_5^4=\ker(g-1)\oplus\ker\Phi_{13}(g)$. The second summand is a direct sum of 4-dimensional $g$-irreducibles.
     - Since $\dim V=4$, either $\ker(g-1)=V$, i.e. $g=1$, or $\ker(g-1)=0$. So for $g\ne1$ every nonzero orbit has size 13.
   - Hence the 624 nonzero labels form 48 orbits. No odd-length orbit contains both $z$ and $-z$, since $g^kz=-z$ would give $g^{2k}z=z$, so $13\mid k$ and then $z=-z$. The orbits therefore pair into **24 phase pairs**.
   - Displacements can be conjugated away since $g-\mathbb 1$ is invertible.
   - So the $g$-invariant part of $\mathcal F$ is a $T^{24}$. By the accepted fact, it contains no SIC.
   - A certified bound there would be a **subclass** statement only, because maximizers need not be $g$-invariant. No symmetry-based reduction of the global problem to finitely many cases was found.
4. **Which bridges could reach $49/625$.** The displayed Prop. 2 and Prop. 3(4) formulas cannot (Cor. 4′), whatever the true constants. Candidate stronger routes:
   - the $\ell^3$ sufficient condition $\min\ell_3=24/5$ (Prop. 3(5–6), tight at Alltop; numerically plausible);
   - a cubic bridge that retains $\operatorname{tr}(\rho\Delta^2)$ and $\rho\succeq0$. The flat optimum has negative mass $\approx0.21$, which such a bridge could exploit.
5. **What would close the gap to $1/13+$explicit.** Either of:
   - (a) an $\mathbb F_5^2$-specific algebraic no-SIC proof made effective, e.g. via a Łojasiewicz inequality on the real-algebraic set $\mathcal F$;
   - (b) a certified global optimization over $T^{312}$ exploiting a structural reduction not found here.

## 7. Claims

- **Proven, global:** $\texttt{proven\_L}=1/13$ (unchanged). No global $L>1/13$ is claimed.
- **Proven, conditional:**
  - Prop. 1;
  - Prop. 2 ($H_{\rm cub}(\delta)$ on all of $\mathcal F\Rightarrow P\ge1/13+\eta(\delta)^2/26\ge1/13+\delta/91$);
  - Prop. 3 and Lemmas 3′, 3″.
- **Interval-certified:** Theorem 4 and Corollary 4′, both scoped as stated.
- **Corollary of accepted results:** Cor. 5 (this certificate shape only).
- **Numerical only:**
  - best value found $\operatorname{tr}\sigma^3\approx0.9621467481$; if this were the true maximum, Prop. 2 would give $P\gtrsim0.0778047$;
  - $M_1\approx120.6142793$, which would give $P\gtrsim0.0780099$;
  - best $\ell_3$ found $=4.8$.

## Files

- `analysis/aletheia_c15-cubic-bridge_common.py`: shared floating model.
- `analysis/aletheia_c15-cubic-bridge_explore{,2,3}.py` with their `.out` and `.npy` files: numerics.
- `analysis/aletheia_c15-cubic-bridge_certify.py` / `.out`: draft-1 certificate. Kept for the record; its rounded print `0.96214674810288478077` is **superseded**.
- `analysis/aletheia_c15-cubic-bridge_certify2.py` / `.out`: draft-2 certificate with exact-rational threshold tests (new).
- `analysis/aletheia_c15-cubic-bridge_review1_interval.py` / `.out`: verifier's independent character-sum audit.
