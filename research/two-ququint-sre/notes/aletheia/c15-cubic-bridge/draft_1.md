# c15 — Quantitative cubic bridge: draft 1

**Status (headline).**

| quantity | value | status |
|---|---|---|
| $\texttt{proven\_L}$ (best rigorous **global** lower bound on $P$) | $1/13$ | **unchanged** |
| explicit certified $\delta>0$ with $\sup_{\rm flat}\operatorname{tr}\sigma^3\le1-\delta$ | none | **not obtained** (equivalent to "no $\mathbb F_5^2$-Weyl SIC", Prop. 1) |
| numerical $\sup_{\rm flat}\operatorname{tr}\sigma^3$ | $0.9621467481029$ ($\delta_{\rm num}=0.0378532519$) | numerical (multi-start; 3 independent searches agree) |
| certified lower bound on $\sup_{\rm flat}\operatorname{tr}\sigma^3$ | $>0.96214674810288478$, attained at an exactly flat point satisfying (R6) strictly | **interval-certified** (Thm. 4) |
| conditional bound from the cubic bridge at $\delta_{\rm num}$ | $P\ge 1/13+\eta(\delta)^2/26\approx0.0778047$ | conditional on $\sup\operatorname{tr}\sigma^3=0.96215$; cannot exceed $0.07780469<49/625$ (certified) |
| $M_1=\max_\psi\sum_{z\ne0}\lvert\langle\psi\rvert D_z\lvert\psi\rangle\rvert$ | $120.6142793462$ numerically; $>120.614$ certified | the $\ell^1$/Hölder bridge (Prop. 3) is capped at $0.0780099<49/625$ (certified) |

So the round **fails** to produce any explicit $\delta$; it produces (i) a sharper conditional bridge, (ii) the numerical value of the bridge constant, (iii) interval-certified *limitation* theorems showing that the cubic route (with or without (R6)) and the $\ell^1$ route cannot reach $49/625$ even in principle, and (iv) a scoped degree-six SOS cutoff (Cor. 5) that also covers (R6) localizers.

---

## 0. Setting and conventions

As in c14: $z=(a_1,a_2,b_1,b_2)\in\mathbb F_5^4$, $D_z=D_{a_1,b_1}\otimes D_{a_2,b_2}$, $D_{a,b}=\omega^{3ab}X^aZ^b$, $\omega=e^{2\pi i/5}$, $D_{-z}=D_z^\dagger$, $\operatorname{tr}(D_z^\dagger D_{z'})=25\,\delta_{zz'}$. For Hermitian $\sigma$ put $d(z)=\operatorname{tr}(\sigma D_z)$, so $\sigma=\frac1{25}\sum_z d(z)D_z^\dagger$ and $d(-z)=\overline{d(z)}$. Write $r=26^{-1/2}$.

**Flat set.** $\mathcal F=\{\sigma=\sigma^\sharp:\ d(0)=1,\ |d(z)|=r\ (z\ne0)\}$, a real torus $T^{312}$ (one phase per pair $\{z,-z\}$). For $\sigma\in\mathcal F$, $\operatorname{tr}\sigma^2=\frac1{25}\sum_z|d(z)|^2=\frac1{25}(1+624/26)=1$.

**Parity values.** $A_w=D_{-2w}\Pi$ ($\Pi\lvert x\rangle=\lvert -x\rangle$) is a Hermitian unitary involution (c14 Lemma 1), and $f_\sigma(w)=\operatorname{tr}(\sigma A_w)$. (R6) is $f_\sigma(w)\le1$ for all $w$; it holds for every density matrix.

**Purity.** For a unit vector $\psi$, $c(z)=\langle\psi\rvert D_z\lvert\psi\rangle$, $t_z=|c(z)|$, $P=\frac1{25}\sum_z t_z^4$, and $\sum_{z\ne0}t_z^2=24$ (conference 9/10 audit). Write $\varepsilon=P-1/13$.

**Hypothesis.** $H_{\rm cub}(\delta)$: $\operatorname{tr}\sigma^3\le1-\delta$ for all $\sigma\in\mathcal F$.

## 1. What a certified $\delta$ would mean

**Proposition 1.** $H_{\rm cub}(\delta)$ holds for some $\delta>0$ iff no $\mathbb F_5^2$-Weyl SIC exists.

*Proof.* Let $\sigma\in\mathcal F$ have eigenvalues $\lambda_i$. From $\sum\lambda_i^2=1$ we get $|\lambda_i|\le1$, so $1-\operatorname{tr}\sigma^3=\sum_i\lambda_i^2(1-\lambda_i)\ge0$. Equality holds iff every $\lambda_i\in\{0,1\}$. Since $\sum\lambda_i^2=1$, that means exactly one eigenvalue is $1$, i.e. $\sigma=\psi\psi^\dagger$. Flatness then says $|\langle\psi\rvert D_z\lvert\psi\rangle|^2=1/26$ for all $z\ne0$, so $\psi$ is an $\mathbb F_5^2$-Weyl SIC fiducial. Conversely, a fiducial gives $\psi\psi^\dagger\in\mathcal F$ with $\operatorname{tr}=1$. Finally, $\mathcal F$ is compact and $\operatorname{tr}\sigma^3$ is continuous, so the supremum is attained. Hence "no SIC" gives $\max_{\mathcal F}\operatorname{tr}\sigma^3<1$. $\square$

So any explicit $\delta$ is a *quantitative* proof that no $\mathbb F_5^2$ SIC exists. By the accepted c12 barrier (cyclic $\mathbb Z_{25}$ SICs exist; Scott–Grassl, J. Math. Phys. 51 (2010) 042203, arXiv:0910.5784), such a proof must use $\mathbb F_5^2$-specific structure.

## 2. The bridges (rigorous, conditional on their hypotheses)

**Proposition 2 (refined cubic bridge).** Let $\psi$ be a unit vector with $\rho=\psi\psi^\dagger$ and $P(\psi)=1/13+\varepsilon$. Let $\tilde\rho\in\mathcal F$ be a flat replacement, i.e. $\tilde d(z)=r\,c(z)/|c(z)|$ when $c(z)\ne0$, with an arbitrary phase otherwise (respecting $\tilde d(-z)=\overline{\tilde d(z)}$). Put $\Delta=\rho-\tilde\rho$ and $\eta=\|\Delta\|_F$. Then
$$
\text{(a)}\ \ \eta^2\le26\,\varepsilon,\qquad\text{(b)}\ \ 1-\operatorname{tr}\tilde\rho^3=\tfrac32\eta^2-3\operatorname{tr}(\rho\Delta^2)+\operatorname{tr}\Delta^3\le\varphi(\eta):=\tfrac32\eta^2+\eta^3 .
$$
Consequently, $H_{\rm cub}(\delta)$ implies $P\ge\frac1{13}+\frac{\eta(\delta)^2}{26}$ for all pure states, where $\eta(\delta)$ is the positive root of $\varphi(\eta)=\delta$. Since $\eta\le2$, $\varphi(\eta)\le\frac72\eta^2$, which gives the weaker clean form $P\ge\frac1{13}+\frac{\delta}{91}$.

*Proof.* (a) We have $\eta^2=\frac1{25}\sum_{z\ne0}(t_z-r)^2$, and the $z=0$ term vanishes. Using $\sum_{z\ne0}t_z^2=24=\sum_{z\ne0}r^2$,
$$
25\varepsilon=\sum_{z\ne0}t_z^4-\tfrac{12}{13}=\sum_{z\ne0}(t_z^4-r^4)=\sum_{z\ne0}(t_z^2-r^2)^2+2r^2\sum_{z\ne0}(t_z^2-r^2)=\sum_{z\ne0}(t_z^2-r^2)^2 .
$$
Moreover $(t^2-r^2)^2=(t-r)^2(t+r)^2\ge r^2(t-r)^2$, so $25\varepsilon\ge\frac1{26}\sum(t_z-r)^2=\frac{25}{26}\eta^2$.

(b) Substitute $\tilde\rho=\rho-\Delta$ and use $\rho^2=\rho$, $\operatorname{tr}\rho^3=1$. This gives $\operatorname{tr}\tilde\rho^3=1-3\operatorname{tr}(\rho\Delta)+3\operatorname{tr}(\rho\Delta^2)-\operatorname{tr}\Delta^3$. Also $\eta^2=\operatorname{tr}\rho^2+\operatorname{tr}\tilde\rho^2-2\operatorname{tr}\rho\tilde\rho=2-2\operatorname{tr}\rho\tilde\rho$, so $\operatorname{tr}(\rho\Delta)=1-\operatorname{tr}\rho\tilde\rho=\eta^2/2$; this proves the identity. The inequality follows from two facts. First, $\operatorname{tr}(\rho\Delta^2)\ge0$ because $\rho,\Delta^2\succeq0$. Second, $\operatorname{tr}\Delta^3\le\sum|\mu_i|^3\le(\sum\mu_i^2)^{3/2}=\eta^3$, where $\mu_i$ are the eigenvalues of $\Delta$.

For the consequence: $\tilde\rho\in\mathcal F$, so $\delta\le1-\operatorname{tr}\tilde\rho^3\le\varphi(\eta)$. Since $\varphi$ is increasing, $\eta\ge\eta(\delta)$, and (a) gives $\varepsilon\ge\eta(\delta)^2/26$. Finally $\eta\le\|\rho\|_F+\|\tilde\rho\|_F=2$. $\square$

This improves c14 Prop. 5 ($\delta^2/234$) to order $\delta$ and is the form of the bridge suggested in c14 review 2.

**Proposition 3 ($\lambda_{\max}$ and $\ell^1$/$\ell^3$ bridges).** For $\psi\ne0$ let $\ell_1(\psi)=\sum_{z\ne0}t_z$ and $\ell_3(\psi)=\sum_{z\ne0}t_z^3$, where $t_z$ is computed from $\psi/\|\psi\|$. Let $M_1=\max_\psi\ell_1(\psi)$.

1. For $\sigma\in\mathcal F$: $\operatorname{tr}\sigma^3\le\lambda_{\max}(\sigma)$.
2. $\Lambda:=\max_{\sigma\in\mathcal F}\lambda_{\max}(\sigma)=(1+rM_1)/25$.
3. $\ell_1(\psi)\le24\sqrt{26}$, with equality iff $\psi$ is a SIC fiducial.
4. **Hölder bridge.** $P(\psi)\ge\frac1{25}\bigl(1+24^3/\ell_1(\psi)^2\bigr)$. Hence $P\ge\frac1{25}(1+24^3/M_1^2)$ globally.
5. **$\ell^3$ bridge.** $P(\psi)\ge\frac1{25}\bigl(1+\ell_3(\psi)^2/24\bigr)$.
6. Both bridges are exact at the Alltop state (Alltop: $\ell_1=120$, $\ell_3=24/5$, $P=49/625$). Thus $M_1=120$ would imply $P\ge49/625$, and so would $\min_\psi\ell_3(\psi)=24/5$.

*Proof.*
1. $\sum\lambda_i^3\le\lambda_{\max}\sum\lambda_i^2=\lambda_{\max}$.
2. For a unit vector $\psi$, $\langle\psi\rvert\sigma\lvert\psi\rangle=\frac1{25}\bigl(1+\sum_{z\ne0}d(z)\overline{c(z)}\bigr)\le\frac1{25}(1+r\,\ell_1(\psi))$. Equality holds when $d(z)=r\,c(z)/|c(z)|$ wherever $c(z)\ne0$; this choice is admissible because $c(-z)=\overline{c(z)}$. Maximize over $\psi$ and use $\lambda_{\max}=\max_\psi\langle\psi\rvert\sigma\lvert\psi\rangle$.
3. Cauchy–Schwarz: $\ell_1\le\sqrt{624\cdot24}$, with equality iff all $t_z$ are equal, i.e. $t_z^2=1/26$.
4. Hölder: $24=\sum t^{2/3}t^{4/3}\le(\sum t)^{2/3}(\sum t^4)^{1/3}$ and $\sum_{z\ne0}t^4=25P-1$.
5. Cauchy–Schwarz: $\sum t^3\le(\sum t^2)^{1/2}(\sum t^4)^{1/2}=\sqrt{24(25P-1)}$.
6. Alltop has $600$ values $t=1/5$ and $24$ zeros. So $\ell_1=120$, $\ell_3=600/125=24/5$ and $25P-1=24/25$. Also $24^3/120^2=(24/5)^2/24=24/25$. $\square$

Items 4–6 are *reformulations*: "$M_1=120$" and "$\min\ell_3=24/5$" are each at least as hard as the target itself. The numerics in §3 **refute** "$M_1=120$". In contrast, "$\min\ell_3=24/5$" is consistent with them (min $=4.8000000000$, reached at Alltop in 15 of 195 local minimizations; next local values $4.9727,\,4.9999,\dots$). The $\ell^3$ conjecture is therefore a numerically supported sufficient condition for $49/625$, but no easier.

## 3. Numerical exploration (not proof)

Scripts: `analysis/aletheia_c15-cubic-bridge_explore{,2,3}.py` (outputs `.out` next to them). CPU time was $270$ s, $220$ s and $95$ s, all single-threaded. The first run (the requested cheap exploration) fits the 5-minute budget; the other two are cross-checks. The model is the 312-phase parametrisation with the analytic gradient $\partial_{\theta_z}\operatorname{tr}\sigma^3=-\frac{6r}{25}\operatorname{Im}\bigl(e^{i\theta_z}\operatorname{tr}(\sigma^2D_z^\dagger)\bigr)$, checked by finite differences. L-BFGS was used for the ascents.

- **Sup of $\operatorname{tr}\sigma^3$.**
  - The best value is $0.9621467481029$. It was reached 9 times among $\approx300$ random starts in explore, 9 times among $167$ starts from flat replacements of Haar-random states in explore3, and by all 24 basin-hopping restarts around the optimum (perturbation scales $0.2$, $0.5$, $1.0$).
  - Typical local maxima lie in $0.91$–$0.94$.
  - Flat replacements of Alltop (random phases on its 24 zeros) start at $0.94898$ and ascend to $0.96079$. Flat replacements of numerical $P$-minimisers ascend only to $\approx0.92$–$0.933$.
  - **Verdict: the numerical sup is $\approx0.96215$, clearly not near $1$**, so the bridge is not numerically hopeless: $\delta_{\rm num}\approx0.03785$.
- **Nondegeneracy.** The finite-difference Hessian at the maximiser is negative definite: the largest eigenvalue is $-1.35\times10^{-3}$ and no eigenvalue has modulus $<10^{-6}$. The maximiser is thus a strict, isolated local maximum on $T^{312}$ (up to its finite Clifford orbit).
- **Structure of the maximiser $\sigma^\star$.**
  - Spectrum: $0.986096,\ 0.149831,\ 0.016345,\ 0.015270\,(\times2),\dots,\ \lambda_{\min}=-0.032803$. The total negative eigenvalue mass is $0.2128$, so $\sigma^\star$ is **not** a density matrix.
  - Its top eigenvector has $P=0.079538$.
  - The parity values $f(w)$ fall into classes of sizes $6,3,1$, suggesting a stabiliser of order $6$ in the Clifford group; this was not identified.
  - $\max_wf=0.51558$ and $\min_wf=-0.35675$, so **(R6) is inactive with margin $0.48$**. Penalised runs ($\mu=10,1000$, penalty $\mu\sum_w(f-1)_+^2$) reach the same $0.9621467481$.
- **$\ell^1$ / $\lambda_{\max}$.**
  - A monotone alternating ascent ($\psi\to$ aligned flat $\sigma\to$ top eigenvector), followed by a smoothed-$\ell^1$ L-BFGS polish, gives $M_1\approx120.6142793462$ (from 3 of 101 starts). Here $P=0.0797602$ and $24\sqrt{26}=122.3765$.
  - Hence $\Lambda\approx0.9861762523$.
  - Alltop ($\ell_1=120$) is *not* a local maximum of $\ell_1$: ascending from it reaches $120.52745$.

## 4. Certified limitation theorems

Script: `analysis/aletheia_c15-cubic-bridge_certify.py`, output `…_certify.out`. It uses python-flint `arb`/`acb` ball arithmetic at 200 bits, single thread, and runs in a few seconds of wall time. The Weyl operators are rebuilt from the definition $D_{a,b}\lvert x\rangle=\omega^{3ab+bx}\lvert x+a\rangle$, independently of the floating module. The floating data serve only to *propose* the explicit points below.

**Theorem 4 (interval-certified).**

(i) Let $\theta_z\in2^{-40}\mathbb Z$ be the explicit dyadic phases computed in the script, with $\theta_{-z}=-\theta_z$. Define $d(z)=r e^{i\theta_z}$ and $\sigma^\sharp:=\frac1{25}\bigl(\mathbb 1+\sum_{z\ne0}d(z)D_z^\dagger\bigr)$. Then $\sigma^\sharp\in\mathcal F$ **exactly**: it is Hermitian because $d(-z)=\overline{d(z)}$ holds exactly, and $|d(z)|=r$ holds exactly. Moreover
$$
\operatorname{tr}(\sigma^\sharp)^3\in[0.9621467481028847807686442\pm4.3\cdot10^{-27}],\qquad
-0.3568<f_{\sigma^\sharp}(w)<0.5156\ \ \text{for all }625\ w .
$$
Hence $\max_{\mathcal F}\operatorname{tr}\sigma^3\ \ge\ \max_{\mathcal F\cap(\mathrm{R6})}\operatorname{tr}\sigma^3>0.96214674810288478$, and any valid $\delta$ satisfies $\delta<\delta_{\max}:=0.037853251897115219\ldots$ (sanity enclosures: $\operatorname{tr}\sigma^\sharp=\operatorname{tr}(\sigma^\sharp)^2=1$ to $3\cdot10^{-30}$). A Rayleigh quotient gives $\lambda_{\max}(\sigma^\sharp)>0.98609629846$.

(ii) For the explicit Gaussian-dyadic vector $\phi$ in the script, $\ell_1(\phi)\in[120.6142793461521741546664\pm2.9\cdot10^{-24}]$ and $P(\phi)=0.0797601727\ldots$. Hence $M_1>120.614$ and $\Lambda>0.98617625231$.

(iii) Alltop check: $\ell_1=120$ and $P-49/625=0$, both enclosed to $3\cdot10^{-27}$.

**Corollary 4′ (limits of the two routes; certified).** The constants below come from rigorous interval bisection for the root $\eta(\delta)$.
- **Cubic route.** Whatever $\delta$ is proved, Prop. 2 yields at most
  $$
  \tfrac1{13}+\tfrac{\eta(\delta_{\max})^2}{26}<0.0778046891470<\tfrac{49}{625}=0.0784 .
  $$
  Adding (R6) to the class $\mathcal F$ does not change this: the certifying point $\sigma^\sharp$ satisfies (R6) strictly. The crude form gives at most $1/13+\delta_{\max}/91<0.0773390468$, and c14 Prop. 5 at most $1/13+\delta_{\max}^2/234<0.0769292003$.
- **$\ell^1$ route.** Prop. 3(4) with the true $M_1$ yields at most $\frac1{25}(1+24^3/\ell_1(\phi)^2)<0.0780098595<49/625$.
- **$\lambda_{\max}$ route.** It is weaker still: $\Lambda>0.98617$ forces $\delta'<0.0139$ in "$\lambda_{\max}\le1-\delta'$".

In particular **no bridge of the form "flat class $\Rightarrow$ Prop. 2/3" can certify $49/625$**. The best such conditional statements are numerically $0.0778047$ (cubic, if $\sup\operatorname{tr}\sigma^3=0.9621467$) and $0.0780099$ ($\ell^1$, if $M_1=120.6142793$). Both are labelled *conditional*, not proven.

*Remark on (R6) in the bridge itself.* (R6) holds for $\rho$ but need not hold for the flat replacement $\tilde\rho$. We only have $|f_{\tilde\rho}(w)-f_\rho(w)|=|\operatorname{tr}(\Delta A_w)|\le5\eta$, since $\|A_w\|_F=5$. So the class "$\mathcal F\cap$(R6)" is not even obviously a valid domain for Prop. 2. Thm. 4(i) shows that this does not matter for the value: (R6) is inactive at a certified point at the numerical optimum.

## 5. A scoped degree-six SOS cutoff (corollary of accepted Rounds 9/10)

Let $F$ be the pinned degree-$(6,6)$ amplitude functional of conferences 9/10. The accepted facts about $F$ are:
- it is defined on all $(6,6)$ amplitude forms;
- $F(N^6)=1$, where $N=\|\psi\|^2$;
- it kills $(c_zc_{-z}-N^2/26)\cdot(\text{any }(4,4)\text{ form})$;
- it is nonnegative on $Q\bar Q$ for $Q$ in each of the $(3,3)$, $(6,0)$, $(5,1)$ and $(4,2)$ cones.

Here $c_z=\langle\psi\rvert D_z\lvert\psi\rangle$. Write $T(c)=\operatorname{tr}\bigl(\tfrac1{25}\sum_zc_zD_z^\dagger\bigr)^3$, a cubic form in the Weyl coordinates.

**Corollary 5.** For no $\delta>0$ is there an identity of forms in the Weyl coordinates $(c_z)$ of the form
$$
c_0^3\bigl((1-\delta)c_0^3-T(c)\bigr)=\sum_k|q_k(c)|^2+\sum_{z\ne0}(c_zc_{-z}-\tfrac{c_0^2}{26})h_z(c)+\sum_{w,j}c_0\bigl(c_0-f_w(c)\bigr)|p_{w,j}(c)|^2 ,
$$
with $q_k$ cubic, $h_z$ quartic, $p_{w,j}$ quadratic, and $f_w(c)=\frac1{25}\sum_z\overline{\operatorname{tr}(A_wD_z)}\,c_z$. Here $|q|^2$ means $q\bar q$, with $\bar q$ obtained by conjugating coefficients and $c_z\mapsto c_{-z}$.

*Proof.* Substitute $c_z=\langle\psi\rvert D_z\lvert\psi\rangle$. Then $c_{-z}=\overline{c_z}$ as polynomials in $(\psi,\bar\psi)$, $c_0=N$, and by Weyl inversion $\frac1{25}\sum_zc_zD_z^\dagger=\psi\psi^\dagger$ identically. So $T\mapsto\operatorname{tr}(\psi\psi^\dagger)^3=N^3$, and the left side becomes $-\delta N^6$, with $F$-value $-\delta<0$. On the right:
- each $|q_k|^2\mapsto Q\bar Q$ with $Q$ a $(3,3)$ form, so $F\ge0$;
- the ideal terms are killed by $F$;
- $f_w\mapsto\langle\psi\rvert A_w\lvert\psi\rangle$, and since $A_w$ is a Hermitian involution, $N-f_w=\frac12\|(\mathbb 1-A_w)\psi\|^2$.

The last term therefore becomes $\frac12\sum_{i,j}\bigl|((\mathbb 1-A_w)\psi)_i\,\psi_j\,P_{w,j}\bigr|^2$, where $P_{w,j}$ is the $(2,2)$ image of $p_{w,j}$. Each modulus is of a $(4,2)$ form, so $F\ge0$ there too. This is a contradiction. $\square$

So degree-six Positivstellensatz certificates for $H_{\rm cub}(\delta)$, even with (R6) localizers, cannot exist. This is consistent with dead ends 19/21 (relaxations through degree 12). Corollary 5 is not new strength: it restates that $F$ "looks like" a SIC. It is recorded to forestall a degree-6 attempt on the cubic hypothesis. It says nothing about higher degree or about multipliers not of these shapes.

## 6. Gap analysis

1. **What is missing.** A proof of $\max_{\mathcal F}\operatorname{tr}\sigma^3\le1-\delta$ for some explicit $\delta>0$. By Prop. 1 this *is* a quantitative no-SIC theorem for $\mathbb F_5^2$, which is open here. The evidence says the truth is $\delta\approx0.0379$.
2. **Why certification of the numerical sup is out of reach here.**
   - The maximisation is over $T^{312}$ with many local maxima.
   - A Lipschitz/interval branch-and-bound needs on the order of $(2\pi/h)^{312}$ boxes.
   - Convex relaxations through degree 12 are dead (dead ends 19/21, and Cor. 5 for degree 6 with (R6)).
   - Symmetry reduction does not help enough. Even restricting to $\sigma$ invariant under an order-13 Clifford element (about 24 free phases; by the accepted facts no SIC fiducial has such a symmetry) leaves a 24-dimensional torus, still far beyond interval branch-and-bound. And a symmetric subclass result would anyway be only a subclass statement.
3. **(R6) and Clifford symmetry do not help the cubic route.** Clifford elements act on $\mathcal F$ preserving $\operatorname{tr}\sigma^3$ and permuting the $f(w)$, so they only identify maximisers. (R6) is certified inactive at a point of the numerical optimum (Thm. 4).
4. **Even a perfect certificate would not reach $49/625$.** Through Prop. 2 it gives $\le0.0778047$; through Prop. 3 it gives $\le0.0780099$ (Cor. 4′, certified). Reaching $49/625$ needs a bridge using more than flatness plus one spectral functional. Two such candidates are an $\ell^3$ statement ($\min\ell_3=24/5$, numerically true and sharp at Alltop) and a two-sided use of $\rho\succeq0$ (the replacement $\tilde\rho$ loses positivity: $\sigma^\star$ has negative mass $0.21$).
5. **What would close the gap (to $1/13+\text{explicit}$).** One of the following:
   - (a) an $\mathbb F_5^2$-specific algebraic proof that no SIC exists, made quantitative. For example, a Galois/overlap-field obstruction with an effective separation bound, which with a Łojasiewicz-type inequality on the compact real-algebraic set $\mathcal F$ would give an explicit (tiny) $\delta$;
   - (b) a certified global optimisation exploiting a still-unknown structural reduction of $T^{312}$.

## 7. Claims

- **Proven, global:** $\texttt{proven\_L}=1/13$ (unchanged).
- **Proven, conditional:** Prop. 2 ($H_{\rm cub}(\delta)\Rightarrow P\ge1/13+\eta(\delta)^2/26\ge1/13+\delta/91$); Prop. 3 (Hölder $\ell^1$ and $\ell^3$ bridges, exact at Alltop; $\Lambda=(1+rM_1)/25$); Prop. 1 (equivalence with no-SIC).
- **Interval-certified:** Theorem 4 and Cor. 4′ (limitations).
- **Corollary of accepted results:** Cor. 5.
- **Numerical:**
  - $\sup_{\mathcal F}\operatorname{tr}\sigma^3\approx0.9621467481$, implying the conditional $P\gtrsim0.0778047$;
  - $M_1\approx120.6142793$, implying the conditional $P\gtrsim0.0780099$;
  - $\min\ell_3\approx24/5$.

## Files

- `analysis/aletheia_c15-cubic-bridge_common.py`: floating model (shared).
- `analysis/aletheia_c15-cubic-bridge_explore.py` / `.out` / `_best.npy` / `_bestR6.npy`: multi-start $\operatorname{tr}\sigma^3$ maximisation, with and without the (R6) penalty.
- `analysis/aletheia_c15-cubic-bridge_explore2.py` / `.out` / `_bestpsi.npy`: $\ell^1$, $\lambda_{\max}$ and $\ell^3$ numerics.
- `analysis/aletheia_c15-cubic-bridge_explore3.py` / `.out` / `_best.npy`: Hessian, basin hopping and Haar-flat starts.
- `analysis/aletheia_c15-cubic-bridge_certify.py` / `.out`: interval certificates for Thm. 4 and Cor. 4′.
