# c14-r5-cubic — draft 1: the cubic orbit constraints on the stabilizer-moment relaxation

**Status summary (what is claimed).**

| # | Statement | Status |
|---|---|---|
| 1 | (R1)–(R4) + (R5) + all remaining $t=3$ (and $t=4$) pure-state orbit equalities is feasible **iff** an $\mathbb F_5^2$-Weyl SIC exists. Already $\operatorname{tr}\rho^3=1$ (the 3-cycle orbit equality), or (R5) together with (R5c), forces this. | **Proved** (Theorem 1). Neither (a) nor (b) can be done for the *full* system without deciding SIC existence, which is open. |
| 2 | On (R1)+(R3), the $t=3$ orbit equalities reduce to $E_A:=v_A-M_3=0$ and $E_{Ac}:=v_{Ac}-M_3=0$, and $E_A+2E_{Ac}=2(1-\operatorname{tr}\rho^3)\ge0$. The maximal subfamilies that do **not** force purity are {(R5)} and {(R5c)}. | **Proved** (Proposition 2). |
| 3 | (R1)–(R4) + (R5c) $v_{Ac}=M_3$ is **feasible**. The witness has all 3900 $p_{L,k}\ge4.67\cdot10^{-4}$, $v_A=1.89708901\ldots$ and $\operatorname{tr}\rho^3=0.12598\ldots<1$. | **Interval-certified** (Theorem W: python-flint ball arithmetic + 3-variable Krawczyk). |
| 4 | Both the c13 witness and the Theorem W witness violate the **linear** necessary condition (R6) $\operatorname{tr}\rho A_w\le1$ (displaced parities $A_w$). Equivalently, $\sum_L p_L(w)\le12$ at every phase point. | Theorem W: **certified**, since $v_A>1$ forces $\max_w f(w)>1$ (Lemma 3). c13 witness: $f(0)\approx3.65$ (float, `certify.out` Part 2). |
| 5 | (R1)–(R4) + (R5) $v_A=M_3$: no feasible point found. (R1)–(R4) + (R6), with or without (R5c): no feasible point found (local optima have margin $\approx-0.05$). | **Numerical only**, not certified. See §5. |
| 6 | $\texttt{proven\_L}$ | **unchanged: $1/13$.** No global $L>1/13$ is claimed, and nothing toward $49/625$. |

So outcome (a) is **not** obtained. Outcome (b) is obtained only for the (R5c) branch. It closes the "(R5c) alone" sub-route definitively. It does *not* close the (R5) branch, and it does not close the route that adds the parity constraint (R6) found here.

---

## 1. Setting and notation (as in c13)

Throughout:
* $D_z=D_{a_1,b_1}\otimes D_{a_2,b_2}$ with $z=(a_1,a_2,b_1,b_2)\in\mathbb F_5^4$, and $D_{a,b}=\omega^{3ab}X^aZ^b$, $\omega=e^{2\pi i/5}$.
* $[z,w]=z_0w_2+z_1w_3-z_2w_0-z_3w_1$.
* $d(z)=\operatorname{tr}\rho D_z$, so $\rho=\frac1{25}\sum_zd(z)D_z^\dagger$.

The constraints (c13 draft_2 §6–7):
* **(R1)** $\rho=\rho^\dagger$, $\operatorname{tr}\rho=1$, and $|d(z)|^2=1/26$ for $z\ne0$. Hence $\operatorname{tr}\rho^2=1$.
* **(R2)** $p_{L,k}=\operatorname{tr}\rho\,\Pi_{L,k}\ge0$ for the 3900 stabilizer projectors.
* **(R3)** $m_3:=\sum p^3=\frac65(1+M_3)$.
* **(R4)** $m_4=\frac1{250}(24+96M_3+96Y+96/13)$.

Here $M_3=\frac1{25}\sum_zd(z)^2d(3z)$ and $Y=\frac1{25}\sum_zd(z)^3d(2z)$.

For $T\in\Sigma_{3,3}(5)$ put $v_T(\rho)=\operatorname{tr}R(T)\rho^{\otimes3}$, where $R(T)=r(T)^{\otimes2}$ (Gross–Nezami–Walter, *Schur–Weyl duality for the Clifford group with applications*, CMP 385 (2021), §4).

For $d=5$, $t=3$ there are no non-trivial defect subspaces. A defect vector $v\in\mathbb F_5^3$ would need $v\cdot v=v\cdot\mathbf 1=0$. With $v=(1,a,-1-a)$ this gives $a^2+a+1=0$, whose discriminant $-3\equiv2$ is a non-residue mod 5. So $\Sigma_{3,3}=S_3\cup AS_3$ with $A=4J-I$, and $|\Sigma_{3,3}|=12$, consistent with (B$_\rho$) in c13.

The six $A\pi$ split as follows:
* three Householder elements ($\pi$ a transposition), each of value $M_3$ for **every** $\rho$ (c13 Cor. A.2);
* $v_A$ ($\pi=\mathrm{id}$);
* $v_{Ac},v_{Ac^2}$ ($\pi$ a 3-cycle).

The c13 identity (B$_\rho$) reads
$$m_3=\tfrac15\big[(\operatorname{tr}\rho)^3+3\operatorname{tr}\rho\operatorname{tr}\rho^2+2\operatorname{tr}\rho^3+3M_3+v_A+v_{Ac}+v_{Ac^2}\big].$$

**Displaced parities.** Let $A_w:=\frac1{25}\sum_z\omega^{[w,z]}D_z$ and $f(w):=\operatorname{tr}\rho A_w$.

### Lemma 1 (parity calculus)

(i) $A_0=\Pi$ (the parity $|x\rangle\mapsto|-x\rangle$), and $A_w=D_{-2w}\Pi$. Hence $A_w$ is a Hermitian unitary involution with $\operatorname{tr}A_w=1$.

(ii) $\sum_wA_w=25I$. Hence $\sum_wf(w)=25\operatorname{tr}\rho$ and $\sum_wf(w)^2=\sum_z|d(z)|^2=25\operatorname{tr}\rho^2$.

(iii) **Wigner relation.** $A_w=\frac16\sum_{L}\Pi_{L,k_L(w)}-I$, where the sum is over the 156 Lagrangians and $\Pi_{L,k_L(w)}=\frac1{25}\sum_{z\in L}\omega^{[w,z]}D_z$. Hence $f(w)=\frac16\sum_Lp_L(w)-1$.

(iv) $r(A)=\frac15\sum_{w\in\mathbb F_5^2}a_w^{\otimes3}$ on one ququint, so $R(A)=\frac1{25}\sum_wA_w^{\otimes3}$, and $R(A\pi)=R(A)R(\pi)$. Consequently
$$v_A=\frac1{25}\sum_wf(w)^3,\qquad v_{Ac}=v_{Ac^2}=\frac1{25}\sum_w\operatorname{tr}\big((A_w\rho)^3\big)\in\mathbb R .$$

*Proof.*

(i) $\sum_zD_z=25\,\Pi$ is the standard odd-$d$ identity for the displacement operators $D_{a,b}=\tau^{ab}X^aZ^b$ with $\tau=\omega^{(d+1)/2}=\omega^3$ (Appleby, *SIC-POVMs and the extended Clifford group*, J. Math. Phys. 46 (2005) 052107, §2), applied per factor. Also $D_wD_zD_w^\dagger=\omega^{\pm[w,z]}D_z$, $\Pi D_z\Pi=D_{-z}$, and $D_wD_w=D_{2w}$. Therefore $\frac1{25}\sum_z\omega^{[w,z]}D_z=D_{\pm w}\Pi D_{\pm w}^\dagger=D_{\pm2w}\Pi$.

The sign is fixed by an exact check: in our convention $A_w=D_{3w}\Pi=D_{-2w}\Pi$. Every entry of both sides is $0$ or a fifth root of unity, and script `certify.py` Part 0 matches all 625 $A_w$, built from the monomial formula, against the defining sum to $1.4\cdot10^{-15}$. Distinct values differ by at least $|1-\omega|=1.17$, so the match is exact.

Then:
* $A_w^2=D_{-2w}\Pi D_{-2w}\Pi=D_{-2w}D_{2w}=I$;
* $A_w^\dagger=\frac1{25}\sum_z\omega^{-[w,z]}D_{-z}=A_w$, using $D_z^\dagger=D_{-z}$ and $z\mapsto-z$;
* $\operatorname{tr}A_w=\frac1{25}\operatorname{tr}D_0=1$.

(ii) $\sum_w\omega^{[w,z]}=625\,\delta_{z,0}$. For the second sum, $f(w)=\frac1{25}\sum_z\omega^{[w,z]}d(z)$; apply Parseval on $\mathbb F_5^4$.

(iii) The 156 Lagrangians cover each $z\ne0$ exactly 6 times (asserted in the c13 geometry routine). So $\sum_L\Pi_{L,k_L(w)}=\frac1{25}\big(156I+6\sum_{z\ne0}\omega^{[w,z]}D_z\big)=6I+6A_w$.

(iv) On one ququint, $a_{(p,q)}|y\rangle=D_{(-2p,-2q)}|-y\rangle=\omega^{2pq+2qy}|-y-2p\rangle$. Then
$$\tfrac15\sum_{p,q}\bigotimes_{i=1}^3a_{(p,q)}|y_i\rangle=\tfrac15\sum_p\Big(\sum_q\omega^{q(6p+2s)}\Big)\bigotimes_i|-y_i-2p\rangle,\qquad s=\textstyle\sum_iy_i.$$
The $q$-sum is $5\,\delta_{p=-2s}$, and then $-y_i-2p=-y_i+4s=-y_i-s=(Ay)_i$. So the operator is $\sum_y|Ay\rangle\langle y|=r(A)$. The trace formulas follow:
* $\operatorname{tr}(X^{\otimes3}\rho^{\otimes3})=(\operatorname{tr}X\rho)^3$;
* $\operatorname{tr}\big(X^{\otimes3}R(c)\rho^{\otimes3}\big)=\operatorname{tr}(X\rho X\rho X\rho)$ for either 3-cycle $c$.

Reality: $\overline{\operatorname{tr}(A_w\rho)^3}=\operatorname{tr}(\rho A_w)^3=\operatorname{tr}(A_w\rho)^3$.

These formulas are also checked against the direct permutation-sum evaluation of $\operatorname{tr}R(A\pi)\rho^{\otimes3}$ (`search.py` selftest, $2.8\cdot10^{-15}$). $\square$

---

## 2. Theorem 1 — the full augmented system is the SIC problem

**Definition.** The *$t$-orbit equalities* (O$_t$) are $v_T(\rho)=v_{\pi T\pi'}(\rho)$ for all $T\in\Sigma_{t,t}$ and $\pi,\pi'\in S_t$. They hold for every pure $\rho$, because $R(\pi)\psi^{\otimes t}=\psi^{\otimes t}$ (c13 §2).

For $t=3$, $\Sigma_{3,3}=S_3\cup AS_3$ consists of two orbits. So (O$_3$) is exactly:
* $(\operatorname{tr}\rho)^3=\operatorname{tr}\rho\operatorname{tr}\rho^2=\operatorname{tr}\rho^3$;
* $v_A=v_{Ac}=v_{Ac^2}=$ (Householder value) $=M_3$.

The second item is (R5) together with **(R5c)** $v_{Ac}=M_3$ (recall $v_{Ac}=v_{Ac^2}$ by Lemma 1(iv)).

**Theorem 1.** For $\rho$ satisfying (R1), the following are equivalent:
1. $\rho=|\psi\rangle\langle\psi|$ with $\psi$ an $\mathbb F_5^2$-Weyl SIC fiducial;
2. (R2)–(R4), (R5), (R5c), (O$_3$) and (O$_4$) all hold;
3. (R3), (R5) and (R5c) hold;
4. (O$_3$) holds;
5. (O$_4$) holds;
6. $\operatorname{tr}\rho^3=1$.

In particular, the system asked about in this round is feasible **iff** an $\mathbb F_5^2$ SIC exists.

*Proof.*
* **1⇒2.** A SIC fiducial is pure, so it satisfies (O$_t$) for all $t$. It satisfies (R2)–(R4) by c13 Theorem B.
* **2⇒3** is trivial.
* **3⇒6.** By c13 Theorem C′, on (R1)+(R3): $\operatorname{tr}\rho^3=1+\frac12(3M_3-v_A-2v_{Ac})$, which equals 1 under (R5) and (R5c).
* **4⇒6.** The 3-cycle orbit equality gives $\operatorname{tr}\rho^3=(\operatorname{tr}\rho)^3=1$.
* **5⇒4.** For $T\in\Sigma_{3,3}$, $T\oplus1\in\Sigma_{4,4}$ and $R(T\oplus1)=R(T)\otimes I$. So $v_{T\oplus1}=v_T\operatorname{tr}\rho=v_T$. The $S_3\times S_3$ orbit of $T$ embeds into the $S_4\times S_4$ orbit of $T\oplus1$, so (O$_4$) contains (O$_3$).
* **6⇒1.** This is c13 Theorem C′, step 3. With $\sum\lambda=\sum\lambda^2=1$ we have $|\lambda|\le1$ and $0=1-\operatorname{tr}\rho^3=\sum\lambda^2(1-\lambda)$, so $\rho$ is a rank-one projector. Flatness then says $\psi$ is a SIC fiducial.
* **4⇒5** follows via 6⇒1⇒2.

$\square$

**Consequence for the task.**
* A certified infeasibility of the full system (goal (a)) **is** a proof of non-existence of $\mathbb F_5^2$ SICs.
* A certified witness (goal (b)) **is** an $\mathbb F_5^2$ SIC.

The existence of $\mathbb F_p^2$-covariant SICs for $p\ge5$ is, to my knowledge, open. A web search did not find a decision; the accepted repo facts also treat it as open. So for the full system, (a) and (b) are each as hard as the SIC problem itself. The relaxation gives no leverage once all orbit equalities are imposed: the last one ($\operatorname{tr}\rho^3=1$) *is* the problem.

The only non-trivial questions are about **proper** subfamilies.

## 3. Proposition 2 — the proper cubic subfamilies

**Proposition 2.** On (R1)+(R3),
$$E_A+2E_{Ac}=2\,(1-\operatorname{tr}\rho^3)\ \ge\ 0,\qquad E_A:=v_A-M_3,\ \ E_{Ac}:=v_{Ac}-M_3,$$
with equality iff $\rho$ is a SIC fiducial. Hence:
* (R5) alone implies $v_{Ac}\ge M_3$;
* (R5c) alone implies $v_A\ge M_3$;
* any two of $\{\text{(R5)},\text{(R5c)},\operatorname{tr}\rho^3=1\}$ imply the third and purity.

The only cubic orbit subfamilies that are not equivalent to the SIC problem are therefore **(R5) alone** and **(R5c) alone**.

*Proof.* Rearrange Theorem C′ and use $\operatorname{tr}\rho^3\le1$, which holds because $|\lambda_i|\le1$ and $\lambda^3\le\lambda^2$. Then apply Theorem 1. $\square$

## 4. Theorem W — (R5c) does not cut off the relaxation (certified)

**Theorem W.** There is $\rho$ satisfying (R1), (R2) with $\min_{L,k}p_{L,k}\ge4.676\cdot10^{-4}$, (R3), (R4) and (R5c) $v_{Ac}=M_3$. Moreover, this $\rho$ has
* $v_A\in[1.8970890158,\,1.8970890158]$ (ball radius $<10^{-10}$), in particular $v_A>1$;
* $\operatorname{tr}\rho^3\in[0.1259873860,\,0.1259873860]$, so $\rho$ is not pure;
* $M_3=v_{Ac}=0.1490637878\ldots$.

*Proof (computer-assisted, rigorous).* The script is `analysis/aletheia_c14-r5-cubic_certify.py`; its output is `…_certify.out` and its data `…_certify_data.json`.

1. **Parametrization.** $d(z)=26^{-1/2}e^{i\theta_z}$ with $\theta_{-z}=-\theta_z$. Here $\theta=\theta_0+s u_1+tu_2+qu_3$, with exact dyadic $\theta_0\in2^{-40}\mathbb Z^{312}$ and $u_k\in2^{-20}\mathbb Z^{312}$. Hermiticity, $\operatorname{tr}\rho=1$ and flatness (R1) hold identically.
2. **Equations.** All quantities are evaluated in arb ball arithmetic at 160 bits:
   * the 3900 $p_{L,k}$;
   * $M_3$, $Y$;
   * $E_3=m_3-\frac65(1+M_3)$, $E_4=m_4-\frac1{250}(24+96M_3+96Y+\frac{96}{13})$;
   * $v_{Ac}=\frac1{25}\sum_w\operatorname{tr}(A_w\rho)^3$ by Lemma 1(iv), with $A_w=D_{-2w}\Pi$ assembled from exact fifth roots of unity;
   * the analytic $3\times3$ Jacobian of $F=(E_3,E_4,v_{Ac}-M_3)$ in $(s,t,q)$.
3. **Krawczyk.** Take an exact dyadic centre $c$ and the box $X=c+[-2^{-60},2^{-60}]^3$. The script checks:
   * $|F(c)|\le2.8\cdot10^{-35}$;
   * the exact dyadic preconditioner $Y$ has $\det Y\neq0$;
   * every row of $I-YJ(X)$ has norm $\le3\cdot10^{-14}<1$;
   * $K(X)\subset\operatorname{int}X$.

   By the Krawczyk–Moore theorem (R. Krawczyk, Computing 4 (1969) 187–201; R. E. Moore, SIAM J. Numer. Anal. 14 (1977) 611–615), $F$ has a unique zero in $X$.
4. **Enclosures over $X$.** Over the whole box: every $p_{L,k}\ge4.676\cdot10^{-4}$, $v_A>1$, $\operatorname{tr}\rho^3<1$, and $\sum p=156$ to 15 digits (a sanity check).

The data are obtained by numerical continuation (`continue.py`, problem B). It starts at the c13 witness, where $v_{Ac}-M_3=-0.047$, and moves to $v_{Ac}-M_3=0$ along a max-margin path; the margin stays positive throughout. $\square$

**What Theorem W closes.** (R1)–(R4) plus (R5c) admits a positive non-pure witness. Hence no infeasibility proof can use only these constraints: the "(R5c)-only" route is closed. As Proposition 2 predicts, the witness has $v_A\ge M_3$, and in fact $v_A=1.897$.

### Lemma 3 (the witnesses violate a linear necessary condition)

For every density operator $\sigma$ and every $w$, $-1\le\operatorname{tr}\sigma A_w\le1$, because $A_w$ has spectrum $\{\pm1\}$ by Lemma 1(i). Under (R2), the lower bound is automatic by Lemma 1(iii). The upper bound
$$\textbf{(R6)}\qquad f(w)=\operatorname{tr}\rho A_w\le1\quad\Longleftrightarrow\quad\sum_{L}p_L(w)\le12\qquad(w\in\mathbb F_5^4)$$
is a family of 625 **linear** constraints, necessary for SIC fiducials and absent from (R1)–(R4).

If (R1) and (R6) hold, then $f\in[-1,1]$, so $f^3\le f^2$ and $v_A=\frac1{25}\sum f^3\le\frac1{25}\sum f^2=1$ by Lemma 1(ii). Therefore the certified $v_A>1$ of Theorem W implies $\max_wf(w)>1$: **the Theorem W witness violates (R6)**. Numerically the violation is at $w=0$, with $f(0)\approx3.56$.

The c13 Theorem D witness likewise has $f(0)=\operatorname{tr}\rho\Pi\approx3.65$ and $v_A\approx2.03$. These are float values at $\theta_0$ of `aletheia_c13-stab-moments_linecons_data.json`, printed in `certify.out` Part 2. Since c13 certified a box around $\theta_0$ of tiny radius, the violation of (R6) carries over to the certified c13 solution, but this round does not interval-certify it. Both witnesses are perturbations of the "all phases aligned" region, where $f(0)=(1+\sum_{z\ne0}\operatorname{Re}d(z))/25$ is large.

**Remark (positivity is the whole problem).** By c13 Theorem C′(ii), (R1) together with $\rho\succeq0$ is already equivalent to SIC existence. Every family $\{\operatorname{tr}\rho Q\ge0:\ Q\succeq0\}$ is therefore a valid relaxation:
* (R2) uses $Q=\Pi_{L,k}$;
* (R6) uses $Q=\frac12(I-A_w)$, a rank-12 projector.

The finding of this round is that the cubic orbit identities are not the binding missing information. The witnesses so far fail an elementary **linear** positivity test.

## 5. Numerical status of the remaining branches (no claims)

All runs use the float model of `search.py`, which is cross-checked by its selftest:
* class values against direct permutation sums: $2.8\cdot10^{-15}$;
* (B$_\rho$): $4.7\cdot10^{-16}$;
* gradients: $1.7\cdot10^{-10}$.

Each run maximizes the margin $\tau$ subject to $p_{L,k}\ge\tau$ (and, in `parity.py`, $(1-f(w))/25\ge\tau$), with the equalities imposed exactly. A feasible point of the true system has $\tau\ge0$.

| system | runs | best margin found | remarks |
|---|---|---|---|
| (R1)–(R4)+(R5) [problem A] | SLSQP from c13 witness and seeds 1, 2 (`search.py`); penalty continuation, 2 starts (`search2.py`); continuation in $\delta=v_A-M_3$ from 1.865 to 0 (`continue.py`) | $\min p\approx-0.025$ to $-0.030$ | Along the continuation the margin turns negative at the first step and decreases monotonically ($-0.016$ at $\delta=0.93$); the path then loses the equalities. The penalty method stalls at $E_3\approx-0.02$. |
| (R1)–(R4)+(R5c)+$v_A\le1$ | `search.py`, `search2.py`, 4 starts | $\min p\approx-0.026$ | The bound $v_A\le1$ is active at every stall. |
| (R1)–(R4)+(R6) | `parity.py` mode N: 6 starts (c13, seeds 1–5), plus 2 resumed runs (c13, seed 1) | $-0.039$ (seed 2, 1500 it). Converged local optima: $-0.045$ (seed 4), $-0.051$ (c13), $-0.069$ (seed 1). | SLSQP terminates "successfully" at local optima with negative margin. At the end points, $\min p\in[-0.033,-0.021]$, $\max f\in[1.97,2.91]$ and $v_A\in[0.90,1.26]$. |
| (R1)–(R4)+(R5c)+(R6) | `parity.py` mode B, from Theorem W point | $-0.062$ (250 it). Resumed: $-0.059$, converged ($\min p=-0.027$, $\max f=2.47$). | local optimum |
| (R1)–(R4)+(R5)+(R6) | `parity.py` mode A, seed 1 / c13 (250 it) | $-0.367$ (equality residual $2.4\cdot10^{-2}$) / $-0.627$ (residual $0.6$) | The equalities are not even restored. A resumed 1500-iteration run was stopped by hand after 1131 s CPU (over budget), with no output. |

**Interpretation (heuristic).** In every case the search fails to reach $\tau\ge0$ whenever $v_A\le1$ is imposed, either directly or through (R5) (where $v_A=M_3<1$) or (R6). Theorem W and c13 Theorem D find feasible points only in the region $v_A\approx1.9$–$2.0$, i.e. $f(0)\gg1$. This is consistent with the conjecture below, but local optimization over a 312-dimensional torus is no evidence of global infeasibility.

**Conjecture 4 (open).** (R1)–(R4)+(R6) is infeasible.

If true, this would prove that no $\mathbb F_5^2$ SIC exists, because every constraint is necessary for a fiducial. That would give $P>1/13$ strictly for every state, and then $\min P>1/13$ by compactness. The conjecture is plausible only if the F$_5^2$ SIC does not exist; it would contradict an existing SIC. I have no certificate for it.

## 6. Gap analysis

* **Proved:**
  * the full requested system ⟺ SIC existence (Theorem 1), so neither (a) nor (b) is reachable for it without solving the open problem;
  * the reduction of the cubic orbit constraints to two scalars with $E_A+2E_{Ac}\ge0$ (Proposition 2);
  * the parity calculus (Lemma 1);
  * the certified feasibility of the (R5c) branch (Theorem W);
  * the fact that all known witnesses violate the linear condition (R6) (Lemma 3).
* **Not proved:** infeasibility of the (R5) branch; infeasibility of anything with (R6). Therefore there is no strict gap and no $\varepsilon$, and $\texttt{proven\_L}=1/13$ is unchanged.
* **What would close the gap:**
  1. *An infeasibility certificate for (R1)–(R4)+(R6) or (R1)–(R4)+(R5).* The variables are 312 phases. Earlier global convex/SOS/Macaulay relaxations up to degree 12 are recorded dead ends. A new certificate would have to exploit the linear structure of (R2)+(R6): $p\ge0$ and $\sum_Lp_L(w)\le12$ cut out a polytope in the 3900 stabilizer probabilities. One would combine its facets with (R3)/(R4) treated as power-sum identities. A first test is whether the following already conflict with (R3)/(R4) via power-mean bounds:
   * the polytope given by (R2), (R6), $\sum_kp_{L,k}=1$ and the linear compatibility relations (each $d(z)$, $z\ne0$, is shared by 6 Lagrangians);
   * the flatness identities $\sum_kp_{L,k}^2=\frac1{25}(1+\frac{24}{26})=\frac1{13}$ for every $L$.

   This was **not** attempted here.
  2. *If the conjecture is false*, an interval-certified witness of (R1)–(R4)+(R6) (and +(R5)/(R5c)). This would close the stabilizer-moment route for good: the remaining information would then lie in non-linear PSD tests (minors), which is the SIC problem itself by Theorem C′(ii).
  3. *A quantitative $\varepsilon$.* This requires a certified dual for an infeasible version with explicit slack, e.g. a Positivstellensatz-type identity $\sum_i\lambda_ip_i+\sum_w\mu_w(1-f(w))+\dots=-\varepsilon<0$ valid on (R1), together with a Łojasiewicz/compactness constant linking $P-1/13$ to the constraint violations. Nothing in this round provides one.

## 7. Files

All files are under `analysis/`. The cited outputs are the `.out` files.

* `aletheia_c14-r5-cubic_search.py`: float model, selftest, SLSQP for problems A/B. Output: `…_search.out`. Only the log of run A 2 was retained; that run took 774 s CPU, over the per-script target, and is diagnostic only. The end states of all runs are in `…_search_<P>_<seed>.json`.
* `aletheia_c14-r5-cubic_search2.py`: penalty / soft-min continuation. Output: `…_search2.out`.
* `aletheia_c14-r5-cubic_continue.py`: max-margin continuation in $\delta$. Outputs: `…_continue_A.out`, `…_continue_B.out`, plus JSON.
* `aletheia_c14-r5-cubic_certify.py`: **rigorous** certificate for Theorem W. Outputs: `…_certify.out`, `…_certify_data.json`.
* `aletheia_c14-r5-cubic_parity.py`: searches with (R6). Output: `…_parity.out`.
