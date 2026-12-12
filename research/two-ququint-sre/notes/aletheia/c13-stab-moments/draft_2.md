# c13 — Clifford stabilizer moments ($t=3,4$) versus an $\mathbb F_5^2$ SIC: draft 2

**Generator verdict.** The route does **not** exclude an $\mathbb F_5^2$ SIC, and nothing here gives a global $L>1/13$. The global bound remains $P\ge1/13$.

**Changes from draft 1 (responding to review_1).**
1. §2 is reworded: the class column lists *representatives* of $S_t\times S_t$ orbits, not properties of every element (issue 1).
2. The claim that $M_3,Y$ are "free" for a SIC is withdrawn. It is replaced by a proved, correctly scoped non-forcing statement, Remark 3.1 (issue 2). The unproved claim about $t=5,6$ is removed.
3. **New main negative result, Theorem D.** This supersedes draft 1's Proposition D, which only covered the decoupled system and whose witness fails the summed incidence constraints (issue 3). The *line-consistent* relaxation is now shown to be feasible, by interval arithmetic. It imposes all of the following:
   * one flat Hermitian operator;
   * all 3900 stabilizer probabilities $\ge0$;
   * the exact $t=3,4$ GNW identities with the line-local class values.
4. Theorem C is restated with the line-local $M_3$ and an explicit formula: $\operatorname{tr}\rho^3=1+\tfrac12(3M_3-V)$. It is no longer transported to B′ (issue 4). The wording about "no finite check" is corrected.
5. New plane-separable form of the identities (Theorem S).
6. Reproducibility fixes (issue 5): `flat.py` now prints exact fractions.
7. Normalization fix in `identify.py`, rigorous maximality of $\max\sum p^3$, and D′ relabelled as heuristic (issue 6).
8. Proposition E and §8 are rescoped (issue 7).

---

## 0. Status table

| # | Statement | Status |
|---|---|---|
| A | $\Sigma_{3,3}(\mathbb F_5)$ has 12 elements in 2 $S_3\times S_3$ orbits. $\Sigma_{4,4}$ has 312 elements in 5 orbits, of sizes $24,96,96,24,72$. Householder/CSS lemma. Pure-state orbit values: $1,M_3,Y,P,C$. | **Proved** (hand proof + exact enumeration, scripts 1, 2, 4A) |
| B | For pure $\psi$: $m_3=\tfrac65(1+M_3)$ and $m_4=\tfrac1{250}(24+96M_3+96Y+24P+72C)$. For a SIC, $P=C=1/13$. | **Proved** |
| B.1 | $M_3,Y$ are not determined by flatness together with stabilizer positivity (Remark 3.1 and Theorem D). Whether they vary over actual SIC fiducials is unknown, since none is known to exist. | **Proved** (as scoped) |
| B′ | Isotropic-triangle form of the $t=3$ identity (74 880 terms) | **Proved** |
| S | Plane-separable form: $\sum_LG_3(p_L)=\tfrac{156}{125}$ and $\sum_LG_4(p_L)=\tfrac{444}{3125}$ for every pure state, with $G_t$ a function of the single distribution $p_L$ | **Proved** (float check, script 5b Part 0) |
| C′ | Let $\rho$ be flat, Hermitian, trace one, and satisfy the $t=3$ identity (R3). Then $\operatorname{tr}\rho^3=1+\tfrac12(3M_3-V)$, where $V$ is the sum of the three non-Householder class-1 values. Hence $\rho$ is a SIC projector iff $V=3M_3$. | **Proved** |
| L | Line-local formulas for $M_3$, $Y$, $\sum_\ell\lVert\pi_\ell\rVert_3^3$, $\sum_\ell\lVert\pi_\ell\rVert_4^4$. For **every** flat Hermitian $d$ (in particular for a SIC): $M_3\in\tfrac1{25}\pm\tfrac{24}{25\sqrt{26}}$, $Y\in[\tfrac1{325},\tfrac1{13}]$, and $\lvert\sigma\rvert-1\le\omega\le1$. | **Proved** |
| **D** | **The line-consistent relaxation (R1)–(R4) is feasible.** There is a flat Hermitian trace-one $\rho$ with all 3900 stabilizer probabilities $\ge0.00073$ that satisfies both GNW identities exactly. | **Proved** (interval Krawczyk, script 5b) |
| D0 | Draft 1's decoupled system is feasible; it is **superseded** by D and is weaker than Theorem S | Proved, weak |
| D′ | $\min_{p\text{ flat}}\sum(p^4-\tfrac8{25}p^3)\approx-0.001644$ | **Heuristic** (multistart SLSQP) |
| M | $\max_{p\text{ flat}}\sum p^3=(49+276/\sqrt{26})/8125$, attained by c12 Example 4.2 | **Proved** |
| E | No spherical SOS certificate of the stated format and degree excludes a SIC | **Conditional** on the conference 9/10 functional $F$ |
| — | Nonexistence of an $\mathbb F_5^2$ SIC, or any global $L>1/13$ | **Not proved** |

---

## 1. Conventions

These are unchanged from draft 1.

**Single ququint.**
* $X|x\rangle=|x+1\rangle$ and $Z|x\rangle=\omega^x|x\rangle$, with $\omega=e^{2\pi i/5}$.
* $D_{a,b}=\omega^{3ab}X^aZ^b$.

**Two ququints.**
* For $z=(a_1,a_2,b_1,b_2)\in\mathbb F_5^4$, $D_z=D_{a_1,b_1}\otimes D_{a_2,b_2}$.
* $D_zD_w=\omega^{3[z,w]}D_{z+w}$ and $D_{-z}=D_z^\dagger$.

**State data.**
* $d(z)=\operatorname{tr}\rho D_z$.
* For an operator $\rho$, $\rho=\frac1{25}\sum_zd(z)D_z^\dagger$.
* $\rho$ is Hermitian iff $d(-z)=\overline{d(z)}$, and $\operatorname{tr}\rho=d(0)$.
* **Flat** means $d(0)=1$, $d(-z)=\overline{d(z)}$, and $|d(z)|=r=1/\sqrt{26}$ for $z\ne0$. A SIC fiducial is a pure state with flat $d$.

**Geometry.**
* There are 156 projective points ("lines" $\ell=\langle z\rangle$) and 156 Lagrangian planes $L$.
* Each line lies in 6 Lagrangians and each Lagrangian contains 6 lines. Both counts are elementary: the Lagrangians through $\ell$ correspond to the 6 points of the projective line $\mathbb P(\ell^\perp/\ell)$, and $(5^2-1)/(5-1)=6$.
* $|\mathrm{Sp}(4,5)|=9{,}360{,}000$; the order $4{,}680{,}000$ quoted in the task is that of $\mathrm{PSp}(4,5)$.

**Stabilizer projectors.**
* $\Pi_{L,k}=\frac1{25}\sum_{z\in L}\omega^{[k,z]}D_z$, for $k\in\mathbb F_5^4/L$.
* This is a rank-one projector: $z\mapsto\omega^{[k,z]}D_z$ is a unitary representation of $L$, and $\operatorname{tr}D_z=0$ for $z\ne0$.
* The 3900 projectors $\Pi_{L,k}$ are exactly the stabilizer states.
* $p_L(k)=\operatorname{tr}\rho\Pi_{L,k}=\frac1{25}\sum_{z\in L}\omega^{[k,z]}d(z)$, so $d|_L$ is the Fourier transform of $p_L$.

**Moments, commutant and line distributions.**
* $m_t=\sum_{L,k}p_L(k)^t$, and $R(T)=r(T)^{\otimes2}$ as in GNW.
* $\pi_\ell$ is the 5-outcome line distribution.

---

## 2. Theorem A — the commutant orbits and their pure-state values

Cited facts from GNW (Gross–Nezami–Walter, CMP 385 (2021) 1325–1393, arXiv:1712.08628) are as in draft 1:
* Lemma 4.3;
* Theorem 4.8: $|\Sigma_{t,t}(d)|=\prod_{k=0}^{t-2}(d^k+1)$;
* Theorem 5.3 with $Z_{n,d,t}=d^n\prod_{k=0}^{t-2}(d^k+d^n)$, so $3900/Z=1/5$ for $t=3$ and $1/250$ for $t=4$.

Lemma 4.5 (linear independence, which needs $n\ge t-1$) is not used. Theorem 5.3 has no such restriction.

**Enumeration** (script 1, exact). $\Sigma_{3,3}$ consists of:
* the 6 permutations;
* the 6 elements $A\pi$, $\pi\in S_3$, with $A=4J-I=\tfrac23J-I$ (the "anti-identity").

Since $A$ commutes with permutations, these 6 form one $S_3\times S_3$ orbit.

**Householder versus non-Householder elements.** With $O_k$ as in Lemma A.1:
* $A\tau=O_k$ for the three transpositions $\tau$, with $k$ ranging over the permutations of $(1,1,3)$. These are the **Householder** elements.
* $A$, $Ac$ and $Ac^2$ ($c$ a 3-cycle) are not reflections. For example, $A=-O_{\mathbf1}$ has a 1-dimensional fixed space.

$\Sigma_{4,4}$ splits into five $S_4\times S_4$ orbits, of sizes $24,96,96,24,72$:

| orbit | size | **representative** |
|---|---|---|
| 0 | 24 | identity |
| 1 | 96 | $A\oplus1$ |
| 2 | 96 | reflection $O_k$, $k=(1,1,1,2)$ |
| 3 | 24 | $3J-I$ |
| 4 | 72 | CSS code with defect $N=\langle(1,2,3,4)\rangle$ |

The column records one representative per orbit. For example:
* other elements of orbit 2 need not be reflections (review_1 exhibits one with 25 fixed vectors);
* permuting coordinates moves the CSS defect lines.

**Lemma A.1 (Householder/CSS).** Let $k\in\mathbb F_5^t\setminus0$ with $\mathbf1\cdot k=0$. Then
$$
\sum_{z\in\mathbb F_5^2}\bigotimes_iD_{k_iz}=5\,r(T_k),
$$
where $T_k$ is either:
* the graph of $O_k=I-2q(k)^{-1}kk^{\mathsf T}$, if $q(k)=k\cdot k\neq0$; or
* the CSS code $\{(x+ak,x):k\cdot x=0\}$, if $q(k)=0$.

In both cases $T_k\in\Sigma_{t,t}$. (The proof is as in draft 1; exact check for all admissible $k$ in script 4A.)

**Corollary A.2.** For **every** operator $\rho$ on two ququints,
$$
\operatorname{tr}R(T_k)\rho^{\otimes t}=\frac1{25}\sum_{z\in\mathbb F_5^4}\prod_id(k_iz).
$$
For the representatives above this gives:
* $M_3=\frac1{25}\sum_zd(z)^2d(3z)$ (orbit 1, $k=(1,1,3)$ or $(1,1,3,0)$);
* $Y=\frac1{25}\sum_zd(z)^3d(2z)$;
* $P=\frac1{25}\sum|d|^4$;
* $C=\frac1{25}\sum|d(z)|^2|d(2z)|^2$.

For **pure** $\psi$, $R(\pi)$ fixes $|\psi^{\otimes t}\rangle$ from both sides, so $\langle R(T)\rangle$ is constant on $S_t\times S_t$ orbits. These are then the orbit values.

**Lemma A.3 (anti-identity value).** For every operator $\rho$,
$$
v_A(\rho):=\operatorname{tr}R(A)\rho^{\otimes3}=\frac1{625}\sum_{z_1+z_2+z_3=0}d(z_1)d(z_2)d(z_3),
$$
where the sum runs over **all** zero-sum triples in $\mathbb F_5^4$, including those with $[z_1,z_2]\ne0$.

*Proof.* Script 2, identity (A2): $\sum_{z_1+z_2+z_3=0}D_{z_1}\otimes D_{z_2}\otimes D_{z_3}=25\,r(A)$ on one ququint, verified exactly in $\mathbb Z[\omega]$. Tensor two copies and take the trace against $\rho^{\otimes3}$. Script 5b Part 2 confirms numerically that this matches a direct evaluation of $\operatorname{tr}R(A)\rho^{\otimes3}$. $\square$

The normalization in the `identify.py` docstring is now corrected to $P=\frac1{25}\sum_wt_w^4$, in agreement with (A3) and with the Hankel computation.

---

## 3. Theorem B — the moment identities

For pure $\psi$:
$$
m_3=\tfrac65(1+M_3),\qquad m_4=\tfrac1{250}(24+96M_3+96Y+24P+72C).\tag{B}
$$
This follows from GNW Theorem 5.3 with the orbit sizes and values above. For a stabilizer state, $m_3=12/5$ and $m_4=156/125$.

For a SIC, $P=C=(1+624r^4)/25=1/13$.

**General Hermitian $\rho$** (GNW is an operator identity, so contracting with $\rho^{\otimes3}$ is legitimate):
$$
m_3(\rho)=\tfrac15\Big[(\operatorname{tr}\rho)^3+3\operatorname{tr}\rho\operatorname{tr}\rho^2+2\operatorname{tr}\rho^3+3M_3(\rho)+V(\rho)\Big],\qquad V:=v_A+v_{Ac}+v_{Ac^2}.\tag{B$_\rho$}
$$
Here the three Householder elements contribute $3M_3$ by Corollary A.2, since $M_3$ is symmetric in the order of $k$. The other three contribute $V$. Script 5b Part 2 checks (B$_\rho$) numerically on the witness of Theorem D, to $10^{-10}$.

**Remark 3.1 (non-forcing; scope corrected).** Flatness plus nonnegativity of the 3900 stabilizer probabilities does not determine $M_3$ or $Y$. The following example is from review_1.
* Take $d(0)=1$, $d(z)=r$ for $z\neq0$, except $d(\pm z_0)=\pm ir$ on one antipodal pair.
* Every $p_L(k)$ stays $\ge(1-r)/25-4r/25>0$, because $5r<1$.
* On the line $\langle z_0\rangle$, $(\cos u,\cos v)$ changes from $(1,1)$ to $(-1,0)$. So $M_3$ and $Y$ change (Prop. 5.2).

Theorem D gives a much stronger version of this, consistent with the identities. Neither statement concerns actual SIC fiducials: their solution set is unknown, possibly empty. The draft-1 claim that "$M_3,Y$ are free for a SIC" is **withdrawn**.

**Theorem B′ (isotropic triangles).** For pure $\psi$,
$$
I:=\sum_{\substack{z_1,z_2\text{ indep.}\\ [z_1,z_2]=0}}d(z_1)d(z_2)d(-z_1-z_2)=180+300M_3.
$$
The proof is as in draft 1.

---

## 4. Theorem S — plane-separable form

For a function $p$ on an $\mathbb F_5$-plane with $\sum p=1$, write $\hat p(z)=\sum_kp(k)\overline{\chi_k(z)}$ in any frame. Define
$$
S_3(p)=\sum_{z\ne0}\hat p(z)^2\hat p(3z),\qquad
S_Y(p)=\sum_{z\ne0}\hat p(z)^3\hat p(2z),
$$
$$
S_P(p)=\sum_{z\ne0}|\hat p(z)|^4,\qquad
S_C(p)=\sum_{z\ne0}|\hat p(z)|^2|\hat p(2z)|^2.
$$
These depend only on $p$. They do not depend on the choice of frame (linear coordinates and character labelling): a change of linear coordinates permutes the nonzero frequencies compatibly with scalar multiplication, and translating the labels multiplies $\hat p(z)$ by a character, which cancels in each product because the frequencies in it sum to $0$.

Set
$$
G_3(p)=\sum_kp(k)^3-\tfrac1{125}S_3(p),\qquad
G_4(p)=\sum_kp(k)^4-\tfrac1{3125}\big(8S_3+8S_Y+2S_P+6S_C\big)(p).
$$

**Theorem S.** For every pure $\psi$,
$$
\sum_LG_3(p_L)=\tfrac{156}{125},\qquad \sum_LG_4(p_L)=\tfrac{444}{3125}.
$$
For an $\mathbb F_5^2$ SIC, where $S_P=S_C=6/169$, the second identity becomes
$$
\frac1{156}\sum_L\Big[\sum_kp_L(k)^4-\tfrac8{3125}(S_3+S_Y)(p_L)\Big]=\frac{529}{528125}.
$$

*Proof.*
1. $\hat p_L=d|_L$, and every $z\ne0$ lies in exactly 6 Lagrangians. Hence $\sum_LS_3(p_L)=6(25M_3-1)$, and similarly for $Y,P,C$.
2. Substitute into (B):
   * $m_3=\frac65+\frac6{125}+\frac1{125}\sum_LS_3(p_L)$;
   * $m_4=\frac{444}{3125}+\frac1{3125}\sum_L(8S_3+8S_Y+2S_P+6S_C)(p_L)$, because $(24+288/25)/250=444/3125$ and $(96,96,24,72)/37500=(8,8,2,6)/3125$.
3. For a SIC, $S_P=S_C=24/676=6/169$, and $\frac{444}{3125\cdot156}+\frac{48}{169\cdot3125}=\frac{529}{528125}$.

$\square$ (Script 5b Part 0 recomputes $G_3,G_4$ from each $p_L$ alone, by inverse Fourier transform, for random pure states: residual $<10^{-15}$.)

**Consequence.** At $t\le4$, the GNW identities couple the 156 Lagrangians **only additively**. Every cross-plane interaction must therefore come from the fact that the planes share the data $d|_\ell$ on common lines.

Draft 1's decoupled witness ($p_L\equiv p^*$ for all $L$) violates Theorem S: it has $\sum_LG_t(p^*)\ne$ target. This is the content of review_1 issue 3: interval differences $\approx+0.0098$ in $M_3$ and $\approx-0.0080$ in $Y$.

---

## 5. Line-local structure (Prop. 5.1, 5.2) — unchanged, scope noted

**Proposition 5.1** (unchanged from draft 1). For pure $\psi$:
$$
\sum_\ell\|\pi_\ell\|_3^3=9+3M_3,\qquad
\sum_\ell\|\pi_\ell\|_4^4=\tfrac1{125}(275+300M_3+100Y+75P+150C).
$$

**Proposition 5.2.** Let $d$ be flat and Hermitian; it need not be pure. Then
$$
M_3=\tfrac1{25}\Big[1+2r^3\sum_\ell(\cos u_\ell+\cos v_\ell)\Big],\qquad
Y=\tfrac1{25}\Big[1+4r^4\sum_\ell\cos u_\ell\cos v_\ell\Big].
$$
Hence
$$
M_3\in\Big[\tfrac1{25}-\tfrac{24}{25\sqrt{26}},\ \tfrac1{25}+\tfrac{24}{25\sqrt{26}}\Big],\qquad
Y\in\big[\tfrac1{325},\tfrac1{13}\big],\qquad
|\sigma|-1\le\omega\le1.
$$
The proof is as in draft 1, and uses only $|d|=r$ and Hermiticity.

So these are SIC necessary conditions, but they are **automatically satisfied** by every flat Hermitian $d$, and in particular by the witness of Theorem D.

---

## 6. Theorem D — the line-consistent relaxation is feasible (main new result)

**The relaxation.** Consider the following conditions on an operator $\rho$, i.e. on $d$:
* **(R1)** $\rho$ is Hermitian with $\operatorname{tr}\rho=1$ and flat.
* **(R2)** $p_L(k)=\operatorname{tr}\rho\Pi_{L,k}\ge0$ for all 3900 stabilizer projectors.
* **(R3)** $\sum_{L,k}p_L(k)^3=\tfrac65(1+M_3)$.
* **(R4)** $\sum_{L,k}p_L(k)^4=\tfrac1{250}(24+96M_3+96Y+24P+72C)$.

In (R3) and (R4), $M_3$ and $Y$ are the line-local values of Corollary A.2, and $P=C=1/13$ by (R1).

Every $\mathbb F_5^2$ SIC fiducial satisfies (R1)–(R4), by Theorem B. Theorem S is a consequence of (R3)–(R4).

The conditions (R1)–(R4) contain *all* of the information listed in the route:
* 156 flat distributions;
* all 3900 positivity constraints;
* the shared line data, since all $p_L$ come from one operator;
* both forced moment identities;
* every line constraint of §5.

**Theorem D.** (R1)–(R4) has a solution with $\min_{L,k}p_L(k)\ge0.000733$.

*Proof (script 5b, `analysis/aletheia_c13-stab-moments_linecons.py`).*
1. **Parametrization.** Write $d(jz_\ell)=re^{i\theta_{\ell,j}}$ with $\theta_{\ell,4}=-\theta_{\ell,1}$ and $\theta_{\ell,3}=-\theta_{\ell,2}$. Then (R1) holds exactly for every real $\theta\in\mathbb R^{312}$.
2. **Two-parameter family.** Set $\theta=\theta_0+s\,u_1+t\,u_2$. Here:
   * $\theta_0$ is given by dyadic rationals (numerators over $2^{40}$);
   * $u_1,u_2$ are dyadic (over $2^{20}$);
   * all three are stored in `analysis/aletheia_c13-stab-moments_linecons_data.json`, produced by the numerical search script 5a.
3. **Equations.** Let $E_3(s,t)$ and $E_4(s,t)$ be the (R3) and (R4) residuals. Both are real-analytic. They are evaluated in mpmath interval arithmetic (113 bits) through the exact formulas:
   * $p_L(k)=\frac1{25}\big(1+r\sum_{z\in L\setminus0}\cos(\theta_z+2\pi[k,z]/5)\big)$;
   * $M_3=\frac{1}{25}(1+r^3\sum_{z\ne0}\cos(2\theta_z+\theta_{3z}))$;
   * $Y=\frac1{25}(1+r^4\sum_{z\ne0}\cos(3\theta_z+\theta_{2z}))$.

   Their exact partial derivatives are evaluated the same way.
4. **Krawczyk inclusion.** Let $c$ be the dyadic centre (Newton, $|E|\sim10^{-33}$) and $X=c+[-2^{-70},2^{-70}]^2$. Let $Y$ be an exact dyadic preconditioner with $\det Y\approx16726.6\neq0$. Then
$$
K(X)=c-Y E(c)+(I-YJ(X))(X-c)\subset\operatorname{int}X.
$$
   The row norms of $I-YJ(X)$ are $<5\cdot10^{-20}$. By the Krawczyk–Moore existence and uniqueness theorem (R. Krawczyk, *Computing* 4 (1969); R. E. Moore, *SIAM J. Numer. Anal.* 14 (1977); see Neumaier, *Interval Methods for Systems of Equations*, CUP 1990, §5.1), $E$ has a unique zero $(s^*,t^*)\in X$.
5. **Positivity.** Over all of $X$, the interval lower bounds of all 3900 $p_L(k)$ are $\ge0.0007330453$. The minimum is attained at row 2421. As a sanity check, $\sum p\in156\pm5\cdot10^{-23}$.

$\square$

**Diagnostics** (float, not claims; script 5b Part 2), for the witness $\rho^*$:
* $\operatorname{tr}\rho^{*2}=1$, but $\operatorname{tr}\rho^{*3}\approx0.1146$ and $\lambda_{\min}\approx-0.306$, so $\rho^*$ is far from PSD;
* $M_3\approx0.1637$ and $Y\approx0.0535$;
* the class-1 values are $v_A\approx2.0289$, $v_{Ac}=v_{Ac^2}\approx0.1166$, and the three Householder values are $M_3$.

The 3900 probabilities lie in $[0.00073,0.2194]$.

**Interpretation.** The $t=3,4$ stabilizer-moment route, in the form posed for this round, cannot produce a contradiction. This holds even when the moment problems for the 156 flat distributions are coupled exactly through their common line data and all positivity constraints are kept. The numerically found margin is small ($7\times10^{-4}$, against a typical probability of $1/25$). Of six local searches, three ended with negative margin, so the feasible region appears thin, but it is nonempty.

**Proposition D0 (draft 1, superseded).** Draft 1's $p^*$ satisfies the *decoupled* system, in which $M_3$ and $Y$ are scalars constrained only by Prop. 5.2. It does **not** satisfy Theorem S. Indeed $\sum_LG_3(p^*)=\tfrac{156}{125}+\tfrac65(M_3^F-M_3^{\rm inf})$, where $M_3^{\rm inf}=(1+26S_3(p^*))/25$ is the value implied by its own Fourier data, and review_1 certifies $M_3^{\rm inf}-M_3^F\in(0.00980,0.00981)$. The certificate stands as stated in review_1: the exact rational phases are now printed by `flat.py`, and the contraction and preconditioner checks are in `analysis/aletheia_c13-stab-moments_review.py`. It is retained only for the record.

---

## 7. Theorem C′ — what exactly is missing

**Theorem C′.** Let $\rho$ satisfy (R1) and (R3). Then
$$
\operatorname{tr}\rho^3=1+\tfrac12\big(3M_3(\rho)-V(\rho)\big),\qquad V=v_A+v_{Ac}+v_{Ac^2},
$$
and the following are equivalent:
* (i) $\rho=|\psi\rangle\langle\psi|$ with $\psi$ an $\mathbb F_5^2$ SIC fiducial;
* (ii) $\rho\succeq0$;
* (iii) $V(\rho)=3M_3(\rho)$.

*Proof.*
1. **The formula.** Flatness gives $\operatorname{tr}\rho^2=\frac1{25}\sum|d|^2=1$. Equate (B$_\rho$) with (R3): $4+2\operatorname{tr}\rho^3+3M_3+V=6+6M_3$.
2. **(iii)$\Leftrightarrow\operatorname{tr}\rho^3=1$.** This is immediate from the formula.
3. **$\operatorname{tr}\rho^3=1\Leftrightarrow$(i).** The eigenvalues satisfy $\sum\lambda_i^2=1$, so $|\lambda_i|\le1$ and $1-\operatorname{tr}\rho^3=\sum\lambda_i^2(1-\lambda_i)\ge0$. Equality holds iff every $\lambda_i\in\{0,1\}$, and with $\sum\lambda_i=1$ this means rank one. Conversely, a pure $\rho$ has $\operatorname{tr}\rho^3=1$.
4. **(ii)$\Leftrightarrow$(i).** A PSD $\rho$ with $\operatorname{tr}\rho=\operatorname{tr}\rho^2=1$ is rank one; the converse is clear.

$\square$

This replaces draft 1's Theorem C, which used the class average. The equivalence is **not** transported to the representative $M_3$ in B′.

**Where the remaining information lies.** Theorem D shows that (R1)–(R4) do not imply (iii). The witness has $V-3M_3\approx1.77$. A proof along these lines must use, in addition to (R1)–(R4), a constraint that genuinely sees $V$ or positive semidefiniteness. Examples:
* **(R5)** $v_A=M_3$, i.e.
$$
\sum_{z_1+z_2+z_3=0}d(z_1)d(z_2)d(z_3)=25\sum_zd(z)^2d(3z).
$$
  This is a necessary SIC condition by Lemma A.3 and orbit constancy. It involves the **non-isotropic** triples $[z_1,z_2]\neq0$, which are not functions of any single $p_L$.
* the analogous non-Householder $t=4$ identities;
* PSD minors of $\rho$.

The feasibility of (R1)–(R5) is **not tested** here.

Correction to draft 1: the full problem "(R1) and $\rho\succeq0$" is decidable in principle by real-algebraic methods (Tarski–Seidenberg; e.g. Basu–Pollack–Roy, *Algorithms in Real Algebraic Geometry*). The circularity only means that the moment identities do not *supply* a check, not that none exists. The 312 real variables put such methods far out of practical reach.

---

## 8. Flat-distribution extremal facts

**Proposition M (rigorous).** For every flat $p$ on $\mathbb F_5^2$,
$$
\sum p^3\le b^3+24a^3=\frac{49+276/\sqrt{26}}{8125}\approx0.0126927,
$$
where $a=(1-r)/25$ and $b=(1+24r)/25$. Equality holds for c12 Example 4.2, i.e. $p=b\,\delta_0+a(1-\delta_0)$.

*Proof.*
1. Flatness gives $p_k=\frac1{25}\big(1+\sum_{y\ne0}\hat p(y)\chi_y(k)\big)\le b$.
2. Hence $0\le\sum_k(b-p_k)(p_k-a)^2=(b+2a)\sum p^2-(2ab+a^2)\sum p+25a^2b-\sum p^3$.
3. Insert $\sum p=1$ and $\sum p^2=1/13$ to get the bound. Equality holds iff every $p_k\in\{a,b\}$, which is Example 4.2.
4. The closed form follows from $(1+24r)^3+24(1-r)^3=25+1800r^2+13800r^3$.

$\square$

**D′ (heuristic only).** Multistart SLSQP (400 starts, accepting runs with minimum entry $>-10^{-12}$, not filtering on `res.success`) gives $\min_{p\text{ flat}}\sum(p^4-\frac8{25}p^3)\approx-0.001644026$. This is not a proof of global optimality or of any symmetry of a minimizer.

The proved statement is the exact SOS bound $\ge-4471/2640625$ (`flat.py` Part 1), which yields $Y\ge Y_{\rm LP}=-24/1625$. This is superseded by $Y\ge1/325$ (Prop. 5.2). $Y_{\rm crit}\approx0.00519$ is heuristic and conditional.

---

## 9. Proposition E — degree barrier (conditional; rescoped)

**Hypothesis.** The conference 9/10 functional $F$ is as certified there:
* linear on $(6,6)$ forms;
* $F(N^6)=1$;
* nonnegative on $|g|^2$ for $g$ of bidegree $(6,0),(5,1),(4,2),(3,3)$ and conjugates;
* zero on the pin ideal in bidegree $(6,6)$.

Its existence is taken as a hypothesis from those certificates. It is not inferred from the four values computed in script 2.

**Proposition E.** Under the hypothesis, there is **no certificate of the following specific format**, homogenized to bidegree $(6,6)$:
$$
-1=\sum|g_j|^2+\sum p_L(k)\sum|h|^2+(\text{pin ideal})+(\text{GNW form identities}),
$$
with square factors of degree $\le6$.

This rules out certificates in that format and degree only. It does not refute any mathematical statement. A successful certificate could instead use higher-degree squares, or higher-degree multipliers of the existing constraints; it need not use higher-order GNW identities.

The proof is as in draft 1. The square used for $Y\ge1/325$, with $N=1$, is
$$
|d(z)^3+r^2\,\overline{d(2z)}|^2\equiv2r^6+2r^2\operatorname{Re}\,d(z)^3d(2z)
$$
modulo the pins. In homogeneous form it is $2r^6N^6+2r^2N^2\operatorname{Re}(\cdots)$.

---

## 10. Gap analysis

1. **What is proved negative.** By Theorem D, the stabilizer-moment route at $t\le4$, with every constraint it naturally produces, is consistent. The constraints are: flatness, 3900 positivity constraints, shared line data, both GNW identities with line-local values, and all line inequalities. No contradiction, and hence no qualitative or quantitative bound, can come from (R1)–(R4) alone. The c12 cyclic barrier is not the reason here: (R1)–(R4) are $\mathbb F_5^2$-specific, and they are simply too weak.
2. **What would close it.**
   * Show that (R1)–(R4) together with (R5) (or the non-Householder $t=4$ analogues, or a few PSD minors of $\rho$) is infeasible, by an exact certificate. By Theorem C′, adding $V=3M_3$ makes the system equivalent to the SIC problem. So the useful intermediate targets are single non-Householder identities such as (R5), which are strictly weaker than $V=3M_3$.
   * Quantitative stability would then require a robust version, bounding $\operatorname{dist}$ to feasibility in terms of $P-1/13$. Nothing of this kind is attempted here.
3. **Unforced moments.** For a SIC, only $P=C=1/13$ are forced. Nothing is claimed about $t=5,6$ class values.
4. **The near-tightness hint.** The small optimal positivity margin found (Theorem D, numerical) suggests that adding even one more valid constraint might make the relaxation infeasible. This is a heuristic observation only.

---

## 11. Scripts (all under `analysis/`, run from `research/two-ququint-sre` with `py`, single-threaded)

| script | content | arithmetic | CPU |
|---|---|---|---|
| `aletheia_c13-stab-moments_commutant.py` (+`.out`) | $\Sigma_{3,3},\Sigma_{4,4}$, orbits, Lemma A.1; GNW numeric check | exact / float | ≈200 s |
| `aletheia_c13-stab-moments_identify.py` (+`.out`) | (A1)–(A6) in $\mathbb Z[\omega]$; $F$ values. Docstring normalization of $P$ fixed. | exact | ≈150 s |
| `aletheia_c13-stab-moments_flat.py` (+`.out`, re-run) | Hankel, SOS bound (exact); D0 Krawczyk (now prints exact fractions); D′ (heuristic) | exact / interval / float | ≈22 s |
| `aletheia_c13-stab-moments_lines.py` (+`.out`) | Lemma A.1 all $k$; (B$_\rho$), Thm B′, Prop. 5.1 float checks | exact / float | ≈140 s |
| `aletheia_c13-stab-moments_review.py` (+`.out`) | review_1 independent D0 certificate and line-marginal mismatch | interval / exact | — |
| **`aletheia_c13-stab-moments_linecons_search.py`** (+`.out`) | 5a: SLSQP search for (R1)–(R4) with maximal margin; writes `…_linecons_data.json`. **No claim rests on it.** | float | ≈420 s |
| **`aletheia_c13-stab-moments_linecons.py`** (+`.out`) | 5b: Part 0 convention and Theorem S checks (float); Part 1 **Theorem D certificate** (interval Krawczyk + 3900 positivity bounds); Part 2 diagnostics, including (B$_\rho$) and class-1 values | float / **interval** | ≈55 s |

## 12. References

* D. Gross, S. Nezami, M. Walter, CMP 385 (2021) 1325–1393, arXiv:1712.08628. Cited: Lemma 4.3, Theorem 4.8, Definition 4.13, Theorem 4.21 / Eq. (4.21), Theorem 5.3.
* A. Neumaier, *Interval Methods for Systems of Equations*, CUP 1990, §5.1 (Krawczyk operator).
* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, Springer (decidability remark only).
* I. Bengtsson, M. Grassl, arXiv:2512.13201 (exact cyclic $\mathbb Z_{25}$ SICs; c12 barrier).
* Internal: c11 `draft_2.md`; c12 `draft_2.md` (Example 4.2); `notes/teams/conference_9.md`, `conference_10.md`; this round's `review_1.md`.
