# c13 — Clifford stabilizer moments ($t=3,4$) versus an $\mathbb F_5^2$ SIC: draft 1

**Generator verdict.** The route does not exclude an $\mathbb F_5^2$ SIC, and nothing here gives a global $L>1/13$.

What is proved:

* the exact $t=3,4$ Gross–Nezami–Walter (GNW) identities for two ququints;
* the explicit identification of every commutant class value;
* new **line-local** formulas and SIC necessary conditions for the two unforced quantities $M_3$ and $Y$;
* a **circularity theorem**: imposing the identities on the single operator that the 156 distributions determine is equivalent to purity, i.e. to the SIC problem itself;
* a rigorous **feasibility** result: the decoupled moment relaxation (156 flat, positive distributions with the forced moments) has a solution at the values of the known degree-12 pseudomoment.

The obstruction is pinned to a single item: the $t=3,4$ moments of the $p_L$ are **not forced** for a SIC, because they depend on $M_3$ and $Y$.

---

## 0. Status table

| # | Statement | Status |
|---|---|---|
| A | $\Sigma_{3,3}(\mathbb F_5)$ has 12 elements in 2 $S_3\times S_3$ classes. $\Sigma_{4,4}$ has 312 elements in 5 classes. The Householder/CSS lemma holds. Class values are $1, M_3, Y, P, C$. | **Proved** (hand proof + exact enumeration, scripts 1, 2, 4A) |
| B | For pure $\psi$: $m_3=\tfrac65(1+M_3)$ and $m_4=\tfrac1{250}(24+96M_3+96Y+24P+72C)$. For a SIC, $P=C=1/13$ while $M_3$ and $Y$ are free. | **Proved** (GNW Thm 5.3 + Thm A) |
| B′ | Isotropic-triangle form of the $t=3$ identity: $\sum_{z_1,z_2\ \text{indep.},\,[z_1,z_2]=0} d(z_1)d(z_2)d(-z_1-z_2)=180+300M_3$ | **Proved** (hand derivation; float check, script 4) |
| C | Circularity: for flat Hermitian $\rho$ with $\operatorname{tr}\rho=1$, the pure-state $t=3$ identity (with the class average $\bar M_3$) holds iff $\rho$ is pure, i.e. iff $\rho$ is a SIC projector | **Proved** |
| L | Line-local formulas for $M_3$, $Y$ and $\sum_\ell\|\pi_\ell\|_3^3$, $\sum_\ell\|\pi_\ell\|_4^4$. For a SIC: $M_3\in\tfrac1{25}\pm\tfrac{24}{25\sqrt{26}}$, $Y\in[\tfrac1{325},\tfrac1{13}]$, and the joint region $\lvert\sigma\rvert-1\le\omega\le1$. | **Proved** |
| D | There is a flat, strictly positive $p^*$ on $\mathbb F_5^2$ whose $\sum p^3$ and $\sum p^4$ equal the pseudomoment targets exactly. Hence the decoupled relaxation is feasible at $(M_3,Y)=(M_3^F,Y^F)$, which lies in the region of L. | **Proved** (interval Krawczyk, script 3 Part 2) |
| D′ | $\min_{p\ \text{flat}}\sum(p^4-\tfrac8{25}p^3)\approx-0.001644026$, so a SIC would need $Y\ge Y_{\rm crit}\approx0.00519$ | **Numerical only** (400 multistart SLSQP) |
| E | Every certificate using these identities, positivity of the $p_L$, and flatness, with square factors of degree $\le6$ in $(\psi,\bar\psi)$, cannot exclude a SIC | **Conditional** on the Round 9/10 certified functional $F$ |
| — | Nonexistence of an $\mathbb F_5^2$ SIC, or any global $L>1/13$ | **Not proved** |

---

## 1. Conventions

**Single ququint.**
* $X|x\rangle=|x+1\rangle$, $Z|x\rangle=\omega^x|x\rangle$ with $\omega=e^{2\pi i/5}$.
* $D_{a,b}=\omega^{3ab}X^aZ^b$; note $3=2^{-1}$ in $\mathbb F_5$.

**Two ququints.**
* For $z=(a_1,a_2,b_1,b_2)\in\mathbb F_5^4$, set $D_z=D_{a_1,b_1}\otimes D_{a_2,b_2}$.
* Then $D_zD_w=\omega^{3[z,w]}D_{z+w}$, where $[z,w]$ is the standard symplectic form.
* Hence $D_zD_w=D_{z+w}$ whenever $[z,w]=0$.

**State data.**
* $d(z)=\langle\psi|D_z|\psi\rangle=\operatorname{tr}\rho D_z$, with $|d(z)|=|c(z)|$ for the $c$ of the problem statement.
* $P=\frac1{25}\sum_z|d(z)|^4$.
* For pure $\psi$: $d(-z)=\overline{d(z)}$, $d(0)=1$, $\sum_z|d(z)|^2=25$.

**SIC.** An $\mathbb F_5^2$ SIC means $|d(z)|^2=r^2=1/26$ for all $z\neq0$.

**Geometry (generalized quadrangle $W(5)$).**
* There are 156 projective points $\ell=\langle z\rangle$ ("lines", i.e. cyclic subgroups) and 156 Lagrangian planes $L$.
* Each $\ell$ lies in 6 Lagrangians, and each $L$ contains 6 lines. Thus $L\setminus0=\bigsqcup_{\ell\subset L}(\ell\setminus0)$.
* $|\mathrm{Sp}(4,5)|=5^4(5^2-1)(5^4-1)=9{,}360{,}000$ (the order $4{,}680{,}000$ quoted in the task is that of $\mathrm{PSp}(4,5)$).
* There are $156\cdot25=3900$ stabilizer states.

**Stabilizer distributions.**
* $p_L(k)=|\langle S_{L,k}|\psi\rangle|^2=\frac1{25}\sum_{z\in L}\chi_k(z)d(z)$, for $k\in\mathbb F_5^4/L$.
* $\hat p_L=d|_L$ exactly, because $D|_L$ is a representation.
* Flatness of $p_L$ means $|\hat p_L|=r$ off $0$.

**Line distributions.** For a line $\ell=\langle z\rangle$:
* $\pi_\ell(k)=\frac15\sum_{j\in\mathbb F_5}\omega^{-jk}d(jz)$ is the 5-outcome distribution of measuring the eigenspaces of $D_z$.
* For a SIC, $\sum_k\pi_\ell(k)^2=3/13$.

**Moments and commutant.**
* $m_t=\sum_S|\langle S|\psi\rangle|^{2t}=\sum_L\sum_kp_L(k)^t$.
* For $T\subseteq\mathbb F_5^{2t}$: $r(T)=\sum_{(x,y)\in T}|x\rangle\langle y|$ on $(\mathbb C^5)^{\otimes t}$, and $R(T)=r(T)^{\otimes2}$.
* $\Sigma_{t,t}(5)$ is the GNW set of self-dual codes containing $\mathbf 1_{2t}$ and of dimension $t$, with respect to the quadratic form $x\cdot x-y\cdot y$.

---

## 2. Theorem A — the commutant classes and their values

**Cited facts** (GNW = Gross, Nezami, Walter, *Schur–Weyl duality for the Clifford group with applications*, CMP 385 (2021), arXiv:1712.08628):
* Lemma 4.3: $R(T)$ commutes with $\mathrm{Cl}^{\otimes t}$.
* Theorem 4.8: $|\Sigma_{t,t}(d)|=\prod_{k=0}^{t-2}(d^k+1)$, giving 12 for $t=3$ and 312 for $t=4$.
* Theorem 5.3, for $n$ qudits:
$$
\mathbb E_S\,|S\rangle\langle S|^{\otimes t}=\frac1{Z_{n,d,t}}\sum_{T\in\Sigma_{t,t}}R(T),\qquad Z_{n,d,t}=d^n\prod_{k=0}^{t-2}(d^k+d^n).
$$
  For $n=2$, $d=5$ this gives $Z=19500$ ($t=3$) and $975000$ ($t=4$), so $3900/Z=1/5$ and $1/250$.
* Caveat: GNW Lemma 4.5 guarantees linear independence of the $R(T)$ only for $n\ge t-1$, which fails at $t=4$, $n=2$. Independence is not needed below.

**Enumeration** (script 1, exact). $\Sigma_{3,3}$ has two $S_3\times S_3$ double-coset classes:
* the permutations;
* the 6 anti-identity-type elements (graph of $4J-I$, i.e. diagonal 3 and off-diagonal 4).

$\Sigma_{4,4}$ has five classes of sizes $24,96,96,24,72$:

| class | size | type |
|---|---|---|
| 0 | 24 | permutations |
| 1 | 96 | (anti-identity on 3 coordinates) $\oplus 1$, times permutations |
| 2 | 96 | reflections with $\lvert\mathrm{Fix}\rvert=125$ |
| 3 | 24 | anti-identity $3J-I$ |
| 4 | 72 | CSS codes with defect $N=\langle(1,2,3,4)\rangle$ |

**Lemma A.1 (Householder/CSS).** Let $k\in\mathbb F_5^t\setminus0$ with $\mathbf 1\cdot k=0$, and set $q(k)=k\cdot k$. Then, on one ququint,
$$
\sum_{z\in\mathbb F_5^2}D_{k_1z}\otimes\cdots\otimes D_{k_tz}=5\,r(T_k),
$$
where:
* if $q(k)\neq0$, $T_k$ is the graph of the orthogonal reflection $O_k=I-2q(k)^{-1}kk^{T}$;
* if $q(k)=0$, $T_k=\{(x+ak,x):k\cdot x=0,\ a\in\mathbb F_5\}$ (CSS type).

In both cases $T_k\in\Sigma_{t,t}$.

*Proof.* Write $z=(a,b)$. Then
$$
\langle y|\textstyle\bigotimes_iD_{k_ia,k_ib}|x\rangle=\prod_i\delta_{y_i,x_i+k_ia}\,\omega^{3k_i^2ab+k_ibx_i}=\delta_{y,x+ak}\,\omega^{b(3aq(k)+k\cdot x)}.
$$
Summing over $b$ gives $5\,\delta_{y,x+ak}\,\delta[3aq(k)+k\cdot x=0]$.

* **Case $q\neq0$:** $a=-2q^{-1}(k\cdot x)$, using $3^{-1}=2$, so $y=O_kx$. Moreover $O_k$ fixes $\mathbf1$ (as $\mathbf1\cdot k=0$) and is orthogonal, so its graph lies in $\Sigma_{t,t}$ (GNW, stochastic orthogonal group).
* **Case $q=0$:** the pairs are $(x+ak,x)$ with $k\cdot x=0$, which is the CSS code of GNW Def. 4.13 and Thm 4.21, with $N=\langle k\rangle$ isotropic and $\mathbf1\in N^\perp$.

$\square$ (Exact verification for all 24 admissible $k$ at $t=3$ and all 124 at $t=4$: script 4 Part A.)

**Corollary A.2 (values).** Tensoring two copies gives, for any operator $\rho$ on two ququints,
$$
\operatorname{tr}\big(R(T_k)\rho^{\otimes t}\big)=\tfrac1{25}\sum_{z\in\mathbb F_5^4}\prod_i d(k_iz).
$$
The representatives below cover every non-permutation class (script 4A reports each class):

| $k$ | type | class | value |
|---|---|---|---|
| $(1,1,3)$ | $t=3$ | 1 | $M_3:=\frac1{25}\sum_zd(z)^2d(3z)$ |
| $(1,1,3,0)$ | $t=4$ | 1 | $M_3$ |
| $(1,1,1,2)$ | $t=4$ | 2 | $Y:=\frac1{25}\sum_zd(z)^3d(2z)$ |
| $(1,1,4,4)$ | $t=4$ | 3 | $P=\frac1{25}\sum\lvert d\rvert^4$ |
| $(1,2,3,4)$ | $t=4$, CSS | 4 | $C:=\frac1{25}\sum_z\lvert d(z)\rvert^2\lvert d(2z)\rvert^2$ |

For **pure** $\psi$, $\langle\psi^{\otimes t}|R(\pi)=\langle\psi^{\otimes t}|$ and $R(\pi)|\psi^{\otimes t}\rangle=|\psi^{\otimes t}\rangle$ for permutations $\pi$. Hence $\langle R(T)\rangle$ is constant on double cosets, and these are the class values. (Script 2 Part A proves the same operator identities with exact $\mathbb Z[\omega]$ arithmetic; script 1 checks GNW numerically to $10^{-16}$.)

Equivalently, $M_3=\frac1{25}\sum_wt_w^3$ with $t_w=\langle R_w\rangle$ the phase-point (Wigner) values.

---

## 3. Theorem B — the moment identities

For pure $\psi$ on $\mathbb C^5\otimes\mathbb C^5$:
$$
m_3=\tfrac65(1+M_3),\qquad m_4=\tfrac1{250}\big(24+96M_3+96Y+24P+72C\big).\tag{B}
$$
In particular
$$
m_4-\tfrac8{25}m_3=\tfrac1{250}(24P+72C+96Y-72).
$$

*Proof.* Apply GNW Thm 5.3 with the class sizes and values of §2. Sanity check: a stabilizer state has all values 1, giving $m_3=12/5$ and $m_4=156/125$. $\square$

**For a SIC.**
* $C=\frac1{25}(1+624r^4)=\frac1{13}=P$, and $m_2=12$.
* So $P$ and $C$ are forced, but
$$
m_3=\tfrac65(1+M_3),\qquad m_4=\tfrac1{250}\big(\tfrac{408}{13}+96(M_3+Y)\big)
$$
  **depend on the unforced $M_3$ and $Y$.**
* This is the basic reason the route cannot close by moment counting alone.

**General $\rho$.** By linearity, $m_3(\rho):=\sum_S\langle S|\rho|S\rangle^3$ for any Hermitian $\rho$ satisfies
$$
m_3(\rho)=\tfrac15\Big[(\operatorname{tr}\rho)^3+3\operatorname{tr}\rho\operatorname{tr}\rho^2+2\operatorname{tr}\rho^3+\sum_{T\in\text{class }1}\operatorname{tr}R(T)\rho^{\otimes3}\Big].\tag{B$_\rho$}
$$
The six class-1 values differ for non-pure $\rho$ (script 4 B(i) shows $-8.43$, $-56.25$ ×3, and $-62.91$ ×2). Let $\bar M_3(\rho)$ denote their average.

**Theorem B′ (isotropic-triangle form of the $t=3$ identity).** For pure $\psi$,
$$
I(\psi):=\sum_{\substack{z_1,z_2\ \text{lin. indep.}\\ [z_1,z_2]=0}}d(z_1)\,d(z_2)\,d(-z_1-z_2)=180+300\,M_3.
$$
The sum is over $156\cdot480=74880$ ordered pairs.

*Proof.* From $p_L(k)=\frac1{25}\sum_{z\in L}\chi_k(z)d(z)$,
$$
\sum_kp_L(k)^3=\tfrac1{625}\sum_{z_i\in L,\ z_1+z_2+z_3=0}d(z_1)d(z_2)d(z_3).
$$
Split the zero-sum triples in $L$:
* $(0,0,0)$, contributing 1;
* $(0,z,-z)$ and its permutations, contributing $3\sum_{L\setminus0}|d|^2$;
* collinear triples, which are always permutations of $(jz,jz,-2jz)$ (because $j_1+j_2+j_3=0$ with all $j_i\neq0$ in $\mathbb F_5$ forces two equal entries), contributing $3\sum_{\ell\subset L}\sum_{j\neq0}d(jz)^2d(3jz)$;
* independent pairs, each spanning exactly one Lagrangian.

Sum over $L$, using that each $z\neq0$ and each line lies in 6 Lagrangians and that $\sum_{z\ne0}|d|^2=24$:
$$
m_3=\tfrac1{625}\big[156+432+18(25M_3-1)+I\big].
$$
Comparing with (B) gives $I=180+300M_3$. $\square$ (Float check $<10^{-12}$: script 4 B(iii).)

Thus the $t=3$ identity is precisely a **cross-line phase relation**: it ties the genuinely 2-dimensional triple correlations within Lagrangians to the line-local quantity $M_3$. It is not a constraint on any single $p_L$.

For a SIC, $|I|\le74880\,r^3\approx564.8$, while $180+300M_3\in[135.5,248.5]$; there is no contradiction.

---

## 4. Theorem C — circularity

**Theorem C.** Let $\rho$ be Hermitian on $\mathbb C^{25}$ with $\operatorname{tr}\rho=1$ and $|\operatorname{tr}\rho D_z|^2=1/26$ for all $z\neq0$. Equivalently, let $\rho=\frac1{25}\sum_zd(z)D_z^\dagger$ for any flat Hermitian $d$; the 156 distributions $p_L$ determine $d$, hence $\rho$, since every $z$ lies in some $L$. Then
$$
m_3(\rho)-\tfrac65\big(1+\bar M_3(\rho)\big)=\tfrac25\big(\operatorname{tr}\rho^3-1\big),
$$
and $m_3(\rho)=\frac65(1+\bar M_3(\rho))$ holds **iff $\rho$ is a rank-one projector**, i.e. iff $\rho=|\psi\rangle\langle\psi|$ with $\psi$ an $\mathbb F_5^2$ SIC fiducial.

*Proof.*
1. Flatness gives $\operatorname{tr}\rho^2=\frac1{25}\sum_z|d(z)|^2=\frac1{25}(1+24)=1$.
2. Insert this into (B$_\rho$) to get the displayed difference.
3. The eigenvalues $\lambda_i$ are real with $\sum\lambda_i^2=1$, so $|\lambda_i|\le1$ and
$$
1-\operatorname{tr}\rho^3=\sum_i\lambda_i^2(1-\lambda_i)\ge0,
$$
   with equality iff every $\lambda_i\in\{0,1\}$.
4. Combined with $\sum\lambda_i=1$, this means $\rho$ is a rank-one projector.

$\square$ (Script 4 B(ii) checks the identity on three flat $\rho$ to $10^{-12}$. For $d\equiv r$, all 156 $p_L\ge0$ by c12 Example 4.2, yet $\operatorname{tr}\rho^3\approx0.1017$.)

**Consequence.** Within this route there are two extremes, and both fail to be a proof strategy:
* **Coupled.** "156 flat distributions from one operator, plus the $t=3$ identity with the true class value" is *equivalent* to the existence of a SIC. It is a reformulation, not a relaxation that can be refuted by a finite check.
* **Decoupled.** Treating $M_3$ and $Y$ as free parameters loses all cross-Lagrangian information and is feasible (§6).

Anything in between must exploit the specific phase coupling of Theorem B′ and its $t=4$ analogue, together with positivity.

---

## 5. Line-local structure and proved SIC conditions

**Proposition 5.1 (line-local formulas, pure $\psi$).** With $\pi_\ell$ the line distributions,
$$
\sum_\ell\|\pi_\ell\|_3^3=9+3M_3,\qquad \sum_\ell\|\pi_\ell\|_4^4=\tfrac1{125}\big(275+300M_3+100Y+75P+150C\big).
$$
Hence all $t\le4$ class values are functions of the 156 line distributions alone.

*Proof.* $\sum_k\pi_\ell(k)^t=5^{1-t}\sum_{j_1+\dots+j_t=0}\prod d(j_iz)$.

* **$t=3$:** the zero-sum patterns are $(0,0,0)$, $(0,j,-j)$ (12 tuples) and $(j,j,-2j)$ (12 tuples).
* **$t=4$:** the patterns are:
  * $0^4$;
  * $0^2\{j,-j\}$ (24 tuples);
  * $0\{j,j,-2j\}$ (48 tuples);
  * $\{j,j,j,2j\}$ (16 tuples);
  * $\{j,j,-j,-j\}$ (12 tuples);
  * $\{1,2,3,4\}$ (24 tuples).

  This totals 125.
* Summing over $\ell$ and using $\sum_{z\ne0}|d|^2=24$ gives the formulas.

$\square$ (Stabilizer check: $6+150/125=7.2$. Float check: script 4 B(iii).)

**Proposition 5.2 (SIC necessary conditions on $M_3$, $Y$).** Suppose $\psi$ is an $\mathbb F_5^2$ SIC. On each line $\ell=\langle z\rangle$ write $d(jz)=re^{i\varphi_j}$ with $\varphi_4=-\varphi_1=:-\alpha$ and $\varphi_3=-\varphi_2=:-\beta$, and set $u=2\alpha-\beta$, $v=\alpha+2\beta$. Then
$$
M_3=\tfrac1{25}\Big[1+2r^3\sum_\ell(\cos u_\ell+\cos v_\ell)\Big],\qquad
Y=\tfrac1{25}\Big[1+4r^4\sum_\ell\cos u_\ell\cos v_\ell\Big].
$$
Consequently:
$$
M_3\in\Big[\tfrac1{25}-\tfrac{24}{25\sqrt{26}},\ \tfrac1{25}+\tfrac{24}{25\sqrt{26}}\Big]\approx[-0.14827,\ 0.22827],\qquad
Y\in\big[\tfrac1{325},\ \tfrac1{13}\big].
$$
Moreover $(\sigma,\omega):=\big(\frac{25M_3-1}{312r^3},\frac{25Y-1}{624r^4}\big)$ satisfies $|\sigma|-1\le\omega\le1$.

*Proof.*
1. **Phases.** Over $j=1,2,3,4$:
   * the phase of $d(jz)^2d(3jz)$ is $u,\ v,\ -v,\ -u$;
   * the phase of $d(jz)^3d(2jz)$ is $u+v,\ v-u,\ u-v,\ -(u+v)$.

   This gives the two formulas, since $2\cos(u+v)+2\cos(u-v)=4\cos u\cos v$.
2. **Ranges.** $156\cdot2r^3\cdot2=24/\sqrt{26}$ and $156\cdot4r^4=12/13$; this yields the ranges.
3. **Joint region.** With $a=\cos u$ and $b=\cos v$ in $[-1,1]$, $(1\mp a)(1\mp b)\ge0$ gives $ab\ge|a+b|-1$. Averaging over the 156 lines gives $\omega\ge|\sigma|-1$, because $\sigma$ is the average of $a+b$.

$\square$

**Remarks.**
* The $M_3$ window coincides exactly with the Hankel window from the phase-point moments $\sum t=\sum t^2=25$, $\sum t^4=25/13$ (script 3 Part 1: $\det H=-625s^2+1250s+171875/13$).
* The exact LP/SOS bound $Y\ge-24/1625$ of script 3 is superseded by $Y\ge1/325$.
* The map $(\alpha,\beta)\mapsto(u,v)$ has determinant 5, so it is 5:1 onto the torus. Every $(u_\ell,v_\ell)$ is therefore locally realizable, and each single-line distribution is positive, since $1-4r>0$.
* Each line constraint is attained by some line-wise assignment. What is not controlled is the joint consistency across the 6 lines of every Lagrangian (positivity of $p_L$) and purity.

---

## 6. Proposition D — the decoupled relaxation is feasible

Let $F$ be the Round 9/10 degree-12 pseudomoment functional (§7). Its exact values on the class values (script 2 Part B, exact in $\mathbb Q(\sqrt5)$) are:
$$
F(N^2P)=F(N^2C)=\tfrac1{13},\quad
M_3^F:=F(N^3M_3)=\tfrac{955633463301359893638247}{15716035654990179271180288}\approx0.0608063,
$$
$$
Y^F:=F(N^2Y)=\tfrac{313669660355436123624227}{7858017827495089635590144}\approx0.0399171.
$$
This point lies in the region of Prop. 5.2, with $(\sigma,\omega)\approx(0.2210,-0.0022)$ and margins $0.78$ and $1.00$ (script 4 Part C).

**Proposition D (rigorous).** There is $p^*:\mathbb F_5^2\to(0,1)$ with the following properties:
* $\sum p^*=1$;
* $|\widehat{p^*}(y)|^2=1/26$ for all $y\ne0$;
* $\min p^*\ge0.0060011$;
* $\sum(p^*)^3=a_3$ and $\sum(p^*)^4=a_4$, where $a_3=m_3^F/156$ and $a_4=m_4^F/156$ are the exact rationals of script 3 (with $a_3\approx0.0081600482$, $a_4\approx0.0010526683$).

Hence the system
> $p_1,\dots,p_{156}$ flat and nonnegative, with
> $\sum_L\|p_L\|_3^3=\frac65(1+M_3)$,
> $\sum_L\|p_L\|_4^4=$ (B) at $P=C=\frac1{13}$,
> and $(M_3,Y)$ in the region of Prop. 5.2

has the solution $p_L\equiv p^*$, $(M_3,Y)=(M_3^F,Y^F)$.

*Proof.* Script 3 Part 2 parametrizes flat $p$ by the 12 independent Fourier phases. Ten phases are fixed to explicit rationals (denominator $10^{12}$). A 2-D interval Krawczyk operator on the remaining two phases, run in mpmath interval arithmetic in a box of radius $10^{-40}$, maps the box strictly into its interior. This proves a unique exact solution of the two moment equations in the box, and an interval enclosure gives $\min p^*>0.0060011$. $\square$

So the moment data at $t=3,4$, flatness, positivity, and every proved line constraint cannot by themselves exclude a SIC.

**Proposition D′ (numerical only).** 400 multistart SLSQP runs all converge to
$$
\gamma_{\rm flat}=\min_{p\ \text{flat}}\sum_k\big(p_k^4-\tfrac8{25}p_k^3\big)\approx-0.001644026,
$$
attained at a 3-fold symmetric minimizer. For comparison, the exact LP/SOS lower bound is $-4471/2640625\approx-0.0016932$. If $\gamma_{\rm flat}$ is the true minimum, then (B) forces a SIC to have $Y\ge Y_{\rm crit}\approx0.00519$. Since $Y\le1/13$ and $Y^F\approx0.0399$, this lower bound cannot be turned into a contradiction without an *upper* bound $Y<0.0052$.

Over flat $p$, $\sum p^3$ ranges numerically over $[0.0060299,\,0.0126927]$; the maximum is c12 Example 4.2.

---

## 7. Proposition E — degree barrier (conditional)

**Hypothesis.** The functional $F$ of conference_9 (SDP section, lines 12–93) and conference_10 (lines 13–110, items 1–6) is as certified there:
* linear on $(6,6)$ amplitude forms;
* $F(N^6)=1$;
* nonnegative on $|g|^2$ for every $g$ of bidegree $(6,0)$, $(5,1)$, $(4,2)$, $(3,3)$ (and conjugates);
* zero on the pin ideal $\{|d(z)|^2-N^2/26\}$ in bidegree $(6,6)$.

**Proposition E.** Under the hypothesis, there is no identity of the form
$$
-1=\sum_j|g_j|^2+\sum_{L,k}p_L(k)\sum_i|h_{L,k,i}|^2+(\text{pin ideal})+(\text{GNW form identities}),
$$
homogenized to bidegree $(6,6)$, with $\deg g_j\le6$ and $\deg h\le5$. In particular, no SOS certificate built from the $t\le6$ moment identities, the positivity of all $p_L$, and flatness, using square factors of degree $\le6$, excludes a SIC.

*Proof.*
* $p_L(k)|h|^2=|\langle S_{L,k}|\psi\rangle h|^2$ is itself a square of degree $\le6$.
* The GNW identities are identities between forms, so $F$ respects them by linearity.
* Applying $F$ to the certificate gives $-1\ge0$, a contradiction (conference_10 item 6 handles the phase averaging and homogenization).

$\square$

Consistency: $M_3^F$ and $Y^F$ satisfy every proved constraint of §§5–6. The proof of $Y\ge1/325$ is itself a degree-$(6,6)$ square modulo pins, namely $|d(z)^3+r^2N^2\,\overline{d(2z)}|^2$, which expands to $2r^6+2r^2\operatorname{Re}\,d(z)^3d(2z)$.

---

## 8. Gap analysis

1. **Unforced moments.**
   * For a SIC, GNW at $t=3,4$ forces only $P=C=1/13$.
   * $m_3$ and $m_4$ involve the line-local cubic and quartic phase sums $M_3$ and $Y$, which no symmetry fixes. For an $\mathbb F_5^2$ SIC, the Clifford group acts transitively on Lagrangians, but the SIC is not assumed to have any symmetry.
   * The class values at $t=5,6$ will similarly contain new unforced line-local or plane-local quantities.
2. **Circularity (Thm C).**
   * The full information "156 flat $p_L$ from one *pure* state" is the SIC problem.
   * Purity enters only through $\operatorname{tr}\rho^t=1$, which is equivalent to all of the GNW identities holding with the true class values.
   * A proof must therefore combine the cross-Lagrangian phase coupling (Thm B′ and its $t=4$ analogue) with positivity of the $p_L$ in a way not captured by low-degree SOS.
3. **Degree barrier (Prop. E).**
   * Any successful certificate must use factors of degree $>6$ (total degree $>12$, i.e. $t\ge7$ moment identities or products thereof), or a non-SOS argument (e.g. integrality or Galois arguments on an exact SIC).
   * Every tool tested this round (Hankel, LP/SOS in $p$, the line bounds) lies within the barrier.
4. **Possible closing statements.** Either of the following would finish the qualitative problem:
   * an upper bound $Y<Y_{\rm crit}\approx0.0052$ for a SIC, with D′ made rigorous;
   * a proof that the 74880-term isotropic-triangle relation $I=180+300M_3$ is incompatible with positivity of all 156 $p_L$.

   Neither is available. Both are refuted at degree 12 by $F$ (conditionally).
5. **The $\mathbb Z_{25}$ barrier.**
   * The identities used here are specific to $\mathbb F_5^2$: Lagrangians, $W(5)$, and $\Sigma_{t,t}(\mathbb F_5)$.
   * So, unlike c12, this route is *not* blocked by the exact cyclic $\mathbb Z_{25}$ SICs.
   * It is blocked by the degree-12 pseudomoment, which is itself $\mathbb F_5^2$-specific.
6. **Quantitative stability.** No bound on $P-1/13$ is obtained.

---

## 9. Scripts (all under `analysis/`, run from `research/two-ququint-sre` with `py`)

| script | content | arithmetic | CPU |
|---|---|---|---|
| `aletheia_c13-stab-moments_commutant.py` (+`.out`) | $\Sigma_{3,3}$, $\Sigma_{4,4}$, double cosets, kernel lemma; GNW numeric check | exact over $\mathbb F_5$; float check | ≈200 s |
| `aletheia_c13-stab-moments_identify.py` (+`.out`) | operator identities A1–A6 in $\mathbb Z[\omega]$; exact $F$ values | exact | ≈150 s |
| `aletheia_c13-stab-moments_flat.py` (+`.out`) | Hankel window, LP/SOS bounds (exact); Krawczyk $p^*$ (interval); $\gamma_{\rm flat}$ (numeric) | exact / interval / float | ≈24 s |
| `aletheia_c13-stab-moments_lines.py` (+`.out`) | Lemma A.1 for all $k$ (exact); general-$\rho$ formula, Thm C, Thm B′, Prop. 5.1 checks (float); Part C (mpmath) | exact / float | ≈140 s |

---

## 10. References

* D. Gross, S. Nezami, M. Walter, *Schur–Weyl duality for the Clifford group with applications: property testing, a robust Hudson theorem, and de Finetti representations*, Comm. Math. Phys. 385 (2021) 1325–1393, arXiv:1712.08628. Cited: Lemma 4.3, Lemma 4.5, Thm 4.8, Def. 4.13, Thm 4.21, Eq. (4.13), Thm 5.3.
* S. E. Payne, J. A. Thas, *Finite Generalized Quadrangles*, 2nd ed., EMS 2009, §3.1 (the symplectic quadrangle $W(q)$).
* I. Bengtsson, M. Grassl, arXiv:2512.13201 (exact $\mathbb Z_{25}$ SICs; c12 barrier).
* Internal:
  * c11 `draft_2.md` (global gap $P\ge1/13$);
  * c12 `draft_2.md` (Example 4.2; cyclic barrier);
  * `notes/teams/conference_9.md` and `conference_10.md` (certified functional $F$).
