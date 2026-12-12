# c14-r5-cubic — draft 2: the cubic orbit constraints on the stabilizer-moment relaxation

**Changes from draft 1 (responding to review_1).**
* Issue 1: the Theorem W enclosures are now outward-rounded rational intervals from the independent interval replay. The draft-1 singletons were inward-rounded and wrong.
* Issue 2: Lemma 3 no longer claims $f\in[-1,1]$ from (R1)+(R6). Only $f\le1$ is used. The c13 witness's (R6) violation is now certified.
* Issue 3: Proposition 2 no longer claims that (R5) alone fails to force purity. The claim "the cubic identities are not the binding information" is withdrawn.
* Issue 4: Lemma 1(i) now has an exact algebraic proof and an exact $\mathbb Z[\omega]$ check. The float match is demoted to a sanity check.
* Issue 5: §5 is relabelled as non-feasible diagnostics, with the correct slack definition and the runs that exceeded the time budget recorded.
* Issue 6: the scope claims in §2 and §6 are narrowed.
* New: Proposition 5, a conditional quantitative bridge (proof checked here; due to the reviewer).

**Status summary (what is claimed).**

| # | Statement | Status |
|---|---|---|
| 1 | (R1)–(R4) + (R5) + all remaining $t=3$ and $t=4$ pure-state orbit equalities is feasible **iff** an $\mathbb F_5^2$-Weyl SIC exists. Already $\operatorname{tr}\rho^3=1$ forces this. So does (R3)+(R5)+(R5c). | **Proved** (Theorem 1). Exact decision of the full system *is* the SIC existence question. |
| 2 | On (R1)+(R3): $E_A+2E_{Ac}=2(1-\operatorname{tr}\rho^3)\ge0$. Any two of {(R5), (R5c), $\operatorname{tr}\rho^3=1$} force a SIC. (R5c) alone does **not** force purity. Whether (R5) alone (with (R2),(R4)) does is **open**. | Proved (Prop. 2) / open. |
| 3 | (R1)–(R4) + (R5c) is **feasible** at a non-pure point. There, all 3900 $p_{L,k}>4.676\cdot10^{-4}$, $1.8970890157<v_A<1.8970890159$ and $0.1259873859<\operatorname{tr}\rho^3<0.1259873861$. | **Interval-certified** (Theorem W). |
| 4 | The c13 witness and the Theorem W witness both violate the linear necessary condition (R6), $\operatorname{tr}\rho A_w\le1$. | **Certified**: Lemma 3 together with $v_A>1$, and directly by $3.56<f_W(0)<3.57$ and $3.65<f_{c13}(0)<3.66$. |
| 5 | Conditional bridge: if every flat Hermitian trace-one $\sigma$ has $\operatorname{tr}\sigma^3\le1-\delta$, then $P\ge1/13+\delta^2/234$ for all pure states. | **Proved** (Prop. 5); no certified $\delta>0$. |
| 6 | (R5) branch; any branch containing (R6). | **Undecided.** Only local-optimizer diagnostics exist (§5); these are not evidence of infeasibility. |
| 7 | $\texttt{proven\_L}$ | **Unchanged: $1/13$.** No global $L>1/13$ is claimed, and nothing toward $49/625$. |

So neither outcome (a) nor outcome (b) is obtained for the requested system. Outcome (b) holds for the proper sub-system (R1)–(R4)+(R5c). That rules out any infeasibility proof using only those constraints. It does not settle the (R5) branch or the branches containing (R6).

---

## 1. Setting and notation (as in c13)

**Weyl operators.**
* $D_z=D_{a_1,b_1}\otimes D_{a_2,b_2}$, with $z=(a_1,a_2,b_1,b_2)\in\mathbb F_5^4$.
* $D_{a,b}=\omega^{3ab}X^aZ^b$, where $\omega=e^{2\pi i/5}$, $X|x\rangle=|x+1\rangle$ and $Z|x\rangle=\omega^x|x\rangle$.
* $[z,w]=z_0w_2+z_1w_3-z_2w_0-z_3w_1$.
* $d(z)=\operatorname{tr}\rho D_z$, so $\rho=\frac1{25}\sum_zd(z)D_z^\dagger$.

**Constraints** (c13 draft_2 §6–7):
* **(R1)** $\rho=\rho^\dagger$, $\operatorname{tr}\rho=1$, and $|d(z)|^2=1/26$ for $z\ne0$. Hence $\operatorname{tr}\rho^2=1$.
* **(R2)** $p_{L,k}=\operatorname{tr}\rho\,\Pi_{L,k}\ge0$ for the 3900 stabilizer projectors.
* **(R3)** $m_3:=\sum p^3=\frac65(1+M_3)$.
* **(R4)** $m_4=\frac1{250}(24+96M_3+96Y+96/13)$.

Here $M_3=\frac1{25}\sum_zd(z)^2d(3z)$ and $Y=\frac1{25}\sum_zd(z)^3d(2z)$.

**Commutant elements.** For $T\in\Sigma_{3,3}(5)$ put $v_T(\rho)=\operatorname{tr}R(T)\rho^{\otimes3}$ with $R(T)=r(T)^{\otimes2}$. The reference is Gross–Nezami–Walter, *Commun. Math. Phys.* **385** (2021) 1325–1393, Thm. 4.8 and Thm. 5.3/Eq. (5.3).

**$\Sigma_{3,3}(5)$ has 12 elements.**
1. *No non-trivial defect subspaces for $d=5$, $t=3$.* A defect vector $v\in\mathbb F_5^3\setminus0$ needs $v\cdot v=v\cdot\mathbf 1=0$. Permute a nonzero coordinate to position 1 and normalise it to 1. Then $v=(1,a,-1-a)$, and $v\cdot v=0$ gives $a^2+a+1=0$. Its discriminant $-3\equiv2$ is a non-residue mod 5, so no such $a$ exists.
2. *Two cosets.* Put $A=4J-I$. Over $\mathbb F_5$ we have $A^2=I$ and $A\mathbf1=\mathbf1$. The graphs of the 12 elements of $S_3\cup AS_3$ are distinct.
3. *Count.* GNW Thm. 4.8 gives $|\Sigma_{3,3}(5)|=\prod_{k=0}^{1}(5^k+1)=12$. So $\Sigma_{3,3}=S_3\cup AS_3$.

**The six $A\pi$.**
* Three are Householder ($\pi$ a transposition). For every Hermitian $\rho$ these have value $M_3$ (c13 Cor. A.2). Here $r(A\tau)$ is the Householder reflection itself, and the arbitrary-Hermitian identity is used.
* $v_A$, for $\pi=\mathrm{id}$.
* $v_{Ac}$ and $v_{Ac^2}$, for $\pi$ a 3-cycle.

**The c13 identity (B$_\rho$):**
$$m_3=\tfrac15\big[(\operatorname{tr}\rho)^3+3\operatorname{tr}\rho\operatorname{tr}\rho^2+2\operatorname{tr}\rho^3+3M_3+v_A+v_{Ac}+v_{Ac^2}\big].$$

**Displaced parities.** $A_w:=\frac1{25}\sum_z\omega^{[w,z]}D_z$, and $f(w):=\operatorname{tr}\rho A_w$.

### Lemma 1 (parity calculus)

(i) $A_0=\Pi$, the parity $|x\rangle\mapsto|-x\rangle$, and $A_w=D_{-2w}\Pi$. Hence $A_w$ is a Hermitian unitary involution with $\operatorname{tr}A_w=1$.

(ii) $\sum_wA_w=25I$. Hence $\sum_wf(w)=25\operatorname{tr}\rho$ and $\sum_wf(w)^2=\sum_z|d(z)|^2=25\operatorname{tr}\rho^2$.

(iii) *Wigner relation.* $A_w=\frac16\sum_{L}\Pi_{L,k_L(w)}-I$, where the sum runs over the 156 Lagrangians and $\Pi_{L,k_L(w)}=\frac1{25}\sum_{z\in L}\omega^{[w,z]}D_z$. Hence $f(w)=\frac16\sum_Lp_L(w)-1$.

(iv) $r(A)=\frac15\sum_{w\in\mathbb F_5^2}a_w^{\otimes3}$ on one ququint. So $R(A)=\frac1{25}\sum_wA_w^{\otimes3}$ and $R(A\pi)=R(A)R(\pi)$. Consequently
$$v_A=\frac1{25}\sum_wf(w)^3,\qquad v_{Ac}=v_{Ac^2}=\frac1{25}\sum_w\operatorname{tr}\big((A_w\rho)^3\big)\in\mathbb R .$$

*Proof.*

**(i), exact.** It suffices to work on one ququint, because both sides factor over the tensor product. Write $w=(a,b)$, $z=(a',b')$ and $[w,z]=ab'-ba'$.

*Product rule.* From $ZX=\omega XZ$ we get $Z^bX^{a'}=\omega^{ba'}X^{a'}Z^b$. Therefore
$$D_wD_z=\omega^{3ab+3a'b'+ba'}X^{a+a'}Z^{b+b'}=\omega^{ba'-3ab'-3a'b}D_{w+z}=\omega^{2(ab'-ba')}D_{w+z}=\omega^{-3[w,z]}D_{w+z},$$
using $-3\equiv2$. Hence $D_wD_z=\omega^{-6[w,z]}D_zD_w=\omega^{-[w,z]}D_zD_w$, so $D_wD_zD_w^\dagger=\omega^{-[w,z]}D_z$.

*Parity at the origin.* We have
$$\textstyle\sum_{a,b}D_{a,b}|x\rangle=\sum_a\big(\sum_b\omega^{b(3a+x)}\big)|x+a\rangle=5|x+a_*\rangle,$$
where $3a_*+x=0$, i.e. $a_*=-2x$. So the sum is $5|-x\rangle$, and therefore $A_0=\Pi$.

*General $w$.* Then
$$D_u\Pi D_u^\dagger=\tfrac1{25}\textstyle\sum_z\omega^{-[u,z]}D_z,$$
so $A_w=D_{-w}\Pi D_{-w}^\dagger$. Here:
* $D_{-w}^\dagger=D_w$, because $D_{-w}D_w=D_0$ (since $[-w,w]=0$);
* $\Pi D_w\Pi=D_{-w}$;
* $D_{-w}D_{-w}=D_{-2w}$.

These give $A_w=D_{-w}D_{-w}\Pi=D_{-2w}\Pi$.

*Exact check.* `analysis/aletheia_c14-r5-cubic_draft2_exact.py` (output `.out`, 2.2 s) verifies $\sum_z\omega^{[w,z]}D_z=5D_{-2w}\Pi$ for all 25 single-ququint $w$, in exact $\mathbb Z[\omega]$ arithmetic. The float match in `certify.py` Part 0 is only a sanity check. The sign is the opposite of Appleby's (*J. Math. Phys.* **46** (2005) 052107, §2), because his product formula carries the opposite bracket.

*Consequences.*
* $A_w^2=D_{-2w}\Pi D_{-2w}\Pi=D_{-2w}D_{2w}=I$.
* $A_w^\dagger=\frac1{25}\sum_z\omega^{-[w,z]}D_{-z}=A_w$.
* $\operatorname{tr}A_w=\frac1{25}\operatorname{tr}D_0=1$.

**(ii)** $\sum_w\omega^{[w,z]}=625\,\delta_{z,0}$. Then apply Parseval to $f(w)=\frac1{25}\sum_z\omega^{[w,z]}d(z)$.

**(iii)** A nonzero $z$ lies in exactly $p+1=6$ Lagrangians. These correspond to the Lagrangian lines of the 2-dimensional symplectic space $z^\perp/\langle z\rangle$. The total number of Lagrangians is $(p^2+1)(p+1)=156$. Both facts are also verified exhaustively in `draft2_exact.py`. So
$$\sum_L\Pi_{L,k_L(w)}=\tfrac1{25}\Big(156I+6\textstyle\sum_{z\ne0}\omega^{[w,z]}D_z\Big)=6I+6A_w.$$

**(iv)** On one ququint, with $w=(p,q)$,
$$a_{(p,q)}|y\rangle=D_{(-2p,-2q)}|-y\rangle=\omega^{2pq+2qy}|-y-2p\rangle.$$
Hence
$$\tfrac15\textstyle\sum_{p,q}\bigotimes_{i=1}^3a_{(p,q)}|y_i\rangle=\tfrac15\sum_p\Big(\sum_q\omega^{q(6p+2s)}\Big)\bigotimes_i|-y_i-2p\rangle,\qquad s=\sum_iy_i.$$
The $q$-sum vanishes unless $p=-2s$, and then $-y_i-2p=-y_i-s=(Ay)_i$. So the operator is $\sum_y|Ay\rangle\langle y|=r(A)$.

The trace formulas then follow from two identities:
* $\operatorname{tr}(X^{\otimes3}\rho^{\otimes3})=(\operatorname{tr}X\rho)^3$;
* $\operatorname{tr}(X^{\otimes3}R(c)\rho^{\otimes3})=\operatorname{tr}(X\rho X\rho X\rho)$.

Reality follows from $\overline{\operatorname{tr}(A_w\rho)^3}=\operatorname{tr}(\rho A_w)^3$ together with cyclicity. As a float sanity check, `search.py` selftest agrees to $2.8\cdot10^{-15}$. $\square$

---

## 2. Theorem 1 — the full augmented system is the SIC problem

**Definition.** The *$t$-orbit equalities* (O$_t$) are $v_T(\rho)=v_{\pi T\pi'}(\rho)$ for all $T\in\Sigma_{t,t}$ and $\pi,\pi'\in S_t$. Every pure $\rho$ satisfies them.

For $t=3$ there are two orbits, so (O$_3$) consists of:
* $(\operatorname{tr}\rho)^3=\operatorname{tr}\rho\operatorname{tr}\rho^2=\operatorname{tr}\rho^3$;
* $v_A=v_{Ac}=v_{Ac^2}=M_3$, i.e. (R5) and (R5c) $v_{Ac}=M_3$.

**Theorem 1.** For $\rho$ satisfying (R1), the following are equivalent:
1. $\rho=|\psi\rangle\langle\psi|$ for an $\mathbb F_5^2$-Weyl SIC fiducial $\psi$;
2. (R2)–(R4), (R5), (R5c), (O$_3$) and (O$_4$) all hold;
3. (R3), (R5) and (R5c) hold;
4. (O$_3$) holds;
5. (O$_4$) holds;
6. $\operatorname{tr}\rho^3=1$.

*Proof.*
* **1⇒2.** By purity, and by c13 Theorem B.
* **2⇒3** is trivial.
* **3⇒6.** C′ gives $\operatorname{tr}\rho^3=1+\frac12(3M_3-v_A-2v_{Ac})=1$.
* **4⇒6.** The 3-cycle orbit equality gives $\operatorname{tr}\rho^3=(\operatorname{tr}\rho)^3=1$.
* **5⇒4.** Embed $T$ as $T\oplus1$. Then $v_{T\oplus1}=v_T\operatorname{tr}\rho=v_T$, and the $S_3\times S_3$-orbit of $T$ embeds into the $S_4\times S_4$-orbit of $T\oplus1$. No linear independence of commutant operators is needed.
* **6⇒1.** (R1) gives $\sum\lambda_i=\sum\lambda_i^2=1$, so $|\lambda_i|\le1$. Then $0=\sum\lambda_i^2(1-\lambda_i)$ with every term $\ge0$. So each $\lambda_i\in\{0,1\}$ and $\rho$ is a rank-one projector. Positivity is not assumed. Flatness then makes $\psi$ a fiducial.
* **4⇒5** follows via 6⇒1⇒2. $\square$

**Consequence.**
* A certified infeasibility of the full requested system would be a proof that no $\mathbb F_5^2$ SIC exists.
* A certified witness would *be* an $\mathbb F_5^2$ SIC. It would not be a non-physical relaxation point.

To my knowledge, existence of $\mathbb F_p^2$-covariant SICs for $p\ge5$ is open. Theorem 1 is a statement about exact decisions. It does **not** say the relaxation is useless as a proof device. An infeasibility certificate for some proper subsystem would still prove non-existence. The useful questions concern proper subsystems, possibly with further *necessary* linear inequalities $\operatorname{tr}\rho Q\ge0$, $Q\succeq0$, such as (R6) below.

## 3. Proposition 2 — the proper cubic subfamilies

**Proposition 2.** On (R1)+(R3),
$$E_A+2E_{Ac}=2(1-\operatorname{tr}\rho^3)\ \ge\ 0,\qquad E_A:=v_A-M_3,\ \ E_{Ac}:=v_{Ac}-M_3,$$
with equality iff $\rho$ is a SIC fiducial. Hence:
* (R5) implies $v_{Ac}\ge M_3$;
* (R5c) implies $v_A\ge M_3$;
* any two of $\{\text{(R5)},\text{(R5c)},\operatorname{tr}\rho^3=1\}$ imply the third and a SIC.

*Proof.* Rearrange C′ and use $\operatorname{tr}\rho^3\le1$, i.e. $\lambda^2(1-\lambda)\ge0$ for $|\lambda|\le1$. Then apply Theorem 1. $\square$

**Scope.** (R5) and (R5c) are the two individual anti-identity requirements that this argument does *not* show to force purity.
* For (R5c), Theorem W shows that, together with (R1)–(R4), it really does not force purity.
* For (R5), whether (R1)–(R4)+(R5) has a non-pure, or any, solution is **open**. (R5) might by itself close the route.

## 4. Theorem W — (R5c) does not cut off the relaxation (certified)

**Theorem W.** There is a $\rho$ satisfying (R1), (R2) with every $p_{L,k}>4.676\cdot10^{-4}$, (R3), (R4) and (R5c). Moreover:
* $1.8970890157<v_A<1.8970890159$, in particular $v_A>1$;
* $0.1259873859<\operatorname{tr}\rho^3<0.1259873861$, so $\rho$ is not pure;
* $0.1490637877<M_3=v_{Ac}<0.1490637879$.

*Proof (computer-assisted).*

1. **Parametrisation.** $d(z)=26^{-1/2}e^{i\theta_z}$ with $\theta_{-z}=-\theta_z$. Here $\theta=\theta_0+su_1+tu_2+qu_3$, where $\theta_0\in2^{-40}\mathbb Z^{312}$ and $u_k\in2^{-20}\mathbb Z^{312}$ are exact dyadics. Then (R1) holds identically.
2. **Main certificate:** `analysis/aletheia_c14-r5-cubic_certify.py`, with output `…_certify.out` and data `…_certify_data.json`, at 160-bit arb balls. It evaluates:
   * the 3900 $p_{L,k}$, and $M_3$, $Y$;
   * $E_3=m_3-\frac65(1+M_3)$ and $E_4=m_4-\frac1{250}(24+96M_3+96Y+\frac{96}{13})$;
   * $v_{Ac}$ via Lemma 1(iv);
   * the analytic Jacobian of $F=(E_3,E_4,v_{Ac}-M_3)$ in $(s,t,q)$.

   On $X=c+[-2^{-60},2^{-60}]^3$, with an exact dyadic preconditioner $Y$ ($\det Y\ne0$ exactly), it checks:
   * $|F(c)|\le2.8\cdot10^{-35}$;
   * $\|I-YJ(X)\|_\infty\le3\cdot10^{-14}$;
   * $K(X)\subset\operatorname{int}X$.

   The Krawczyk–Moore theorem then gives a unique zero in $X$. References: Krawczyk, *Computing* **4** (1969) 187–201; Moore, *SIAM J. Numer. Anal.* **14** (1977) 611–615.
3. **Independent replay:** `analysis/aletheia_c14-r5-cubic_review1_interval.py`, with output `.out` (2.2 s). It uses an independent code path:
   * direct evaluation of $\rho_{xy}$ and of $v_{Ac}=\sum_x\prod_i\rho_{x_iy_i}$ with $y=(Ac)x$;
   * independent RREF enumeration of the planes.

   On this path it proves that $G(s)=s-YF(s)$ maps the box into its half-radius box and is a max-norm contraction. Banach's theorem then gives the unique zero. This zero lies in the original box, because the centres agree to $5\cdot10^{-20}<2^{-61}$.
4. **Enclosures over the box.** The replay gives:
   * every $p_{L,k}>0.0004676$;
   * $v_A\in[1.89708901584672241\pm5.52\cdot10^{-18}]$;
   * $\operatorname{tr}\rho^3\in[0.12598738596029971\pm4.28\cdot10^{-18}]$;
   * $M_3\in[0.1490637877673218276\pm5.8\cdot10^{-20}]$.

   These imply the stated outward-rounded bounds. The probabilities sum to exactly 156, by character orthogonality: each plane contributes $\operatorname{tr}\rho=1$.

The starting data came from a numerical continuation (`continue.py`, problem B) from the c13 witness. That continuation only selects the candidate and plays no role in the proof. $\square$

The decimal values printed by draft 1 / `certify.out` ($v_A\approx1.8970890158$, $\operatorname{tr}\rho^3\approx0.1259873860$) are rounded approximations only. They are not enclosures.

**What Theorem W closes.** Constraints (R1)–(R4)+(R5c) admit a positive, non-pure witness. So no infeasibility proof can use only these constraints. As Proposition 2 requires, $v_A\ge M_3$ at the witness.

### Lemma 3 (the witnesses violate a linear necessary condition)

For every density operator $\sigma$, $|\operatorname{tr}\sigma A_w|\le1$, since $A_w$ has spectrum $\{\pm1\}$. In particular,
$$\textbf{(R6)}\qquad f(w)=\operatorname{tr}\rho A_w\le1\ \Longleftrightarrow\ \textstyle\sum_Lp_L(w)\le12\qquad(w\in\mathbb F_5^4).$$
These are 625 **linear** constraints, necessary for SIC fiducials. Equivalently, $\operatorname{tr}\rho\,\tfrac12(I-A_w)\ge0$, where $\frac12(I-A_w)$ is a rank-12 projector. Under (R2), the lower bound $f\ge-1$ is automatic by Lemma 1(iii).

**Claim.** If (R1) and (R6) hold, then $v_A\le1$.

*Proof.* (R6) alone gives $f(w)^2(1-f(w))\ge0$, i.e. $f^3\le f^2$ pointwise. No lower bound on $f$ is needed. By Lemma 1(ii),(iv),
$$v_A=\frac1{25}\sum_w f^3\le\frac1{25}\sum_w f^2=\operatorname{tr}\rho^2=1.\ \square$$

The lower bound $f\ge-1$ does **not** follow from (R1)+(R6). Take $d(0)=1$ and $d(z)=-1/\sqrt{26}$ for $z\ne0$. Then $f(0)=(1-624/\sqrt{26})/25<-1$, while $f(w)=(1+1/\sqrt{26})/25<1$ for $w\ne0$. Draft 1's statement to the contrary was wrong.

**Corollary.** Both known witnesses violate (R6).
* *Theorem W witness:* certified $v_A>1$. The interval replay also gives $3.56<f_W(0)<3.57$ directly.
* *c13 Theorem D witness:* c13 review_2 certifies $v_A>2$ at its root, so the Claim applies. The replay also gives $3.65<f_{c13}(0)<3.66$ on c13's independently verified root box (`aletheia_c14-r5-cubic_review1_interval.out`; c13 replays in `…_prior-c13*.review1.out`).

**Remark.** By c13 C′(ii), (R1)+$\rho\succeq0$ is equivalent to SIC existence. Each family $\{\operatorname{tr}\rho Q\ge0\}$ with $Q\succeq0$ is a valid relaxation. Two examples:
* (R2) is the case $Q=\Pi_{L,k}$;
* (R6) is the case $Q=\frac12(I-A_w)$.

That both certified witnesses fail (R6) is a fact about these two points. It does **not** show that the cubic orbit identities are non-binding. The only certified new witness fails (R5) as well, and (R5) might on its own make the system infeasible.

## 5. Proposition 5 — a conditional quantitative bridge

**Proposition 5.** Let $\delta\in(0,1]$. Suppose every flat Hermitian trace-one $\sigma$ satisfies $\operatorname{tr}\sigma^3\le1-\delta$. Here flat means $|\operatorname{tr}\sigma D_z|^2=1/26$ for all $z\ne0$, i.e. (R1). Then every pure state has $P\ge\frac1{13}+\frac{\delta^2}{234}$.

*Proof.* Let $\rho$ be pure with Weyl coefficients $d(z)$. Purity gives $\frac1{25}\sum_z|d(z)|^2=1$. Since $P=\frac1{25}\sum_z|d(z)|^4$, put $r=26^{-1/2}$; then $\sum_{z\ne0}(|d|^2-r^2)=24-624r^2=0$. Hence
$$P-\tfrac1{13}=\tfrac1{25}\textstyle\sum_{z\ne0}(|d(z)|^2-r^2)^2.$$

**Step 1 (flat replacement).** Define $\tilde d(0)=1$ and $\tilde d(z)=r\,d(z)/|d(z)|$ for $z\ne0$. At zeros of $d$, choose phases so that $\tilde d(-z)=\overline{\tilde d(z)}$. Then $\tilde\rho=\frac1{25}\sum\tilde d(z)D_z^\dagger$ is flat, Hermitian and of trace one.

**Step 2 (distance).** We have $(|d|-r)^2r^2\le(|d|-r)^2(|d|+r)^2$, i.e. $(|d|-r)^2\le26(|d|^2-r^2)^2$. With Weyl–Parseval,
$$\|\rho-\tilde\rho\|_F^2=\tfrac1{25}\textstyle\sum_{z\ne0}(|d|-r)^2\le26\,(P-\tfrac1{13}).$$

**Step 3 (cubic trace).** Put $X_t=\tilde\rho+t\Delta$ with $\Delta=\rho-\tilde\rho$. Both endpoints have $\|\cdot\|_F=1$, so $\|X_t\|_F\le1$. Then
$$\big|\tfrac{d}{dt}\operatorname{tr}X_t^3\big|=3|\operatorname{tr}X_t^2\Delta|\le3\|X_t\|_F^2\|\Delta\|_F\le3\|\Delta\|_F .$$
Integrating from $t=0$ to $t=1$ gives
$$\delta\le1-\operatorname{tr}\tilde\rho^3=\operatorname{tr}\rho^3-\operatorname{tr}\tilde\rho^3\le3\|\Delta\|_F\le3\sqrt{26(P-1/13)}.\ \square$$

If an $\mathbb F_5^2$ SIC exists, the hypothesis fails for every $\delta>0$. So a certified $\delta$ is equivalent in strength to non-existence plus a constant. **No certified $\delta>0$ is available.** The proposition and its proof are due to the reviewer of draft 1 and are re-checked here.

## 6. Numerical diagnostics for the remaining branches (no claims)

All runs use the float model of `search.py`, whose selftest checks three things:
* class values against direct permutation sums: $2.8\cdot10^{-15}$;
* (B$_\rho$): $4.7\cdot10^{-16}$;
* gradients: $1.7\cdot10^{-10}$.

**What the runs are.** Each run optimises an auxiliary variable $\tau$ with $p_{L,k}\ge\tau$ (and, in `parity.py`, $(1-f(w))/25\ge\tau$), subject to the equalities.
* SLSQP *receives* the equalities as constraints, but its returned iterates need not satisfy them.
* `search2.py` (L-BFGS-B) only penalises violations.
* `search.py` and `search2.py` also impose or penalise an upper bound on the other orbit value; `continue.py` does not.

So $\tau$ is an optimiser variable, not a feasibility margin. At an iterate, the relevant inequality slack is $\min\{\min p,(1-\max f)/25\}$, and it is meaningful only where the equality residual is small. SLSQP termination certifies nothing.

**Budget.** Several archived runs exceeded the five-minute budget:
* continuation A: 1620 s;
* `continue.py` B before polish: 1230 s;
* individual `search2.py` jobs: 844–1041 s;
* `search.py` run A 2: 774 s;
* a `parity.py` mode A resume: 1131 s, stopped by hand.

The reviewer's bounded replay (`…_review1_replay.py`/`.out`, 90 s) reproduces representative behaviour. It also re-evaluates all 45 saved endpoints; none passes even a floating screening tolerance for full feasibility.

| system | observation at saved endpoints (diagnostic only) |
|---|---|
| (R1)–(R4)+(R5) | No endpoint is feasible. Continuation A ends at $\delta=v_A-M_3=0$ with equality residual $\approx0.79$. The `search.py` A run has $E_3$ residual $\approx0.011$ with $\min p\approx-0.025$. |
| (R1)–(R4)+(R5c)+$v_A\le1$ | Stalls with $\min p\approx-0.026$, with $v_A\le1$ active. |
| (R1)–(R4)+(R6) | SLSQP end points have $\min p\in[-0.033,-0.021]$ and $\max f\in[1.97,2.91]$. |
| (R1)–(R4)+(R5c)+(R6) | End point $\min p=-0.027$, $\max f=2.47$. |
| (R1)–(R4)+(R5)+(R6) | Equality residuals $2.4\cdot10^{-2}$ and $0.6$; nothing near feasibility. |

Local optimisation over a 312-dimensional torus gives no evidence about global infeasibility.

**Conjecture 4 (open).** (R1)–(R4)+(R6) is infeasible.

If true, it implies non-existence of $\mathbb F_5^2$ SICs, because every constraint is necessary. Then $P>1/13$ for all states, and by compactness $\min P>1/13$, though without a constant. The conjecture would be false if such a SIC exists. There is no certificate.

## 7. Gap analysis

**Proved.**
* Theorem 1: the full requested system is equivalent to SIC existence.
* Proposition 2.
* Lemma 1, now with an exact proof.
* Theorem W: certified feasibility of (R1)–(R4)+(R5c).
* Lemma 3: both certified witnesses violate (R6).
* Proposition 5: a conditional bridge.

**Open.**
* Feasibility of (R1)–(R4)+(R5).
* Feasibility of (R1)–(R4)+(R6), with or without (R5)/(R5c).
* The full system, which is exactly the SIC question.

There is no strict gap and no $\varepsilon$. $\texttt{proven\_L}=1/13$ is unchanged.

**What would close the gap.**
1. *An exact or interval infeasibility certificate* for (R1)–(R4)+(R5), or for (R1)–(R4)+(R6). Degree-$\le12$ SOS/Macaulay relaxations are recorded dead ends. A new certificate would need F$_5^2$-specific structure. One untried idea: the polytope cut out by (R2), (R6), $\sum_kp_{L,k}=1$ and the shared-$d(z)$ compatibility relations, combined with $\sum_kp_{L,k}^2=1/13$ per $L$ and (R3)/(R4) as power-sum constraints.
2. *An interval-certified witness* of (R1)–(R4)+(R6), or of (R1)–(R4)+(R5). Either would close only that specific constraint set. Further necessary linear inequalities $\operatorname{tr}\rho Q\ge0$ ($Q\succeq0$) and the remaining orbit equalities would still be available. A witness of the *full* system would be a SIC (Theorem 1).
3. *A quantitative $\varepsilon$.* By Proposition 5, a certified $\delta$ with $\operatorname{tr}\sigma^3\le1-\delta$ on (R1) gives $\varepsilon=\delta^2/234$. Alternatively, a certified dual with explicit slack for an infeasible proper subsystem, plus explicit constants linking constraint violation to $P-1/13$.

## 8. Files (`analysis/`)

* `aletheia_c14-r5-cubic_draft2_exact.py` / `.out`: **exact** check of Lemma 1(i) and of the Lagrangian count/cover (new).
* `aletheia_c14-r5-cubic_certify.py` / `.out` / `_data.json`: main Krawczyk certificate for Theorem W. Its printed decimals are approximations, not enclosures. Replay: `…_certify.review1.out`.
* `aletheia_c14-r5-cubic_review1_interval.py` / `.out`: independent interval certificate. It is the source of every enclosure stated in §4 and in Lemma 3.
* `aletheia_c14-r5-cubic_prior-c13*.review1.out`: replays of the c13 certificates.
* Diagnostics only (§6): `search.py`, `search2.py`, `continue.py`, `parity.py`, their `.out`/`.json` files, and `…_review1_replay.py`/`.out`.
