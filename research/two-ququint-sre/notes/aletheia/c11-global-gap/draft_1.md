# c11-global-gap — Draft 1 (Generator)

**Status.** I have **not** proved any global bound $L>1/13$, and I have not proved the conjecture. This draft proves:

- a self-contained spectral reformulation, with the exact equality $P-\tfrac1{13}=\|B_{\rm even}-I_{13}/13\|_F^2$;
- an exact Clifford covariance and Weyl characteristic for the sum-port state $Q$;
- the exact Alltop spectrum;
- a family of single-eigenvalue bounds, which contains the frame bound as a special case;
- an **exact refutation** of the natural spectral route to $49/625$ ($\lambda_{\min}(B_{\rm even})\le 1/25$ is false);
- a structure theorem for a putative $\mathbb Z_5^2$ SIC;
- a **qualitative, subclass-only** field obstruction;
- a gap analysis.

Every computational claim is reproduced by `analysis/aletheia_c11-global-gap_certify.py` (output in `.out`), which uses exact integer and rational arithmetic. The two other scripts are labelled exploratory (floating point) and are not used in any proof.

---

## 0. Conventions

- $V=\mathbb F_5^2$ and $\omega=e^{2\pi i/5}$.
- Inverses are taken in $\mathbb F_5$; for example $2^{-1}=3$.
- For $u,v\in V$ define $(T_u\phi)(y)=\phi(y-u)$, $(M_v\phi)(x)=\omega^{v\cdot x}\phi(x)$, and $A_{u,v}=T_uM_v$.
- One checks $M_vT_{u'}=\omega^{v\cdot u'}T_{u'}M_v$, hence $A_wA_{w'}=\omega^{b\cdot a'}A_{w+w'}$ for $w=(a,b)$, $w'=(a',b')$.
- For unit $\psi\in\mathbb C^{V}$:
$$c(u,v)=\sum_x\overline{\psi(x+u)}\,\omega^{v\cdot x}\psi(x)=\langle\psi|A_{u,v}|\psi\rangle .$$
  The second equality: substitute $y=x+u$ in $\langle\psi|A_{u,v}\psi\rangle=\sum_y\overline{\psi(y)}\omega^{v\cdot(y-u)}\psi(y-u)$.
- $q=|c|^2$ and $P=\frac1{25}\sum_{z\in V^2}q(z)^2$.
- The $A_z/5$ are Hilbert–Schmidt orthonormal, so for Hermitian $X$ on $\mathbb C^{V}$:
$$\operatorname{tr}X^2=\tfrac1{25}\sum_z|\operatorname{tr}(XA_z)|^2 \qquad\text{(Weyl–Parseval).}$$

**Beam splitter.** $C|x,y\rangle=|\tfrac{x+y}2,\tfrac{x-y}2\rangle$ is a permutation of the basis of $\mathbb C^V\otimes\mathbb C^V$, with inverse $|s,d\rangle\mapsto|s+d,s-d\rangle$, so it is unitary. Put:
$$\xi:=C(\psi\otimes\psi),\qquad \xi(s,d)=\psi(s+d)\psi(s-d),$$
$$Q:=\operatorname{tr}_d|\xi\rangle\langle\xi|\ (\text{sum port}),\qquad B:=\operatorname{tr}_s|\xi\rangle\langle\xi|\ (\text{relative port}).$$
Explicitly:
- $Q(s,s')=\sum_d\xi(s,d)\overline{\xi(s',d)}$ and $B(d,e)=\sum_s\xi(s,d)\overline{\xi(s,e)}$;
- $\operatorname{tr}Q=\operatorname{tr}B=\|\xi\|^2=1$.

Since $\xi(s,-d)=\xi(s,d)$, every row $\xi(s,\cdot)$ lies in the 13-dimensional even space
$$E=\{f:f(-d)=f(d)\},\qquad \text{orthonormal basis } e_0,\ (e_d+e_{-d})/\sqrt2\ \ (12\text{ pairs } \pm d).$$
Write $B_{\rm even}$ for the $13\times13$ matrix of $B|_E$; note $B$ vanishes on $E^\perp$.

---

## 1. Port characteristics and the spectral form of $P$

**Lemma 1.1 (exact beam-splitter action).** For $u_i,v_i\in V$:
$$C(A_{u_1,v_1}\otimes A_{u_2,v_2})C^\dagger=A_{\frac{u_1+u_2}2,\,v_1+v_2}\otimes A_{\frac{u_1-u_2}2,\,v_1-v_2}.$$

*Proof.* The translation part:
$$C^\dagger|s,d\rangle=|s+d,s-d\rangle\ \xrightarrow{T_{u_1}\otimes T_{u_2}}\ |s+d+u_1,s-d+u_2\rangle\ \xrightarrow{C}\ |s+\tfrac{u_1+u_2}2,\,d+\tfrac{u_1-u_2}2\rangle .$$
The phase part: $M_{v_1}\otimes M_{v_2}$ multiplies $|s+d,s-d\rangle$ by
$$\omega^{v_1\cdot(s+d)+v_2\cdot(s-d)}=\omega^{(v_1+v_2)\cdot s+(v_1-v_2)\cdot d}.$$
Conjugation is multiplicative, so the product $T\,M$ maps as stated. $\square$

**Theorem 1.2 (sum-port characteristic; purity identity).** For all $(u,v)$:
$$\operatorname{tr}(QA_{u,v})=c(u,3v)^2 .$$
Consequently:
1. $P=\operatorname{tr}Q^2=\operatorname{tr}B^2=\operatorname{tr}B_{\rm even}^2$.
2. $\operatorname{rank}Q=\operatorname{rank}B\le13$, and $Q$ and $B_{\rm even}$ have the same nonzero spectrum.
3. Writing $\lambda_1,\dots,\lambda_{13}$ for the eigenvalues of $B_{\rm even}$:
$$P-\tfrac1{13}=\sum_{i=1}^{13}\Big(\lambda_i-\tfrac1{13}\Big)^2=\Big\|B_{\rm even}-\tfrac1{13}I_{13}\Big\|_F^2. \tag{1.1}$$

*Proof.* Start from
$$\operatorname{tr}(QA_{u,v})=\sum_{s,d}\overline{\xi(s+u,d)}\,\omega^{v\cdot s}\xi(s,d).$$
Substitute $x=s+d$, $y=s-d$; this is a bijection because $2\in\mathbb F_5^\times$. Then $v\cdot s=3v\cdot x+3v\cdot y$, so the sum factors as
$$\Big(\sum_x\overline{\psi(x+u)}\omega^{3v\cdot x}\psi(x)\Big)\Big(\sum_y\overline{\psi(y+u)}\omega^{3v\cdot y}\psi(y)\Big)=c(u,3v)^2 .$$

1. By Weyl–Parseval, $\operatorname{tr}Q^2=\frac1{25}\sum_{u,v}|c(u,3v)|^4=P$, since $v\mapsto 3v$ is a bijection.
2. $Q$ and $B$ are the two marginals of the pure state $|\xi\rangle\langle\xi|$. By the Schmidt decomposition they have the same nonzero spectrum, and their rank is at most $\dim E=13$. Hence also $\operatorname{tr}B^2=\operatorname{tr}B_{\rm even}^2=P$.
3. This follows from $\sum\lambda_i=1$. $\square$

*Remarks.*
- (1.1) is the even-space form of the Round-7 identity $P-1/13=\|B-t(I+J)\|_F^2$ in `notes/notebook.md`. The derivation here is independent.
- The identity "stabilizer 4-norm = purity of the self-convolution" is, as far as I can tell, the $n=2$, $d=5$ instance of the quantum-convolution identities of Bu–Gu–Jaffe:
  - K. Bu, W. Gu, A. Jaffe, *Discrete quantum Gaussians and central limit theorem*, arXiv:2302.08423;
  - K. Bu, W. Gu, A. Jaffe, *Stabilizer testing and magic entropy*, arXiv:2306.09292.
- It is closely related to the Bell-difference-sampling analysis of D. Gross, S. Nezami, M. Walter, *Schur–Weyl duality for the Clifford group with applications*, Commun. Math. Phys. 385 (2021) 1325–1393.
- I make no novelty claim for Theorem 1.2 itself.
- The bound $P\ge1/13$ is now the rank–purity inequality $\operatorname{tr}X^2\ge1/\operatorname{rank}X$.

**Lemma 1.3 (Clifford covariance of $Q$).** For every element $G$ of the two-ququint Clifford group, $Q(G\psi)=V_GQ(\psi)V_G^\dagger$ for some unitary $V_G$. In particular, the spectrum of $Q$ (and of $B_{\rm even}$) is Clifford invariant.

*Proof.*
- **Displacements.** Lemma 1.1 with $z_1=z_2=(a,b)$ gives
$$C(A_{a,b}\otimes A_{a,b})C^\dagger=A_{a,2b}\otimes I,$$
  which is a product unitary.
- **Symplectic part.** For $S\in Sp(4,\mathbb F_5)$, Lemma 1.1 says $C$ normalises the two-copy Weyl group and induces
$$\Gamma(z_1,z_2)=(E(z_1+z_2),E(z_1-z_2)),\qquad E(u,v)=(u/2,v).$$
  Hence $\Gamma(S\oplus S)\Gamma^{-1}=T\oplus T$ with $T=ESE^{-1}$. Here $E$ is a similitude, multiplying the form $[z,z']=u\cdot v'-v\cdot u'$ by $1/2$, so $T$ is symplectic.
- **Identifying the conjugated unitary.** Let $U_S,U_T$ be Weil-representation unitaries. For odd $p$ these exist and satisfy $U_SA_zU_S^\dagger\propto A_{Sz}$; see D. Gross, *Hudson's theorem for finite-dimensional quantum systems*, J. Math. Phys. 47 (2006) 122107. Put
$$X=C(U_S\otimes U_S)C^\dagger,\qquad Z=X(U_T\otimes U_T)^\dagger .$$
  Then $ZA_wZ^\dagger=\chi(w)A_w$ for all $w\in\mathbb F_5^8$, with $|\chi|=1$.
  - Multiplicativity of conjugation and $A_wA_{w'}\propto A_{w+w'}$ give $\chi(w+w')=\chi(w)\chi(w')$, so $\chi$ is a character of $\mathbb F_5^8$.
  - Every character is a commutation character $w\mapsto A_aA_wA_a^\dagger A_w^\dagger$ for some $a$, because the symplectic form is nondegenerate.
  - So $ZA_a^\dagger$ commutes with all $A_w$. These span the full matrix algebra, so $Z\propto A_a=A_{a_1}\otimes A_{a_2}$.
  - Thus $X\propto(A_{a_1}U_T)\otimes(A_{a_2}U_T)$ is a product unitary $V\otimes V'$.
- **Conclusion.** Since $C(G\otimes G)C^\dagger$ is a product unitary,
$$Q(G\psi)=\operatorname{tr}_d\big[(V\otimes V')\,|\xi\rangle\langle\xi|\,(V\otimes V')^\dagger\big]=VQ(\psi)V^\dagger. \qquad\square$$

---

## 2. Single-eigenvalue bounds (Schur-convexity, not SOS)

**Lemma 2.1.** Let $\mu$ be any eigenvalue of $B_{\rm even}(\psi)$. Then
$$P(\psi)\ \ge\ g(\mu):=\tfrac1{13}+\tfrac{13}{12}\big(\mu-\tfrac1{13}\big)^2=\frac{13\mu^2-2\mu+1}{12}.$$
More generally, the bound holds with $\mu$ replaced by:
- $\langle a|B_{\rm even}|a\rangle$, for any unit $a\in E$;
- $\langle b|Q|b\rangle$, for any unit $b\in\mathbb C^V$ with $\langle b|Q|b\rangle\ge\frac1{13}$.

*Proof.*
- **Eigenvalue case.** The other 12 eigenvalues sum to $1-\mu$, so by Cauchy–Schwarz
$$P=\sum\lambda_i^2\ge\mu^2+\frac{(1-\mu)^2}{12}.$$
  Expanding, $\mu^2+(1-\mu)^2/12-1/13=(13\mu-1)^2/156$.
- **Rayleigh-quotient cases.** $\lambda_{\min}\le x\le\lambda_{\max}$ for a Rayleigh quotient $x$. The function $g$ is increasing in $|x-1/13|$, so $g(x)\le\max(g(\lambda_{\min}),g(\lambda_{\max}))$, and both are lower bounds for $P$.
- **$Q$ case.** $\lambda_{\max}(Q)=\lambda_{\max}(B_{\rm even})$ by Theorem 1.2(2). (The lower end of $Q$'s spectrum is $0$ when the rank is below 25, which is why only the condition $\ge 1/13$ is used there.) $\square$

**Proposition 2.2 (the frame bound is the case $a=e_0$).** $\langle e_0|B_{\rm even}|e_0\rangle=\sum_x|\psi(x)|^4$, the collision probability $s_{L_0}$ of the computational stabilizer basis.

The Round-1 frame bound for a Lagrangian with collision probability $s$ is
$$\tfrac1{25}\Big[1+\tfrac{(25s-1)^2}{24}+\tfrac{(25-25s)^2}{600}\Big].$$
Expanding, $\frac1{25}\cdot\frac{16250s^2-2500s+1250}{600}=\frac{13s^2-2s+1}{12}=g(s)$. So Lemma 2.1 with $a=e_0$ reproduces the frame bound exactly, and by Lemma 1.3 the same holds for every Lagrangian.

New test vectors therefore give new bounds. Because $Q$ has Weyl coefficients $c^2$ (Theorem 1.2), Rayleigh quotients of $Q$ see the **phases** of $c$, which the $q$-only frame bound cannot.

Example: by Lemma 1.3, the stabilizer-state quotients $\langle b|Q|b\rangle$ equal the convolution values $(p_L*p_L)(y)$ of stabilizer-basis distributions, since $Q(s,s)=\sum_xp(x)p(2s-x)$ with $p=|\psi|^2$. This gives the labelled subclass bound
$$P\ge g(M(\psi))\quad\text{whenever}\quad M(\psi):=\max_{b\ \text{stabilizer}}\langle b|Q(\psi)|b\rangle\ge\tfrac1{13}.$$

*Exploratory, floating point, not claimed* (`analysis/aletheia_c11-global-gap_stabQ.py` and `.out`):
- On 10 random states and 10 numerical local minima, this $M$-bound never beat the frame bound.
- At every sampled local minimum, $M(\psi)<1/13$, so it gives nothing there.

---

## 3. The Alltop spectrum (exact)

**Theorem 3.1.** Let $\psi(x)=\frac15\omega^{\operatorname{Tr}(x^3)}$, with $V\cong\mathbb F_{25}=\mathbb F_5[t]/(t^2-2)$; this is `engine.core.alltop_f25`. Then
$$B(d,e)=\tfrac1{25}[\,e=\pm d\,],$$
so $B_{\rm even}=\operatorname{diag}(\tfrac1{25},\tfrac2{25},\dots,\tfrac2{25})$, $\lambda_{\min}=1/25$, $\lambda_{\max}=2/25$, and $P=\frac1{625}+12\cdot\frac4{625}=\frac{49}{625}$.

*Proof.*
- In $\mathbb F_{25}$, $(s+d)^3+(s-d)^3=2s^3+6sd^2$. Hence
$$\xi(s,d)\overline{\xi(s,e)}=\tfrac1{625}\,\omega^{\operatorname{Tr}(6s(d^2-e^2))}.$$
- $(s,y)\mapsto\operatorname{Tr}(sy)$ is a nondegenerate $\mathbb F_5$-bilinear form, so $\sum_s\omega^{\operatorname{Tr}(sy)}=25[y=0]$. This gives $B(d,e)=\frac{1}{25}[d^2=e^2]=\frac1{25}[e=\pm d]$.
- On $e_0$ the value is $1/25$. On $(e_d+e_{-d})/\sqrt2$ with $d\ne0$, $B$ acts as $\frac1{25}(I+J)$ with $Jf(d)=f(-d)$, giving $2/25$.

The script verifies the 625 entries exactly in $\mathbb Z[\omega]$ (Part A). $\square$

As a check of (1.1):
$$\|B_{\rm even}-I/13\|_F^2=\big(\tfrac1{25}-\tfrac1{13}\big)^2+12\big(\tfrac2{25}-\tfrac1{13}\big)^2=\tfrac{144+12}{105625}=\tfrac{12}{8125}=\tfrac{49}{625}-\tfrac1{13}.$$

---

## 4. The natural spectral routes, and an exact refutation

By Lemma 2.1 and $g(1/25)=\frac{13/625-2/25+1}{12}=\frac{49}{625}$:

> **(R-min)** If $\lambda_{\min}(B_{\rm even}(\psi))\le\frac1{25}$ for every unit $\psi$, then $P\ge\frac{49}{625}$ globally, i.e. the full conjecture.

Equivalently, Alltop's spectrum would be extremal at the bottom. A majorisation version (the spectrum of every $B_{\rm even}$ majorises Alltop's) contains (R-min) as its $k=12$ partial-sum inequality.

**Theorem 4.1 (R-min is false; exact certificate).** Let
$$\psi^*=\big(a+ib\big)/10^4,$$
with the integer vectors $a,b\in\mathbb Z^{25}$ printed in `analysis/aletheia_c11-global-gap_certify.out` (Part B). Then
$$\lambda_{\min}\big(B_{\rm even}(\psi^*/\|\psi^*\|)\big)>\tfrac1{20}>\tfrac1{25}.$$

*Proof (exact rational arithmetic).*
- Let $G$ be the Gram matrix of the unnormalised columns $\xi(\cdot,d)$, $d\in\{0\}\cup\{\pm d\}/\pm$. Let $W=\operatorname{diag}(1,2,\dots,2)$ and $n=\|\psi^*\|^2\in\mathbb Q$.
- Then $B_{\rm even}=W^{1/2}GW^{1/2}/n^2$, so
$$B_{\rm even}-\theta I\succ0\iff G-n^2\theta W^{-1}\succ0,$$
  by congruence with $W^{-1/2}$. This is a Hermitian matrix with Gaussian-rational entries.
- Its real symmetric $26\times26$ embedding $\begin{psmallmatrix}\Re&-\Im\\ \Im&\Re\end{psmallmatrix}$ is positive definite iff the Hermitian matrix is.
- An exact `Fraction` $LDL^\top$ gives all 26 pivots positive for $\theta=1/25$ and for $\theta=1/20$, with smallest pivot about $1.3\times10^{-3}$.
- The script also confirms $\operatorname{tr}B_{\rm even}=1$ exactly. $\square$

The state $\psi^*$ was found by numerical maximisation of $\lambda_{\min}$; the value is $\approx 0.05148$. Its float purity is $P(\psi^*)\approx0.0905$, consistent with the conjecture.

Consequences:
- **(R-min) and the majorisation route are closed.** At $\psi^*$ the best single-eigenvalue bound from the bottom is $g(\lambda_{\min})<g(1/20)\approx0.07771<49/625$.
- **(R-max) cannot give $49/625$.** Alltop has $\lambda_{\max}=2/25$ and $g(2/25)=\frac1{13}+\frac1{97500}$. The best such a route could give is:

> **Conjecture S (open; numerically supported only).** $\min_\psi\lambda_{\max}(Q(\psi))=\frac2{25}$, attained at Alltop.
>
> If true, Lemma 2.1 gives the **global** bound $P\ge\frac1{13}+\frac1{97500}$.

  Floating-point evidence: numerical local minima of $P$ have $\lambda_{\max}\approx0.108$–$0.116$, and a crude minimisation of $\lambda_{\max}$ from random starts found nothing below $0.1025$ (`analysis/aletheia_c11-global-gap_explore.out`). This is **not** a proof, and Conjecture S is at least as hard as SIC non-existence. The difficulty of Conjecture S is exactly that of the problem: by (1.1) and compactness of the unit sphere, any global $L>1/13$ is equivalent to $\inf_\psi\|B_{\rm even}(\psi)-I/13\|_F>0$, i.e. a quantitative nonexistence of a $\mathbb Z_5^2$-covariant SIC.

---

## 5. Structure of a putative $\mathbb Z_5^2$ SIC

**Theorem 5.1.** Suppose $P(\psi)=1/13$. Then:
1. $B_{\rm even}=I_{13}/13$, and $\Pi:=13Q$ is a rank-13 orthogonal projection.
2. $\operatorname{tr}(\Pi A_{u,v})=13\,c(u,3v)^2$, so $|\operatorname{tr}(\Pi A_z)|=\frac12$ for $z\ne0$ ("flat" projector). Its Weyl coefficients are the squares of the Weyl coefficients of a pure state.
3. $\langle b|Q|b\rangle\le\frac1{13}$ for every unit $b$. In particular $(p_L*p_L)(y)\le\frac1{13}$ for every stabilizer basis $L$ and every $y$; $\sum_y(p_L*p_L)(y)^2=\frac7{169}$; and $\sum_{s'}|Q(s,s')|^2=Q(s,s)/13$ for all $s$.

*Proof.*
1. By (1.1), all $\lambda_i=1/13$. By Theorem 1.2(2), $Q$ then has exactly 13 eigenvalues $1/13$ and the rest $0$.
2. The trace formula is Theorem 1.2. For a SIC, $|c(z)|^2=1/26$ for $z\ne0$.
3. $\|Q\|=1/13$, and the Rayleigh quotients are the diagonal entries of $VQV^\dagger$ (Lemma 1.3). The sum of squares is Parseval for $\widehat{p*p}=\hat p^2$ with $|\hat p(v)|^2=|c(0,v)|^2=\frac1{26}$ ($v\ne0$): $\frac1{25}(1+24/676)=7/169$. The last identity is $Q^2=Q/13$. $\square$

*Remark (no contradiction from flatness alone).* Flat rank-13 projectors exist. Take the parity $R|x\rangle=|-x\rangle$: its $+1$ eigenspace has dimension 13, and $(R\,T_uM_v)|x\rangle=\omega^{v\cdot x}|-x-u\rangle$ has exactly one diagonal entry ($x=-u/2$), of modulus 1. So $\Pi_0=(I+R)/2$ has $|\operatorname{tr}(\Pi_0A_z)|=\frac12$ for $z\ne0$. Any obstruction must therefore use the *square* structure in Theorem 5.1(2). If $\Pi$ were a Clifford image of $\Pi_0$, then $c(z)=\pm\,\omega^{k(z)}/\sqrt{26}$, which Theorem 6.2 below excludes.

---

## 6. Field obstruction (qualitative, subclass only)

**Lemma 6.1 (purity as twisted convolution; all pure states).** With $w=(a,b)$ and $z=(a_z,b_z)$:
$$\sum_{w\in V^2}c(w)\,c(z-w)\,\omega^{-b\cdot(a_z-a)}=25\,c(z).$$

*Proof.*
- Weyl expansion: $\rho=|\psi\rangle\langle\psi|=\frac1{25}\sum_z\overline{c(z)}A_z$.
- Expand $\rho^2=\rho$ using $A_wA_{w'}=\omega^{b\cdot a'}A_{w+w'}$ (§0), compare coefficients of $A_z$, and conjugate.

Floating sanity check: Part C of the certify script, error $<2\times10^{-14}$. $\square$

**Theorem 6.2 (no "small-conductor" $\mathbb Z_5^2$ SIC).** Let $\psi$ be a $\mathbb Z_5^2$-covariant SIC fiducial, i.e. $q(z)=1/26$ for all $z\ne0$. Put $u(z)=\sqrt{26}\,c(z)$, $z\ne0$, so $|u|=1$. Then
$$\sqrt{26}\in\mathbb Q\big(\omega,\{u(z)\}_{z\ne0}\big).$$
Hence there is **no** such SIC whose normalised overlaps $u(z)$ all lie in a cyclotomic field $\mathbb Q(\zeta_N)$ with $104\nmid N$. This includes all SICs with $u(z)\in\pm\mu_{10}$ ("sign × character" overlaps).

*Proof.*
- In Lemma 6.1 the terms $w=0$ and $w=z$ both equal $c(z)$, because $c(0)=1$ and their phases are $1$. So
$$\sum_{w\ne0,z}u(w)u(z-w)\,\omega^{-b\cdot(a_z-a)}=26\cdot23\,c(z)=23\sqrt{26}\,u(z).$$
- Divide by $23u(z)\ne0$ to get the field claim.
- If all $u(z)\in\mathbb Q(\zeta_N)$, then $\sqrt{26}\in\mathbb Q(\zeta_M)$ with $M=\operatorname{lcm}(N,5)$.
- By the conductor–discriminant formula (L. C. Washington, *Introduction to Cyclotomic Fields*, GTM 83, 2nd ed., Ch. 3), $\mathbb Q(\sqrt{26})$ has conductor $|{\rm disc}|=104$, since $26\equiv2\pmod 4$. So $\sqrt{26}\in\mathbb Q(\zeta_M)$ iff $104\mid M$.
- Since $\gcd(5,104)=1$, this holds iff $104\mid N$. $\square$

*Caveat.* This is qualitative and excludes only a subclass. It is the $\mathbb Z_5^2$ analogue of the well-known appearance of $\sqrt{d+1}$ in Weyl–Heisenberg SIC fields; see e.g. M. Appleby, S. Flammia, G. McConnell, J. Yard, *SICs and algebraic number theory*, Found. Phys. 47 (2017) 1042–1059. Those results concern $\mathbb Z_d$, not $\mathbb Z_5^2$. The theorem gives **no** quantitative gap: states near a hypothetical SIC are not constrained by field membership. Compactness converts "no SIC exists" into "some $L>1/13$", but with an ineffective constant.

---

## 7. Gap analysis

**Proved** (rigorous; exact certificates where computational):
- Theorems 1.2 and 3.1, Lemmas 1.1, 1.3, 2.1 and 6.1, and Proposition 2.2.
- Theorem 4.1 (refutation of the $\lambda_{\min}\le1/25$ / majorisation route).
- Theorem 5.1 (SIC structure).
- Theorem 6.2 (subclass field obstruction).

**Not proved:**
- any global $L>1/13$;
- the conjecture $P\ge49/625$;
- non-existence of a $\mathbb Z_5^2$-covariant SIC.

**Why the spectral picture alone cannot close the gap.** Equation (1.1) shows that $P$ depends only on the spectrum of the $13\times13$ PSD trace-one matrix $B_{\rm even}(\psi)$. A global $L$ needs a uniform statement about the set of spectra
$$\mathcal S=\{\operatorname{spec}B_{\rm even}(\psi)\}.$$
- Every single-eigenvalue statement is either false at the bottom (Theorem 4.1) or bounded by $g(2/25)=1/13+1/97500$ at the top (Alltop).
- Therefore $49/625$ needs a genuinely two-sided spectral constraint. One that is not a majorisation inequality, since the $k=12$ case fails.

**What would close the gap**, in decreasing order of what it gives:
1. **Full conjecture.** Identify the true constraint on $\mathcal S$. Theorem 4.1 shows it is not "$\lambda_{\min}\le1/25$". A natural candidate to test is a joint inequality $\Phi(\lambda_{\min},\lambda_{\max})\le0$ that is tight at Alltop $(1/25,2/25)$ and is respected by $\psi^*$.
2. **$L=1/13+1/97500$.** Prove Conjecture S. A route: exhibit, for each $\psi$, an explicit unit test vector $b(\psi)\in\mathbb C^V$, depending polynomially on $\psi$, with
$$\langle b|Q|b\rangle\ge\tfrac1{13}+\varepsilon .$$
   Stabilizer test vectors fail (§2, numerics), so $b$ must be $\psi$-dependent. Rows of $Q$ itself give
$$\lambda_{\max}\ge(Q^2)(s,s)/Q(s,s),$$
   and controlling these quotients uniformly is the open step.
3. **Any $L>1/13$ (effective).** Make Theorem 6.2 quantitative. For example, bound from below the residual of the system $\{|c(z)|^2=1/26\}$ by an effective Łojasiewicz inequality on the compact sphere; this needs an explicit algebraic description of the empty real variety. Alternatively, carry out the Round-11 validated interval cover of the local problem (conference_10). Both are beyond this draft.
4. **Qualitative $P>1/13$.** This is equivalent to SIC non-existence. Theorem 5.1 reduces it to: no pure state has $\{c(u,3v)^2\}_z$ equal to $\frac1{13}\times$ the Weyl coefficients of a flat rank-13 projector. This is still open here.

**Dead-end compliance.** No SOS, characteristic-SDP, DPS/PPT, or Macaulay certificate is used. The new ingredients are:
- the Schur-convexity single-eigenvalue lemma;
- the sum-port/relative-port Clifford covariance;
- the exact Alltop spectrum;
- the exact counter-certificate to the $\lambda_{\min}$ route;
- the field obstruction.

## Files
- `analysis/aletheia_c11-global-gap_certify.py` → `.out`: exact Part A (Alltop $B$ in $\mathbb Z[\omega]$), exact Part B (rational $LDL^\top$ for $\psi^*$), and floating sanity Part C.
- `analysis/aletheia_c11-global-gap_explore.py` → `.out`: exploratory spectra and optimisation; float, not claimed.
- `analysis/aletheia_c11-global-gap_stabQ.py` → `.out`: exploratory $M(\psi)$ vs frame bound; float, not claimed.

