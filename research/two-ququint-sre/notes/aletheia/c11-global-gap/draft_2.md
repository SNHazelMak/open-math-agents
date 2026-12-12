# c11-global-gap — Draft 2 (Reviser)

**Status (unchanged headline).** No global bound $L>1/13$ is proved, the conjecture $P\ge 49/625$ is not proved, and non-existence of a $\mathbb Z_5^2$-covariant SIC is not proved. **Best proven global lower bound: $1/13$.**

What this draft proves (all subclass results are labelled as such):

| # | Statement | Scope |
|---|---|---|
| T1.2 | $P-\tfrac1{13}=\|B_{\rm even}-I_{13}/13\|_F^2$; $\operatorname{tr}(QA_{u,v})=c(u,3v)^2$ | all $\psi$ |
| L2.1 / P2.2 | $P\ge g(\mu)$ for any eigenvalue / Rayleigh quotient $\mu$; frame bound $=$ case $a=e_0$ | all $\psi$ |
| **T2.3** | $P\ge 49/625$ if **some** stabilizer basis has collision probability $s_L=1/25$ or $s_L\ge 37/325$ | **subclass** |
| T3.1 | Alltop spectrum $(1/25,(2/25)^{12})$ | exact |
| T4.1 | $\lambda_{\min}(B_{\rm even})\le1/25$ is **false** (frozen exact witness) | exact refutation of a route |
| T5.1 | structure of a putative $\mathbb Z_5^2$ SIC (flat rank-13 projector of squared overlaps) | necessary conditions |
| T6.2 | no $\mathbb Z_5^2$ SIC with overlap phases in $\mu_N$, $104\nmid N$ | qualitative, **subclass** |
| **T6.3** | $P\ge \tfrac1{13}+\big(25\cdot4349^2\cdot741^{2(2\varphi(M)-1)}\big)^{-1}$, $M=\operatorname{lcm}(N,5)$, for states whose nonzero-overlap phases lie in $\mu_N$, $104\nmid N$ (e.g. $N=10$: $\tfrac1{13}+1/(25\cdot4349^2\cdot741^{14})$) | quantitative, **subclass** |

T6.3 is the verifier's observation in `review_1.md` (§"Exact subclass strengthening"), here written out in full, generalised from $\mu_{10}$ to $\mu_N$ and with slightly sharper constants ($4349$, $741$ instead of $5148$, $761$).

**Computations.** All exact claims are asserted in `analysis/aletheia_c11-global-gap_certify2.py` (output `…_certify2.out`; pure-Python integers/`Fraction`, no optimiser, single-threaded, under a minute). The draft-1 scripts `…_certify.py`, `…_explore.py`, `…_stabQ.py` remain as provenance: `…_certify.py` generated the witness by floating optimisation and is **superseded** by the frozen check; the other two are floating-point exploration and are used in no proof. The verifier's independent checker `…_verify_fixed.py`/`.out` agrees with `certify2.out` on every exact quantity.

### Changes from Draft 1 (responding to review_1)
1. (Issue 1) $B_{\rm even}=W^{1/2}\,\overline G\,W^{1/2}/n^2$ (§4); the comment in `certify.py` was corrected. The witness has a nonzero imaginary off-diagonal entry, so the conjugate matters for the matrix but not for positivity/spectrum.
2. (Issue 2) The witness integers are frozen in `certify2.py`; all exact checks are `assert`s; the eigenvalue enclosure $51459\cdot10^{-6}<\lambda_{\min}<51460\cdot10^{-6}$ is for the **printed** witness and is certified exactly. The float value $0.0514809\ldots$ (unrounded optimiser output) is no longer quoted as the witness value.
3. (Issue 3) Numerical ranges now cover all optimiser outputs (`localmin3` has $\lambda_{\max}(Q)=0.08000$, i.e. it is Alltop-like); local minimality is not claimed. Added: no fixed probe can work, since the Weyl-displacement average of $Q$ is $I/25$.
4. (Issue 4) Lemma 1.3 now states $V_G$ is Clifford; Prop. 2.2 uses transitivity of $Sp(4,\mathbb F_5)$ on Lagrangians; the convolution identification states input Lagrangian $L$ $\mapsto$ output $EL$, outcome label $y=2s$.
5. (Issue 5) Flatness of a SIC and the variance identity are derived in §5; the parity remark is restricted to "flatness and rank alone"; the Clifford-orbit corollary is justified via $A_z^5=I$.
6. (Issue 6) Overclaims about Conjecture S and "necessary two-sided constraints" removed; the top-eigenvalue route is stated with the correct $\varepsilon$ dependence.
7. (Issue 7) Citations made precise (Bu–Gu–Jaffe sections/equations, Gross Thm 3, Washington Thm 3.11); AFMY marked as context only.
8. New: Theorem 2.3 (exact subclass reduction of the conjecture) and Theorem 6.3 (explicit subclass gap).

---

## 0. Conventions

- $V=\mathbb F_5^2$, $\omega=e^{2\pi i/5}$, inverses in $\mathbb F_5$ (e.g. $2^{-1}=3$), $\mu_N$ the $N$-th roots of unity.
- $(T_u\phi)(y)=\phi(y-u)$, $(M_v\phi)(x)=\omega^{v\cdot x}\phi(x)$, $A_{u,v}=T_uM_v$. From $M_vT_{u'}=\omega^{v\cdot u'}T_{u'}M_v$: $A_wA_{w'}=\omega^{b\cdot a'}A_{w+w'}$ for $w=(a,b)$, $w'=(a',b')$. Also $A_z^5=I$ (as $A_{u,v}^k=\omega^{\binom k2 v\cdot u}A_{ku,kv}$ and $\binom52\equiv0$).
- $c(u,v)=\sum_x\overline{\psi(x+u)}\omega^{v\cdot x}\psi(x)=\langle\psi|A_{u,v}|\psi\rangle$ (substitute $y=x+u$), $q=|c|^2$, $P=\frac1{25}\sum_zq(z)^2$.
- The $A_z/5$ are Hilbert–Schmidt orthonormal, so for any $X$: $\operatorname{tr}X^\dagger X=\frac1{25}\sum_z|\operatorname{tr}(XA_z)|^2$ (**Weyl–Parseval**). With $X=\rho=|\psi\rangle\langle\psi|$: $\sum_z q(z)=25$, hence $\sum_{z\ne0}q(z)=24$.
- **Variance identity.** Since $c(0)=1$,
$$P-\tfrac1{13}=\tfrac1{25}\sum_{z\ne0}\big(q(z)-\tfrac1{26}\big)^2. \tag{0.1}$$
  Proof: $\sum_{z\ne0}(q-\frac1{26})^2=\sum_{z\ne0}q^2-\frac{2\cdot24}{26}+\frac{624}{676}=\sum_{z\ne0}q^2-\frac{24}{26}$, and $\frac1{25}(1+\frac{24}{26})=\frac1{13}$.

**Beam splitter.** $C|x,y\rangle=|\tfrac{x+y}2,\tfrac{x-y}2\rangle$ (a basis permutation, inverse $|s,d\rangle\mapsto|s+d,s-d\rangle$). Put $\xi=C(\psi\otimes\psi)$, $\xi(s,d)=\psi(s+d)\psi(s-d)$,
$$Q(s,s')=\sum_d\xi(s,d)\overline{\xi(s',d)}\ \ (\text{sum port}),\qquad B(d,e)=\sum_s\xi(s,d)\overline{\xi(s,e)}\ \ (\text{relative port}),$$
$\operatorname{tr}Q=\operatorname{tr}B=1$. Since $\xi(s,-d)=\xi(s,d)$, $B$ is supported on the 13-dimensional even space $E$ with orthonormal basis $e_0$, $(e_d+e_{-d})/\sqrt2$; $B_{\rm even}$ denotes the $13\times13$ matrix of $B|_E$.

---

## 1. Port characteristics and the spectral form of $P$

**Lemma 1.1.** $C(A_{u_1,v_1}\otimes A_{u_2,v_2})C^\dagger=A_{\frac{u_1+u_2}2,v_1+v_2}\otimes A_{\frac{u_1-u_2}2,v_1-v_2}$.

*Proof.* Translations: $C^\dagger|s,d\rangle=|s+d,s-d\rangle\mapsto|s+d+u_1,s-d+u_2\rangle\mapsto C(\cdot)=|s+\frac{u_1+u_2}2,d+\frac{u_1-u_2}2\rangle$. Modulations multiply $|s+d,s-d\rangle$ by $\omega^{(v_1+v_2)\cdot s+(v_1-v_2)\cdot d}$. Conjugation is multiplicative. $\square$

**Theorem 1.2.** $\operatorname{tr}(QA_{u,v})=c(u,3v)^2$. Consequently (1) $P=\operatorname{tr}Q^2=\operatorname{tr}B^2=\operatorname{tr}B_{\rm even}^2$; (2) $Q$ and $B_{\rm even}$ have the same nonzero spectrum and rank $\le13$; (3) with $\lambda_1,\dots,\lambda_{13}$ the eigenvalues of $B_{\rm even}$,
$$P-\tfrac1{13}=\sum_i(\lambda_i-\tfrac1{13})^2=\|B_{\rm even}-\tfrac1{13}I_{13}\|_F^2.\tag{1.1}$$

*Proof.* $\operatorname{tr}(QA_{u,v})=\sum_{s,d}\overline{\xi(s+u,d)}\omega^{v\cdot s}\xi(s,d)$. Substitute $x=s+d$, $y=s-d$ (bijective as $2\in\mathbb F_5^\times$); $v\cdot s=3v\cdot x+3v\cdot y$, so the sum factors as $c(u,3v)^2$. (1): Weyl–Parseval and bijectivity of $v\mapsto3v$; (2): Schmidt decomposition of the pure state $\xi$, rows of $\xi$ lie in $E$; (3): $\sum\lambda_i=1$. $\square$

*Remarks.* (1.1) is an even-space form of the Round-7 identity in `notes/notebook.md`. The underlying construction is the quantum (Hadamard) convolution of Bu–Gu–Jaffe: K. Bu, W. Gu, A. Jaffe, *Stabilizer Testing and Magic Entropy via Quantum Fourier Analysis*, arXiv:2306.09292v2, §IV, Definition 21 and Lemma 22(2),(4), eqs. (34)–(37) (convolution, its Weyl product law up to phase convention, Clifford covariance); see also their *Discrete quantum Gaussians and central limit theorem*, arXiv:2302.08423v3, §4.6.1, Definition 80 and eq. (82). Related: D. Gross, S. Nezami, M. Walter, *Schur–Weyl duality for the Clifford group with applications*, CMP 385 (2021) 1325–1393. No novelty is claimed for Theorem 1.2. The bound $P\ge1/13$ is rank–purity $\operatorname{tr}X^2\ge1/\operatorname{rank}X$.

**Lemma 1.3 (Clifford covariance).** For every two-ququint Clifford unitary $G$ there is a **Clifford** unitary $V_G$ on $\mathbb C^V$ with $Q(G\psi)=V_GQ(\psi)V_G^\dagger$. In particular the spectra of $Q$ and $B_{\rm even}$ are Clifford invariant.

*Proof.* Displacements: Lemma 1.1 gives $C(A_{a,b}\otimes A_{a,b})C^\dagger=A_{a,2b}\otimes I$. Symplectic part: for $S\in Sp(4,\mathbb F_5)$ the map induced by $C$ on $\mathbb F_5^8$ is $\Gamma(z_1,z_2)=(E(z_1+z_2),E(z_1-z_2))$ with $E(u,v)=(u/2,v)$, so $\Gamma(S\oplus S)\Gamma^{-1}=T\oplus T$, $T=ESE^{-1}$. $E$ scales the form $[z,z']=u\cdot v'-v\cdot u'$ by $1/2$, so $T\in Sp(4,\mathbb F_5)$ and $S\mapsto ESE^{-1}$ is a bijection of $Sp(4,\mathbb F_5)$. Let $U_S,U_T$ be Weil unitaries, $U_SA_zU_S^\dagger\propto A_{Sz}$ (D. Gross, *Hudson's theorem for finite-dimensional quantum systems*, J. Math. Phys. 47 (2006) 122107, Theorem 3(1),(3)). Put $X=C(U_S\otimes U_S)C^\dagger$ and $Z=X(U_T\otimes U_T)^\dagger$; then $ZA_wZ^\dagger=\chi(w)A_w$, $\chi$ a character of $\mathbb F_5^8$, which by nondegeneracy is a commutation character of some $A_a$; $ZA_a^\dagger$ commutes with the full matrix algebra, so $Z\propto A_a$ and $X\propto(A_{a_1}U_T)\otimes(A_{a_2}U_T)$. Each factor is Clifford. Hence $C(G\otimes G)C^\dagger=V\otimes V'$ with $V$ Clifford, and $Q(G\psi)=VQ(\psi)V^\dagger$. $\square$

*Remark (no fixed probe).* Averaging over displacements $G=A_z$ ($z\in V^2$), $V_{A_z}=A_{a,2b}$ (up to phase) runs over all Weyl operators, so $\frac1{625}\sum_z Q(A_z\psi)$ commutes with every $A_w$ and has trace 1, hence equals $I/25$. So for any fixed unit $b$ some $\psi$ has $\langle b|Q(\psi)|b\rangle\le1/25$; any test vector achieving $\langle b|Q|b\rangle>1/13$ uniformly must depend on $\psi$.

---

## 2. Single-eigenvalue bounds and an exact subclass reduction

Let $g(\mu)=\frac1{13}+\frac{13}{12}(\mu-\frac1{13})^2=\frac{13\mu^2-2\mu+1}{12}$.

**Lemma 2.1.** $P(\psi)\ge g(\mu)$ if $\mu$ is (i) an eigenvalue of $B_{\rm even}(\psi)$, (ii) $\langle a|B_{\rm even}|a\rangle$ for a unit $a\in E$, or (iii) $\langle b|Q|b\rangle$ for a unit $b$ with $\langle b|Q|b\rangle\ge1/13$.

*Proof.* (i) $P=\sum\lambda_i^2\ge\mu^2+(1-\mu)^2/12$ by Cauchy–Schwarz on the other 12, and $\mu^2+(1-\mu)^2/12-\frac1{13}=(13\mu-1)^2/156$. (ii) $\lambda_{\min}\le\mu\le\lambda_{\max}$ and $g$ is increasing in $|\mu-1/13|$, so $g(\mu)\le\max(g(\lambda_{\min}),g(\lambda_{\max}))\le P$. (iii) $1/13\le\mu\le\lambda_{\max}(Q)=\lambda_{\max}(B_{\rm even})$. $\square$

**Proposition 2.2.** For every Lagrangian $L\subset V^2$ let $p_L$ be the outcome distribution of $\psi$ in the stabilizer basis of $L$ and $s_L=\sum_yp_L(y)^2$. Then $P(\psi)\ge g(s_L)$, and $g(s_L)$ equals the Round-1 frame bound $\frac1{25}[1+\frac{(25s-1)^2}{24}+\frac{(25-25s)^2}{600}]$.

*Proof.* For $L_0=\{(u,0)\}$ (computational basis), $\langle e_0|B_{\rm even}|e_0\rangle=B(0,0)=\sum_s|\psi(s)|^4=s_{L_0}$; apply Lemma 2.1(ii). For general $L$: $Sp(4,\mathbb F_5)$ acts transitively on Lagrangians (any basis of a Lagrangian extends to a symplectic basis), and the Weil unitary $U_S$ with $SL=L_0$ maps the stabilizer basis of $L$ to the computational basis up to phases and relabelling, so $s_L(\psi)=s_{L_0}(U_S\psi)$; by Lemma 1.3, $B_{\rm even}(U_S\psi)$ has the spectrum of $B_{\rm even}(\psi)$. The identity with the frame bound: $\frac1{25}\cdot\frac{16250s^2-2500s+1250}{600}=\frac{13s^2-2s+1}{12}$. $\square$

*Stabilizer-state quotients.* $Q(s,s)=\sum_d|\psi(s+d)|^2|\psi(s-d)|^2=(p*p)(2s)$ with $p=|\psi|^2$. By Lemma 1.3, $\langle e_s|Q(G\psi)|e_s\rangle=\langle V_G^\dagger e_s|Q(\psi)|V_G^\dagger e_s\rangle$. Writing $G$'s symplectic part as $S$ with $S^{-1}L_0=L$, the left side is $(p_L*p_L)(y)$, $y=2s$ (up to the Clifford relabelling of outcomes), and $V_G^\dagger e_s$ is (up to phase) a state of the stabilizer basis of $T^{-1}L_0=ES^{-1}E^{-1}L_0=EL$ (as $EL_0=L_0$). As $S$ and the displacement vary, these exhaust all stabilizer states. Hence the set $\{\langle b|Q(\psi)|b\rangle: b \text{ stabilizer}\}$ equals the set of convolution values $\{(p_L*p_L)(y)\}_{L,y}$ (with input Lagrangian $L$ and output Lagrangian $EL$, not the same label). Consequently $P\ge g(M(\psi))$ whenever $M(\psi):=\max_{L,y}(p_L*p_L)(y)\ge1/13$ (subclass). *Floating exploration only* (`…_stabQ.out`): on 10 random states and 10 optimiser outputs of $P$, this never beat the frame bound, and $M<1/13$ at all ten optimiser outputs.

**Theorem 2.3 (exact subclass result).** If some Lagrangian $L$ has $s_L(\psi)=\frac1{25}$ (i.e. $\psi$ is unbiased with respect to some stabilizer basis) **or** $s_L(\psi)\ge\frac{37}{325}$, then $P(\psi)\ge\frac{49}{625}$. Equality in the first case holds for Alltop. Equivalently: **a counterexample to the conjecture must have all 156 collision probabilities in the open interval $(\frac1{25},\frac{37}{325})$.**

*Proof.* $g$ is a convex parabola with vertex $1/13$, and $g(\frac1{25})=g(\frac{37}{325})=\frac{49}{625}$ (exact, `certify2` Part D; $\frac1{25}+\frac{37}{325}=\frac2{13}$). Thus $g(s)\ge\frac{49}{625}$ iff $s\le\frac1{25}$ or $s\ge\frac{37}{325}$. Also $s_L\ge\frac1{25}$ always (Cauchy–Schwarz on 25 outcomes). Apply Proposition 2.2. Alltop is uniform in the computational basis ($|\psi(x)|=1/5$) and has $P=49/625$ (Theorem 3.1). $\square$

---

## 3. The Alltop spectrum (exact)

**Theorem 3.1.** For $\psi(x)=\frac15\omega^{\operatorname{Tr}(x^3)}$, $V\cong\mathbb F_{25}=\mathbb F_5[t]/(t^2-2)$ (`engine.core.alltop_f25`): $B(d,e)=\frac1{25}[e=\pm d]$, so $B_{\rm even}=\operatorname{diag}(\frac1{25},(\frac2{25})^{12})$ and $P=\frac{49}{625}$.

*Proof.* $(s+d)^3+(s-d)^3=2s^3+6sd^2$, so $\xi(s,d)\overline{\xi(s,e)}=\frac1{625}\omega^{\operatorname{Tr}(6s(d^2-e^2))}$; the trace form is nondegenerate, so $B(d,e)=\frac1{25}[d^2=e^2]$. On $(e_d+e_{-d})/\sqrt2$, $d\ne0$, $B$ acts as $\frac1{25}(I+J)$, $Jf(d)=f(-d)$. All 625 entries verified in $\mathbb Z[\omega]$ (`certify2` Part A). $\square$

Check of (1.1): $(\frac1{25}-\frac1{13})^2+12(\frac2{25}-\frac1{13})^2=\frac{12}{8125}=\frac{49}{625}-\frac1{13}$.

---

## 4. The minimum-eigenvalue route is false

By Lemma 2.1 and $g(1/25)=49/625$: **(R-min)** "$\lambda_{\min}(B_{\rm even}(\psi))\le\frac1{25}$ for all $\psi$" would imply the conjecture. So would universal majorisation of Alltop's spectrum (its $k=12$ partial sums give (R-min)).

**Theorem 4.1 (exact).** Let $a,b\in\mathbb Z^{25}$ be the frozen integer vectors in `certify2.py` (index $x=5x_1+x_2$) and $\psi^*=(a+ib)/\|a+ib\|$. Then
$$\tfrac1{20}<\tfrac{51459}{10^6}<\lambda_{\min}(B_{\rm even}(\psi^*))<\tfrac{51460}{10^6},\qquad 0.0904<P(\psi^*)<0.0906 .$$

*Proof.* Let $\xi_d=\xi(\cdot,d)$ for the 13 representatives $d$ of $V/\pm$ (built from $a+ib$, unnormalised), $G_{de}=\sum_s\overline{\xi_d(s)}\xi_e(s)$, $W=\operatorname{diag}(1,2,\dots,2)$, $n=\|a+ib\|^2$. Since $B(d,e)=\sum_s\xi(s,d)\overline{\xi(s,e)}=\overline{G_{de}}$ (after normalisation) and $(e_d+e_{-d})/\sqrt2$ contributes the factor $\sqrt2$ per index,
$$B_{\rm even}=W^{1/2}\,\overline G\,W^{1/2}/n^2 .$$
(The entry $(0,1)$ has nonzero imaginary part, so the conjugate is needed; spectra and positivity are unchanged by entrywise conjugation of a Hermitian matrix.) By congruence with $W^{-1/2}$, $B_{\rm even}-\theta I\succ0\iff\overline G-n^2\theta W^{-1}\succ0$. Multiplying by $2q$ ($\theta=p/q$) gives a Gaussian-integer Hermitian matrix; it is PD iff its real $26\times26$ embedding $\begin{psmallmatrix}\Re&-\Im\\\Im&\Re\end{psmallmatrix}$ is PD, iff all 26 leading principal minors are positive (Sylvester), computed exactly by fraction-free Bareiss elimination. `certify2` asserts: all positive for $\theta=1/25,1/20,51459/10^6$; a negative leading minor (order 25) for $\theta=51460/10^6$, so $B_{\rm even}-\theta I$ has a negative eigenvalue. It also asserts $\operatorname{tr}B_{\rm even}=1$ and the purity enclosure via $P=\sum_{ij}w_iw_j|G_{ij}|^2/n^4$. $\square$

(Provenance: $a,b$ are the rounding to $10^{-4}$ of a float optimiser output with $\lambda_{\min}\approx0.05148$; the theorem concerns only the frozen rounded vector.)

**Consequences.** (R-min) and universal majorisation by Alltop's spectrum are false; at $\psi^*$, $g(\lambda_{\min})<g(1/20)<49/625$. Testing Alltop shows that applying $g$ to any **single** ordered eigenvalue cannot give $49/625$: the top gives at most $g(2/25)=\frac1{13}+\frac1{97500}$. This does not rule out stronger inequalities that use more of the state's structure (e.g. Theorem 2.3 uses which basis is uniform, not merely a spectral value).

> **Conjecture S (open; numerically supported only).** $\min_\psi\lambda_{\max}(Q(\psi))=\frac2{25}$. If true, Lemma 2.1 gives the global bound $P\ge\frac1{13}+\frac1{97500}$.

Relations (proved): Conjecture S implies non-existence of a $\mathbb Z_5^2$ SIC (a SIC has $\lambda_{\max}=1/13$). Conversely, any global $P\ge\frac1{13}+\delta$ implies $\lambda_{\max}\ge\frac1{13}+\delta$ since $\sum\lambda_i^2\le\lambda_{\max}\sum\lambda_i$; it need not give the threshold $2/25$. No equivalence between Conjecture S and SIC non-existence is claimed. *Floating evidence:* the nine non-Alltop optimiser outputs of $P$ have $\lambda_{\max}(Q)\approx0.108$–$0.116$, `localmin3` (Alltop-like, $P=0.0784$) has $0.08000$, and a crude minimisation of $\lambda_{\max}$ found nothing below $0.1025$ (`…_explore.out`, `…_stabQ.out`). Not a proof; local minimality of these points is not certified.

---

## 5. Structure of a putative $\mathbb Z_5^2$ SIC

Call $\psi$ a $\mathbb Z_5^2$ SIC fiducial if $P(\psi)=1/13$. By (0.1) this holds iff $q(z)=\frac1{26}$ for all $z\ne0$ (flatness), and by (1.1) iff $B_{\rm even}=I_{13}/13$.

**Theorem 5.1.** If $P(\psi)=1/13$ then: (1) $\Pi:=13Q$ is a rank-13 orthogonal projection; (2) $\operatorname{tr}(\Pi A_{u,v})=13c(u,3v)^2$, so $|\operatorname{tr}(\Pi A_z)|=\frac12$ for $z\ne0$, and the Weyl coefficients of $\Pi$ are, after multiplying by $1/13$ and relabelling $v\mapsto3v$, squares of the Weyl coefficients of a pure state; (3) $\langle b|Q|b\rangle\le\frac1{13}$ for all unit $b$, in particular $(p_L*p_L)(y)\le\frac1{13}$ for all $L,y$; $\sum_y(p_L*p_L)(y)^2=\frac7{169}$; $Q^2=Q/13$.

*Proof.* (1) all $\lambda_i=1/13$, so $Q$ has 13 eigenvalues $1/13$, rest 0. (2) Theorem 1.2 and flatness. (3) $\|Q\|=1/13$ and §2's identification; Parseval for $\widehat{p*p}=\hat p^2$ with $|\hat p(v)|^2=q(0,v)=\frac1{26}$ ($v\ne0$) gives $\frac1{25}(1+\frac{24}{676})=\frac7{169}$ (for $L_0$, and for general $L$ by Clifford covariance). $\square$

*Remark (flatness and rank alone give no contradiction).* For the parity $R|x\rangle=|-x\rangle$, $\Pi_0=(I+R)/2$ has rank 13 and $|\operatorname{tr}(\Pi_0A_z)|=\frac12$ for $z\ne0$, since $RA_{u,v}$ has exactly one nonzero diagonal entry, $\omega^{v\cdot x}$ at $x=-u/2$. So an argument using only flatness and projection rank cannot exclude a SIC; this does not preclude other arguments that avoid the square structure explicitly.

*Corollary 5.2.* If $\Pi=V\Pi_0V^\dagger$ for a Clifford $V$, then $u(z):=\sqrt{26}\,c(z)\in\mu_{10}$ for all $z\ne0$, which Theorem 6.2 excludes. *Proof.* $V^\dagger A_zV=\alpha A_{z'}$ with $(\alpha A_{z'})^5=V^\dagger A_z^5V=I$, so $\alpha^5=1$. Thus $\operatorname{tr}(\Pi A_z)=\alpha\operatorname{tr}(\Pi_0A_{z'})=\alpha\omega^k/2$ with $z'\ne0$, so $c(u,3v)^2=\zeta/26$, $\zeta\in\mu_5$; as $\zeta=(\zeta^3)^2$, $c=\pm\zeta^3/\sqrt{26}$, $u\in\pm\mu_5=\mu_{10}$. $\square$

---

## 6. Field obstruction: qualitative and quantitative (subclass)

**Lemma 6.1.** For all $z=(a_z,b_z)$: $\sum_{w=(a,b)}c(w)c(z-w)\omega^{-b\cdot(a_z-a)}=25c(z)$.

*Proof.* $\rho=\frac1{25}\sum_z\overline{c(z)}A_z$; expand $\rho^2=\rho$ with $A_wA_{w'}=\omega^{b\cdot a'}A_{w+w'}$, compare the coefficients of $A_z$, conjugate. (Float check: `certify2` Part E.) $\square$

For $z\ne0$ the terms $w=0$ and $w=z$ each equal $c(z)$ (phase 1, $c(0)=1$), so with $S_z=V^2\setminus\{0,z\}$ and $\kappa_z(w)=\omega^{-b\cdot(a_z-a)}$,
$$F_z(f):=\sum_{w\in S_z}f(w)f(z-w)\kappa_z(w)-23f(z)\quad\text{satisfies}\quad F_z(c)=0\ \ (z\ne0). \tag{6.1}$$
Note $w\mapsto z-w$ permutes $S_z$.

**Field fact.** For $M\ge1$, $\sqrt{26}\in\mathbb Q(\zeta_M)$ iff $104\mid M$: $\mathbb Q(\sqrt{26})$ has discriminant $104$ ($26\equiv2\bmod4$), hence conductor $104$ by the conductor–discriminant formula (L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Theorem 3.11), and an abelian field lies in $\mathbb Q(\zeta_M)$ iff its conductor divides $M$. For $M\mid10$ an elementary proof: $\mathbb Q(\zeta_{10})=\mathbb Q(\omega)$ has cyclic Galois group of order 4, so its unique quadratic subfield is $\mathbb Q(\sqrt5)\ne\mathbb Q(\sqrt{26})$ ($130$ is not a square). Since $\gcd(5,104)=1$, $104\mid\operatorname{lcm}(N,5)$ iff $104\mid N$.

**Theorem 6.2 (qualitative, subclass).** There is no $\mathbb Z_5^2$ SIC fiducial whose normalised overlaps $u(z)=\sqrt{26}c(z)$, $z\ne0$, all lie in $\mathbb Q(\zeta_N)$ with $104\nmid N$; in particular none with $u(z)\in\mu_{10}$.

*Proof.* (6.1) with $c=u/\sqrt{26}$ gives $\sum_{S_z}u(w)u(z-w)\kappa_z(w)=23\sqrt{26}\,u(z)$, so $\sqrt{26}\in\mathbb Q(\omega,\{u\})\subseteq\mathbb Q(\zeta_{\operatorname{lcm}(N,5)})$, contradicting the field fact. $\square$

This only shows $\sqrt{26}$ lies in the overlap field after adjoining $\omega$; it does not show that a general overlap field cannot contain $\sqrt{26}$. (Compare the role of $\sqrt{d+1}$ for cyclic Weyl–Heisenberg SICs: Appleby–Flammia–McConnell–Yard, *SICs and algebraic number theory*, Found. Phys. 47 (2017) 1042–1059 — context only; their results concern $\mathbb Z_d$, not $\mathbb Z_5^2$.)

**Theorem 6.3 (quantitative gap on a subclass; after review_1).** Fix $N\ge1$ with $104\nmid N$, let $M=\operatorname{lcm}(N,5)$, and suppose $c(z)/|c(z)|\in\mu_N$ for every $z\ne0$ with $c(z)\ne0$. Then
$$P(\psi)\ \ge\ \frac1{13}+\frac{1}{25\cdot4349^2\cdot741^{2(2\varphi(M)-1)}}.$$
For $N\in\{1,2,5,10\}$ ($M\in\{5,10\}$, $\varphi(M)=4$): $P\ge\frac1{13}+\frac1{25\cdot4349^2\cdot741^{14}}$. The class with $N=10$ contains Alltop (`certify2` Part E, float; consistent with $P=49/625$).

*Proof.* Let $r=1/\sqrt{26}$ and $D=\big(\sum_{z\ne0}(q(z)-r^2)^2\big)^{1/2}$, so $P=\frac1{13}+\frac{D^2}{25}$ by (0.1). For $z\ne0$ let $u(z)=c(z)/|c(z)|$ if $c(z)\ne0$ and $u(z)=1$ otherwise; $h(z)=r\,u(z)$. 

*Step 1 (closeness).* $|h(z)-c(z)|=\big||c(z)|-r\big|=\frac{|q(z)-r^2|}{|c(z)|+r}\le\sqrt{26}\,|q(z)-r^2|$, so $\|h-c\|_2\le\sqrt{26}D$ over $z\ne0$. Both $h$ and $c$ have squared norm $24$ over $z\ne0$ ($624r^2=24$; §0).

*Step 2 (upper bound).* Fix any $z\ne0$. By (6.1), $F_z(h)=F_z(h)-F_z(c)$. Using $h(w)h(z-w)-c(w)c(z-w)=(h-c)(w)\,h(z-w)+c(w)\,(h-c)(z-w)$, Cauchy–Schwarz over $S_z$ (and that $w\mapsto z-w$ permutes $S_z$), $|\kappa_z|=1$:
$$|F_z(h)|\le\|h-c\|\,\|h\|+\|c\|\,\|h-c\|+23|h(z)-c(z)|\le(2\sqrt{24}+23)\sqrt{26}\,D,$$
so $26|F_z(h)|\le26\sqrt{26}(2\sqrt{24}+23)D<4349\,D$ (`certify2` Part D, exact rational bounds on the square roots).

*Step 3 (lower bound).* $26F_z(h)=\sum_{S_z}u(w)u(z-w)\kappa_z(w)-23\sqrt{26}\,u(z)=u(z)\,\alpha$, with $\alpha:=T-23\sqrt{26}$, $T:=\sum_{w\in S_z}u(w)u(z-w)\kappa_z(w)\overline{u(z)}$ a sum of $|S_z|=623$ elements of $\mu_M$. So $\alpha$ is an algebraic integer of $K=\mathbb Q(\zeta_M,\sqrt{26})$, which has degree $2\varphi(M)$ since $\sqrt{26}\notin\mathbb Q(\zeta_M)$ (field fact). $\alpha\ne0$, else $\sqrt{26}=T/23\in\mathbb Q(\zeta_M)$. Every embedding $\sigma$ of $K$ sends roots of unity to roots of unity and $\sqrt{26}\mapsto\pm\sqrt{26}$, so $|\sigma\alpha|\le623+23\sqrt{26}<741$ (Part D). As $N_{K/\mathbb Q}(\alpha)$ is a nonzero rational integer, $1\le|\alpha|\prod_{\sigma\ne\iota}|\sigma\alpha|<|\alpha|\,741^{2\varphi(M)-1}$ ($\iota$ the given complex embedding), so $26|F_z(h)|=|\alpha|>741^{-(2\varphi(M)-1)}$.

Combining, $D>741^{-(2\varphi(M)-1)}/4349$, and $P=\frac1{13}+\frac{D^2}{25}$ gives the claim. $\square$

*Scope.* Unrestricted overlap phases need not satisfy the finite-alphabet hypothesis, and the bound degrades with $\varphi(M)$; no uniformity in $N$ is claimed. The constant is far from $49/625-1/13=12/8125$.

---

## 7. Gap analysis

**Proved:** Lemmas 1.1, 1.3, 2.1, 6.1; Theorems 1.2, 3.1, 4.1, 5.1, 6.2; Proposition 2.2; Corollary 5.2; and the subclass results **Theorem 2.3** ($P\ge49/625$ if some $s_L\in\{1/25\}\cup[37/325,1]$) and **Theorem 6.3** (explicit gap for $\mu_N$-phase overlaps, $104\nmid N$).

**Not proved:** any global $L>1/13$; the conjecture; non-existence of a $\mathbb Z_5^2$ SIC.

**Precise global gap.** By (1.1) and (0.1), a global $L>1/13$ is equivalent to a uniform positive lower bound on $\|B_{\rm even}(\psi)-I_{13}/13\|_F$, equivalently on $D(\psi)$. The equality locus $\{q(z)=1/26\ \forall z\ne0\}$ has an explicit polynomial description; what is missing is (a) a proof that it is empty (which by compactness yields *some* $L>1/13$, ineffective), and (b) for an explicit $L$, a certified positive separation. Theorem 6.3 achieves (b) exactly when the overlap phases lie in a fixed cyclotomic alphabet; the obstruction to extending it is that near-flat states with generic phases are not constrained by any finite field.

**What would close the gap.**
1. *Explicit $L$ via Theorem 2.3:* the conjecture now only needs states with every $s_L\in(\frac1{25},\frac{37}{325})$. Any inequality combining the 156 values $s_L$ with the overlap phases on this box would suffice.
2. *$L=\frac1{13}+\frac1{97500}$:* prove Conjecture S; e.g. a $\psi$-dependent unit $b(\psi)$ (necessarily $\psi$-dependent, §1 Remark) with $\langle b|Q|b\rangle\ge\frac1{13}+\varepsilon$ gives $P\ge\frac1{13}+\frac{13}{12}\varepsilon^2$; this equals $\frac1{13}+\frac1{97500}$ only if $\varepsilon\ge\frac1{325}$. Rows of $Q$ give $\lambda_{\max}\ge(Q^2)(s,s)/Q(s,s)$; controlling these uniformly is open.
3. *Effective $L>1/13$:* an effective Łojasiewicz inequality for $D$ near the (conjecturally empty) SIC locus, or the validated interval cover of the local problem (conference 10). A successful interval proof suffices on its own; global SIC non-existence alone does not imply the local infeasibility needed there.
4. *Qualitative $P>1/13$* $\iff$ SIC non-existence: by Theorem 5.1, no pure state may have $\{13c(u,3v)^2\}$ equal to the Weyl coefficients of a flat rank-13 projector; Theorem 6.2 and Corollary 5.2 exclude the cyclotomic/Clifford-parity cases only.

**Dead-end compliance.** No SOS, characteristic-SDP, DPS/PPT or Macaulay certificate is used. New ingredients: Schur-convexity single-eigenvalue lemma, port covariance, the Theorem 2.3 case split on stabilizer collision probabilities, exact counter-certificate, and the algebraic-norm (Liouville-type) separation of Theorem 6.3.

## Files
- `analysis/aletheia_c11-global-gap_certify2.py` → `.out`: **all claimed computations** (Parts A, B, D exact and asserted; Part E float sanity, labelled).
- `analysis/aletheia_c11-global-gap_verify_fixed.py` → `.out`: verifier's independent exact check of the frozen witness (agrees).
- `analysis/aletheia_c11-global-gap_certify.py` → `.out` (+ `.replay.out`): draft-1 witness generation (float search); superseded for claims.
- `analysis/aletheia_c11-global-gap_explore.py`, `…_stabQ.py` → `.out`: float exploration, not claimed.
