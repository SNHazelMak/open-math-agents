# L1 — Three-copy positivity families, the AME(15,3) certificate and negative controls

**Prover:** claudeopus55, round 1. **Verdict: L1 holds (no counterexample).**

| Claim | Status |
|---|---|
| T1. Ordinary three-copy family $\mathcal L(X^aY^b\Delta^c\,v^\*M^{\otimes m}v)\ge0$ | **proved** (operator identities also checked exactly, $d=2..5$) |
| T2. Transposed family (same with $X',Y',\Delta',M'$) | **proved** (operator identities also checked exactly, $d=2..5$) |
| Lemma 1 (fixed moments of an AME state) | **proved** (partial-trace rule also checked exactly) |
| T3. Pandya's AME(15,3) certificate: $\mathcal L(O+T)=-775168/729$ | **computer-assisted exact**, independent replay from the printed formulas |
| T4. The method cannot exclude AME(4,3), AME(6,4), AME(8,5) | **proved** (soundness) + **computer-assisted exact** (states are AME; all their true three-copy moments pass every test matrix on the full real auxiliary space) |
| Two auxiliary sanity checks (singlet operators' eigenvalues; reduced states of the AME(8,5) graph state; Gauss-sum formula) | **numerical**, not used in any proof |

Source: P. Pandya, *Absolutely maximally entangled states of fifteen qutrits do not exist*, arXiv:2612.37243v1 (22 Dec 2026). Local copies are in `../pandya-2612.37243v1{.pdf,.html,-abs.html}` and the ancillary `../ame15-3-v2-verification.zip`. References below are to §3.1 (Lemma 1), §3.2, §3.3, App. A and App. B. **The supplement's programs and `witness15.json` were not used by my scripts.** All scripts are in this directory and were run with
`C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe -B <script>.py` from `L1/`:

| Script | Output | Runtime | Content |
|---|---|---|---|
| `c55r1_operators.py` | `c55r1_operators.out` | 3 s | exact operator identities of App. A and the Lemma 1 partial-trace rule |
| `c55r1_certificate15.py` | `c55r1_certificate15.out` | 22 s | exact AME(15,3) certificate built from the printed App. B formulas |
| `c55r1_controls.py` | `c55r1_controls.out` | 15 s | exact AME checks; exact moments and PSD tests for AME(4,3), AME(6,4) |
| `c55r1_controls85.py` | `c55r1_controls85.out` | 320 s | exact moments (Gauss sums) and PSD tests for AME(8,5) |

---

## 0. Conventions

Let $\mathcal H=(\mathbb C^d)^{\otimes n}$, let $\psi\in\mathcal H$ be a unit vector, and let $\rho=|\psi\rangle\langle\psi|$. Three copies live in $\mathcal H^{\otimes3}$. Regroup this as $\bigotimes_{i=1}^n(\mathbb C^d)^{\otimes3}$, with the three copies of party $i$ at site $i$.

For $g\in S_3$ (copies $0,1,2$) let $P_g$ act on $(\mathbb C^d)^{\otimes3}$ by $P_g|x_0x_1x_2\rangle=|y\rangle$, where $y_{g(a)}=x_a$. Then $P_gP_h=P_{gh}$ and $P_g^\dagger=P_{g^{-1}}$. The six **letters** are
$e,\ r=(0\,1\,2),\ r^2,\ s=(0\,1),\ rs,\ r^2s$, with $rs=(0\,2)$ and $r^2s=(1\,2)$.

For an assignment $g=(g_1,\dots,g_n)\in S_3^n$ put $W_g=\bigotimes_iP_{g_i}$ and $E(W_g)=\langle\psi^{\otimes3}|W_g|\psi^{\otimes3}\rangle=\operatorname{Tr}(\rho^{\otimes3}W_g)$. For a multiplicity vector $t\in\mathbb Z_{\ge0}^6$ with $|t|=n$, let $\mathcal L(t)$ be the average of $\operatorname{Re}E(W_g)$ over all $g$ with letter multiplicities $t$. This is Pandya's $\mathcal L$ (§3.1).

On the auxiliary qubit, $\pi(r)=\operatorname{diag}(\omega,\omega^2)$ and $\pi(s)=\sigma_x$, with $\omega=e^{2\pi i/3}$, extended multiplicatively. This is a unitary representation of $S_3$, because $\pi(s)\pi(r)\pi(s)=\pi(r)^{-1}$, $\pi(r)^3=\pi(s)^2=I$, and both generators are unitary. `c55r1_operators.py` checks that $g\mapsto P_g$ and $g\mapsto\pi(g)$ are homomorphisms on all 36 products. It also checks that this convention reproduces exactly the transposition table of App. A (see §2).

## 1. Three general lemmas

**Lemma A (expansion into letter polynomials; proved).** Give each party $i$ an operator $q_i=\sum_{g\in S_3}c_i(g)P_g$. Then $\bigotimes_iq_i=\sum_{g\in S_3^n}\big(\prod_ic_i(g_i)\big)W_g$. Grouping assignments by multiplicity, the total coefficient of the class $t$ is the coefficient of $\prod_\lambda x_\lambda^{t_\lambda}$ in the **commutative** product $\prod_i\big(\sum_\lambda c_i(\lambda)x_\lambda\big)$. Both statements hold by distributivity and are linear, so they extend to finite sums of such products, such as $\sum_{j,k}\bar v_jv_k\bigotimes_iM_{j_ik_i}$.

**Lemma B (from an operator inequality to an inequality on $\mathcal L$; proved).** Let $Q=\sum_gc_gW_g$ with $c_g\in\mathbb C$. Write $c(t)=\sum_{g:\,\mathrm{mult}(g)=t}c_g$ for the commutative coefficient. Suppose that either

- (ordinary) $Q\succeq0$, or
- (transposed) $Q^\Gamma\succeq0$, where $\Gamma$ is the partial transpose of copy 2 (the third copy) at every site in the computational basis.

Then $\sum_t\operatorname{Re}c(t)\,\mathcal L(t)\ge0$ for **every** unit vector $\psi$.

*Proof.* The $W_g$ are real 0/1 matrices. Hence the entrywise conjugate is $\bar Q=\sum\bar c_gW_g$, and $\bar Q\succeq0$ whenever $Q\succeq0$, because $\langle v|\bar Q|v\rangle=\overline{\langle\bar v|Q|\bar v\rangle}$. Similarly $(\bar Q)^\Gamma=\overline{Q^\Gamma}\succeq0$. So $Q_{\rm r}=(Q+\bar Q)/2=\sum(\operatorname{Re}c_g)W_g$ satisfies the same hypothesis.

For a party permutation $\sigma\in S_n$ let $U_\sigma=V_\sigma^{\otimes3}$, where $V_\sigma$ permutes the tensor factors of $\mathcal H$. Then $U_\sigma W_gU_\sigma^\dagger=W_{g\circ\sigma^{-1}}$. Moreover $U_\sigma$ is a real permutation matrix that acts copy-wise, so $(U_\sigma QU_\sigma^\dagger)^\Gamma=U_\sigma Q^\Gamma U_\sigma^\dagger$. Thus $U_\sigma Q_{\rm r}U_\sigma^\dagger$ also satisfies the hypothesis.

- In the ordinary case, $E(U_\sigma Q_{\rm r}U_\sigma^\dagger)\ge0$.
- In the transposed case, $\operatorname{Tr}(AB)=\operatorname{Tr}(A^\Gamma B^\Gamma)$ for the partial transpose, and $(\rho^{\otimes3})^\Gamma=\rho\otimes\rho\otimes\rho^T=\rho\otimes\rho\otimes\bar\rho\succeq0$. Hence $E(Q')=\operatorname{Tr}\big((\rho\otimes\rho\otimes\bar\rho)\,Q'^\Gamma\big)\ge0$ for $Q'=U_\sigma Q_{\rm r}U_\sigma^\dagger$.

Now average over $\sigma\in S_n$. For fixed $g$, the map $\sigma\mapsto g\circ\sigma^{-1}$ hits every assignment with the same multiplicities equally often. So the average is $\sum_g\operatorname{Re}c_g\cdot\overline{E}_{\mathrm{mult}(g)}\ge0$, where $\overline E_t$ is the arrangement average of $E$. This average is a non-negative real number, so it equals its real part, $\sum_t\operatorname{Re}c(t)\mathcal L(t)$. $\square$

**Lemma C (relabelling invariance; proved; group order computed).** $\mathcal L$ is invariant under the letter maps $\lambda\mapsto\sigma\lambda\tau$ ($\sigma,\tau\in S_3$) and $\lambda\mapsto\lambda^{-1}$, applied to every party simultaneously.

*Proof.* Let $\Pi_\sigma=P_\sigma^{\otimes n}$ (the same $P_\sigma$ at every site). It permutes the three tensor factors $\psi$ of $\psi^{\otimes3}$, so it fixes $\psi^{\otimes3}$. Therefore $E(\Pi_\sigma W_g\Pi_\tau)=E(W_g)$. Also $W_{g^{-1}}=W_g^\dagger$, so $E(W_{g^{-1}})=\overline{E(W_g)}$, and real parts agree. Each map sends the multiplicity class $t$ bijectively onto a class $\phi(t)$, so the averages agree. $\square$

The generated group of letter permutations has order **72**, checked by enumeration in `c55r1_certificate15.py` (`GROUP`). An **orbit** below is an orbit of this group on multiplicity vectors. My canonical representative is the lexicographic minimum of the 72 images in letter order $(e,r,r^2,s,rs,r^2s)$.

**Lemma 1 (Pandya §3.1; proved).** Let $\psi$ be AME$(n,d)$ and $\phi\in$ GROUP. Let $t'=\phi(t)$ have counts $z$ of $e$ and $w$ of $s$, and put $k=n-z-w$. If $k\le\lfloor n/2\rfloor$, then $\mathcal L(t)=d^{-k-\min(h,n-h)}$ with $h=t'_r+t'_{r^2}+t'_s$.

*Proof.* By Lemma C we may take $t=t'$. Fix an assignment $g$ of class $t$. Let $K$ be the $k$ parties whose letter lies in $\{r,r^2,rs,r^2s\}$; these are exactly the letters that move copy 2. At sites outside $K$, $W_g$ acts as the identity on copy 2.

Take the partial trace over copy 2 at the sites outside $K$. This replaces copy 2's state by $\rho_K=I/d^k$, using AME and $k\le\lfloor n/2\rfloor$. So
$$E(W_g)=d^{-k}\operatorname{Tr}\Big[(\rho\otimes\rho)\Big(\textstyle\bigotimes_{i\in K}\operatorname{Tr}_2P_{g_i}\otimes\bigotimes_{i\notin K}P_{g_i}|_{01}\Big)\Big].$$

The partial-trace rule is $\operatorname{Tr}_2P_g=F$ (the two-copy swap) for $g\in\{r,r^2\}$ and $\operatorname{Tr}_2P_g=I$ for $g\in\{rs,r^2s\}$. For example, $P_r|x_0x_1x_2\rangle=|x_2x_0x_1\rangle$, so $\langle y_0y_1|\operatorname{Tr}_2P_r|x_0x_1\rangle=\sum_z\langle y_0y_1z|z\,x_0x_1\rangle=\delta_{y_0x_1}\delta_{y_1x_0}$. All six cases, including $\operatorname{Tr}_2P_e=dI$ and $\operatorname{Tr}_2P_s=dF$, are checked exactly for $d=2,3,4,5$ in `c55r1_operators.py`.

Outside $K$, $e$ gives $I$ and $s$ gives $F$ on copies $0,1$. So we get swaps exactly on the set $H$ of parties with letters $r,r^2,s$, where $|H|=h$, and
$$E(W_g)=d^{-k}\operatorname{Tr}\big((\rho\otimes\rho)F_H\big)=d^{-k}\operatorname{Tr}\rho_H^2 .$$

By AME and equality of the Schmidt spectra of $\rho_H$ and $\rho_{H^c}$, $\operatorname{Tr}\rho_H^2=d^{-\min(h,n-h)}$. This value is real and the same for every arrangement. $\square$

Every admissible $\phi$ gives the true value, so for an AME state all admissible relabellings must agree. The scripts **assert** this agreement for every orbit. It holds for $n=4,6,8,15$. Orbits with no admissible $\phi$ are **free**.

## 2. The two positivity families

**Theorem T1 (ordinary family; proved).** Define $X=\sum_gP_g$, $Y=\sum_g\operatorname{sgn}(g)P_g$, $M=\sum_g\pi(g)\otimes P_g$ (on $\mathbb C^2\otimes(\mathbb C^d)^{\otimes3}$), and write $M=\sum_{j,k}|j\rangle\langle k|\otimes M_{jk}$ with $A=M_{00}$, $B=M_{01}$, $C=M_{10}$, $D=M_{11}$. For all $a+b+2c+m=n$ and all $v\in\mathbb C^{2^m}$,
$$Q=X^{\otimes a}\otimes Y^{\otimes b}\otimes\Delta^{\otimes c}\otimes(\langle v|\otimes I)M^{\otimes m}(|v\rangle\otimes I)\succeq0,$$
where $\Delta=\tfrac12(A\otimes D+D\otimes A-B\otimes C-C\otimes B)$ acts on two parties. The factors may be placed on any disjoint party sets. Consequently Lemma B gives $\mathcal L(X^aY^b\Delta^c\,v^\*M^{\otimes m}v)\ge0$, where the argument is the commutative letter polynomial of Lemma A in which $\Delta\mapsto AD-BC$ and the contraction $\mapsto\sum_{j,k}\bar v_jv_kA^{n_{00}}B^{n_{01}}C^{n_{10}}D^{n_{11}}$, with $n_{xy}=\#\{i:(j_i,k_i)=(x,y)\}$. This is Pandya's Eq. (5).

*Proof.* Let $R$ be any unitary representation of $S_3$ and $\Sigma=\sum_gR(g)$. Then $\Sigma^\dagger=\sum_gR(g^{-1})=\Sigma$, and $\Sigma^2=\sum_{g,h}R(gh)=6\Sigma$. So the eigenvalues of $\Sigma$ lie in $\{0,6\}$, and $\Sigma\succeq0$. Apply this to three representations:

- $R(g)=P_g$, giving $X$;
- $R(g)=\operatorname{sgn}(g)P_g$, giving $Y$;
- $R(g)=\pi(g)\otimes P_g$, giving $M$.

Each is a homomorphism because $\pi$ and $P$ are. Exact checks: $X^2=6X$, $Y^2=6Y$, $M^\dagger=M$, $M^2=6M$ in $\mathbb Z[\omega]$, for $d=2,\dots,5$.

Compressions preserve positivity:

- $(\langle v|\otimes I)M^{\otimes m}(|v\rangle\otimes I)\succeq0$, because $M^{\otimes m}\succeq0$.
- $\Delta=(\langle\psi^-|\otimes I)(M\otimes M)(|\psi^-\rangle\otimes I)$ with $\psi^-=(|01\rangle-|10\rangle)/\sqrt2$. Expanding gives the stated formula, so $\Delta\succeq0$.

Tensor products of PSD operators on disjoint parties are PSD.

For the commutative images, Lemma A gives $\Delta\mapsto\tfrac12(2AD-2BC)$. The compression is $\sum_{j,k}\bar v_jv_k\bigotimes_iM_{j_ik_i}$, and its image is as stated. $\square$

The entries of $M$, as letter combinations, are $A=e+\omega r+\omega^2r^2$, $B=s+\omega\,rs+\omega^2\,r^2s$, $C=s+\omega^2rs+\omega\,r^2s$, and $D=e+\omega^2r+\omega r^2$ (`c55r1_operators.out`).

**Theorem T2 (transposed family; proved).** Take the App. A rows before transposition, in the order $(e,r,r^2,s,rs,r^2s)$:
$X'=(d{+}1,-1,-1,d{+}1,-1,-1)$, $Y'=(d{-}1,1,1,1{-}d,-1,-1)$, $A'=(0,1,1,0,1,1)$, $B'=(0,-1,1,0,1,-1)$, $C'=(0,1,-1,0,1,-1)$ and $D'=(0,-1,-1,0,1,1)$. Put $M'=\sum_{jk}|j\rangle\langle k|\otimes M'_{jk}$ with entries $A',B',C',D'$, and define $\Delta'$ as above. Then $Q'^\Gamma\succeq0$ for $Q'=X'^{\otimes a}\otimes Y'^{\otimes b}\otimes\Delta'^{\otimes c}\otimes(\langle v|\otimes I)M'^{\otimes m}(|v\rangle\otimes I)$. Hence $\mathcal L(X'^aY'^b\Delta'^c\,v^\*M'^{\otimes m}v)\ge0$ for every pure state.

*Proof.* Let $V:\mathbb C^d\to(\mathbb C^d)^{\otimes3}$ be $V|a\rangle=\sum_b|a\,b\,b\rangle$. Put $W=P_sV$ and $V_\pm=V\pm W$.

1. **Transposition table.** $P_e^\Gamma=P_e$, $P_s^\Gamma=P_s$, $P_r^\Gamma=WV^\dagger$, $P_{r^2}^\Gamma=VW^\dagger$, $P_{rs}^\Gamma=WW^\dagger$ and $P_{r^2s}^\Gamma=VV^\dagger$. This is checked exactly for $d=2..5$, and it is also immediate from matrix units. For example, $P_{r^2s}=P_{(1\,2)}$ has $\langle y|P|x\rangle=\delta_{y_0x_0}\delta_{y_1x_2}\delta_{y_2x_1}$. Transposing copy 2 exchanges $x_2$ and $y_2$, which gives $\delta_{y_0x_0}\delta_{y_1y_2}\delta_{x_1x_2}=\langle y|VV^\dagger|x\rangle$.
2. **Image of $M'$.** By linearity, $A'^\Gamma=V_+V_+^\dagger$, $B'^\Gamma=-V_+V_-^\dagger$, $C'^\Gamma=-V_-V_+^\dagger$ and $D'^\Gamma=V_-V_-^\dagger$. For example, $B'^\Gamma=-WV^\dagger+VW^\dagger+WW^\dagger-VV^\dagger=-(V+W)(V-W)^\dagger$. Hence $M'^\Gamma=ZZ^\dagger\succeq0$ with $Z=\binom{V_+}{-V_-}$ (Gram matrix).
3. **Scalar operators.** $X'^\Gamma=(d+1)(I+P_s)-V_+V_+^\dagger$ and $Y'^\Gamma=(d-1)(I-P_s)-V_-V_-^\dagger$. We have $V^\dagger V=W^\dagger W=dI$ and $V^\dagger W=W^\dagger V=I$, so $V_\pm^\dagger V_\pm=2(d\pm1)I$. Also $P_sV_\pm=\pm V_\pm$ and $(I\pm P_s)^2=2(I\pm P_s)$. A direct expansion gives $(X'^\Gamma)^2=2(d+1)X'^\Gamma$ and $(Y'^\Gamma)^2=2(d-1)Y'^\Gamma$. Both operators are real symmetric, hence PSD.
4. **Contractions.** $\Gamma$ acts site by site and commutes with auxiliary compressions and with tensor products. So
$Q'^\Gamma=(X'^\Gamma)^{\otimes a}\otimes(Y'^\Gamma)^{\otimes b}\otimes(\Delta'^\Gamma)^{\otimes c}\otimes(\langle v|\otimes I)(M'^\Gamma)^{\otimes m}(|v\rangle\otimes I)$, where $\Delta'^\Gamma$ is the singlet compression of $M'^\Gamma\otimes M'^\Gamma$. Every factor is PSD.

Lemma B, transposed case, gives the inequality. Every identity in steps 1–3 is asserted in exact integer arithmetic in `c55r1_operators.py` for $d=2,3,4,5$, together with $(M'^\Gamma)^2=4d\,M'^\Gamma$ and $Z^\dagger Z=4dI$. $\square$

*Numerical sanity check, not used:* the minimal eigenvalues of $\Delta$ and $\Delta'^\Gamma$ are $\ge-10^{-14}$ for $d=2,3$.

## 3. Theorem T3 — Pandya's AME(15,3) contradiction, reproduced (computer-assisted exact)

`c55r1_certificate15.py` builds $O$ and $T$ **from the printed App. B formulas only**, in three steps.

1. **Each summand is a positive multiple of a test.** For each summand, the script asserts that the printed auxiliary polynomial times the stated positive scale equals the auxiliary contraction of $M^{\otimes m}$ (or $M'^{\otimes m}$) with the stated real vector:

   | Polynomial | Vector and degree | Scale |
   |---|---|---|
   | $U_0$, $U_2$, $U_4$ | $u_0$, $u_1$, $u_2$ ($m=0,2,4$) | $1,2,6$ |
   | $U_5=p(a{+}4b)-q(b{+}4a)$ | $u_1-u_4$ | $5$ |
   | $p\pm q$ | $u_0\pm u_3$ | $1$ |
   | $L-H$ | $u_0-u_6$ | $1$ |
   | $L(a{+}7b)-H(b{+}7a)$ | $u_1-u_7$ | $8$ |
   | $A'^{10}(A'D'+11B'C')$ | $u_1$ ($m=12$) | $12$ |
   | $A'^{12}$, $A'^{13}$, $A'^{14}$ | $u_0$ | $1$ |

   It also checks Pandya's symmetric-function identities $a=AD=f_1^2-3f_2$, $p=A^3+D^3=2f_1^3-9f_1f_2+27f_3$ and $L=A^6+D^6=p^2-2a^3$ (and the odd analogues) as identities of letter polynomials over $\mathbb Z[\omega]$.
2. **Weights and degrees.** $O$ is a sum of 12 such tests: for each $m\in\{0,2,4,5\}$, $\alpha_mX\,Y^{14-m}U_m$ and $\beta_mY^{13-m}\Delta U_m$, plus four $m=3,3,6,8$ terms. $T$ is a sum of 4 transposed tests with weights $243\cdot(49868,36361,5509,2010)$. All weights are positive, and $a+b+2c+m=15$ in every term. Thus $\mathcal L(O)\ge0$ and $\mathcal L(T)\ge0$ for every pure 15-qutrit state, by T1 and T2.
3. **Expansion and collection.** Each term is expanded into a commutative letter polynomial (Lemma A), and real parts are taken (Lemma B). The monomials are collected into GROUP orbits. The imaginary parts are asserted to vanish orbit by orbit, which agrees with Pandya's App. A remark, but my argument does not need it.

**Exact output** (`c55r1_certificate15.out`):

- 448 orbits, of which 377 are fixed by Lemma 1 and 71 are free (Pandya §3.1: 448/377/71).
- $3^{15}$ times the fixed parts: $C_O=-162\,437\,100\,831\,360$ and $C_T=162\,421\,843\,199\,616$ (App. B).
- $O$ has exactly 34 nonzero free coefficients. $T$ has the same 34 with exactly opposite signs. All 34 have $k=8$, the minimum over relabellings (§3.3).
- $\mathcal L(O+T)=(C_O+C_T)/3^{15}=-15\,257\,631\,744/3^{15}=\mathbf{-775168/729}$.

**Conclusion (proved, given the exact computation).** Suppose an AME(15,3) state existed. By Lemma 1 its fixed orbits take the values above. With $J=\sum_{\eta\ \rm free}c_O(\eta)\,3^{15}\mathcal L(\eta)$ we get
$$0\le3^{15}(\mathcal L(O)+\mathcal L(T))=(C_O+J)+(C_T-J)=-15\,257\,631\,744,$$
which is a contradiction. This reproduces Pandya's Theorem 1.

*Consistency with the archive (by hand; not used):* the weights in `witness15.json` equal my weights divided by the contraction scales. For example, $556192/2=278096$, $40401504/8=5050188$, $243\cdot49868/12=1009827$ and $243\cdot2010=488430$.

## 4. Theorem T4 — negative controls

**Proposition (soundness; proved).** Suppose an AME$(n,d)$ state $\psi$ exists. Then no finite non-negative combination of ordinary and transposed tests (any $a,b,c,m$ and any vectors $v$) can have all free coefficients equal to zero and a negative constant after the Lemma 1 values are inserted. More generally, the true values $\mathcal L_\psi(\eta)$ form a common feasible point of both matrix families.

*Proof.* By T1 and T2 every test is non-negative at $\psi$. By Lemma 1 the fixed values equal those inserted. So the combination equals its constant, which must therefore be $\ge0$. $\square$

It therefore suffices to show that the three explicit states are AME. This is done exactly in `c55r1_controls.py`, and the results are in `c55r1_controls.out`.

- **AME(4,3)** and **AME(6,4).** Take the uniform superposition $|C|^{-1/2}\sum_{c\in C}|c\rangle$ over the linear code with generator $[I\mid B]$: $B=\begin{psmallmatrix}1&1\\1&2\end{psmallmatrix}$ over $\mathbb F_3$, and $B=\begin{psmallmatrix}1&1&1\\1&2&3\\1&3&2\end{psmallmatrix}$ over $\mathbb F_4=\mathbb F_2[x]/(x^2+x+1)$ with $2\leftrightarrow x$. All $q^k$ codewords are enumerated. The minimum distance is $n/2+1$, so the code is MDS.

  *Proof of AME.* For $|S|=n/2$, two codewords that agree on $S$ differ in at most $n/2<d_{\min}$ places, so they are equal. Hence projection onto $S$ is a bijection $C\to\mathbb F_q^{S}$, and likewise onto $S^c$. The flattening across $S|S^c$ is therefore $q^{-n/4}$ times a permutation matrix, so $\rho_S=I/q^{n/2}$. Smaller reductions are partial traces of this. $\square$
- **AME(8,5).** Take the graph state $\psi(x)=5^{-4}\omega_5^{\sum_{i<j}A_{ij}x_ix_j}$ for the symmetric, zero-diagonal matrix $A$ over $\mathbb F_5$ printed in the script. All 35 cut blocks $A_{S,S^c}$ ($|S|=4$, $0\in S$; the complementary cut uses the transpose) have nonzero Leibniz determinants mod 5.

  *Proof of AME.* For the cut $S|S^c$, $\psi(x_S,x_{S^c})=5^{-4}\omega^{q_S(x_S)}\omega^{q_{S^c}(x_{S^c})}\omega^{x_S^TA_{S,S^c}x_{S^c}}$. The first two phases are diagonal unitaries on each side. Moreover $\sum_y\omega^{(x-x')^TA_{S,S^c}y}=5^4\delta_{xx'}$ because $A_{S,S^c}$ is invertible. Hence $\rho_S=I/625$. $\square$ *Numerical replay:* the maximum entrywise deviation of $\rho_S$ from $I/625$ over the 35 cuts is $5\cdot10^{-18}$.

Hence **the method cannot exclude AME(4,3), AME(6,4) or AME(8,5)** (proved).

**Moment-level controls (computer-assisted exact).** These check the implementation, not the theorem. For each state the scripts compute **every** moment $E(W_g)$, $g\in S_3^n$, exactly:

- **Code states.** $E(W_g)=q^{-\operatorname{rank}}$, where the rank is that of the linear system "$w_b\in C$ for $b=0,1,2$" over $\mathbb F_q$ in the $3k$ message variables, with $w_b(i)=c_{g_i^{-1}(b)}(i)$.
- **Graph state.**
  $$E(W_g)=5^{-24}\sum_{X\in\mathbb F_5^{24}}\omega^{Q_g(X)},\qquad Q_g=\sum_{i<j}A_{ij}\sum_bx_b(i)\big[x_{\pi_{ij}(b)}(j)-x_b(j)\big],\quad\pi_{ij}=g_j^{-1}g_i.$$
  This expression is up to an overall sign of $Q_g$, which is irrelevant because the value is real. Congruence-diagonalising $Q_g$ to $\operatorname{diag}(a_1,\dots,a_r,0,\dots)$ over $\mathbb F_5$ and using $\sum_x\omega^{ax^2}=\big(\tfrac a5\big)\sqrt5$ (since $5\equiv1\bmod4$) gives $E=\big(\tfrac{a_1\cdots a_r}{5}\big)5^{-r/2}$. The value is stored exactly in $\mathbb Q(\sqrt5)$. To reduce work, $g_1=e$ is fixed (left invariance) and assignments are canonicalised under simultaneous conjugation.

The scripts then check three things:
(i) $\mathcal L$ is constant on GROUP orbits;
(ii) $\mathcal L$ equals Lemma 1 on **every** fixed orbit;
(iii) for **every** $(a,b,c,m)$, the ordinary and the transposed matrices $\big[\mathcal L(X^aY^b\Delta^c\,M_{j_1k_1}\cdots M_{j_mk_m})\big]_{j,k\in\{0,1\}^m}$ on the **full** real auxiliary space $\mathbb R^{2^m}$ are PSD. This is checked by exact symmetric elimination in $\mathbb Q$, or in $\mathbb Q(\sqrt5)$ with exact sign tests. The full space contains Pandya's App. A test spaces, so this is stronger than the paper's matrix tests.

| State | Orbits | Free orbits, $q^n\mathcal L$ | Matrices per family | Result |
|---|---|---|---|---|
| AME(4,3) | 10 | none | 22 (total dim 69) | all PSD; Lemma 1 on all 10 |
| AME(6,4) | 26 | $(0,0,0,2,2,2)$: 16; $(1,1,1,1,1,1)$: 1 | 50 (dim 316) | all PSD |
| AME(8,5) | 57 | $(0,0,0,2,3,3)$: 233/35; $(0,1,1,2,2,2)$: 51/35; $(1,1,1,1,2,2)$: $-9/35$ | 95 (dim 1329) | all PSD; no $\sqrt5$ part survives |

*Numerical, not used:* the Gauss-sum and congruence formula agrees with brute-force summation on 20 random 4-variable forms.

**Remark (scope).** At $n=8$ the same 57 orbits occur with the same three free orbit types, $(0,0,0,2,3,3)$, $(0,1,1,2,2,2)$ and $(1,1,1,1,2,2)$, as for AME(8,4) (cf. `../plan.md`, L3). This calibration says nothing about AME(8,4) by itself. It confirms that the machinery and its sign conventions agree with an existing complex-amplitude AME state at $n=8$.

## 5. Possible gaps checked

- **Convention dependence.** The meanings of $r$ versus $r^{-1}$ and of $rs$ versus $sr$ could depend on conventions. This is immaterial: conjugation by $s$ swaps $r\leftrightarrow r^2$ and $rs\leftrightarrow r^2s$, and inversion swaps $r\leftrightarrow r^2$ while fixing the transpositions. Both are in GROUP, so $\mathcal L$ is unchanged. In any case my convention reproduces App. A's transposition table literally.
- **Complex coefficients.** Lemma B uses $\operatorname{Re}c(t)$ and needs no reality assumption on the test polynomials.
- **Lemma 1 ties.** All admissible relabellings are proved to give the true value, and their agreement is asserted computationally for every orbit.
- **Exactness.** All asserted quantities are integers, Fractions, $\mathbb Z[\omega]$ pairs or $\mathbb Q(\sqrt5)$ pairs. The numpy int64 operator checks involve entries at most $O(d^3)$, so overflow is impossible. Floating point appears only in the three labelled numerical sanity checks.
