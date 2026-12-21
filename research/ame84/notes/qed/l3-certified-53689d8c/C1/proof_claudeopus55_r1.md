# C1 — compact quadratic lift of the full $\mu=-i$ system (prover, round 1)

**Status: C1 is PROVED.** The proof is by hand, and it uses finitely many exact facts about explicit integer or Gaussian-integer data. Those facts were checked by `verify_C1_claudeopus55_r1.py`, which writes `verify_C1_claudeopus55_r1.out`, and by the reviewed scripts of the Cayley draft. Each claim below is labelled **proved** (a hand argument), **exact** (computer-assisted with exact arithmetic) or **numerical** (a sanity replay that no step depends on).

This note gives no counterexample and no infeasibility certificate. C1 is a lossless reformulation. Whether the lifted system is infeasible (C3) is still **open**.

Corrections and additions to the plan's sketch:

1. Given the equalities, the lower shell inequality $g_1\ge0$ is **implied** at every real point (Lemma 6). A certificate for C3 may therefore use it freely. The upper inequality is **not** implied: it holds only at a gauge representative.
2. Each $q_w$ is a Hermitian quadratic form in $V$ alone, with **integer** coefficients (Lemma 2).
3. The equivalence also holds for a subsystem formed by any set $I$ of whole cut representatives (Corollary 8). If $0127\notin I$, the lower inequality must be dropped.

---

## 0. Statement

**Conventions.** These are the reviewed conventions of `../../twisted-44-nogo-96644ba6/plan.md` (L1, L2) and of the Cayley draft `../../../aletheia/d92ee5fb-323e-4e01-afa9-c546b27d9322/draft_1.md`, §§1–3.

- The halves are $A=(0,4,2,6)$ and $B=(1,3,7,5)$. Each site is a ququart made of two qubits, (high, low).
- On one half, $R=D_0\,\Pi$. Here $\Pi$ moves the digit at position $k$ to position $k+1 \pmod 4$, and $D=Z_{\rm high}$.
- The twist is $T=R\otimes R$. A flat-cycle vector is $\psi=\operatorname{vec}(U_{\rm ph})/16$. By L1–L2, $T\psi=-i\psi$ with $U_{\rm ph}$ unitary iff $RU_{\rm ph}R^{-1}=-iU_{\rm ph}$. Write $\mathcal U_{-i}$ for the set of such unitaries. They are the eight interacting $32\times32$ blocks of L2.
- Let $W_h$ be the orthogonal, symmetric, on-site Hadamard on every high qubit of a half (so $W_h^2=I$). Put $R_H=W_hRW_h$. Then $R_H=X_{{\rm high},0}\,\Pi$ is a permutation matrix with 32 orbits of length 8. Label its basis words $(a,t)$, $a<32$, $t\in\mathbb Z/8$, so that $R_H(a,t)=(a,t+1)$.
- $U_0$ is the Gaussian monomial reference of draft §2 (`cayley.frame`, `cayley.reference`). It is unitary and satisfies $R_HU_0R_H^{-1}=-iU_0$.
- For a physical mixed Pauli label $w=P\otimes Q$ (with $P$ on $A$, $Q$ on $B$, both Hermitian Pauli strings), set $P'=W_hPW_h$ and $Q'=W_hQW_h$. Write $\mathsf W$ for the set of 299,140 retained labels of `pauli_rows.py` (orientation mask $0$, i.e. the literal L2 sets $C$).

**Unknowns** (all real):

- $y\in\mathbb R^{8177}$, the free coordinates of the reviewed gauge. Their rational linear lift is $\hat y\in\mathbb R^{8192}$, and $H=H(\hat y)$ (see F4).
- $v\in\mathbb R^{16384}$, the real and imaginary parts of $v_{abd}\in\mathbb C$ for $0\le a,b<32$ and $d\in\mathbb Z/8$. They define
$$
V_{(a,t),(b,t+d)}=v_{abd}\qquad(\text{all }t).
$$

**System $\mathcal S(\mathsf W)$:**
$$
\begin{aligned}
&\text{(E1)}\quad V(I-iH)=I+iH &&\text{(16,384 real equations),}\\
&\text{(E2)}\quad q_w(V):=\operatorname{tr}\big((U_0V)^\dagger P'(U_0V)Q'^{\mathsf T}\big)=0 &&(w\in\mathsf W),\\
&\text{(G)}\quad g_1=17\operatorname{tr}H^2-3840\ge0,\qquad g_2=65280-\operatorname{tr}H^2\ge0 .
\end{aligned}
$$

> **Lemma C1.** For $\mu=-i$, some $U\in\mathcal U_{-i}$ satisfies every mixed Pauli trace equation $\operatorname{tr}(U^\dagger PUQ^{\mathsf T})=0$ of L2 **iff** $\mathcal S(\mathsf W)$ has a real solution $(y,v)$.

---

## 1. Facts used, with provenance

**F1 (proved; L2 of the parent plan).** A vector $\psi=\operatorname{vec}(U_{\rm ph})/16$ with $U_{\rm ph}\in\mathcal U_{-i}$ is AME iff all the L2 mixed tests vanish. Equivalently, every listed cut $C\in\mathcal C$ is flat: $\rho_C=I/256$. Here $\langle P\otimes Q\rangle_\psi=\operatorname{tr}(U_{\rm ph}^\dagger PU_{\rm ph}Q^{\mathsf T})/256$. One-sided nonidentity expectations vanish by unitarity.

For each single cut $C$, the following are equivalent:

- $C$ is flat;
- all nonidentity Pauli expectations supported in $C$ vanish;
- (given unitarity) all *mixed* ones vanish.

The reason is that the traceless Paulis supported in $C$ form a Hilbert–Schmidt orthogonal basis for $\rho_C-I/256$.

**F2 (exact).** The following facts about the frame are checked by `cayley.py` and by part [1] of our script, which independently builds $R$ and $W$ from $4\times4$ site matrices:

- $R^4=D^{\otimes4}$ and $R$ is real orthogonal.
- $W_hRW_h$ equals the draft permutation $r(w)=\mathrm{rot}(w)\oplus 2$, and it has 32 orbits of length 8.
- $U_0$ is a monomial matrix with entries in $\{\pm1,\pm i\}$, it is unitary, and $R_HU_0R_H^{-1}=-iU_0$ exactly.

**F3 (proved + exact).** A matrix $M$ commutes with the permutation $R_H$ iff it is constant on the orbits of index pairs under the simultaneous shift $((a,t),(b,s))\mapsto((a,t+1),(b,s+1))$. Each orbit has length 8, because every point orbit does. There are $65536/8=8192$ orbits, indexed by $(a,b,d=s-t)$; this count is checked in [2].

So the complex centralizer $\mathcal Z$ of $R_H$ is exactly $\{V(v)\}$, with $8192$ complex $=16{,}384$ real coordinates. An element of $\mathcal Z$ vanishes iff all its orbit coordinates do. $\mathcal Z$ is an algebra, and it is closed under $\dagger$.

**F4 (exact).** The Hermitian elements of $\mathcal Z$ satisfy $h_{ba,-d}=\overline{h_{abd}}$. They are parametrised linearly and bijectively by the 8,192 real coordinates of `cayley.gauge`: real and imaginary parts of the lexicographically smaller member of each conjugate pair, and only a real part at the 64 self-paired triples.

Let $\Gamma\in\mathbb Z^{15\times8192}$ be the draft's gauge matrix. Part [3] rebuilds, from explicit $4\times4$ Pauli matrices, the fifteen Hermitian generators
$$
\mathsf G=\{I\}\cup\{G_P,\ U_0^\dagger G_PU_0\},\qquad G_P=\sum_{j=0}^{3}P_{(j)},
$$
where $P$ runs over the seven nonidentity two-qubit Paulis $i^{|x\wedge z|}X^xZ^z$ with $z_{\rm high}=0$. These are exactly the nonidentity Paulis commuting with $X_{\rm high}$. Part [3] checks that each generator commutes with $R_H$, and that
$$
8\,\Gamma\hat y=\big(\operatorname{tr}(H(\hat y)G)\big)_{G\in\mathsf G}\quad\text{identically.}
$$
`cayley.out` exhibits a $15\times15$ minor of $\Gamma$ with determinant $65{,}536\neq0$. So $\ker\Gamma$ has dimension $8177$. Solving for the 15 pivot columns over $\mathbb Q$ gives a rational linear isomorphism $y\mapsto\hat y$ from $\mathbb R^{8177}$ onto $\ker\Gamma$. This is the "reviewed 8,177-coordinate gauge". Also $\operatorname{tr}H^2=8\sum_\ell m_\ell\hat y_\ell^2$, with $m_\ell\in\{1,2\}$; this is a positive definite rational quadratic form in $y$.

**F5 (proved + exact): signed-orbit reduction.** Let $U\in\mathcal U_{-i}$ and $\psi=\operatorname{vec}(U_{\rm ph})/16$. Put $Z^g=T^4=\bigotimes_{\rm sites}Z_{\rm high}$, so $Z^g\psi=(-i)^4\psi=\psi$. For every operator $O$ on the eight sites:

- (a) $\langle O\rangle=\langle TOT^\dagger\rangle$, since $T^\dagger\psi=i\psi$.
- (b) $\langle O\rangle=\langle OZ^g\rangle$.
- (c) If $O$ anticommutes with $Z^g$, then $\langle O\rangle=\langle Z^gOZ^g\rangle=-\langle O\rangle=0$.
- (d) $\langle P\otimes I\rangle=\operatorname{tr}P/256=0$ and $\langle I\otimes Q\rangle=0$ for nonidentity $P,Q$ (unitarity).

$T$ maps Pauli strings to signed Pauli strings, and $T$ commutes with $Z^g$. So the operators $\pm TOT^\dagger$ and $\pm OZ^g$ generate, from a Hermitian Pauli label, a finite signed orbit of labels (at most 8 of them). All the labels in the orbit have expectations equal up to sign.

Consequently, each original L2 test of a cut $C$ falls into one of two cases:

- (i) It vanishes **identically on the slice**. This happens if (c) applies, or the orbit contains one label with both signs, or the orbit contains a one-sided nonidentity label (d). No orbit reaches the identity: [6] asserts this for every orbit.
- (ii) It equals $\pm\langle w\rangle$, where $w$ is the minimal packed label of its orbit.

Let $\mathsf W_C$ be the set of these $w$ for cut $C$. Then $\mathsf W=\bigcup_{C\in\mathcal C}\mathsf W_C$.

Hence, on $\mathcal U_{-i}$:
$$
\text{all L2 tests of }C\text{ vanish}\iff\langle w\rangle=0\ \ \forall w\in\mathsf W_C .
$$

- ($\Rightarrow$) Each $w\in\mathsf W_C$ is $\pm$ some test of $C$.
- ($\Leftarrow$) Each test of $C$ is identically $0$ or $\pm$ some $w\in\mathsf W_C$.

Part [6] re-derives the signed orbits **independently** of `pauli_rows.py`. It obtains the site signs of $D(\cdot)D$ and of $(\cdot)Z_{\rm high}$ by multiplying explicit $4\times4$ matrices, and it closes orbits by breadth-first search. It reproduces:

- 765,900 mixed tests, 382,956 commuting with $Z^g$, and 382,732 signed survivors;
- the **identical** set $\mathsf W_C$ for each of the 12 cuts, of sizes 32513, 30713, 30713, 16257, 32400, 30713, 32400, 32400, 32513, 16257, 30713, 32400;
- the union $|\mathsf W|=299{,}140$, equal to the `pauli_rows` set.

The sorted labels are saved as `retained_labels_claudeopus55_r1.npy` (uint32, with the `pauli_rows` packing).

**F6 (exact).** $\operatorname{vec}(U_0)/16$ is a product across the cut $0127$. In the physical-to-position dictionary, $0127$ consists of positions $\{0,2\}$ of $A$ and positions $\{0,2\}$ of $B$. Part [5] and `cayley.py` check that the flattening has a full $16\times16$ support rectangle and that every phase minor factors. Hence the flattening has Schmidt rank one.

---

## 2. Structure of the lifted system

**Lemma 1 (proved).** For each $w=P\otimes Q$, the map $W_h$ satisfies $q_w(V)=\operatorname{tr}(U_{\rm ph}^\dagger PU_{\rm ph}Q^{\mathsf T})$ with $U_{\rm ph}=W_h(U_0V)W_h$. If $V\in\mathcal Z$ is unitary, then $U_{\rm ph}\in\mathcal U_{-i}$ and $q_w(V)=256\langle w\rangle_\psi$.

*Proof.* Since $W_h$ is real symmetric with $W_h^2=I$, we have $Q'^{\mathsf T}=W_hQ^{\mathsf T}W_h$. Substitute this into the trace and use cyclicity.

If $V\in\mathcal Z$ is unitary, then $U_0V$ is unitary. Also $R_H(U_0V)R_H^{-1}=(R_HU_0R_H^{-1})(R_HVR_H^{-1})=-iU_0V$. Conjugating by $W_h$ gives $RU_{\rm ph}R^{-1}=-iU_{\rm ph}$. The last identity is F1's formula. ∎

**Lemma 2 (proved; degrees, coefficients, counts).**

- (E1) consists of exactly 16,384 real equations of degree $\le2$ in $(y,v)$. Each is bilinear in $(\hat y,v)$ plus a term linear in $\hat y$, with rational coefficients in $y$.
- Each $q_w$ is a homogeneous real quadratic form in $v$ alone, with **integer** coefficients.
- $g_1$ and $g_2$ are rational quadratics in $y$.

*Proof.* **(E1).** $V$, $H$ and $I$ lie in the algebra $\mathcal Z$. So $\Delta=V(I-iH)-(I+iH)\in\mathcal Z$, and $\Delta=0$ iff its 8,192 complex orbit coordinates vanish (F3). Those coordinates are
$$
\Delta_{abd}=\sum_{c,e}v_{ace}\big(\delta_{cb}\delta_{d-e,0}-ih_{cb,d-e}\big)-\delta_{ab}\delta_{d0}-ih_{abd}.
$$
Each $h$ is a real coordinate of $\hat y$ (or $\pm i$ times one), and $\hat y$ is rational linear in $y$ (F4). Taking real and imaginary parts gives the 16,384 real equations.

**(E2).** We have $q_w(V)=\operatorname{tr}(V^\dagger AVB)$ with $A=U_0^\dagger P'U_0$ and $B=Q'^{\mathsf T}$. Conjugation by a Hadamard maps $X\to Z$, $Z\to X$ and $Y\to-Y$. So $P'$ and $Q'$ are $\pm$ Pauli strings, with entries in $\{0,\pm1,\pm i\}$. $U_0$ has entries in $\{0,\pm1,\pm i\}$. Hence $A$ and $B$ have entries in $\mathbb Z[i]$, and so
$$
q_w=\sum_{\alpha,\beta}c_{\alpha\beta}\,\overline{v_\alpha}v_\beta,\qquad c_{\alpha\beta}\in\mathbb Z[i].
$$

$A$ and $B$ are Hermitian: $B^\dagger=\bar Q'=Q'^{\mathsf T}$ because $Q'$ is Hermitian. Therefore $\overline{q_w(V)}=\operatorname{tr}((V^\dagger AVB)^\dagger)=\operatorname{tr}(BV^\dagger AV)=q_w(V)$ for every complex $V\in\mathcal Z$, not only unitary ones.

Expanding $v_\alpha=s_\alpha+it_\alpha$ makes $q_w$ a polynomial in $(s,t)$ with $\mathbb Z[i]$ coefficients that is real at all real arguments. So its imaginary-part polynomial vanishes identically, and its coefficients are integers.

**(G).** This follows from F4. ∎

**Lemma 3 (proved; Cayley on real points).** For real $y$ (so $H=H^\dagger$ and $H\in\mathcal Z$), the matrix $I-iH$ is invertible. Equation (E1) then has the unique solution $V=(I+iH)(I-iH)^{-1}$, which is unitary and lies in $\mathcal Z$.

*Proof.* Suppose $(I-iH)x=0$. Then $0=\langle x,(I-iH)x\rangle=\|x\|^2-i\langle x,Hx\rangle$ with $\langle x,Hx\rangle\in\mathbb R$, so $x=0$. Uniqueness is immediate.

$I\pm iH$ commute and $(I-iH)^\dagger=I+iH$. Hence
$$
V^\dagger V=(I+iH)^{-1}(I-iH)(I+iH)(I-iH)^{-1}=I .
$$
Finally, $\mathcal Z$ is closed under products and inverses: the inverse of $I-iH$ is a polynomial in it, by Cayley–Hamilton. ∎

*Remark (draft equivalence).* Put $N=(I+iH)\operatorname{adj}(I-iH)$ and $\delta=\det(I-iH)$. On real points (E1) gives $V=N/\delta$, so $q_w(V)=|\delta|^{-2}q_w(N)$. This holds because $q_w$ is a Hermitian form, so $q_w(cX)=|c|^2q_w(X)$. Thus eliminating $V$ returns exactly the draft's degree-$\le512$ tests in the 8,177 variables, multiplied by the strictly positive $|\delta|^{-2}$.

---

## 3. Proof of "$\Leftarrow$" (proved)

Let $(y,v)$ be a real solution of $\mathcal S(\mathsf W)$, and put $H=H(\hat y)$.

By Lemma 3, $V\in\mathcal Z$ is unitary. By Lemma 1, $U_{\rm ph}=W_hU_0VW_h\in\mathcal U_{-i}$, and $256\langle w\rangle_\psi=q_w(V)=0$ for all $w\in\mathsf W$. F5 applied to each $C\in\mathcal C$ shows that every L2 mixed test vanishes at $U_{\rm ph}$.

So $U_{\rm ph}$ solves the L2 system. The gauge and (G) were not used: this direction holds at **every** real point of (E1)+(E2). ∎

---

## 4. Proof of "$\Rightarrow$" (proved)

Let $U_1\in\mathcal U_{-i}$ (physical) satisfy all L2 tests. Pass to the Hadamard frame, $U=W_hU_1W_h$, so that $R_HUR_H^{-1}=-iU$.

**(a) Local group.** Let $\mathcal K_1=\{K\in U(4):KX_{\rm high}=X_{\rm high}K\}\cong U(2)\times U(2)$. This group is compact. Let $\mathcal K=\{K^{\otimes4}:K\in\mathcal K_1\}$, acting on a half.

For $L,M\in\mathcal K$, put $U^{L,M}=LUM^{\mathsf T}$. Then:

- $K^{\otimes4}$ commutes with $\Pi$ (identical factors) and with $X_{{\rm high},0}$, so $L$ commutes with $R_H$.
- $M^{\mathsf T}=(K^{\mathsf T})^{\otimes4}$, and $K^{\mathsf T}\in\mathcal K_1$ because $X_{\rm high}$ is real symmetric. So $M^{\mathsf T}$ also commutes with $R_H$.
- Hence $U^{L,M}$ is unitary and $R_HU^{L,M}R_H^{-1}=-iU^{L,M}$.
- $\operatorname{vec}(LUM^{\mathsf T})=(L\otimes M)\operatorname{vec}(U)$ is a product of on-site unitaries over all eight sites. It preserves every reduced spectrum, so every cut that was flat remains flat.

By F1 (cut by cut), $U^{L,M}$ again satisfies all L2 tests. The scalars $e^{i\phi/4}I_4\in\mathcal K_1$ give every global phase $e^{i\phi}$.

**(b) A maximiser.** The function $F(L,M)=|\det(I+U_0^\dagger LUM^{\mathsf T})|$ is continuous on the compact group $\mathcal K\times\mathcal K$, so it attains its maximum at some $(L_*,M_*)$.

The maximum is positive. The polynomial $z\mapsto\det(I+zU_0^\dagger U)$ has constant term $1$, so it is nonzero on the unit circle except at finitely many points. Choosing the global phase accordingly gives $F>0$.

Put $U_*=U^{L_*,M_*}$ and $V_*=U_0^\dagger U_*$. Then $V_*$ is unitary, commutes with $R_H$ (F2), and has no eigenvalue $-1$. So $H_*:=i(I+V_*)^{-1}(I-V_*)$ is Hermitian and lies in $\mathcal Z$. Its eigenvalues are $\tan(\theta_j/2)$, where $e^{i\theta_j}$ ($|\theta_j|<\pi$) are the eigenvalues of $V_*$. Moreover $V_*(I-iH_*)=I+iH_*$.

By F4, $H_*=H(\hat y_*)$ for a unique $\hat y_*\in\mathbb R^{8192}$.

**(c) Gauge.** Let $G$ be Hermitian and $Y\in\{e^{isG},\,U_0^\dagger e^{isG}U_0\}$. Since $(I+V_*)^{-1}V_*=V_*(I+V_*)^{-1}=\tfrac12(I+iH_*)$,
$$
\frac{d}{ds}\Big|_{0}\log|\det(I+V_*e^{isG})|=\operatorname{Re}\operatorname{tr}\big((I+V_*)^{-1}V_*\,iG\big)=\operatorname{Re}\Big(\tfrac i2\operatorname{tr}G-\tfrac12\operatorname{tr}(H_*G)\Big)=-\tfrac12\operatorname{tr}(H_*G).
$$
The last step uses that $\operatorname{tr}G$ and $\operatorname{tr}(H_*G)$ are real. For left multiplication, $\det(I+U_0^\dagger e^{isG}U_0V_*)$, the same computation with $A=U_0^\dagger GU_0$ in place of $G$ (and cyclicity) gives $-\tfrac12\operatorname{tr}(H_*U_0^\dagger GU_0)$.

These one-parameter families stay inside $\mathcal K\times\mathcal K$ in the following cases:

- Right: $G=\sum_j(K^{\mathsf T})_{(j)}$ for Hermitian $K$ commuting with $X_{\rm high}$. As $K$ varies, $K^{\mathsf T}$ ranges over the same real span of the eight Paulis with $z_{\rm high}=0$.
- Left: $G=\sum_jK_{(j)}$.

$\log F$ is smooth near its positive maximum, so all these derivatives vanish. Taking the eight Pauli basis elements (the identity gives $\operatorname{tr}H_*=0$) gives exactly $\operatorname{tr}(H_*G)=0$ for all $G\in\mathsf G$. By F4 this means $\Gamma\hat y_*=0$. So $\hat y_*$ is the lift of a unique $y_*\in\mathbb R^{8177}$.

**(d) Upper bound $g_2\ge0$.** For real $t$, the matrix $e^{it}U_*$ is again of the form $U^{L,M}$, so $|\det(I+e^{it}V_*)|\le|\det(I+V_*)|$. Put
$$
p(t)=\prod_{j=1}^{n}\frac{\cos\frac{t+\theta_j}{2}}{\cos\frac{\theta_j}{2}}=\prod_{j=1}^{n}\Big(\cos\tfrac t2-h_j\sin\tfrac t2\Big),\qquad n=256,
$$
where the $h_j$ are the eigenvalues of $H_*$. Since $|1+e^{i\phi}|=2|\cos(\phi/2)|$, we get $|p(t)|=|\det(I+e^{it}V_*)|/|\det(I+V_*)|\le1$, and $p(0)=1$.

The factors $f_j$ satisfy $f_j''=-f_j/4$. So $(\log p)'(0)=-\tfrac12\operatorname{tr}H_*=0$ and $(\log p)''(0)=-\tfrac14(n+\operatorname{tr}H_*^2)$. Hence $p''(0)=-\tfrac14(n+\operatorname{tr}H_*^2)$; [8] checks this identity symbolically.

$p$ is homogeneous of degree $n=256$ in $(\cos\frac t2,\sin\frac t2)$. Every such monomial is a combination of $e^{ikt}$ with $|k|\le128$, so $p$ is a real trigonometric polynomial of degree $\le d:=128$. Its even part $q(t)=\frac12(p(t)+p(-t))=P(\cos t)$, where $P$ is an algebraic polynomial of degree $\le d$ with $|P|\le1$ on $[-1,1]$ and $P(1)=1$. Also $q''(0)=p''(0)$, and $q''(0)=-P'(1)$ because $q'(t)=-\sin t\,P'(\cos t)$. So
$$
\tfrac14(n+\operatorname{tr}H_*^2)=P'(1)\le d^2 .
$$

The last step is A. A. Markov's endpoint inequality (1889); here is a self-contained proof. Take the nodes $x_k=\cos(k\pi/d)$, $k=0,\dots,d$, with Lagrange basis $\ell_k$. Then $P=\sum_kP(x_k)\ell_k$, so $P'(1)\le\sum_k|\ell_k'(1)|$.

The signs of $\ell_k'(1)$ alternate:

- For $k\ge1$, $\ell_k$ contains the factor $(x-x_0)=(x-1)$. So $\ell_k'(1)=\prod_{j\ne0,k}(1-x_j)\big/\prod_{j\ne k}(x_k-x_j)$. The numerator is positive. The denominator has exactly $k$ negative factors (those with $j<k$), so the sign is $(-1)^k$.
- $\ell_0'(1)=\sum_{j\ge1}(1-x_j)^{-1}>0$.

The Chebyshev polynomial satisfies $T_d(x_k)=(-1)^k$. Therefore $\sum_k|\ell_k'(1)|=\sum_k(-1)^k\ell_k'(1)=T_d'(1)$. Finally, $T_d'(\cos t)=d\sin(dt)/\sin t\to d^2$ as $t\to0$, so $T_d'(1)=d^2$.

Hence $\operatorname{tr}H_*^2\le4d^2-n=n^2-n=65{,}280$.

**(e) Lower bound $g_1\ge0$.** See Lemma 6, applied to $H_*$. The point $U_*$ is flat on $0127$, because $0127\in\mathcal C$ and (a) applies.

**(f) Assembly.** Take $(y_*,v_*)$, where $v_*$ is the vector of orbit coordinates of $V_*$. Then:

- (E1) holds by (b).
- (E2) holds because $q_w(V_*)=256\langle w\rangle=\pm256\langle\text{an L2 test}\rangle=0$, by Lemma 1, F5 and (a).
- (G) holds by (d) and (e).

∎

**Lemma 6 (proved; the lower shell is implied).** Let $H=H^\dagger\in\mathcal Z$ be arbitrary, with no gauge assumed. Put $V=(I+iH)(I-iH)^{-1}$, and suppose that the state of $U_0V$ is flat on the cut $0127$. Then $\operatorname{tr}H^2\ge3840/17$.

In particular, at any real point of (E1)+(E2) we have $g_1\ge0$, since $\mathsf W_{0127}\subseteq\mathsf W$ and F5 give flatness of $0127$.

*Proof.* By F6, $\psi_0=\operatorname{vec}(U_0)/16=a\otimes b$ across $C=0127$, with $a$ and $b$ unit vectors. This remains true in either frame, because $W_h$ is on-site. We have $\langle\psi_0,\psi\rangle=\operatorname{tr}(U_0^\dagger U_0V)/256=\operatorname{tr}V/256$.

Each eigenvalue of $V$ has real part $(1-h_j^2)/(1+h_j^2)=1-2\phi(h_j^2)$, where $\phi(s)=s/(1+s)$. Since $\phi''(s)=-2(1+s)^{-3}<0$ on $s\ge0$, Jensen's inequality gives
$$
\operatorname{Re}\frac{\operatorname{tr}V}{256}\ \ge\ 1-2\phi(r)=\frac{1-r}{1+r},\qquad r=\frac{\operatorname{tr}H^2}{256}.
$$

On the other hand,
$$
|\langle a\otimes b,\psi\rangle|\le\|(\langle a|\otimes I)\psi\|=\langle a|\rho_C|a\rangle^{1/2}=\frac1{16},
$$
by flatness.

If $r<15/17$, then $(1-r)/(1+r)>1/16$, which is a contradiction (exact: [4]). So $r\ge15/17$, i.e. $\operatorname{tr}H^2\ge256\cdot15/17=3840/17$. ∎

---

## 5. Subsystems (proved; useful for C3)

**Corollary 8.** Let $I\subseteq\mathcal C$ be a set of the L2 cut representatives, and let $\mathsf W_I=\bigcup_{C\in I}\mathsf W_C$. Here $\mathsf W_C$ is `pauli_rows.cut_rows` at orientation $0$, which [6] verified per cut.

The following are equivalent:

- some $U\in\mathcal U_{-i}$ is flat on every $C\in I$, equivalently satisfies all L2 tests of the cuts in $I$;
- $\mathcal S(\mathsf W_I)$ has a real solution, where $g_1$ is kept if $0127\in I$ and **deleted** otherwise.

*Proof.* The proofs of §§3–4 are cut-by-cut:

- F5 is applied to each $C\in I$ separately.
- The local actions in (a) preserve the flatness of each cut separately.
- (b)–(d) do not use flatness at all.
- (e) uses only the flatness of $0127$.

∎

Applied to $I_0=E\cup\{0134,0367\}$ of the plan, which contains $0127$: infeasibility of $\mathcal S(\mathsf W_{I_0})$ would already prove L3.

---

## 6. Scope and cautions

- **Real vs complex.** (E1)+(E2) is a polynomial system with no denominators. A complex certificate (an ideal containing $1$ for some subset of the *equalities*) would therefore be valid, a fortiori, for real points. Lemma 3 is a statement about real points only. Over $\mathbb C^{8177+16384}$, (E1) need not force unitarity: for complex $y$, $I-iH$ may be singular or $H$ may fail to be Hermitian. Do not import unitarity into a complex-algebraic argument unless it is added as equations, e.g. $V^\dagger V=I$ written in real coordinates.
- **Which inequalities carry content.** Given the equalities, $g_1\ge0$ is redundant (Lemma 6). $g_2\ge0$ and the gauge $\Gamma\hat y=0$ hold only at a representative chosen in §4. They are restrictions that lose no feasibility, not consequences of the equations. The C2 comparisons are not part of C1.
- **What is not claimed.** This note claims neither the independence of the 299,140 forms nor that the lifted system is infeasible, and it does not identify complementary individual expectations. Flatness relations are used only cut by cut (F1, F5). The upper bound is established for a maximiser of $|\det(I+U_0^\dagger U)|$, not for every chart point.
- **Numerical.** Part [7] is a numerical replay at three random real chart points, with $\operatorname{tr}H^2$ about $1.3\times10^4$, $1.4\times10^5$ and $1.3\times10^6$. It checks (E1) residuals, unitarity, commutation, the 15 gauge traces, the physical twist, and agreement of $q_w$ with the physical trace on 400 retained labels (with imaginary parts $\lesssim10^{-14}$). Residuals are $\le1.1\times10^{-12}$. It is a sanity check only.

## 7. Reproduction

From this folder (one foreground process, about 3 minutes; it imports `cayley.py` and `pauli_rows.py` from the draft folder):

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$env:OPENBLAS_NUM_THREADS = '1'
& $py -B .\verify_C1_claudeopus55_r1.py | Tee-Object -FilePath .\verify_C1_claudeopus55_r1.out
```

The output ends with `ALL CHECKS PASSED`. Sections [1]–[6] and [8] use integer or Gaussian-integer arithmetic. Part [6] uses complex `numpy` only on matrices with entries in $\{0,\pm1,\pm i\}$, where every operation is exact; its phase decoding asserts exact unit values.

**References.** Lemma C1 is the reformulation recorded in `../plan.md` and in `../../../aletheia/d92ee5fb-323e-4e01-afa9-c546b27d9322/{draft_1,review_1}.md`. The endpoint inequality is from A. A. Markov, "On a question of D. I. Mendeleev", *Zapiski Imp. Akad. Nauk* (St. Petersburg) **62** (1889), 1–24 (in Russian). A complete proof is included in §4(d), so the argument does not depend on this citation.
