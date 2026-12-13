# L4 — Stability of the reduction to the flat cycle cut (prover, round 1)

**Verdict: L4 is TRUE, as stated, for every eigenvalue \(\mu=\zeta^m\) of \(T\) (all eight sectors).** The proof below is fully analytic (status: **proved**). It uses from L1 only the block facts \(\dim H_j=32\) and \(T\psi=\mu\psi\iff XH_j\subseteq H_{j+m}\ \forall j\); for completeness these facts are re-derived in §1 (the dimension count is quoted from L1). A separate script gives a **numerical** sanity check only; it is not used in the proof.

Precise statement proved (with the max on both sides over **all 35 cuts**):

> **Lemma L4.** Let \(\mu=\zeta^m\), \(\zeta=e^{2\pi i/8}\), and let \(\psi\in V_\mu=\ker(T-\mu I)\) be a unit vector. There is a unit vector \(\phi\in V_\mu\) with \(e_A(\phi)=0\) (flat on the cycle cut \(A|B\)) such that
> \[
> \|\psi-\phi\|_2\le e_A(\psi),\qquad e_C(\phi)\le e_C(\psi)+32\,e_A(\psi)\ \text{ for every 4-set }C,
> \]
> hence \(\max_C e_C(\phi)\le 33\max_C e_C(\psi)\).
>
> **Corollary (margin transfer).** If \(\delta>0\) and \(\max_{C\in\mathcal C}e_C(\phi)\ge\delta\) for every unit flat \(\phi\in V_\mu\) (i.e. every \(\phi=F_A^{-1}(U/16)\), \(U\in\mathcal U_\mu\)), then \(\max_C e_C(\psi)\ge\delta/33\) for every unit \(\psi\in V_\mu\). In particular no vector of \(V_\mu\) is AME(8,4).

Remark on the max: the right-hand maximum must include the cycle cut \(A=0246\) (or, equivalently by L2's orbit invariance, range over \(\mathcal C\cup\{0246\}\)); the bound uses \(e_A(\psi)\le\max_C e_C(\psi)\). A maximum over \(\mathcal C\) alone on the right is **not** what is proved here.

## 0. Notation and conventions

Sites \(0,\dots,7\), each \(\mathbb C^4\) with computational basis \(\{|0\rangle,\dots,|3\rangle\}\). \(P_\pi\) moves the digit of site \(j\) to site \(\pi(j)\), \(\pi=(0\,4\,2\,6)(1\,3\,7\,5)\), and \(T=D_0D_1P_\pi\), \(D=\operatorname{diag}(1,1,-1,-1)\) (same convention as `36426e0b…/draft_1.md` §1 and `survey_checks.py`).

For a 4-subset \(C\) with complement \(\bar C\), and a vector \(\psi\), the flattening \(M_C(\psi)\in\mathbb C^{256\times256}\) has rows indexed by the digits on \(C\) and columns by the digits on \(\bar C\) (any fixed orderings). Then \(\rho_C=M_CM_C^\dagger\) and \(e_C(\psi)=16\|M_CM_C^\dagger-I/256\|_F\). Two facts used repeatedly:

* (F1) **Flattening is an isometric linear reshape:** \(\|M_C(\psi)-M_C(\phi)\|_F=\|\psi-\phi\|_2\), and \(\|M_C(\psi)\|_F=\|\psi\|_2\).
* (F2) **Frobenius product bound:** for matrices \(P,Q\), \(\|PQ\|_F\le\|P\|_{\rm op}\|Q\|_F\) and \(\|PQ\|_F\le\|P\|_F\|Q\|_{\rm op}\). *Proof.* With columns \(q_k\) of \(Q\): \(\|PQ\|_F^2=\sum_k\|Pq_k\|^2\le\|P\|_{\rm op}^2\sum_k\|q_k\|^2\). The second follows by taking adjoints (\(\|Y^\dagger\|_F=\|Y\|_F\), \(\|Y^\dagger\|_{\rm op}=\|Y\|_{\rm op}\)). Also \(\|P\|_{\rm op}\le\|P\|_F\). ∎

Order \(A=(0,4,2,6)\), \(B=(1,3,7,5)\); write \(F_A(\psi)=M_A(\psi)\) with rows and columns in these orders, and \(X=16F_A(\psi)\). Since \(\rho_A=F_AF_A^\dagger=XX^\dagger/256\),
\[
e_A(\psi)=16\Big\|\tfrac{XX^\dagger}{256}-\tfrac I{256}\Big\|_F=\tfrac1{16}\|XX^\dagger-I\|_F. \tag{0.1}
\]
Also, for \(\phi\) with \(F_A(\phi)=U/16\), by (F1)
\[
\|\psi-\phi\|_2=\|F_A(\psi)-F_A(\phi)\|_F=\tfrac1{16}\|X-U\|_F. \tag{0.2}
\]

## 1. Block structure (from L1; derivation recalled)

**(a) \(T=R\otimes R\).** In the ordering \(A|B\), \(\pi\) maps position \(k\) of \(A\) to position \(k+1\pmod 4\) of \(A\) (\(0\to4\to2\to6\to0\)), and likewise on \(B\) (\(1\to3\to7\to5\to1\)); the two \(D\)'s act at position \(0\) of each half (sites 0 and 1). Since \(T\) permutes sites only within each half and its sign gates are single-site, \(T=R\otimes R\) with the same \(R=D_{0}P_{(0\,1\,2\,3)}\) on each half (positions). \(R\) is a signed permutation matrix, hence **real orthogonal**, so \(R^{\mathsf T}=R^{-1}=R^\dagger\). (Proved; also confirmed numerically in the script.)

**(b) Sector condition.** For \(\psi=\sum_{a,b}F_{ab}|a\rangle_A|b\rangle_B\), \((R\otimes R)\psi\) has coefficient matrix \(RFR^{\mathsf T}\). Hence \(T\psi=\mu\psi\iff RXR^{\mathsf T}=\mu X\iff RX=\mu XR\). Since \(R^8=I\) (L1: \(R^4=D^{\otimes4}\)), \(R\) is unitary and diagonalizable with orthogonal eigenspaces \(H_j=\ker(R-\zeta^jI)\), \(\mathbb C^{256}=\bigoplus_{j\in\mathbb Z/8}H_j\) (orthogonal sum). If \(RX=\mu XR\) and \(v\in H_j\), then \(R(Xv)=\mu XRv=\zeta^{j+m}Xv\), so \(XH_j\subseteq H_{j+m}\). Conversely, if \(XH_j\subseteq H_{j+m}\) for all \(j\), then \(RXv=\zeta^{j+m}Xv=\mu XRv\) for \(v\in H_j\), and by linearity \(RX=\mu XR\). (Proved.)

**(c) Dimensions.** \(\dim H_j=32\) for every \(j\) (L1, proved there by the trace computation \(\operatorname{tr}R^k=0\) for \(1\le k\le7\)). Thus every block below is square.

**(d) Block decomposition of \(X\).** Let \(\Pi_j\) be the orthogonal projector on \(H_j\) and set \(X_j:=X|_{H_j}:H_j\to H_{j+m}\). Since \(\sum_j\Pi_j=I\), \(X=\sum_j X\Pi_j=\sum_j\Pi_{j+m}X\Pi_j\). Consequently:

* \(X^\dagger H_{k}\subseteq H_{k-m}\): for \(v\in H_k\), \(w\in H_j\) with \(j\ne k-m\), \(\langle w,X^\dagger v\rangle=\langle Xw,v\rangle=0\) because \(Xw\in H_{j+m}\perp H_k\).
* \(XX^\dagger\) preserves each \(H_k\), and \(XX^\dagger|_{H_{j+m}}=X_jX_j^\dagger\). So \(XX^\dagger-I=\bigoplus_j\big(X_jX_j^\dagger-I_{H_{j+m}}\big)\) (orthogonal block-diagonal; \(j\mapsto j+m\) is a bijection of \(\mathbb Z/8\)), and
\[
\|XX^\dagger-I\|_F^2=\sum_{j}\|X_jX_j^\dagger-I_{H_{j+m}}\|_F^2. \tag{1.1}
\]
* For any other \(Y\) with \(YH_j\subseteq H_{j+m}\ \forall j\), \(X-Y\) has the same property and its blocks have mutually orthogonal domains and mutually orthogonal ranges, so
\[
\|X-Y\|_F^2=\sum_j\|X_j-Y_j\|_F^2. \tag{1.2}
\]
(Indeed, in an orthonormal basis adapted to \(\bigoplus H_j\), \(X-Y\) is a block-permutation matrix whose nonzero blocks are the \(X_j-Y_j\).)

## 2. Construction of \(\phi\) (blockwise polar factor, singular blocks completed)

Fix orthonormal bases of all \(H_j\), so each \(X_j\) is a \(32\times32\) complex matrix. By the singular value decomposition for square matrices (e.g. R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge Univ. Press, 2013, §2.6), there are **unitary** \(L_j\) (on \(H_{j+m}\)) and \(Q_j\) (on \(H_j\)) and \(\Sigma_j=\operatorname{diag}(\sigma_{j,1},\dots,\sigma_{j,32})\) with all \(\sigma_{j,k}\ge0\) such that
\[
X_j=L_j\Sigma_jQ_j^\dagger .
\]
The full (square) SVD exists for every square matrix, including singular ones: zero singular values simply have arbitrary orthonormal completions of the singular vectors. This is exactly the "completion of singular blocks"; it is possible because domain and range of \(X_j\) have the same dimension 32 (§1(c)). Define
\[
U_j:=L_jQ_j^\dagger:H_j\to H_{j+m}\ \text{(unitary)},\qquad U:=\sum_jU_j\Pi_j .
\]
Then:

1. \(UH_j=H_{j+m}\) for all \(j\), so \(U\in\mathcal U_\mu\) and, by §1(b), the vector \(\phi:=F_A^{-1}(U/16)\) lies in \(V_\mu\).
2. \(U\) is a \(256\times256\) unitary: it maps the orthogonal decomposition \(\bigoplus_jH_j\) isometrically onto \(\bigoplus_jH_{j+m}=\mathbb C^{256}\). Hence \(\|\phi\|_2^2=\|U\|_F^2/256=\operatorname{tr}(U^\dagger U)/256=1\): \(\phi\) is a **unit** vector.
3. \(\rho_A(\phi)=UU^\dagger/256=I/256\), so \(e_A(\phi)=0\): \(\phi\) is **flat on \(A|B\)** (equivalently \(e_{B}(\phi)=0\), the complementary cut).

(When \(X\) is invertible, \(U\) is the unique unitary polar factor \(X(X^\dagger X)^{-1/2}\); in general \(\phi\) need not be unique, and any choice of completions works below.)

## 3. The distance bound \(\|\psi-\phi\|_2\le e_A(\psi)\)

**Scalar inequality.** For \(\sigma\ge0\): \(|\sigma^2-1|=|\sigma-1|(\sigma+1)\ge|\sigma-1|\), since \(\sigma+1\ge1\). (Proved.)

By unitary invariance of the Frobenius norm,
\[
\|X_j-U_j\|_F=\|L_j(\Sigma_j-I)Q_j^\dagger\|_F=\|\Sigma_j-I\|_F,\qquad
\|X_jX_j^\dagger-I\|_F=\|L_j(\Sigma_j^2-I)L_j^\dagger\|_F=\|\Sigma_j^2-I\|_F .
\]
Therefore, using (1.2), the scalar inequality entrywise on the diagonal, and (1.1),
\[
\|X-U\|_F^2=\sum_j\sum_k(\sigma_{j,k}-1)^2\le\sum_j\sum_k(\sigma_{j,k}^2-1)^2=\|XX^\dagger-I\|_F^2 .
\]
With (0.1) and (0.2):
\[
\|\psi-\phi\|_2=\tfrac1{16}\|X-U\|_F\le\tfrac1{16}\|XX^\dagger-I\|_F=e_A(\psi). \tag{3.1}
\]
(Proved.)

## 4. Every cut error moves by at most \(32\,e_A(\psi)\)

Fix any 4-subset \(C\). Let \(M=M_C(\psi)\), \(N=M_C(\phi)\). By (F1), \(\|M\|_F=\|N\|_F=1\), so \(\|M\|_{\rm op},\|N\|_{\rm op}\le1\), and \(\|M-N\|_F=\|\psi-\phi\|_2\). Write
\[
MM^\dagger-NN^\dagger=M(M-N)^\dagger+(M-N)N^\dagger .
\]
By (F2),
\[
\|MM^\dagger-NN^\dagger\|_F\le\|M\|_{\rm op}\|M-N\|_F+\|M-N\|_F\|N\|_{\rm op}\le2\|\psi-\phi\|_2 .
\]
By the triangle inequality in Frobenius norm,
\[
e_C(\phi)=16\|NN^\dagger-\tfrac I{256}\|_F\le16\|MM^\dagger-\tfrac I{256}\|_F+16\|MM^\dagger-NN^\dagger\|_F\le e_C(\psi)+32\|\psi-\phi\|_2 ,
\]
and by (3.1)
\[
e_C(\phi)\le e_C(\psi)+32\,e_A(\psi)\qquad\text{for every }C. \tag{4.1}
\]
Since \(e_A(\psi)\le\max_{C'}e_{C'}(\psi)\) (the maximum is over all 35 cuts, which include \(A=0246\)), taking the maximum over \(C\) in (4.1) gives
\[
\max_Ce_C(\phi)\le33\max_Ce_C(\psi). \tag{4.2}
\]
Note that (4.1) for \(C=A\) is consistent with \(e_A(\phi)=0\). (Proved.) ∎

## 5. Corollary: transfer of a flat-slice margin

Suppose \(\delta>0\) satisfies \(\max_{C\in\mathcal C}e_C(\phi')\ge\delta\) for every unit flat \(\phi'\in V_\mu\) — by L2 these are exactly \(\phi'=F_A^{-1}(U'/16)\) with \(U'\in\mathcal U_\mu\). Given any unit \(\psi\in V_\mu\), take \(\phi\) from L4. Then
\[
\delta\le\max_{C\in\mathcal C}e_C(\phi)\le\max_{C}e_C(\phi)\le33\max_Ce_C(\psi),
\]
so \(\max_Ce_C(\psi)\ge\delta/33>0\) and \(\psi\) is not AME(8,4). By L2 (errors constant on \(\pi\)-orbits of cuts, and equal on complementary cuts), \(\max_C\) over all 35 cuts equals \(\max_{C\in\mathcal C\cup\{0246\}}\). (Proved, conditional only on the hypothesised margin \(\delta\), which is L3's quantitative form.)

Remarks.

* **Scope.** Nothing above depends on \(m\): L4 and the corollary hold verbatim in all eight eigenspaces \(V_{\zeta^m}\). Which eigenspaces are excluded is decided solely by where a flat-slice margin (L3) is established.
* **Non-sharpness.** The factor 33 is crude (worst-case operator norm 1 for both flattenings, and \(|\sigma-1|\le|\sigma^2-1|\) is lossy by \(\sigma+1\)); it is irrelevant to the qualitative no-go but makes L4 useless for the sharp target \(2\sqrt3-3\), as already noted in `plan.md`. A sharper variant, also proved by the above with \(\|\psi-\phi\|_2=\tfrac1{16}\big(\sum(\sigma-1)^2\big)^{1/2}\le \tfrac1{16}\big(\sum(\sigma^2-1)^2/(1+\sigma_{\min})^2\big)^{1/2}\), is \(e_C(\phi)\le e_C(\psi)+32\,e_A(\psi)/(1+\sigma_{\min}(X))\); not needed here.
* **No hidden use of L3.** L4 uses only linear algebra and §1; the existence of \(\phi\) does not presuppose that the flat slice has positive margin.

## 6. Numerical sanity check (numerical; not part of the proof)

`l4_sanity_claudeopus55_r1.py` (output `l4_sanity_claudeopus55_r1.out`, NumPy 2.5.5, fixed seed) builds \(T\) directly on \((\mathbb C^4)^{\otimes8}\) with the site convention above, verifies \(T=R\otimes R\) on a random tensor and \(\dim H_j=32\) via the spectral projectors \(\frac18\sum_k\zeta^{-jk}R^k\), and for \(\mu\in\{\zeta^6=-i,\ \zeta^2=i,\ 1,\ -1,\ \zeta\}\) tests generic sector vectors, vectors with three rank-deficient blocks (rank 22 of 32, exercising the completion), and near-flat vectors \(U+\varepsilon G\). In every case it confirms \(T\phi=\mu\phi\), \(\|\phi\|=1\), \(e_A(\phi)=0\), \(\|\psi-\phi\|\le e_A(\psi)\), and (4.1) on all 35 cuts (observed \(\max_C[e_C(\phi)-e_C(\psi)]/e_A(\psi)\le0.011\), far below 32). Replay from this directory:

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\l4_sanity_claudeopus55_r1.py | Tee-Object -FilePath .\l4_sanity_claudeopus55_r1.out
```
