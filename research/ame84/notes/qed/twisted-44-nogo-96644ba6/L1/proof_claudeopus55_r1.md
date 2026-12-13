# L1 — Cycle-order normal form, equal spectral blocks, equivalent characters

**Prover:** claudeopus55, round 1. **Verdict: L1 is true; proved by hand below.**
Every step is **proved**. An independent replay `l1_checks_claudeopus55_r1.py`
(output `l1_checks_claudeopus55_r1.out`) re-derives the finite identities by
**computer-assisted exact** integer signed-permutation arithmetic, and adds a
**numerical** (float64) sanity check that is not used in the proof.

## 0. Conventions

Basis words are \(x=(x_0,\dots,x_7)\in\{0,1,2,3\}^8\). As in the target and in
`notes/aletheia/36426e0b-0034-4477-afa5-8711502fdc9b/draft_1.md` §1 and its
`frame.py` (`sym`), \(P_\pi\) moves the digit at site \(j\) to site \(\pi(j)\), with
\(\pi=(0\,4\,2\,6)(1\,3\,7\,5)\); then \(D=\operatorname{diag}(1,1,-1,-1)\) acts on
sites 0 and 1. Writing \(d(a)=+1\) for \(a\in\{0,1\}\) and \(-1\) for \(a\in\{2,3\}\),

\[
T|x\rangle=d(y_0)\,d(y_1)\,|y\rangle,\qquad y_{\pi(j)}=x_j .
\]

(The replay confirms, numerically, \(\|T\psi_*+i\psi_*\|=0\) for the archived
`canonical_state.npy`, so this is the convention in which \(\psi_*\in V=V_{-i}\).)
Let \(\zeta=e^{2\pi i/8}\), \(V_\mu=\ker(T-\mu I)\), and for a unit \(\psi\) and a
4-set \(C\), \(e_C(\psi)=16\|\rho_C(\psi)-I/256\|_F\).

## 1. Cycle-order normal form \(T=R\otimes R\) (proved)

Let \(A=(0,4,2,6)\), \(B=(1,3,7,5)\) (ordered so that \(\pi\) sends position \(p\) to
\(p+1\bmod 4\) in each list), and let \(Q\) be the unitary reordering
\(Q|x\rangle=|x_0x_4x_2x_6\rangle_A\otimes|x_1x_3x_7x_5\rangle_B\). On
\((\mathbb C^4)^{\otimes4}\) define the real signed permutation matrix

\[
R|a_0a_1a_2a_3\rangle=d(a_3)\,|a_3a_0a_1a_2\rangle ,
\]

i.e. \(R=D_{(0)}P_{\rm shift}\): cyclically shift positions \(p\mapsto p+1\), then apply
\(D\) at position 0 (positions within the half, not sites).

**Claim.** \(QTQ^{-1}=R\otimes R\).

*Proof.* \(y_{\pi(j)}=x_j\) gives \(y_0=x_6,\ y_4=x_0,\ y_2=x_4,\ y_6=x_2\) and
\(y_1=x_5,\ y_3=x_1,\ y_7=x_3,\ y_5=x_7\). With \(a=(x_0,x_4,x_2,x_6)\),
\(b=(x_1,x_3,x_7,x_5)\), the reordered image is
\((y_0,y_4,y_2,y_6)=(a_3,a_0,a_1,a_2)\), \((y_1,y_3,y_7,y_5)=(b_3,b_0,b_1,b_2)\), and the
sign is \(d(y_0)d(y_1)=d(a_3)d(b_3)\). This is \((R\otimes R)|a\rangle|b\rangle\). ∎
(Exact replay: identity checked on all 65,536 basis words.)

From now on we identify \(\psi\) with \(Q\psi=\sum_{a,b}X_{ab}\,|a\rangle|b\rangle/16\),
i.e. \(X=16F_A(\psi)\), the cycle-cut (\(0246|1357\)) flattening with rows indexed by
\(A\) and columns by \(B\), both in cycle order. For unit \(\psi\), \(\|X\|_F=16\),
\(\rho_{0246}=F_AF_A^\dagger=XX^\dagger/256\) (up to the reordering of \(A\)'s sites, a
unitary conjugation), and \(e_{0246}(\psi)=\|XX^\dagger-I\|_F/16\).

## 2. Powers and traces of \(R\); \(\dim H_j=32\) (proved)

Iterating the definition, step \(t\) (\(t=0,1,\dots\)) multiplies by \(d\) of the digit then
in position 3, which is \(a_{(3-t)\bmod 4}\), so

\[
R^k|a\rangle=\Big(\prod_{t=0}^{k-1}d(a_{(3-t)\bmod4})\Big)\,|\,\mathrm{shift}^k a\rangle .
\tag{2.1}
\]

* \(k=4\): the shift returns \(a\) and each position is used once:
  \(R^4=D^{\otimes4}\). Hence \(R^8=(D^{\otimes 4})^2=I\).
* \(k\) odd (\(1,3,5,7\)): \(\mathrm{shift}^k a=a\) iff \(a=(c,c,c,c)\); the sign is
  \(d(c)^k=d(c)\). So \(\operatorname{tr}R^k=\sum_c d(c)=\operatorname{tr}D=0\).
* \(k=2,6\): \(\mathrm{shift}^ka=a\) iff \(a=(c,e,c,e)\); the sign is \(d(c)d(e)\) for
  \(k=2\) and \(d(c)^3d(e)^3=d(c)d(e)\) for \(k=6\). So
  \(\operatorname{tr}R^k=(\operatorname{tr}D)^2=0\).
* \(k=4\): \(\operatorname{tr}R^4=(\operatorname{tr}D)^4=0\). \(k=0\): \(\operatorname{tr}I=256\).

(Equivalently, as in the plan's hint: in every case the trace factorizes over the
cycles of \(\mathrm{shift}^k\), the digit is constant on each such cycle, and the
cycle contributes \(\operatorname{tr}D^{\,\text{odd}}=0\).)

Because \(R^8=I\), the minimal polynomial of \(R\) divides \(x^8-1\), which has
simple roots; so \(R\) is diagonalizable, \(\mathbb C^{256}=\bigoplus_{j\in\mathbb Z/8}H_j\)
with \(H_j=\ker(R-\zeta^jI)\), and \(\Pi_j=\frac18\sum_{k=0}^7\zeta^{-jk}R^k\) is the
projection onto \(H_j\) along the other \(H_{j'}\). (Since \(R\) is real orthogonal,
hence unitary, the \(H_j\) are mutually orthogonal and \(\Pi_j\) is orthogonal.) Thus

\[
\dim H_j=\operatorname{tr}\Pi_j=\tfrac18\sum_{k=0}^{7}\zeta^{-jk}\operatorname{tr}R^k
=\tfrac{256}{8}=32\qquad(j=0,\dots,7). \tag{2.2}
\]
∎ (Exact replay: \(R^4=D^{\otimes4}\), \(R^8=I\), \(\operatorname{tr}R^k=[256,0,\dots,0]\).)

Consequences for \(T\): \(T^4=R^4\otimes R^4=D^{\otimes8}\) (not \(I\)), \(T^8=I\),
\(\operatorname{tr}T^k=(\operatorname{tr}R^k)^2=0\) for \(1\le k\le7\), so every eighth root
\(\mu\) has \(\dim V_\mu=65536/8=8192\), and \(T\) has no other eigenvalues. This is
re-derived block-wise in §3.

## 3. Block rule for the cycle-cut flattening (proved)

**Claim.** Let \(\mu=\zeta^m\). Then \(T\psi=\mu\psi\) iff \(XH_j\subseteq H_{j+m}\) for every
\(j\in\mathbb Z/8\) (\(X\) viewed as a map from the \(B\)-space to the \(A\)-space, both
identified with \((\mathbb C^4)^{\otimes4}\) on which \(R\) acts). Moreover
\(\dim V_\mu=8192\).

*Proof.* For \(Q\psi=\operatorname{vec}(X)/16:=\sum X_{ab}|a\rangle|b\rangle/16\) we have
\((M\otimes N)\operatorname{vec}(X)=\operatorname{vec}(MXN^{\mathsf T})\), since
\((M\otimes N)\sum_{a,b}X_{ab}|a\rangle|b\rangle=\sum_{a',b'}\big(\sum_{a,b}M_{a'a}X_{ab}N_{b'b}\big)|a'\rangle|b'\rangle\). So by §1,
\(T\psi=\mu\psi\iff RXR^{\mathsf T}=\mu X\). As \(R\) is real orthogonal,
\(R^{\mathsf T}=R^{-1}\), and this is equivalent to

\[
RX=\mu XR. \tag{3.1}
\]

(⇒) If \(v\in H_j\) then \(R(Xv)=\mu XRv=\zeta^{m+j}Xv\), so \(Xv\in H_{j+m}\).
(⇐) If \(XH_j\subseteq H_{j+m}\) for all \(j\), then for \(v\in H_j\),
\(RXv=\zeta^{j+m}Xv=\mu X(\zeta^jv)=\mu XRv\); since the \(H_j\) span
\(\mathbb C^{256}\), (3.1) holds.

Dimension: restriction \(X\mapsto(X|_{H_j})_{j}\) is a linear isomorphism
\(\operatorname{End}(\mathbb C^{256})\to\bigoplus_j\operatorname{Hom}(H_j,\mathbb C^{256})\)
(because \(\mathbb C^{256}=\bigoplus_jH_j\)), under which \(V_\mu\) corresponds to
\(\bigoplus_j\operatorname{Hom}(H_j,H_{j+m})\), of dimension \(8\cdot32\cdot32=8192\) by
(2.2). ∎

Remark (proved): transposing (3.1)'s equivalent form \(RXR^{\mathsf T}=\mu X\) gives
\(RX^{\mathsf T}R^{\mathsf T}=\mu X^{\mathsf T}\), so \(X^{\mathsf T}\) (the \(B|A\)
flattening) obeys the same rule \(X^{\mathsf T}H_j\subseteq H_{j+m}\). In particular, for
\(\psi\in V_\mu\) the blocks \(X_j:=X|_{H_j}:H_j\to H_{j+m}\) are eight independent
\(32\times32\) blocks, as used in L2 and L4.

(Numerical sanity check in the replay: for random \(\psi\in V_{\zeta^m}\), every
\(m\), \(\max_j\|RXh-\zeta^{j+m}Xh\|\lesssim10^{-14}\) over orthonormal bases of \(H_j\).)

## 4. Cut-error-preserving equivalences between characters (proved)

Both maps below send each \(V_\mu\) bijectively onto another \(V_{\mu'}\), preserve
the norm, and preserve **each individual** \(e_C\), for all 35 cuts \(C\) (indeed all
subsets \(C\)), as well as flatness on the cycle cut.

**(a) Digit swap on one cycle: \(\mu\mapsto-\mu\).** Let \(S\) be the single-site
permutation matrix \(|0\rangle\leftrightarrow|2\rangle,\ |1\rangle\leftrightarrow|3\rangle\);
then \(S=S^{-1}\) and \(SDS=-D\). Put \(W=\bigotimes_{k=0}^7W_k\), \(W_k=S\) for
\(k\in B=\{1,3,5,7\}\) and \(W_k=I\) for \(k\in A\).
\(P_\pi\big(\bigotimes_kU_k\big)P_\pi^{-1}=\bigotimes_kU_{\pi^{-1}(k)}\) (the operator that
was on site \(j\) moves to \(\pi(j)\)); as \(\pi(B)=B\) and \(\pi(A)=A\), this returns \(W\),
so \(WP_\pi=P_\pi W\). Also \(W D_0D_1W^{-1}=D_0\,(SDS)_1=-D_0D_1\) since site
\(0\in A\), \(1\in B\). Hence

\[
WTW^{-1}=-T,\qquad\text{so}\qquad W V_\mu=V_{-\mu}.
\]

\(W\) is a product of single-site unitaries, so for any \(C\),
\(\rho_C(W\psi)=W_C\,\rho_C(\psi)\,W_C^\dagger\) with \(W_C=\bigotimes_{k\in C}W_k\) unitary,
and \(\|W_C(\rho_C-I/256)W_C^\dagger\|_F=\|\rho_C-I/256\|_F\). Thus
\(e_C(W\psi)=e_C(\psi)\). (In cycle order this is \(I\otimes S^{\otimes4}\), and
\(S^{\otimes 4}RS^{\otimes4}=-R\), so it maps \(H_j\to H_{j+4}\) on the \(B\) side; the
\(A|B\) flattening becomes \(XS^{\otimes4}\), still unitary when \(X\) is.)
Applying \(S\) on \(A\) instead works equally (exact replay checks both).

**(b) Complex conjugation: \(\mu\mapsto\bar\mu\).** Let \(K\psi=\bar\psi\) (entrywise in
the computational basis). \(T\) has entries in \(\{0,\pm1\}\), so
\(T\bar\psi=\overline{T\psi}=\bar\mu\bar\psi\) for \(\psi\in V_\mu\): \(KV_\mu=V_{\bar\mu}\)
(bijective, \(K^2=1\); a norm-preserving real-linear bijection, conjugate-linear over
\(\mathbb C\)). The partial trace commutes with entrywise conjugation, so
\(\rho_C(\bar\psi)=\overline{\rho_C(\psi)}\), and
\(\|\overline{\rho_C-I/256}\|_F=\|\rho_C-I/256\|_F\); so \(e_C(\bar\psi)=e_C(\psi)\).

**(c) Classes.** The group generated by \(\mu\mapsto-\mu\) and \(\mu\mapsto\bar\mu\)
(realized by \(W\), \(K\), \(WK=KW\) since \(W\) is real) acts on the eighth roots with orbits

\[
\{1,-1\},\qquad\{i,-i\}\ (\bar i=-i),\qquad
\{\zeta,\ \zeta^7=\bar\zeta,\ \zeta^5=-\zeta,\ \zeta^3=-\bar\zeta\}.
\]

Explicitly, for \(\psi\in V_\mu\): \(W\psi\in V_{-\mu}\), \(\bar\psi\in V_{\bar\mu}\),
\(W\bar\psi\in V_{-\bar\mu}\) (since \(TW\bar\psi=-WT\bar\psi=-\bar\mu W\bar\psi\)).
Hence for \(\mu,\mu'\) in the same class there is a bijective isometry
\(\Phi:V_\mu\to V_{\mu'}\) of the unit spheres with \(e_C(\Phi\psi)=e_C(\psi)\) for every
cut \(C\). In particular \(\min_{\|\psi\|=1,\ \psi\in V_\mu}\max_Ce_C(\psi)\) (and every other
function of the cut-error vector, cut by cut) is constant on each class, and an AME
vector exists in one member of a class iff in all members. ∎

(Exact replay: \(WT=-TW\) on all basis words for \(S\) on \(B\) and on \(A\).
Numerical: \(\max_C|e_C(W\psi)-e_C(\psi)|\le7\times10^{-16}\) and
\(|e_C(\bar\psi)-e_C(\psi)|=0\) on random vectors of all eight \(V_\mu\);
\(W\psi_*\in V_{+i}\) with the same 35 errors \(2\sqrt3-3\approx0.4641016\).)

## 5. Scope

Proved: \(T=R\otimes R\) in cycle order; \(R^4=D^{\otimes4}\), \(R^8=I\);
\(\dim H_j=32\) for all \(j\); \(\psi\in V_{\zeta^m}\iff XH_j\subseteq H_{j+m}\ \forall j\);
\(\dim V_\mu=8192\) for each eighth root \(\mu\); cut errors (cut by cut) are preserved
within \(\{1,-1\}\), \(\{i,-i\}\), \(\{\zeta,\zeta^3,\zeta^5,\zeta^7\}\). Hence a no-go for
\(V=V_{-i}\) covers exactly \(V_{\pm i}\); \(V_{\pm1}\) and \(V_{\zeta^{\rm odd}}\) need
separate arguments. **Not claimed:** any equivalence between the three classes
(the maps used change \(\mu\) only by sign and conjugation; e.g. \(\mu\mapsto\zeta\mu\) would
need an operator \(G\) with \(GTG^{-1}=\zeta T\), and no local one is asserted here).

## Replay

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
cd research\ame84\notes\qed\twisted-44-nogo-96644ba6\L1
& $py -B .\l1_checks_claudeopus55_r1.py | Tee-Object -FilePath .\l1_checks_claudeopus55_r1.out
```

Literature: none needed; only standard linear algebra (an operator with
\(R^8=I\) is diagonalizable because \(x^8-1\) has simple roots), proved inline.
