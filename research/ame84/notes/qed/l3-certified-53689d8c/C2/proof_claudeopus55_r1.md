# C2 — Lossless finite-symmetry restriction of the C1 lift (prover round 1)

**Status: C2 is PROVED** (mathematical proof; the only computer input is the exact, integer-arithmetic replay `verify_C2.py` → `verify_C2.out` in this folder, used to pin down index conventions and to compute the finite orbit action on the 13 cut orbits). No counterexample arises: C2 is a reformulation lemma, and it excludes nothing by itself. Nothing here bears on C3; in particular **no AME(8,4) state and no infeasibility certificate is claimed.**

Labels used below: **[proved]** = complete argument in this file or in a cited reviewed source; **[exact]** = computer-assisted, integer/Gaussian-integer arithmetic, recorded in `verify_C2.out`; **[numerical]** = floating-point sanity check, not used logically.

---

## 0. Setting and what is assumed

Conventions are those of `../plan.md` (C1) and of the Cayley draft `../../../aletheia/d92ee5fb-323e-4e01-afa9-c546b27d9322/draft_1.md` §§1–4 with its `review_1.md`:

* $n=256$. Half orders $A=(0,4,2,6)$ (rows) and $B=(1,3,7,5)$ (columns). A half-word $w\in\{0,\dots,255\}$ has four base-4 digits; digit $j$ (bits $2j,2j+1$; bit $2j+1$ is the high bit) is half position $j$, i.e. physical site $A[j]$ for a row word and $B[j]$ for a column word. We work in the basis obtained by a Hadamard on every high bit (a fixed, real, on-site orthogonal change of basis).
* In this basis $R$ is the permutation matrix of $r(w)=\big((w\ll2)\bmod256\;|\;w\gg6\big)\oplus2$: the digit at position $j$ moves to $j+1$ (cyclically), then the high bit at destination $0$ is flipped. $R$ is real orthogonal.
* $\psi=\operatorname{vec}(U)/16$, $\psi_{ab}=U_{ab}/16$. Then $(X\otimes Y)\psi\leftrightarrow XUY^{\mathsf T}$, $T=R\otimes R\leftrightarrow RUR^{\mathsf T}=RUR^{-1}$; the sector condition is $RUR^{-1}=-iU$.
* $U_0$ is the Gaussian monomial reference of `cayley.py` (§2 of the draft), $RU_0R^{-1}=-iU_0$ [exact, re-checked in `verify_C2.out` line 1].
* $\mathcal K$ = the compact group of repeated on-site unitaries $K^{\otimes4}$ with $[K,X_{\rm high}]=0$, acting on the left $U\mapsto kU$ and on the right $U\mapsto Uk$ (draft §2).

For a set $I$ of whole mixed cut orbits (L2 orbits under $\langle\pi,\text{complement}\rangle$, $\pi=$ simultaneous rotation of $A$ and $B$) with $0127\in I$, put
$$
X_I=\{U\in U(256):\ RUR^{-1}=-iU,\ \rho_C(\operatorname{vec}U/16)=I/256\ \text{for every cut }C\text{ in every orbit of }I\}.
$$
($\rho_C$ is the reduced state on the four sites of $C$; the cycle cut $0246=A$ is flat automatically by unitarity.)

**Assumed from C1 [proved / exact, `../plan.md`].** Let $W_I$ be the mixed tests of $I$ (or their signed-orbit representatives). (i) For unitary sector $U$: $q_w(U_0^\dagger U)=0\ \forall w\in W_I$ iff $U\in X_I$. (ii) For real Hermitian $H$ with $[H,R]=0$, $V(I-iH)=I+iH$ has the unique solution $V=(I+iH)(I-iH)^{-1}$, which is unitary and commutes with $R$. (iii) The fifteen gauge equations are $\operatorname{tr}(HK)=0$ for $K\in\{I\}\cup\{\textstyle\sum_jP_j\}\cup\{U_0^\dagger(\sum_jP_j)U_0\}$, $P$ ranging over the seven nonidentity Hermitian Paulis of a site commuting with $X_{\rm high}$ (draft §2, `cayley.py:gauge`, review item 2). (iv) **Upper shell bound** (draft §2 "Uniform compactness", review item 2): if $V$ is unitary, $I+V$ invertible with Cayley inverse $H$, and $|\det(I+e^{it}V)|\le|\det(I+V)|$ for all real $t$, then $\operatorname{tr}H^2\le n(n-1)=65280$. (v) **Lower shell bound** (draft §4, review item 4): if $U_0V$ is flat on $0127$ and $V$ has a finite Cayley inverse $H$, then $\operatorname{tr}H^2\ge3840/17$.

Let $\Sigma_I$ be the set of real points $(H,V)$ — $H$ in the 8,177-dimensional gauge space, $V$ with its 16,384 real centralizer coordinates — satisfying
$$
V(I-iH)=I+iH,\quad q_w(V)=0\ (w\in W_I),\quad 3840/17\le\operatorname{tr}H^2\le65280 .
$$
C1 asserts: $X_I\neq\varnothing\iff\Sigma_I\neq\varnothing$.

## 1. Statement

Define real-linear maps on $256\times256$ complex matrices
$$
S(U)=RU,\qquad F(U)=J\,\overline U\,J^{\mathsf T},
$$
where $J$ is the permutation matrix reversing the four positions of a half-word ($j\mapsto3-j$), and the bar is entrywise conjugation. Let $G=\langle S,F\rangle$. For $g\in G$ put
$$
\Phi(U)=|\det(I+U_0^\dagger U)|,\qquad b_g(V)=\Phi(U_0V)^2-\Phi\big(g(U_0V)\big)^2 .
$$

> **Lemma C2.** (a) $G$ is a dihedral group of order exactly 16, $S^8=F^2=(FS)^2=\mathrm{id}$, and every $g\in G$ maps the sector $\{U\in U(256):RUR^{-1}=-iU\}$ onto itself.
> (b) Each $g\in G$ permutes the 13 cut orbits by a permutation $\bar g$ (the action of $S$ is that of the site map $\mathrm{SHIFT}=$ rotation of $A$ only, of $F$ that of $\mathrm{REFLECT}=$ reversal of both halves), and $U\in X_I\Rightarrow g(U)\in X_{\bar g(I)}$. Let $G_I=\{g\in G:\bar g(I)=I\}$. Then $G_{\rm all}=G$ for the full set of 12 mixed orbits, and $G_{I_0}=G_{I_1}=\langle S^2,F\rangle$ (order 8); every odd power $S^{2m+1}$ and $S^{2m+1}F$ exchanges $I_0$ and $I_1$.
> (c) **(Losslessness.)** With $\Sigma_I^{G}=\Sigma_I\cap\{b_g(V)\ge0\ \forall g\in G_I\}$,
> $$X_I\neq\varnothing\iff\Sigma_I\neq\varnothing\iff\Sigma_I^{G}\neq\varnothing .$$
> In fact, every maximiser of $\Phi$ on $X_I$ yields a point of $\Sigma^G_I$.
> (d) Each $b_g$ is a polynomial with **integer** coefficients, of degree $\le512$, in the 16,384 real coordinates of $V$. On $\Sigma_I$ it has the equivalent $H$-only form
> $$
> b_g\ge0\iff\big|\det\big((I-iH)+L_g(I+iH)\big)\big|^2\le2^{512}\ (g=S^k),\qquad
> \big|\det\big(J(I+i\overline H)+L_g(I-i\overline H)\big)\big|^2\le2^{512}\ (g=S^kF),
> $$
> with the Gaussian monomial matrices $L_{S^k}=U_0^\dagger R^kU_0$, $L_{S^kF}=U_0^\dagger R^kJ\overline{U_0}$.

## 2. Proof of (a): the group and the sector  [proved; exact convention check]

**Matrix identities.** $R$ and $J$ are real permutation matrices, so $R^{\mathsf T}=R^{-1}$, $J^{\mathsf T}=J^{-1}$, and $J^2=I$ since reversal is an involution; hence $J=J^{\mathsf T}$. $R^4$ moves every digit by four positions (back to itself) and flips the high bit once at each position, so $R^4=X_{\rm high}^{\otimes4}$ and $R^8=I$. For $JRJ^{-1}$: write $R=X^{(0)}_{\rm high}P$ where $P$ moves digit $j$ to $j+1$. Conjugation by $J$ relabels positions $j\mapsto3-j$, so $JPJ^{-1}$ moves $3-j\mapsto2-j$, i.e. $JPJ^{-1}=P^{-1}$, and $JX^{(0)}_{\rm high}J^{-1}=X^{(3)}_{\rm high}$. Hence $JRJ^{-1}=X^{(3)}_{\rm high}P^{-1}$. On the other hand $R^{-1}=P^{-1}X^{(0)}_{\rm high}=X^{(P^{-1}(0))}_{\rm high}P^{-1}=X^{(3)}_{\rm high}P^{-1}$. So
$$
JRJ^{-1}=R^{-1}.\tag{2.1}
$$
[exact] `verify_C2.out` line 1 checks $R^8=I$, $R^4=X_{\rm high}^{\otimes4}$, $J^2=I$, $JRJ=R^{-1}$ and $RU_0R^{-1}=-iU_0$ in monomial (permutation, phase mod 4) arithmetic.

**Relations.** $S^8(U)=R^8U=U$. $F^2(U)=J\,\overline{J\overline UJ}\,J=J^2UJ^2=U$ ($J$ real). $F(S(F(U)))=J\,\overline{RJ\overline UJ}\,J=JRJ\,U=R^{-1}U=S^{-1}(U)$ by (2.1), i.e. $(FS)^2=\mathrm{id}$. Thus $s\mapsto S$, $f\mapsto F$ defines a surjective homomorphism $\rho$ from the abstract dihedral group $\Gamma=\langle s,f\mid s^8,f^2,(fs)^2\rangle$ (order 16) onto $G$. [exact] The 16 words $S^kF^e$ ($0\le k<8$, $e\in\{0,1\}$) send $U_0$ to 16 *distinct* matrices (`verify_C2.out` line 2), so $\rho$ is injective and $|G|=16$. The relations are also replayed on two random Gaussian-integer matrices.

**Unitarity and character.** $S(U)$ and $F(U)$ are unitary when $U$ is. If $RUR^{-1}=-iU$ then $R\,S(U)\,R^{-1}=R(RUR^{-1})=-iS(U)$. For $F$: from (2.1), $RJ=JR^{-1}$ and $JR^{-1}=RJ$, so
$$
R\,F(U)\,R^{-1}=RJ\overline UJR^{-1}=JR^{-1}\overline URJ=J\,\overline{R^{-1}UR}\,J .
$$
From $RUR^{-1}=-iU$ we get $R^{-1}UR=iU$, whose conjugate is $-i\overline U$; hence $RF(U)R^{-1}=-iF(U)$. (Reversal inverts the twisted cycle and so the character, $-i\mapsto i$; conjugation restores $-i$.) Since $G$ is a group of bijections preserving the sector, each $g$ maps the sector **onto** itself. [exact] All 16 images of $U_0$ are unitary with character $-i$ (line 2).

**Remark (the $B$-shift adds nothing).** The independent shift on $B$ is $U\mapsto UR^{\mathsf T}=UR^{-1}=R^{-1}(RUR^{-1})=-i\,S^{-1}(U)$ on the sector, a global phase times $S^{-1}$; $\Phi$ and all constraints are phase-invariant. [exact] checked on $U_0$ (line "B-shift"), and its orbit action equals $\bar s^{-1}$ (section 4 of the script).

## 3. Proof of (b): action on cuts  [proved; exact convention check]

For a state $\varphi$ on the eight sites write $\mathrm{Flat}(\varphi)$ for the set of balanced cuts $C$ with $\rho_C(\varphi)=I/256$. Three elementary facts:

1. *Local unitaries.* If $L=\bigotimes_xL_x$, then $\rho_C(L\varphi)=L_C\rho_C(\varphi)L_C^\dagger$; so $\mathrm{Flat}(L\varphi)=\mathrm{Flat}(\varphi)$.
2. *Site permutations.* If $P_\sigma$ moves the tensor factor at site $x$ to site $\sigma(x)$, then $\rho_{\sigma(C)}(P_\sigma\varphi)$ is $\rho_C(\varphi)$ with its tensor factors relabelled, hence equal to $I/256$ iff $\rho_C(\varphi)$ is; so $\mathrm{Flat}(P_\sigma\varphi)=\sigma(\mathrm{Flat}(\varphi))$.
3. *Conjugation.* $\rho_C(\overline\varphi)=\overline{\rho_C(\varphi)}$, so $\mathrm{Flat}(\overline\varphi)=\mathrm{Flat}(\varphi)$.

In state language $S$ is $R\otimes I$, and $R=X^{(0)}_{\rm high}P$ with $P$ moving position $j$ of the $A$ half to position $j+1$, i.e. physical site $A[j]\mapsto A[j+1]$; that is $\mathrm{SHIFT}=(0\,4\,2\,6)$ on sites, identity on $B$. $F$ is $(J\otimes J)\circ\overline{\phantom{x}}$ with $J\otimes J=P_{\rm REFLECT}$, $\mathrm{REFLECT}:A[j]\mapsto A[3-j],\ B[j]\mapsto B[3-j]$. The Hadamard change of basis is $h^{\otimes8}$ with $h$ real and identical on all sites, so it commutes with site permutations and with conjugation and does not affect flatness. By 1–3,
$$
\mathrm{Flat}(S\psi)=\mathrm{SHIFT}(\mathrm{Flat}\,\psi),\qquad \mathrm{Flat}(F\psi)=\mathrm{REFLECT}(\mathrm{Flat}\,\psi).\tag{3.1}
$$
The site maps satisfy $\mathrm{SHIFT}^8=\mathrm{REFLECT}^2=(\mathrm{REFLECT}\circ\mathrm{SHIFT})^2=\mathrm{id}$, so $s\mapsto\mathrm{SHIFT}$, $f\mapsto\mathrm{REFLECT}$ is a homomorphism $\sigma:\Gamma\to\mathrm{Sym}(8)$, and by induction on word length $\mathrm{Flat}(\rho(\gamma)\psi)=\sigma(\gamma)(\mathrm{Flat}\,\psi)$ for all $\gamma\in\Gamma$.

*Orbits are permuted.* $\mathrm{SHIFT}$ commutes with $\pi$ and $\mathrm{REFLECT}\,\pi\,\mathrm{REFLECT}=\pi^{-1}$, and every site permutation commutes with complementation; so each $\sigma(\gamma)$ normalises $\langle\pi,\text{complement}\rangle$ and maps cut orbits to cut orbits. This defines $\bar g$ for $g=\rho(\gamma)$ ($\rho$ is an isomorphism). If $U\in X_I$, then $\mathrm{Flat}(g\psi)\supseteq\sigma(\gamma)(\bigcup I)=\bigcup\bar g(I)$, and $g(U)$ is a unitary sector matrix by (a); hence $g(U)\in X_{\bar g(I)}$. For $g\in G_I$ this gives $g(X_I)\subseteq X_I$, and as $G_I$ is a subgroup, $g(X_I)=X_I$.

[exact] *Convention replay.* The abstract argument depends on the row/column ↔ site and digit ↔ position conventions. `verify_C2.py` §3 reshapes $X$ into $(4,)^8$ with an independently written site↦axis table and computes exact integer purity numerators $P_X(C)=\|M_CM_C^\dagger\|_F^2$ for all 70 cuts (complex128 products of Gaussian integers of size $\le512$, asserted integral, hence exact). For $U_0$, three random monomial and two random dense Gaussian matrices it confirms $P_{SX}(\mathrm{SHIFT}\,C)=P_X(C)$ and $P_{FX}(\mathrm{REFLECT}\,C)=P_X(C)$ on all 70 cuts, while replacing $\mathrm{SHIFT}$ by $\mathrm{SHIFT}^{-1}$ is refuted by all six test matrices (so the direction is determined, though only the stabilisers matter below). It also recovers that $U_0$ is a product across exactly the cut $0127$ (and its complement) among cuts containing site 0, consistent with the draft.

*The orbit action* [exact, `verify_C2.out` §4]. With
$\bar s$: $0124\to0236\to0126\to0135\to0124$, $0127\leftrightarrow0235$, $0134\to0145\to0367\to0136\to0134$, fixing $0123,0147,0246$;
$\bar f$: $0124\leftrightarrow0126$, $0136\leftrightarrow0145$, fixing the rest.
The induced permutation group has order 8 (kernel $\langle S^4\rangle$: $\mathrm{SHIFT}^4=\mathrm{id}$). Among the 16 words, exactly the 8 with $k$ even stabilise $I_0$, and the same 8 stabilise $I_1$; all 16 stabilise the full mixed set; every odd $k$ exchanges $I_0,I_1$. This independently reproduces `../verify_cut_symmetries.out`. Hence $G_{I_0}=G_{I_1}=\langle S^2,F\rangle$ and $G_{\rm all}=G$. **Caution:** for $I=I_0$ one may *not* impose $b_S\ge0$, since $S(X_{I_0})=X_{I_1}$.

## 4. Proof of (c): losslessness  [proved]

*Trivial direction.* $\Sigma_I^G\subseteq\Sigma_I$, and $\Sigma_I\neq\varnothing\Rightarrow X_I\neq\varnothing$ by C1 (ii),(i): $U=U_0V$ is unitary, $RUR^{-1}=(RU_0R^{-1})(RVR^{-1})=-iU$, and $q_w=0$ on $W_I$.

*Main direction.* Assume $X_I\neq\varnothing$.

**Step 1 (compact invariant set).** $X_I$ is closed in the compact group $U(256)$ (defined by the polynomial equations $RUR^{-1}=-iU$ and $\rho_C(\operatorname{vec}U/16)=I/256$, whose entries are quadratic in $U,\overline U$), hence compact and nonempty. It is invariant under:
(i) global phases $U\mapsto e^{i\theta}U$ (the character equation is linear; $\rho_C$ is phase-invariant);
(ii) $U\mapsto kU$, $U\mapsto Uk$ for $k\in\mathcal K$: $k=K^{\otimes4}$ commutes with $P$ (identical on each position) and with $X^{(0)}_{\rm high}$ (as $[K,X_{\rm high}]=0$), so $[k,R]=0$ and both actions preserve $RUR^{-1}=-iU$; in state language they are $k\otimes I$ and $I\otimes k^{\mathsf T}$, products of on-site unitaries, so they preserve every cut's flatness by fact 1;
(iii) every $g\in G_I$, by §3.

**Step 2 (maximiser).** $\Phi$ is continuous, so it attains its maximum on $X_I$ at some $U_*$. Let $V_*=U_0^\dagger U_*$. The maximum is positive: $z\mapsto\det(I+zV_*)$ is a polynomial with constant term 1, hence has finitely many zeros, so $\Phi(e^{i\theta}U_*)>0$ for some $\theta$, and $e^{i\theta}U_*\in X_I$. Thus $I+V_*$ is invertible; set $H_*=i(I-V_*)(I+V_*)^{-1}$. Since $V_*$ is unitary, $H_*$ is Hermitian (its eigenvalues are $\tan(\vartheta/2)$ for eigenphases $\vartheta\neq\pi$ of $V_*$), $V_*(I-iH_*)=I+iH_*$, and $V_*$, hence $H_*$, commutes with $R$: $RV_*R^{-1}=(RU_0^\dagger R^{-1})(RU_*R^{-1})=(iU_0^\dagger)(-iU_*)=V_*$.

**Step 3 (gauge).** $\log\Phi$ is smooth near $U_*$. For Hermitian $K$ commuting with $R$, $t\mapsto U_*e^{itK}$ stays in $X_I$ when $e^{itK}\in\mathcal K$ or $K=I$, and $V(t)=V_*e^{itK}$. Using $\frac{d}{dt}\log|\det A(t)|=\operatorname{Re}\operatorname{tr}(A^{-1}A')$ and $(I+V_*)^{-1}V_*=(I+iH_*)/2$ (because $I+V_*=2(I-iH_*)^{-1}$),
$$
0=\tfrac{d}{dt}\log\Phi\big|_{0}=\operatorname{Re}\operatorname{tr}\big(\tfrac{I+iH_*}2\,iK\big)=-\tfrac12\operatorname{tr}(H_*K),
$$
since $\operatorname{tr}K,\operatorname{tr}(H_*K)\in\mathbb R$. The left action $e^{itK}U_*$ gives $V(t)=e^{itK'}V_*$ with $K'=U_0^\dagger KU_0$ (which commutes with $R$ because $RU_0^\dagger R^{-1}=iU_0^\dagger$), and by cyclicity the same computation yields $\operatorname{tr}(H_*K')=0$. With $K=I$ and the seven collective generators $\sum_jP_j$ these are exactly the 15 gauge equations of C1 (iii). So $H_*$ lies in the 8,177-dimensional gauge space.

**Step 4 (shell).** By invariance (i), $|\det(I+e^{it}V_*)|=\Phi(e^{it}U_*)\le\Phi(U_*)=|\det(I+V_*)|$ for all $t$, so C1 (iv) gives $\operatorname{tr}H_*^2\le65280$. As $0127\in I$, $U_*$ is flat on $0127$ and C1 (v) gives $\operatorname{tr}H_*^2\ge3840/17$.

**Step 5 (tests).** $U_*\in X_I$, so $q_w(V_*)=0$ for $w\in W_I$ by C1 (i). Hence $(H_*,V_*)\in\Sigma_I$.

**Step 6 (comparisons).** For $g\in G_I$, $g(U_*)\in X_I$ by Step 1 (iii), so by maximality
$$
b_g(V_*)=\Phi(U_*)^2-\Phi(g(U_*))^2\ge0 .
$$
All $b_g$ with $g\in G_I$ hold *simultaneously* with the gauge and the shell because they are all consequences of the single global maximality of $U_*$ on $X_I$, which contains the phase circle, the $\mathcal K\times\mathcal K$ orbit and the $G_I$ orbit of $U_*$. Therefore $(H_*,V_*)\in\Sigma^G_I$. $\square$

*Remarks on scope.* (1) This selects an orbit **representative**; it does not restrict to $G_I$-fixed points, and $S,F$ are **not** claimed to act linearly on the 8,177 gauge coordinates (the gauge hyperplane depends on $U_0$, and $g(U_0)\neq U_0$ for $g\neq1$ by §2). (2) $S^4$ is left multiplication by $X_{\rm high}^{\otimes4}\in\mathcal K$; $b_{S^4}\ge0$ is a finite (not first-order) consequence of $\mathcal K$-maximality and is not implied by the linear gauge. (3) Any further constraint obtained from the same maximality (e.g. $\Phi(U_*)\ge\Phi(g k_1U_*k_2)$ for $k_i\in\mathcal K$) would also be lossless; C2 only claims the 16 (resp. 8) comparisons. (4) If $0127\notin I$ only the lower shell bound is lost; everything else in the proof is unchanged.

## 5. Proof of (d): polynomial form  [proved; exact + numerical checks]

Write $g=S^kF^e$. Then $g(U_0V)=R^kU_0V$ ($e=0$) or $R^kJ\overline{U_0}\,\overline V J$ ($e=1$), so
$$
U_0^\dagger g(U_0V)=L_g\,V^{(e)}J^e,\qquad V^{(0)}=V,\ V^{(1)}=\overline V,
$$
with $L_g$ as in the statement — a product of Gaussian monomial matrices, hence a Gaussian monomial. Each entry of $V$ is one complex coordinate $v_{abd}=x+iy$. So every entry of $I+V$ and of $I+L_gV^{(e)}J^e$ is a $\mathbb Z[i]$-affine function of the real coordinates; each determinant lies in $\mathbb Z[i][x,y]$ of degree $\le256$, and the squared modulus (product with the coefficient-conjugate polynomial) lies in $\mathbb Z[x,y]$ of degree $\le512$. Hence $b_g\in\mathbb Z[x,y]$, $\deg b_g\le512$. [exact] `verify_C2.py` checks the factorisation $U_0^\dagger g(U_0V)=L_gV^{(e)}J^e$ for all 16 words on two Gaussian-integer centraliser matrices $V$, and that $L_gV^{(e)}J^e$ commutes with $R$ (via $RL_gR^{\mp1}=L_g$).

*$H$-form.* On $\Sigma_I$, $V=(I+iH)(I-iH)^{-1}$, so $I+V=2(I-iH)^{-1}$ and $|\det(I+V)|^2=2^{512}/\det(I+H^2)$. For $e=0$, $I+L_gV=\big((I-iH)+L_g(I+iH)\big)(I-iH)^{-1}$. For $e=1$, $\overline V=(I+i\overline H)^{-1}(I-i\overline H)$, and with $J^{-1}=J$, $|\det J|=1$,
$|\det(I+L_g\overline VJ)|=|\det(J+L_g\overline V)|=|\det(J(I+i\overline H)+L_g(I-i\overline H))|/|\det(I+i\overline H)|$, where $|\det(I+i\overline H)|^2=\det(I+H^2)$ ($\overline H=H^{\mathsf T}$ has the spectrum of $H$). Multiplying $b_g\ge0$ by $\det(I+H^2)>0$ yields the two displayed inequalities of (d). [numerical] For a random Hermitian $H$ in the centraliser the $V$- and $H$-forms of all 16 log-moduli agree to $7\times10^{-13}$ (`verify_C2.out`).

As the plan warns, expanding these degree-512 determinants is not recommended; they are best used as comparisons (interval/structural arguments), or replaced by their invariant meaning (averaging an SOS certificate over $G_I$ in a presentation on which $G_I$ acts linearly).

## 6. Reproduction

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$env:OPENBLAS_NUM_THREADS = '1'
cd C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\snhazelmak-ideal-waffle\research\ame84\notes\qed\l3-certified-53689d8c\C2
& $py -B .\verify_C2.py > verify_C2.out
```
The script imports only `frame` from the reviewed `cayley.py` (to obtain $U_0$); $R$, $J$, the site tables, cut orbits and the group action are re-implemented. Runtime about one minute; exit code 0 and the final line `All C2 checks passed.`

## 7. What remains

C2 adds only lossless inequalities. The open problem is unchanged and is exactly C3: show $\Sigma^G_I=\varnothing$ for some $I\ni0127$ (e.g. $I_0$ with $G_{I_0}=\langle S^2,F\rangle$, or the full set with $G$), or exhibit a certified point of $\Sigma_{\rm all}$ (which would be an AME(8,4) state in $\ker(T+iI)$).
