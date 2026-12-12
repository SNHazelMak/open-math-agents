# Round c12 — non-existence of a $\mathbb Z_5^2$-covariant SIC: draft 2 (reviser)

**Status.**

| claim | type | status |
|---|---|---|
| No $\mathbb Z_5^2$ SIC fiducial exists / global $L>1/13$ | goal | **NOT proved.** The best proven global bound is still $P\ge 1/13$. |
| Theorem 1.3: Wigner squaring, $\operatorname{tr}(QR_{(a,2b)})=\langle\psi|R_{(a,b)}|\psi\rangle^2$, $P=\frac1{25}\sum_wt_w^4$, $Q$ is Wigner-nonnegative | global identity | proved (pen and paper; float sanity check only) |
| Theorem 2.1: the port identities hold for every odd abelian group | global identity | proved |
| Corollary 2.2: same-dimension barrier — a group-uniform statement proved only from facts (i)–(iv) cannot exclude a $\mathbb F_5^2$ SIC, because it also holds for $\mathbb Z_{25}$, where an exact SIC exists | meta-result | proved, conditional on the literature fact of exact cyclic SICs in $d=25$ (Bengtsson–Grassl 2025, §1) |
| Theorem 3.1: no SIC fiducial has a Clifford symmetry of order 13 | **subclass** | proved; exact certificate modulo $\ell=131$ |
| Corollary 3.6: the unitary Clifford stabilizer of a putative fiducial has order $3^a5^b$ ($a\le2$, $b\le4$), and its 3-elements are fixed-point free | **subclass** structure | proved, combining Theorem 3.1 with round 8 |
| Proposition 4.1: iterated ports are automatically full rank (no new *rank* obstruction) | negative remark | proved |
| Example 4.2: one stabilizer marginal is consistent with all SIC-case marginal constraints | consistency example | proved (exact, by hand) |
| Order-5 symmetries, fixed-point-free order-3 symmetries, trivial stabilizer | gap | open; §5 gives the costs |

**Changes from draft 1** (answering `review_1.md`, issues 1–10).

1. §2: the order-5 measurement now uses the symmetric operators $D_z$, so $\widehat\pi_z(k)=\langle D_{kz}\rangle$; the phase $\omega^{\binom k2a\cdot b}$ that appears with $A_z$ is stated (issue 1).
2. §1–§2: the claim that the non-Clifford character of $\varphi$ is group-uniform is deleted (for $\mathbb Z_3$ it is complex conjugation). The barrier is restated as a *same-dimension* statement using $\mathbb Z_{25}$. The inference "a proof must use something false for $\mathbb Z_3,\mathbb Z_5,\mathbb Z_7$" is deleted (issue 2).
3. §2: exact existence of $d=25$ cyclic SICs is cited to Bengtsson–Grassl (arXiv:2512.13201, §1). The float reproduction is a diagnostic only (issue 3).
4. §4: the invalid "interpolation" example is replaced by an explicit exact probability vector (Example 4.2) (issue 4).
5. §4: the "no counting argument mod $p$" claim is retracted. Only "no unrestricted modular obstruction is established here" remains, and Theorem 6.2 vs 6.3 of c11 are distinguished (issue 5).
6. §5: the "all degree $\le14$ certificates are useless" claim is replaced by the precise list of excluded relaxations; full degree-14 membership is open (issue 6).
7. §5(b): the Łojasiewicz route is corrected. Qualitative non-existence plus compactness gives only an unspecified $L>1/13$, and an explicit $L$ needs effective global separation (issue 7).
8. §3: details of Lemma 3.5 are fixed (possible zero projectors, trace–rank modulo 131). The order-5 table is labelled as sampled. A proof (Lemma 5.1) gives the multiplicities of the four regular-unipotent lifts not computed in draft 1. The order-3 screen scope and column counts are corrected (issue 8).
9. §5: "all known SICs have Zauner symmetry" is replaced by the accurate statement (issue 9).
10. §2 and §1: the $\mathbb Z_3$ check is now in exact $\mathbb Q(\omega)$ arithmetic with no numerical recognition (script rewritten), with a direct pen-and-paper proof. The Wigner (P2) check is reported as a $40\times40$ block. Proposition 4.1 is reworded (issue 10).

Conventions are those of `notes/aletheia/c11-global-gap/draft_2.md` (cited as **c11**), with the corrections of `review_2.md`. In particular:

- $V=\mathbb F_5^2$ and $A_{u,v}=T_uM_v$, so that $A_zA_{z'}=\omega^{b\cdot a'}A_{z+z'}$ for $z=(a,b)$.
- $c(z)=\langle\psi|A_z|\psi\rangle$, $q=|c|^2$ and $P=\frac1{25}\sum_zq(z)^2$.
- $\xi(s,d)=\psi(s+d)\psi(s-d)$, with sum port $Q(s,s')=\sum_d\xi(s,d)\overline{\xi(s',d)}$.
- c11 Theorem 1.2 states $\operatorname{tr}(QA_{u,v})=c(u,3v)^2$.
- We write $3=1/2$ in $\mathbb F_5$.

## 0. Phase-space conventions

**Symmetric Weyl operators.** Put $D_{a,b}=\omega^{3\,a\cdot b}A_{a,b}$ and $[z,z']=a'\cdot b-a\cdot b'$. Then
$$D_zD_{z'}=\omega^{[z,z']/2}D_{z+z'},\qquad D_z^\dagger=D_{-z}.$$
For $z'=(a',b')$, the product $A_zA_{z'}$ carries $\omega^{b\cdot a'}$ and the rephasing contributes $\omega^{3(a\cdot b+a'\cdot b'-(a+a')\cdot(b+b'))}=\omega^{-3(a\cdot b'+a'\cdot b)}$. The total exponent is $b\cdot a'-3a\cdot b'-3a'\cdot b=3(a'\cdot b-a\cdot b')$ because $1-3=-2=3$.

**Phase-point operators.** Let $R|x\rangle=|-x\rangle$ (parity) and $R_w=A_wRA_w^\dagger$ for $w\in\mathbb F_5^4$, a set of 625 points. Since $RT_uR=T_{-u}$ and $RM_vR=M_{-v}$, we have $RA_zR=A_{-z}$. Hence $R_w=A_w(RA_w^\dagger R)R=A_wA_{-w}^\dagger R\propto A_{2w}R$. This gives the following facts.

- (P1) $R_w$ is a Hermitian unitary involution with $\operatorname{tr}R_w=\operatorname{tr}R=1$, because $x=-x$ only for $x=0$.
- (P2) $\operatorname{tr}(R_wR_{w'})=25\,\delta_{w,w'}$. Indeed, $R_wR_{w'}\propto A_{2w}RA_{2w'}R\propto A_{2(w-w')}$, which is traceless unless $w=w'$, and $R_w^2=I$.
- (P3) $\sum_wR_w=25I$. The sum commutes with every $A_z$ (since $A_zR_wA_z^\dagger=R_{w+z}$), so it is a scalar, and its trace is $625$.

So $\{R_w/5\}$ is an orthonormal Hermitian operator basis. For a state $\psi$ put $t_w=\langle\psi|R_w|\psi\rangle\in[-1,1]$. By (P1)–(P3), $\sum_wt_w=25$ and $\sum_wt_w^2=25\operatorname{tr}(\psi\psi^\dagger)^2=25$. The discrete Wigner function is $W_\psi(w)=t_w/25$ (Gross, *Hudson's theorem for finite-dimensional quantum systems*, J. Math. Phys. 47 (2006) 122107).

---

## 1. The Wigner-squaring identity (global)

For any operator $\sigma$ on $\mathbb C^V$ define the sum-port map
$$\mathcal Q(\sigma)(s,s')=\sum_{d\in V}\sigma(s+d,s'+d)\,\sigma(s-d,s'-d).$$
Then $\mathcal Q(\sigma)=\operatorname{Tr}_{\rm rel}[C(\sigma\otimes\sigma)C^\dagger]$, and $\mathcal Q(\psi\psi^\dagger)=Q(\psi)$.

**Lemma 1.1.** For every $\sigma$, $\operatorname{tr}(\mathcal Q(\sigma)R)=\operatorname{tr}\big((\sigma R)^2\big)$. For a pure state, $\operatorname{tr}(Q(\psi)R)=\langle\psi|R|\psi\rangle^2$.

*Proof.* We have $\operatorname{tr}(XR)=\sum_sX(s,-s)$. Therefore
$$\operatorname{tr}(\mathcal Q(\sigma)R)=\sum_{s,d}\sigma(s+d,-s+d)\,\sigma(s-d,-s-d).$$
Substitute $x=s+d$ and $y=s-d$, which is a bijection $V^2\to V^2$ because $2$ is invertible. Then $-s+d=-y$ and $-s-d=-x$, so the sum becomes $\sum_{x,y}\sigma(x,-y)\sigma(y,-x)=\sum_{x,y}(\sigma R)(x,y)(\sigma R)(y,x)=\operatorname{tr}((\sigma R)^2)$.

For $\sigma=\psi\psi^\dagger$ the operator $\sigma R=\psi(R\psi)^\dagger$ has rank one, so $\operatorname{tr}((\sigma R)^2)=(\operatorname{tr}\sigma R)^2=\langle\psi|R|\psi\rangle^2$. This is real because $R$ is Hermitian. $\square$

**Lemma 1.2 (displacement covariance).** $Q(A_w\psi)=A_{a,2b}\,Q(\psi)\,A_{a,2b}^\dagger$ for $w=(a,b)$.

*Proof.* c11 Lemma 1.1 with $u_1=u_2=a$ and $v_1=v_2=b$ gives $C(A_w\otimes A_w)C^\dagger=A_{a,2b}\otimes I$. Hence $C(A_w\psi\otimes A_w\psi)=(A_{a,2b}\otimes I)\xi$, and the partial trace over the relative port gives the claim. $\square$

**Theorem 1.3 (Wigner squaring).** Let $\varphi(a,b)=(a,2b)$. For every normalized $\psi$ and every $w\in\mathbb F_5^4$,
$$\operatorname{tr}\big(Q(\psi)R_{\varphi(w)}\big)=t_w^2 .$$
Consequently:

1. $Q(\psi)$ has a nonnegative Wigner function: $W_Q(\varphi(w))=t_w^2/25$.
2. $P(\psi)=\operatorname{tr}Q^2=\frac1{25}\sum_{w}t_w^4$, where $\sum_wt_w=\sum_wt_w^2=25$ and $|t_w|\le1$.
3. $\psi$ is a $\mathbb Z_5^2$ SIC fiducial iff $\sum_wt_w^4=\frac{25}{13}$. In that case $\operatorname{tr}(\Pi R_{\varphi(w)})=13t_w^2$ for the rank-13 projector $\Pi=13Q$ of c11 Theorem 5.1.

*Proof.* Apply Lemma 1.2 to $-w$, using $A_{-w}\propto A_w^\dagger$:
$$\operatorname{tr}(Q(\psi)R_{\varphi(w)})=\operatorname{tr}\big(A_{\varphi(w)}^\dagger Q(\psi)A_{\varphi(w)}R\big)=\operatorname{tr}\big(Q(A_{-w}\psi)R\big).$$
By Lemma 1.1 this equals $\langle\psi|A_wRA_w^\dagger|\psi\rangle^2=t_w^2$.

For (2), use $P=\operatorname{tr}Q^2$ (c11 Theorem 1.2(1)) together with the orthonormal expansion $\operatorname{tr}Q^2=\frac1{25}\sum_w\operatorname{tr}(QR_w)^2$, and note that $\varphi$ is a bijection.

For (3), use c11 §5: $\psi$ is a SIC fiducial iff $P=1/13$. $\square$

**Remarks.**

- **Relation to existing work.** Theorem 1.3 is a phase-space form of c11 Theorem 1.2. It is closely related to the quantum convolution of Bu–Gu–Jaffe (arXiv:2306.09292v2, §IV, Def. 21 and Lemma 22), whose convolution of a state with itself has the squared characteristic function. No novelty is claimed beyond the explicit Wigner form.
- **$\varphi$ for $\mathbb F_5^2$.** $\varphi(a,b)=(a,2b)$ multiplies the symplectic form by $2$. A unitary Clifford acts on labels by a symplectic map (multiplier $1$), and an antiunitary one by a map of multiplier $-1$. A linear map that multiplies $[\cdot,\cdot]$ by $2$ is not of either kind, since $2\ne\pm1$ in $\mathbb F_5$. So for $\mathbb F_5^2$ the squaring map $\psi\mapsto\Pi$ relabels phase space by a map that is not induced by any (extended) Clifford operation.
  - This is **group-sensitive**. For $G=\mathbb Z_3$ we have $2=-1$, and computational-basis complex conjugation induces exactly $(a,b)\mapsto(a,2b)$.
  - No consequence of this observation is derived below.
- **Nonnegativity gives no contradiction.** In the SIC case $\Pi/13$ is a normalized rank-13 projector with nonnegative Wigner function. The same holds for $\Pi_0/13$ with $\Pi_0=(I+R)/2$, since $\operatorname{tr}(\Pi_0R_w)=\frac12(1+\operatorname{tr}RR_w)=\frac12(1+25\delta_{w,0})\ge0$.
  - $\Pi_0$ is not a SIC port (c11 Corollary 5.2).
  - So nonnegativity and rank alone cannot exclude a SIC.
- *Float sanity check* (`analysis/aletheia_c12-no-sic_wigner.out`, not a proof).
  - (P1) and (P3) were checked on all 625 points. (P2) was checked on a $40\times40$ block of pairs $(w,w')$, with maximal absolute discrepancy $1.42\times10^{-14}$.
  - Theorem 1.3 and item (2) were checked for Alltop and three random states, with discrepancies at most $1.7\times10^{-16}$.

---

## 2. Group-uniformity of the port identities and a same-dimension barrier

Let $G$ be any finite abelian group of odd order $n$ and $\hat G$ its character group. Set $A_{u,\chi}=T_u M_\chi$ on $\mathbb C^G$, $c(z)=\langle\psi|A_z|\psi\rangle$, and $P_G=\frac1n\sum_{z\in G\times\hat G}|c(z)|^4$. Use the following objects:

- the beam splitter $C|x,y\rangle=|\frac{x+y}2,\frac{x-y}2\rangle$;
- the ports $\xi,Q,B$, defined as in c11;
- the even space $E$, consisting of the functions with $f(-d)=f(d)$;
- the parity $R|x\rangle=|-x\rangle$.

**Theorem 2.1.** For every such $G$, the following hold verbatim, with $13$ replaced by $m=(n+1)/2$, $25$ by $n$, and $3$ by $2^{-1}$:

- c11 Lemma 1.1 and Theorem 1.2, including $\operatorname{tr}(QA_{u,\chi})=c(u,\chi^{1/2})^2$;
- $\dim E=m$ and $P_G\ge 1/m$;
- $P_G=1/m$ iff $|c(z)|^2=\frac1{n+1}$ for all $z\ne0$, i.e. iff $\psi$ is a $G$-covariant SIC fiducial;
- c11 Theorem 5.1: in the equality case $\Pi=mQ$ is a rank-$m$ projector with $\operatorname{tr}(\Pi A_{u,\chi})=m\,c(u,\chi^{1/2})^2$;
- Lemmas 1.1–1.2 and Theorem 1.3 of this note.

*Proof.* Each cited proof uses only the following facts:

- (i) $2$ is invertible in $G$, used for the substitution $x=s+d$, $y=s-d$ and for $\chi\mapsto\chi^{1/2}$;
- (ii) $x\mapsto-x$ fixes only $0$, so $\dim E=(n+1)/2$ and $\operatorname{tr}R=1$;
- (iii) Weyl orthogonality, the Weyl–Parseval identity $\sum_z|c(z)|^2=n$ and the variance identity, together with phase-point orthogonality and character squaring, all of which hold for every finite abelian group of odd order;
- (iv) the rank–purity inequality $\operatorname{tr}X^2\ge 1/\operatorname{rank}X$.

No step uses the exponent of $G$ or the structure of its symplectic group. $\square$

**Corollary 2.2 (same-dimension barrier).** Let $\mathcal S(G)$ be a statement about a state on $\mathbb C^G$ and its ports, with the following two properties:

- it is formulated uniformly for abelian groups $G$ of order $25$;
- its proof uses only (i)–(iv) and the value $n=25$.

Then $\mathcal S(\mathbb Z_{25})$ holds as well as $\mathcal S(\mathbb F_5^2)$. Exact Weyl–Heisenberg SICs for the cyclic group $\mathbb Z_{25}$ are known, and Bengtsson–Grassl (arXiv:2512.13201, §1) state that "exact solutions are known for all dimensions $d\le57$". Therefore no such $\mathcal S$ is incompatible with the existence of a $G$-SIC.

In particular, the following tools cannot by themselves exclude an $\mathbb F_5^2$ SIC:

- iterating the beam splitter;
- the squaring link $\operatorname{tr}(\Pi A)=13c^2$;
- Wigner squaring;
- the rank-13 projector property;
- the $13/12$ parity split.

Each of these must be combined with some input that distinguishes $\mathbb F_5^2$ from $\mathbb Z_{25}$.

*Scope of the barrier.*

- It does not prevent the port identities from being *used* in a group-sensitive argument, combined with such an input (§3 does exactly this).
- Exact SICs for $\mathbb Z_3,\mathbb Z_5,\mathbb Z_7$ show only that no argument that is uniform over all odd orders can exclude SICs for every $G$. They say nothing about dimension-specific consequences at $n=25$.
- Further literature:
  - Scott–Grassl (J. Math. Phys. 51 (2010) 042203, arXiv:0910.5784) found the $d=25$ cyclic SICs numerically.
  - Radchenko–Wheeler (Hexagon 2610.00186v1) also discuss cyclic existence. We cite their statement after Proposition 7 only as the reviewer's pointer; we did not re-check it.
  - The cyclic covariance group $\mathbb Z_{25}\times\mathbb Z_{25}$ is not the elementary-abelian group $\mathbb F_5^4$, and nothing below treats them as interchangeable.

*Diagnostic (not a proof).* `…_barrier.out` Part B runs a float search in the order-3 eigenspaces of $\mathbb Z_{25}$, of dimensions 9, 8 and 8. It reaches:

- $\max_{z\ne0}|q(z)-1/26|=3.0\times10^{-10}$;
- 13 port eigenvalues equal to $1/13$ within $10^{-9}$;
- $\|(13Q)^2-13Q\|_{\max}=7.6\times10^{-10}$.

This is consistent with the cited exact existence. It is not promoted to an exact fiducial.

*Exact small check* (`…_barrier.out` Part A, exact arithmetic in $\mathbb Q(\omega)$ with $\omega^2+\omega+1=0$, no numerical recognition). For $G=\mathbb Z_3$ and $\psi=(0,1,-1)/\sqrt2$ one has, directly,

- $c(0,v)=(\omega^v+\omega^{2v})/2$;
- $c(1,v)=-\omega^v/2$;
- $c(2,v)=-\omega^{2v}/2$.

Hence $q(z)=1/4$ for $z\ne0$, because $\omega^v+\omega^{2v}=-1$ for $v\ne0$, and $P=\frac13(1+8/16)=1/2=1/m$. Direct multiplication gives
$$Q=\begin{pmatrix}1/2&0&0\\0&1/4&1/4\\0&1/4&1/4\end{pmatrix},$$
so $\Pi=2Q$ is a rank-2 projector. The script verifies both squaring identities (Theorem 2.1 and Theorem 1.3) at all 9 points by exact comparison.

**What distinguishes $\mathbb F_5^2$ from $\mathbb Z_{25}$.**

1. **Exponent 5.** Every nonzero $z$ generates a line $\langle z\rangle$, and there are 156 lines. Since $[z,z]=0$, we have $D_z^k=D_{kz}$ and $D_z^5=I$. Measuring $D_z$ gives a 5-outcome distribution $\pi_z$ with $\widehat\pi_z(k)=\sum_j\pi_z(j)\omega^{jk}=\langle D_{kz}\rangle$, and $|\langle D_{kz}\rangle|=|c(kz)|$. (If one measures $A_z$ instead, $\langle A_z^k\rangle=\omega^{\binom k2a\cdot b}c(kz)$.) In the SIC case each $\pi_z$ has flat Fourier modulus, so $\sum_j\pi_z(j)^2=\frac15(1+\frac4{26})=\frac3{13}$. In $\mathbb Z_{25}$, order-25 elements give 25-outcome distributions instead.
2. **The Clifford group.** $|Sp(4,\mathbb F_5)|=9\,360\,000$, while $|SL(2,\mathbb Z_{25})|=15\,000$. $Sp(4,\mathbb F_5)$ acts transitively on the 156 Lagrangian planes, and the SIC case forces $s_L=\frac1{25}\sum_{z\in L}q(z)=\frac1{13}$ for each of them.

Section 3 uses feature 2, through the prime $13\mid|Sp(4,\mathbb F_5)|$, to exclude one symmetry class. Note that $13\nmid|SL(2,\mathbb Z_{25})|$.

---

## 3. Exclusion of order-13 symmetries (subclass, exact)

Write $\mathcal C$ for the unitary Clifford group on $\mathbb C^{25}$, i.e. the unitaries $U$ with $UD_zU^\dagger\propto D_{z'}$ for all $z$. Every $U\in\mathcal C$ has a symplectic part $S_U\in Sp(4,\mathbb F_5)$ with $UD_zU^\dagger\propto D_{S_Uz}$. The map $U\mapsto S_U$ is onto, and its kernel consists of the phases times displacements (Gross 2006, Theorem 3; for odd $p$ the Weil representation gives, for each $S$, a unitary $U_S$ with exact action $U_SD_zU_S^\dagger=D_{Sz}$). For a SIC fiducial $\psi$, let $\operatorname{Stab}(\psi)=\{U\in\mathcal C:U\psi\propto\psi\}/U(1)$.

**Theorem 3.1.** No $\mathbb Z_5^2$ SIC fiducial is fixed up to phase by a Clifford unitary whose symplectic part has order 13. Equivalently, $13\nmid|\operatorname{Stab}(\psi)|$. The same holds for the extended (anti-unitary) Clifford stabilizer.

The proof occupies Lemmas 3.2–3.5.

**Lemma 3.2.** $U\mapsto S_U$ is injective on $\operatorname{Stab}(\psi)$.

*Proof.* If $S_U=I$ then $U\propto D_v$. If $D_v\psi\propto\psi$ then $|c(v)|=1$, but $|c(v)|^2=1/26$ for $v\ne0$. $\square$

**Lemma 3.3 (normal form).** Fix an element $g\in Sp(4,\mathbb F_5)$ of order 13, and let $U_g$ be the Weil unitary with $U_gD_zU_g^\dagger=D_{gz}$. If some fiducial is fixed by a Clifford whose symplectic part has order 13, then some fiducial is an eigenvector of $U_g$.

*Proof.*

1. Since $|Sp(4,\mathbb F_5)|=5^4(5^2-1)(5^4-1)=2^7\cdot3^2\cdot5^4\cdot13$, the Sylow 13-subgroups have order 13 and are conjugate (Sylow). So the symplectic part $h$ of the symmetry satisfies $h=kg^jk^{-1}$ for some $k$ and some $j\in\{1,\dots,12\}$.
2. Take $W\in\mathcal C$ with $S_W=k^{-1}$. Then $W\psi$ is again a fiducial, because a Clifford preserves the multiset $\{|c(z)|\}$. It is fixed by $U'=WUW^\dagger$, whose symplectic part is $g^j$. So $U'\propto D_vU_g^j$ for some $v$.
3. $g^j$ has no nonzero fixed vector. Otherwise $g=(g^j)^{j'}$ with $jj'\equiv1\pmod{13}$ would have one, but `…_symcert.out` gives $\operatorname{rank}_{\mathbb F_5}(g-I)=4$. So $g^j-I$ is invertible; choose $y$ with $(g^j-I)y=v$.
4. Then $D_yU'D_y^\dagger\propto D_{y+v-g^jy}U_g^j=U_g^j$, and it fixes the fiducial $D_yW\psi$.
5. $U_g^{13}$ has exact action $g^{13}=I$, so it commutes with every $D_z$ and is a scalar (Schur). Hence the eigenvalues of $U_g$ are $\lambda\zeta_{13}^k$. For $13\nmid j$ these stay pairwise distinct after raising to the power $j$, so $U_g^j$ and $U_g$ have the same eigenspaces. $\square$

**Lemma 3.4 (an integral model of $U_g$).** Put $\Phi_g=\sum_{z\in\mathbb F_5^4}D_{gz}|0\rangle\langle0|D_z^\dagger$. Then $\Phi_g=\kappa U_g$ for a scalar $\kappa$, and $\Phi_g$ has entries in $\mathbb Z[\omega]$. For the $g$ used below, $\kappa\ne0$.

*Proof.* Using $D_zD_{z'}=\omega^{[z,z']/2}D_{z+z'}$ and $[gw,gz]=[w,z]$,
$$D_{gw}\Phi_gD_w^\dagger=\sum_z\omega^{[gw,gz]/2}\omega^{-[w,z]/2}D_{g(w+z)}|0\rangle\langle0|D_{w+z}^\dagger=\Phi_g .$$
So $U_g^\dagger\Phi_g$ commutes with all $D_w$, which span $M_{25}(\mathbb C)$, and is therefore a scalar.

For the fixed $g$, the reduction of $\Phi_g^{13}$ modulo the prime below is $70I\ne0$, so $\Phi_g\ne0$. $\square$

**Certificate data** (`analysis/aletheia_c12-no-sic_symcert.py`, output `.out`):

- The element is
  $$g=\begin{pmatrix}4&2&2&2\\2&3&3&4\\4&1&2&4\\4&3&4&4\end{pmatrix}.$$
  The script asserts that $g$ is symplectic for $[\cdot,\cdot]$, has order 13, and has $\operatorname{rank}(g-I)=4$.
- The prime is $\ell=131\equiv1\pmod{65}$, with an element $h\in\mathbb F_\ell^\times$ of order 65. The ring map is $\phi:\zeta_{65}\mapsto h$, so $\omega\mapsto h^{13}=53$ and $\zeta_{13}\mapsto h^5=107$.
- The script checks the $D$-multiplication law and the intertwining $D_{gw}\Phi_g=\Phi_gD_w$ mod $\ell$ on a basis of $\mathbb F_5^4$ and on a sample of further points. Neither check is needed for the proof, since both hold identically.
- It finds $\phi(\Phi_g)^{13}=70I$, and $70$ is a 13th power mod 131.

**Lemma 3.5 (reduction).** Let $\lambda\in\mathbb Z[\omega]$ with $\Phi_g^{13}=\lambda I$, so $\phi(\lambda)=70$. Fix a root $\mu_0\in\mathbb C$ of $X^{13}=\lambda$, and put $\mathcal O=\mathbb Z[\zeta_{65},\mu_0]$.

1. There is a prime $\mathfrak P$ of $\mathcal O$ that has residue field $\mathbb F_\ell$ and extends $\phi$.
2. The local ring $\mathcal O_{\mathfrak P}$ contains $1/13$ and $1/\mu_0$. Hence it contains the entries of the 13 matrices
$$P_k=\frac1{13}\sum_{i=0}^{12}\big(\mu_0^{-1}\zeta_{13}^{-k}\Phi_g\big)^i,\qquad k=0,\dots,12 .$$
3. Their reductions are the matrices computed by the script for the root $m=\mathfrak P(\mu_0)$ of $X^{13}=70$ in $\mathbb F_\ell$, up to relabelling $k$.
4. Each $P_k$ is the orthogonal spectral projector of $U_g$ for the eigenvalue $\mu_0\zeta_{13}^k/\kappa$. This projector is zero if that value is not an eigenvalue.
5. The integer $\operatorname{tr}P_k=\operatorname{rank}_{\mathbb C}P_k\in[0,25]$ equals $\operatorname{rank}_{\mathbb F_\ell}\phi(P_k)$.
6. Rows or columns of $P_k$ whose reductions are linearly independent are linearly independent over $\mathbb C$.

*Proof.*

1. **Existence of $\mathfrak P$.** $\mathcal O$ is integral over $\mathbb Z[\zeta_{65}]$. So the prime $\ker\phi$ of $\mathbb Z[\zeta_{65}]$ has a prime of $\mathcal O$ lying over it, by the lying-over theorem (Atiyah–Macdonald, Theorem 5.10). In the residue field $\mu_0$ becomes a root of $X^{13}-70$. This polynomial splits over $\mathbb F_\ell$, because $70$ is a 13th power and $\mu_{13}\subset\mathbb F_{131}^\times$. Hence the residue field is $\mathbb F_\ell$.
2. **Units.** $\ell\ne13$, and $\mu_0^{13}=\lambda\mapsto70\ne0$, so $13$ and $\mu_0$ are units in $\mathcal O_{\mathfrak P}$.
3. **Spectral projectors.** Since $\Phi_g=\kappa U_g$ with $U_g$ unitary and $\Phi_g^{13}=\lambda I$, every eigenvalue of $\Phi_g$ lies in $\{\mu_0\zeta_{13}^k\}$. These 13 values are distinct. By Lagrange interpolation, $P_k$ is the orthogonal projector onto the corresponding eigenspace of the normal operator $\Phi_g$, and $\sum_kP_k=I$.
4. **Trace equals rank.**
   - Over $\mathbb C$, $\operatorname{tr}P_k=\operatorname{rank}P_k\in\{0,\dots,25\}$.
   - $P_k^2=P_k$ holds in $M_{25}(\mathcal O_{\mathfrak P})$, so $\phi(P_k)$ is idempotent over $\mathbb F_\ell$. The trace of an idempotent over a field equals its rank modulo the characteristic, so $\operatorname{tr}\phi(P_k)\equiv\operatorname{rank}\phi(P_k)\pmod{131}$.
   - Reduction commutes with trace, so $\operatorname{tr}P_k\equiv\operatorname{rank}\phi(P_k)\pmod{131}$.
   - Both integers lie in $[0,25]$ and $131>25$, so they are equal.
5. **Independence.** A minor that is nonzero mod $\mathfrak P$ is nonzero in $\mathcal O_{\mathfrak P}\subset\mathbb C$. $\square$

The script finds twelve values of $k$ with $\operatorname{rank}\phi(P_k)=2$ and one with rank 1. The sum is $25$, so every $P_k$ is nonzero, and the eigenspace dimensions of $U_g$ are twelve 2's and one 1.

**Proof of Theorem 3.1.** By Lemmas 3.2 and 3.3 it suffices to show that no eigenvector of $U_g$ is a fiducial. Fix $k$, and let $B$ (respectively $C$) be the columns (respectively rows) of $P_k$ with indices $I$ (respectively $J$) whose reductions are independent, with $|I|=|J|=r=\operatorname{rank}P_k$.

1. **Parametrization.** A unit vector $\psi\in\operatorname{ran}P_k$ is $\psi=B\alpha$ with $\alpha\ne0$. Since $P_k$ is Hermitian, $\psi^\dagger=\psi^\dagger P_k=\beta^{\mathsf T}C$ for a unique $\beta\ne0$.
2. **Equations.** The fiducial conditions give, for every $z\ne0$,
   $$f_z(\alpha,\beta):=26\,(\beta^{\mathsf T}CA_zB\alpha)(\beta^{\mathsf T}CA_z^\dagger B\alpha)-(\beta^{\mathsf T}CB\alpha)^2=0 .$$
   These are bihomogeneous of bidegree $(2,2)$, with coefficients in $\mathcal O_{\mathfrak P}$, and we now treat $\alpha$ and $\beta$ as independent variables. The script uses $f_z/26$; this does not matter, since $26$ is a unit mod $\ell$. Entries of $A_z^\dagger$ are inverse powers of $\omega$, so they reduce exactly.
3. **Linearization.** For $e\ge0$ let $M_e$ be the coefficient matrix of all products $\alpha^{\mathbf a}\beta^{\mathbf b}f_z$ with $|\mathbf a|=|\mathbf b|=e$, written in the monomial basis of bidegree $(2+e,2+e)$.
4. **The certificate.** The script computes $\operatorname{rank}\phi(M_e)$:
   - for the 1-dimensional eigenspace, $M_0$ has full column rank 1;
   - for each 2-dimensional eigenspace, the ranks are $4/9$ ($e=0$) and $14/16$ ($e=1$), both inconclusive, and $25/25$ ($e=2$).
   Full column rank mod $\mathfrak P$ means some maximal minor is nonzero mod $\mathfrak P$, hence nonzero over $\mathbb C$. So $M_e$ has full column rank over $\mathbb C$, and every monomial of bidegree $(2+e,2+e)$ is a $\mathbb C$-linear combination of the polynomials $\alpha^{\mathbf a}\beta^{\mathbf b}f_z$.
5. **Contradiction.** At a common zero, all $\alpha_i^{2+e}\beta_j^{2+e}$ therefore vanish, so $\alpha=0$ or $\beta=0$. This is a contradiction.

**Extended stabilizer.** An antiunitary has even order in the projective group: its odd powers are antiunitary and therefore not scalar. So any element of order 13 in the extended stabilizer is unitary. $\square$

*Remarks.*

- Only full column rank certifies anything. A rank deficiency mod $\ell$ would not show that a solution exists.
- For the 2-dimensional eigenspaces, the tests at $e=0$ and $e=1$ have ranks $4/9$ and $14/16$. These are not full-span certificates, so $e=2$ was used. This says nothing about whether the fiducial equations restricted to these eigenspaces have common complex zeros. The $e=2$ certificate shows that they have none.
- Runtime is about 26 s, single-threaded, in pure-integer arithmetic. The replay `analysis/aletheia_c12-no-sic_symcert.review1.out` is identical apart from timing.

**Corollary 3.6 (structure of a putative fiducial's symmetry group).** Let $\psi$ be a $\mathbb Z_5^2$ SIC fiducial. Then $|\operatorname{Stab}(\psi)|=3^a5^b$ with $a\le2$ and $b\le4$, and every element of order 3 in $\operatorname{Stab}(\psi)$ has a symplectic part without nonzero fixed vectors.

*Proof.*

1. By Lemma 3.2, $|\operatorname{Stab}(\psi)|$ divides $2^7\cdot3^2\cdot5^4\cdot13$.
2. Round 8 §2 (`notes/teams/algebraic/round8.md`) excludes every nontrivial even-order projective unitary symmetry of a $d=25$ SIC: an involution $U$ would have $|\operatorname{tr}U|\ge25$, by irrationality of $\sqrt{26}$. So $|\operatorname{Stab}|$ is odd.
3. Theorem 3.1 removes the factor 13.
4. Round 8 §3 excludes an order-3 symmetry with a nonzero fixed space: the marginal on the fixed plane would have rank at most 2, but must have purity $5/13<1/2$. $\square$

---

## 4. The suggested self-consistency routes: what they give

**Proposition 4.1 (iterated ports are automatically full rank).** For any $\sigma$,
$$\operatorname{tr}(\mathcal Q(\sigma)A_{u,v})=\operatorname{tr}(\sigma A_{u,3v})^2 .$$
In the SIC case let $Y_1=Q=\Pi/13$ and $Y_{k+1}=\mathcal Q(Y_k)$. Then:

- $|\operatorname{tr}(Y_2A_z)|=|c(z')|^4=1/676$ for $z\ne0$, where $z'=(u,4v)$;
- the spectrum of $Y_2$ lies in $\big[\frac1{25}(1-\frac{624}{676}),\frac1{25}(1+\frac{624}{676})\big]$, so $Y_2\succ0$ has full rank;
- the same holds for every $Y_k$ with $k\ge2$, with Weyl coefficients of modulus $26^{-2^{k-1}}$ and $624\cdot26^{-2^{k-1}}<1$.

*Proof.* By c11 Lemma 1.1, $A_{u,v}\otimes I=C(A_{u,v/2}\otimes A_{u,v/2})C^\dagger$, so
$$\operatorname{tr}(\mathcal Q(\sigma)A_{u,v})=\operatorname{tr}\big((\sigma\otimes\sigma)(A_{u,3v}\otimes A_{u,3v})\big).$$
For $\sigma=Q$, c11 Theorem 1.2 gives $\operatorname{tr}(QA_{u,3v})=c(u,9v)^2=c(u,4v)^2$. Hence $\operatorname{tr}(Y_2A_{u,v})=c(u,4v)^4$, whose modulus is $26^{-2}$ when $z\ne0$. Inductively, for $z\ne0$, $|\operatorname{tr}(Y_kA_z)|=26^{-2^{k-1}}$.

Now expand $Y_k=\frac1{25}\sum_z\operatorname{tr}(Y_kA_z^\dagger)A_z$. The part with $z\ne0$ has operator norm at most $\frac{624}{25}26^{-2^{k-1}}$, which is less than $\frac1{25}$ for $k\ge2$. $\square$

*Interpretation.* No iterate $Y_k$ with $k\ge2$ is a projector or rank-deficient. So iteration yields **no new rank obstruction**. It does not follow that iteration carries no information:

- the complex Weyl coefficients $c(u,4v)^4,\dots$ keep phase information;
- the proposition says nothing about other multi-port identities.

*Float sanity check:* `…_wigner.out` shows $\mathcal Q(Q)$ positive definite for Alltop and three random states.

**The 13/12 parity split.** By Theorem 1.3, $\operatorname{tr}(\Pi R_{\varphi(w)})=13t_w^2\in[0,13]$.

- The value 13 is attained iff $\Pi$ equals the $+1$ eigenprojector of $R_{\varphi(w)}$. That projector is Clifford-equivalent to $\Pi_0$, which c11 Corollary 5.2 excludes.
- Equivalently, $t_w=\pm1$, i.e. $\psi$ is a parity eigenvector. Round 8 §2 excludes this.
- Otherwise there is no constraint beyond Theorem 1.3(3): $\sum_w\operatorname{tr}(\Pi R_w)^2=25\operatorname{tr}\Pi^2=325=169\sum_wt_w^4$.

**Stabilizer Parseval and convolution bounds.** In the SIC case:

- $s_L=1/13$ for all 156 Lagrangians $L$ (§2). This lies inside the window $(1/25,37/325)$ of c11 Theorem 2.3.
- $(p_L*p_L)(y)\le1/13$ and $\sum_y(p_L*p_L)(y)^2=7/169$ (c11 Theorem 5.1(3)).

**Example 4.2 (one marginal is consistent).** Let $u$ be the uniform distribution on $\mathbb F_5^2$, let $r=1/\sqrt{26}$, and put $p=(1-r)u+r\delta_0$. Then the following hold:

- $p$ is a probability vector;
- $|\hat p(k)|=r$ for every $k\ne0$, which is exactly the Fourier modulus $|c|$ that the SIC case prescribes for $p_L$;
- $\sum p^2=\frac{1+24r^2}{25}=\frac1{13}$;
- $p*p=(1-r^2)u+r^2\delta_0$, which has mass $\frac{1-r^2}{25}+r^2=\frac1{13}$ at $0$ and $\frac1{26}$ elsewhere;
- hence $\max_y (p*p)(y)=\frac1{13}$ and $\sum_y(p*p)(y)^2=\frac1{169}+\frac{24}{676}=\frac7{169}$.

*Proof.* Every nontrivial character sums to zero against $u$, so $\hat p(k)=r\hat\delta_0(k)=r$ for $k\ne0$. The value of $\sum p^2$ is Parseval. For the convolution, $u*u=u*\delta_0=u$ and $\delta_0*\delta_0=\delta_0$. $\square$

So the marginal conditions on a single $L$ cannot produce a contradiction. This example says nothing about whether all 156 stabilizer distributions can be realized simultaneously by one pure state, which is the actual problem.

**Modular arguments.** No unrestricted modular obstruction is established in this note. We record what is and is not available.

- The real and imaginary parts of the fiducial equations form a polynomial system with coefficients in a real number field.
  - By Tarski–Seidenberg transfer, a real solution implies a real-algebraic one.
  - An algebraic solution is integral at all but finitely many primes of the field it generates.
  - This does not make reduction valid at a *prescribed* prime, and it does not place the solution in a prescribed residue field. Without control of the field generated by a solution, one cannot reduce a putative fiducial modulo a chosen prime.
- The route that works is the one used in §3: reduce the **coefficient matrices** of a certificate, whose entries lie in a fixed ring, and lift full rank to characteristic zero.
- c11 Theorem 6.2 is a field condition: it excludes overlaps that lie in a cyclotomic **field**.
- c11 Theorem 6.3 needs the stronger hypothesis that the overlap phases lie in a fixed root-of-unity alphabet.

---

## 5. Exact gap analysis

**Proved this round:**

- Theorem 1.3 and Theorem 2.1: global identities.
- Corollary 2.2: a same-dimension barrier, conditional on the cited exact $\mathbb Z_{25}$ SICs.
- Theorem 3.1: exact, for a subclass.
- Corollary 3.6: for a subclass.
- Proposition 4.1 and Example 4.2.
- Lemma 5.1 below: a remark on sampled order-5 lifts.

**Not proved:** non-existence of a $\mathbb Z_5^2$ SIC, and any global $L>1/13$.

**Remaining symmetry cases.** By Corollary 3.6, a fiducial with nontrivial stabilizer must have a symmetry of order 5, or a fixed-point-free symmetry of order 3. Otherwise its stabilizer is trivial.

**1. Order 5.** The symplectic part is unipotent and nontrivial.

*Exploratory data.* `…_symcert.out` gives the following table. It was computed exactly mod 131 for **sampled representatives** of unipotent types. We have not proved that these representatives cover all conjugacy classes of order-5 elements of $Sp(4,\mathbb F_5)$, and no exclusion is claimed.

| sampled type | lifts $D_vU_h$, $v\in\mathbb F_5^4/\operatorname{im}(h-I)$ | eigenspace dimensions |
|---|---|---|
| transvections (three representatives) | 125 each | $(10,10,5,0,0)$ for one lift; $(5,5,5,5,5)$ for the other 124 |
| $\operatorname{rank}(h-I)=2$, $(h-I)^2=0$ | 25 | $(9,4,4,4,4)$ for one lift; $(5,5,5,5,5)$ for 24 |
| regular unipotent | 5 | $(6,6,5,4,4)$ for one lift; $(5,5,5,5,5)$ for the other 4, by Lemma 5.1 |

**Lemma 5.1.** Let $\Phi\in M_{25}(\mathbb Z[\omega])$ satisfy $\Phi=\kappa U$ with $\kappa\ne0$ and $U$ unitary. Suppose $\Phi^5=\lambda I$, and that $\bar\mu:=\phi(\lambda)\in\mathbb F_{131}^\times$ is not a fifth power, where $\phi(\omega)=53$. Then each of the five eigenvalues $\mu_0\zeta_5^k$ of $\Phi$ has multiplicity $5$, for any fixed $\mu_0$ with $\mu_0^5=\lambda$.

*Proof.*

1. Let $m_k$ be the multiplicity of $\mu_0\zeta_5^k$, so that $\chi(X)=\det(X-\Phi)=\prod_k(X-\mu_0\zeta_5^k)^{m_k}$, with coefficients in $\mathbb Z[\omega]$. Choose a prime $\mathfrak P$ of $\mathbb Z[\omega,\mu_0]$ over $\ker\phi$, by lying-over as in Lemma 3.5.
2. The residue field $k$ contains a root $\nu$ of $X^5-\bar\mu$, so $\bar\chi(X)=\prod_k(X-\nu\bar\zeta^k)^{m_k}\in\mathbb F_{131}[X]$, where $\bar\zeta=53$ has order 5. The five roots $\nu\bar\zeta^k$ are distinct, because $\nu\ne0$. So the multiplicity of $\nu\bar\zeta^k$ in $\bar\chi$ is exactly $m_k$.
3. The Frobenius $x\mapsto x^{131}$ fixes $\bar\chi$ and therefore preserves multiplicities. Since $131\equiv1\pmod5$, it sends $\nu\bar\zeta^k$ to $\nu^{131}\bar\zeta^{k}=\nu\bar\zeta^k\,\bar\mu^{26}$.
4. $\mathbb F_{131}^\times$ is cyclic of order $130=5\cdot26$. Hence $\bar\mu^{26}$ is a fifth root of unity, and it equals $1$ iff $\bar\mu$ is a fifth power. So $\bar\mu^{26}=\bar\zeta^j$ with $j\ne0$, and Frobenius acts on the indices as $k\mapsto k+j$, a 5-cycle.
5. Therefore all $m_k$ are equal. Since $\sum_km_k=25$, each $m_k$ is 5. $\square$

For the four regular-unipotent lifts, the script asserts $\Phi^5\equiv\bar\mu I$ with $\bar\mu\ne0$ and finds no fifth root of $\bar\mu$ in $\mathbb F_{131}$. Over $\mathbb C$, $\Phi^5$ is scalar: $(D_vU_h)^5\propto D_{(h-I)^4v}U_h^5$, with $(h-I)^4=0$ for unipotent $h$ on $\mathbb F_5^4$, and $U_h^5$ scalar by Schur. So Lemma 5.1 applies.

*Cost of a certificate.* The linearization of §3 in an $r$-dimensional eigenspace at bidegree $(D,D)$ has $\binom{r+D-1}{D}^2$ columns:

| $r$ | $D=3$ | $D=4$ | $D=5$ |
|---|---|---|---|
| 4 | 400 | 1225 | 3136 |
| 5 | 1225 | 4900 | 15876 |
| 9 | 27225 | 245025 | — |
| 10 | 48400 | 511225 | — |

- The required $D$ is unknown; $D=4$ was needed for $r=2$.
- Dimensions $r\le5$ are within reach of a dedicated modular rank computation.
- Several hundred (lift, eigenspace) pairs remain before reduction by centralizers, and that reduction has not been done.

**2. Fixed-point-free order 3.**

- Round 8 §4 ran a quartic linear screen (bidegree $(2,2)$) on **a specified representative**. Its coefficient rank was 57, and the screen was consistent for both tested modes (replayed in `analysis/aletheia_c12-no-sic_round8.review1.out`).
- We have not proved that this representative covers every fixed-point-free order-3 element of $Sp(4,\mathbb F_5)$ up to conjugacy and lift. The eigenspace dimensions $(9,8,8)$ are those of that representative.
- The next screen is at bidegree $(3,3)$. It has $\binom{11}{3}^2=165^2=27225$ columns in the 9-dimensional eigenspace, and $\binom{10}{3}^2=14400$ in an 8-dimensional one.
- It has not been run.

**3. Trivial stabilizer.** This is the generic case, and nothing reduces it: the full system has 25 complex unknowns. The prior records exclude only the following relaxations:

- the degree-12 spherical SOS and norm-power certificates;
- the specified support-restricted degree-14 test (`notes/dead_ends.md`, item 23).

Full degree-14 membership and nonmembership are both open (dead-ends item 23). We neither rerun the excluded relaxations nor infer a cutoff for the unresolved one.

**What would close the gap.** Each item is formulated so that it can be checked.

- **(a) An $\mathbb F_5^2$-specific input.** By Corollary 2.2, a no-SIC proof must use some property that separates $\mathbb F_5^2$ from $\mathbb Z_{25}$, combined with the port identities. Candidates:
  - the 156 order-5 line distributions $\pi_z$ (each with $\sum\pi_z^2=3/13$ in the SIC case);
  - the transitive $Sp(4,5)$ action on lines and Lagrangians;
  - the prime $13\mid|Sp(4,5)|$, as used in §3;
  - the fact that $\varphi$ is not an extended Clifford relabelling (§1).

  No constraint mixing these has been found.
- **(b) Effective separation.**
  - Qualitative non-existence of a SIC, together with compactness of the unit sphere, would already give *some* global $L>1/13$, though not an explicit one.
  - An explicit rational $L$ requires an effective global separation bound for $D(\psi)$ (c11 §6) over the real normalized domain, or a complete validated cover.
  - A local Łojasiewicz inequality stated relative to the zero locus $\{P=1/13\}$ cannot by itself certify separation once that real locus is empty.
  - c11 Theorem 6.3 obtains its explicit gap on a subclass by a cyclotomic norm argument, not a Łojasiewicz one.
- **(c) A rigorous interval cover** of $\mathbb{CP}^{24}$ for $P-1/13$ (48 real dimensions). This is infeasible with the current tools.

**Most promising next step.** Run the §3 certificate on the order-5 eigenspaces of dimension $\le5$, after first establishing a complete list of conjugacy classes and lifts. Excluding order 5 and the fixed-point-free order-3 class would show that every $\mathbb Z_5^2$ SIC fiducial has trivial Clifford stabilizer. That would still not be a no-SIC proof.

For comparison: in the ordinary cyclic SIC catalogue, every known fiducial in dimension $d>3$ has *an* order-3 Clifford symmetry. Scott (arXiv:1703.03993, §2) distinguishes canonical Zauner symmetry from a second order-3 class and lists exceptions to the former, e.g. $12b$. That catalogue imposes no requirement on elementary-abelian fiducials.

---

## Files and replay

Run from `research/two-ququint-sre`:

| script | output | what it shows | arithmetic |
|---|---|---|---|
| `py analysis\aletheia_c12-no-sic_symcert.py` | `analysis\aletheia_c12-no-sic_symcert.out` (replay: `.review1.out`) | Theorem 3.1 certificate (about 26 s), plus the order-5 exploration (no claim except via Lemma 5.1; about 20 s; skip with `--no-order5`) | exact over $\mathbb F_{131}$ |
| `py analysis\aletheia_c12-no-sic_wigner.py` | `analysis\aletheia_c12-no-sic_wigner.out` | sanity checks for §0, §1 and §4 | float, no claim |
| `py analysis\aletheia_c12-no-sic_barrier.py` | `analysis\aletheia_c12-no-sic_barrier.out`, `analysis\aletheia_c12-no-sic_barrier_z25_fiducial.npy` | Part A: exact $\mathbb Z_3$ check, now in exact $\mathbb Q(\omega)$ arithmetic (Fractions; draft 1 used `nsimplify`). Part B: $\mathbb Z_{25}$ diagnostic | Part A exact; Part B float, no claim |
