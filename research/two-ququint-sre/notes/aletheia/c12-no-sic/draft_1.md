# Round c12 — non-existence of a $\mathbb Z_5^2$-covariant SIC: draft 1 (generator)

**Status.**

| claim | type | status |
|---|---|---|
| No $\mathbb Z_5^2$ SIC fiducial exists / global $L>1/13$ | goal | **NOT proved.** The best proven global bound is still $P\ge 1/13$. |
| Theorem 1.3: Wigner-squaring, $\operatorname{tr}(QR_{(a,2b)})=\langle\psi|R_{(a,b)}|\psi\rangle^2$, $P=\frac1{25}\sum_wt_w^4$, $Q$ is Wigner-nonnegative | global identity | proved (pen and paper; float sanity check) |
| Theorem 2.1 / Corollary 2.2: barrier — the port self-consistency package holds verbatim for every odd abelian group, including $\mathbb Z_3,\mathbb Z_5,\mathbb Z_7$ where SICs exist exactly | meta-result | proved ($\mathbb Z_3$ checked in exact arithmetic; $\mathbb Z_5,\mathbb Z_7$ from the literature). $\mathbb Z_{25}$ is an illustration only (literature numerics plus our float reproduction). |
| Theorem 3.1: no SIC fiducial has a Clifford symmetry of order 13 | **subclass** | proved; exact certificate modulo $\ell=131$ |
| Corollary 3.6: the unitary Clifford stabilizer of a putative fiducial has order $3^a5^b$ ($a\le2$, $b\le4$), and its 3-elements are fixed-point free | **subclass** structure | proved, combining Theorem 3.1 with round 8 |
| Proposition 4.1: iterated ports carry no information in the SIC case | negative remark | proved |
| Order-5 symmetries, fixed-point-free order-3 symmetries, trivial stabilizer | gap | open; §5 gives the costs |

Conventions are those of `notes/aletheia/c11-global-gap/draft_2.md` (cited as **c11**), with the corrections of `review_2.md`. In particular:

- $V=\mathbb F_5^2$ and $A_{u,v}=T_uM_v$, so that $A_zA_{z'}=\omega^{b\cdot a'}A_{z+z'}$ for $z=(a,b)$.
- $c(z)=\langle\psi|A_z|\psi\rangle$, $q=|c|^2$ and $P=\frac1{25}\sum_zq(z)^2$.
- $\xi(s,d)=\psi(s+d)\psi(s-d)$, with sum port $Q(s,s')=\sum_d\xi(s,d)\overline{\xi(s',d)}$.
- c11 Theorem 1.2 states $\operatorname{tr}(QA_{u,v})=c(u,3v)^2$.
- We write $3=1/2$ in $\mathbb F_5$.

---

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

- **Relation to existing work.** Theorem 1.3 is a phase-space form of c11 Theorem 1.2. It is closely related to the quantum convolution of Bu–Gu–Jaffe (arXiv:2306.09292, §IV), whose convolution of a state with itself has the squared characteristic function. No novelty is claimed beyond the explicit Wigner form and its use below.
- **$\varphi$ is not a Clifford relabelling.** $\varphi$ multiplies the symplectic form by $2$, which is a non-square in $\mathbb F_5$. A unitary Clifford acts on labels with multiplier $1$ and an antiunitary one with multiplier $-1=4$; both are squares. So the "squaring map" $\psi\mapsto\Pi$ intertwines the two phase spaces only through a non-Clifford similitude. The barrier below shows that this twist, too, is present for every odd group, so it does not distinguish $\mathbb F_5^2$.
- **Nonnegativity gives no contradiction.** In the SIC case $\Pi/13$ is a rank-13 projector, normalized, with nonnegative Wigner function. The same holds for $\Pi_0/13$ with $\Pi_0=(I+R)/2$: $\operatorname{tr}(\Pi_0R_w)=\frac12(1+\operatorname{tr}RR_w)=\frac12(1+25\delta_{w,0})\ge0$. As already noted in c11 §5, $\Pi_0$ is not a SIC port (c11 Corollary 5.2), but it shows that nonnegativity and rank alone cannot exclude a SIC.
- *Float sanity check* (`analysis/aletheia_c12-no-sic_wigner.out`, not a proof): (P1)–(P3), Theorem 1.3 and item (2) agree to about $10^{-15}$ for Alltop and for three random states.

---

## 2. A barrier: the port formalism is blind to the group

Let $G$ be any finite abelian group of odd order $n$ and $\hat G$ its character group. Set $A_{u,\chi}=T_u M_\chi$ on $\mathbb C^G$, $c(z)=\langle\psi|A_z|\psi\rangle$, and $P_G=\frac1n\sum_{z\in G\times\hat G}|c(z)|^2$. Use the beam splitter $C|x,y\rangle=|\frac{x+y}2,\frac{x-y}2\rangle$, the ports $\xi,Q,B$ defined as in c11, the even space $E$ (functions with $f(-d)=f(d)$), and $R|x\rangle=|-x\rangle$.

**Theorem 2.1.** For every such $G$, the following hold verbatim, with $13$ replaced by $m=(n+1)/2$, $25$ by $n$, and $3$ by $2^{-1}\in\mathbb Z/n$:

- c11 Lemma 1.1 and Theorem 1.2, including $\operatorname{tr}(QA_{u,\chi})=c(u,\chi^{1/2})^2$;
- $\dim E=m$ and $P_G\ge 1/m$;
- equality $P_G=1/m$ holds iff $|c(z)|^2=\frac1{n+1}$ for all $z\ne0$, i.e. iff $\psi$ is a $G$-covariant SIC fiducial;
- c11 Theorem 5.1: in the equality case $\Pi=mQ$ is a rank-$m$ projector with $\operatorname{tr}(\Pi A_{u,\chi})=m\,c(u,\chi^{1/2})^2$;
- Lemmas 1.1–1.2 and Theorem 1.3 of this note.

*Proof.* Each proof cited uses only the following facts:

- (i) $2$ is invertible in $G$, which is used for the substitution $x=s+d$, $y=s-d$ and for $\chi\mapsto\chi^{1/2}$;
- (ii) $x\mapsto-x$ fixes only $0$, so $\dim E=(n+1)/2$ and $\operatorname{tr}R=1$;
- (iii) the Weyl–Parseval identity $\sum_z|c(z)|^2=n$ and the variance identity, which hold for every finite abelian group;
- (iv) the rank–purity inequality $\operatorname{tr}X^2\ge 1/\operatorname{rank}X$.

No step uses the exponent of $G$, the field structure of $\mathbb F_5$, or the size of the Clifford group. $\square$

**Corollary 2.2 (barrier).** Let $\mathcal S$ be a statement about a state $\psi$ and its ports that is formulated uniformly in $G$ and is proved using only the facts (i)–(iv) above. Then $\mathcal S$ also holds for $G=\mathbb Z_3$, $\mathbb Z_5$ and $\mathbb Z_7$, where $G$-covariant SICs exist exactly:

- Zauner, *Quantendesigns* (PhD thesis, Vienna 1999), for $d=3$ and $d=5$;
- Appleby, J. Math. Phys. 46 (2005) 052107, for $d=7$;
- for $\mathbb Z_3$ the fiducial $\psi=(0,1,-1)/\sqrt2$ is checked in exact arithmetic in `analysis/aletheia_c12-no-sic_barrier.out`, Part A. There $q(z)=1/4$ for $z\ne0$, $P=1/2=1/m$, $\Pi=2Q$ is a rank-2 idempotent, and both Theorem 1.2 and Theorem 1.3 hold at every point.

Hence such an $\mathcal S$ cannot contradict the existence of a SIC. In particular, the following cannot by themselves yield a no-SIC proof:

- iterating the beam splitter;
- the squaring link $\operatorname{tr}(\Pi A)=13c^2$;
- Wigner squaring;
- the rank-13 projector property;
- the $13/12$ parity split, whose general form is $m/(m-1)$.

An argument for $\mathbb F_5^2$ must use at least one property that the cyclic groups lack.

*Illustration with the same numbers (not a proof).* $G=\mathbb Z_{25}$ has $n=25$ and $m=13$, exactly as for $\mathbb F_5^2$, and Weyl–Heisenberg SICs in $d=25$ are known numerically (Scott–Grassl, J. Math. Phys. 51 (2010) 042203, arXiv:0910.5784). Dimension 25 is not on the list of exact solutions in Fuchs–Hoang–Stacey, *The SIC question: history and state of play*, Axioms 6 (2017) 21, arXiv:1703.07901, so we use it only as an illustration. Our float reproduction (`…_barrier.out`, Part B, search in the Zauner eigenspaces of dimensions 9, 8 and 8) gives:

- $\max_{z\ne0}|q(z)-1/26|=3.0\times10^{-10}$;
- 13 port eigenvalues equal to $1/13$ to within $10^{-9}$;
- $\|(13Q)^2-13Q\|_{\max}=7.6\times10^{-10}$.

So the putative $\mathbb F_5^2$ object of c11 Theorem 5.1 has a (numerically) existing twin in $\mathbb Z_{25}$ with all the same port data.

**What distinguishes $\mathbb F_5^2$.**

1. **Exponent 5.** Every nonzero $z$ generates a line $\langle z\rangle$; there are 156 lines. $A_z$ has order 5 and its eigenbasis gives a 5-outcome distribution $\pi_z$ with $\hat\pi_z(k)=c(kz)$. In the SIC case each of the 156 distributions has a flat Fourier modulus, so $\sum_j\pi_z(j)^2=\frac15(1+\frac4{26})=\frac3{13}$. $\mathbb Z_{25}$ also has order-5 subgroups, but its order-25 elements give 25-outcome distributions instead.
2. **The Clifford group.** $Sp(4,\mathbb F_5)$ has order $9\,360\,000$, against $|SL(2,\mathbb Z_{25})|=25^3(1-5^{-2})=15\,000$. It acts transitively on the 156 Lagrangian planes, and for each such plane the SIC case forces the collision probability $s_L=\frac1{25}\sum_{z\in L}q(z)=\frac1{25}(1+\frac{24}{26})=\frac1{13}$.

Section 3 exploits feature 2 to exclude one symmetry class.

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

**Lemma 3.5 (reduction).** Let $\lambda\in\mathbb Z[\omega]$ with $\Phi_g^{13}=\lambda I$, so $\phi(\lambda)=70$. Fix a root $\mu_0\in\mathbb C$ of $X^{13}=\lambda$. Then there is a prime $\mathfrak P$ of $\mathcal O=\mathbb Z[\zeta_{65},\mu_0]$, with residue field $\mathbb F_\ell$, extending $\phi$.

Its local ring $\mathcal O_{\mathfrak P}$ contains $1/13$ and $1/\mu_0$, and hence contains the entries of the 13 eigenprojectors
$$P_k=\frac1{13}\sum_{i=0}^{12}\big(\mu_0^{-1}\zeta_{13}^{-k}\Phi_g\big)^i,\qquad k=0,\dots,12 .$$
Their reductions are the eigenprojectors computed by the script for some root $m$ of $X^{13}=70$ in $\mathbb F_\ell$, up to the labelling $k$.

$\operatorname{rank}_{\mathbb C}P_k=\operatorname{tr}P_k$, and this integer in $[0,25]$ equals $\operatorname{tr}\phi(P_k)\bmod\ell$. A subset of columns of $P_k$ whose reduction is linearly independent is linearly independent over $\mathbb C$.

*Proof.*

1. **Existence of $\mathfrak P$.** $\mathcal O$ is integral over $\mathbb Z[\zeta_{65}]$, so the kernel of $\phi$ on $\mathbb Z[\zeta_{65}]$ has a prime of $\mathcal O$ lying over it (lying-over theorem; Atiyah–Macdonald, Theorem 5.10). In the residue field $\mu_0$ maps to a root of $X^{13}-70$, which splits in $\mathbb F_\ell$. Hence the residue field is $\mathbb F_\ell$.
2. **Units.** $13$ and $\mu_0$ are units in $\mathcal O_{\mathfrak P}$, because $\ell\ne13$ and $\mu_0^{13}=\lambda\mapsto70\ne0$.
3. **The $P_k$.** Since $\Phi_g=\kappa U_g$ and $\Phi_g^{13}=\lambda I$, the eigenvalues of $\Phi_g$ are $\mu_0\zeta_{13}^k$. Lagrange interpolation gives the $P_k$, which are the orthogonal spectral projectors of the unitary $U_g$. Changing $m$ to another root only permutes $k$.
4. **Rank equals trace.** For a projector, the rank equals the trace. The trace of an idempotent over $\mathbb F_\ell$ with $\ell>25$ is its rank. So the integer $\operatorname{tr}P_k\in[0,25]$ equals the rank of $\phi(P_k)$.
5. **Independence.** A nonzero minor mod $\mathfrak P$ is nonzero in $\mathcal O_{\mathfrak P}\subset\mathbb C$. $\square$

The script finds twelve eigenspaces of dimension 2 and one of dimension 1.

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

- Rank deficiency mod $\ell$ would not have been a valid conclusion; only full rank certifies.
- Degree $e=2$ was needed: at $e=0,1$ the linear spans are consistent.
- Runtime is about 26 s, single-threaded, in pure-integer arithmetic.

**Corollary 3.6 (structure of a putative fiducial's symmetry group).** Let $\psi$ be a $\mathbb Z_5^2$ SIC fiducial. Then $|\operatorname{Stab}(\psi)|=3^a5^b$ with $a\le2$ and $b\le4$, and every element of order 3 in $\operatorname{Stab}(\psi)$ has a symplectic part without nonzero fixed vectors.

*Proof.*

1. By Lemma 3.2, $|\operatorname{Stab}(\psi)|$ divides $2^7\cdot3^2\cdot5^4\cdot13$.
2. Round 8 §2 (`notes/teams/algebraic/round8.md`) excludes every nontrivial even-order projective unitary symmetry of a $d=25$ SIC: an involution $U$ would have $|\operatorname{tr}U|\ge25$, by irrationality of $\sqrt{26}$. So $|\operatorname{Stab}|$ is odd.
3. Theorem 3.1 removes the factor 13.
4. Round 8 §3 excludes an order-3 symmetry with a nonzero fixed space: the marginal on the fixed plane would have rank at most 2, but must have purity $5/13<1/2$. $\square$

---

## 4. The suggested self-consistency routes: what they give

**Proposition 4.1 (iterated ports are automatically full rank).** For any $\sigma$, $\operatorname{tr}(\mathcal Q(\sigma)A_{u,v})=\operatorname{tr}(\sigma A_{u,3v})^2$.

In the SIC case let $Y_1=Q=\Pi/13$ and $Y_{k+1}=\mathcal Q(Y_k)$. Then:

- $|\operatorname{tr}(Y_2A_z)|=|c(z')|^4=1/676$ for $z\ne0$, where $z'=(u,4v)$;
- the spectrum of $Y_2$ lies in $\big[\frac1{25}(1-\frac{624}{676}),\frac1{25}(1+\frac{624}{676})\big]$, so $Y_2\succ0$ has full rank;
- the same holds for all $Y_k$ with $k\ge2$, with ever smaller Weyl coefficients.

*Proof.* By c11 Lemma 1.1, $A_{u,v}\otimes I=C(A_{u,v/2}\otimes A_{u,v/2})C^\dagger$, so
$$\operatorname{tr}(\mathcal Q(\sigma)A_{u,v})=\operatorname{tr}\big((\sigma\otimes\sigma)(A_{u,3v}\otimes A_{u,3v})\big).$$
For $\sigma=Q$, c11 Theorem 1.2 gives $\operatorname{tr}(QA_{u,3v})=c(u,9v)^2=c(u,4v)^2$, so $\operatorname{tr}(Y_2A_{u,v})=c(u,4v)^4$, whose modulus is $26^{-2}$ when $z\ne0$. Inductively, $\operatorname{tr}(Y_kA_z)$ has modulus $26^{-2^{k-1}}$ for $z\ne0$. Expand $Y_2=\frac1{25}\sum_z\operatorname{tr}(Y_2A_z^\dagger)A_z$ and bound the $z\ne0$ part in operator norm by $\frac{624}{25\cdot676}$. $\square$

So the beam-splitter iteration produces no new rigid object: only the first port, $\Pi$, is a projector. *Float sanity check:* `…_wigner.out` reports the spectrum of $\mathcal Q(Q)$ for Alltop and random states, all positive definite.

**The 13/12 parity split.** By Theorem 1.3, $\operatorname{tr}(\Pi R_{\varphi(w)})=13t_w^2\in[0,13]$. The value 13 is attained iff $\Pi$ equals the $+1$ eigenprojector of $R_{\varphi(w)}$, which is Clifford-equivalent to $\Pi_0$ and excluded by c11 Corollary 5.2. Equivalently, $t_w=\pm1$, so $\psi$ is a parity eigenvector, which round 8 §2 excludes. Otherwise the split is consistent: $\sum_w\operatorname{tr}(\Pi R_w)^2=25\operatorname{tr}\Pi^2=325=169\sum t^4$ simply restates Theorem 1.3(3).

**Stabilizer Parseval and convolution bounds.** In the SIC case:

- $s_L=1/13$ for all 156 Lagrangians $L$ (§2), which lies inside the window $(1/25,37/325)$ of c11 Theorem 2.3;
- $(p_L*p_L)(y)\le1/13$ and $\sum_y(p_L*p_L)(y)^2=7/169$ (c11 Theorem 5.1(3)).

These conditions are jointly satisfiable by distributions. For example, take 7 points of mass $1/13$ and spread the remaining $6/13$ evenly over 18 points; the sum of squares is then $7/169+18\cdot(1/39)^2>7/169$, and interpolating toward the uniform distribution (sum of squares $1/25<7/169$) meets $7/169$ exactly. So no contradiction arises from these marginal constraints alone, without further structure.

**Counting mod small primes.** Nothing forces the overlaps $\sqrt{26}\,c(z)$ of a putative fiducial to be algebraic integers in a field fixed in advance. For cyclic SICs the overlap fields are observed to be large ray class fields over $\mathbb Q(\sqrt{(d-3)(d+1)})$ (Appleby–Flammia–McConnell–Yard, Found. Phys. 47 (2017) 1042, context only). Hence no counting argument modulo a prime is available. c11 Theorem 6.2 applies only to cyclotomic alphabets.

---

## 5. Exact gap analysis

**Proved this round:**

- Theorem 1.3, a global identity;
- Theorem 2.1 and Corollary 2.2, a barrier;
- Theorem 3.1, exact, for a subclass;
- Corollary 3.6, for a subclass;
- Proposition 4.1.

**Not proved:** non-existence of a $\mathbb Z_5^2$ SIC, and any global $L>1/13$.

**Remaining symmetry cases.** By Corollary 3.6, a fiducial must have one of the following.

1. **A symmetry of order 5.** Its symplectic part is unipotent and nontrivial. Exploratory data, computed exactly mod 131 in `…_symcert.out` but not claimed as an exclusion, lists the eigenspace dimensions over all lifts $D_vU_g$, with $v\in\mathbb F_5^4/\operatorname{im}(g-I)$:

   | type | lifts | eigenspace dimensions |
   |---|---|---|
   | transvections (three representatives) | 125 each | $(10,10,5,0,0)$ for one lift; $(5,5,5,5,5)$ for the other 124 |
   | $\operatorname{rank}(g-I)=2$, $(g-I)^2=0$ | 25 | $(9,4,4,4,4)$ for one lift; $(5,5,5,5,5)$ for 24 |
   | regular unipotent | 5 | $(6,6,5,4,4)$ for one lift; the other 4 were not computed, because the scalar $\Phi^5$ is not a 5th power in $\mathbb F_{131}$ and an extension field is needed |

   The linearization of §3 in an $r$-dimensional eigenspace at bidegree $(D,D)$ has $\binom{r+D-1}{D}^2$ columns, for example:

   | $r$ | $D=4$ | $D=5$ |
   |---|---|---|
   | 4 | 1225 | 3136 |
   | 5 | 4900 | 15876 |
   | 9 | about $2.45\times10^5$ | — |
   | 10 | about $5.1\times10^5$ | — |

   The required $D$ is unknown, and $D=4$ was already needed for $r=2$. Dimensions $r\le5$ are within reach of a dedicated modular rank computation, using numpy or a sparse elimination over $\mathbb F_\ell$. However, there are several hundred (lift, eigenspace) pairs before reduction by centralizers, which has not been done. Dimensions 9 and 10 are not within reach this way.
2. **A fixed-point-free symmetry of order 3.** The eigenspace dimensions are $(9,8,8)$. Round 8 §4 found the quartic linear screen consistent. Any higher-degree screen in a 9-dimensional eigenspace already has $\binom{12}{4}^2\approx2.45\times10^5$ columns at bidegree $(4,4)$, which is infeasible with the present tools.
3. **A trivial stabilizer.** Nothing reduces the problem; this is the generic case. The full system has 25 complex unknowns, and by c11 and `notes/dead_ends.md` all degree-$\le14$ certificates of the global kind are useless.

**What would close the gap.** These are formulated so that each is checkable.

- (a) **An $\mathbb F_5^2$-specific identity.** Corollary 2.2 shows that a no-SIC proof must use something false for $\mathbb Z_p$, $p\in\{3,5,7\}$. Natural candidates are the 156 order-5 line distributions $\pi_z$ together with the transitive $Sp(4,5)$ action on lines. In the SIC case every $\pi_z$ has $\sum\pi_z^2=3/13$, and two lines $\langle z\rangle,\langle z'\rangle$ with $[z,z']\ne0$ generate a Heisenberg subgroup acting irreducibly on a 5-dimensional factor. No constraint mixing these has been found.
- (b) **An effective Łojasiewicz inequality** for the variety $\{P=1/13\}$ in a neighbourhood of each critical point. Combined with (a), this would convert qualitative non-existence into a global $L>1/13$, as c11 Theorem 6.3 does on a subclass.
- (c) **A rigorous interval cover** of $\mathbb{CP}^{24}$ for $P-1/13$. This is infeasible with the current tools (dimension 48 real).

**Most promising next step.** Run the §3 certificate on the order-5 eigenspaces of dimension $\le5$. A complete exclusion of order 5, together with the fixed-point-free order-3 class, would show that every $\mathbb Z_5^2$ SIC fiducial has a trivial Clifford stabilizer. That would be a sharp structural contrast with every known Weyl–Heisenberg SIC, all of which have an order-3 Zauner symmetry, but it would still not be a no-SIC proof.

---

## Files and replay

Run from `research/two-ququint-sre`:

| script | output | what it shows | arithmetic |
|---|---|---|---|
| `py analysis\aletheia_c12-no-sic_symcert.py` | `analysis\aletheia_c12-no-sic_symcert.out` | Theorem 3.1 certificate (about 26 s), plus order-5 exploration (no claim; about 20 s; skip with `--no-order5`) | exact over $\mathbb F_{131}$ |
| `py analysis\aletheia_c12-no-sic_wigner.py` | `analysis\aletheia_c12-no-sic_wigner.out` | sanity checks for §0, §1 and §4 | float, no claim |
| `py analysis\aletheia_c12-no-sic_barrier.py` | `analysis\aletheia_c12-no-sic_barrier.out`, `analysis\aletheia_c12-no-sic_barrier_z25_fiducial.npy` | Part A: exact $\mathbb Z_3$ check. Part B: $\mathbb Z_{25}$ illustration | Part A exact (sympy); Part B float, no claim |
