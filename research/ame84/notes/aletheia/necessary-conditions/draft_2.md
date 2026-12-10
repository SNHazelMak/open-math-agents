# Necessary conditions on AME(8,4) states — draft 2 (Aletheia reviser)

**Status.** This draft proves several necessary conditions on AME(8,4) states and one rigorous *negative* result about
symmetric ansätze. Nothing here decides whether AME(8,4) exists, and nothing here claims existence or non-existence.

- **Theorem 1** (unchanged from draft 1) is a cycle-type obstruction for plain party-permutation symmetries. It
  excludes $S_8$, $A_8$, PGL(2,7), AGL(3,2), $D_8$ and every transposition/3-cycle/... ansatz. It does **not** exclude
  plain PSL(2,7), AGL(1,8), AΓL(1,8) or the regular groups of order 8.
- **Theorem 2** (corrected) bounds the overlap of an AME(8,4) state with any **unit** product vector by $7/2560$
  (in general $\le\frac{7}{2560}\|\varphi\|^2$). Consequently every AME(8,4) state has at least $512=2\cdot4^4$ nonzero
  coefficients in every local **orthonormal** product basis. The value $7/2560$ is sharp for the *mixed-state
  relaxation* (all 4-marginals maximally mixed); whether a pure AME(8,4) state can reach it is open.
- **New §3** examines the single-cut conditions left open by review 1, including cut-*swapping* group elements. Lemma 3.1
  gives the exact one-element condition. Lemma 3.2 and Proposition 3.3 show, rigorously and with computer
  assistance, that for plain PSL(2,7), AGL(1,8) (all seven characters), AΓL(1,8) and the regular order-8 groups,
  **no obstruction can come from any single cut together with its full stabiliser.** So a non-existence proof for
  these ansätze must couple several cuts. This is an honest "no new condition" for direction (ii), now with proof.

### Changes from draft 1 (review 1 issue → fix)

| issue | fix |
|---|---|
| 1 (wrong: unnormalised product vectors) | Theorem 2 and Prop. 2.1, Cor. 2.2, 2.3, 2.6 now state unit product vectors and orthonormal product bases; general form carries $\|\varphi\|^2$; "sharp" qualified as mixed-state sharpness |
| 2 (character argument ignored cut swaps) | §4.1 claims of draft 1 retracted. New §3: Lemma 3.1 (swap condition $AM^T=\chi M$, exact parity criterion), Lemma 3.2 (polar closure), Prop. 3.3 (exact mod-$p$ rank computation). The "240 times weaker" remark is removed |
| 3 (SDP PSD only floating point) | r6s3 feasibility now stated as *numerical* (exact affine equations, 50-digit floating-point PSD); no result here depends on it. Gap wording about quadratic constraints/35 cuts softened |
| 4 (AME(6,2) attainment numerical) | exact proof (Prop. 2.1(c)), checked symbolically in `exact.py` part (1); exact support-16 witness, part (2) |
| 5 (r5s2 reduction, comparisons) | two-coset reduction spelled out; Bush/divisibility, Bernal §2 Thms 1–2, conditional Rao bound 304 and Peled–Yadin–Yehudayoff cited correctly |
| 6 (projector bound) | Cor. 2.6 now proves $\langle a\vert\Pi\vert a\rangle\le 7/640$ for the code projector, with certificate $g(k)=k(k-2)(k-3)/140$ |
| 7 (numerics in perm script) | part (A) now computes multiplicities exactly from orbits of words; part (D) labelled numerical; Remark 1.6 proved by hand |
| 8 (precision) | $19/35$ exact; semidirect product; antiunitary step explicit; "22 solutions of the pointwise moment equations" |
| 9 (wrong: $(4,d)$ row) | replaced by $(4,d\ge3)$, with exact LP witnesses |

**Scripts** (all deterministic, single BLAS thread, all end with `ALL CHECKS PASSED`; outputs saved as `.out` next to them):

- `analysis/aletheia_necessary-conditions_perm.py` — §1 (part (A) now exact; part (D) numerical sanity only).
- `analysis/aletheia_necessary-conditions_overlap.py` — §2 exact LPs (unchanged; part (C) is a numerical sanity check).
- `analysis/aletheia_necessary-conditions_exact.py` — new: exact replacements for review 1 issues 4, 6, 8, 9 and Lemma 3.1 multiplicities (needs `sympy`).
- `analysis/aletheia_necessary-conditions_cutrank.py` — new: Prop. 3.3 (exact arithmetic mod a prime, about 1 CPU-minute).

**Notation.**

- $\psi\in(\mathbb C^d)^{\otimes n}$ is a unit vector and $n=2m$. "AME" means $\rho_T=\mathrm{tr}_{T^c}|\psi\rangle\langle\psi|=d^{-|T|}I$ for every $|T|\le m$.
- For an $m$-set $S$ with fixed orderings of $S$ and $S^c$, write $\psi=\sum_{a,c}M^S_{ac}|a\rangle_S|c\rangle_{S^c}$ and $F_S(\psi)=M^S$. Then $\rho_S=M^SM^{S\dagger}$, so AME is equivalent to $M^S=d^{-m/2}U_S$ with $U_S$ unitary, for all $\binom nm/2$ cuts.
- For $\pi\in S_n$, $P_\pi(v_1\otimes\cdots\otimes v_n)=v_{\pi^{-1}(1)}\otimes\cdots\otimes v_{\pi^{-1}(n)}$; it maps site $j$ to site $\pi(j)$.
- $c(\sigma)$ is the number of cycles of $\sigma$, counting fixed points.
- "Product vector" $\varphi=\varphi_1\otimes\cdots\otimes\varphi_n$; **"unit product vector" means $\|\varphi_i\|=1$ for all $i$.**
- For AME(8,4): $n=8$, $d=4$, $m=4$, 35 cuts.

---

## 1. Theorem 1: cycle-type obstruction for plain permutation symmetries

**Lemma 1.1 (one cut, side-preserving element).** Let $\psi$ be AME$(2m,d)$ and $g=(V_1\otimes\cdots\otimes V_n)P_\pi$
with $V_i$ unitary, $g\psi=\chi\psi$, $|\chi|=1$. If $\pi(S)=S$ for an $m$-set $S$, write $g=X\otimes Y$ on
$\mathcal H_S\otimes\mathcal H_{S^c}$ with $X=(\bigotimes_{i\in S}V_i)P_{\pi|_S}$, $Y$ likewise. Then
$\operatorname{spec}(X)=\chi\cdot\overline{\operatorname{spec}(Y)}$ as multisets.

*Proof.* (1) Since $\pi(S)=S$, $P_\pi=P_{\pi|_S}\otimes P_{\pi|_{S^c}}$. (2) $(X\otimes Y)\psi$ has coefficient matrix
$XMY^T$, so $XMY^T=\chi M$ with $M=d^{-m/2}U_S$ invertible. (3) Hence $X=\chi M(Y^T)^{-1}M^{-1}$ is similar to
$\chi(Y^T)^{-1}=\chi\bar Y$ ($Y$ unitary). (4) $\operatorname{spec}\bar Y=\overline{\operatorname{spec}Y}$. $\square$

**Lemma 1.2.** If permutations $\sigma,\tau$ satisfy $c(\sigma^s)=c(\tau^s)$ for all $s\ge1$, they have the same cycle type.

*Proof.* With $m_\ell$ = number of $\ell$-cycles, $c(\sigma^s)=\sum_\ell m_\ell\gcd(\ell,s)=\sum_{e\mid s}\varphi(e)G(e)$,
where $G(e)=\sum_{e\mid\ell}m_\ell$ (using $\gcd(\ell,s)=\sum_{e\mid\ell,e\mid s}\varphi(e)$). Möbius inversion over
divisors of $s$ gives $\varphi(s)G(s)$, hence $G(s)$, for every $s$; then $m_\ell=\sum_{k\ge1}\mu(k)G(k\ell)$ (finite
sum). $\square$

**Theorem 1.** Let $\psi$ be AME$(2m,d)$, $d\ge2$, with $P_\pi\psi=\chi\psi$. For every $s\ge1$ and every $m$-set $S$ with
$\pi^s(S)=S$: $\chi^s=1$, and $\pi^s|_S$, $\pi^s|_{S^c}$ have the same cycle type.

*Proof.* $P_{\pi^s}\psi=\chi^s\psi$, so take $s=1$. Lemma 1.1 with $V_i=I$: $X,Y$ are real permutation matrices, so
$\operatorname{spec}X=\chi\operatorname{spec}Y$ and $\mathrm{tr}X^k=\chi^k\mathrm{tr}Y^k$. Since $\mathrm{tr}P_\sigma=d^{c(\sigma)}>0$,
$k=1$ gives $\chi=d^{c(\pi|_S)-c(\pi|_{S^c})}>0$, so $\chi=1$. Then $d^{c(\pi^k|_S)}=d^{c(\pi^k|_{S^c})}$ for all $k$;
as $d\ge2$ the cycle counts agree and Lemma 1.2 applies. $\square$

Script part (A) checks the underlying spectral fact exhaustively for $k=4$ tensor factors, $d=4$: for all $24\times24$
pairs, $\operatorname{spec}P(\sigma)=c\operatorname{spec}P(\tau)$ iff $c=1$ and $\sigma\sim\tau$ (0 violations). **The
multiplicities are now computed exactly**: on the span of a $\langle\sigma\rangle$-orbit of computational words of length
$\ell$, $P_\sigma$ is an $\ell$-cycle with eigenvalues $e^{2\pi ij/\ell}$, $0\le j<\ell$, each once. (E.g. type $(2,2)$:
$\{+1:136,-1:120\}$.) Theorem 1's proof does not use this check.

**Corollary 1.3 (classification for $n=8$).** Call $\pi\in S_8$ *admissible* if every power passes the test of Theorem 1.
Exactly 8 of the 22 cycle types are admissible:
$$1^8,\quad 2^4,\quad 1^23^2,\quad 4^2,\quad 2\,6,\quad 1^35,\quad 1\,7,\quad 8.$$
Witnesses (script part (B)):
- direct cut failures: $2\,1^6$ ($S\supset$ the 2-cycle); $2^21^4$ ($S$ = both 2-cycles: $2^2$ vs $1^4$); $2^31^2$ ($2^2$ vs $2\,1^2$); $3\,1^5$, $3\,2\,1^3$, $3\,2^2\,1$ ($S$ = 3-cycle + fixed point, or the two 2-cycles); $4\,1^4$, $4\,2\,1^2$, $4\,2^2$, $4\,3\,1$ ($S$ = the 4-cycle);
- through a power: $1^26$ (cube $1^22^3$); $2\,3^2$ (cube $2\,1^6$); $1\,2\,5$, $3\,5$ (fifth power $2\,1^6$ resp. $3\,1^5$).

$\chi(\pi)=1$ is forced for types $2^4$, $1^23^2$, $4^2$ (they fix a 4-set) and $2\,6$ ($\chi^2=\chi(\pi^2)=1$ and
$\chi^3=\chi(\pi^3)=1$ since $\pi^2,\pi^3$ have types $1^23^2$, $2^4$). For an 8-cycle $\chi^2=\chi(\pi^2)=1$
($\pi^2$ of type $4^2$), so $\chi=\pm1$.

**Corollary 1.4 (groups, plain action; script part (C)).** If an AME(8,$d$) state is $G$-invariant up to a character,
every element of $G$ has an admissible type.

| group (on 8 points) | order | verdict | witness / note |
|---|---|---|---|
| $S_8$, $A_8$ | 40320, 20160 | **excluded** | transposition; 3-cycle |
| PGL(2,7) | 336 | **excluded** | element of type $1^26$ |
| AGL(3,2) | 1344 | **excluded** | transvection, type $1^42^2$ |
| $D_8$ (octagon) | 16 | **excluded** | reflection through two vertices, type $1^22^3$ |
| any group containing a single pair swap | — | **excluded** | type $2\,1^6$ |
| PSL(2,7) | 168 | not excluded | types $1^8,2^4,1^23^2,4^2,1\,7$; simple, so $\chi$ trivial; invariant subspace dim 516 |
| AΓL(1,8) | 168 | not excluded | also type $2\,6$; $\chi$ trivial (abelianisation $\mathbb Z_3$ generated by the image of the Frobenius, which has type $1^23^2$); dim 496 |
| AGL(1,8) | 56 | not excluded | $\chi$ any of the 7 characters of $\mathbb Z_7$; dim 1216 for trivial $\chi$ |
| regular $\mathbb Z_8$, $\mathbb Z_4\times\mathbb Z_2$, $\mathbb Z_2^3$, $Q_8$, $D_4$ | 8 | not excluded | fixed-point-free, equal cycle lengths |

(Dimensions for trivial $\chi$ are Burnside averages $|G|^{-1}\sum_g4^{c(g)}$, computed exactly.) §3 shows that for the
"not excluded" rows no single-cut argument can exclude them either.

**Corollary 1.5 (ansatz pruning).** None of the following contains an AME(8,$d$) state:
- any subspace on which every vector is an eigenvector of $\mathrm{SWAP}_{ij}$, of $\mathrm{SWAP}_{ij}\mathrm{SWAP}_{kl}$, or of a cyclic permutation of 3 or 4 parties;
- the "Sym/Antisym per pair" parametrisation (it forces $\mathrm{SWAP}_{01}\psi=\pm\psi$); the product $(01)(23)(45)(67)$ (type $2^4$) remains allowed;
- any $S_4\wr S_2$-, $S_2\wr S_4$-, $D_8$-, PGL(2,7)- or AGL(3,2)-invariant subspace (up to characters);
- any state with an anti-unitary symmetry $KP_\pi\psi=\chi\psi$ ($K$ complex conjugation in the computational basis, $|\chi|=1$) such that $\pi^2$ is inadmissible. Indeed $K$ commutes with the real matrix $P_\pi$, so $(KP_\pi)^2=P_\pi KKP_\pi=P_{\pi^2}$, while $(KP_\pi)^2\psi=KP_\pi(\chi\psi)=\bar\chi\,KP_\pi\psi=\bar\chi\chi\psi=\psi$. So $P_{\pi^2}\psi=\psi$, contradicting Theorem 1.

For $n=6$ the same test excludes e.g. the transposition, while PSL(2,5) passes, consistent with the PSL(2,5)-invariant
AME(6,4) states found in round 1. Script part (D) is a *numerical* (floating-point, tolerance $10^{-9}$) sanity check on
explicit AME(4,3), AME(4,4), AME(6,2) states; no proof uses it.

**Remark 1.6 (twisted symmetries).** With nontrivial local action Lemma 1.1 is weaker. Example (exact): $d=4$,
$V=\mathrm{diag}(1,1,-1,-1)$, $g=V^{\otimes8}P_{(01)}$, $S=\{0,1,2,3\}$. $Y=V^{\otimes4}$ has spectrum $\{+1^{128},-1^{128}\}$.
$X=(V^{\otimes2}\mathrm{SWAP})\otimes V^{\otimes2}$: on words $(a,a)$, $V^{\otimes2}\mathrm{SWAP}$ has eigenvalue $v_a^2=1$
(4 times); on each pair $\{(a,b),(b,a)\}$, $a<b$, eigenvalues $\pm v_av_b$, i.e. $\{+1,-1\}$ (6 pairs). So
$V^{\otimes2}\mathrm{SWAP}$ has $\{+1^{10},-1^{6}\}$, and tensoring with $V^{\otimes2}$ ($\{+1^8,-1^8\}$) gives $\{+1^{128},-1^{128}\}$.
Thus $\operatorname{spec}X=\overline{\operatorname{spec}Y}$ with $\chi=1$: Lemma 1.1 does not exclude this twisted
transposition. (Script part (E) also checks the general necklace formula numerically.) Twisted families must be
checked case by case.

---

## 2. Theorem 2: product-overlap bound and support $\ge512$

**Theorem 2.** Let $\rho$ be any state on $(\mathbb C^4)^{\otimes8}$ all of whose 4-party marginals equal $I/256$ (e.g.
$\rho=|\psi\rangle\langle\psi|$ with $\psi$ AME(8,4)). For every product vector $\varphi=\varphi_1\otimes\cdots\otimes\varphi_8$,
$$\langle\varphi|\rho|\varphi\rangle\le\frac{7}{2560}\,\|\varphi\|^2 .$$
In particular $\langle\varphi|\rho|\varphi\rangle\le 7/2560$ for unit product vectors.

*Proof.* By homogeneity ($\varphi_i\mapsto\varphi_i/\|\varphi_i\|$; the zero vector is trivial) assume $\|\varphi_i\|=1$.
1. $\Pi_i=|\varphi_i\rangle\langle\varphi_i|$ (on site $i$) are commuting orthogonal projectors.
2. $N=\sum_i\Pi_i$ takes the value $k=\sum_i\varepsilon_i$ on the joint eigenvector where $\Pi_i=\varepsilon_i\in\{0,1\}$.
3. $k=8$ only on $\mathbb C\varphi$, so $|\varphi\rangle\langle\varphi|=\mathbf 1[N=8]$ (as $\|\varphi\|=1$).
4. $f(N)=\frac1{1120}N(N-1)(N-3)(N-4)$ has $f(0..8)=(0,0,\tfrac1{280},0,0,\tfrac1{28},\tfrac9{56},\tfrac9{20},1)\ge0$ and $f(8)=1$, so $|\varphi\rangle\langle\varphi|\le f(N)$.
5. $N(N-1)(N-3)(N-4)=N^{\underline4}-2N^{\underline3}+2N^{\underline2}$.
6. $N^{\underline j}/j!=\binom Nj=\sum_{|T|=j}\Pi_T$, $\Pi_T=\bigotimes_{i\in T}\Pi_i$ (check on joint eigenvectors: $e_j(\varepsilon)=\binom{\sum\varepsilon}{j}$).
7. For $|T|\le4$, $\mathrm{tr}(\rho\Pi_T)=\mathrm{tr}(\rho_T\Pi_T)=4^{-|T|}\mathrm{tr}\Pi_T=4^{-|T|}$ (rank-one unit projectors). Hence $\langle N^{\underline j}\rangle=8^{\underline j}/4^j$: $7/2$, $21/4$, $105/16$ for $j=2,3,4$.
8. $\langle\varphi|\rho|\varphi\rangle\le\mathrm{tr}(\rho f(N))=\frac1{1120}(\frac{105}{16}-\frac{21}2+7)=\frac{49}{16\cdot1120}=\frac7{2560}$. $\square$

(Review 1's counterexample $16|0\rangle\otimes|0\rangle^{\otimes7}$ has $\|\varphi\|^2=256$ and overlap $1/256\le 7\cdot256/2560$; no contradiction with the corrected statement.)
Script `overlap.py` part (A) checks all numbers in exact rational arithmetic.

**Proposition 2.1 (optimality; limits of the method).** Fix unit $\varphi$.

(a) Among operators $F\ge|\varphi\rangle\langle\varphi|$ of the form $F=\sum_{|T|\le4}F_T\otimes I_{T^c}$, the minimum of
$\mathrm{tr}F/4^8$ — the common value of $\mathrm{tr}(\rho F)$ for every $\rho$ with maximally mixed 4-marginals — is
exactly $7/2560$. *Upper:* $F=f(N)$. *Lower:* for the state $\rho_\star$ of (b), rotated by local unitaries so that
$|0\rangle\mapsto\varphi_i$ (possible since $\|\varphi_i\|=1$), $\mathrm{tr}F/4^8=\mathrm{tr}(\rho_\star F)\ge\langle\varphi|\rho_\star|\varphi\rangle=7/2560$. $\square$
(Equivalently, twirling over $\prod_i(U(1)\oplus U(3))$ and symmetrising over the coordinate permutations reduces $F$ to
$\sum_{j\le4}y_j\binom Nj$, the dual of the agreement-count LP $\max r_8$ s.t. $\sum_k\binom kjr_k=\binom8j4^{-j}$,
$j\le4$, $r\ge0$; optimal $r=(\tfrac{27}{512},\tfrac{15}{32},0,\tfrac{63}{160},\tfrac{21}{256},0,0,0,\tfrac7{2560})$,
$y=(0,0,\tfrac1{280},-\tfrac3{280},\tfrac3{140})$. This discrete moment LP is the classical one for the maximal
probability that $k$-wise independent events all occur — Peled, Yadin, Yehudayoff, RSA 38 (2011), §2, Eq. (2.5) — here
with probability $1/4$; the novelty is only its application to AME states.)

(b) **Mixed-state sharpness.** $p(x)=r_{8-\mathrm{wt}(x)}/\big(\binom8{\mathrm{wt}x}3^{\mathrm{wt}x}\big)$ on $\mathbb Z_4^8$
defines a diagonal state with every 4-marginal $I/256$ and $\langle0^8|\rho|0^8\rangle=7/2560$ (checked exactly). The
reason: $p$ is invariant under coordinate permutations and under permutations of the nonzero symbols at each site
(these generate a semidirect product $S_3^8\rtimes S_8$; only invariance under each is used), so $P(X_T=v)$ depends
only on the set $U\subseteq T$ where $v$ vanishes, and inclusion–exclusion gives
$3^{-|T\setminus U|}\sum_{R\subseteq T\setminus U}(-1)^{|R|}4^{-|U|-|R|}=4^{-|T|}$. **Hence the 4-marginal constraints
alone do not imply any bound below $7/2560$; an improvement must use a constraint not implied by them (purity being
the natural candidate).**

(c) **Calibration (exact).** The analogous LP value with $t=\lfloor n/2\rfloor$:
- **AME(6,2): $1/12$, attained exactly by a pure AME state.** Take the wheel graph state (centre 0, pentagon
  $1\!-\!4\!-\!3\!-\!2\!-\!5$), $\psi(x)=\tfrac18(-1)^{\sum_{\{a,b\}\in E}x_ax_b}$. It is AME: for a 3|3 cut put the centre
  in $S$; up to pentagon symmetry the other two vertices of $S$ are adjacent or not, and the cross-adjacency rows over
  $\mathbb F_2$ are $(111,001,100)$ resp. $(111,101,110)$, both invertible; so distinct rows of the flattening are
  orthogonal (binary character sums) with squared norm $1/8$. For each outer qubit take the unit bra proportional to
  $(1,t)$, i.e. $\langle\varphi_i|x\rangle=t^x/\sqrt{1+|t|^2}$, and choose the centre bra optimally (Cauchy–Schwarz):
  the squared overlap is $\big(|A_0(t)|^2+|A_1(t)|^2\big)/(64(1+|t|^2)^5)$ with
  $A_z(t)=\sum_{o\in\{0,1\}^5}(-1)^{\dots}t^{|o|}$. One computes $A_0=P(t)$, $A_1=P(-t)$, $P(t)=1+5t-5t^4-t^5$ (weight-2 and
  weight-3 terms cancel between adjacent and nonadjacent pairs). With $t=\sqrt xe^{i\pi/4}$, $x=2-\sqrt3$, $y=x/(1+x)^2=1/6$:
  $$\frac{|P(t)|^2+|P(-t)|^2}{64(1+x)^5}=\frac{1+20y(1-3y)}{32}=\frac1{12}.$$
  `exact.py` part (1) verifies AME-ness of all 10 cuts over $\mathbb F_2$, the polynomials $A_0,A_1$, and the value
  $1/12$ symbolically.
- AME(4,3), AME(4,4), AME(6,4): ratio $L\cdot d^t=1$, attained by index-1 OA states (their basis amplitudes).
- AME(5,2): $1/6$; the 5-qubit state reaches about $0.1314$ in a numerical search (`overlap.py` part (C), not a proof of anything).

**Corollary 2.2 (support).** Let $\psi$ be AME(8,4) and $\{|x\rangle\}$ any local **orthonormal** product basis.
1. $|\langle x|\psi\rangle|^2\le7/2560<1/256$ for every $x$ (Theorem 2 with unit $\varphi=|x\rangle$).
2. For every cut $S$ and every row $a$ of the flattening in this basis, $\sum_c|\psi(a,c)|^2=\langle a|\rho_S|a\rangle=1/256>7/2560$, so every row has **at least 2 nonzero entries**. Equivalently: for every support point $x$ and 4-set $T$, another support point agrees with $x$ on $T$.
3. Rows of a fixed flattening partition the support, so $|\mathrm{supp}\,\psi|\ge2\cdot256=\mathbf{512}$.
4. **Equality case.** If $|\mathrm{supp}\,\psi|=512$, every row of every flattening has exactly 2 entries, so the support is an unweighted index-2 OA(512,8,4,4). Each flattening is block-diagonal with $2\times2$ all-nonzero ($K_{2,2}$) blocks: rows of $U_S$ are orthogonal, and two rows sharing exactly one column would have inner product a single nonzero product. In each block, unitarity of the $2\times2$ block (up to $1/16$) gives $|\psi(a,c)|=|\psi(a',c')|$, $|\psi(a,c')|=|\psi(a',c)|$, and every $|\psi(x)|^2\in[\tfrac{3}{2560},\tfrac{7}{2560}]$ (row weight $1/256$ minus the upper bound).
5. **Such a support is neither a group code nor a union of two cosets of a group code** (any per-site $\mathbb Z_4$ / $\mathbb Z_2^2$ structure). Reduction: a union of two cosets $a+A\cup b+A$ ($A$ a subgroup, $|A|=256$) translates to $A\cup(A+t)$, $t=b-a\notin A$. If $2t\in A$ this is a subgroup of order 512 — the index-2 group-code case, excluded by r5s2 part (b). If $2t\notin A$ it is r5s2 part (c). Both parts are proved by `analysis/r5s2_nogo_abc.py` (exhaustive; rerun in review 1 with zero codes found in all surviving families).

*Comparison with known bounds.* Bernal (arXiv:1603.06082v2, §2, Thms. 1–2) shows that minimal support $d^{\lfloor n/2\rfloor}$
is equivalent to an MDS code, which for AME(8,4) gives $|\mathrm{supp}|\ge257$. Elementary conditioning already does
better: fixing the symbols at two sites leaves (after normalising) a positive-weight strength-2 array on 6 sites with
uniform 2-marginals; the constant and three centred orthonormal contrasts per site give $1+6\cdot3=19$ orthonormal, hence
linearly independent, functions on each conditional support (Rao 1947), so $|\mathrm{supp}|\ge16\cdot19=304$. Theorem 2
gives 512. For **unweighted** supports (equal-modulus amplitudes) 512 was already known: $N=\lambda4^4$ and $\lambda=1$ is
excluded by the Bush bound (index-1 OA$(q^t,k,q,t)$ with $q\le t$ has $k\le t+1$). The new content is the weighted
statement, which is what applies to $|\psi(x)|^2$.

**Corollary 2.3 (geometric measure).** $E_G(\psi)=-\log_2\max_{\varphi\text{ unit product}}|\langle\varphi|\psi\rangle|^2\ge\log_2(2560/7)\approx8.515$ (Wei–Goldbart); $\|\rho_T\|_\infty$ gives only 8.

**Corollary 2.4 (direction (iii): no large product-to-product amplitude).** For each cut $S$, $U_S=16M^S$ satisfies
$|a^\dagger U_S\bar b|^2\le7/10$ for all unit product vectors $a=\bigotimes_{i\in S}a_i$, $b=\bigotimes_{i\in S^c}b_i$
(since $\langle a\otimes b|\psi\rangle=a^\dagger M^S\bar b$). In particular no entry of $U_S$ in any local orthonormal
product basis exceeds $\sqrt{0.7}\approx0.837$ in modulus; unitarity alone allows 1. (The Schmidt spectra are flat by
definition, so this local-basis statement is the meaningful refinement in direction (iii).)

**Corollary 2.5 (general $(n,d)$; exact LP values $L\cdot d^{\lfloor n/2\rfloor}$, `overlap.py` part (A), `exact.py` parts (4)–(5)).**

| $(n,d)$ | $L\cdot d^{\lfloor n/2\rfloor}$ | remark |
|---|---|---|
| (4,2), (5,2), (6,2), (5,3), (6,3) | $2/3$ | (6,2): support $\ge16$, attained exactly (below) |
| (7,2) | $1/2$ | |
| (7,3), (9,4), (10,4) | $3/5$ | |
| (7,4), (8,4) | $7/10$ | |
| (8,2) | $2/5$ | $\ge3$ entries per row |
| (8,3) | $19/35$ | |
| $(4,d)$ for $d\ge3$; (6,4), (6,5), (8,5), (8,7) | $1$ | no information |

For $(4,d)$, $p=1/d\le1/3$: the primal witness on agreement counts $0,1,4$ with masses $(1-p)(1-3p)$, $4p(1-p)$, $p^2$
matches $\mathbb E\binom N0,\mathbb E\binom N1,\mathbb E\binom N2=1,4p,6p^2$, and the dual $\binom k2/6$ has expectation
$p^2$; so $L=d^{-2}$ (a statement about the relaxation only, not a claim that index-1 OAs exist). For $d=2$ the masses
go negative and $L\cdot4=2/3$. The AME(6,2) support-16 witness: Hadamards on two nonadjacent outer vertices; for each
fixed assignment of the other four bits the linear character in those two bits maps to a single nonzero coefficient
(`exact.py` part (2), integer arithmetic, all five nonadjacent pairs give support 16).

**Corollary 2.6 (direction (i): the $((7,4,4))_4$ code).** Let $\Pi=4\rho_{[7]}$ be the projector onto the code
$\mathcal C=\operatorname{ran}\rho_{[7]}$ obtained from AME(8,4) by tracing site 8.
- Every unit $|c\rangle\in\mathcal C$ is 3-uniform. Direct proof: $\mathcal C=\{(I\otimes\langle u|_8)\psi\}$, and
  $\|(I\otimes\langle u|)\psi\|^2=\|u\|^2/4$; for $|T|=3$ the marginal of $(I\otimes\langle u|)\psi$ on $T$ is obtained from
  $\rho_{T\cup\{8\}}=I/256$ as $\|u\|^2I/256$, i.e. $I/64$ after normalisation. (Equivalently, QMDS codes are pure:
  Huber–Grassl, Quantum 4, 284 (2020), Thm. 5.) The LP for $(n,t,d)=(7,3,4)$ gives $|\langle\varphi|c\rangle|^2\le7/640$
  for unit product $\varphi$ (trivial bound $1/64$). Explicit degree-3 certificate: $g(k)=k(k-2)(k-3)/140$ majorises
  $\mathbf 1[k=7]$ on $\{0,\dots,7\}$ and $\mathbb Eg(N)=(\frac{105}{32}-2\cdot\frac{21}8+2\cdot\frac74)/140=7/640$
  (`exact.py` part (3)).
- Every code state has $\ge2\cdot64=128$ nonzero coefficients in every local orthonormal product basis.
- **Projector bound (corrected).** For every unit product $a$ on the 7 code sites, $\langle a|\Pi|a\rangle\le7/640$.
  Proof: if $\Pi a\ne0$, $c=\Pi a/\|\Pi a\|\in\mathcal C$ is a unit vector with $|\langle a|c\rangle|^2=\|\Pi a\|^2=\langle a|\Pi|a\rangle$;
  apply the first bullet. (Equivalently: $\langle a|\rho_{[7]}|a\rangle=\max_{\|u\|=1}|\langle a\otimes u|\psi\rangle|^2\le7/2560$
  by Theorem 2.) Draft 1's "only $1/64$" referred to the mixed seven-site relaxation; that relaxation is genuinely weaker
  because it forgets that $\Pi$ is a rank-4 projector arising from a pure state.

---

## 3. Single-cut analysis of plain symmetric ansätze (new; answers review 1 issue 2)

Let $G\le S_8$ act by $P_g$ (trivial local action), $\chi$ a linear character, $V(G,\chi)=\{\psi:P_g\psi=\chi(g)\psi\ \forall g\}$.
For a cut $\{S,S^c\}$ let $H_S=\{g\in G:g(S)\in\{S,S^c\}\}$ and $K_S=\{g:g(S)=S\}$ (index $\le2$ in $H_S$).

**Lemma 3.1 (one cut-swapping element).** Let $\psi$ be AME$(2m,d)$ with $P_\pi\psi=\chi\psi$, $|\chi|=1$, and
$\pi(S)=S^c$. Order $S=(s_1,\dots,s_m)$ and $S^c=(\pi(s_1),\dots,\pi(s_m))$, and let $\sigma\in S_m$ be defined by
$\pi^2(s_i)=s_{\sigma(i)}$; let $A$ be the permutation matrix of $\sigma$ on $(\mathbb C^d)^{\otimes m}$ ($A|c_1..c_m\rangle$ puts $c_i$ at position $\sigma(i)$). Then
(i) $AM^T=\chi M$ for $M=F_S(\psi)$; (ii) $\chi^2=1$; (iii) $M$ commutes with $A$; (iv) $\dim\ker(A+\chi I)$ is even.

*Proof.* (i) $P_\pi$ moves the content $a_i$ of $s_i$ to $\pi(s_i)$ and the content $c_i$ of $\pi(s_i)$ to $\pi^2(s_i)=s_{\sigma(i)}$,
so $P_\pi|a\rangle_S|c\rangle_{S^c}=|Ac\rangle_S|a\rangle_{S^c}$ and $F_S(P_\pi\psi)=AM^T$. (ii) Transposing,
$M^T=\bar\chi MA^T$; substituting, $AMA^T=\chi^2M$, so $M^{-1}AM=\chi^2A$ ($A^T=A^{-1}$, $M$ invertible). Taking traces,
$\mathrm{tr}A=\chi^2\mathrm{tr}A$ with $\mathrm{tr}A=d^{c(\sigma)}>0$, so $\chi^2=1$; then (iii). (iv) $A$ is real
orthogonal; let $\varepsilon=-\chi\in\{\pm1\}$ and $Q$ a real matrix whose columns are an orthonormal basis of
$E=\ker(A-\varepsilon I)$. By (iii) $M$ preserves $E$, so $MQ=QM_E$ with $M_E=Q^TMQ$ invertible. For $x,y\in E$ real,
$x^TA=(A^{-1}x)^T=\varepsilon x^T$, so by (i) $x^TMy=\chi x^TAM^Ty=\chi\varepsilon\,y^TMx=-y^TMx$. Thus $M_E$ is
skew-symmetric and invertible, so $\dim E$ is even. $\square$

*Consequences.* For $d=3$, $m=2$, $\sigma$ a transposition: $\dim\ker(A+I)=3$, so $\chi=+1$ is impossible (review 1's
4-qutrit example). For $d=4$, $m=4$: `exact.py` part (6) computes exactly $\dim E_{\pm1}(P_\sigma)$ for all $\sigma\in S_4$
— $(256,0)$, $(160,96)$, $(96,0)$, $(136,120)$, $(70,66)$ — all even, so (iv) is vacuous for AME(8,4) and Lemma 3.1 only
gives $\chi=\pm1$. For $n=8$ this adds nothing to Corollary 1.3: a cut-swapping element has only even cycles, and among
admissible types those are $2^4,4^2,2\,6$ (where $\chi=1$ is already forced) and $8$ (where $\chi=\pm1$ already).

**Lemma 3.2 (polar closure: invertible ⇒ unitary, one cut).** Fix a cut $S$. The set
$\mathcal M_S=F_S(V(H_S,\chi|_{H_S}))$ is closed under $M\mapsto U=M(M^\dagger M)^{-1/2}=(MM^\dagger)^{-1/2}M$ for invertible
$M$. Hence: $V(H_S,\chi)$ contains a vector with $F_S$ = $\tfrac1{16}\times$unitary (a state flat across this cut)
**iff** $\mathcal M_S$ contains an invertible matrix.

*Proof.* $\mathcal M_S$ is the solution set of one linear relation per $h\in H_S$. For $h\in K_S$: $X_hMY_h^T=\chi(h)M$
with $X_h,Y_h$ permutation matrices (Lemma 1.1). For $h\in H_S\setminus K_S$: $P_h|a\rangle|c\rangle=|B_hc\rangle|C_ha\rangle$ with
permutation matrices $B_h,C_h$, so the relation is $B_hM^TC_h^T=\chi(h)M$. Let $M$ be invertible and in $\mathcal M_S$.
- Side-preserving: $M^\dagger M=\bar Y M^\dagger X^\dagger XMY^T=\bar Y(M^\dagger M)Y^T$, so $M^\dagger M$, hence $(M^\dagger M)^{-1/2}$, commutes with $\bar Y$ and with $Y^T=\bar Y^{-1}$. Then $XUY^T=XMY^T(M^\dagger M)^{-1/2}=\chi U$.
- Side-swapping: $M=\bar\chi BM^TC^T$ gives $M^\dagger M=\bar C\,\bar MM^T\,C^T$ (using $B^\dagger B=I$, $|\chi|=1$). With $U=(MM^\dagger)^{-1/2}M$, $U^T=M^T(\bar MM^T)^{-1/2}$ (transpose commutes with the functional calculus of positive matrices). For the unitary $W=C^T$, $f(Z)W=Wf(W^{-1}ZW)$ and $W^{-1}=\bar C$, so $BU^TC^T=BM^TC^T(\bar C\bar MM^TC^T)^{-1/2}=\chi M(M^\dagger M)^{-1/2}=\chi U$.

So $U\in\mathcal M_S$; $U/16$ is the flattening of a unit vector of $V(H_S,\chi)$ with $\rho_S=I/256$. The converse is trivial. $\square$

**Proposition 3.3 (no single-cut obstruction; computer-assisted, exact).** For each pair $(G,\chi)$ below and each of
the 35 cuts $S$, $V(H_S,\chi|_{H_S})$ contains a unit vector whose $S$-flattening is $\tfrac1{16}\times$unitary:
- PSL(2,7) and AΓL(1,8) with trivial $\chi$ (the only characters allowed by Cor. 1.4);
- AGL(1,8) with each of its 7 characters;
- $\mathbb Z_8$ (regular) with $\chi(\pi)=\pm1$; $\mathbb Z_4\times\mathbb Z_2$, $\mathbb Z_2^3$, $Q_8$, $D_4$ (regular) and $\langle(01)(23)(45)(67)\rangle$ with the trivial character (the only characters satisfying Theorem 1 and Lemma 3.1, enumerated by the script).

Moreover, for each such $(G,\chi)$ there is a single $\psi\in V(G,\chi)$ whose 35 flattenings are all invertible.

*Proof.* Let $p=2147483353$ (prime, $56\mid p-1$) and $w\in\mathbb F_p$ a primitive 56th root of unity, so
$\zeta_{56}\mapsto w$ defines a ring homomorphism $h:\mathbb Z[\zeta_{56}]\to\mathbb F_p$ ($w$ is a root of
$\Phi_{56}$ mod $p$ since $p\nmid56$). All characters involved take values in $\langle\zeta_{56}\rangle$. Pick an integer
vector $r\in\mathbb Z^{4^8}$ and set $\psi=\sum_{g\in G}\chi(g)^{-1}P_gr\in V(G,\chi)$; its entries lie in
$\mathbb Z[\zeta_{56}]$, hence so does $\det F_S(\psi)$, and $h(\det F_S(\psi))=\det(F_S(\psi)\bmod p)$. The script
(`cutrank.py`) computes $\psi\bmod p$ for a random $r$, verifies $P_g\psi=\chi(g)\psi$ mod $p$ on generators, and finds
rank 256 over $\mathbb F_p$ for all 35 flattenings, for every listed $(G,\chi)$. So $h(\det F_S(\psi))\ne0$, hence
$\det F_S(\psi)\ne0$ in $\mathbb C$, for all $S$ simultaneously. Since $V(G,\chi)\subseteq V(H_S,\chi|_{H_S})$, Lemma 3.2
gives the unitary flattening for each $S$. $\square$

**What this means.** Every necessary condition that involves only one cut and the elements of $G$ stabilising that cut
(side-preserving or side-swapping) is satisfied for these ansätze. A proof that, e.g., the 516-dimensional PSL(2,7)-invariant
subspace contains no AME(8,4) state must use relations between different cuts (or elements of $G$ outside $H_S$ acting
on $F_S(\psi)$, which are not single-matrix relations). The numerical critical points of earlier rounds (0.6527 for
PSL(2,7), 0.735 for AGL(1,8)) remain neither evidence of non-existence nor of existence. Note also that the
invertibility relaxation of *simultaneous* AME-ness is satisfied (one $\psi\in V(G,\chi)$ with all 35 flattenings
invertible); Lemma 3.2 does not apply jointly, because $G$-relations from elements outside $H_S$ are not preserved by the
polar map of $F_S$.

---

## 4. What is proved, and how it prunes searches

| claim | status | pruning use |
|---|---|---|
| Thm 1 / Cor 1.3–1.5: only 8 cycle types can be plain symmetries; $\chi=1$ on $2^4,1^23^2,4^2,2\,6$; $\chi=\pm1$ on 8-cycles | **proved** | drop $S_8$, $A_8$, PGL(2,7), AGL(3,2), $D_8$, wreath-type, transposition/3-cycle/4-cycle/$2^2$ subspaces, Sym/Antisym-per-pair ansätze, antiunitary symmetries with inadmissible $\pi^2$ |
| Thm 2: $\vert\langle\varphi\vert\psi\rangle\vert^2\le7/2560$ for unit product $\varphi$ | **proved**; optimal among 4-local linear certificates; attained by a mixed state with AME 4-marginals | ansätze with a basis amplitude $\vert\psi(x)\vert^2>7/2560$ in any local orthonormal product basis are infeasible |
| Cor 2.2: $\ge2$ entries per flattening row; $\vert\mathrm{supp}\vert\ge512$ in every local orthonormal product basis; equality ⇒ unweighted index-2 OA with $K_{2,2}$ blocks, not a group code or two-coset union | **proved** (item 5 via the exhaustive r5s2 script) | sparse / code-support ansätze need $\ge512$ points |
| Cor 2.4: $\vert a^\dagger U_S\bar b\vert^2\le7/10$ for unit product $a,b$ | **proved** | entry bound for 4-unitary searches |
| Cor 2.6: $((7,4,4))_4$ code states: overlap $\le7/640$, support $\ge128$; projector $\langle a\vert\Pi\vert a\rangle\le7/640$ | **proved** | CWS/code-support searches on the 7-site side |
| Lemma 3.1: cut-swapping symmetry ⇒ $\chi=\pm1$ and parity condition | **proved**; vacuous beyond Cor 1.3 for (8,4) | general tool (bites for odd $d$, e.g. $d=3$) |
| Prop 3.3: no single-cut obstruction for PSL(2,7), AΓL(1,8), AGL(1,8)(all $\chi$), regular order-8 groups | **proved** (exact mod-$p$ computation + Lemma 3.2) | tells searches/provers that these ansätze can only be killed by multi-cut arguments |

---

## 5. Gaps: what was not proved, and what would close them

1. **Plain PSL(2,7), AGL(1,8), AΓL(1,8), regular-group invariance is not excluded.** Prop. 3.3 proves that single-cut
   arguments cannot exclude them. Closing this needs a multi-cut argument: e.g. a $G$-symmetric moment/SOS relaxation
   with untwirled first moments ($\langle P_g\rangle=\chi(g)$ is linear in them), or an exact algebraic attack on the
   35 unitarity conditions restricted to the 516- (PSL), 496- (AΓL) or 1216-dimensional (AGL, trivial $\chi$) subspace,
   reduced by the cut orbits of $G$. Neither was attempted.
2. **Twisted symmetries** $(\bigotimes_iV_i)P_\pi$: only Lemma 1.1 (and the analogue of Lemma 3.1) is available;
   Remark 1.6 shows the side-preserving test can pass for twisted transpositions.
3. **Purity-based sharpening of $7/2560$.** Prop. 2.1(b) shows the 4-marginal constraints alone cannot improve it. It is
   not known whether a pure AME(8,4) state can attain it (the AME(6,2) analogue *is* attained by a pure state, Prop. 2.1(c),
   so no general "purity always helps" principle holds). One candidate route is Gram positivity of
   $\{\Pi_T\psi\}\cup\{|\varphi_T\rangle\langle\chi_T|\psi\}$ ($\chi_i\perp\varphi_i$), r5s4-style but anchored at a product
   vector; this is a suggestion, not a claim that such constraints are necessary for an improvement. Any bound below
   $1/512$ would lift the support bound to 768.
4. **Equality case $|\mathrm{supp}|=512$** is not excluded. The pointwise moment equations alone (agreement counts of
   a fixed support point with the others, for an unweighted index-2 OA) have 22 nonnegative integer solutions, one of
   which is r3's MacWilliams distribution (`overlap.py` part (B)). These are solutions of those equations only, not
   realisable distributions and not solutions of the full OA/MacWilliams or phase constraints. Closing this case needs
   the $K_{2,2}$/commuting-involution analysis of r3 for non-group-code supports.
5. **Direction (i), split 2+2-qubit enumerators:** not attempted beyond what r5s4 covers.
6. **Status of the prior SDP levels (context, not used here).** r5s4 (cubic, Sp(4,2)-twirled) and r6s3 (three-copy) are
   *numerically* feasible for (8,4). The r6s3 certificate `certify/r6s3_ame84_feasible_cert.json` verifies the affine
   equations in exact rationals but checks PSD only with 50-digit floating-point eigenvalues (`analysis/r6s3_sdp3.py`
   skips tiny blocks, uses `mp.eigsy`; relative eigenvalues down to about $-4\times10^{-48}$), and review 1's
   targeted re-solve gave SCS $\approx-1.7\times10^{-7}$ vs Clarabel $\approx+1.6\times10^{-3}$. This is strong numerical
   evidence of feasibility, not an exact certificate (see `notes/dead_ends.md`). No result in this draft depends on it.

---

## 6. References (in `notes/literature.md`)

- A. Bernal, arXiv:1603.06082v2, §2, Thms. 1–2 (minimal support ⇔ MDS); part II arXiv:1807.00218.
- T.-C. Wei, P. M. Goldbart, PRA 68, 042307 (2003), arXiv:quant-ph/0307219 (geometric measure).
- R. Peled, A. Yadin, A. Yehudayoff, Random Structures & Algorithms 38 (2011) 502–525, §2, Eq. (2.5) (discrete moment LP).
- C. R. Rao, Suppl. J. R. Stat. Soc. 9 (1947) 128–139 (orthogonal-contrast bound; used for the 304 comparison).
- K. A. Bush, Ann. Math. Statist. 23 (1952) 426–434 (index-1 OA bound; *not re-fetched*).
- F. Huber, M. Grassl, Quantum 4, 284 (2020), Thm. 5 (QMDS codes are pure; alternative to the direct proof in Cor. 2.6).
- P. Delsarte (1973), LP/design method (already listed).
- Polar decomposition and functional calculus (Lemma 3.2) are standard linear algebra.
