# Necessary conditions on AME(8,4) states — draft 1 (Aletheia generator)

**Status.** This draft proves two new families of necessary conditions. Neither one decides whether AME(8,4) exists,
and nothing here claims existence or non-existence.

- **Theorem 1** is a cycle-type obstruction for party-permutation symmetries.
- **Theorem 2** is a sharp bound on the overlap with product states. It doubles Bernal's support bound: every
  AME(8,4) state has at least $512=2\cdot4^4$ nonzero coefficients in every local product basis. The previous bound
  was $>256$.

Direction (ii) succeeds only partially. The plain PSL(2,7), AGL(1,8) and AΓL(1,8) actions are **not** excluded, and
§4 explains exactly why. Direction (i) gives one small corollary for the $((7,4,4))_4$ code (Cor. 2.6). Direction
(iii) is handled by Cor. 2.4/2.5, which bound the product-to-product matrix elements of the 35 cut unitaries.

Scripts and their saved outputs (deterministic, a few CPU-minutes in total, 1 BLAS thread):

- `analysis/aletheia_necessary-conditions_perm.py` with output `analysis/aletheia_necessary-conditions_perm.out`.
- `analysis/aletheia_necessary-conditions_overlap.py` with output `analysis/aletheia_necessary-conditions_overlap.out`.

Both end with `ALL CHECKS PASSED`.

**Notation.**

- $\psi\in(\mathbb C^d)^{\otimes n}$ is a unit vector and $n=2m$. "AME" means $\rho_T=\mathrm{tr}_{T^c}|\psi\rangle\langle\psi| = d^{-|T|}I$ for every $|T|\le m$.
- For an $m$-set $S$, write $\psi=\sum_{a,c}M^S_{ac}|a\rangle_S|c\rangle_{S^c}$. Then $\rho_S=M^SM^{S\dagger}$, so AME is equivalent to $M^S=d^{-m/2}U_S$ with $U_S$ unitary, for all $\binom{n}{m}/2$ cuts.
- For $\pi\in S_n$, $P_\pi(v_1\otimes\cdots\otimes v_n)=v_{\pi^{-1}(1)}\otimes\cdots\otimes v_{\pi^{-1}(n)}$.
- $c(\sigma)$ is the number of cycles of $\sigma$, counting fixed points. $\pi|_S$ is the restriction of $\pi$ to a $\pi$-invariant set $S$.
- For AME(8,4), $n=8$, $d=4$, $m=4$, and there are 35 cuts.

---

## 1. Theorem 1: cycle-type obstruction for permutation symmetries

**Lemma 1.1 (one cut, arbitrary local action).** Let $\psi$ be AME$(2m,d)$ and $g=(V_1\otimes\cdots\otimes V_n)P_\pi$
with $V_i$ unitary. Suppose $g\psi=\chi\psi$ with $|\chi|=1$. If $\pi(S)=S$ for an $m$-set $S$, write
$g=X\otimes Y$ on $\mathcal H_S\otimes\mathcal H_{S^c}$, where $X=(\bigotimes_{i\in S}V_i)P_{\pi|_S}$ and $Y$ is
defined in the same way on $S^c$. Then
$$\operatorname{spec}(X)=\chi\cdot\overline{\operatorname{spec}(Y)}\qquad\text{(as multisets).}$$

*Proof.*

1. When $\pi(S)=S$, $P_\pi=P_{\pi|_S}\otimes P_{\pi|_{S^c}}$, so $g=X\otimes Y$.
2. In the flattening, $(X\otimes Y)\psi$ has coefficient matrix $XM^SY^{T}$. So $g\psi=\chi\psi$ reads $XMY^T=\chi M$, where $M=M^S=d^{-m/2}U_S$ is invertible.
3. Hence $X=\chi\,M(Y^T)^{-1}M^{-1}$. This is similar to $\chi(Y^T)^{-1}=\chi\bar Y$, because $Y$ is unitary.
4. Finally, $\operatorname{spec}(\bar Y)=\overline{\operatorname{spec}Y}$. $\square$

**Lemma 1.2.** Let $\sigma,\tau$ be permutations of finite sets. If $c(\sigma^s)=c(\tau^s)$ for all $s\ge1$, then
$\sigma$ and $\tau$ have the same cycle type.

*Proof.*

1. Let $m_\ell$ be the number of $\ell$-cycles of $\sigma$. An $\ell$-cycle raised to the power $s$ splits into $\gcd(\ell,s)$ cycles, so $c(\sigma^s)=\sum_\ell m_\ell\gcd(\ell,s)$.
2. Use $\gcd(\ell,s)=\sum_{e\mid\ell,\,e\mid s}\varphi(e)$. Then $c(\sigma^s)=\sum_{e\mid s}\varphi(e)G(e)$, where $G(e)=\sum_{e\mid \ell}m_\ell$.
3. Möbius inversion over the divisors of $s$ determines $\varphi(s)G(s)$, and hence $G(s)$, for every $s$.
4. Then $m_\ell=\sum_{k\ge1}\mu(k)G(k\ell)$. This sum is finite because $G(e)=0$ for $e>n$.

So the sequence $(c(\sigma^s))_s$ determines $(m_\ell)_\ell$. $\square$

**Theorem 1 (plain permutation symmetry).** Let $\psi$ be AME$(2m,d)$ with $d\ge2$ and suppose
$P_\pi\psi=\chi\psi$. Then the following hold for every $s\ge1$ and every $m$-set $S$ with $\pi^s(S)=S$:

- $\chi^s=1$;
- $\pi^s|_S$ and $\pi^s|_{S^c}$ have the same cycle type.

*Proof.*

1. $P_{\pi^s}\psi=\chi^s\psi$, so it is enough to prove the claim for $s=1$.
2. Apply Lemma 1.1 with all $V_i=I$. Then $X=P_{\pi|_S}$ and $Y=P_{\pi|_{S^c}}$ are real permutation matrices, so $\overline{\operatorname{spec}Y}=\operatorname{spec}Y$ and $\operatorname{spec}X=\chi\operatorname{spec}Y$.
3. Taking power sums gives $\mathrm{tr}X^k=\chi^k\mathrm{tr}Y^k$ for all $k\ge1$.
4. The tensor-factor permutation operator satisfies $\mathrm{tr}P_\sigma=d^{c(\sigma)}>0$.
5. At $k=1$ this gives $\chi=d^{c(\pi|_S)-c(\pi|_{S^c})}>0$. Since $|\chi|=1$, $\chi=1$.
6. Then $d^{c(\pi^k|_S)}=d^{c(\pi^k|_{S^c})}$ for all $k$. Because $d\ge2$, the cycle counts agree for all $k$.
7. Lemma 1.2 then gives equal cycle types. $\square$

Script part (A) checks the spectral fact used here exhaustively for $k=4$ tensor factors and $d=4$. For all $24\times24$
pairs, $\operatorname{spec}P(\sigma)=c\cdot\operatorname{spec}P(\tau)$ holds iff $c=1$ and $\sigma\sim\tau$, with 0
violations. The script also prints the exact multiplicities, for example type $(2,2)$: $\{+1:136,\,-1:120\}$.

**Corollary 1.3 (classification for $n=8$).** Call $\pi\in S_8$ *admissible* if every power $\pi^s$ passes the cut
test of Theorem 1. Exactly 8 of the 22 cycle types are admissible:
$$1^8,\quad 2^4,\quad 1^2 3^2,\quad 4^2,\quad 2\,6,\quad 1^3 5,\quad 1\,7,\quad 8 .$$
Every other type is the type of no symmetry, up to phase, of any AME(8,$d$) state. The witnesses are as follows; script
part (B) checks each one.

- **Direct cut test failures.** For these types, take $S$ to be the 4-set built from the listed cycles:
  - $2\,1^6$: $S\supset$ the 2-cycle.
  - $2^2 1^4$: $S$ = both 2-cycles, giving $2^2$ vs $1^4$.
  - $2^3 1^2$: $S$ = two 2-cycles, giving $2^2$ vs $2\,1^2$.
  - $3\,1^5$, $3\,2\,1^3$, $3\,2^2\,1$: take $S$ = the 3-cycle plus a fixed point, or $S$ = the two 2-cycles.
  - $4\,1^4$, $4\,2\,1^2$, $4\,2^2$, $4\,3\,1$: $S$ = the 4-cycle.
- **Failures through a power:**
  - $1^2 6$: its cube has type $1^2 2^3$.
  - $2\,3^2$: its cube has type $2\,1^6$.
  - $1\,2\,5$ and $3\,5$: the fifth power has type $2\,1^6$ or $3\,1^5$.

In addition, $\chi(\pi)=1$ is forced for the types $2^4$, $1^23^2$, $4^2$ and $2\,6$. For $2\,6$ this holds because
$\chi^2=\chi(\pi^2)=1$ and $\chi^3=\chi(\pi^3)=1$. For an 8-cycle, $\chi(\pi)=\pm1$, since $\pi^2$ has type $4^2$.

**Corollary 1.4 (groups; script part (C)).** Let $G\le S_8$ act on the parties with trivial local action. If an
AME(8,$d$) state is $G$-invariant up to a character, every element of $G$ must have an admissible type.

| group (on 8 points) | order | verdict | witness / note |
|---|---|---|---|
| $S_8$, $A_8$ | 40320, 20160 | **excluded** | a transposition (for $S_8$); a 3-cycle (for $A_8$) |
| $\mathrm{PGL}(2,7)$ | 336 | **excluded** | element of type $1^2 6$, whose cube has type $1^22^3$ |
| $\mathrm{AGL}(3,2)$ | 1344 | **excluded** | transvection, type $1^42^2$ |
| $D_8$ (octagon) | 16 | **excluded** | reflection through two vertices, type $1^22^3$ |
| $S_2\wr$-type pair groups containing a single pair swap | — | **excluded** | type $2\,1^6$ |
| $\mathrm{PSL}(2,7)$ | 168 | not excluded | types $1^8,2^4,1^23^2,4^2,1\,7$; the character is trivial (simple group); invariant subspace dimension 516 |
| $\mathrm{A\Gamma L}(1,8)$ | 168 | not excluded | types also include $2\,6$; $\chi$ is forced trivial (Cor. 1.3, since the Frobenius has type $1^23^2$); dimension 496 |
| $\mathrm{AGL}(1,8)$ | 56 | not excluded | $\chi$ may be any $\mathbb Z_7$-character; dimension 1216 (trivial $\chi$) |
| regular $\mathbb Z_8,\ \mathbb Z_4\times\mathbb Z_2,\ \mathbb Z_2^3,\ Q_8,\ D_4$ | 8 | not excluded | every regular action is fixed-point-free with equal cycle lengths |

**Corollary 1.5 (ansatz pruning).** Each of the following ansatz subspaces contains no AME(8,$d$) state:

- any subspace on which $\psi$ is an eigenvector of $\mathrm{SWAP}_{ij}$, of $\mathrm{SWAP}_{ij}\mathrm{SWAP}_{kl}$, or of a cyclic permutation of 3 or 4 parties;
- the "Sym/Antisym per pair" parametrisation. It forces $\mathrm{SWAP}_{01}\psi=\pm\psi$, so it is empty. The pure pair-swap product $(01)(23)(45)(67)$, of type $2^4$, remains allowed;
- any $S_4\wr S_2$- or $S_2\wr S_4$-invariant subspace;
- any $D_8$-, $\mathrm{PGL}(2,7)$- or $\mathrm{AGL}(3,2)$-invariant subspace;
- any anti-unitary symmetry $K P_\pi$ whose square $\pi^2$ is inadmissible. Note that $(KP_\pi)^2\psi=|\chi|^2P_{\pi^2}\psi$.

For $n=6$ the same test excludes, for example, the transposition, while PSL(2,5) passes. This is consistent with the
PSL(2,5)-invariant AME(6,4) states found in round 1. Script part (D) checks Theorem 1 on explicit AME(4,3), AME(4,4)
and AME(6,2) states: every exact permutation symmetry found has an admissible type, and $\chi=1$ wherever a cut is
fixed.

**Remark 1.6 (twisted symmetries are not covered).** With nontrivial local action, Lemma 1.1 still gives a computable
spectral condition. For a global twist $V^{\otimes n}P_\pi$ with $V=\mathrm{diag}(v_1,\dots,v_d)$, the spectrum of
$V^{\otimes k}P_\sigma$ is the product over cycles of $\{v(w)\,e^{2\pi i j/p(w)}\}$. Here $w$ runs over the necklaces
of the cycle, $p(w)$ is the period of $w$, and $v(w)=\prod_j v_{w_j}$. Script part (E) checks this formula against
brute force. The condition is genuinely weaker than in the plain case. For $V=\mathrm{diag}(1,1,-1,-1)$ and
$\pi=(01)$ the spectra on $S=\{0,1,2,3\}$ and $S^c$ agree up to a phase, so a twisted transposition is **not**
excluded by Lemma 1.1. The r2s1/r3s1 twisted families therefore have to be checked case by case.

---

## 2. Theorem 2: product-overlap bound and support $\ge 512$

**Theorem 2.** Let $\psi$ be an AME(8,4) state, or more generally any pure or mixed state $\rho$ on $(\mathbb
C^4)^{\otimes 8}$ all of whose 4-party marginals equal $I/256$. Then for every product vector
$\varphi=\varphi_1\otimes\cdots\otimes\varphi_8$,
$$\langle\varphi|\rho|\varphi\rangle\ \le\ \frac{7}{2560}=\frac{0.7}{256}.$$

*Proof.*

1. Let $\Pi_i=|\varphi_i\rangle\langle\varphi_i|$, acting on site $i$. These eight projectors commute.
2. Let $N=\sum_i\Pi_i$. On a joint eigenvector where $\Pi_i$ has eigenvalue $\varepsilon_i\in\{0,1\}$, $N$ takes the value $k=\sum\varepsilon_i$.
3. The eigenvalue $k=8$ occurs only on $\mathbb C\varphi$, so $|\varphi\rangle\langle\varphi|=\mathbf 1[N=8]$.
4. Put $f(N)=\tfrac{1}{1120}N(N-1)(N-3)(N-4)$. Then
   $$f(0..8)=(0,0,\tfrac1{280},0,0,\tfrac1{28},\tfrac9{56},\tfrac9{20},1)\ge0,$$
   so the functional calculus gives $|\varphi\rangle\langle\varphi|\le f(N)$.
5. Expand $f$ in falling factorials: $N(N-1)(N-3)(N-4)=N^{\underline4}-2N^{\underline3}+2N^{\underline2}$.
6. For commuting projectors, $N^{\underline j}/j!=\binom Nj=\sum_{|T|=j}\Pi_T$ with $\Pi_T=\bigotimes_{i\in T}\Pi_i$. Check this on joint eigenvectors: $e_j(\varepsilon)=\binom{\sum\varepsilon}{j}$.
7. For $j\le4$, $\mathrm{tr}(\rho\,\Pi_T)=\mathrm{tr}(\rho_T\Pi_T)=4^{-j}$. Hence $\langle N^{\underline j}\rangle=8^{\underline j}/4^j$, which equals $7/2$, $21/4$ and $105/16$ for $j=2,3,4$.
8. Combining these:
   $$\langle\varphi|\rho|\varphi\rangle\le\mathrm{tr}(\rho f(N))=\tfrac{1}{1120}\big(\tfrac{105}{16}-\tfrac{21}{2}+7\big)=\tfrac{1}{1120}\cdot\tfrac{49}{16}=\tfrac{7}{2560}.\ \square$$

Script part (A) checks all of this in exact rational arithmetic.

**Proposition 2.1 (optimality and the limits of the method).**

(a) Consider certificates $F\ge|\varphi\rangle\langle\varphi|$ of the form $F=\sum_{|T|\le4}F_T\otimes I$. The smallest
value of $\mathrm{tr}F/4^8$ over such $F$ is exactly $7/2560$. Here $\mathrm{tr}F/4^8$ is the value of $\langle F\rangle$
that every such $F$ has on AME states.

*Proof of (a).*

- **Upper bound.** $F=f(N)$ from the proof of Theorem 2 is such a certificate, with value $7/2560$.
- **Lower bound.** Take any feasible $F$ and the mixed state $\rho_\star$ of part (b), moved by local unitaries so that $\varphi\mapsto|0\rangle^{\otimes8}$. This state has all 4-marginals equal to $I/256$, so $\mathrm{tr}F/4^8=\mathrm{tr}(\rho_\star F)\ge\langle\varphi|\rho_\star|\varphi\rangle=7/2560$. $\square$

(Equivalently: twirling over the line stabilisers $\prod_i(U(1)\oplus U(3))$ and symmetrising over $S_8$ reduce $F$ to
$\sum_{j\le4}y_j\binom Nj$. That is the dual of the agreement-count LP $\max r_8$ subject to
$\sum_k\binom kj r_k=\binom8j4^{-j}$ for $j\le4$ and $r\ge0$. Exact basis enumeration gives the optimal primal
$r=(\tfrac{27}{512},\tfrac{15}{32},0,\tfrac{63}{160},\tfrac{21}{256},0,0,0,\tfrac{7}{2560})$ and the dual
$y=(0,0,\tfrac1{280},-\tfrac3{280},\tfrac3{140})$.)

(b) **The bound is attained by a mixed state.** Let $p(x)=r_{8-\mathrm{wt}(x)}/\big(\binom8{\mathrm{wt}x}3^{\mathrm{wt}x}\big)$
on $\mathbb Z_4^8$. Then the diagonal state $\sum_xp(x)|x\rangle\langle x|$ has every 4-marginal equal to $I/256$ and
$\langle0^8|\rho|0^8\rangle=7/2560$. The script checks this exactly. The reason is as follows. By $S_8\times S_3^8$
symmetry, $P(X_T=v)$ for a $v$ with zeros on $U\subseteq T$ equals
$3^{-|T\setminus U|}\sum_{R\subseteq T\setminus U}(-1)^{|R|}4^{-|U|-|R|}=4^{-|T|}$. **Any improvement on $7/2560$
must therefore use purity, that is, the joint unitarity of the 35 flattenings.**

(c) **Calibration on known AME states.** The same LP with $t=\lfloor n/2\rfloor$ gives the following:

- AME(6,2): $1/12$. Alternating maximisation finds overlap $0.083333$ on the 6-qubit AME graph state, so the bound is **attained by a pure AME state**.
- AME(4,3), AME(4,4) and AME(6,4): ratio 1, attained by the index-1 OA states.
- AME(5,2): $1/6$. The 5-qubit state reaches $0.1314<1/6$.

All of these are in script part (C).

**Corollary 2.2 (support).** Let $\psi$ be AME(8,4) and $\{|x\rangle\}$ any local product basis. Then:

1. $|\langle x|\psi\rangle|^2\le 7/2560<1/256$ for every $x$.
2. For every cut $S$, every row $a\in[4]^S$ of the $256\times256$ flattening has total weight $\langle a|\rho_S|a\rangle=1/256>7/2560$. So every row has **at least 2 nonzero entries**. Equivalently, for every support point $x$ and every 4-set $T$, some other support point agrees with $x$ on $T$.
3. Hence $|\mathrm{supp}\,\psi|\ge 2\cdot256=\mathbf{512}$. This improves Bernal's minimal-support exclusion, which gives only $|\mathrm{supp}|\ge257$ [Bernal, arXiv:1603.06082; 1807.00218].
4. **Equality case.** If $|\mathrm{supp}\,\psi|=512$, then every row of every flattening has exactly two entries. So the support is an unweighted index-2 orthogonal array OA(512,8,4,4). Each flattening is block-diagonal in $K_{2,2}$ blocks, because two rows that share one column must share both: otherwise their inner product is a single nonzero product. In each block, $|\psi(a,c)|=|\psi(a',c')|$ and $|\psi(a,c')|=|\psi(a',c)|$, and every $|\psi(x)|^2\in[\tfrac{3}{2560},\tfrac{7}{2560}]$.
5. By the project's exhaustive r5s2 result (`analysis/r5s2_nogo_abc.py`, not re-verified here), such a support is neither a group code nor a union of two cosets of a group code, for any per-site $\mathbb Z_4/\mathbb Z_2^2$ structure.

Items 1–3 use only the uniform 4-marginals of $|\psi(x)|^2$. So they hold for every weighted OA of strength 4 on
$\mathbb Z_4^8$. Unweighted OA(N,8,4,4) already need $N\ge512$ by the Bush bound. The new content is the weighted
version, which is exactly what applies to $|\psi|^2$.

**Corollary 2.3 (geometric measure).** $E_G(\psi)=-\log_2\max_{\varphi\text{ product}}|\langle\varphi|\psi\rangle|^2\ \ge\
\log_2(2560/7)\approx 8.515$. Bounding by $\|\rho_T\|_\infty$ gives only 8. The geometric measure is that of Wei and
Goldbart [quant-ph/0307219].

**Corollary 2.4 (direction (iii): the 4-unitary has no large product-to-product amplitude).** For each of the 35
cuts $S$, $U_S=16M^S$ satisfies
$$|\langle a|U_S|\bar b\rangle|^2\le 7/10$$
for all product unit vectors $a=\bigotimes_{i\in S}a_i$ and $b=\bigotimes_{i\in S^c}b_i$. In particular, no entry of
$U_S$ in any local product basis has modulus above $\sqrt{0.7}\approx0.837$. Unitarity alone allows modulus 1. The
Schmidt spectra themselves are flat by definition, so Cor. 2.4 is the meaningful "local-basis" refinement asked for in
(iii).

**Corollary 2.5 (general $(n,d)$; script table, exact).** The same argument gives the following values of
$L(n,d)\cdot d^{\lfloor n/2\rfloor}$:

| $(n,d)$ | $L\cdot d^{\lfloor n/2\rfloor}$ | support consequence |
|---|---|---|
| (6,2), (5,2), (4,2) | $2/3$ | (6,2): support $\ge16$, attained (Hadamards on the AME(6,2) graph state give min support 16) |
| (8,3) | $0.543$ | |
| (8,2) | $0.4$ | $\ge3$ entries per row |
| (7,4) | $0.7$ | |
| (9,4), (10,4) | $0.6$ | |
| (4,$d$), (6,4), (6,5), (8,5), (8,7) | $1$ | no information |

**Corollary 2.6 (direction (i): the $((7,4,4))_4$ code).**

- Each state $|c\rangle$ in a $((7,4,4))_4$ code is pure of distance 4, hence 3-uniform. The LP for $(n,t,d)=(7,3,4)$ gives $|\langle\varphi|c\rangle|^2\le 7/640$, compared with the trivial $1/64$.
- Consequently every code state has at least $2\cdot64=128$ nonzero coefficients in every local product basis.
- For the projector $\Pi=4\rho_{[7]}$, the same 4-local LP on 7 sites gives only the trivial $\langle\varphi|\Pi|\varphi\rangle\le1/64$. The LP values for $|K|=4..7$ all equal $1/256$, and only the full 8-site moment set produces $0.7/256$.

---

## 3. What is proved, and how it prunes searches

| claim | status | pruning use |
|---|---|---|
| Thm 1 / Cor 1.3: only 8 cycle types can be plain symmetries; $\chi=1$ on $2^4,1^23^2,4^2,2\,6$ | **proved** (all $d$, all even $n$ via Thm 1) | drop $S_8$, $A_8$, PGL(2,7), AGL(3,2), $D_8$, wreath-type, transposition/3-cycle/4-cycle/$2^2$ subspaces, and Sym/Antisym-per-pair ansätze; restrict AΓL(1,8) and PSL(2,7) to the trivial character and $\mathbb Z_8$ to $\chi=\pm1$ |
| Thm 2: product overlap $\le7/2560$ | **proved**; optimal for 4-local linear certificates; attained by a mixed state | candidate diagnostic; rules out ansätze with a basis amplitude $|\psi(x)|^2>7/2560$ |
| Cor 2.2: $\ge2$ entries in every flattening row and $|\mathrm{supp}|\ge512$ in every product basis; equality $\Rightarrow$ index-2 $K_{2,2}$ OA | **proved** | sparse or code-support ansätze need $\ge512$ points; the 512 case is exactly r3's index-2 family, which is non-group-code by r5s2 |
| Cor 2.6: $((7,4,4))_4$ code states have overlap $\le7/640$ and support $\ge128$ | **proved** | CWS/code-support searches for the $((7,4,4))_4$ side |

---

## 4. Gaps: what was not proved, and why

1. **Plain PSL(2,7), AGL(1,8) and AΓL(1,8) invariance is not excluded.**
   - Every element type of these groups is admissible (Cor. 1.4).
   - Lemma 1.1 is the strongest statement that one cut and one group element can give. For the setwise stabiliser $H_S$ of a cut, $U_S$ must intertwine the $H_S$-representations on $\mathcal H_S$ and $\mathcal H_{S^c}$. Isomorphism of these representations is decided by characters $d^{c(h|_S)}$ versus $d^{c(h|_{S^c})}$, which is exactly the elementwise test. Intertwiners therefore exist for every cut.
   - Any obstruction must couple several cuts nonlinearly. The relevant structure is the reshuffling relations between different $U_S$ together with the elements of $G$ that swap $S\leftrightarrow S^c$.
   - The numerical critical points at 0.6527 (PSL) and 0.735 (AGL) are not evidence of non-existence.
   - **What would close it.** One option is a $G$-symmetric moment relaxation. It needs untwirled first moments $\langle E\rangle$, because $\langle P_g\rangle=1$ is linear in them and the Pauli twirl used by r5s4/r6s3 destroys them. The symmetry reduction is then by $G$, roughly 240 times weaker than by $S_8$. A second option is an exact algebraic attack on the 516-dimensional (PSL), 496-dimensional (AΓL) or 1216-dimensional (AGL) invariant subspace using the intertwiner block structure per cut orbit. Neither was attempted here.
2. **Twisted symmetries** $(\bigotimes V_i)P_\pi$ give only the spectral condition of Lemma 1.1. Remark 1.6 shows that it can be satisfied by twisted transpositions, so there is no general exclusion.
3. **Purity-based sharpening of $7/2560$.**
   - Prop. 2.1(b) shows that $7/2560$ cannot be improved without purity.
   - A pure-state improvement would need constraints that are quadratic in $\rho$: Gram positivity of $\{\Pi_T\psi\}\cup\{|\varphi_T\rangle\langle\chi_T|\psi\}$ with $\chi_i\perp\varphi_i$, in the style of r5s4 but anchored at a product vector.
   - Any improvement below $1/512$ would lift the support bound to $768$. It is not known whether a pure AME(8,4) state could attain $7/2560$.
4. **The equality case $|\mathrm{supp}|=512$** is not excluded. The pointwise agreement counts of an unweighted index-2 OA have 22 nonnegative integer solutions, one of which is r3's MacWilliams distribution (overlap script, part (B)). This is a consistency check, not a proof of existence. Closing this case would need the $K_{2,2}$/commuting-involution conditions from r3 for non-group-code supports.
5. **Direction (i), split 2+2-qubit enumerators.** Not attempted beyond what r5s4 already covers: the Sp(4,2)-twirled cubic level is feasible for (8,4). There is no new condition here.

---

## 5. References used (added to notes/literature.md)

- A. Bernal, *On the existence of absolutely maximally entangled states of minimal support*, arXiv:1603.06082; part II, arXiv:1807.00218. Minimal support $d^{\lfloor n/2\rfloor}$ is equivalent to an MDS code.
- T.-C. Wei, P. M. Goldbart, PRA 68, 042307 (2003), arXiv:quant-ph/0307219. Geometric measure of entanglement.
- P. Delsarte (1973), already listed. Linear-programming and design method; Theorem 2 is its pointwise use around a product vector.
- K. A. Bush, Ann. Math. Statist. 23 (1952) 426–434 (*not re-fetched*). Index-1 OA bound, used only in the remark after Cor. 2.2.
