# L3 (round 1, claudeopus55): no proof — an equivariant reformulation, a failed μ-sensitive certificate family, and exact witness barriers

**STATUS: L3 is NOT proved. No counterexample was found (no AME vector; nothing is saved as `counterexample_*.npy`).**

What this file adds:

| # | Result | Label |
|---|---|---|
| 1 | L2 is equivalent to a weight-transport condition on all 70 four-sets for the inner automorphism $\Phi=\operatorname{Ad}(U^\dagger)$. The map commutes with $\operatorname{Ad}_R$ and satisfies $\Phi(R^k)=\mu^kR^k$. It is determined by its restriction to one site, and the character enters **only** through the scalar in $\Phi(R)=\mu R$. | proved |
| 2 | A μ-sensitive family of linear/SDP certificates built from the eight-dimensional algebra $\mathbb C[R]$. Its Gram data are exact. The resulting SDP is **feasible for all eight characters**, so this family cannot prove L3. | proved (implication); computer-assisted exact (Gram data); numerical (SDP feasibility) |
| 3 | Two exact Gaussian-integer witnesses $W_1,W_2$ in the literal flat slice of $V_{-i}$. Each satisfies the L2 equations of eight of the thirteen orbit representatives. Hence any certificate must use a representative from **both** $X=\{0123,0124,0145,0236,0367\}$ and $Y=\{0126,0134,0135,0136,0147\}$. | computer-assisted exact |
| 4 | L3 restricted to the encoded four-dimensional chart, with an explicit gap: there, flatness on $0246$ forces $\max_Ce_C\ge 1/2$. | proved from computer-assisted exact identities |
| 5 | Calibration: random-start L-BFGS plateaus are **not** evidence of infeasibility here. They stall at positive values on cut sets that item 3 shows are exactly satisfiable. | numerical |

The sibling document `proof_gpt62astra_r1.md` (reviewed in `review_gpt62astra_r1.md`, verdict "gap") gives stronger exact barriers via graph-state witnesses. Every selection of at most nine mixed orbits is feasible, and only two ten-orbit hitting sets remain. Item 3 is an **independent** confirmation from a different family, the stabilizer code of $\psi_*$. It needs no local change of twist, and it agrees with those hitting sets: each of them meets both $X$ and $Y$. Items 1, 2, 4 and 5 are not in that document.

Notation follows `plan.md`.
- $A=(0,4,2,6)$ and $B=(1,3,7,5)$ are ordered halves. $R=D_0P_{(0\,1\,2\,3)}$ acts on positions within a half: the content of position $j$ moves to $j+1$, then $D$ acts on position 0.
- $T=R\otimes R$ in the $A|B$ ordering. This is checked on all $4^8$ basis words in `ralg_gram_claudeopus55_r1.py`.
- For a flat vector, $U=16F_A(\psi)\in\mathcal U_\mu$, i.e. $RUR^{-1}=\mu U$ (L1, L2).
- $\langle X,Y\rangle=\operatorname{tr}(X^\dagger Y)$. $\mathcal W_w$ denotes the span of the Pauli strings of site weight exactly $w$ on a half, and $\Pi_w$ is the orthogonal projector onto it.

---

## 1. Equivariant weight-transport form of L2 (proved)

**Proposition 1.** Let $U$ be a $256\times256$ unitary and $\psi=\operatorname{vec}(U)/16$, with rows indexed by $A$ and columns by $B$. Put $\Phi(O)=U^\dagger OU$, an operator on the $B$ space. The following are equivalent.

1. $\psi$ is AME(8,4).
2. $\langle\Phi(P),Q\rangle=0$ for all Hermitian Pauli strings $P\ne I$ on $A$ and $Q\ne I$ on $B$ with $\operatorname{wt}P+\operatorname{wt}Q\le4$.
3. $\Phi(\mathcal W^A_{1}\oplus\dots\oplus\mathcal W^A_{k})\perp\mathcal W^B_1\oplus\dots\oplus\mathcal W^B_{4-k}$ for $k=1,2,3$.

*Proof.*
- **Expectations.** Since $(P\otimes Q)\operatorname{vec}(F)=\operatorname{vec}(PFQ^{\mathsf T})$, we have $\langle\psi|P\otimes Q|\psi\rangle=256^{-1}\operatorname{tr}(U^\dagger PUQ^{\mathsf T})=256^{-1}\langle\Phi(P),Q^{\mathsf T}\rangle$. The last step uses $P=P^\dagger$.
- **Transpose.** $Q^{\mathsf T}=\pm Q$ for a Hermitian Pauli string (only the $Y$-type factors change sign), and $Q^{\mathsf T}$ has the same support as $Q$.
- **AME criterion.** $\psi$ is AME iff $\rho_C=I/256$ for each of the 70 four-sets $C=S_A\sqcup S_B$. This holds iff every nonidentity Pauli string supported in $C$ has zero expectation (Hilbert–Schmidt orthogonality of Pauli strings).
- **Trivial terms.** Terms with $Q=I$ or $P=I$ vanish automatically, because $\operatorname{tr}\Phi(P)=\operatorname{tr}P$ and $\Phi(I)=I$.
- **(1)⇔(2).** A pair $(P,Q)$ is supported in some four-set iff $\operatorname{wt}P+\operatorname{wt}Q\le4$. For "if", enlarge $\operatorname{supp}Q$ by $4-\operatorname{wt}P-\operatorname{wt}Q$ further $B$ positions. This is possible because $|B|=4\ge 4-\operatorname{wt}P$.
- **(2)⇔(3).** This is linearity: $P\mapsto\langle\Phi(P),Q\rangle$ is conjugate-linear, and the Hermitian Pauli strings of weight $1..k$ span $\mathcal W^A_1\oplus\dots\oplus\mathcal W^A_k$. $\square$

This does not use the symmetry. L2's list of 12 representatives is equivalent to all 70 four-sets **only** for $T$-eigenvectors (L2's proof). Proposition 1 uses all of them directly.

**Proposition 2 (equivariance).** If $RUR^{-1}=\mu U$, then:

- (a) $\Phi\circ\operatorname{Ad}_R=\operatorname{Ad}_R\circ\Phi$, and $\Phi(R^k)=\mu^kR^k$ for all $k$.
- (b) $\Phi$ is determined by $\varphi_0=\Phi|_{\mathcal A_0}$, where $\mathcal A_a$ is the operator algebra of $A$-position $a$.
- (c) The restriction satisfies $\varphi_0\circ\operatorname{Ad}_{D}=\operatorname{Ad}_{D^{\otimes4}}\circ\varphi_0$ on $\mathcal A_0$. Moreover
  $$Y\,\operatorname{Ad}_R(Y)\,\operatorname{Ad}_{R^2}(Y)\,\operatorname{Ad}_{R^3}(Y)=\mu^4D^{\otimes4},\qquad\text{where }Y=\varphi_0(D).$$
- (d) Conversely, let $\varphi_0:M_4\to M_{256}$ be a unital $*$-homomorphism satisfying (c), whose conjugates $\varphi_a:=\operatorname{Ad}_{R^a}\varphi_0\operatorname{Ad}_{R^{-a}}$ ($a=0..3$) have pairwise commuting ranges. Then $\varphi_0$ extends to a unique automorphism $\Phi=\operatorname{Ad}(U^\dagger)$ commuting with $\operatorname{Ad}_R$, and $RUR^{-1}=cU$ for an eighth root of unity $c$. That $c$ is the character.

*Proof.*
- **(a).** $RU=\mu UR$ gives $U^\dagger R=\mu RU^\dagger$, $R^{-1}U=\bar\mu UR^{-1}$ and $U^\dagger RU=\mu R$ (the right-hand $R$ acts on $B$ because $T=R\otimes R$). Hence $\Phi(ROR^{-1})=(\mu RU^\dagger)O(\bar\mu UR^{-1})=R\Phi(O)R^{-1}$. Multiplicativity then gives $\Phi(R^k)=\mu^kR^k$.
- **(b).** $P\,\mathcal A_a\,P^{-1}=\mathcal A_{a+1}$, and $D_0$ commutes with $\mathcal A_{a+1}$ unless $a+1\equiv0$. In that case $\operatorname{Ad}_{D_0}$ maps $\mathcal A_0$ onto itself. So $\operatorname{Ad}_R\mathcal A_a=\mathcal A_{a+1}$, and $\Phi|_{\mathcal A_a}=\operatorname{Ad}_{R^a}\varphi_0\operatorname{Ad}_{R^{-a}}$. The $\mathcal A_a$ generate $M_{256}$.
- **(c).** $R^4=D^{\otimes4}$ is exact (`ralg_gram…out`). Apply (a) with $k=4$, and use $D^{\otimes4}=\prod_a\operatorname{Ad}_{R^a}(D_0)$.
- **(d), well-definedness.** On $\mathcal A_0$ the two definitions differ by $\operatorname{Ad}_{R^4}=\operatorname{Ad}_{D^{\otimes4}}$; condition (c) makes them agree.
- **(d), extension.** Commuting ranges give a $*$-homomorphism of $\bigotimes_a\mathcal A_a=M_{256}$. It is injective because $M_{256}$ is simple, hence an automorphism. By Skolem–Noether it is inner, $\operatorname{Ad}(U^\dagger)$.
- **(d), equivariance.** By construction $\Phi\operatorname{Ad}_R$ and $\operatorname{Ad}_R\Phi$ agree on every $\mathcal A_a$. Hence $\operatorname{Ad}(U^\dagger R)=\operatorname{Ad}(RU^\dagger)$, i.e. $U^\dagger R=cRU^\dagger$ for a scalar $c$.
- **(d), the scalar.** Taking spectra of $U^\dagger RU=cR$ shows $c\cdot\operatorname{spec}R=\operatorname{spec}R$. By L1 this spectrum is all eighth roots of unity, each with multiplicity 32, so $c^8=1$. $\square$

**Remark (why the classes are hard to separate; proved).** Everything in (b)–(c) is identical for $\mu=\pm1$ and $\mu=\pm i$ (both have $\mu^4=1$), and so are the weight conditions of Proposition 1. An argument that excludes $\{\pm i\}$ but is silent on $\{\pm1\}$ must therefore use the scalar $c$ in $\Phi(R)=cR$ itself, not just its fourth power. The certificates of §2 do exactly this, and they still fail.

---

## 2. The $\mathbb C[R]$ transport certificates: valid but too weak

**Lemma 3 (proved).** Assume Proposition 1(3) and $RUR^{-1}=\mu U$, and let $f(R)=\sum_{j=1}^7c_jR^j$. Then for $k=1,2,3$:
$$
\|\Pi_{1..k}f(R)\|\le\|\Pi_{\ge5-k}f(\mu R)\|,
$$
where $\Pi_{1..k}=\Pi_1+\dots+\Pi_k$ and $\Pi_{\ge5-k}=\Pi_{5-k}+\dots+\Pi_4$.

More generally, the following Hermitian Gram system is feasible. There are PSD matrices $N_w$, for $w=1..4$, indexed by pairs $(k,j)$ with $k\in K_w=\{5-w,\dots,4\}$ and $j=1..7$, such that
$$
\textstyle\sum_{k,k'\in K_w}N_w[(k,j),(k',l)]=\bar\mu^j\mu^lG_w[j,l],\qquad
\sum_{w\ge 5-\min(k,k')}N_w[(k,j),(k',l)]=\delta_{kk'}G_k[j,l],
$$
with $G_w[j,l]=\langle\Pi_wR^j,\Pi_wR^l\rangle$.

*Proof.*
- **Inequality.** Write $O=f(R)$. Then $\|\Pi_{1..k}O\|^2=\langle\Pi_{1..k}O,O\rangle=\langle\Phi(\Pi_{1..k}O),\Phi(O)\rangle$ because $\Phi$ is Hilbert–Schmidt unitary. Here $\Phi(O)=f(\mu R)$ by Proposition 2(a). The vector $\Phi(\Pi_{1..k}O)$ is traceless and, by Proposition 1(3), orthogonal to $\mathcal W^B_{1..4-k}$. So only $\Pi_{\ge5-k}\Phi(O)$ contributes, and Cauchy–Schwarz gives the inequality.
- **Gram system.** Put $a_{k,w,j}=\Pi_w\Phi(\Pi_kR^j)$. It vanishes for $w<5-k$, and $\sum_k a_{k,w,j}=\Pi_w(\mu^jR^j)$. The Gram matrices $N_w$ of these vectors satisfy both displayed identities: the first is the Gram of the sums, the second is the isometry of $\Phi$ across weights. $\square$

**Exact data (`ralg_gram_claudeopus55_r1.py/.out`, computer-assisted exact).** The normalized Gram matrices $G_w/256$ are rational. Two features:

- $\Pi_1R^j=0$ for even $j$, and $\Pi_1R=\Pi_1R^3=\Pi_1R^5=\Pi_1R^7$, with squared norm $256/1024$. The Gram entries are all equal, so the differences have norm 0.
- The even and odd powers are orthogonal in every weight.

**Feasibility (`ralg_sdp_claudeopus55_r1.py/.out`, numerical).** CLARABEL maximizes $t$ subject to $N_w\succeq tI$. The optimum is $t\approx-4\times10^{-10}$ for **every** $m=0,\dots,7$, i.e. feasible up to solver tolerance. Here $t\le0$ is forced, because rows with $\Pi_kR^j=0$ must vanish. The Cauchy–Schwarz inequalities of Lemma 3 are implied by the system, so they are satisfiable too.

**Conclusion (numerical evidence, not a theorem).** No inequality that uses only the transported image of the commutative algebra $\mathbb C[R]$ (dimension 8) and the weight filtration separates $-i$ from the other characters, or refutes AME at all. A working certificate must involve noncommutative data, i.e. the images $\varphi_0(M_4)$ of single-site algebras.

---

## 3. Exact flat-slice witnesses in the literal $V_{-i}$ (computer-assisted exact)

`chart_witnesses_claudeopus55_r1.py` imports the reviewed stabilizer-code isometry $E$ of `notes/aletheia/36426e0b-…/model.py`, without modification. It uses the chart $J(a,b,c',d)=(a,b,ia,c',-c',d,-b,id)$ of $\operatorname{code}\cap V_{-i}$. It scans the chart points $y\in\{0,\pm1,\pm i,\pm1\pm i\}^4$ for points flat on $0246$, using exact integer logical expectations. The script also checks:

- that the imported twist routine equals an independently built $T=D_0D_1P_\pi$;
- $T\psi=-i\psi$ exactly on Gaussian-integer arrays;
- **directly in physical space**, the $256\times256$ Gram matrix $MM^\dagger$ of every one of the 35 cuts. These are exact Gaussian-integer matrices, with entries far below $2^{53}$.

Results:

| witness ($\|\psi\|^2=16384$) | exactly flat cuts | non-flat representatives |
|---|---|---|
| $W_1=EJ(1,1,1,-i)$ | 19, incl. $0246,0127,0235$ | $0123,0124,0145,0236,0367$ (set $X$) |
| $W_2=EJ(1,1,i,1)$ | 19, incl. $0246,0127,0235$ | $0126,0134,0135,0136,0147$ (set $Y$) |

Because $W_i$ is flat on $0246$ and lies in $V_{-i}$, $16F_A(W_i)/\|W_i\|\in\mathcal U_{-i}$. That single unitary satisfies **all** L2 trace equations of its flat representatives.

**Corollary 4 (hitting set).** Every subset $S$ of L2's representatives whose equations already have no common solution in $\mathcal U_{-i}$ satisfies $S\cap X\ne\varnothing$ and $S\cap Y\ne\varnothing$. In particular:

- the three $\pi$-fixed cuts $\{0246,0127,0235\}$ are jointly satisfiable;
- equivalently, the coarse AME(4,16) subproblem on the pairs $(0,2),(4,6),(1,7),(3,5)$ is feasible in $V_{-i}$.

The plan's first suggested test set (the fixed splits) is therefore insufficient. This agrees with the stronger ten-orbit hitting sets of `proof_gpt62astra_r1.md`, §2, each of which meets $X$ and $Y$.

---

## 4. L3 on the encoded chart, with an explicit gap

**Proposition 5 (proved from computer-assisted exact polynomial identities).** Let $\psi$ be a unit vector in $\operatorname{code}\cap V_{-i}$ (complex dimension 4) with $e_{0246}(\psi)=0$. Then $\max_Ce_C(\psi)\ge1/2$.

*Proof.*
- **Classes and identities.** `chart_classes_claudeopus55_r1.py` expands, with SymPy over $\mathbb Q$, the squared errors of the 13 representatives on the unit chart $\|y\|=1$, using `subsector.py`'s normalization. It finds three classes: $A$ (the $X$ reps), $B$ (the $Y$ reps), and $C=\{0246,0127,0235\}$. It re-verifies the identities
  $$C=(e-o)^2+2(|a|^2-|d|^2)^2+2(|b|^2-|c'|^2)^2,\qquad A+B=2eo+(X-Y)^2+(|a|^2-|d|^2)^2+(|b|^2-|c'|^2)^2+\tfrac12(S^2+L^2),$$
  in the notation of `36426e0b…/draft_1.md`, §5, where $e+o=1$.
- **Consequence of flatness.** $f_{0246}=C=0$ forces $e=o=1/2$, so $A+B\ge2eo=1/2$. Hence $\max(f_{0123},f_{0126})\ge1/4$, and $\max_Ce_C\ge1/2$. $\square$

This is a four-dimensional special case of L3, not L3. Combined with L4 it says nothing about the other 8,188 dimensions.

---

## 5. Numerical calibration: optimizer plateaus are not evidence (numerical)

The scripts below run L-BFGS on $\sum_{C\in S}f_C$ over $V_\mu$ from random starts. They use an independently built orbit basis: dimension 8192 for $\mu=-i,1,\zeta$, support 32,640 for $-i$, and a gradient checked by finite differences.

| set $S$ | best value | truth |
|---|---|---|
| $\{0246,0127,0235\}$, $\mu=-i$ (3 seeds) and $\mu=1,\zeta$ (3 seeds each) | $\approx0.0936$–$0.0949$ | **feasible** for $-i$ ($W_1,W_2$) |
| $\{0246,0123\}$, $\mu=-i$ | $0.197$ | **feasible** ($W_2$) |
| all 35 cuts, $\mu=-i$ | $18.50$ | $\le35\,c^2\approx7.54$ at $\psi_*$ |
| pairs $\{0246,0127\}$, $\{0246,0235\}$, $\{0127,0235\}$ | $\sim10^{-9}$ (slow) | feasible |

Random-start descent stalls on sets that are exactly satisfiable. Infeasibility claims for cut subsets must therefore come from exact certificates, never from such plateaus. This matches the plan's guardrail.

---

## 6. Dead end recorded: permutation ansatz (computer-assisted exact, exhaustive)

`perm_ansatz_claudeopus55_r1.py` tests the permutation (self-orthogonal Latin square) ansatz for the coarse problem in its eigenbasis gauge, built from two order-4 factors. It enumerates all 48 SOLS of order 4 and all label multisets. No factorization of the coarse twist spectrum admits such a factor pair, for any fourth-root character. This is only an ansatz failure: §3 shows the coarse problem is feasible. It explains why naive Latin-square constructions do not see the twisted sector.

---

## 7. What a proof of L3 must contain (consequences of the above)

1. **Character-specific data.** It must use the scalar in $\Phi(R)=\mu R$ (Remark after Proposition 2), together with noncommutative single-site data $\varphi_0(M_4)$ (§2). The $\mathbb C[R]$-transport SDP is feasible in every character.
2. **Equations from both groups.** It must use equations from $X$ and from $Y$ (Corollary 4). By the sibling barrier it must even use one of the two ten-orbit sets.
3. **Natural next test.** Take an exact certificate on the reduced unknown $\varphi_0$ (Proposition 2(d)): a $4\times4$ system of matrix units in $M_{256}$ with commuting conjugates under $\operatorname{Ad}_R$. Attack it with a Positivstellensatz identity restricted to one of the two ten-orbit sets and the $\operatorname{Ad}_R$-isotypic components.

---

## Files (all in this directory) and replay

| script | output | content | label |
|---|---|---|---|
| `ralg_common_claudeopus55_r1.py` | — | $R$, integer weight components | helper |
| `ralg_gram_claudeopus55_r1.py` | `.out`, `.npy` | $T=R\otimes R$ on all words; $R^8=I$, $R^4=D^{\otimes4}$, traces; exact Gram tables | computer-assisted exact |
| `ralg_sdp_claudeopus55_r1.py` | `.out` | Gram SDP for all 8 characters | numerical |
| `chart_witnesses_claudeopus55_r1.py` | `.out` | $W_1,W_2$; twist cross-check; physical exact Gram checks | computer-assisted exact |
| `chart_classes_claudeopus55_r1.py` | `.out` | cut classes on the chart; identities of Prop. 5 | computer-assisted exact |
| `cutsubset_opt_claudeopus55_r1.py` | `.out` | optimizer, coarse and all-35 tests (run stopped by me after the second test) | numerical |
| `coarse_opt_claudeopus55_r1.py` | `.out` | three fixed cuts, $\mu=1,\zeta,-i$ | numerical |
| `pair_opt_claudeopus55_r1.py` | `.out` | pair calibration | numerical |
| `perm_ansatz_claudeopus55_r1.py` | `.out` | SOLS ansatz enumeration | computer-assisted exact |

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
foreach ($s in 'ralg_gram','ralg_sdp','chart_witnesses','chart_classes','perm_ansatz') {
    & $py -B ".\$($s)_claudeopus55_r1.py" | Tee-Object ".\$($s)_claudeopus55_r1.out"
}
# numerical, minutes each: cutsubset_opt (arg -i), coarse_opt ("1,zeta,-i" 3), pair_opt
```

Packages: NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0, CVXPY 1.6.5 (CLARABEL).

**References.**
- Skolem–Noether theorem: every automorphism of $M_n(\mathbb C)$ is inner; e.g. Farb–Dennis, *Noncommutative Algebra*, GTM 144, Thm. 3.14.
- G. Stengle, *Math. Ann.* **207** (1974) 87–97, for the certificate format suggested in §7.
- The stabilizer-code model and the chart identities are from `notes/aletheia/36426e0b-0034-4477-afa5-8711502fdc9b/draft_1.md` §§2, 5, independently reviewed in `review_1.md` §4. They are re-executed here, not assumed.
