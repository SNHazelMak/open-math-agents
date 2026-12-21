# C3: what the marginal-projector equations do and do not separate

**C3 remains open.** There is an exact distinction between adding all five-site quadratic equations to a signed-orbit moment matrix and coupling that matrix to the physical Pauli Grams:

| Test | Exact result |
|---|---|
| Archived `882ce4b8` diagonal and class-0 means; one PSD second-moment matrix, signed turn and parity rules, all low-weight zeros, **all coefficients on every five-site cut** | **Feasible.** [280 rational corrections](five_scales.json) give a common matrix, not 56 independent fits. This relaxation does **not** impose full character-projector support. |
| Same completion at six and seven sites | **Fails.** Two explicit nonzero rational residuals below. This tests that completion, not all completions of the archived point. |
| Archived `a777450f` **signed** 1,024-row quotient primal, coupled to the second moments by an augmented physical Gram | **Infeasible even before adding cut equations.** A rational combination of three PSD inequalities forces a particular non-turn triangle strictly below zero, whereas this signed primal sets it to zero. There are 128 such triangles for the displayed test. |
| Same archived input means and diagonals, cubics free on a smaller subalgebra containing that triangle | **Feasible locally.** [Different rational primal](local_primal.json), realized there by an ensemble in the literal character sector. It also passes the Gram projection onto all cut-sum columns. Not an AME ensemble. |
| Full character support and all five-/six-/seven-site quadratic equations, with the old section's four-site zeros **only on** $H=L\cup G$ | **Feasible with actual pure sector vectors** (different diagonals and means). Six earlier graphs work; this checks the new equations, not just mean flatness. |

Two redundancy results below specify what a stronger SDP would actually have to test. No numerical solver status or restricted search is used as an exclusion.

## 1. Variables, full support and the joint test

In the original physical basis use cycle order $(0,4,2,6;1,3,7,5)$. Write $N=4^8$; $T$ rotates both four-cycles forward and applies $D=\operatorname{diag}(1,1,-1,-1)$ at their two initial destinations. The character is $\mu=-i$, $\Pi=\frac18\sum_{k=0}^7\mu^{-k}T^k$. For local binary two-qubit nibble $(x_h,x_l,z_h,z_l)$ in increasing bit order let $P_u=i^{|x\cap z|}X^xZ^z$, with addition of labels by XOR. Write $P_wP_u=\phi(w,u)P_{w+u}$, $\gamma(w,u)=\operatorname{Re}\phi(w,u)$. Thus anticommuting pairs contribute zero, but **distinct commuting** local nonidentity Paulis do exist. For a normalized pure vector let $r_u=\langle P_u\rangle$; ensemble moments are
$$
m_u=\mathbb E r_u,\qquad M_{uv}=\mathbb E r_ur_v,\qquad a_u=M_{uu},\qquad M_{0u}=m_u,\quad a_0=1 .
$$
An AME vector has $r_u=0$ at every nonidentity weight $\le4$. On the sector $r_{\pi u}=\epsilon_u r_u$, where $\epsilon_u=(-1)$ to the number of high $X$ bits landing at the two initial sites. Also $T^4=P_g$ for $g=(4,\ldots,4)$. If $[u,g]=1$ then $r_u=0$; otherwise $r_{u+g}=\phi(u,g)r_u$. Negative signed stabilizers kill their variables. These are **independent** substitutions in both indices of $M$. They are necessary but do not by themselves imply $\rho=\Pi\rho\Pi$.

For the full relaxation the additional linear support condition can be imposed using the coefficient-space map $L_{uv}=N^{-1}\operatorname{tr}(P_u\Pi P_v\Pi)$: require $m=Lm$ and $M=LML^{\mathsf T}$ with $M\succeq0$. Equivalently for the two-copy operator $\Omega=N^{-2}\sum_{uv}M_{uv}P_u\otimes P_v$, project both physical copies on both sides. One can also impose $\Omega\succeq0$ and $F\Omega=\Omega=\Omega F$ for the global replica swap $F$. None of these requires twirling away the character.

For $A\subset[8]$, write $U_A=\{u:\operatorname{supp}u\subseteq A\}$, $d_A=4^{|A|}$, $B=A^c$, $\lambda_A=d_A/d_B$ for $|A|\ge4$. For an AME vector $\rho_B=I/d_B$, so the Schmidt decomposition gives $\rho_A^2=\rho_A/d_B$. In particular $(4^5\rho_A-I)^2=14(4^5\rho_A-I)+15I$ on five sites. Expanding in the Hermitian Paulis and taking an ensemble average gives, for **every** $w\in U_A$,
$$
\boxed{\displaystyle \sum_{u\in U_A}\gamma(w,u)M_{u,w+u}=\lambda_A m_w.}\tag{1}
$$
Indeed the real multiplication phase for $P_uP_{u+w}$ is $\gamma(w,u)$; imaginary terms cancel in pairs. This uses the reduced-projector trick of Huber–Gühne–Siewert, [arXiv:1608.06228](https://arxiv.org/abs/1608.06228), Eqs. 7–9. The right sides are respectively $16,256,4096$ times $m_w$ for $|A|=5,6,7$.

Here is a joint physical Gram, not an identification of quadratic and cubic variables. Set
$$
C_{wv}=\gamma(w,v)m_{w+v},\quad D_{wu}=\gamma(w,u)M_{u,w+u},\quad
\Gamma_{uv}=\gamma(u,v)\mathbb E(r_u r_v r_{u+v}),\quad K_{uv}=a_{u+v}.
$$
Keep $M\succeq0$, $K-\Gamma\succeq0$, and
$$
\boxed{\begin{pmatrix} C&D\\ D^{\mathsf T}&\Gamma\end{pmatrix}\succeq0.}\tag{2}
$$
This is the real Gram of the two vector families $P_w\psi$ and $r_uP_u\psi$, averaged together. The companion follows by taking the real Hilbert–Schmidt Grams of $R_u(I-\rho)$, $R_u=P_u\rho P_u$. Thus (2) couples the *same* $M$ that appears in (1) to the archived cubic block, without imposing nonnegative cubic entries. Its anchor and the usual triangle permutations, signed substitutions and $\Gamma\mathbf1=Na$ are retained. The latter follows from $\sum_u r_uP_u\psi=N\psi$. This is a joint second-moment/physical-Gram relaxation, **not** a claim that only degree-two polynomials in $r$ occur in the cubic block. No general qubit block count or qubit weight-parity rule is transferred to ququarts.

## 2. Two redundancies and a test for a truncated Gram

**Swap sewing.** If global swap support $F\Omega=\Omega$ is imposed, (1) is already implied by the vanishing low-weight rows of $M$. Indeed $F_A\Omega=F_B\Omega$, since $F=F_AF_B$. Trace this identity against $P_w\otimes I$ and use $F_S=d_S^{-1}\sum_{u\in U_S}P_u\otimes P_u$. The real part on the $A$ side is the left side of (1) divided by $d_A$. On the $B$ side it is $d_B^{-1}\sum_{v\in U_B}M_{v,w+v}=m_w/d_B$, since every nonidentity $v$ there is low weight. Commutation $F\Omega=\Omega F$ alone would not justify this. This argument also explains why genuinely three-uniform pure states pass all the five-/six-/seven-site reduced-projector tests even if they fail a balanced cut.

**Companion Gram sewing.** A second route does not use swap positivity. Let $c$ be the indicator of **any translate** of $U_A$ for $|A|\ge4$. Pure-state Pauli MacWilliams gives $a_x=N^{-1}\sum_z(-1)^{[x,z]}a_z$. Summing over the translate kills every $z$ outside $U_B$. Since $a_z=0$ on nonzero $U_B$, this proves $Kc=\lambda_A\mathbf1$. Also $K\mathbf1=N\mathbf1$. Hence $c/\lambda_A-\mathbf1/N\in\ker K\subseteq\ker\Gamma$ when $0\preceq\Gamma\preceq K$. With $\Gamma\mathbf1=Na$, this gives $\Gamma c=\lambda_A a=\lambda_A\Gamma e_0$, and (2) forces $Dc=\lambda_A D e_0=\lambda_A m$. These are all the raw equations (1), even their translated Gram versions. **Consequently merely appending the projector rows to a full model already containing (2), the companion, and these anchor/Fourier/row identities cannot further separate it.** This does not apply to a truncated Gram in which the full sums are missing, or to two separately positive blocks lacking $D$.

If only a section $S$ of actual rows is kept and one adds formal columns for the entire cut sums, all the normalized columns $c/\lambda_A$ coincide in the $K$ metric. Their Gram with section rows is $\mathbf1_S$, and their squared norm is $N$ since $|U_A|=N\lambda_A$. In the $\Gamma$ and joint block they are just the anchor. Schur elimination therefore imposes precisely the extra companion inequality
$$
(K-\Gamma)_S-\frac{(\mathbf1-a_S)(\mathbf1-a_S)^{\mathsf T}}{N-1}\succeq0 .\tag{3}
$$
The anchor row is zero. This projection does **not** assert that omitted individual columns sum to the formal column in some extension.

[Exact check](projector_checks.py): the old sparse signed $J$ passes (3) **in isolation**: the prior rational non-anchor dominance margin minus $1023/65535$ is at least $2601648998281697/7077780000000000>0$. The old unsigned $H$ atoms also pass (3): each atom's companion is a sum of indicator outer products of non-anchor cosets, and $\mathbf1-a$ is their sum. Each has at most 8,191 such cosets; Cauchy with divisor $65,535$ suffices. Averaging the **augmented** matrices preserves PSD. This is not a repair of the signed $J$ in (2).

## 3. Complete five-site coefficient test of the archived diagonal

**Inputs and scope.** Take $a$ on all physical labels from `882ce4b8/extended_primal.json.gz`, and its means on all $H=L\cup G$. In cycle positions the four pairs are $(0,2),(4,6),(1,3),(5,7)$; $L$ labels have equal nibbles on each pair, $G$ labels differ by 4 on each. Off $H$ choose zero means as a *primal ansatz*. Do not use the first moments as if they were the pure-state amplitudes, or read the signed cubic entries as $M$. [Exact trace check](projector_checks.py) gets the prescribed mass at each of the 256 specified supports-or-subsets by contracting the archived pair cells with the actual oriented site masks, in particular the $w=0$ rows for all 56, 28 and 8 target cuts.

**Construction of $M$.** Start with independent centered coordinates on the surviving signed $\langle\pi,+g\rangle$ label orbits, with means $m_u$ and variances $a_u-m_u^2$. Transport their signs to the physical labels; an unmatched off-diagonal entry is initially $m_um_v$. This defines a PSD matrix including the anchor, and the archive satisfies $m_u^2\le a_u$. On a five-set $A$ the only non-anchor terms in (1) that survive have **both** legs of exact support $A$. For $w\ne0$, after removing the two possible anchor contributions, the required coefficient is $14m_w$. Baseline contributions thus come only from two legs in $H$ or from two signed representatives of the same orbit. The latter are enumerated as $v=\pi^ku$ or $\pi^ku+g$, with the local Pauli signs and deduplication. No other baseline nonzero term is dropped.

For a deficient output $w$ on a representative cut choose all unordered pairs $u,v=u+w$ satisfying:

1. Both have exact support $A$, both are outside $H$, both have positive $a$, and both have **no nibble 4** there.
2. They commute, so $\gamma=\gamma(u,v)=\pm1$.

Call the legs fresh. Give such a pair centered covariance $h_{A,w}\gamma\min(a_u,a_v)$ and extend to both signed orbits. A five-set has four distinct rotates, and each $g$-translate of a fresh leg has weight eight. Hence a fresh orbit has only **one** label of support $A$. On the 56 five-site equations there is no unintended coupling except simultaneous rotation to the required rotated equation. For fixed $w$, a fresh orbit row meets at most one neighbor. With $C_{A,w}=\sum_{\text{ordered fresh pairs}}\min(a_u,a_v)$, take $h_{A,w}$ equal to the exact baseline deficit divided by $C_{A,w}$. These corrections set all requisite coefficients, including zeros. Diagonal dominance proves positivity of the **one common** centered covariance: its off-diagonal absolute row sum is at most $a_u\sum_w|h_{A,w}|$ on fresh rows (where $m_u=0$); distinct cut orbits have disjoint fresh rows. All other centered rows are unchanged. This implicitly describes every entry, without allocating a dense matrix.

[Verifier](all_five.py) and [saved point](five_scales.json), in cycle-position order:

| Number of cut representatives | Deficient output rows per representative | Upper bound on $\sum_w|h_{A,w}|$ |
|---:|---:|---:|
| 2 | 0 | 0 |
| 8 | 13 | $7148/10000$ |
| 4 | 44 | $13/10000$ |

For each cut the script indexes the $16^5$ local Paulis, enumerates every possible nonzero baseline contribution and computes capacities by exact integer multiplicity sums. Rows not listed have zero deficit and receive no correction. The 14 representatives cover all 56 cuts; this is **all $56\cdot16^5$ scalar coefficients**, not an orbit-average residual. The orbit projection was used only for the true signed turn and parity identities, not to impose extra symmetry on an unknown state.

[Separate one-row check](raw_five.py): for $w=(4,4,0,0,4,6,0,2)$ on $A=(0,1,4,5,7)$, $m_w=-1/27$. Among the 134,448 unordered commuting double-full pairs none has both legs in $H$ or in the same signed orbit. Thus the independent baseline gives zero instead of $-14/27$. The 54,848 fresh edges have ordered capacity $21198060037151/4800000000000$ and common scale $-22400000000000/190782540334359$. Including the anchors gives exactly $-16/27$. In particular, failure of independent zero covariance is not failure of the archived diagonal.

**Two real limitations of this point.** [Higher-row evaluator](higher_rows.py) sums mean products on $H$, signed same-orbit squares, and the stored fresh-edge corrections for specific larger cuts. It solves the small equations $(I+\pi^k)u=b$ cycle-by-cycle rather than enumerating $16^7$ pairs. At the six-site output $(0,4,0,4,2,6,2,6)$ on its support, left minus right in (1) lies strictly between $-19$ and $-18$; at the seven-site $(6,6,2,2,6,4,2,0)$ it lies strictly between $12$ and $13$. Exact fractions are in the [output](higher_rows.out). Neither is an infeasibility bound after varying the missing covariances.

More fundamentally, the mean with zeros outside $H$ is **not** supported in $V$: every $H$ label has XOR zero around each four-cycle, whereas $\operatorname{tr}(P_u T)\ne0$ requires XOR 4 around **each** cycle, by taking the local Pauli trace around the cycle with its one $D$ insertion. Thus the proposed mean gives $\langle T\rangle=0$, not $-i$. The archive specified means on $H$, not this off-section extension. This is why the large positive result concerns the signed-orbit test only, not the full literal-sector SDP.

## 4. A rational separator for the *signed* archived primal

For any commuting triple $i,j,k=i+j$ put $s=\gamma(i,j)$ and $v_z=a_z-m_z^2$. The centered scalar moment block bounds its covariances $c_{uv}=M_{uv}-m_um_v$. In (2), center the Gram vectors as $Y_i=(r_i-m_i)P_i\psi$, $Y_j=(r_j-m_j)P_j\psi$. They have squared norms $v_i,v_j$. Direct expansion gives
$$
s\Gamma_{ij}-m_im_jm_k=s\langle Y_i,Y_j\rangle+m_i c_{jk}+m_j c_{ik}.
$$
The inner products here are real ensemble Gram entries, so the same linear expansion holds for a pseudo-Gram. The PSD tests on $Y_i\pm sY_j$ and on the two centered scalar pairs with positive diagonal weights $19,1/19$ imply
$$
\left|\Gamma_{ij}-s m_im_jm_k\right|
\le \tfrac12(v_i+v_j)
 +\tfrac12|m_i|(19v_j+v_k/19)
 +\tfrac12|m_j|(19v_i+v_k/19). \tag{4}
$$
Thus (4) at fixed means is a **rational PSD separator**, with no high-precision eigenvalue guess: the scalar inequalities are just $19X^2\pm2XY+Y^2/19\ge0$. This is a consequence of the joint test, **not** of the isolated quadratic convolution (1).

Take the following three physical labels (cycle order):

| | Nibbles | $m$ | $a$ |
|---|---|---:|---:|
| $i$ | $(2,2,2,2,2,2,2,2)$ | $-4/81$ | $122014379/50000000000$ |
| $j$ | $(6,6,2,2,6,4,2,0)$ | $-1/324$ | $279023/25000000000$ |
| $k$ | $(4,4,0,0,4,6,0,2)$ | $-1/27$ | $98824417/50000000000$ |

Here $s=+1$. The upper endpoint in (4) is exactly
$$
-297890081933/126217237500000000<-1/430000.
$$
No two different legs are one-turn mates, even after $g$ translation. The signed `a777450f` recipe sets all such non-anchor triangles to zero, in contradiction with (4). [Checker](signed_probe.py) uses the archived decoder and independently reconstructed class-0 means; among the **non-turn** commuting unordered quotient triangles in $J$ with nonzero mean on all three legs it finds 128 negative separators by (4), testing the three distinguished-leg choices. This goes beyond the 56 negative turn triangles already *present* in the signed point. We have not excluded a general signed completion on $J$, let alone on $H$.

**A repair with literal-sector support on the separating subalgebra.** Generate $S/\langle g\rangle$ by $i,k,\pi k$: eight commuting labels, with all multiplication signs positive on these representatives. In order $0,\ldots,7$ of the three binary generators, the turn's coordinate orbits are $\{0\},\{1\},\{2,4\},\{3,5\},\{6\},\{7\}$. Perturb the archived means by independent centered rational noises on the five non-anchor orbits: values $-t,0,t$ with probabilities $v/(2t^2),1-v/t^2,v/(2t^2)$, where $v$ is that orbit's archived variance. The five $t$'s are $(1/500,1/40,1/500,7/100,7/100)$. For every outcome $s=(s_b)$ the inverse signed-character transform $p_s(z)=2^{-3}\sum_b(-1)^{b\cdot z}s_b$ is a probability distribution, with minimum $26749/324000$ over all 243 outcomes and characters.

This is physically realizable **on the specified rows**, not just a scalar distribution. The 8,192 Bell-orbit vectors $O_l$ spanning $V$ diagonalize the compressions of $H$ (they need not diagonalize every uncompressed Pauli). On $S$ their eight expectation profiles are the equally weighted character averages on the six orbits of the swap of character bits 1 and 2. The checker verifies this on every $O_l$ by Gaussian integer contraction with the literal turn phases, and verifies positive archived mass $p(E)$ on all six profiles $E$. Reweight each $p_l$ inside $E$ by $p_s(E)/p(E)$ and take the normalized sector vector with the square roots of these weights as orbit amplitudes. Its eight expectations are exactly $s$. Averaging restores **every** archived orbit mass $p_l$ and hence all $H$ first moments. It matches the archived second diagonals on $S$, not all of $H$. Its common $\Gamma_{ij}$ is $-1/177147$, not zero. Both physical Grams, $M$, their coupling (2), and literal-sector support hold on these probes by construction. The small companion has non-anchor dominance margin at least $283962346431373/327675000000000$ after (3), so adding all the formal aggregate columns also works. This does not impose (1) with every omitted individual raw entry from this ensemble.

**A common projected primal, not two incompatible local tests.** All 64 second moments on $S$ agree exactly with the restriction of the global signed-orbit $M$ in §3: noises on different turn orbits are independent, and none of §3's fresh legs belongs to $H$. Since $S$ is closed under XOR, this identifies *every* $D_{wu}$ needed in (2) on $S$. We can therefore keep §3's full $M$, all 56 five-site convolutions, and the repaired joint block (2) and companion on $S$ **simultaneously** at the archived diagonals. The genuine sector ensemble realizes the projection onto $S$; no common global sector ensemble or full physical Gram extension is implied.

## 5. Controls and remaining test

* **Unrestricted $(8,4)$, same common blocks.** Replay the exact 95+95 rational PSD blocks of `a777450f/control.py`. Keep their $\Gamma$ and their weight-uniform $a$, take $m=e_0$ and $M=\operatorname{diag}(a)$. Then $C=I$, $D=e_0 a^{\mathsf T}$, so (2) is equivalent to $\Gamma-aa^{\mathsf T}\succeq0$, already implied by its anchor. All nonidentity rows of (1) vanish on both sides; the identity and translated sums are verified exactly. $\Omega$ for this diagonal point has eigenvalues $b_u/N$ in the vectorized Pauli basis, with $b$ the nonnegative transpose-signed Pauli Fourier transform and zero at antisymmetric vectors, as checked by the existing control. Thus $F\Omega=\Omega$. This is a relaxed primal, not an unrestricted AME.
* **Seven-qubit negative at the joint Gram level.** For a fixed five-set, let $E_4,E_5$ indicate its weight-four and weight-five labels. By the companion argument, for each of its five four-subsets the exact-support indicator maps under $\Gamma$ to $a$ (cut factor 2 minus the anchor; weights 1–3 vanish). Thus $\Gamma E_4=5a$ and $\Gamma E_5=(8-1-5)a=2a$, so $E_5^{\mathsf T}\Gamma E_5=4$, $E_5^{\mathsf T}\Gamma E_4=10$. Distinct commuting weight-five **qubit** Paulis on five sites have even-weight product: at a common nonidentity site a distinct nonidentity pair anticommutes. A surviving nonidentity product must have weight four. Conversely a surviving commuting weight-five/weight-four pair has odd product, hence weight five. The map $(u,v)\mapsto(u,u+v)$ preserves the cubic entry and pairs all off-diagonal nonzero contributions in the first sum with the second. Its diagonal contributes $\sum_{\mathrm{wt}=5}a_u=2$. This gives $4=2+10$, an exact contradiction for $((7,1,4))_2$, without importing the infeasibility of a stronger hierarchy.
* **Eight-qutrit negative.** Positivity of the all-antisymmetric local-replica projector requires $\sum_j(-1)^j\binom8j3^{-\min(j,8-j)}\ge0$ (multiply its probability by $2^8$). The exact value is $-32/81$. No ququart bracket rule is used for this control.
* **Genuine target-sector positive subsystems.** [Sector checker](sector_controls.py) verifies the literal $i^3$ twists in the earlier twelve graph records and computes all binary cross ranks for one-, two-, three- and four-site marginals. A graph cut of binary cross rank $r$ has $2^r$ equal Schmidt coefficients by binary-character orthogonality. Every smaller cut has full rank in all twelve states, so all of (1), at all 5/6/7 sites, hold for their *actual* moments. The previous nine-mixed-orbit barrier therefore still holds after imposing these new equations and physical PSD/support: each of the 220 choices has one common state. The six records with sole failing orbit $0123,0124,0126,0135,0147,0236$ fail only balanced supports with sorted opposite-pair occupancies $(0,1,1,2)$. Weight-four $H$ labels have patterns $(0,0,2,2)$ or $(1,1,1,1)$, and smaller supports are flat. Hence these six actually pass **all** class-0 low-weight zeros as well. None passes all global four-site zeros. These are controls, not a resurvey of graph nonexistence.

**Remaining gap.** There is no global sector-supported moment matrix here satisfying the full joint constraints, and no separating dual for the entire feasible region. Excluding the archived signed fill does not force its diagonal or its orbit masses on an AME state. To test C3 rather than that fill, keep $a,m$ free and impose full $\Pi$ support and common crossed entries $D$; use global swap sewing or the full companion/row kernel instead of treating millions of already-implied projector equations as independent. Do not truncate a full cut sum to the labels that happen to be stored. Even exact feasibility of that larger relaxation would not give rank one or a state.

### Replay

From this directory, without Python `-O`:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$env:OPENBLAS_NUM_THREADS='1'; $env:OMP_NUM_THREADS='1'; $env:MKL_NUM_THREADS='1'
foreach ($s in 'projector_checks','all_five','raw_five','higher_rows','signed_probe','sector_controls') {
    & $py -B ".\$s.py"
    if ($LASTEXITCODE) { throw $s }
}
```

`all_five.py` compares the regenerated rational data to `five_scales.json`; `--save` is optional regeneration. All proof decisions use integers, rational arithmetic, exact signs, or Gram factorizations. No second implementation of an SDP solver, board lease or public post. Provenance: [literature tricks](../../literature_tricks.md), [board survey](../../prior_work_board.md) and its [saved brief](../../board_prior_notes_2026-12-10.txt), [C3 plan](../../qed/l3-certified-53689d8c/plan.md), reviewed [`882ce4b8`](../882ce4b8-508f-4f13-a6be-705e65039ac0/review_1.md) and [`a777450f`](../a777450f-008e-4a32-9cbb-76330ceb9589/review_1.md). Prior notes provided leads; the exact scope above is determined by the stated equations and reproducible checks.
