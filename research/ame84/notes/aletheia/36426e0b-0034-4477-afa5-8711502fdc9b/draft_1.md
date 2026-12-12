# The $2\sqrt3-3$ state: an exact encoded tensor and a local minimum, not a sector-wide bound

**Claim and scope.** Write $V=\ker(T+iI)$ for the specific twisted permutation below. There is an explicit algebraic unit vector $\psi_*\in V$ with all 35 cut errors exactly $c=2\sqrt3-3$. The saved optimizer agrees with it, after two repeated local gates and a global phase, to **$3.30\times10^{-8}$ in vector norm** (numerical, not an assertion that the binary checkpoint equals an algebraic number). The value is the exact minimax on a complex projective line inside $V$. The ideal state is a **strict local minimum modulo local unitaries in the entire pure-state space** (computer-assisted). Neither result establishes the global minimax on $V$.

| Question | Result | Status |
|---|---|---|
| Why 32,640 entries? | Exactly that many words occur in the orbit basis of $V$; the checkpoint uses every allowed orbit. | Exact count; numerical checkpoint |
| Why this radical? | Two classes of cuts cross, 19 against 16, on an explicitly encoded line. | Proved from exact finite identities |
| What is the 48? | $\mathrm{GL}(2,3)$ preserves the purity fingerprint. Only a **dihedral group of order 8** lifts to LU-compensated party permutations of $\psi_*$. | Computer-assisted exact |
| Full-space behavior? | Positive KKT weights and an exact positive-curvature certificate on the critical tangent normal to the LU orbit. | Computer-assisted exact for $\psi_*$; numerical for checkpoint |
| Global obstruction? | A lower bound $1/\sqrt5$ on the four-dimensional encoded eigensector, not on all 8,192 dimensions. A separate exact three-vector ensemble defeats **every fixed weighted-average-of-squared-errors** proof of the proposed sharp bound on $V$. | Computer-assisted exact; full-$V$ question **open** |

Throughout, for a unit vector $s$ and $|C|=4$, let $M_C$ be its $256\times256$ flattening and $\rho_C=M_CM_C^\dagger$. The **error** is $e_C=16\|\rho_C-I/256\|_F$; its **square** is $f_C=256\operatorname{tr}\rho_C^2-1$. Write $F=\max_C f_C$. One representative per complementary pair suffices. For smaller subsets use $4^{|C|}\operatorname{tr}\rho_C^2-1$ as squared defect. “Exact” below means elementary derivation and/or reproducible finite arithmetic, not formal verification in a proof assistant.

## 1. Reconstructing the eigenspace and archive

**Proved / exact census (`replay.py`).** Site $j$ moves to $\pi(j)$, with $\pi=(0\,4\,2\,6)(1\,3\,7\,5)$. After permuting, apply $D=\operatorname{diag}(1,1,-1,-1)$ at sites 0 and 1: $T=D_0D_1P_\pi$. In particular $T^4=D^{\otimes8}$, not the identity. On a word orbit $x_0,\dots,x_{\ell-1}$, write $T|x_j\rangle=d_j|x_{j+1}\rangle$. A basis vector exists precisely if $\prod d_j=(-i)^\ell$. Its coefficient at $x_0$ is $1/\sqrt\ell$ and the recurrence is $b_{j+1}=i d_j b_j$.

| Word orbit length | Product $+1$ | Product $-1$ | Retained |
|---:|---:|---:|---:|
| 1 | 8 | 8 | 0 |
| 2 | 56 | 64 | 64 |
| 4 | 8,128 | 8,192 | 8,128 |

Thus $\dim_{\mathbb C}V=8192$ and the allowed support is $2(64)+4(8128)=32640$. The short orbits matter; “one complex amplitude per four words” is not quite correct.

**Numerical.** `evo/best_state.npy`, the team's `shared_best.npy` and `symmetry/verified_s1.npy` had SHA-256 `6880649225bf4b18169d462abe08c1e53883e286d2ea35cd931cfa74a1da698e`. The last is pinned for replay. `symmetry/cand_V1_44.npy` differs from it in norm by $2.37\times10^{-16}$. The twist residual is $1.29\times10^{-16}$ and orbit readback residual $9.75\times10^{-17}$. All 8,192 orbit coefficients are nonzero. There are 8,159 distinct **nine-decimal rounded** moduli *including zero*; this is not an exact multiplicity invariant. Direct normalized Gram-residual errors run from 0.4641016151377543 to 0.4641016151377552. Differences at this scale depend on summation and normalization. No optimization rerun or random seed is needed to reproduce the tensor below.

## 2. A three-logical-qubit encoding

**Definition / computer-assisted exact check (`model.py`).** Regard each party as two binary digits, big-endian by party. Use the commuting signed generators $(a,b,k)$ below: $X^aZ^b s=i^k s$, where $a,b$ are 16-bit masks in hex (the rightmost party is least significant). Equivalently, $s_{x\mathbin{\mathrm{xor}}a}=i^{-k}(-1)^{b\cdot x}s_x$.

```
(0000,319b,2) (0000,9b31,2) (1001,097e,2) (0044,4730,2) (000a,1c31,2)
(c003,00d9,3) (a802,19f7,2) (8403,0105,3) (a202,1824,2) (a104,5625,1)
(2080,4830,0) (8020,0087,2) (a014,08a6,3)
```

In order, place eight logical amplitudes at words `01 05 10 14 22 26 33 37` (hex), each divided by $\sqrt{2048}$; extend by the recurrence and set all other entries to zero. Call this isometry $E$. There are two independent diagonal checks and eleven independent shifts; the eight disjoint orbits of size 2,048 exhaust their joint eigenspace. The script checks closure, phases and all generators on all eight columns. In particular this is a stabilizer **code**, not a claim that the vector is a stabilizer state.

With

$$
v_0=(1,1,i,i,-i,1,-1,i),\qquad v_1=(0,1+i,0,1+i,-1-i,0,-1-i,0),
$$

put $\psi(u)=E(v_0+u v_1)/\|v_0+u v_1\|$, and include $\psi(\infty)=Ev_1/\|v_1\|$. Both columns obey $T=-i$ exactly. Our algebraic tensor is

$$
u_*=\frac{\sqrt{1+2\sqrt3}-1}{2},\qquad \psi_*=\psi(u_*).
$$

It has 16,384 nonzero entries in this canonical basis. The original, less sparse frame is not required by the entanglement data.

**Numerical identification, not proof by recognition.** Reduced operator Schmidt spaces of the eight exceptional triples suggested Pauli axes: four triples have local operator ranks $(1,1,1)$, four have $(3,3,3)$. `frame.py` also uses four-party marginals to recover the axes. `stabilizer.py` finds signed Pauli stabilizers by a Walsh transform and reads amplitudes on their cosets. A frozen gauge in `replay.py` is simpler for verification: use one block-diagonal $4\times4$ unitary at the four even sites and another at the four odd sites. These gates commute with the stated twist, and transform the pinned file to within $3.30\times10^{-8}$ of $\psi_*$ up to phase. The following exact identities are checked on the **specified formula**, independently of the fit.

## 3. Why all cuts agree and what the symmetry group is

**Proved from computer-assisted exact Pauli counts (`model.py`, `line.py`, `incidence.py`).** The squared defect on a subset is the sum of squared expectations of its nonidentity Hermitian Pauli strings (orthogonal trace basis). Any string anticommuting with a code generator has expectation zero. On each four-set there are exactly eight supported strings in the binary centralizer, identity included. Solve the binary commutation equations, read each induced eight-dimensional signed permutation on the coset representatives, and take its quadratic form on $v_0+u v_1$. This avoids diagonalizing any floating Schmidt matrix.

For complex $u=x+iy$, put $h=|u|^2+x\ge-1/4$. The norm squared of the logical numerator is $8(1+h)$. There are just two cut polynomials on the line:

| Cut class | Number of splits | Squared error |
|---|---:|---|
| A | 19 | $(h^2+2y^2)/(1+h)^2$ |
| B | 16 | $3(1+4y^2)/(4(1+h)^2)$ |

Hence the maximum error is at least $\max(|h|,\sqrt3/2)/(1+h)$. For $h\le\sqrt3/2$ use the second numerator; for $h\ge\sqrt3/2$ use the first. Equality in the minimum occurs for $y=0$, $h=\sqrt3/2$, i.e. $u=u_*$ or $-1-u_*$. The minimum is $\sqrt3/(2+\sqrt3)=2\sqrt3-3$; the point at infinity does not lower it.

**Single-cut consequence, proved.** $\psi(0)$ is exactly flat on every A cut; $\psi(\infty)$ is exactly flat on every B cut. Thus each individual cut has a perfect witness satisfying the **whole** twisted eigencondition. This is not a corollary of prior `necessary-conditions/draft_2.md` Prop. 3.3: as its second review notes, the earlier flat witnesses impose the cut stabilizer for a different list of groups.

**Computer-assisted exact spectra.** Write $s=1/(2+\sqrt3)=2-\sqrt3$, so $c=\sqrt3\,s$. For $\psi_*$ the scaled residual $4^{|C|}\rho_C-I$ is:

- type A: $cP$ for a signed traceless Pauli involution; its eigenvalues are $\pm c$ in equal numbers;
- type B: $s(P+Q+PQ)$ with independent commuting signed Pauli involutions; its eigenvalues are $3s,-s$ in proportions $1:3$;
- zero on all singletons, all pairs and 48 triples.

The A triples are `057,123,145,367`; the B triples are `016,034,247,256`. All 70 four-sets are nontrivial, 38 of type A and 32 of type B. Thus equal purities do **not** imply equal spectra. The eight triples, uncoloured, are the affine lines missing zero in $\mathbb F_3^2$; a site labelling is printed by `incidence.py`. The faithful linear action has order $(9-1)(9-3)=48$; exhausting $S_8$ gives no further permutations. These are precisely the symmetries of the subset-purity fingerprint (complements determine the remaining purities), equivalently of its invertible subset-Möbius transform. Preserving the actual spectra leaves only eight.

**Computer-assisted exact symmetry classification of $\psi_*$ (`lifts.py`).** The permutation image of the projective on-site-unitary/permutation stabilizer is the entire group of eight. It contains $\pi$ and the reflection $(1\,3)(4\,6)(5\,7)$, which inverts $\pi$. The script constructs the latter using two repeated local Clifford matrices and a Pauli correction, verifying proportionality by cross-multiplication on both coefficient polynomials. Plain permutations alone fix the canonical ray only for the identity.

The kernel (on-site unitaries modulo scalar phases) has order $2^{13}$: it is exactly the signed code stabilizer projectively. Here is why the finite Clifford check suffices. On type A the product-Pauli line is fixed by the marginal. On every type B at least three sites distinguish all three summands by pairwise orthogonal local factors (verified for all 32 four-sets). Group the modes into three blocks with three independent columns each. Contracting one block gives a space $\{\sum_j t_j a_j\otimes b_j\}$ whose only rank-one lines are the three individual products, by matrix rank in the two independent bases. This identifies the three product summands up to permutation and factors up to scalars. Across cuts all 15 nonidentity Pauli axes occur at each site. A local symmetry therefore permutes these axes, hence induces a binary symplectic permutation of them. Of 720 possibilities per site only the identity is consistent with the fixed cuts for the kernel. A unitary fixing all Pauli axes is Pauli up to phase: match the signs on four independent generators with a Pauli and use scalar commutant. An extra stabilizing Pauli would commute with the code stabilizer and induce a nontrivial logical Pauli fixing $v_0+u_*v_1$; none of the 63 does. No antiunitaries are counted.

## 4. Full-space KKT and curvature

**Numerical checks (`local_test.py`, `curvature.py`).** With real inner product $\operatorname{Re}\langle\cdot,\cdot\rangle$, the sphere gradient of $f_C$ is $4(256\,\mathrm{unflatten}_C(\rho_C M_C)-(1+f_C)s)$. For the checkpoint the all-cut tangent Gram has four resolved eigenvalues (smallest 7.43257, largest 55.13992), and a strictly positive convex combination of gradients has norm $6.46\times10^{-8}$. For $\psi_*$ the residual is below $10^{-14}$. On the model the reduced critical projective tangent in the code has smallest weighted Hessian eigenvalue 0.663230. Outside the zero syndrome the numerical nullity is 120 (the $8\cdot15$ LU velocities); no eigenvalue below $-10^{-8}$. Direct physical-space second derivatives at four selected directions agree per cut with the block computation to $3.4\times10^{-13}$. No conclusion here requires a positive Hessian in directions with nonzero first-order maximum slope.

**Computer-assisted theorem.** On the unit sphere of $(\mathbb C^4)^{\otimes8}$, $\psi_*$ is a strict local minimum of $\max e_C$ **modulo its LU orbit**. Not merely stationarity inside $V$.

1. **Exact stationarity (`stationary.py`).** Cut gradients take five values (A: groups of 8,8,3; B: 8,8). Give each A group total mass $2/\sqrt3-1$ and each B group total mass $2-\sqrt3$, uniformly within each group. All weights are positive and total 1. The weighted sphere gradient vanishes: terms with nonzero expectation act in the code, and the 16 real code coordinates of the cleared numerator reduce to zero modulo $4u^2(u+1)^2-3$.
2. **Full Hessian blocks.** For a Hermitian Pauli $P$ let $m_P=\langle\psi_*|P|\psi_*\rangle$. For a real sphere tangent $\eta$ the second derivative of $m_P^2$ on the great circle with initial velocity $\eta$ is

   $$
   8(\operatorname{Re}\langle\eta|P|\psi_*\rangle)^2+
   4m_P\bigl(\langle\eta|P|\eta\rangle-m_P\|\eta\|^2\bigr).
   $$

   Sum over nonidentity strings in each cut and use the KKT weights. The code stabilizer splits the full tangent calculation into $2^{13}$ orthogonal syndrome spaces of complex dimension eight. On sector $j$ choose a Hermitian Pauli representative $E_j$ and write $\eta=E_j E v$. In the second term only zero-syndrome $P$ contribute; conjugation by $E_j$ supplies a commutation sign. In the first term only syndrome-$j$ Paulis contribute; $E_jP$ is a logical Hermitian Pauli up to $\pm1,\pm i$. The real-versus-imaginary choice is exactly their commutation parity. This gives real $16\times16$ blocks with no omitted off-diagonal blocks. Including the identity in the first term only extends the zero-syndrome form in the radial direction; it vanishes on sphere tangents.
3. **Certificate (`certify_curvature.py`).** Augment this weighted form by the squares of all 35 first derivatives and the squared real inner products with the radial, phase and 120 site-Pauli orbit velocities. These additions vanish on the *critical normal slice*: tangents normal to the LU orbit on which every cut derivative vanishes. The augmented matrix is $>\tfrac18 I$. To check the inequality, Arb encloses the scalar radical expressions at 100 bits; each primitive block summand is rounded to an integer at scale $2^{20}$, explicitly checking an error $<1$ in scaled units per entry. There are at most 927 summands per entry; thus the block operator error is $\le16\cdot927$ scaled units. Subtract this budget and $2^{20}/8$ from each integer diagonal. For each of the 8,192 blocks an eigensolver merely **proposes** an integer congruence $R$; the verifier checks strict positive diagonal dominance of $R^\top D R$ using integer arithmetic, with overflow guards. A positive congruence implies $R$ nonsingular and $D>0$. The smallest integer dominance margin in this run was 83,066,270,196. No float eigenvalue sign or float SDP status is used as a certificate.
4. **Local sufficiency (proved).** Suppose off-orbit states with $F\le F(\psi_*)$ approach the orbit. Align to a closest orbit point using compactness of the local unitary group. A subsequence of unit displacement directions tends to a sphere tangent normal to the orbit. All individual first derivatives on it are nonpositive since all cuts are active; positive KKT masses force them all to vanish. The weighted smooth sum is stationary and has positive second variation on this limit direction by step 3. Taylor expansion on the sphere then makes the weighted sum strictly larger, a contradiction. Monotonicity transfers the claim from $F$ to $\max e_C$. This proves a neighborhood result, not a basin-size or global result, and does not assert exact stationarity of every rounded checkpoint.

## 5. What can and cannot give a global bound

**Larger restricted bound (computer-assisted polynomial identity and proof, `subsector.py`).** The whole code intersects $V$ in complex dimension 4, with unnormalized logical chart

$$
J(a,b,c',d)=(a,b,ia,c',-c',d,-b,id).
$$

Use $\|(a,b,c',d)\|=1$ and divide $J$ by $\sqrt2$. On this chart only three different squared cut functions occur. Denote the ones on `0123,0126,0127` by $A,B,C$. Put $e=|a|^2+|d|^2$, $o=|b|^2+|c'|^2=1-e$, $X=2\operatorname{Re}(\bar a d)$, $Y=2\operatorname{Re}(\bar b c')$. With $S=\langle IX-YZ\rangle$ and $L=\langle XI-ZY\rangle$ in these two logical qubits (here the letters in Pauli products have their usual meanings), direct expansion gives

$$
\begin{aligned}
A+B&=2eo+(X-Y)^2+(|a|^2-|d|^2)^2+(|b|^2-|c'|^2)^2+(S^2+L^2)/2,\\
C&=(e-o)^2+2(|a|^2-|d|^2)^2+2(|b|^2-|c'|^2)^2.
\end{aligned}
$$

Thus $F\ge eo$ and $F\ge1-4eo$, so $F\ge1/5$ on this entire intersection. The target $c^2=21-12\sqrt3$ is about 0.2153903, slightly higher. **Numerical only:** all 100 fixed-seed epigraph minimizations on this four-dimensional intersection returned maximum error 0.4641016 to seven decimals. They are not a proof of sharpness there, much less on $V$.

**Exact barrier to a natural spectral proof (`barrier.py`).** Take the three normalized vectors $EJ(y)/\|J(y)\|$ with

$$
y_1=(0,-1+i,-1-i,0),\quad y_2=(2,-2+i,1-2i,-2),\quad y_3=(2,-1,-1,-2i).
$$

They obey the whole twisted eigencondition. Their cut errors **squared** are exactly:

| Number of splits | Vector 1 | Vector 2 | Vector 3 |
|---:|---:|---:|---:|
| 16 | 0 | $16/81$ | $9/25$ |
| 16 | 0 | $8/27$ | 0 |
| 3 | 1 | $1/81$ | $9/25$ |

Mix the **lists of squared errors** with probabilities $(135,729,200)/1064$. On every cut the result is $27/133<c^2$. Consequently for *any* fixed cut weights summing to one, some pure vector in $V$ has weighted sum $\le27/133$. In particular a lowest-eigenvalue bound for a single convex combination of cut swaps compressed to $\operatorname{Sym}^2 V$ cannot prove the proposed constant: the same ensemble of tensor squares is available there. This is not an optimizer for the maximum and **not a counterexample** to $F\ge c^2$; the cut with large error can depend on the vector. The argument does not rule out nonlinear or state-dependent coupled-cut inequalities.

**Remaining gap.** The line and the encoded four-dimensional sector impose 13 Pauli checks that a general vector in $V$ need not obey. Neither the local second-order proof, the four-dimensional inequality, nor single-cut flat witnesses control the rest of the 8,192-dimensional eigenspace. No proof or refutation of the proposed global bound on that eigenspace is given. A successful sharp obstruction must use more than the fixed weighted cut expectation tested above. There is no inference outside the stated symmetry restrictions.

## Reproduction and provenance

All work products are in this directory. From it, using the requested Python:

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
foreach ($s in 'replay','model','line','incidence','lifts','subsector','barrier','local_test','curvature','certify_curvature','code_minimax') {
    & $py -B "$s.py"
    if ($LASTEXITCODE -ne 0) { throw "Failed: $s" }
}
```

`replay.py --emit` additionally writes `canonical_state.npy` **here**. `frame.py` and `stabilizer.py` record the numerical discovery procedure; the exact checks do not need to rediscover a possibly platform-dependent gauge. Packages used here: NumPy 2.5.5, SciPy 1.18.1, SymPy 1.14.0, python-flint 0.9.0. See `checks.out` for the persisted verification output. Small Gaussian-integer Pauli matrices use exactly representable arithmetic; field identities, rational comparisons and the final positivity checks are distinguished above from approximate measurements.

Prior-work inputs: `notes/prior_work_board.md`, saved board brief `notes/board_prior_notes_2026-12-10.txt`, `notes/findings.md`, reviewed Aletheia work (especially `necessary-conditions/draft_2.md` and `review_2.md`), and team `55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0/symmetry` notebook, job code and logs. They motivated the hypotheses; the exact checks use the stated generators and local calculations, not a board claim, an SDP, a SAT failure, or a search timeout.
