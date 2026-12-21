# C3: an exact Pauli-pair SDP barrier, and where negative cubic entries are necessary

**C3 remains open.** The unsectored ququart three-point SDP below is **exactly feasible**, including its second PSD constraint. For the literal character $-i$, the reviewed rational diagonal and first-moment point extends to **both PSD matrices on the whole 131,072-label $L/G$ section**, including all its Pauli triangles and a twisted partial projector-sum identity. A certificate uses 13 rational weights. This is one common matrix on the section, not separate PSD checks on selected pairs.

There is a limit to this certificate. A new $3\times3$ moment inequality links a cubic entry to the **signed** first moment of its product. For the archived pair of diagonal and first-moment tables, it forces **3,168 oriented labels** to give a strictly negative cubic entry. In particular one entry is below $-3/8000$. This excludes *every entrywise-nonnegative completion* for those data once the new coupling is imposed, not all signed completions or all first-moment points. With the new coupling included we give a **different, common signed primal on a 2,048-label subalgebra**, with 56 negative quotient triangles.

## 1. Which SDP, and which symmetries?

Use the cycle order $(0,4,2,6;1,3,7,5)$, the original basis, $T=D_0D_1P_\pi$ in physical site numbering, and $V=\ker(T+iI)$. Write $N=4^8$, and $P_u$ for the Hermitian two-qubits-per-ququart Pauli with local nibble $(x_h,x_l,z_h,z_l)$, least significant bit first. For normalized pure $\psi$, $r_u=\langle P_u\rangle$ is real. For testing necessary convex constraints we can take averages over such states and put $a_u=\mathbb E r_u^2$, $m_u=\mathbb E r_u$. No stabilizer assumption is made. AME requires $r_u=0$ at every nonidentity ququart weight at most four.

The real cubic matrix and its companion are
$$
\Gamma_{uv}=\mathbb E\big[r_ur_v\,\mathrm{Re}\langle P_uP_v\rangle\big],
\qquad K_{uv}=a_{u+v},\qquad \Gamma\succeq0,\quad K-\Gamma\succeq0 .
$$
In fact, for one state let $\rho=|\psi\rangle\langle\psi|$, $R_u=P_u\rho P_u$. The real Hilbert–Schmidt Grams of $R_u\rho$ and $R_u(I-\rho)$ are precisely these two matrices. Thus the companion is valid **before** any group averaging. Anticommuting pairs have zero cubic entry. For commuting pairs, write $P_u P_v=\sigma P_{u+v}$; the same signed cubic occurs under all permutations of the triangle. Also $\Gamma_{00}=1$, $\Gamma_{0u}=\Gamma_{uu}=a_u$ and $\sum_v\Gamma_{uv}=N a_u$, the last identity using $\sum_v r_vP_v=N\rho$. The full model uses ququart MacWilliams with alphabet size 16 and normalization $N$, not the length-eight qubit transform.

Anglès Munné, Nemec and Huber, [arXiv:2408.10323](https://arxiv.org/html/2408.10323), §8.4, Eq. (145), include the difference companion. Anglès Munné and Huber, [arXiv:2603.19901](https://arxiv.org/html/2603.19901), §3, and their [self-dual Julia code](https://raw.githubusercontent.com/ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates/main/Selfdual-SDP.jl) concern **qubits**. Substituting 15 for 3 in their four-index parity rule is not valid: two distinct nonidentity local ququart Paulis can commute. Here the six local pair types are $00,0b,a0,aa,$ distinct commuting, and anticommuting. The Pauli Gram argument gives the ququart analogue without assuming that a qubit completeness theorem applies to ququart weight.

## 2. Positive and negative controls

For the unsectored control the symmetry is $\mathrm{Sp}(4,2)^8\rtimes S_8$. [`control.py`](control.py) takes the three archived rational triangle coordinates from `certify/r6s3_ame84_feasible_cert.json` and uses the existing `analysis/r6s3_sdp3.py` affine chart, **not** a new SDP implementation. It rechecks the affine equations and independently sums the $1,287=\binom{13}{5}$ pair histograms for the projector rows. The weight sums are exactly $(1,0,0,0,0,840,4620,21000,39075)$. The free point is $(701,1335,1838)/10^{12}$. Both PSD checks here are **rational**, not 50-digit numerical eigenvalue tests.

For clarity, let $(a,b,c,d,e,f)$ now be formal markers for the six pair types in order. The one-coordinate matrix on the unnormalized zero/nonzero orbit vectors is
$$
B=\begin{pmatrix}a&15b\\ c&d+6e+8f\end{pmatrix}.
$$
On the other two components the scalars are $d+e-2f$ and $d-3e+2f$: the anticommutation adjacency on 15 nonzero labels has degree 8 and square $4I+4J$ (two independent binary linear conditions for distinct rows). Its complement among distinct labels gives the commuting adjacency. For $s+m+l=8$ and $0\le j\le\lfloor s/2\rfloor$, evaluate the coefficients in $\det(B)^j\mathrm{Sym}^{s-2j}(B)(d+e-2f)^m(d-3e+2f)^l$ against the per-histogram entries of each matrix. This is ordinary tensor decomposition followed by the two-dimensional Schur–Weyl decomposition. In the orbit-*average* basis of the symmetric power of degree $k=s-2j$, the metric has entries $15^i/\binom{k}{i}$; multiplying by this diagonal gives symmetric rational forms. The code clears a common positive denominator, keeps integer polynomial coefficients, then performs exact symmetric elimination, requiring a zero pivot's remaining row to be zero. All **95 + 95 blocks**, orders 1–9, pass; full ranks including singular faces are in [`control.out`](control.out). Each family has 95 representation blocks before dropping zero/fixed rows; this is not intended as Jung's block-count convention.

Clarabel on the existing $\Gamma$-only margin control returned $-1.42\cdot10^{-10}$ (approximately) at $(8,4)$; the exact point, not that sign, decides the control. At $(7,2)$ the corresponding numerical margin was $-0.0054130$; the existing *stronger* three-copy affine control also reproduces rational inconsistency on 1,397 rows. At $(8,3)$ the alternating swap sum $\sum_{j=0}^8(-1)^j\binom8j3^{-\min(j,8-j)}=-32/81$ contradicts positivity of the all-antisymmetric projector. The [Jung record](https://doi.org/10.5281/zenodo.24978729) reports a ququart numerical control with a diagonal shift; we do not use that shift as proof.

## 3. Exact sector section and its size

$T^4=P_g$ for $g=(4,\ldots,4)$, and $P_g=I$ on $V$. Anticommuting labels have zero diagonal. For commuting labels $P_{u+g}$ agrees with $P_u$ on $V$ up to the canonical multiplication sign; the phase cancels for the Gram vectors $r_uP_u\psi$. Thus quotienting these rows by $g$ duplicates, rather than sums, Gram entries. Conjugation by $T$ gives $r_{\pi u}=\epsilon_u r_u$, where $\epsilon_u=(-1)$ to the number of high $X$ bits landing at the initial sites. On $\Gamma$ the two operator/expectation signs cancel. Independent rotations of the two cycles and common reversal **with complex conjugation** preserve the feasibility problem, not an arbitrary solution ray. On real cubic labels their effective action is $(C_4\times C_4)\rtimes C_2$ of order 32.

The raw order is $2^{32}$. On $g^\perp/\langle g\rangle$ before further zeros it is $2^{30}$. The 32-element group still has **36,032,121,996,845,056 ordered pair orbits** there; the largest multiplicity-space PSD block has order **67,137,024**. [`orbit_counts.py`](orbit_counts.py) computes these counts by characters. For a party permutation with $c$ cycles, a quotient label is fixed if rotated to itself or its $g$-translate. If any cycle is odd, only the first is possible and high-$X$ parity halves the count, giving $16^c/4$ after quotienting. With all cycles even, both are possible, parity is automatic, and the count is $16^c$. These are pre-zero counts for this subgroup, not a lower bound for all possible formulations.

In *cycle-position numbering* use the opposite pairs $(0,2),(4,6),(1,3),(5,7)$ in that order. On pair $j$, let $L_x$ put $(x_j,x_j)$ and $G_x$ put $(x_j+4,x_j)$, for $x\in\mathbb F_2^{16}$ packed as four nibbles. The section $H=L\cup G$ is a binary Pauli-label subgroup (phases forgotten), closed under products, $T$, the relative cycle shift and reflection. **Every pair in $H\times H$ is tested**, not just one orbit representative with independent entries. The numerical sizes are:

| Scope | Row count | Ordered pair orbits (order-32 group) | Largest block |
|---|---:|---:|---:|
| $H$ before $g$ quotient | 131,072 | — | — |
| $H/\langle g\rangle$ | 65,536 | 471,900,160 | 11,360 |
| Nonzero diagonal face of $\Gamma$ for this point | 24,761 | 51,665,497 | 3,449 |

The face reduction in the last row **does not** apply to the companion. All irrep multiplicities are in [`orbit_counts.out`](orbit_counts.out). The certificate below checks positivity on the entire section without allocating either matrix.

**A twisted partial projector equation.** In the four-pair Bell basis indexed by $t$, $L$ is the entire zero-displacement operator basis, $G$ the entire displacement-$\delta$ basis, $\delta=\mathtt{0x4444}$. The basis shifts follow from $P_uP_tP_v^{\mathsf T}$ on a pair. The second turn takes $t$ to $t+\delta$ up to phase, so $|\psi_t|=|\psi_{t+\delta}|$. By Hilbert–Schmidt orthogonality the Pauli expansion on displacement $s$ alone is $N$ times the matrix band $\rho_{t,t+s}$. Acting on $\psi$ it has entries $N\psi_t|\psi_{t+s}|^2$. The vectors for $s=0,\delta$ are therefore equal:
$$
\sum_{v\in L}r_vP_v\psi=\sum_{v\in G}r_vP_v\psi,\qquad
\Gamma(\mathbf1_L-\mathbf1_G)=0 .
$$
This tests entire cubic rows, not just equality of two total diagonal masses. Restricting the rows to $H$ retains the full sums on both sides.

## 4. A rational primal for the section

Take the **same** per-label $a$, Bell-shadow table, and 8,192 sector-orbit probabilities as `../882ce4b8-508f-4f13-a6be-705e65039ac0/extended_primal.json.gz`. We replayed its integer verifier: all signed zeros, affine identities, translated-bin tests and all 131,072 first-moment boxes pass ([output](base_replay.out)). The first moments also obey the signed relative shift and antiunitary reflection on this section. The 13 weights in [`packing.json`](packing.json) supply the new cubic coordinates as follows.

Work in $H/\langle g\rangle$. For an isotropic label subspace $C$ containing zero set $h_C=1_C$. Use the atom
$$
a_i^C=h_C(i),\quad \Gamma^C=h_Ch_C^{\mathsf T},\quad
K^C-\Gamma^C=\sum_{B\ne C,\ B\text{ a coset of }C}1_B1_B^{\mathsf T}.
$$
Both matrices are PSD. Inside $C$ all pairs commute, and $i,j\in C$ iff all their triangle labels are in $C$. This enforces triangle permutations and anticommuting zeros. Outside $C$ the atom imposes no positivity assumption on genuine quantum cubic coordinates. Nonnegativity is a property of *this construction*.

For each supplied $C$, **average its matrix** over the group that independently applies a local $\mathrm{Sp}(4,2)$ label map fixing 4 to both members of each opposite pair, independently swaps the two members, and permutes the four pairs. These linear maps preserve the symplectic bracket and $g$. They need not preserve $V$: this extra averaging is an ansatz for a feasible point, **not** a lossless reduction on states. Its orbits on quotient labels are precisely the multisets of four local ordered-pair cells, with the cell ranks computed using the simultaneous local map and pair swap, identifying the two multisets obtained by adding $g$. Indeed any multiset match is realized by a pair permutation followed by independent local matches. The true label symmetries of §3 are included.

In the Hermitian convention $\sigma(u,v)r_ur_vr_{u+v}$ is the raw cubic entry for a commuting pair. To check **independent signed substitutions** on that scalar monomial, first quotient $g$ using the sign rule above. The turn $R$ on these quotient labels is an involution. If independent rotations of the three legs of $x+y+z=0$ again give a triangle, the toggled differences among $(I+R)x,(I+R)y,(I+R)z$ must sum to zero. Their full sum is zero, so, except for fixed legs, the only choices are none or all (two equal nonzero differences can occur only when the third is zero). Simultaneous rotation preserves the physical phase-weighted cubic; toggling a fixed leg has trivial effective sign on every surviving label, and inconsistent labels already have zero rows. The same applies after permuting the legs. Thus simultaneous invariance of our matrix plus the signed zeros suffices for these substitutions on $H$. This argument would not justify independent rotation of arbitrary legs in the full order-four quotient.

[`packing.py`](packing.py) expands each binary span, checks pairwise commutation, and counts its nonzero members in each orbit. There are five positive non-anchor $L$ orbits and eight $G$ orbits. For **each** orbit $O$ it verifies
$$
\sum_C\lambda_C|C\cap O|=|O|a_O,\qquad \lambda_C>0,\quad \sum_C\lambda_C=1.
$$
No span contains a required-zero label. Two spans have dimension 3, eight have dimension 4 and three have dimension 5. Every span meets $G$, so exactly half its elements are in each half of $H$; hence every atom satisfies the entire partial projector equation in §3. Duplicating the $g$ rows returns the physical matrices. This proves feasibility of the specified section plus the previous diagonal/first-moment tests. It does **not** represent the first moments by the same ensemble of stabilizers: the incidence vectors are PSD factors, not candidate AME states.

## 5. A character-sensitive signed cubic LMI separates this primal

Let $v=\pi u$, suppose $P_u,P_v$ commute, put $d=u+v$, and $s=\epsilon_u\sigma(u,v)$. For any physical sector ensemble,
$s\Gamma_{uv}=\mathbb E[r_u^2 r_d]$. Write $A=a_u$, $B=a_d$, $m=m_d$. Since $0\le r_u^4\le r_u^2$, the Gram of $(1,r_d,r_u^2)$ gives the necessary LMI and its scalar consequence
$$
\begin{pmatrix}1&m&A\\m&B&s\Gamma_{uv}\\A&s\Gamma_{uv}&A\end{pmatrix}\succeq0,
\qquad |\Gamma_{uv}-s A m|^2\le A(1-A)(B-m^2).
$$
This does not assume entrywise nonnegativity or rank one of a twirled matrix.

An exact example, in cycle order, is
$$
u=(0,2,0,2,2,4,2,4),\quad
v=(2,0,2,0,4,2,4,2),\quad
d=(2,2,2,2,6,6,6,6).
$$
Both signs are positive; the archived point has
$$
A=256337797/25000000000,\qquad B=122014379/50000000000,\qquad m=-4/81 .
$$
Here $A m<-3/8000$ and $(A m+3/8000)^2>A(1-A)(B-m^2)$ by integer cross multiplication. Therefore **$\Gamma_{uv}<-3/8000$ is necessary** with these $a,m$. The 13-atom construction has no negative entries and cannot pass. [`twisted_pairs.py`](twisted_pairs.py) obtains the same conclusion about sign for 3,168 of 130,560 commuting, nonfixed oriented raw labels; this count includes rotations and $g$-duplicates. It uses the physical multiplication phases and the archive's Bell-basis reconstruction of $m$, not the incidence optimizer. Entrywise nonnegativity is not a generally valid assumption for a nonadditive code.

**Why this is not a C3 separation.** For each nonfixed triangle modulo $g$ take the common cubic entry $t=s A m$ for its three unordered non-anchor edges; the anchor row is $(1,A,A,B)$. The new LMI holds with zero centered covariance. In the $4\times4$ $\Gamma$ on $\{0,u,v,d\}$ every off-diagonal correlation on nonzero rows then has absolute value $\le1/\sqrt{33}$: $|m|\le\sqrt B$ and the archive caps each non-anchor diagonal by $1/33$. Strict diagonal dominance proves PSD. For the companion the anchor row is zero and each remaining diagonal is at least $32/33$, while each off-diagonal has magnitude at most $2/33$. Zero diagonals of $\Gamma$ give zero rows and cause no difficulty. This signed recipe works for each local triangle, not necessarily for the common matrix of order 65,536. Nor has the specific $m$ or $a$ been shown necessary for AME.

### A common signed primal after adding the LMIs

Take the smaller subgroup $J\subset H$ allowing both families, with $x_0,x_2\in\{0,2,4,6\}$ and $x_1,x_3\in\{0,2,4,6,9,11,13,15\}$. This subset is closed under the two independent rotations and the lifted reflection. It contains the displayed forced-negative pair. Use the same diagonals and means, and form **one** $\Gamma$ on all pairs in $J/\langle g\rangle$. Keep the identity border and diagonal; give every nonfixed one-turn triangle its $t=s A m$ on all three edges; set every other non-anchor, non-diagonal entry zero. This is well-defined: for a nonfixed $x$, $d=x+Rx$ is fixed, and $\{x,Rx\}$ is uniquely recovered from any nonfixed vertex in that triangle. The sign and signed mean make $t$ independent of row representative. The twist-substitution argument in §4 applies.

[`signed_section.py`](signed_section.py) certifies this common matrix exactly. Eliminate each positive-diagonal nonfixed pair with $2\times2$ pivot $\left(\begin{smallmatrix}A&t\\t&A\end{smallmatrix}\right)$, which is positive definite. Its only remaining neighbors are the anchor and $d$. Subtract $2(A,t)^{\mathsf T}(A,t)/(A+t)$ from that $2\times2$ principal submatrix (or just the anchor term for a zero $d$). The remaining non-anchor fixed labels are mutually uncoupled. All their pivots are positive; eliminating them leaves anchor pivot **greater than $171/500$**. For the companion, each non-anchor diagonal is $1-a_i$ and its off-diagonal absolute row sum is at most $\sum_{j\ne0}a_j-a_i+\sum_{j\ne0,i}|\Gamma_{ij}|$. The certified diagonal-dominance margin is **at least $620767452113/1620000000000$** on these rows, and its anchor row is zero. This verifies both PSDs, triangle and sign rules, and all one-turn covariance LMIs present in $J$ with common entries. There are 2,048 physical rows, 1,024 quotient rows, 377 active $\Gamma$ rows, 496 nonfixed quotient pairs and 56 triangles with $t<0$ ([output](signed_section.out)). No numerical eigenvalue threshold enters the test. The complete $L$-minus-$G$ row equation from §3 uses labels outside $J$; we do **not** substitute a shorter sum or claim that this signed matrix extends the nonnegative matrix of §4.

**Remaining test.** A tighter common SDP should allow signed cubic entries, impose the $3\times3$ LMIs on a *single* $H$ section matrix with both PSDs and $\Gamma(\mathbf1_L-\mathbf1_G)=0$, and either vary $a,m$ within their sector constraints or distinguish exclusion of the archived point from exclusion of the whole feasible region. Neither section certificate settles that tighter SDP. The full projector row sums $\sum_{v\text{ all}} \Gamma_{uv}=N a_u$ (apart from the trace/anchor and trivial zero cases) require rows outside $H$ and were not substituted by sums over $H$. No full-sector dual certificate, shell covering or AME vector was found.

### Replay

From this directory, with `-B` to keep prior directories unchanged:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$env:OPENBLAS_NUM_THREADS='1'; $env:OMP_NUM_THREADS='1'; $env:MKL_NUM_THREADS='1'
& $py -B .\control.py --numerical
& $py -B ..\882ce4b8-508f-4f13-a6be-705e65039ac0\check_extension.py
& $py -B .\packing.py
& $py -B .\orbit_counts.py
& $py -B .\twisted_pairs.py
& $py -B .\signed_section.py
```

Optional `packing.py --find` regenerates `packing.json` from a fixed-seed fractional packing search (HiGHS basic solution followed by an exact rational linear solve). Only verification of the saved 13 spans, not the numerical search or solver status, is needed for §4.
