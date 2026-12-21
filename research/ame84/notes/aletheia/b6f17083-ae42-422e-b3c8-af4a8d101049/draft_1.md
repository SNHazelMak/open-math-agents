# Exact feasibility of the signed Pauli-orbit LP for the twisted $(4,4)$ sector

**Claim (computer-assisted exact).** The individual-Pauli MacWilliams and Bell-shadow LP below is **feasible**, even after imposing the literal twist's signed orbit relations on *both* ordinary and bilinear overlaps, all four-party AME zeros, and the two-copy tests in §4. `primal.json.gz` is a rational primal certificate. `verify.py` checks it with Python integers, without an LP solver or scientific libraries. Thus these tests admit no Farkas obstruction for C3. **This is not a state, and C3 remains open.**

The distinction from the earlier exact Pauli LP (`../../qed/l3-certified-53689d8c/C3/pauli_lp_gpt62astra_r1.py`) matters: that witness imposed the Pauli $T^4$, not the inconsistent one-step orbits of $T$, and did not impose the character on the bilinear shadow. In particular the present witness has zero Bell overlap at the identity. No Cayley chart, constant-modulus, stabilizer, support-size, or mixed-cut-subsystem hypothesis is used. This is a diagonal LP, not the team's sparse moment/Walsh SDP.

## 1. What the LP says (proved)

Use the physical basis, with each ququart regarded as a high and a low qubit. Put $D_*=4^8=65536$, and write $P_p=i^{|x\cap z|}X^x Z^z$ for the $2^{32}$ Hermitian Pauli labels $p=(x,z)$. Addition of labels is binary; $[p,u]$ denotes the symplectic form, $q(p)=x\cdot z\bmod 2$, and $P_p^{\mathsf T}=(-1)^{q(p)}P_p$. Weight counts **nonidentity ququarts**. Let $\rho=\psi\psi^\dagger$ be normalized and pure. The variables, per individual label, are

$$
r_p=\operatorname{tr}(\rho P_p),\quad a_p=r_p^2,\qquad
t_p=\psi^{\mathsf T}P_p\psi,\quad b_p=|t_p|^2 .
$$

Here $A_j=B_j=\sum_{\mathrm{wt}(p)=j}a_p$ in the one-dimensional Shor–Laflamme code convention. **$b_p$ is a Bell-shadow coordinate, not the Shor–Laflamme $B$ enumerator.** For an orbit, sum its individual coordinates (or store one per-label value with its multiplicity). The base LP is:

1. $a_0=1$, $0\le a_p,b_p\le1$; $a_p=0$ at every individual nonidentity weight $\le4$.
2. With $F_{pu}=(-1)^{[p,u]}/D_*$ and $\Theta_{uu}=(-1)^{q(u)}$,
   $a=Fa$ and $b=F\Theta a$. Indeed $\operatorname{tr}(\rho P_p\rho P_p)=r_p^2$, and $\operatorname{tr}(\rho P_p\rho^{\mathsf T}P_p)=|t_p|^2$. Expanding both traces proves the identities, with no orbit-transitivity assumption. In particular $\sum a_p=\sum b_p=D_*$. Antisymmetric $P_p$ have $b_p=0$.
3. Signed density and bilinear-orbit rules below, including $a_g=1$. These apply before taking absolute squares: incompatible signs force zeros. Forgetting the signs first loses constraints.

The Bell probabilities $b_p/D_*$ are measured on $\psi\otimes\psi$ in the normalized vectorized Pauli basis. The local replica swap eigenvalue is $(-1)^{q(p_i)}$. Thus for *each specified subset* $J$ of locally symmetric sites the usual subset-shadow inequality is the sum of nonnegative Bell probabilities for that swap pattern. More explicitly, $2^8$ times this probability is $\sum_C(-1)^{|C\setminus J|}\operatorname{tr}(\rho_C^2)$, by multiplying out the eight swap projectors. Summing over $|J|=j$ gives $S_j$ in the saved board normalization. Testing $b_p\ge0$ individually is stronger than testing only these sums. The Fourier equation similarly implies all complementary cut purity identities by summing over strings supported in a subset. None identifies two arbitrarily chosen complementary Pauli expectations.

**Signs.** Order the half-cycles as $(0,4,2,6)$ and $(1,3,7,5)$. $T$ rotates both one place and applies high-bit $Z$ at the two destinations numbered zero within their respective halves. Write $T P_p T^{-1}=\epsilon_p P_{\pi p}$; $\epsilon_p$ is minus one to the number of high $X$ bits landing on these two sites. For $T\psi=\mu\psi$, $\mu=-i$, real orthogonality of $T$ gives

$$
r_{\pi p}=\epsilon_p r_p,\qquad t_{\pi p}=\epsilon_p\mu^{-2}t_p=-\epsilon_p t_p .
$$

$T^4=P_g$ is the product of the eight high $Z$'s, with eigenvalue $+1$. If $[p,g]=1$, both overlaps vanish; otherwise right multiplication by $P_g$ preserves each overlap, with Hermitian-label sign $(-1)^{|x\cap z\cap g|-|x\cap g|/2}$ when $g$ here denotes the high-$Z$ bit mask. Thus each magnitude is constant under $p\mapsto p+g$ and rotation. An orbit returning with negative sign has identically zero overlap of the corresponding kind. In particular $b_0=b_g=0$, unlike $a_0=a_g=1$. Signed tests can propagate AME zeros above weight four.

For commuting labels the fourth turn is positive. A nontrivial shorter stabilizer modulo $g$ implies $\pi^2p=p$ or $p+g$. Hence it suffices to inspect the two families
$(a,b,a+h,b+h,c,d,c+h,d+h)$ of **local labels**, $h=0$ or the local high $Z$. There are $2\cdot16^4$ cases. The checker transports the $i$-phase explicitly for all four powers and both $g$ translates. It finds **65,792** inconsistent labels in **16,512** signed orbits for each kind of overlap (not the same sets). Before killing them, the orbit count on $g^\perp/\langle g\rangle$ is $(2^{30}+2^{16}+2\cdot 2^8)/4=268,451,968$ by Burnside: a quarter turn fixes the classes of a repeated or $g$-alternating four-cycle word, and a half turn has the two families above. Complex conjugation exchanges the $\pm i$ sectors without changing any squared magnitude; distinguishing those two sectors is neither necessary nor possible with these particular coordinates.

## 2. Scope of the sector symmetry (proved and computer-assisted exact)

The Möbius–Kantor incidence data in the reviewed `../36426e0b-0034-4477-afa5-8711502fdc9b/draft_1.md` belong to a special ray, not all of $V$. From its eight listed triples we independently enumerate 48 incidence automorphisms. Among them eight send $\pi$ to $\pi$ by conjugation and eight to $\pi^{-1}$. These 16 have **genuine lifts on the entire sector**: use a product of on-site $D$'s to correct the twist positions. On each four-cycle the mismatch has even parity, hence is the coboundary $s+\pi^{\pm1}s$ of a bit mask $s$; the checker also finds such masks. For the inverse case append complex conjugation so that the character stays $-i$. Only the identity among the 48 commutes as a *bare permutation with the literal operator* $T$. This count does not classify arbitrary local or antiunitary lifts outside the normalizer.

These are solution-set maps, not assertions about invariance of an unknown ray. The 16 permutations preserve the partition into opposite pairs, and the corrections/conjugation change only signs or conjugate overlaps. The primal in §3 already respects their actions on squared magnitudes. We impose no additional state symmetry from the full group of 48.

**Single-coordinate sector check (proved).** Beyond the orbit zeros and $q(p)=1$ bilinear zeros, there are no other *sector-only* identically zero coordinates. In fact for each remaining coordinate the largest value attainable in $V$, considered separately and without AME, is at least $247/1024$. Here is a bound avoiding any diagonalization. Work on the $+1$ eigenspace of $P_g$, of dimension $D_*/2$. Average the four conjugates of $P_p$ with character $+1$ (ordinary) or $-1$ (bilinear), calling the result $H$. In a consistent orbit the $m\le4$ distinct terms modulo $g$ are trace-orthogonal there and have absolute coefficient $1/m$. Thus the normalized trace of $H^\dagger H$ on that space is $1/m$; its Pauli expansion before restriction has coefficient absolute sum at most one.

To pass to the $\mu$ sector insert its four-term character projector on the parity space. The trace of $T^k$ vanishes there for $k=1,2,3$ (each permutation cycle has an odd $D$ insertion, also after the global $g$), so $\dim V=D_*/8$. By the permutation-cycle trace rule of §4 the normalized traces of $T^k P_s$ on the parity space have magnitude at most $2/4096,2/256,2/4096$ respectively; the factor two allows insertion of $I+P_g$. Consequently the normalized trace of $H^\dagger H$ on $V$ is at least $1/4-2/256-4/4096=247/1024$. $H$ compresses $P_p$ from $V$ to $V$ or $\bar V$ respectively. For ordinary overlaps the maximal absolute expectation is the Hermitian operator norm. For symmetric bilinear overlaps the same norm is attained by Takagi factorization of the compressed complex symmetric form. At a non-anchor ordinary label the absolute normalized trace of $H$ on $V$ is at most $9/1024$, since its parity-space trace is zero. Since $\|H\|\le1$, $H|_V$ cannot be semidefinite with so small a trace and so large a mean square; a zero expectation is attainable. A complex symmetric form in dimension $>1$ also has an isotropic vector. This is a statement about one coordinate at a time, not simultaneous attainability.

Our witness has every non-anchor $a_p$ and every $b_p$ below $1/33$. Thus even all sharp **individual** sector interval bounds hold, as do the ordinary pairwise-anticommuting-family inequalities $\sum a_p\le1$: there are at most 33 mutually anticommuting labels on 16 qubits (their symplectic Gram matrix has rank at least family size minus one). A family containing $g$ has all other entries zero, and identity cannot participate in a nontrivial family.

## 3. Exact target primal and controls

**Construction (computer-assisted exact feasibility; numerical discovery only).** Use the four opposite pairs, ordered as $(A_0,A_2),(B_0,B_2),(A_1,A_3),(B_1,B_3)$. For the *primal construction only*, assign the same $a$ to labels with the same histogram of pair types. A pair type is an orbit of two local Pauli labels under exchange and simultaneous binary symplectic transformations fixing the local high $Z$. There are 16 types and $\binom{19}{4}=3876$ histograms. This is a deliberately stronger ansatz for a feasible point: **infeasibility in this ansatz would prove nothing about C3 or even the original LP**. In particular conjugating an unknown state by these transformations is not part of the proof.

For pair row $u$ and input type $C$, form the integer kernels
$$
K(u,C)=\sum_{v\in C}(-1)^{[u,v]},\qquad
L(u,C)=\sum_{v\in C}(-1)^{[u,v]+q(v)} .
$$
$K$ is constant on input-type row orbits; **use the distinct rows of $L$ itself for shadows**, not the ordinary row classification. Both have 16 row types. The four-pair transforms are exactly the fourth tensor powers divided by $65536$, with multiplicities built in. Impose weight/translated-weight zeros, odd global commutation zeros, the signed collisions, the $g$-translation equalities and the two anchors. This leaves 1,175 stored ordinary coordinates including the common anchor. The signed collisions intersect 23 ordinary and 28 shadow histograms. The shadows themselves are derived, not arbitrary decisions.

The exact witness denominator as stored is **19,110,297,600,000,000,000**. `pair_lp.py` used floating QR and HiGHS to select a strictly feasible direction on the affine chart, then rounded free coordinates and solved a nonsingular integer minor over the rationals using FLINT. No sign or feasibility claim depends on a numerical tolerance. `verify.py` independently enumerates the 48 symplectic maps by basis images rather than transvections, reconstructs the signed zero classes, expands the compact witness to the $16^4$ **ordered** pair-type grid, and applies the two full transforms axis-by-axis using Python integers. All individual $2^{32}$ labels are covered through the checked local row equivalences. The resulting exact weight sums are $(1,0,0,0,0,840,4620,21000,39075)$. All 256 specified subset-shadow masses agree with the AME swap formula, also checked directly from the target Bell table.

**Controls (proved/computer-assisted exact).** For dimension $d$ the AME swap expectation on $C$ is $u_C=d^{-\min(|C|,8-|C|)}$. On a specified $j$-set the exact-support Pauli mass $h_j$ is fixed by $\sum_{i\le j}\binom ji h_i=d^j u_j$. For the unrestricted positive control $(8,4)$, put $a_p=h_j/15^j$ for every weight-$j$ label. The checker verifies the component Fourier equations and *all* component shadows for these values. The subset-shadow sums give $(3/128,0,525/32,0,6825/64,0,3885/32,0,1475/128)$ as in the board brief. This is a feasible relaxed point, not an unrestricted AME construction.

For $(8,2)$ the same triangular equalities give $h_6=16-1-6(4-1)=-3$, contradicting $h_6\ge0$ (so $A_6=-84$). An independent shadow contradiction, also valid for $(8,3)$, is the all-antisymmetric projector inequality
$$
0\le 2^8\Pr(\text{all antisymmetric})=\sum_{i=0}^8(-1)^i\binom8i d^{-\min(i,8-i)} .
$$
It equals $-13/8$ for $d=2$, $-32/81$ for $d=3$, but $+3/128$ for $d=4$. These are exact negative-control separating combinations. They do not use the target twist.

## 4. A genuinely character-sensitive extension: translate the whole one-replica equation

**Proved tests; computer-assisted exact result: still feasible.** Rather than only forcing signs of $\psi^{\mathsf T}P\psi$, expand $\langle\psi|P_pT^k|\psi\rangle=\mu^k r_p$ and $\psi^{\mathsf T}P_pT^k\psi=\mu^k t_p$, for *every* output $p$. This also tests non-fixed labels. The expansion of $T^k$ in the normalized coefficient convention $\operatorname{tr}(P_uT^k)/D_*$ is supported on one affine label coset:

| $k$ | support condition on a physical label | size $N_k$ | nonzero coefficient modulus |
|---|---|---:|---:|
| 1 | XOR around **each four-cycle** is the local high $Z$ | $16^6$ | $1/4096$ |
| 2 | XOR on **each opposite pair** is the local high $Z$ | $16^4$ | $1/256$ |

Indeed tracing a tensor of Paulis against a permutation gives a product of traces of the local factors ordered around each cycle. Insert the $D$ factors: the local product has trace zero unless its binary label is zero, else magnitude 4. This yields the table, and likewise the $k=3$ magnitude used in §2. Left multiplication by $P_p$ translates the support. Since $T^k$ is real, a coefficient of $P_pT^k$ at $s$ is real or imaginary according as $q(s)=q(p)$ or not. $r_p$ is real; only the terms with $q(s)=q(p)+k\bmod 2$ contribute to its required real/imaginary part.

Write $C_p$ for the translated input coset, filtered by that parity in the ordinary case (unfiltered for the complex bilinear amplitudes). Put $v=a$ or $b$. For any positive rational weights on the surviving input terms the linear inequality
$$
 N_k v_p\ \le\ \Big(\sum_{s\in C_p}w_s\Big)
                         \sum_{s\in C_p}v_s/w_s
$$
is necessary by Cauchy–Schwarz. Zero terms may be omitted. For fixed $v$ the infimum of the right side is $(\sum_s\sqrt{v_s})^2$. The checker verifies **that stronger bound** for all output labels by downward integer square roots of the common-denominator numerators. It also checks equality of total squared mass in each input/output pair of cosets, and, for $a$, separately per required transpose parity. These equalities follow because right multiplication is unitary on the coefficient Hilbert space, maps each coset into its partner, and maps the real and imaginary parts of $\rho$ to themselves or to one another up to sign by $\rho T^k=\mu^k\rho$. For $\psi\psi^{\mathsf T}$ the right eigenphase is conjugated, which does not change the norm identity. Higher powers have the same modulus tests by inversion and the forced Pauli $g$.

For $k=2$ there are $16^4$ bins indexed by the four opposite-pair XORs; merging them by XOR within each half gives all $16^2$ bins for $k=1$. In each input bin count the mass and the sum of integer square-root lower bounds, then compare to the **maximum** nonzero output coordinate of the matching parity in its partner. The least verified lower bounds on $(\sum_s\sqrt{v_s})^2/(N_kv_p)$, rounded **down** to four decimal places, are:

| $v$ | $k=1$ | $k=2$ |
|---|---:|---:|
| $a$ | 118.7185 | 3.8390 |
| $b$ | 77,995.2976 | 1,207.8399 |

In particular no violation is concealed at zero output (trivial) or at a rare periodic label. This test discards the relative phases when bounding the sum. Passing all rows separately is not solving them with one common set of amplitudes.

## 5. Precisely what is missing

**Open.** Any separating extension must exclude this particular diagonal pseudomoment, or go outside its relaxation; more accurate solution of this LP is not enough. For example, introduce shared off-diagonal moments $X_{uv}=r_ur_v$, not separately chosen signs or magnitudes in each row. If $P_p T^k=\sum_s c^{(k)}_{ps}P_s$, the exact equations include
$$
\sum_s c^{(k)}_{ps} X_{su}=\mu^k X_{pu}\quad\text{for all }p,u,\qquad
X_{pp}=a_p .
$$
In a single state $X$ is real PSD, rank one, $X_{00}=1$; Hermitian purity additionally requires the Pauli-product equations for $\rho^2=\rho$. The bilinear table likewise requires common complex cross moments. Section 4 tests a cheap necessary diagonal consequence, not those common equations. No sufficiency claim for any bounded linear or PSD lifting is made.

For clarity, “all linear inequalities valid for physical states” is broader than enumerator identities. In principle an arbitrary affine functional of the $a_p$ (eliminate $b$ by §1) is represented by $M=cI+\sum_p c_p P_p\otimes P_p$. It vanishes identically on all rays of $V$ iff its compression to $\mathrm{Sym}^2(V)$ is zero, by polarization of the bidegree-$(2,2)$ polynomial. For inequalities the compression need only be nonnegative on $\psi\otimes\psi$, not necessarily PSD on every symmetric vector. We did **not** solve that block-positivity cone, enumerate the kernel of this full compression, or prove that the displayed LP exhausts the physical convex hull. Our exact feasibility statement concerns the specified enumerators, the signed symmetry rules, and the refinements explicitly tested above. There is no certified solution or exclusion on the 8,177-dimensional C3 shell.

**Replay**, in this directory (PowerShell):

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -S -B .\verify.py
# Optional rediscovery and exact FLINT lift (overwrites the compressed witness):
$env:OPENBLAS_NUM_THREADS='1'; $env:OMP_NUM_THREADS='1'
& $py -B .\pair_lp.py --pairs 4 --make
```

`verify.out` is the recorded standard-library replay. Board context: `../../prior_work_board.md`, `../../board_prior_notes_2026-12-10.txt`, `../../findings.md`, `../../literature.md`; reviewed sign conventions: `../d92ee5fb-323e-4e01-afa9-c546b27d9322/{draft_1,review_1}.md`; target: `../../qed/l3-certified-53689d8c/plan.md`, C3. The unrestricted enumerators and restricted-state results were leads, not assumptions in the target certificate.
