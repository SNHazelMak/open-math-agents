# Review of `C3/proof_gpt62astra_r1.md` (round 1)

**Verdict: gap.** The document does **not** prove C3 and says so itself ("C3 remains open", §5). What it does prove — the ten-orbit system $\mathcal J=I_0\cup\{0246\}$ is infeasible (i) on every binary stabilizer ray of the literal $\mu=-i$ sector, (ii) on every ray locally-unitarily equivalent to one, and (iii) with a $1/\sqrt2$ mixed-cut margin for every cycle-flat sector unitary of Pauli transport rank $\ge15$ — checks out. I found no error. No counterexample to C3 (or to L3) is claimed or found. These are restricted-domain exclusions. They do not cover generic unitaries: a dense open subset of the slice has transport rank one. The exact remaining system is the one stated in §5 and in `../plan.md`, C3.

## What was re-run

| Script | Result |
|---|---|
| `search_ten_gpt62astra_r1.py` | identical to saved `.out` (`rerun_search_ten_review.txt`) |
| `graph_exhaust_gpt62astra_r1.py` | identical (`rerun_graph_exhaust_review.txt`) |
| `check_ten_gpt62astra_r1.py` | identical, all asserts pass (`rerun_check_ten_review.txt`) |
| `local_ring_gpt62astra_r1.py` | identical (`rerun_local_ring_review.txt`) |
| `pauli_lp_gpt62astra_r1.py` | identical, exact rational checks pass (`rerun_pauli_lp_review.txt`) |

**New independent check (computer-assisted exact):** `review_check_gpt62astra_r1.py` with output `review_check_gpt62astra_r1.out` (15 min). It uses numpy and shares no code with the proof's scripts. It has its own indexing of the 30 graph bits and a vectorized GF(2) insertion-basis rank. Before the run, that rank routine was cross-checked against naive Gaussian elimination on 5,000 random graphs × 13 cuts. The script uses **no** $\mathrm{GL}(2,2)$ or cross-sum normalisation: it screens all $2^{16}$ cross words for the cycle cut (24,576 pass) and then runs through all $24{,}576\times2^{14}$ remaining graphs. Results:

- It reproduces every cumulative count in the §1 table, ending with 3,456 survivors.
- **0** survivors have a nonzero diagonal bit in either opposite block.
- 1,728 survivors fail only 0136 and 1,728 fail only 0145.
- For two survivors it builds the $2^{16}$ state vector. SVD Schmidt ranks are 256 on all eleven $\mathcal J$ cuts and 16 on the failing extra cut. This confirms the rank $\leftrightarrow$ flatness dictionary and the site indexing.

The same script checks the orbit facts used in §2:

- The eight untested 4-sets are exactly the orbits $\{0136,0347,2457,1256\}$ and $\{0145,1234,2367,0567\}$. Each orbit is closed under complement.
- None of these sets contains $\{0,2\}$ or $\{1,7\}$.
- Every 3:1 set is tested.
- $6(2^r-1)>2^{2r}-1$ for $r=1,2$.

## Step-by-step check

**§1, reduction to a $\pi$-invariant graph (proved — I agree).**

- Cycle flatness gives $L\cap(A\text{-only})=L\cap(B\text{-only})=0$. So $L$ is the graph of an invertible $F$, and $F$ is symplectic over $\mathbb F_2$.
- The twist $D$ is a Pauli (`../../twisted-44-nogo-96644ba6/plan.md`, L1: $T=R\otimes R$, $R=D_0P_{(0123)}$). Hence $\pi L=L$ and $F$ is $K$-linear with $K=\mathbb F_2[t]/(t+1)^4$.
- I verified the identity $\bar\omega(\Sigma u,\Sigma v)=\sum_j[u,t^jv]$, so $\bar F$ is symplectic.
- The transversal choice $Z_B\pitchfork\bar FZ_A$ makes the $X$-projection invertible mod $t+1$. Since $K$ is local, it is then invertible over $K$.
- Repeated site Cliffords on each half commute with $\pi$. They keep the twist a signed Hermitian Pauli at the two initial sites. The on-site shears remove the on-site blocks.
- The parametrisation is $7+7+16=30$ bits: nearest-neighbour block $N$ with $N^{\mathsf T}$ at offset 3, symmetric opposite block, and four cross blocks indexed by $s-r$. This is complete for symmetric, $\pi$-commuting $\Gamma$ with zero on-site blocks.

**§1, imaginary character $\Rightarrow$ odd opposite diagonal (proved — I agree).**

- I re-derived $(1+\pi)v=h+\Gamma g$ from $q(y+g)=q(y)+q(g)+y^{\mathsf T}\Gamma g$ (zero diagonal).
- $\Sigma(1+\pi)=1+\pi^4=0$ gives $g^{\mathsf T}h=g^{\mathsf T}\Sigma\Gamma g$.
- In the diagonal of $\Sigma\Gamma$ the offset-1 and offset-3 terms are both $N_{cc}$ and cancel, leaving $O_{cc}$.
- If all four $O_{cc}=0$, then the number of $Y$ factors is even, so $T$ is real in the graph frame. The graph vector is real, so the eigenvalue is real. This contradicts $\mu=-i$.
- The exhaustion only needs the weaker test "some opposite diagonal bit $\ne0$", which is a valid necessary condition.

**§1, exhaustion (computer-assisted exact — independently reproduced, see above).**

- The $\mathrm{GL}(2,2)$ grouping in `graph_exhaust` is valid. Congruence preserves cut ranks and alternation, and the full cross-block set is mapped bijectively.
- The cross-sum normalisation in `check_ten` is valid. A block-circulant cross matrix is invertible iff $\det(\sum_d X_d)\ne0$. A simultaneous $B$ basis change is a local Clifford that preserves alternation of $O_B$.
- My unnormalised run removes any dependence on either reduction.

**§2, local-unitary extension (proved — I agree).** The key points are as follows.

1. *Marginal structure of $s$.*
   - The five-site set $C=A\cup\{b\}$ has a 3-site complement inside $B$, so that complement is maximally mixed. Hence $\operatorname{tr}\rho_C^2=4^{-3}$ and there are 16 supported stabilizers.
   - Every 4-subset of $C$ is the cycle or a 3:1 set, so all are tested and flat. Therefore no nonidentity stabilizer omits a site of $C$, and at each site the 15 factors are distinct.
2. *Each $g_i$ is Clifford.*
   - The terse sentence "the two-factor image is the span of 15 simple tensors" must be read as follows. Take the flattening map from 3-site operators to (site $a$)$\otimes$(site $b$) operators.
   - Its image is $\operatorname{span}\{P_j\otimes Q_j\}$, with $\{P_j\}$ and $\{Q_j\}$ each linearly independent. The 3-site factors are also independent (a coincidence would give a stabilizer on two sites), so the image has dimension 15.
   - A combination $\sum c_jP_j\otimes Q_j$ has matrix rank $\#\{c_j\ne0\}$. So the rank-one elements of the image are exactly the 15 lines.
   - $g_a\otimes g_b$ conjugation maps the image for $\pi s$ onto the image for $s$, and it preserves rank one. Hence $g_a$ maps the 15 Pauli lines to Pauli lines, i.e. $g_a$ is Clifford up to phase.
   - Under this reading the argument is complete. A Kruskal/Jennrich CP-uniqueness argument would give the same conclusion.
3. *$H_i$ is a signed Pauli.*
   - Telescoping gives $H_i=L_i^\dagger DL_i$, and $T'^4=\bigotimes H_i$ fixes $s$. So $N=M-I$ preserves $\mathcal L$, $N_i^2=0$, and $r_i\le2$.
   - Bijectivity of the projections onto tested 4-sets gives $\dim N\mathcal L=\sum_{i\in C}r_i$ for every tested $C$.
   - The $\{0,2\}$ and $\{1,7\}$ facts (checked above) force all $r_i=r$.
   - In $W=\{y\in N\mathcal L:y_0=y_2=0\}$ we have $\dim W=2r$. The six coordinate kernels have dimension $r$ and are pairwise trivial, so $6(2^r-1)\le 2^{2r}-1$, which fails for $r=1,2$. Hence $r=0$.
   - A Clifford acting trivially on labels is a Pauli up to phase, and Hermitian traceless forces a signed nonidentity Pauli.
4. *Return to a literal stabilizer witness.* $K_j=g_jK_{j-1}$ gives exactly $K^\dagger T'K=T$. Then $K^\dagger s$ is a literal-sector stabilizer state passing $\mathcal J$, which contradicts §1.

**§3, transport rank $\ge15$ (proved — I agree).**

- *Rank 16:* $U$ is Clifford and §1 applies. A stabilizer state on a bad cut has a supported mixed stabilizer, so $e_C\ge1$.
- *Rank 15, setup:*
  - $\mathcal P_U=p^\perp$ with radical $\langle p\rangle$.
  - Witt extension holds for alternating forms in characteristic 2, and signs are adjustable by Paulis.
  - So $U=\lambda Ce^{i\theta p}$, and $RpR^{-1}=\sigma p$ by $R$-invariance of $\mathcal P_U$.
  - Since $R$ is real orthogonal, $RUR^{-1}=\mu U$ gives $C^{-1}RCR^{-1}=\mu e^{i(1-\sigma)\theta p}$.
- *Case $\sigma=-1$:* we need $\theta\in\frac\pi8\mathbb Z$.
  - For odd multiples, the trace is $\mp128\sqrt2\,i\notin\mathbb Q(i)$.
  - A Clifford has a $\mathbb Q(i)$ representative up to scalar, because the rank of the intertwining system does not depend on the field. $R$ is real monomial.
  - This is a contradiction, so odd multiples are excluded. Even multiples give a Clifford, which is rank 16.
- *Case $\sigma=+1$:*
  - The pencil $Ce^{itp}$ stays in the sector.
  - At the nearest Clifford angle there is a supported mixed stabilizer $P\otimes Q$ on a bad $I_0$ cut. Both factors are nonidentity because $U$ is unitary.
  - Moving to $\theta$ changes its expectation to $\pm\cos 2\delta$ plus a term orthogonal to $P$, with $|\delta|\le\pi/8$. So $e_C\ge1/\sqrt2$.
- *Regional corollary:* the bad-cut Schmidt rank is a power of two, at most 128. Cauchy–Schwarz then gives $|\langle\psi|\phi\rangle|^2\le1/2$. Correct.

**§4, LP relaxation (computer-assisted exact feasibility — I agree, diagnostic only).**

- Both constraint families are valid for pure states:
  - $D x_i=\sum_j(-1)^{[i,j]}x_j$ with $D=2^{16}=4^8$;
  - $\operatorname{tr}(\rho P_i\rho^{\mathsf T}P_i)\ge0$ with $\tau_j=(-1)^{\#Y}$, in real Clifford coordinates.
- The support restriction is correct: $m_0\le3$, $m_1\le3$, even $m_3$, and $T^4$-pairing.
- I checked that the Fourier row sums are constant on each commutation class. The shadow rows are enumerated over all 4 distinct row types. The rational witness is verified exactly by sympy.
- This is a negative result about a relaxation and has no bearing on the truth of C3.

**§5 / scope.**

- The statement of the remaining open system agrees with `../plan.md` C3.
- The transfer to $I_1$ via $S$ is plausible but only asserted. $S$ is a party permutation composed with local Paulis, so it preserves both the stabilizer and the local-unitary classes. It is not needed anywhere.

## Why not "accept"

C3 asks for exclusion of the **full** C1 system on the closed shell, with the C2 comparisons, over **all** unitaries in the slice. The proof excludes only:

- the stabilizer and local-unitary-stabilizer loci, which are measure zero in the slice;
- the transport-rank-$\ge15$ locus;
- fidelity-$>1/2$ neighbourhoods of these loci.

A generic slice point has transport rank one, so none of these covers it. No Positivstellensatz/Nullstellensatz identity, interval cover, or structural argument for general $U$ is given. The lemma remains open with exactly the residual system of §5. The partial results are sound and correctly labelled, hence **gap**.
