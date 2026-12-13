# Review of `L3/proof_gpt62astra_r1.md` (verifier, round 1)

**Verdict: gap.** The document does not prove L3 and does not refute it; it says so explicitly ("L3 remains open. No AME counterexample."). Everything it does assert checked out. It contains no error that I could find, and no hidden hypothesis is used to reach a conclusion about L3. L3 itself (for $\mu=-i$, no $U\in\mathcal U_{-i}$ satisfies all mixed trace equations of L2) stays **open**.

## What was re-run

- `transport_verify_r1.py` was re-run and its output saved to `review_rerun_transport_verify_gpt62astra_r1.out`. It is byte-identical to `transport_verify_r1.out`, including the final `PASS` and the assertion that there are exactly two inclusion-minimal hitting sets, each of size 10.
- `transport_graphs_r1.out` and `transport_binary_r1.out` were inspected. They are discovery logs only. The proof correctly does not rely on their negative results.
- I wrote a new independent check, `review_checks_gpt62astra_r1.py`, with output in `review_checks_gpt62astra_r1.out`. It reuses only the graph decoder and the claimed twist data from the verifier. For all 12 table rows and both $\mu=-i$ and $\mu=1$ it does the following:
  1. Builds the literal $4^8$ graph tensor.
  2. Checks the signed-Pauli twist equation.
  3. Diagonalizes each twist Pauli as $K_sP_sK_s^\dagger=D$ (it confirms each is Hermitian, an involution, and has spectrum $(2,2)$).
  4. Applies the **literal** $T=D_0D_1P_\pi$, with the digit at site $j$ moved to $\pi(j)$. This is the same convention as `survey_checks.py` and the `36426e0b` scripts.
  5. Computes all 35 values $e_C=16\|\rho_C-I/256\|_F$ directly.

  **Results (numerical, residual ≤ 1.5e-18).** Every state is a $T$-eigenvector with the stated eigenvalue. The cycle cut $0246$ is flat in every case. The nonflat cuts form exactly the claimed orbits. The values are $e_C=\sqrt3$ where the rank is 6 and $\sqrt{15}$ where the rank is 4. Rows `0127` and `0235` are flat on 34 of 35 cuts.

## Step-by-step check

**§1, two-logical-qubit lemma: correct.**
- I verified $J^2=-I$ by hand in Schmidt form. I also verified the covariance $J\mapsto \mathrm{diag}(R,S)J\,\mathrm{diag}(R,S)^{\mathsf T}$.
- Every case of the Tutte argument holds:
  - parity forces an excess of at least 2, so $|S|\le2$;
  - for $|S|=0$, a singleton row has squared norm $<5/9$, and the two-triangle case fails through the null vector of a $3\times3$ skew block, giving $\|J_{YX}\|_F<1$;
  - for $|S|=1$, the bound is $<1+8/9<2$;
  - for $|S|=2$, the bound is $<2+12/9<4$.
- A matching on 3+3 vertices has either 3 cross edges, or 1 cross edge plus one internal edge on each side. Both shapes yield a maximal isotropic triple as stated.
- The optimal example is a product of two qubits with Bloch vector $(1,1,1)/\sqrt3$. In that state every one of the 15 maximal commuting subgroups contains a two-body Pauli with modulus exactly $1/3$. My numerical check over 20,000 random states found a minimum of 0.386, which is at least $1/3$.

**§1, transport-rank theorem: correct.**
- Stabilizers $(UQU^\dagger)\otimes Q^{\mathsf T}$ fix $(U\otimes I)|\Phi\rangle$, commute and are independent.
- The code space has dimension $2^{16-14}=4$, and $S^\perp/S$ is a 4-dimensional symplectic space. The inverse image $L$ of a Lagrangian plane is a binary Lagrangian of dimension 16.
- The BMS citation is accurate. I checked arXiv:2401.06618v2 for Corollaries 23–24 (the bijection between additive codes over $\mathbb F_{2^h}$ and binary codes, which preserves site grouping) and for Lemma 49 with §5.2 (no $[[7,1,4]]_4$ code, hence no $[[8,0,5]]_4$). By this result, some nonidentity label in $L$ has site weight at most 4. Its expectation has modulus 1 if it lies in $S$, and modulus at least $1/3$ otherwise: a Hermitian representative restricts on the code to $\pm$ the logical Pauli, since different representatives differ by a stabilizer acting as $1$ times a real phase.
- The identity $e_C^2=\sum_{P\ne I}|\langle P\rangle|^2$ is correct with this normalization.
- Label: proved, modulo the cited computer-assisted classification. As the author says, this result is character-independent and does not exclude any eigenspace.

**§1, limitation (generic transport rank is 1): correct.**
- $RU=\mu UR$ gives $U^\dagger R^4U=\mu^4R^4$.
- $\mathcal U_\mu=U_0\cdot Z(R)$, and $Z(R)\cong U(32)^8$ is connected.
- The identity-theorem argument holds. A $Q$ commuting with $R$ and with all $K^{\otimes4}$ for $K\in U(2)\times U(2)$ must be $\pm I$ or $\pm D^{\otimes4}$.
- A finite union of closed nowhere-dense sets is nowhere dense.

**§2, witness table and barrier: correct (computer-assisted exact, with an independent numerical confirmation).**
- The congruence check modulo 4 over all 65,536 words is a complete proof of the twisted eigen-equation. The literal-$T$ recomputation above confirms that the convention matches the target $T$.
- The rank formula $e_C^2=2^{8-r}-1$ is correct.
- The hitting-set logic is correct. A subset of orbits that misses some witness's bad set is satisfied by that witness's single $U=16F_A$. The only inclusion-minimal hitting sets are $E\cup\{0134,0367\}$ and $E\cup\{0136,0145\}$, so every selection of at most nine orbits is feasible.
- The claims "all $2{:}2$ cuts + cycle cut feasible" and "omit only 0124 feasible" both follow from the 0124 singleton witness. Orbit 0124 is a $3{:}1$ cut. The $2{:}2$ representatives are 0123, 0127, 0134, 0136, 0145, 0147, 0235 and 0367.
- The extension to $\mu=i,-1$ follows from L1: complex conjugation, and the digit swap on one cycle, are both local maps that fix every cut. The primitive eighth-root class is correctly excluded from this claim.

## Why not accept

The target statement is the full no-go: the L2 system for $\mu=-i$ has no solution. The document proves only two things:

1. high-transport-rank exclusions;
2. that no obstruction can use fewer than ten orbits.

This leaves open exactly the low-transport-rank unitaries on the two ten-orbit sets, and the author states this. These are partial results and barriers, not a proof or a refutation. No AME state is exhibited: every witness has a cut with $e_C\ge\sqrt3$.

## Minor remarks (do not affect the verdict)

- The orbit labels depend on the direction convention for $P_\pi$. The verifier and my literal check both use "the digit at $j$ moves to $\pi(j)$", which is the project convention. Reversing the direction is equivalent, through the reflection $4\leftrightarrow6$, $3\leftrightarrow5$.
- The theorem's 14-stabilizer hypothesis is generically violated (the generic transport rank is 1), and the author states this. The result is therefore a structural restriction, not progress toward a gap.
