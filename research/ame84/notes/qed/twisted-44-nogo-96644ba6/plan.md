# Twisted (4,4) AME no-go: decomposition

**Status:** The normal form and stability estimates below are proved; the cut census and mixed-state witness are computer-assisted exact. The crucial multi-cut exclusion (L3) is open. No full-sector no-go or sharp lower bound follows yet.

## Survey and guardrails

- **Proved / computer-assisted exact:** `notes/aletheia/36426e0b-0034-4477-afa5-8711502fdc9b/draft_1.md`, §§1–5, and its independent `review_1.md` give the signed-orbit census, the exact encoded tensor \(\psi_*\), the line minimax, and the full-space strict local minimum modulo local unitaries. `replay.py` determines the orbit phase at its destination and retains 64 length-two orbits; `model.py` constructs the eight-column stabilizer-code isometry by exact signed recurrences, with the line in its four-dimensional \(-i\) slice. The \(1/\sqrt5\) lower bound is for that slice only. The \(3.30\times10^{-8}\) match to the archived floating tensor is **numerical**, as are the symmetry notebook's optimizer endpoints (`teams/55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0/symmetry/notebook.md`, Sessions 1–3). The 48-element purity-fingerprint group is not an assumed symmetry group of all states in \(V\).
- **Proved / computer-assisted exact:** `notes/aletheia/necessary-conditions/draft_2.md`, Thm. 1, treats **plain** permutations (eight surviving cycle types, including \((4,4)\)); Lemma 1.1 is the side-preserving intertwiner for twisted symmetries. Its Prop. 3.3 is about the stated *plain* groups and their cut stabilizers. For this actual \(V\), the stronger single-cut witnesses are in `36426e0b…/draft_1.md`, §3 and `review_1.md`, §2: the two model endpoints cover all 35 cuts while obeying the whole twist. The \((4,4)\), `AA` rows of `teams/427f0a7b-93f0-48e3-accb-b5caec2fdcb9/census/sectors.tsv` all have exact rank cap 256, for all eight characters, by the cut-preserving-power method in that team's `census/notebook.md`, Session 1. Neither passing an oriented rank cap nor checking separate cut swaps proves simultaneous compatibility.
- **Computer-assisted exact:** `36426e0b…/review_1.md`, §4, validates the three-vector ensemble with mean squared defect \(27/133\) on every cut. That rules out a fixed weighted average as a proof of the **sharp** constant only; it does not rule out a small positive bound. Any sharp argument must not replace the maximum by a single such average.
- **Computer-assisted exact, new screening check:** even the simultaneous affine marginal conditions with sector support do not exclude a mixed state. In the notation of `36426e0b…/draft_1.md`, §5, \(W=\operatorname{im}(EJ)\) is four-dimensional and \(P_W/4\) has all four-site marginals exactly \(I/256\). `survey_checks.py` independently expands the four unnormalized chart columns in literal fourth roots of unity (each has norm squared 4096 and their supports are disjoint), checks \(T=-i\) on each column, and checks zero sum of their four diagonal matrix elements for every nonidentity weight-\(\le4\) Pauli. A Pauli anticommuting with a generator has zero expectation in each column, while the script exhausts the other labels (266 distinct over the 70 four-sets) and compares the integer counts of opposite fourth roots. These Paulis span the traceless operators on each cut. This is a rank-four mixed witness, **not** an AME vector, and rules out dropping rank one in the one-copy PSD relaxation even if all four-marginals and exact sector support are retained.
- `notes/dead_ends.md` (r5s4, r6s3 and Skeptic r6) and `LEARNINGS.md` (§2.4 and the December 12 restart journal) distinguish numerical feasibility/plateaus from proof. The older unrestricted, fully twirled cubic programs do not settle any of the three character classes here; their affine arithmetic was exact but their PSD feasibility was checked numerically. `notes/prior_work_board.md` records board-reported larger relaxations and earlier plain symmetry tests, not an audited twisted-sector obstruction. Stabilizer, CWS and small additive-support no-gos cannot be applied to this unrestricted eigenspace.

## Notation and lemmas

Order the cycle halves \(A=(0,4,2,6)\), \(B=(1,3,7,5)\). Concatenated digits such as \(0246\) denote an unordered set; a cut means a split up to complement. Define \(F_A\) as the coefficient matrix in the ordered \(A|B\) split (rows \(A\)), \(X=16F_A(\psi)\), and \(R=D_0P_{(0\,1\,2\,3)}\) on one ordered half, where the indices in \(R\)'s definition are **positions within that half**. Then \(T=R\otimes R\) in that ordering. For \(\zeta=\exp(2\pi i/8)\), write \(H_j=\ker(R-\zeta^j I)\), with \(j\) modulo eight. Pauli strings on a half are products of the 16 Hermitian two-qubit Paulis at each site, including the site identity. Their site support is the set of nonidentity site factors.

### L1 — Equal spectral blocks and equivalent characters (proved)

For every \(j\), \(\dim H_j=32\). For \(\mu=\zeta^m\), \(T\psi=\mu\psi\) holds exactly when \(XH_j\subseteq H_{j+m}\) for every \(j\). Thus \(\dim V_\mu=8192\). The cut-error objective is isometric within each character class \(\{1,-1\}\), \(\{i,-i\}\), and \(\{\zeta,\zeta^3,\zeta^5,\zeta^7\}\).

**Proof/hints.** \(R^4=D^{\otimes4}\) and \(R^8=I\). For \(1\le k\le7\), following \(R^k\) around each cycle of the \(k\)-step permutation crosses the twisted edge \(k/\gcd(4,k)\) times in total: during a full permutation cycle there are \(4k/\gcd(4,k)\) single steps. In a trace these paths enforce equality of the local digit on each permutation cycle, so the trace factor on that cycle is \(\operatorname{tr}D^{k/\gcd(4,k)}=0\), since this exponent is odd. Fourier inversion from \(\operatorname{tr}R^0=256\) yields 32. Real orthogonality gives \(RXR^{\mathsf T}=\mu X\) iff \(RX=\mu XR\); hence the block rule and dimension. Applying the digit swap \(0\leftrightarrow 2,\ 1\leftrightarrow 3\) on every site of **one** cycle commutes with site permutation and changes the sign of \(T\) by conjugation; it preserves every cut error. Computational-basis complex conjugation commutes with this real \(T\), maps \(\mu\) to \(\bar\mu\), and also preserves each error. Note \(T^4=D^{\otimes8}\), not \(I\). No equivalence between the three classes is asserted.

### L2 — A coupled quadratic system on eight unitary blocks (proved, with exact orbit census)

Write \(\mathcal U_\mu\) for all \(256\times256\) unitaries \(U\) satisfying \(UH_j=H_{j+m}\) for every \(j\); equivalently the eight blocks \(U_j:H_j\to H_{j+m}\) are independent \(32\times32\) unitaries. The vectors in \(V_\mu\) flat on \(A|B\) are exactly \(16F_A(\psi)=U\in\mathcal U_\mu\). Such a vector is AME if and only if, for each set \(C\) on the following list, all the specified mixed Pauli correlations vanish:

\[
\begin{split}
\mathcal C=\{&0123,0124,0126,0127,0134,0135,0136,0145,0147,0235,0236,0367\},\\
&\operatorname{tr}(U^\dagger P U Q^{\mathsf T})=0,\qquad
I\ne P,\ I\ne Q,\ 
\operatorname{supp}P\subseteq C\cap A,\quad
\operatorname{supp}Q\subseteq C\cap B .
\end{split}
\]

**Proof/hints.** Computational vectorization gives \(\langle P\otimes Q\rangle=256^{-1}\operatorname{tr}(U^\dagger P U Q^{\mathsf T})\). Terms with one identity already vanish by unitarity. Traceless Paulis span the residuals, and \(e_C^2\) is the sum of squares of all the supported nonidentity expectations, by Hilbert–Schmidt orthogonality. \(T\)-eigenvectors have equal errors on cuts related by \(\pi\) because its twisting gates are local; complements give the same errors by Schmidt spectra. With cuts represented by the side containing 0, the displayed list plus \(0246\) covers all orbits, verified in `survey_checks.py` (three size 1, four size 2, six size 4). A hand cross-check uses 3 cuts fixed by \(\pi\) (cycle cut plus two alternating splits with sides exchanged) and 11 fixed by \(\pi^2\) (three side-preserving and eight side-exchanging). This gives 13 orbits by Burnside, and the script identifies the reps. The *same* \(U\) must satisfy all tests; never choose separate unitaries for related cuts.

### L3 — Mixed Pauli transport obstruction (OPEN; riskiest)

For \(\mu=-i\), there is no \(U\in\mathcal U_\mu\) obeying every trace equation of L2. No particular degree or size of certificate is assumed. The same check on \(\mu=1\) or \(\zeta\) is optional and logically separate; a success on those representatives would cover their respective classes.

**Proof routes and stopping criteria.**

1. Start with one common block unitary. Treat the mixed equations as Hilbert–Schmidt subspace orthogonality for the **multiplicative** map \(P\mapsto U^\dagger P U\). Try the two side-exchanging fixed splits \(0127,0235\) and the two-two mixed cuts first; add other reps as needed. Use \(H_j\to H_{j+m}\) when projecting operators between spectral blocks, retaining block-to-block compatibility for all tested cuts. A certificate using any subset of the trace equations suffices; do not assume that the indicated small subset is already infeasible. Orthogonality for an arbitrary operator-space isometry, without multiplication/inner-conjugation, is only a relaxation.
2. For an algebraic approach use real and imaginary parts of the blocks in an algebraic eigenbasis (Fourier bases of signed word orbits suffice). Include the real and imaginary components of \(U_j^\dagger U_j-I\) and the mixed trace equations as real polynomials \(q_\alpha\) of degree at most two. A concrete checkable certificate is \(-1=\sum_\ell p_\ell^2+\sum_\alpha h_\alpha q_\alpha\), as a polynomial identity over a real algebraic field. Start with degree at most four and a subset of tests; a solver may propose a certificate but only coefficient and positivity checks over exact arithmetic or rigorous enclosures count. The identity is sufficient by evaluation, with no appeal to completeness at a fixed degree. For the general certificate framework see G. Stengle, “A Nullstellensatz and a Positivstellensatz in Semialgebraic Geometry,” *Math. Ann.* **207** (1974), 87–97. For reduction, identical \(K^{\otimes4}\) on each respective half with \(K\in U(2)\times U(2)\) commuting with \(D\) preserves all cut constraints and the block rule; use only transformations verified to preserve the chosen equation set. Keeping merely one-copy moment positivity and affine identities is provably too weak by the mixed witness above. Higher-order constraints must enforce compatibility with a single pure tensor.
3. A rigorously proved positive lower bound on the maximum of the mixed-cut errors on this compact unitary slice also proves L3. Do not infer that bound from optimizer stalls or infeasibility messages without an exact certificate. An exact common solution for the **whole** L2 system reconstructs an AME via \(F_A^{-1}(U/16)\); a solution for only a test subset does not refute L3.

### L4 — Stability of reduction to the flat cycle cut (proved)

For any unit \(\psi\in V_\mu\) there is a unit \(\phi\in V_\mu\), flat on \(A|B\), such that
\[
\|\psi-\phi\|_2\le e_A(\psi),\qquad
\max_{C\in\mathcal C} e_C(\phi)\le33\,\max_C e_C(\psi).
\]
Hence any certified lower bound \(\delta>0\) for \(\max_{C\in\mathcal C}e_C\) on the flat slice yields \(\delta/33\) on the entire sector.

**Proof.** Take block SVDs \(X_j=L_j\Sigma_j R_j^\dagger\), and replace \(\Sigma_j\) by \(I\) in each block, completing the singular vectors if necessary; the domains and ranges have equal dimension by L1. The resulting \(U\in\mathcal U_\mu\) defines \(\phi\). For every singular value \(\sigma\ge0\), \(|\sigma-1|\le|\sigma^2-1|\), so \(\|X-U\|_F/16\le\|XX^\dagger-I\|_F/16=e_A(\psi)\). For any cut let \(M,N\) be the unit-vector flattenings of \(\psi,\phi\). They have operator norms at most one, and
\[
\|MM^\dagger-NN^\dagger\|_F
\le(\|M\|_{\rm op}+\|N\|_{\rm op})\|M-N\|_F
\le2\|\psi-\phi\|_2 .
\]
Taking the difference of the two defect norms and multiplying by 16 gives \(e_C(\phi)\le e_C(\psi)+32e_A(\psi)\).

## Assembly and scope

L1 and L2 reduce the no-go to L3. If L3 holds then the flat slice, a nonempty compact product of unitary groups, has a strictly positive minimum of the continuous maximum of the remaining errors; L4 transfers any explicit certified slice margin to the whole eigenspace. Compactness of the full unit sphere alone is also enough to infer a nonexplicit positive gap from a no-go. The **only** exclusion implied by these lemmas as stated would be \(\mu=\pm i\); the corresponding exact tests on \(1\) and \(\zeta\) are needed to cover the other six eigenspaces. Pending L3, no eigenspace is excluded here. The sharp target is not implied by L4: it requires controlling nonflat cycle cuts directly, e.g. an exact joint epigraph certificate on general spectral blocks \(X_j\) with \(\sum_j\|X_j\|_F^2=256\) and cut errors through L2's trace/reshape framework. The prior exact state supplies attainment if the sharp lower bound is established, not a lower bound by itself.

**Replay** (from this directory; standard library only):

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\survey_checks.py | Tee-Object -FilePath .\survey_checks.out
```
