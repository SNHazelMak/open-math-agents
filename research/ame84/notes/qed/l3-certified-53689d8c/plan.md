# Certified L3: proof decomposition

**Status:** C1 is proved with computer-assisted exact data inherited from the reviewed reduction. C2 is proved below, with an exact cut-action check. C3 is open and is the only exclusion still needed. This plan contains neither a target infeasibility certificate nor an AME counterexample. Its scope is the literal character $\mu=-i$, not every character of $T$.

## Survey

- **Proved / computer-assisted exact.** `../twisted-44-nogo-96644ba6/plan.md`, L1–L2, identify the cycle-flat slice with a single $256\times256$ unitary $U$ intertwining $R$ with $-iR$, i.e. eight interacting $32\times32$ unitary blocks. The 12 mixed cut orbits of L2, together with the cycle cut, test all balanced cuts. L4 gives a whole-sector margin of $\delta/33$ from any certified slice margin $\delta$. It does not extend a bound from a restricted chart or region to the entire slice.
- **Proved / computer-assisted exact.** `../twisted-44-nogo-96644ba6/L3/proof_gpt62astra_r1.md` §§1–2 and `review_gpt62astra_r1.md` give the rank-$\ge14$ Pauli-transport exclusion and a dense open rank-one locus, so high-rank transport does not cover the slice. The classification used there is Ball, Moreno and Simoens, *Stabiliser codes over fields of even order*, arXiv:2401.06618v2, §5.2, Lemma 49. The exact graph witnesses rule out any obstruction using tests confined to at most nine mixed orbits. Write
  $$
  E=\{0123,0124,0126,0127,0135,0147,0235,0236\},
  \quad I_0=E\cup\{0134,0367\},\quad I_1=E\cup\{0136,0145\}.
  $$
  Each member of $E$ has a singleton-failure witness; the other four witness failure sets are the cross pairs between the two extras of $I_0$ and those of $I_1$. Thus any infeasible raw row subsystem must touch every member of $E$ and both extras of at least one of $I_0,I_1$. These are the only minimal *candidates* permitted by the witnesses, not proved infeasible subsets. Witnesses failing just $0127$ or $0235$ have 34 flat physical cuts.
- **Proved / computer-assisted exact.** The other round-one attempt (`proof_claudeopus55_r1.md`, §§1–6, and `review_claudeopus55_r1.md` in that `L3` folder) obtained equivariant operator transport, separate exact proper-subsystem witnesses, and a $1/2$ flat-slice margin **inside** the four-complex-dimensional code chart. The reviewer gives exact feasibility for the displayed $\mathbb C[R]$ weight-transport Gram relaxation for all characters; it drops the requirement that transport be a single inner automorphism. The earlier `plan.md` also gives the exact rank-four mixed state with every affine four-marginal correct, so one-copy sector-supported affine PSD is insufficient. Positive optimizer plateaus on *feasible* small cut systems in this attempt are **numerical** controls, not obstructions.
- **Proved / computer-assisted exact.** The Cayley `draft_1.md`, §§1–5, and `review_1.md` in `../../aletheia/d92ee5fb-323e-4e01-afa9-c546b27d9322/` give the rational gauge, row census, and shell, including a complete treatment of the $-1$ Cayley pole for a suitable local representative. At $\operatorname{tr}H^2\le128$ the $0127$ defect is at least $247/(9\sqrt{255})$; flat $0127$ implies the lower shell inequality of C1. The four-qubit identity $(5h^3-29h)(h^3-h)+(4-5h^2)(h^4-6h^2+1)=4$ closes only that smaller control. The target-size graph control fails exactly 15 retained tests, all from $0127$, with squared error 15 there. Reuse `cayley.py`, `pauli_rows.py`, `target_control.py` and their recorded outputs; no extrapolation from the controls.
- **Proved / computer-assisted exact.** `../../aletheia/36426e0b-0034-4477-afa5-8711502fdc9b/{draft_1,review_1}.md` construct $\psi_*$ with all defects $2\sqrt3-3$, give the three-logical-qubit encoding and its four-dimensional character slice, and establish a strict local minimum modulo local unitaries. The ensemble averaging each squared cut defect to $27/133$ blocks a fixed weighted-average proof of the **sharp** constant, not every positive lower bound. Neither the code checks nor the ray's special automorphisms constrain arbitrary sector points.
- **Numerical.** `../../../teams/8809551f-24fe-49b5-9ae9-39bc9b6ba2b5/sector/{notebook.md,histogram.json}` and `../../../LEARNINGS.md` (Dec. 20 journal) record 282 blind starts and 155 completed restarts at $0.7299$–$0.7376$. The start radii were stratified in the Cayley shell, but the optimization let the cycle cut relax and ran on the normalized eigenspace. These numbers are neither a shell covering nor a flat-slice optimum. Starting from exact structure and including known feasible control sets is more informative than repeating the blind search.
- **Scope of prior work.** `../../dead_ends.md` (r5s4, r6s3, Skeptic r6) and `../../../LEARNINGS.md` record unrestricted, symmetry-twirled cubic relaxations with exact affine checks and numerical PSD evidence. `../../prior_work_board.md` and `../../board_prior_notes_2026-12-10.txt` report higher-order relaxation and plain-permutation work, with normalization caveats; neither gives a certified twisted-sector obstruction. Stabilizer, CWS, constant-modulus and bounded-support restrictions must not be assumed for L3.

## C1 — Compact quadratic lift (proved / computer-assisted exact)

Use the conventions of the Cayley draft: the site orders are $A=(0,4,2,6)$ and $B=(1,3,7,5)$, and the basis is changed by a Hadamard on each high bit. In this basis $R$ rotates the four positions and flips the high bit at destination 0. Let $U_0$ be the Gaussian monomial reference there (§2, `cayley.py`), and let $W$ be the 299,140 retained Pauli labels from `pauli_rows.py`, in physical labels before the Hadamard. Write $H$ in the draft's 8,177 free real coordinates after its fifteen rational linear gauge equations, so $H=H^\dagger$ and $[H,R]=0$. Let $V$ have independent complex entries $v_{abd}$ with
$$
V_{(a,t),(b,t+d)}=v_{abd},\qquad 0\le a,b<32,\quad t,d\pmod8.
$$
This adds 16,384 real coordinates. For each $w=P\otimes Q\in W$, transport its two factors by the basis change and define
$$
q_w(V)=\operatorname{tr}\big((U_0V)^\dagger P (U_0V)Q^{\mathsf T}\big).
$$
The trace is real (a trace of a product of two Hermitian matrices), and the Gaussian entries of the data make it a rational real polynomial. The L2 feasibility problem for $-i$ is equivalent to the existence of a real solution of
$$
\begin{gathered}
V(I-iH)=I+iH,\qquad q_w(V)=0\quad(w\in W),\\
g_1(H)=17\operatorname{tr}H^2-3840\ \ge0,\qquad
g_2(H)=65280-\operatorname{tr}H^2\ \ge0.
\end{gathered}
$$
All equalities have degree at most two; the matrix equality has 16,384 real component equations in the centralizer coordinates. For a set $I$ of *whole* cut orbits containing $0127$, the equivalence likewise holds using only its own mixed tests (or the signed-orbit representatives generated from those tests).

**Justification.** The Cayley draft §§2–4 and its review prove that a determinant maximum under repeated on-site left/right actions reaches the compact shell whenever the cycle and $0127$ cuts are flat. These on-site actions preserve flatness of every specified cut separately. The upper inequality is needed only at a suitable representative; the lower one holds at every finite chart point flat on $0127$. Given real $H$, $I-iH$ is invertible (each Hermitian eigenvalue $h$ gives $|1-ih|^2=1+h^2$), so the matrix equation forces the unique centralizing unitary $V=(I+iH)(I-iH)^{-1}$. Thus $\operatorname{vec}(U_0V)/16$, with the physical basis restored, is normalized and has exactly the required twist and cycle flatness. The signed-row reduction uses sector covariance and cycle unitarity and does not identify different individual expectations by complementarity. In the full system eliminating $V$ with adjugates recovers the reviewed 8,177-variable shell problem; the real-domain invertibility argument does not justify ignoring denominators in a complexified ideal.

## C2 — Lossless finite-symmetry restriction (proved / computer-assisted exact)

Let $S(U)=RU$ and $F(U)=J\bar U J^{\mathsf T}$, where $J$ reverses the four positions in a half and the bar is entrywise complex conjugation. Let $G=\langle S,F\rangle$, a group of at most 16 real-linear maps. They preserve the character and cycle-flatness. On mixed cut orbits $S$ exchanges $I_0,I_1$, and $F$ preserves each. Let $G_I$ stabilize the chosen set $I$ of whole mixed orbits, and take $G_I=G$ for the full set. For the equivalence in C1 one may impose, without loss, the inequalities
$$
b_g(V)=|\det(I+V)|^2-
  |\det(I+U_0^\dagger g(U_0V))|^2\ge0
\qquad(g\in G_I).
$$
These are rational real polynomial inequalities in the auxiliary $V$, with degree at most 512. This restricts orbit representatives, not fixed subspaces.

**Justification.** $S$ is an independent twisted shift on $A$; the shift on $B$ differs from $S^{-1}$ by the simultaneous twist, a scalar on this sector. $JRJ^{\mathsf T}=R^{-1}$ because reversal inverts the permutation and sends the destination-0 twist to position 3, exactly the inverse edge. In $F$, reversal inverts the character and conjugation conjugates it, restoring $-i$. In the real computational basis $S^8=F^2=1$ and $FSF=S^{-1}$. Twists are local, reflection relabels sites, and conjugation preserves marginal spectra. The action on cuts is checked for all 70 oriented cuts by `verify_cut_symmetries.py` (output `verify_cut_symmetries.out`); it acts on orbit flatness, not by an equality of arbitrary complementary Pauli expectations.

If the chosen system is feasible, maximize $|\det(I+U_0^\dagger U)|$ over its nonempty compact set of physical block-unitary solutions. A global phase preserves every equation and can avoid the finitely many bad eigenphases, so the maximum is nonzero. Repeated on-site left/right changes preserve the set, so the C1 gauge and upper bound hold at the maximizing point by the reviewed first variation and global-phase argument. That point also satisfies every $b_g\ge0$ by $G_I$-invariance; the lower bound follows from $0127$ as before. The converse just drops inequalities. In particular do not apply $S$ or $F$ as a claimed linear symmetry of the 8,177 gauge coordinates.

**Solver use.** Do not expand the determinant comparisons by default. For SDP/SOS, an alternative is to work directly with $U$ in the ungauged Gaussian orbit coordinates, impose $U^\dagger U=I$, and use all physical orientations of the chosen cut orbits. In that invariant presentation one may average a putative SOS identity over $G_I$ without increasing degree: pullback by each real-linear group element preserves the equality span and takes each square to a square. This symmetrizes the certificate, not the unknown unitary, and requires retaining cross-cut constraints for a common $U$. An interval or structural proof can instead use $b_g$ as comparisons or ignore them if it excludes the larger set.

## C3 — Exclusion of the remaining real system (open; riskiest)

The full C1 equality system has no common real solution on its closed shell satisfying the C2 inequalities for $G$. A certificate for any subset of these constraints suffices; in particular an exclusion for $I_0$ with only its stabilizer inequalities (or none) suffices, but **infeasibility of $I_0$ is not an additional requirement**. A genuine zero for $I_0$ is a reason to add the other two orbits, not an AME construction.

**Discovery and checking.**

1. Start with $I_0$. Prefer its whole-cut flattening residuals $e_C^2=\|MM^\dagger-I\|_F^2/256$, where $M=16F_C(\psi)$, to an explicitly expanded list for initial screening. These nonnegative residuals vanish exactly when the selected cuts are flat. If screening is useful, optimize the sum or maximum of these residuals over the common block-unitary slice, including Cayley-shell starts and perturbations of exact graph witnesses. Record the actual domain, seeds, limits and residuals, and use known feasible subsets as controls. Do not infer global optimality or infeasibility from a positive floor. Individual rows that hit the exact graph controls are also worth trying, while keeping the option to restore every row. Check selected row provenance with the signed-orbit rules.
2. Seek a certificate using quadratic lifted equalities rather than expanding degree-512 adjugates. Try sparse equalities that couple different cuts and retain the unitary/inner-automorphism constraints; commutative weight transport or one-copy affine PSD alone is insufficient. For example, with chosen equalities $f_j=0$ and chosen nonnegative constraints $g_k\ge0$, an exact sufficient certificate is
   $$
   -1=\sum_j a_j f_j+\sum_{D\subseteq\{1,\ldots,m\}}s_D\prod_{k\in D}g_k,
   $$
   where each $s_D$ is a rational sum of weighted squares with nonnegative rational weights (equivalently an exactly verified rational PSD Gram representation). See G. Stengle, “A Nullstellensatz and a Positivstellensatz in Semialgebraic Geometry,” *Math. Ann.* **207** (1974), 87–97, for the general framework; no bounded-degree or rational search-completeness claim is used. A rigorous structural contradiction or a complete interval cover with verified rounding is also acceptable. A complex-algebraic identity must include correct inverse/saturation conditions if denominators were introduced.
3. Separate discovery from verification: regenerate chosen constraints independently from labels, check an algebraic identity coefficient by coefficient and certify all positivity, or check interval cover, boundaries, and outward enclosures. Calibrate on the four-qubit Bézout identity and a genuinely feasible target-size subsystem. Save any computation as a script with its output alongside it in this directory. If no certificate is found, precisely report the retained equations, region, and any additional scope of partial exclusions.

## Assembly and stopping criteria

C1 sends any complete L2 solution to the lifted shell; C2 ensures a representative satisfying the extra comparisons; C3 contradicts it. L1 and L2 then exclude an AME in $\ker(T+iI)$, and L4 transfers any explicit certified slice margin to the full sector. The all-cut absence alone implies a strictly positive minimum by compactness, but not the sharp value $2\sqrt3-3$. Conversely a certified full-system real zero reconstructs a genuine AME by C1; verify the literal twist, normalization and all physical cut Grams independently and report it prominently.

The exact residual problem until C3 is resolved is $q_w(V)=0$ for all 299,140 labels, the 16,384 real equations $V(I-iH)=I+iH$, the reconstructed Hermitian gauge in 8,177 free variables, and $3840/17\le\operatorname{tr}H^2\le65280$ (optionally with the lossless C2 comparisons). The risk is not setting up this system but obtaining any checkable contradiction coupling enough cuts in this high-dimensional domain.
