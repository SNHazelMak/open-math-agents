# Findings (append-only; newest last)

- [orchestrator, round 0] Validation suite works: ap_polar converges to 1e-13 on AME(5,2), AME(6,2), AME(4,3);
  plateaus at max_err 1.0 on AME(4,2) and ≈0.40 on AME(7,2) (non-existent cases).

- [r1s2, round 1] Smooth L-BFGS on sum_cuts ||D MM^+ - I||^2 solves AME(5,2), AME(6,2), AME(4,3) in <0.02 s (to 1e-16)
  and gives lower, seed-reproducible plateaus than ap_polar on non-existent cases: AME(4,2) 0.608-0.617 (ap_polar 1.0),
  AME(7,2) 0.318697 on both seeds (ap_polar ~0.40) — the latter likely the global min of this loss, a useful
  "certified-no" fingerprint. Validation run 2026-12-09 r1s2: 10/12, fails only (6,4) (max_err 0.517-0.520).
  Reusable pieces in r1s2.py: exact gradients (complex, real, phase-ansatz, log-det; FD-checked) and matrix-free LM.

- [r1s1, round 1] Engineering: on this machine OpenBLAS LAPACK with 4 threads is 4x SLOWER than 1 thread for
  64–256 sized eigh/SVD. Running the m cut projections in a ThreadPoolExecutor(4) under threadpoolctl(1)
  (pip-installed threadpoolctl 3.8) with polar via eigh(MM^†) gives a full 35-cut sweep for (8,4) in ≈0.43 s
  vs ≈5–7 s with core.project_cut. See strategies/r1s1.py (_eig / F_grad) to reuse.
- [r1s1, round 1] Note for the meta-agent: AME(6,4) exists trivially as AME(6,2)⊗AME(6,2) (pair parties A_iB_i).
  So the (6,4) validation instance tests numerical difficulty only; any d=4 strategy could cheat with a product
  construction (I did not). Conversely AME(8,2) does not exist, so this route says nothing about (8,4).
  Diagnostic idea: perturb a product AME(6,2)^⊗2 by ε·random and see the basin radius of L-BFGS/F for (6,4).

- [r1s3, round 1] `strategies/r1s3.py` (L-BFGS on sum_cuts ||D MM^dag - I||^2 inside group-invariant subspaces, loss on
  cut-orbit representatives; LM polish for small reductions) passes validation 12/12. AME(6,4) is found in ~0.5 s by a
  **PSL(2,5)-permutation-invariant** ansatz (A5 on the projective line, 144 orbit parameters, a single cut orbit):
  so permutation-symmetric AME(6,4) states under a 2-transitive group exist. AME(6,2) likewise via PSL(2,5) instantly.
  Z_n-cyclic ansatz (V in I,Z,X,F, any character) did NOT find AME(6,4) in 20 s; the slow tail (sublinear L-BFGS at
  max_err~1e-9) needed Levenberg-Marquardt polish. Run dirs: runs/20261209-2041*_r1s3_validate, the latest r1s3_validate.

- [structure, round 1] Structure analysis of saved states (scripts analysis/lib.py, a64.py, a64b.py, a84.py; ~2 CPU-min).
  **AME(6,4)** (6 hits, all r1s3 PSL(2,5)-invariant): used a degree-3 LU invariant tr[rho_R^{x3} (x)_p P_{sigma_p}]
  (R = 4 parties, mixed transpositions/3-cycles, `inv3R` in lib.py). The hexacode codeword state sum_{c in [6,3,4]_4}|c>/8 gives
  16.000 under all 720 party relabelings, and AME(6,2)⊗AME(6,2) is LU-equivalent to it (overlap 1.0 after LU optimisation, equal invariants).
  Only 1 of the 6 found states is hexacode (runs/20261209-204936_r1s3_validate s0: overlap 1.0, IPR 1/64 = minimal support). The other five
  give 15.26, 13.57, 8.78, 8.74 and 8.78 (the two 8.78 values are probably the same state). For 205154 s0 every relabeling gives 4.825 or 8.741,
  never 16, so these states are **not LU-equivalent to the hexacode even up to party permutation**. They are non-stabilizer,
  non-minimal-support AME(6,4) states (best max_U Σ|psi|^4 = 0.22–0.97 × 1/64). They come in several LU classes, probably a continuous family,
  and those near 16 (0.987 LU-overlap with hexacode) look like deformations of it. 205154 s0 has exactly 60 = |A5| party-permutation
  LU-symmetries (identity-start check), so the PSL(2,5) ansatz picks a symmetry-broken branch, not the S6-symmetric hexacode.
  Consequence: d=4 AME states very likely include positive-dimensional non-stabilizer families (not yet proven; check the tangent-space dimension at the hexacode), so the (8,4) stabilizer no-go results say little.
  **(8,4) near-solutions** (2 AGL(1,8) states at 0.735, best PSL(2,7) at 0.653): the error is spread over all 35 cuts (PSL state: 21 cuts at 0.653,
  14 at 0.587; AGL states: all within 0.730–0.735). D·rho_S has a broad spectrum from 0.00 to 2.97, with ~25% of the 256 eigenvalues
  below 0.5, so this is not a low-rank defect. Shor–Laflamme enumerator (via marginal purities; ideal AME(8,4): A_1..4 = 0, A_5..8 = 840, 4620, 21000, 39075):
  PSL state A_1..4 = 0, 0.012, 0.165, 26.5; AGL states 0, 0.003, 0.40, 35.4. **The defect is almost entirely weight 4.** The near-solutions are
  essentially 3-uniform states, and the hard part is A_4 → 0. They are also far from code-like: max_U Σ|psi|^4 ≈ 0.008–0.06 × 1/256,
  and every transposition moves the state to LU-overlap ≈ 0.24, so there is no hidden extra permutation symmetry.
  Ansatz suggestions: (1) monitor and minimise A_4 directly (Σ_{|S|=4} d^4 tr rho_S^2 − 35) inside families that are 3-uniform
  by construction, e.g. deformations of F4 [[8,0,4]] stabilizer states (smallest stabilizer A_4) by diagonal phases on cosets or by
  local-unitary-twisted symmetry. (2) For d = 4, use group-invariant subspaces with local twists (monomial/LU-twisted PSL(2,7) or AGL(1,8)),
  because plain permutation invariance already selected a non-hexacode branch for (6,4) and has no AME point for (8,4) at the scales tried.

- [r2s3, round 2] `strategies/r2s3.py` (seeded deformation + basin hopping; PARENT r1s2) **passes validation 16/16 on fresh
  seeds 2000-2001** (hash 7a85fb2ed1, runs/20261209-212834_r2s3_validate): (6,4) in 4.9-5.3 s, (4,4) in 1.1-1.2 s, negatives
  (4,2) 0.58/0.62, (7,2) 0.318697, (8,2) no hit. Seeds = codeword states of random linear [n,k]_q codes ranked by an exact
  combinatorial score (rank rho_S = |C|/(|K_S||K_Sc|), K_S = codewords supported in S; verified against core.cut_errors),
  then seed + eps*random, L-BFGS on sum_cuts ||D MM^+ - I||^2 (threaded exact gradient, 0.14 s/eval for (8,4)), LM polish.
  **(6,4) basin radius** (probe runs 20261209-212639/-2127xx, R2S3_PROBE=1, 17 restarts, all reported per restart): from an exact
  MDS ([6,3,4]_4) seed, eps = 0.05..0.7 (noise norm relative to seed) -> AME every time (6/6). From NON-AME F4-linear seeds
  (score 12 or 18, i.e. 2-3 cuts at rank D/4): eps <= 0.35 -> AME 5/5, eps 0.5 -> 1/2, eps 0.7 -> 0/2 (back on the r1s2 glassy
  floor 0.52, time-limited after 3.75 s). So stabilizer seeds put descent inside the AME basin even when the seed itself is not
  AME, whereas random starts never get there (dead_ends r1s1/r1s2).
  **(8,4)** (runs/20261209-213113_r2s3, 2 seeds x 150 s, 6 restarts, best max_err 0.99999997; F4-linear seeds: best score 48 =
  8 cuts at rank D/4, from ~4000 random [8,4]_4 codes). 5/6 initial descents converged (|grad| ~ 1e-4, f stationary to 1e-12),
  1 time-limited. Every converged restart ends at a **quantized critical point**: integer 2*sum err^2 (~A_4) in {12, 12, 14, 16, 18}
  (per restart), every cut either exactly maximally mixed or with a flat spectrum of rank D/2 (err 1) or D/4 (err sqrt 3).
  E.g. s0 final: 29/35 cuts exact, 6 cuts with D*rho = 2*P_128; s1 final: 28 exact, 7 at rank 128. States have full support
  (65534-65536 nonzeros), so they are not codeword states in this basis but look like LU images of additive (F2 / qubit-pair)
  stabilizer states, which BMS Lemma 49 already excludes as AME. Note A_4 ~ 12 is far below the smooth near-solutions
  (PSL(2,7): ~26.7) although max_err (1.0) is worse than 0.653: the sum-of-squares loss prefers concentrating the defect on a
  few cuts.

- [r2s2, round 2] `strategies/r2s2.py` (code-supported ansatz psi = sum_{c in C} a_c|c>, C a random linear [n, n/2+1(+1)]_q code
  of strength n/2, sparse fibre-pair loss + L-BFGS on phases, then free amplitudes, then sparse LM) passes the extended
  validation 16/16 on fresh seeds 2000-2001 (runs/20261209-2131*_r2s2_validate). (6,4) and (4,4) are solved in <0.35 s by the
  **phase-only stage** (uniform |a_c|) on a random [6,4]_4 / [4,3]_4 strength-3/2 code: full code support 256 (resp. 64),
  i.e. uniform-modulus, non-minimal-support AME(6,4) states (numerical, not certified; LU class not checked). Non-hits stay
  away from 0: (4,2) 0.5774, (7,2) 0.4058, (8,2) 0.79-0.80. Note r1s2's full-space phase-only ansatz (4096 phases) failed (6,4)
  at 0.62, so restricting the support to a strength-n/2 code is what makes d=4 easy here.
  Diagnostic: on (8,4) the dim-5 phase-only loss sum_cuts err^2 has exact-integer minima A4 = 2*sum err^2 = 12 and 18 (two/three
  cuts at err = sqrt(3), rest 0, presumably stabilizer states inside the ansatz) that are lower than any balanced point we found (A4 >= 17.5).

- [r2s1, round 2] `strategies/r2s1.py` (PARENT r1s3): eigen-subspaces U_g psi = lambda_g psi of *monomial* actions
  (perm of parties x per-site local monomial op [GF(d)-affine level maps, Frobenius, additive-character / Z_d-Pauli /
  random 2d-th-root phases] x character), built from generators only by vectorised label propagation with pointer
  jumping (inconsistent-phase orbits killed); loss on cut-orbit reps via precomputed flattening positions (no
  transposes, ~25-60 ms per fg on (8,4), 1 BLAS thread); L-BFGS to stationarity + matrix-free LM with analytic J.
  Invariance (U_g psi = lambda psi to 1e-16) and gradients (FD ratio 1 +- 3e-9) unit-checked.
  Validation PASS 16/16 on fresh seeds 2000-2001 with the exact file used for (8,4) (runs/20261209-213511_r2s1); a pre-edit version (only a CG guard and restart cap changed) passed 16/16 on seeds 0-1;
  (6,4) and (4,4) found by the plain PSL(2,5)/PSL(2,3) restart in 0.02-3.6 s. (8,4): runs/20261209-213511_r2s1,
  2 seeds x 150 s, 27 restarts (3 sampling failures logged as `empty`). Per restart (max_err / 2*sum_cuts err^2):
  * PSL(2,7) plain: 2/2 converged: 0.7802/28.43, 0.6527/27.52.
  * PSL(2,7) twisted (all accepted ones were "global" twists V_g^{x8}): 5 restarts, 4 converged (rel |g|/f 2e-8..3e-7):
    0.6527/27.52 (dim 56), 0.7257/36.13 (dim 96), 0.8143/35.38 (dim 74), 0.8450/36.81 (dim 40); 1 time-limited 0.7685.
  * AGL(1,8) plain: 1 converged 0.7331/37.24, 1 time-limited 0.7444.
  * AGL(1,8) twisted (global): 6 restarts, 5 converged: 0.7334, 0.7465, 0.7532, 0.7550, 0.7884 (A4-proxy 37.2-39.4);
    1 time-limited 0.7410.
  * Z_8 twisted (site/mixed, dims 957-4096): 6 restarts, 0 converged (time-limited at ~20 s, 133-243 its): 0.734-0.818.
  Observation: the r1s3 best point max_err 0.652668 (A4-proxy 27.52) is reproduced exactly from two unrelated starts,
  once in the plain 516-dim PSL subspace and once in a 56-dim twisted subspace, so it is a highly symmetric
  isolated critical point (it carries extra monomial symmetry beyond PSL(2,7)). Best (8,4) this run: 0.652668, no hit.

- [r3s2, round 3] Parent seed diagnostic (`20261209-213113_r2s3`): 29/28 near-perfect cuts (all below 9.3e-4, not exactly zero in the files), seed A4=12.0000022/14.0000008. Binary Pauli expectations (XOR shifts and Walsh transform) are not 0 or unit modulus in the saved basis: largest nonidentity modulus on the bad cut (0,1,2,7) of s1 is 0.7406. The bad residuals D*rho-I are nearly Pauli products (second/first one-site operator Schmidt ratio <8.8e-4). Diagonalizing their dominant local factors in compatible frames gives 16 independent near-unit binary Pauli expectations per state (11 X-shift + 5 Z for s0, 13 + 3 for s1). These generators must commute since any anticommuting pair has sum of squared expectations <=1; the joint-eigenspace projector union bound gives fidelity >=0.999750/0.9999995 with a stabilizer in the fitted frames. This is a numerical proximity result, not exact stabilization of the input files.
  `r3s2` (hash 6e467a3a08) passed initial and fresh validation 16/16 each, including AME(6,4)/(4,4) via the generic scored code pool (`20261209-220207_r3s2_validate`, `20261209-220229_r3s2_validate`). Target (`20261209-220306_r3s2`): non-Clifford two-site kicks and log-sum-exp of squared cut errors (with a mean-square anchor) broke the concentration in 6/6 restarts; none reached stationarity, all time-limited, 44-58 iterations each and target evaluations logged every <=2.41 s. Per-restart endpoint (max_err/A4/grad_norm), s0: 0.63165/19.528/0.0479, 0.63064/21.387/0.0278, 0.65702/18.277/0.00814; s1: 0.62574/19.018/0.0223, 0.62799/20.682/0.0368, 0.65509/18.270/0.00901. All endpoints had zero cuts below 0.01; the `done` log is a summary, not a fourth restart. Best accepted iterate: max_err 0.6240473, exact-weight A4=19.0661, 2*sum err^2=19.5424 (A3=0.09227); no HIT and no stationary-point claim. The softer loss preserved a lower A4 but a worse max_err in both final-budget restarts (kick strength and gate count also varied, so not a controlled causal comparison).
  Calibration (`20261209-220506_r3s2_calibrate`): AME(4,6) not found, best max_err=0.197889. 24 restarts: 18 stationary (per-restart max_err 0.19893-0.20418, |g|<1e-5), 4 iteration-capped and 2 time-limited. Approx. 2.7 runner wall-minutes across all runs, <=10.8 CPU-minutes at four threads. Next: fit Pauli frames, enumerate two-site Pauli generators preserving the near-perfect-cut marginals to first order, then test whether finite non-Clifford angles reduce the worst cuts before unrestricted descent.

- [r3s1, round 3] `strategies/r3s1.py` (PARENT r2s1; imports r2s1's TwistedAnsatz/_fg/_lm): eigenspaces of H = S x| G with
  S a CSS Pauli group from G-invariant modules M = B (x) L (B an F_p[G]-submodule of F_p^n found as G-orbit spans: repetition,
  extended Hamming H8, even weight; L an F_p-line of F_d or F_d), G-invariant characters, plus Z_7-characters of AGL(1,8).
  Validation PASS 16/16 on fresh seeds 3100-3101 (runs/20261209-221715_r3s1_validate; the seed-3000 run of an earlier version
  failed (5,2),(4,3) because it had no cyclic/fallback ansatz). (6,4)/(4,4) found by the plain PSL restart in 0.06-4.3 s.
  Calibration AME(4,6): NOT solved (0.170 / 0.184 after 30 s; d=6 is not a prime power, so only plain/r2s1-twist restarts).
  **Monomial stabilizer of the 0.652668 point** (runs/20261209-213511_r2s1 state s1, analysis/r3s1_stab.py, ~1 CPU-min useful):
  backtracking over all 240 cosets of PSL(2,7) in S8 x level perms (pruned by 1-/2-site moments of |psi|^4,|psi|^6) + exact
  modulus check + product-phase fit: the full monomial stabilizer (computational basis) is exactly PSL(2,7) x scalars, order
  168; pure-local monomial symmetries (pi = id) are trivial, and no level permutation is allowed at all. So the r2s1
  remark "carries extra monomial symmetry beyond PSL(2,7)" is not supported for this state (the 56-dim global-twist hit was
  presumably an LU image of it). PSL-plain converged restarts over rounds 1-3 land on few discrete values: 0.652668
  (A4-proxy 27.52; 3 times: r1s3, r2s1, r3s1 s1), 0.780229 (28.43; r2s1, r3s1 s0), 0.758 (r1s3, n=1).

- [r3s3, round 3] `strategies/r3s3.py` (family `global-stochastic`, PARENT `r1s2`, validated hash `5d0b5f55b7`, 1 worker
  thread / 12.8 CPU-min total): two-stage population global search combining (1) vectorized discrete Parallel Tempering
  (conflict-targeted Heat-Bath + Hamming-1 prefix-neighbor swaps + column crossover) on compact D x (n-k) orthogonal-array
  tables minimizing exact k-marginal collision energy E_OA, (2) memetic continuous state population with LU-aligned
  crossover/DE, 2-qudit entangling mutations, batched eigh/Newton-Schulz Sinkhorn + Product-Space RRR waves, and L-BFGS+LM,
  plus (3) compact permutation-orbit Differential Evolution (`DE/current-to-best/1/bin` + L-BFGS/LM).
  * **Validation PASS 16/16 on fresh seeds 3100..3101** (runs/20261209-224307_r3s3_validate): (4,3) 0.0 in 0.02-0.03 s and
    (4,4) 0.0 in 0.14-0.28 s directly from Stage 1 OA-PT (numerical/exact permutation states); (5,2) 1.1e-16 in 0.6-0.8 s;
    (6,2) 2.6-2.9e-16 in 0.9 s; (6,4) 3.3e-16 / 9.7e-16 in 14.6-16.6 s (via restart 2 PSL(2,5) orbit DE); negatives
    (4,2) 0.577350 (=1/sqrt 3), (7,2) 0.318697, (8,2) 0.798-0.811. Also found a full-space (non-orbit) numerical AME(6,4)
    hit 5.70e-16 in 6.01 s on seed 0 (runs/20261209-223400_r3s3) from a Stage-1 sparse near-OA support (oa_E=388, eps=0.005).
  * **Calibration AME(4,6) (hard non-stabilizer target)**: Stage 1 OA-PT reliably finds Euler's optimal 2-collision
    almost-OLS(6) (oa_E=4, max_err=1/3, mean_err=1/9, 2 cuts exact) in 1.4-4.7 s with zero prime-power assumptions.
    From oa_E=4 + small complex/real perturbations, cyclic polar drops to sin(pi/18)=0.173648 and L-BFGS converges
    reproducibly on both seeds to a sharp non-glassy critical point at **max_err = 0.0871557427 (= sin(pi/36))**,
    **A4_proxy = 0.0303845 (= 4 sin^2(pi/36))**, |grad| = 9.4e-9..1.5e-7 (runs/20261209-221939_r3s3_calibrate and
    20261209-223659_r3s3_calibrate; cut 1 exact 3.5e-10, cuts 0 & 2 have flat 18+18 singular values sqrt(1 +- sin(pi/36))).
    This beats r3s1 (0.170-0.184) and r3s2 (0.198-0.199) by >2x in max_err and >5x in A4_proxy, though AME(4,6) was not
    solved to <1e-9. Budget cap (~12 CPU-min) reached after fresh-seed validation, so (8,4) was not run this round.

- [structure, round 3] Analysis scripts analysis/r3_a84.py, r3_frame.py, r3_a64.py, r3_a64_minsupp.py, r3_additive.py (~5 CPU-min).
  Normalisation everywhere: Shor-Laflamme A_j = sum over all j-subsets, A_0 = 1 (ideal AME(8,4): A_1..4 = 0).
  **AME(6,4) hits of rounds 2-3 (22 numerical hits, 13 runs).** LU test: I = 4096 tr[rho_R^{x3} P_sig] (R=(0,1,2,3), round-1 sig). The hexacode
  gives 16 for all 720 relabelings, so I != 16 at the identity labelling rules out LU equivalence up to relabeling. Hexacode-equivalent (I = 16, support 64):
  r2s3_validate s2000/s2001 (seeded from MDS codes) and all four r3s2_validate hits (codeword states). Not hexacode: the r2s2 hits (I = 2.1-9.7,
  uniform modulus on 256 codewords), the r2s1/r3s1/r3s3 orbit and full-space hits (I = 8.7-15.99), and the r2s3 probe runs (I = 1.0, 10.0).
  (a) **Minimal support with free phases.** 214614_r2s2 s2900 (I=9.72) and 223400_r3s3 s0 (I=10.58) reach max_U IPR*64 = 1.000000 in a local basis:
  support = OA(64,6,4,3) of index 1 with modulus exactly 1/8, and the phases are NOT a product of per-site phases (residual spread of +-2.5 rad).
  Reason: for an index-1 OA of strength n/2 every flattening is a phased permutation matrix, so **any** phase function gives an AME state. This is a
  continuous family (64 - 19 = 45 phase parameters mod diagonal LU), which explains the many inequivalent "non-stabilizer AME(6,4)" classes of
  round 1. It is a d=4 artefact of the existence of the MDS hexacode and has no (8,4) analogue, because an index-1 OA(256,8,4,4) is excluded (Bernal).
  (b) **Rigidity.** First-order tangent space of the AME set (LOBPCG on sum_{c>=2} ||Herm(V_c U_c^+)||^2 restricted to V = A U_1; LU orbit = 91 real dims):
  hexacode nullity >= 420 (all 420 lowest eigenvalues < 1e-6; a highly singular point). Non-minimal-support hits 212616_r2s2 s0 (support 256) and
  212639_r2s3 s0 (full support) have nullity exactly 91, so they are **isolated mod LU** (spectral gap 0.33 / 0.29; residuals 2e-10 and 8e-7, so the second is
  less certain). So generic d=4 AME points are rigid isolated points, and the stabilizer/MDS points are high-multiplicity hubs. This fits r2s3's
  observation that stabilizer seeds have large basins. It also suggests any AME(8,4) state is an isolated non-stabilizer point, not a family to slide along.
  **(8,4) near-solutions.** The r3s2 best (0.6240, s1): A_1..4 = 0, 0.001, 0.092, 19.07. The defect is **spread**: A4(T) over all 70 4-sets lies in
  0.063-0.389 (CV 0.31), the per-site and per-pair loads are uniform to +-10%, and the cut errors are 0.26-0.62 with only 5 cuts below 0.41 (s0: 0.38-0.63, CV 0.17).
  No relabeling other than the identity preserves the 2-4-body marginal spectra, and there is no continuous local symmetry (dim 0), for both r3s2 states and both r2s3 parents.
  They are LU-far from their r2s3 parents (LU overlap 0.08-0.09), from each other (0.07) and from the PSL 0.6527 point (0.06), so they sit in a new basin,
  not a deformation of the stabilizer seed. The residual R_T = 256 rho_T - I on the worst 4-set of s1 is dominated by one product operator
  (single-site op-Schmidt sv 1, 0.27, 0.27, <0.13), with a dominant one-site factor of eigenvalues ~(+-1/2, +-1/2), i.e. a binary-Pauli-like Z(x)1 on a qubit pair. The
  dominant one-site factors are different for different 4-sets: they span >= 10 of 15 traceless directions per site, with no |overlap| > 0.9 cluster larger than 9/35.
  So there is no single hidden local frame. The PSL point's residual is instead isotropic (16 near-equal op-Schmidt values per site).
  **lambda = 2 OA support: exact reduction and an additive no-go.** For a state supported on a strength-4 OA C of size 512 (index 2), every row and column of
  each 4|4 flattening has exactly 2 entries. Unitarity therefore forces every cut's support graph to be a disjoint union of K_{2,2} blocks (a longer cycle
  gives two rows overlapping in exactly 1 entry). Equivalently the partner involutions sigma_T (c -> the unique other codeword differing from c only in T) satisfy
  sigma_S sigma_{S^c} = sigma_{S^c} sigma_S for all 35 cuts. MacWilliams then forces the distance distribution A_1..3 = 0, A_4 = 70, A_5..8 = 112, 112, 176, 41
  (dual B_5..8 = 56, 28, 24, 19, LP-feasible). If C is **additive**, its dual would be an additive [8, 3.5, 5] quaternary code, which does not exist
  (Bierbrauer-Edel-Faina-Marcugini-Pambianco, "Short additive quaternary codes"; my random greedy search also stalls at F2-dim 6). So **index-2 supports
  must be non-additive**. Given a valid support, the AME condition with uniform modulus is purely a phase problem: f(c) f(sigma_S sigma_Sc c) = - f(sigma_S c) f(sigma_Sc c) for all
  c and all 35 S (4480 equations in 512 unknown phases, linear mod 2pi, so solvable or refuted exactly). A quadratic f on an additive C would be a stabilizer state, consistent with the no-go.
  Ansatz suggestions: (1) Search over non-additive OA(512,8,4,4) supports (e.g. with r3s3's OA-PT tables) under the extra commuting-involution (K_{2,2}) constraint, then solve the phase system exactly. Any solution would be an exactly certifiable AME(8,4) state, and if no such support exists that rules out index 2 completely. (2) For continuous search, seed from the
  new r3s2 basin (spread defect, no symmetry). Replace sum-of-squares losses with per-4-set A4(T) balancing, because concentrated-defect stabilizer points
  are high-multiplicity hubs (hexacode nullity >= 420 vs 91 for generic points) that attract descent.
