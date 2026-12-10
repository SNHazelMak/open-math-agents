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

- [r4s2, round 4] `r4s2` (`3d4e9ca7ad`, parent `r3s2`) passed 16/16 on fresh seeds 4000–4001 (`20261209-230419_r4s2_validate`); with `AME_NO_FALLBACK=1` the same hash passed 16/16, solving all five positives via exact graph seeds. Fresh validation exercised both graph and dimension-matched archive starts through the same annealed sphere trust loop.
  **(8,4)** (`20261209-230439_r4s2`): both F4 search passes found **34/35** perfect cuts, with remaining Schmidt rank 16 (independent exact kernel count; edges in logs); grouped binary and Z4 maxima were 26 and 28 respectively. Two continuous restarts, both time-limited (0 stationary), with max_err logged at gaps <=2.09 s. Per-restart endpoint `(max_err, 2*sum err^2, A4, |grad|)` at tau=0.028: archived 0.624 seed `(0.585208, 20.84549, 19.95979, 9.61e-4)`; F4 seed `(0.591362, 23.03775, 21.42650, 1.12e-3)`. Their best iterates were `0.58477663/20.90355/20.02042` and `0.58968027/23.15344/21.52332` (max_err/proxy/A4). No HIT: 0.624 is not a floor along this continuation, but no lower stationary floor was established.
  **(4,6)** not solved (`20261209-230644_r4s2_calibrate`, same hash): both restarts stationary for the smoothed loss, endpoints `0.198058/9.07e-6` and `0.195324/8.22e-6` (max_err/|grad|); best `0.19531766`. Cost: 125.86 runner wall seconds x 4 plus 4.72 diagnostic wall seconds x 4 (~8.71 CPU-min); exact-rank, finite-difference and trajectory checks in `analysis/r4s2_summary.py`. Next: give the archived 0.58478 checkpoint one longer fixed-tau continuation to |grad| < 1e-5 before lowering tau.

- [r4s1, round 4] (family algebraic; claude-opus-5.5; strategies/r4s1.py, PARENT None, no inherited code; 1 BLAS thread.)
  **Validation PASS 16/16 on fresh seeds 4000-4001** (first and only validation of this hash; runs/*_r4s1_validate) by the new
  exact method alone: (5,2),(6,2) by the exact mod-2^24 Smith-form phase solve on index-2 binary group-code supports
  (28 K22 equations, phases in Z/4 found), (4,3),(4,4),(6,4) by index-1 group codes (Z3 / F4-linear, hexacode-type) in
  0.01-4.4 s. Negatives: (4,2) 0.7071 and (7,2) 0.8660 = the phase system on the index-2 supports ([4,3,2], Hamming [7,4,3])
  is exactly inconsistent; (8,2) no support exists (returns random state).
  **CWS / union-stabilizer route to ((7,4,4))_4 is closed for the two pure label types** (analysis/r4s1_cws.py, 13 s, plus
  r4s1_cws_sanity.py 3 s). QMDS => pure => the CWS base stabilizer state must be 3-uniform on 7 ququarts.
  (i) Binary-additive labels (F4, Z2^2 = 14-qubit graph with paired qubits): a 3-clique {0,a,b} has a, b, a+b in Good, so
  {0,a,b,a+b} is an additive [[7,1,4]]_4 code, excluded by Ball-Moreno-Simoens. Computationally even stronger: on 30 sampled
  3-uniform bases (15 F4-linear 7-vertex graphs, 15 random 14-qubit pair-graphs) the Good set (syndromes whose stabilizer coset
  has no element of site-weight <= 3) is EMPTY, i.e. covering radius <= 3, so there is not even a ((7,2,4)) CWS code on them.
  Sanity check: with weight <= 2 errors |Good| ~ 11860/16384.
  (ii) Z4 labels: no 3-uniform Z4 stabilizer state on 7 ququarts exists. Proof: S-bar = S mod 2 is binary isotropic and
  T = {x : 2x in S} mod 2 equals S-bar^perp; every nonzero x in T has wt(x) = wt(2x) >= 4, so T would be a pure [[7,k>=0,4]]_2,
  which does not exist. Exhaustive check of the graph special case: 0 of all 2^21 binary graphs on 7 vertices is 3-uniform.
  (iii) Mixed per-site types (z Z4-sites): counting with S[2] and 2S excludes z = 2..5 for the base state; z in {1,6} is NOT settled.
  **New exact no-gos for (8,4)** (2-torsion counting, same idea): (a) no *mixed* Z4/Z2^2 stabilizer AME(8,4) exists: for z >= 4
  injectivity of S[2] on 4 sites forces S[2] = 2S, which is then not injective on a 4-set containing a Z2^2 site (z < 8); z <= 3
  forces S elementary abelian with |S| <= 2^(16-2z), so z = 0 (BMS); z = 8 is the Z4 case. (b) No index-2 OA support that is a
  group code for ANY per-site abelian group type: its dual A (|A| = 128, Hamming distance 5) has |A[2]| >= 32 > 16 for z >= 4,
  is elementary and violates Singleton for z in {2,3}, and is an additive (8,2^7,5)_4 code for z <= 1 (Bierbrauer et al.: none).
  (c) Non-additive union supports C = A u (A+t), 2t not in A: then A+<t> is an index-4 strength-4 group code whose dual B
  (|B| = 64, d >= 5) must be elementary abelian with z <= 2, and C = phi^-1{0,1} for a character phi with image Z4 that is
  nontrivial on each of the 70 order-4 subgroups supported on 4-sets. This finite family is the only open part of the
  union-of-two-cosets index-2 route.
  **(8,4) run** (runs/20261209-231719_r4s1, validated hash, 2 seeds x 150 s): 564,669 random dual subgroups B over random
  per-site types (all M = 1/2/4), 0 with min site-weight >= 5, so no support reached the phase stage (each candidate is an exact
  test; there is no convergence/time-limited notion per restart). Returned state is a random fallback (max_err 1.004/1.006,
  meaningless; A_4 not reported). Consistent with (a)-(b); for (c) only ~2% of candidates had z in {1,2} with socle generators,
  so this is a sampling negative, not exhaustive.
  **Calibration AME(4,6): not solved (0.7071), and INVALID**: GroupSpace.closure takes the max instead of the lcm of component
  orders, which is wrong only for non-prime-power d (Z6: orders 2 and 3), so for d = 6 the "subgroups" were not closed (76/200
  test supports failed strength). Validation and (8,4) (d in {2,3,4}) are unaffected. Not fixed to keep the validated hash.
  Compute: ~8.7 CPU-min (validation 121 s, (8,4) 301 s, calibration 60 s, quick tests ~22 s, analysis ~18 s; 1 thread).

- [r4s3, round 4] `strategies/r4s3.py` (family `global-stochastic`, PARENT `r3s3`, validated hash `f6016eefea`,
  `AME_NO_FALLBACK=1`, 1 worker thread): index-`d` (`M = d^(k+1)` rows: 1024 for (8,4), 256 for (6,4), 64 for (4,4),
  216 for (4,6)) non-linear strength-`k` near-OA population search with NO `r1s3` orbit fallback and NO linear codes.
  Stage 1 combines quasigroup-tree PT + non-linear coordinate-conditioned slice switching (enforcing both `Z_d`-affine=False
  and `XOR`-affine=False) with random-start free-table PT; Stage 2a runs fast sparse support-restricted phase then free-amplitude
  L-BFGS + sparse LM; Stage 2b releases into full-space balanced smooth-max (`tau=6, anchor=0.25`) / quartic (`tau=0`)
  L-BFGS + LU-aligned crossover/entangling kicks + LM polish (identical code path for (6,4) and (8,4)).
  * **Validation PASS 16/16 on fresh seeds 4000..4001** (`runs/20261209-231525_r4s3_validate`, `AME_NO_FALLBACK=1`):
    the NEW method solves all 5 positive cases on its own with zero fallback: (5,2) 1.35e-16/1.88e-16 (0.50-0.51 s),
    (6,2) 2.76e-16/2.61e-16 (0.51-0.66 s), (4,3) 3.26e-16/3.10e-16 (0.09-0.13 s), (6,4) 7.94e-14/5.03e-15 (4.35-4.56 s;
    solved from strictly non-linear 256-row `oa_E=0` OA supports + Stage 2a phases -> Stage 2b full-space release),
    (4,4) 2.37e-16/5.33e-13 (0.07-0.17 s); negatives (4,2) 0.5774, (7,2) 0.3071, (8,2) 0.7260/0.7348 (all within 20 s).
    Pre-validation diagnostics (`analysis/r4s3_oa_diag.py`, `r4s3_oa_diag2.py`, `r4s3_nl_diag.py`, `r4s3_qg_pt_diag.py`,
    `r4s3_unit_check.py`) showed why random high-singleton near-OAs fall into the 0.52 glassy floor on (6,4) whereas
    low-singleton non-linear quasigroup/slice-switched index-`d` near-OAs enter the AME(6,4)/(4,4) basins directly.
  * **Target AME(8,4)** (`runs/20261209-231753_r4s3`, validated hash `f6016eefea`, `AME_NO_FALLBACK=1`, 2 seeds x 150 s,
    6 independent restarts, all seeded from strictly non-linear 1024-row strength-4 near-OA tables `is_nonlinear=True`,
    `oa_E` per restart: s0 640/4600/4332, s1 1088/4096/5120): no HIT. Best returned `max_err = 0.732550` (`mean_err = 0.6935`,
    `A4_proxy = 33.72`, s1 r1 `supp_phase_end`); s0 best returned `0.814489` (`mean_err = 0.5365`, `A4_proxy = 21.61`).
    Stage 2a (12 supports x 2 sub-stages = 24 L-BFGS runs): 7/24 converged (`2/12` `supp_phase`, `5/12` `supp_free`), 17/24
    time-limited; best converged non-linear 1024-row support reached `A4_proxy = 17.64` (`max_err = 1.0161`, `|grad|=4.3e-5`,
    s0 r1 supp0 `oa_E=640`, `tau=4`). Stage 2b full-space release (6 restarts): **0/6 converged, 6/6 time-limited** at 60-84
    L-BFGS iters (~35 s each, **unconverged, not a dead end**). Per-restart Stage 2b endpoints (`max_err / A4_proxy / |grad| / it / tau`):
    s0 r1 `0.8145 / 21.61 / 18.32 / 74 / tau=6` (passed through `max_err=0.7258, A4_proxy=31.95` at it 35);
    s0 r2 `1.1530 / 34.15 / 78.25 / 60 / tau=0`;
    s0 r3 `0.8885 / 35.37 / 6.16 / 78 / tau=6`;
    s1 r1 `0.9409 / 21.24 / 24.87 / 84 / tau=6` (passed through `max_err=0.7117, A4_proxy=31.16` at it 54);
    s1 r2 `0.9964 / 16.79 / 1396.8 / 68 / tau=0` (broke below the integer 18.00 shelf to 16.79, still dropping sharply);
    s1 r3 `0.8863 / 26.91 / 20.32 / 68 / tau=6`.
    Trajectory finding: with `tau=6, anchor=0.25`, Stage 2b initially lowered `max_err` to `0.712-0.726` then traded higher
    `max_err` for steep `A4_proxy` drops (`31 -> 21`) before hitting the ~35 s per-restart cap; stronger annealed `tau` (smaller
    anchor), tracking best-`max_err` iterate inside L-BFGS, and 1-2 longer restarts (~75-140 s) are needed to reach stationarity.
  * **Calibration AME(4,6)** (`runs/20261209-232306_r4s3_calibrate`, validated hash `f6016eefea`, 1 run x 2 seeds x 30 s,
    no calibration tuning): NOT solved, but best validated calibration `max_err = 0.124889` (`mean_err = 0.1188`,
    `A4_proxy = 0.0850`, s0 r4, converged `stalled`, `|grad|=2.3e-4`, from exact non-linear 216-row OA `oa_E=0`); s1 best
    `0.174481` (`A4_proxy = 0.1793`, r2, converged `stalled`, `|grad|=8.7e-6`). Across 14 restarts (39 full-space L-BFGS calls):
    12 converged, 25 maxiter-capped, 2 time-limited; Stage 2a converged 74/77 calls.
  * **Budget (rule 3/10)**: 8.40 runner CPU-min (1 thread: validate 2.16 + (8,4) 5.03 + calibrate 0.99 + (6,4) sanity 0.22) +
    0.55 out-of-runner CPU-min (`analysis/r4s3_oa_diag.py` 6.30 s, `r4s3_oa_diag2.py` 5.28 s, `r4s3_nl_diag.py` 17.81 s,
    `r4s3_qg_pt_diag.py` 3.43 s, `r4s3_unit_check.py` 0.01 s) = **8.95 CPU-minutes** total.

- [structure, round 4] Scripts analysis/r4_a64.py, r4_a84.py, r4_a84b.py, r4_a84c.py (total wall ~5.1 min incl. one aborted rerun, OMP_NUM_THREADS=4,
  mostly single-threaded numpy). Normalisation: Shor-Laflamme A_j = sum over all j-subsets of A(T), A_0 = 1 (ideal AME(8,4): A_1..4 = 0, A_5..8 = 840, 4620, 21000, 39075).
  **AME(6,4) round-4 hits vs hexacode** (I = 4096 tr[rho_R^{x3} P_sig], R = (0,1,2,3), round-1 sig; hexacode = 16 for all 720 relabelings).
  All r4s1 hits (6) and all r4s2 hits (6) give I = 16.0000, so they are hexacode-class. The r4s2 states have full support (nnz 4096) but max_U IPR*64 = 1.0000,
  i.e. they are LU images of minimal-support codeword states. r4s3 (non-linear OA supports): 231525_validate s4000 I = 16.0000 (hexacode-class), 231408 s4050
  I = 15.935 (not hexacode, close to it), and **231408 s4051 I = 1.018 and 231525_validate s4001 I = 4.853 (not LU-equivalent to the hexacode even after relabeling; numerical, not certified)**.
  Caveat: max_U IPR (2 random restarts) returned 0.25 for the exact hexacode, so the IPR values below 1 (0.25-0.50) are lower bounds only.
  The tangent nullity of 231408 s4051 is **inconclusive**: there are 96 eigenvalues below 1e-6, but the next ones are at 2e-6 and LOBPCG did not converge on the tail (residual up to 1e-3, 74 s), so isolated (91) vs. a family cannot be decided from this run.
  **The 34/35 F4 graph states of r4s2 (exact).** Both graphs (traj graph_end, s0 and s1) have A = (1, 0, 0, 0, 30, 720, 4800, 20880, 39105). All 30 weight-4 stabilizers
  lie on the two halves of the single bad cut (s0: {0,5,6,7}|{1,2,3,4}; s1: {0,2,3,6}|{1,4,5,7}), 15 on each half. So K_T is an F2^4 isotropic group with all 15 nontrivial
  elements of full weight 4, and psi = (E_T (x) E_Tc)|Phi_16> with E_T the encoder of a 16-dim (2-ququart) code on each half. Exhaustive coset enumeration
  (16-qubit form, all 3.74e6 Paulis of site-weight <= 4): coset min-weight histogram w = 0..4 is [1, 120, 6210, 58293, 912] (s0) and [1, 120, 6210, 57795, 1410] (s1).
  The **covering radius is 4: there are no cosets of min weight >= 5**, and every coset contains at least 30 Paulis of weight <= 4. Consequence: an AME state of the form
  sum_j c_j E_j|G> with orthogonal Pauli shifts whose pairwise syndrome differences are "deep" (the CWS-like route to fixing the one bad cut) cannot exist on these graphs.
  Any shift-superposition ansatz needs exact cancellation of the cross terms.
  **(8,4) r4s2 endpoints.** s0 (0.58478) has LU overlap 0.972 with its r3s2 s1 parent (0.624), so it is the same basin, pushed further. The defect is spread: 29/35 cuts in
  [0.5, 0.6], min 0.395, CV 0.089. A_1..4 = 0, 0.0007, 0.1745, 20.02, and A4(T) lies in 0.139-0.340 (CV 0.20). Per-site A4 load is uniform to +-2%. A small weight-3 defect sits on two disjoint
  triples, (4,5,6) and (0,1,7), at 0.072 each. The A(T) fingerprint suggests pi = (0 6)(1 5)(4 7) (dev 1.7e-3, spectra match to 4e-2 at |T| = 4), but it is **not** a unitary
  LU symmetry (overlap 0.107 with 8 restarts). With complex conjugation added it reaches 0.70, so at best there is a weakly broken antiunitary relabeling symmetry.
  s1 (0.58968, from the graph s1 seed) is a new basin: LU overlap 0.315 with its seed and 0.108 with the r3s2 parent. **All 35 cuts lie in [0.566, 0.590] (CV 0.013)**, so the minimax
  equalisation is essentially complete. Its defect has a sharp structure. A_3 = 0.325 sits almost entirely on the single triple {2,3,7} (0.3205; 33/56 triples < 1e-6),
  **A4(T) = 0 exactly for the five 4-sets containing {2,3,7}**, and the other 65 4-sets carry A4(T) = 0.32-0.347 (total A_4 = 21.52). Per-site loads are 9.96 on {2,3,7} and 11.24 elsewhere.
  No party permutation preserves the fingerprint (min dev 8e-3). Reading: the minimax descent escapes the weight-4 constraints of the 5 sets containing {2,3,7}
  by paying a localized 3-body defect. Both endpoints are time-limited, not stationary (r4s2 notes), so these floors are not established.
  Ansatz suggestions: (1) **Half-cut block ansatz around the 34/35 graph state.** Write psi = sum_{a} c_a (P_a (x) Q_{pi(a)})|G>, where P_a (Q_b) are the 16 coset
  representatives of K_T^perp on T (on T^c), i.e. the 16 orthogonal shifted copies of each half-code. Cut T is exactly maximally mixed iff |c_a| = 1/4. This leaves 16 phases plus a
  pairing pi in S_16 (and the choice of representatives) to fix the 34 other cuts. Their cross terms are an explicit finite polynomial system, cheap to solve exactly or by L-BFGS (each evaluation is 35 matmuls of size 256 x 256). Since there is no deep
  coset, cancellation must come from the phases. (2) **Constrained continuous search with A_3 pinned to 0.** Add a hard penalty or augmented Lagrangian on every A3(T),
  since the equalized s1 floor is reached by trading a localized weight-3 defect (on {2,3,7}) for zero A4 on 5 sets. Then check whether the 0.57-0.59 minimax level persists when that escape is blocked.

- [r5s1, round 5] `r5s1` (code-support; gpt-6.2-sol; parent `r4s2`; SHA-256 `25077676122b50591cb141c5e048c2728351c5c147953b4f454926d61b9745c4`) uses equal-weight orthogonal syndrome branches, a non-affine matching for the 16-branch target, and L-BFGS+LM on all nonselected cut residuals evaluated via finite-field characters. No archived tensors or exact AME graph initializers are used. The selected cut is checked with a direct flattening, and every reported final cut error is cross-checked against the Fourier residual.
  **Validation:** initial `20261209-235455_r5s1_validate` passed 18/18; final `20261209-235555_r5s1_validate_noseed` (500–501) and `20261209-235613_r5s1_validate_noseed` (5000–5001) passed 18/18 each on the same production hash, with 0/20 positives solved at the first point, all positive starts in [0.5378, 1.5236], and maximum log gap 3.002 s. The first (6,4) prototype test used a 9/10 graph and went from 1.028859 to 1.05e-16 in one fit (`20261209-235507_r5s1_noseed`); the final four no-seed (6,4) cases solved in 1–2 fits. These are affine pairings with free continuous initial phases: for four branches all pairings are affine, unlike the (8,4) test. Independent check: `py -m analysis.r5s1_trajectory <run>`.
  **Calibration:** one 600 s AME(8,5) job delegated to the long-run queue to stay inside the round CPU budget, `20261210-000016-e0c76d` (seed 0, exact validated snapshot).

- [r5s1, round 5, results] **AME(8,4):** no HIT in `20261210-000019_r5s1`, exact validated hash `2507767612`, seed 0/1, 300 s each at one BLAS thread. Each seed annealed on both exact 34/35 F4 graphs from r4s2; four graph restarts (149.94–150.00 s each) were all time-limited, with respectively 1,926 / 1,893 / 1,868 / 1,783 pairing-phase fits in seed/restart order (7,458 of 7,471 optimizer-converged, distinct from convergence of annealing). The restart-level running bests were 0.85499134 / 0.85499134 / 0.85455351 / 0.85455351. The best logged state in each restart had `(max_err, 2*sum err^2)` of `(0.85499134, 40.63947)`, `(0.91732776, 49.30848)`, `(0.90127811, 43.23746)`, `(0.91346716, 45.27875)`; the seed-1 running-best update appeared by 93.26 s, between checkpoints. The saved seed-0/1 endpoints have `(max_err, 2*sum err^2, A4)` = `(0.85499134, 40.63947, 34.31801)` and `(0.85455351, 39.77649, 34.42793)`. The exact selected cut was independently checked below 2.1e-14, both matchings are non-affine, and both logged at gaps <=3.03 s. `analysis/r5s1_trajectory.py` reproduces the metrics from runner artifacts. This is not a no-go for the family. In-round CPU cost ~22.1 min excluding queue workers.
  **AME(8,5) calibration:** queued job `20261210-000016-e0c76d` finished with numerical hit `8.84e-14` (proxy `5.47e-25`, 124.57 s; `20261210-000030_r5s1`); the successful graph had 32/35 perfect cuts and started at max_err 2.0, while the earlier 33/35 graph did not solve. The queue worker ran this as an explicit `(8,5)` target, so its leaderboard row is not marked `calibration:true`; the job record and snapshot identify the one calibration run.
  **Long target job:** `20261210-001033-87f6a5`, seed 31, two hours, for additional graph/representative sampling after time-limited sweeps. **Next:** replace the monomial syndrome pairing by a dense 16-by-16 unitary U across the same graph codes; in syndrome/Schmidt bases the selected flattening remains `(U tensor I)/sqrt(D)`.

- [exploit_r4, round 5 scripted job] `strategies/exploit_r4.py` (PARENT r4s2, hash `0533c811c2`; no LLM in the loop) is the
  stall review r4 §2.3 basin sampler. Seed index k selects the start deterministically: k%3=0 "graph" (r4s2 rank-screened
  graph state, random local-Clifford frame + diagonal two-site phase kick 0.1/0.25/0.5; a GUE kick would be LU-covariant
  and make LC variants redundant), k%3=1 "saved" (frozen list of 23 runs/*/state_n8_d4_s*.npy with mtime before
  2026-12-10 00:00, exact on the first pass, r3s2 kick 0.05 on the second), k%3=2 "perturbed" (graph or saved base +
  eps*Haar, eps in 0.05..0.5). Each restart: smooth max annealed at tau = 0.1/0.03/0.01 x max u, then eps-active
  min-norm (NNLS) minimax descent to stationarity (rel. min-norm < 1e-4 at delta <= 1e-3 max) and LM on the sum of
  squares once max_err < 0.05. **Validation `20261210-000949_exploit_r4_validate_noseed` (seeds 5100-5101, 30 s, random
  starts only): 16/18, FAIL on (6,4)**. Both (6,4) seeds ended at 0.508 (time-limited). In probes, 6 complex/real/phase
  starts, 12 sparse random starts and 1 sum-of-squares L-BFGS run all stopped at 0.505-0.52. That is the random-start
  failure the stall review already reported for this descent. solved@1st pt 0/10. The other positives were solved
  from max_err ~1 in < 0.4 s, and the negatives had no hit. So this file is not trusted under rule V. Its (8,4) rows are
  floor evidence, and any hit still goes to the certifier and the skeptic.
  100 long-run jobs were queued (seeds 0-99, 0.1 h each, agent `longrun:exploit_r4`).
  To read them, run `py analysis\exploit_r4_histogram.py`. It prints per-category best, median and worst max_err and
  2*sum err^2 (about A4 near 3-uniformity), text histograms and a per-start table, and writes
  `figures/exploit_floor_hist.png`.
  How to read it:
  - Every category piling up at 0.52-0.60 with no tail toward 0 is evidence for S3 (a positive floor across seed
    families). It is not a non-existence argument.
  - A start reaching < 0.5 shows the basins are not all equivalent and should be continued.
  - Any max_err < 1e-9 is only a numerical candidate.
  - Compare the "saved" rows with their sources' recorded values to see how far minimax stationarity moves each basin.

- [r5s4, round 5, non-existence, claude-opus-5.5] **Cubic state-polynomial SDP for AME(n,2^m) (each site = m qubits) built and calibrated; it
  excludes AME(7,2) = ((7,1,4))_2 but is FEASIBLE for AME(8,4).** Script `analysis/r5s4_sdp.py` (selftest | gate | minA n m); outputs
  `certify/r5s4_sdp_gate.json`. Total compute ~6 CPU-min (all SDPs < 5 s each). Formulation (twirled over Paulis x Sp(2m,2)^n x S_n x complex
  conjugation; every constraint holds for every pure state): z(u) = x_u^2, y(u,v) = s(u,v) x_u x_v x_{u+v} on commuting triangles;
  (T) bordered Gram of {psi, x_u P_u psi} >= 0; (W) Gram of {P_u psi (x) P_u psi} >= 0; (P3) x_w * (rho^2 = rho); (C3) cubic MacWilliams
  tr[rho^{x3} (x)_i pi_i] invariant under global S3 (rank 42 for (7,2), 176 for (8,4)); pure MacWilliams (+ qubit shadow for m = 1).
  T and W lie in Sym^n(End_G C^{4^m}), End_G = M2 (+) C (+) C (rank-3 per-site scheme W(3,2) for m = 2); blocks = det(B)^j Sym^{n1-2j}(B)
  prod L_i^{n_i} (GL2 Schur-Weyl), sizes <= n+2, 190 blocks / 224 triangle variables for (8,4). **Checks:** block spectra equal explicit
  centralizer spectra for (n,m) = (2,1),(3,1),(2,2); twirled moments of random pure states satisfy every constraint for (3,1),(4,1),(5,1),(2,2)
  (residuals <= 3e-15). **Gate** (objective = min sum_{a<=floor(n/2)} A_a, Shor-Laflamme, A_0 = 1; 0 iff the relaxation admits an AME point;
  Clarabel and SCS agree): AME(4,2) 2.000 (LP already), AME(8,2) 26.000 (LP already), **AME(7,2): LP 0 (1e-7), cubic SDP 0.1575 (both
  solvers; forced A_2 = 0.1575), the first in-project certificate-level separation of (7,2)**; positives AME(5,2), (6,2), (4,4), (5,4), (6,4) all
  0 (|obj| <= 2e-5). The separating ingredients are T + P3 (C3 and W add nothing on these cases). **AME(8,4): LP 0, cubic SDP 0 (Clarabel
  -2.5e-6, SCS 1e-8) with A = (1,0,0,0,0,840,4620,21000,39075)**, i.e. the cubic (Schrijver 3-point / Munne-Nemec-Huber Terwilliger) level does
  not decide (8,4). Numerical only: the (7,2) separation is not converted to an exact dual certificate (calibration of a known theorem).
  Next level (quartic moments x_a x_b x_c x_{a+b+c}, Litjens-Polak-Schrijver quadruple analogue): Sp(4,2) has 29 orbits on per-site triples,
  so 3.0e7 S_8-orbit variables before S4 / twirl reduction (vs 116,280 for 7 qubits); a research-scale SDP, not an in-round job.

- [r5s2, round 5] (family algebraic; claude-opus-5.5; strategies/r5s2.py sha256 168e4e4267, PARENT r4s1, own code (no imports);
  1 BLAS thread.)  **Exact exhaustive enumerator** (exempt from the solved@1st-pt rule: deterministic exact solver, no seeds, no
  random numbers used): per-site groups (Z4 / Z2^2 for d=4), elementary dual codes B enumerated in the Blokhuis-Brouwer geometric
  picture (site subspaces L_i <= F_2^m, every hyperplane contains <= n-k-1 of them), information frame on the first n-k sites
  (frames up to prod GL(r_i) x perms), all other sites over ALL subspaces; then index-1/2 supports D and, for index 4, EVERY
  order-4 character phi of D with C = phi^-1{0,1}; exact K22 + R/Z phase solve (2-adic pivoting mod 2^24).
  **Validation PASS 18/18 twice**: fresh seeds 5200-5201 (runs/*_r5s2_validate) and `--no-seed --seed0 500` (2 seeds), all
  cases < 0.15 s.  Notable: AME(6,4) (types 4|4|22|22|22|22, 320 K22 equations) and AME(4,4) (types 4|4|4|22) are solved by the
  NON-group union support phi^-1{0,1} with mixed Z4/Z2^2 sites, so the family-(c) mechanism is not vacuous at smaller n (LU class
  of these states not checked; may be stabilizer up to LU).  Negatives exact: (4,2) 0.7071, (7,2) 0.8660 (phase system
  inconsistent), (8,2), (8,3) no code -> null.
  **AME(8,4) (runs/20261210-002925_r5s2, 2 seeds x 300 s budget, each finishes EXHAUSTIVELY in 6.2 s, returns null by rule E):**
  the generic 2-torsion/Singleton prune leaves 5 families and every one has ZERO dual codes, so no support ever reaches the character
  or phase stage: (c) M=4 z=2 [frames 1, nodes 103], (c) M=4 z=1 [7 frames, 34,175 nodes], (b) M=2 z=1 [1 frame, 109 nodes],
  (b) M=2 z=0 [4 frames, 38,028 nodes], index-1 M=1 z=0 [1 frame, 217 nodes].  max_err / A_4 not applicable (no state).
  **Saved exact checks** `analysis/r5s2_nogo_abc.py` (95 s, output `analysis/r5s2_nogo_abc.out`, ALL CHECKS PASSED):
  Lemma 1 (exhaustive): max dim of binary [z,a,>=5] = 0,0,0,0,1,1,1,2 for z=1..8.  (a) new short proof: d(S)>=5 makes
  S -> prod_T P_i a bijection for every 4-set T, so |S[2]| = 2^(2z_T + 4(4-z_T)) must be constant in T; it is not for 1<=z<=7
  (table printed) -> no mixed Z4/Z2^2 stabilizer AME(8,4); z=0 is BMS, z=8 is Rains.  (b) (z,a,c) table: only elementary A with
  z<=1, and the enumeration finds no additive (8,2^7,5)_4 (with or without a rank-1 site) -- our own proof of r4s1's Bierbrauer
  citation (now in literature.md).  (c) (z,a,c) table: only elementary B with z in {1,2} (z=8 excluded since B[2] would be a
  binary [8,4,5]); enumeration: none.  Independent cross-checks: z=2 by partial spreads (max 5 pairwise complementary lines in
  PG(3,2), 6 needed); z=1 by shortening/extension (no additive (7,2^6,5)_4; the 80 frame-classes of additive (7,2^5,5)_4 codes all
  have covering radius 3 < 4, so none extends); positive control (additive (8,2^6,5)_4 with z=0, F4-linear [8,3,5]_4 exist): 2000
  codes found, all verified d>=5 by brute force over codewords; brute force over all subspaces vs DFS agree on existence for all
  13 families of n=4, dmin=3.
  **Conclusion:** every index-1 or index-2 OA support of AME(8,4) that is a group code or a union of two cosets of a group code
  in prod G_i (G_i in {Z4, Z2^2}, any mix) is EMPTY already at the code level.  This closes r4s1's family (c) and the whole
  index-2 union-of-two-cosets route.  Not covered: index-2 OAs that are not (unions of cosets of) group codes for a product
  group structure, and index >= 4 supports.  No long-run jobs queued (the search is exhaustive and terminates in seconds).
  Calibration AME(8,5) (runs/20261210-002940_r5s2_calibrate): NOT solved (exhaustive in 0.06 s: no index-1 [8,4,5]_5 support;
  the known AME(8,5) is not an F5 index-1 OA state), as expected for this family.
  Compute: ~22 CPU-min (1 thread), of which ~16 min were two aborted/over-long versions of the check script (an unneeded
  re-normalised z=1 rerun with 10,795 unreduced frames), the rest: final check script 1.6 min, probes 1.7 min, validation +
  (8,4) + calibration 0.3 min.

- [r5s3, round 5] `strategies/r5s3.py` (family `global-stochastic`, PARENT `r4s3`, 24.59 KB <= 25 KB, validated hash `5297778f7d`, 1 worker thread): cyclotomic full-support cubic-phase states `psi(x) = d^(-n/2) exp(2*pi*i f(x)/q)` with `f` a degree <= 3 polynomial in the `n*log2(d)` bits (672 entangling monomials = 697 - 25 single-party local diagonal terms for (8,4), valued in `Z_8` or `Z_16`; `Z_{2d}/Z_{4d}` for non-pow2 `d`). Uses symmetry-reduced discrete PT (`Z_{n-1}_bord`, `Fstab_PSL{n-1}`, `Sub24_PSL7`, `AGL1_n`, `Z_n`, anti-unitary `Z_n_anti`/`D_n_anti`, bit-twisted `Z_n_btw`) with exact cut-orbit reduction, exact `F_p`-rank acceleration on pure prime-subgroup deg-2 states (verified to `< 4.4e-16` in `analysis/r5s3_85_fast.py`), and exact early-abort Metropolis on all cubic/non-Clifford proposals, followed by symmetry-broken full-cubic PT (`log(1+err^2)` then minimax `max_err^2 + 0.30*mean(err^2)`), continuous full-support phase polish (`|psi(x)| = d^(-n/2)`), and full-space annealed smooth-max L-BFGS + matrix-free LM polish.
  * **Validation PASS 18/18 on fresh seeds 500..501 with `--no-seed`** (`runs/20261210-003613_r5s3_validate_noseed`, `solved@1st pt = 0/10`, every positive starts at `max_err >= 1.73`, no fallbacks): (5,2) `2.42e-16 / 6.77e-15` (2.05-2.59 s), (6,2) `8.10e-17 / 8.10e-17` (0.02-0.21 s), (4,3) `2.23e-16 / 1.89e-16` (2.54-2.65 s), (4,4) `1.44e-16 / 7.50e-17` (0.01-0.66 s), (6,4) `7.50e-17 / 7.50e-17` (0.73-11.63 s); negatives (4,2) `0.5774`, (7,2) `0.2810`, (8,2) `0.6639-0.6648`, (8,3) `0.7353-0.7368`.
  * **Cheap test - exact non-hexacode AME(6,4) `Z_8`-cyclotomic phase state** (verified in `analysis/r5s3_analyze.py`, numerical/float64 check to `1.19e-16` entrywise across all 10 cuts): under `Z_5_bord` (`q=8`, 184 PT steps, `analysis/r5s3_log_pt_test.py` & `r5s3_analyze.py`), discrete PT found an explicit full-support `Z_8`-phase AME(6,4) state `f(b) = 4*sum_{i=1}^5 (b_{0,0}b_{i,1} + b_{0,1}b_{i,0} + b_{i,0}b_{i+2,0} + b_{i,0}b_{i+2,1} + b_{i,0}b_{i+3,1}) + 7*sum_{i=1}^5 b_{0,1}b_{i,1} (mod 8)` with `max_err = 1.53e-16`, `max |64 M M^dag - I|_{ij} = 1.19e-16`, and LU-invariant **`inv3R = 10.7500`** (`43/4`) across all 12 sampled party permutations (hexacode = `16.0000` for all 720 permutations; numerical until exact arithmetic certified). Its `7 mod 8` (`exp(-i pi/4)`) term applies five non-Clifford controlled-`T^dag` phases. In `strategies/r5s3.py`, the 200x faster `F_2`-rank branch found hexacode-class `(6,4)` (`inv3R = 16.0`) first on seeds 500-501 and 510-513 (`0.06-11.6 s`).
  * **Target AME(8,4)** (`runs/20261210-005137_r5s3`, validated hash `5297778f7d`, 2 seeds x 300 s, 4 independent restarts of ~148 s each): no HIT. Best `s1`: **`max_err = 0.731497`** (`mean_err = 0.730975`, `min_err = 0.730214`, **`2*sum(err^2) = 37.4027`**, `|psi|_CV = 0.491`); `s0`: **`max_err = 0.732139`** (`mean_err = 0.731836`, `min_err = 0.731455`, **`2*sum(err^2) = 37.4908`**, `|psi|_CV = 0.496`). Per-stage breakdown (4 restarts, 0/4 converged in full_lbfgs, all 4/4 time-limited at `|grad| = 7.9e-3..1.7e-2`):
    - Stage 1a symmetry-reduced discrete PT (`Z7_bord q8`: `0.9057 / 0.9640`, `2*sum(e^2) = 55.2 / 63.5`; `Fstab_PSL7 q8`: `1.0126 / 0.9897`, `A4 = 71.4 / 64.7`; `Sub24_PSL7 q16`: `1.0677 / 1.0720`, `A4 = 72.1 / 71.0`; `AGL1_8 q16`: `1.0338 / 1.0176`, `A4 = 72.2 / 71.1`).
    - Stage 1b full 672-monomial discrete PT: severely time-limited at `114-252` steps (`max_err = 0.9702-1.0699`, `A4 = 57.4-69.5`).
    - Stage 2a continuous full-support phase polish (`|psi| = 2^-8`): descended cleanly to **`0.7785-0.7868`** (`2*sum(e^2) = 42.24-43.21`, `|grad| = 6.5e-5..1.1e-4`), indicating a tight pure-phase floor near `0.78` from dense cubic starts.
    - Stage 2b full-space release: `0.7315-0.7348` (`2*sum(e^2) = 37.40-37.75`), still slowly decreasing at the time limit (`|grad| ~ 1e-2`).
  * **Calibration AME(8,5)** (`runs/20261210-004108_r5s3_calibrate`, validated hash `5297778f7d`, 600 s, 1 seed): NOT solved (`max_err = 0.819817`, `2*sum(err^2) = 45.54`, 4 restarts, time-limited). Root cause: `cprob = 0.25` triggered slow `625 x 625` cubic evals (~1.2 s/step) so full-space PT ran only 18 steps/restart, whereas pure prime-subgroup `F_5`-rank PT (`analysis/r5s3_85_fast.py`) solved AME(8,5) from a random start (`max_err = 2.0`) to `5.78e-14` in `4.6 s` (1,570 steps).
  * **Long-run queue jobs submitted** (validated hash `5297778f7d`, 2 h each, 12 x 600 s restarts covering all 8 symmetry groups + unconverged full-cubic PT and `full_lbfgs`): `20261210-010325-1fc91b` (seed 10), `20261210-010325-9c961e` (seed 11).
  * **Budget (rule B/C)**: 26.3 runner min (1 worker thread: validate 6.0 + (8,4) 10.1 + calibrate 10.2) + ~2.5 min off-runner diagnostics (`analysis/r5s3_diag.py`, `r5s3_pt_test.py`, `r5s3_pt_test2.py`, `r5s3_polish_test.py`, `r5s3_cubic_check.py`, `r5s3_log_pt_test.py`, `r5s3_cubic_84_exp.py`, `r5s3_85_fast.py`, `r5s3_analyze.py`, `r5s3_psl_s8_proof.py`) = ~28.8 CPU-min total.

- [structure, round 5] Scripts analysis/r5_struct.py (out: r5_struct.out; A(T)/cut statistics, first run crashed only in its final
  fingerprint-distance table, fixed afterwards, not rerun) and analysis/r5_struct2.py (out: r5_struct2.out; cut spectra, LU-overlap
  permutation tests, (6,4) invariants). ~6.5 min wall, OMP_NUM_THREADS=4, mostly single-threaded. Shor-Laflamme A_j = sum over all
  j-subsets of A(T), A_0 = 1 (ideal AME(8,4): A_1..4 = 0). All statements numerical.
  **AME(6,4): round-5 hits span >= 4 LU classes, most not hexacode.** Invariant I(R) = 4096 tr[rho_R^{x3} P_sig] over all 15
  4-subsets R (fixed round-1 sig; hexacode = 16 for all R and all relabelings). r5s1 hits (uniform |psi| = 1/64, phases in mu_4,
  not mu_2): I = 16 on 5 R and 1 on 10 R (val s0, noseed s500 and the other noseed seeds), so **not LU-equivalent to the hexacode**
  (Z4-phase / Z4-graph-like class). r5s2 index-2 union-support hits (nnz 128, |psi|*64 = 4*sqrt2, phases in mu_2, identical on all 5
  seeds): I in {10.75 x9, 10.0 x5, 12.25 x1}, **not hexacode**; its I(0123) = 10.75 = 43/4 equals the value r5s3 reported for its Z8
  cubic-phase state (full 15-R profile of that state not checked, so same class is a conjecture). r5s3 noseed s500/s100 = hexacode (16
  everywhere); r5s3 s501: I = 16 x7, 4 x8, **another non-hexacode class**. Together with r4s3's I = 1.018 / 4.853 this strongly suggests
  AME(6,4) has a continuum (or many) LU classes; "(6,4) solved" in validation does not mean "hexacode found".
  **(8,4) endpoints: two distinct floors, with different defect geometry.**
  (i) *Equalised 0.73 plateau* (exploit_r4 s1, s2, s4, s5 = 0.7285-0.7304 and r5s3 s0/s1 = 0.7321/0.7315): all 35 cut errors equal to
  <= 1e-3, A(T) constant over every k-subset (CV <= 0.02 for k = 2,3,4), A_j ~ (1, 0, 0.0025, 0.40, 35.2-35.4, ...), 2*sum e^2 ~ 37.2-37.5,
  and **every cut is nearly rank-deficient: ~23 of the 256 Schmidt values 256*lambda < 0.05 (min ~1e-4), top ~2.5-2.8.** Cut-spectrum
  multisets agree to 0.10-0.22 across these states (vs 0.7-3 to other basins): **r5s3's full-space release fell into the same generic
  plateau as exploit_r4's random/perturbed starts, it is not a new cubic-phase basin.** ex_s1 has an exact LU symmetry under the party
  involution (01)(23)(45)(67) (LU overlap 1.0000, not under (01) 0.25 or the 8-cycle 0.07; r5s3 s1 has none of these: 0.25/0.09/0.06).
  (ii) *Graph-derived 0.59-0.63 basins* (r4s2 s0/s1 0.585/0.590, exploit s6 0.6177, s0 0.6300, s3 0.6429, s7 0.6289): full-rank cuts
  (min 256*lambda 0.07-0.17), A_4 = 25.4-26.5 (vs 35 for the plateau), A_3 = 0.15-0.24. Error is spread over all cuts (cut-error CV
  0.007-0.021; s7 exactly equalised: A2(T) = 5e-4, A3(T) = 3.4e-3, A4(T) = 0.3788 for every T and all 35 cut errors 0.6288) but cut spectra still differ by up
  to 1.34 between cuts and no tested party permutation is an LU symmetry (s7: (01) 0.26, 8-cycle 0.26, (01)(23)(45)(67) 0.12). A residual
  3-body defect is localised on 1-2 triples in s3/s6 ((2,3,5) 0.033; (1,4,5) 0.028), the same mechanism as r4s2 s1.
  (iii) r5s1 endpoints (0.855): selected cut exact (error 0), the rest spread (mean 0.74), cut spectra with 32-fold degeneracies
  (code structure), A_3 ~ 1.0 concentrated on 1-2 triples ((1,6,7) 0.33; (0,1,5) 0.22 + (2,3,7) 0.18), A_2 nonzero on (6,7)/(0,5).
  Ansatz suggestions: (1) **Rank barrier.** Minimax/full-space descents should add a per-cut log-det or sigma_min barrier
  (e.g. -mu * sum_cuts sum log(256*lambda_i + eps)), or reject steps that create near-null Schmidt directions: the 0.73 attractor is
  a rank-deficient equalised plateau, while every better basin keeps all cuts full rank. (2) **Z2^4-equivariant ansatz** psi =
  (V_0 (x) ... (x) V_7) psi o pi for pi = (01)(23)(45)(67) (found exactly in a stationary point), i.e. parametrise psi on
  Sym/Antisym of each pair (10 + 6 dims per pair) to halve the variables, seeded from the graph-derived 0.59-0.63 basins rather than the plateau.
  (structure, round 5)

- [r6s1, round 6] `strategies/r6s1.py` (`aff9255b5a`, parent `r4s2`, also uses `exploit_r4` artifacts): normalized shifted per-cut log-det barrier inside annealed smooth max, relative gradient/temperature and matrix-free LM near a solution. Both validation and target screen randomly generated graphs with the same rank-based initializer and use the same full-space descent; the generic run-artifact loader can supersede the generated perturbed start with a dimension-compatible graph-derived checkpoint, and is disabled by `--no-seed` / `AME_NO_FALLBACK=1`. No permutation symmetry was imposed. `analysis/r6s1_check.py` independently finite-differenced the tangent gradients (discrepancy <= 1.5e-10), checked the LM normal quadratic form and reproduced the engine cut metric.
  * Final validation `20261210-013254_r6s1_validate_noseed` (fresh seeds 600-601, both seeding flags enforced): **18/18 PASS**, solved@1st pt 0/10, first stochastic graph states had max_err 0.413-1.636 and the perturbed descent starts 0.192-0.294; all positives finished at max_err <= 2.03e-10. The first ordinary and development no-seed suites also each passed 18/18 at the earlier hash `bcddd4b9f0`.
  * Target `20261210-013736_r6s1` (seeds 0-1, two 300 s restarts, both time-limited, 0 hits; last reported gradient norms 0.00111/0.0239). Seed 0: parent `20261209-234632_r4s2` 0.5211663 -> **0.5059005532** (first logged at t=246.1 s, 2.93% lower); cut errors [0.3476811, 0.5059006] (spread 0.1582194), mean 0.4825814, **2*sum(err^2)=16.44487** vs parent 15.78807, exact-weight A4=14.43870 and A3=0.40111. Numerical Schmidt rank 256/256 on all 35 cuts, near-null count zero per cut using D*lambda < 0.05, min D*lambda=0.243686. Squared overlap with parent 0.99890: this improves the max metric in the 0.5212 graph-derived basin, below the documented floor, not a new basin, not the equalized 0.73, PSL, or AGL floor. Some cut errors were traded for a smaller maximum rather than achieving a lower total residual.
  * Seed 1: `20261210-005218_exploit_r4` 0.6177278 -> 0.6175926 (first logged at t=296.6 s), a remeasurement of the known graph-derived floor with cut errors [0.5590131, 0.6175926], **2*sum(err^2)=26.32921**, exact-weight A4=25.56570, min D*lambda=0.0084264. All 35 cuts numerically full-rank, but cuts 13/15/25/30/34 (zero-based engine order) retain 2/14/16/30/10 near-null values respectively (all others zero), vs 9/24/16/29/16 at the start. This shows the shifted barrier is soft, not a uniform spectral bound. No separate queue job for this basin. Target descent logs were <=5 s apart; the two initializer-to-start gaps were 6.41/7.38 s while screening checkpoint spectra.
  * Queue: `20261210-014939-986f50` seed 0, 7200 s, to continue the improved full-rank basin with a scaled schedule (six wall-clock slots, no early exit on stationarity); `20261210-014059-12f526` seed 0, (8,5), 600 s, queued calibration not run (found in `queue/paused`). Both snapshots match the PASS hash.
  * Rule B (one BLAS thread): 12.62 CPU-min validation (4.31 initial + 4.16 development no-seed + 4.15 final no-seed), 10.15 on (8,4), 0 in-round calibration, ~1.65 for `analysis/r6s1_check.py` including both derivative/seed checks and run summaries, ~24.42 total of ~30. Next: same-checkpoint, equal-budget paired barrier ablation at matched temperatures; report smallest cut eigenvalues as well as max and total cut error.

- [r6s2, round 6] `strategies/r6s2.py` (family `algebraic`, PARENT `r5s2`, final validated hash `2548765a67`; (8,4) run used the
  previous validated hash, which differs only in best-state selection). Index-d additive supports D = B^perp, B an additive
  (n, d^(n-k-1), >=k+1) code with z = 0 (for (8,4): (8,2^6,5)_4, |D| = 1024, every cut = 64 disjoint full K_{4,4} blocks,
  AME <=> 256 X X^+ = I for all 35x64 blocks). Solve per support: random unimodular phases (block = 4x4 complex Hadamard, F4(a)
  family; quadratic = stabilizer phases are measure zero and excluded by BMS), released moduli L-BFGS, LM with exact block
  Jacobian, then a sum(err^8) stage; best state selected by the engine (normalised) metric.
  * **Exhaustive classification did NOT fit the budget (negative on feasibility, not on existence).** The frame-normalised DFS
    (frame-free codes excluded by the integer MacWilliams check for (8,4)) gives **1,367,820 labelled leaves (2.62M nodes, 31 s)**
    over 715 subspaces of F_2^6. Canonical forms (336 ordered frames x |GL(2,2)|^3 = 216) take 0.8-2.8 s per class and each class
    absorbs only ~500-1,070 leaves, so the reduction needs **~1,300-2,700 classes x ~2 s ~ 45-90 CPU-min** (an aborted 9.5-min
    attempt did not finish). So search() draws supports by random dives through the same DFS tree, deduped by a code invariant
    (weight distributions of B and D + sorted per-4-set weight profile of A_T), on every (n, d) (same code path as validation).
    `classify()` is kept for offline use. Also found: `frame_free_possible` is True for (6,4) (the docstring claim was wrong), so
    the (6,4) frame-normalised family may miss frame-free codes (irrelevant for validation, relevant for any (6,4) class count).
  * Validation `20261210-111146_r6s2_validate_noseed` (`--no-seed --seed0 600`, final hash): **18/18 PASS**, first points are
    random phases (max_err 0.87-0.92 on (6,4)), positives solved in 0.01-0.8 s; negatives (4,2) 0.5774, (7,2) 0.671-0.672,
    (8,3) 0.725-0.727, (8,2) null (no z=0 code, rule E).
  * **(8,4)** `20261210-105948_r6s2` (2 x 300 s, 1 thread, 0 hits; restarts are converged per support, ~6-20 s each, 23 + 25 restarts
    on 24 + 26 distinct supports, i.e. ~50 of the ~1,300-2,700 classes). s1: **max_err 0.619510**, cut errors 0.548-0.6195 in three
    bands (14 / 13 / 8 cuts), mean 0.5699, **2*sum err^2 = 22.79**, all 35 cuts full rank (min 256*lambda = 0.322, zero near-null
    values), nnz 1024. s0: max_err 0.670004, cut errors 0.102-0.670 (very uneven), 2*sum e^2 = 21.96, 317 near-null Schmidt values
    (up to 24 per cut, min 256*lambda 1.2e-4). Rule F: s1 lies inside the 0.52-0.64 range of the graph-derived full-rank basins
    but above r6s1's 0.5059, so it is re-measured territory, not progress; it is a new construction (index-4 additive support), not
    a graph state. Per-support L2 stationary points have 2*sum e^2 = 16.1-22.2 (cf. 37 at the 0.73 plateau) but concentrate the
    error on few cuts (many supports end at an identical 2*sum e^2 = 18.215 / 19.041 / 20.574, i.e. structurally equivalent
    supports); restart-end max_err values logged in the traj (0.53-0.72) are on the unnormalised c and are fixed in the final hash.
    Script: `analysis/r6s2_diag.py`.
  * Queue (validated `2548765a67`): `20261210-111621-5a5090` calibration AME(8,5) 10 min (not run in-round);
    `20261210-111627-af26d4` (seed 10) and `20261210-111631-48569e` (seed 11), 2 h each, for class coverage (new supports per
    restart), not floor re-measurement.
  * Budget (rule B, CPU-min, 1 thread unless noted): aborted full classification 9.5, DFS/canonical-form timing probes 1.7, suite
    classify 0.1, smoke test 2.0, validation 2.6 (failed: dive bug, (6,2)/(4,3)) + 2.7 + 2.2 (final), (8,4) 10.3, diag 0.2,
    report/status 1.0: **~32 total** (over ~30 by the aborted classification).

- [r6s3, round 6, non-existence; extends r5s4; gemini-4-neon] **3-copy Gram positivity (`K30` + conjugate `K21`) added to r5s4's
  cubic state-polynomial SDP via exact Wedderburn/Sym^n block-diagonalization: shrinks the AME(8,4) 3D feasible volume by 80.4%
  (5.1x) but AME(8,4) REMAINS STRICTLY FEASIBLE (verified to 50 decimal digits at an explicit rational point).**
  Script: `analysis/r6s3_sdp3.py` (`selftest` | `gate` | `certify_84` | `ablate 7 1`). Outputs: `certify/r6s3_sdp3_gate.json`
  (96/96 clean records, Clarabel & SCS) and `certify/r6s3_ame84_feasible_cert.json` (exact `Fraction` hull + 50-digit `mpmath` proof).
  No `strategies/r6s3.py` (non-searching direction, steps 2-3 skipped per prompt; no long-run jobs queued).
  * **Algebra & block-diagonalization:** Twirling the 3-copy Gram matrices `K30 = Gram{(P_u (x) P_v (x) P_{u+v}) |psi>^{x3}} >= 0`
    and `K21 = Gram{(P_u (x) P_v (x) P_{u+v}^T) (|psi> (x) |psi> (x) |psi*>)} >= 0` over `Paulis x Sp(2m,2)^n x S_n x conj`
    (lossless by convexity; every sector `u+v+w = c` is unitarily equivalent to `c = 0`) places both in `Sym^n(A_m)` where the
    non-commutative per-site *-algebra `A_m` (dim 5 for m=1, dim 6 for m=2; `E_0..E_4` Hermitian, `E_5` skew-Hermitian) has an
    exact real Wedderburn *-isomorphism `A_1 ~= M_2(R) (+) R`, `A_2 ~= M_2(R) (+) R (+) R` (blocks of size <= n+1, 95 blocks each
    for `n=8, m=2`). Verified (`selftest`, 21.7 s): all 36 structure constants match to `<= 5.4e-12`, `star_err = 0.0`, all irrep
    multiplicities strictly positive (`K30`: 16, 80, 80, 80; `K21`: 16, 80, 144, 16), explicit tensor-product spectra match for
    `(1,1),(2,1),(1,2)`, and random pure-state soundness holds to `<= 1.7e-14` on `(2,1)..(5,1),(2,2)`. Also replaced `r5s4`'s
    random-point SVD `C3` with exact monomial expansion (`exact_C3_matrix` / `exact_rational_hull`) and natural `(z, y)` facial
    reduction.
  * **Gate (96/96 clean `optimal`/`determined`/`linearly_infeasible`, Clarabel and SCS agree):**
    - Negatives excluded: `AME(4,2)` `minA = 2.000000`, `AME(8,2)` `minA = 26.000000`, **`AME(7,2)` `minA = 0.157464`** (both
      solvers across `r5s4`, `+K30`, `+K30+K21`). Bonus exact finding (`certify_84`): in `lam` mode (`A_1..A_3 = 0, y(w<=3) = 0`),
      `AME(7,2)` is **already linearly infeasible in exact `Fraction` arithmetic** (`23 x 23` rational system `MacWilliams + P3 + C3`
      is inconsistent in `Q`, 0 PSD blocks needed); in `minA` ablation (`ablate 7 1`), `K21` alone (without `T, W, P3, C3`) gives
      `0.157464` while `K30` alone gives `0.0`.
    - Positives strictly feasible (`minA ~ 0` and positive `lam` on exact AME hull, Clarabel & SCS agree): `AME(5,2)` (`lam = +0.6667`,
      `nw=0`), `AME(6,2)` (`lam = +0.02469`, `nw=0`), `AME(4,4)` (`lam = +0.5556`, `nw=0`), `AME(5,4)` (`lam = +0.8376`, `nw=2`),
      `AME(6,4)` (`lam = +0.5962`, `nw=2`).
  * **AME(8,4) result — STRICTLY FEASIBLE (not excluded):**
    - Exact `Fraction` RREF (`certify_84`): imposing `A_1..A_4 = 0`, `y(w<=4) = 0`, MacWilliams, `P3`, and all 2,174 exact rational
      `C3` monomial equations reduces the 97 active cubic variables to an **exact 3-dimensional affine hull** (`rank = 94/97`, `nw = 3`,
      free orbits `(2,0,1,1,4,0), (2,1,1,1,3,0), (3,0,0,0,5,0)`, unique `A = (1,0,0,0,0,840,4620,21000,39075)`).
    - `K30` is genuinely non-redundant on `AME(8,4)`: it cuts the 3D feasible volume by **80.4%** (`1.5887e-27 -> 0.3108e-27`,
      `547/20000 -> 107/20000` MC hits) and drops the strict interior margin `lam` by **3.7x** (exact-hull coords: `+1.881676e-2 ->
      +5.080526e-3`; normalized `gate` coords: `+0.055388 -> +0.014955`, 8-digit agreement between Clarabel and SCS). `K21` adds
      zero further shrinkage on `AME(8,4)` (`vol = 0.3108e-27`, identical `lam` and bounding box).
    - **Rigor / 50-digit feasibility proof:** At the explicit rational interior point `t_q = (701/10^12, 267/2*10^11, 919/5*10^11)`,
      ALL 2,174 exact rational equations vanish identically in `Q`, and 50-digit `mpmath` evaluation of all **380 unreduced PSD
      blocks** (`95 T + 95 W + 95 K30 + 95 K21`) verifies `worst_rel_eig >= -4.17e-48` (`T`: `-1.47e-48`, `W`: `-4.17e-48`,
      `K30`: `-3.09e-49`, `K21`: `-1.81e-48`) with `min_active_pos_rel_eig >= +0.08086`. Because feasibility is strictly interior on
      the exact affine hull, no floating-point tolerance issue can flip the verdict: **the entire cubic state-polynomial SDP
      (T, W, K30, K21, P3, C3, MacWilliams) provably cannot rule out AME(8,4).** (Had an infeasibility emerged, turning it into an
      exact certificate would require a rational dual Farkas/SDP witness `(u, Y_b >> 0)` with `sum <Y_b, A_b> + u^T A_e = 0` and
      `u^T b_e < 0` checked in exact arithmetic or interval Cholesky, plus exact algebraic `Sym^n` Wedderburn verification.)
  * **Budget (rule B, 1 thread):** `selftest` 0.73 + `gate` 2.77 + `certify_84` 5.88 + `ablate` 1.00 + dev probes ~5.5 = **~15.9 CPU-min**
    (within ~30 CPU-min cap). No long-run jobs queued.


- [structure, round 6] Scripts analysis/r6_struct.py (out: r6_struct.out; stopped after 5 of 9 (8,4) states at the ~7.5 min wall mark, so the
  evo_seed-* states, pairwise LU overlaps and its part C were not run there) and analysis/r6_struct2.py (out: r6_struct2.out; fingerprint
  automorphism groups + part C). ~9 min wall total (OMP_NUM_THREADS=4, mostly 1 thread), slightly over the 8 min allowance. Shor-Laflamme
  A_j = sum over all j-subsets of A(T), A_0 = 1. All statements numerical, not certified.
  **AME(6,4) round-6 hits: none is hexacode-class.** Invariant I(R) = 4096 tr[rho_R^{x3} P_sig] over all 15 R (fixed round-1 sig; hexacode = 16
  for every R and every relabeling, so any value != 16 rules out LU-equivalence to the hexacode, even after relabeling).
  r6s1 hits (6): full support, |psi|*64 in 0.95-0.96, generic phases, I in {1, 16} (5-10 R at 1), the same Z4-graph-like class family as r5s1.
  r6s2 hits (6): **minimal support (nnz 256, |psi|*64 = 4 exactly) with generic (non-root-of-unity) phases**, I in {1, 4, 16}: profile
  {1:11, 4:1, 16:3} on s600 and {1:9, 4:2, 16:4} on s601 (identical across the 3 validation runs, so deterministic per seed). These are index-1
  OA-support AME(6,4) states with continuous F4(a)-type Hadamard phases, so they are outside the stabilizer/hexacode class.
  Together with r4s3/r5 this confirms that AME(6,4) has many LU classes, including continuous minimal-support families.
  **(8,4) best basin (r6s1 s0, 0.50590, and parent r4s2 s0, 0.52117) has a hidden Z6 = Z3 x Z2 party symmetry at the level of LU invariants.**
  The A(T) fingerprint (all 256 subsets) of r6s1 s0 is invariant to < 1e-6 under a group of order 6 generated by g3 = (0 5 7)(1 2 3) and
  g2 = (0 2)(1 7)(3 5)(4 6), with site orbits {0,1,2,3,5,7} | {4,6}. The parent r4s2 s0 has only the g2 part (order 2). So the r6s1 barrier
  descent gained g3, and the cut errors are exactly constant on the Z6 orbits of the 35 cuts: orbits of size 6,6,6,3,3 sit at 0.5052-0.5059
  (24 cuts within 2% of the max), one 6-orbit at 0.4707, a 3-orbit at 0.3477 ({0,1,3,6},{0,1,4,5},{0,3,4,7}), and two fixed cuts at 0.4429. The
  residual error is therefore spread, not concentrated: top-5 cuts carry 0.156 of sum e^2 (uniform 0.143), corr(cut err, A4(T)+A4(Tc)) = 0.63.
  A_j = (1, 0, 0, 0.401, 14.44, ...). A_2 = 0, and **A_3 sits entirely on the two disjoint triples {0,5,7} and {1,2,3} (0.179 each)**, which are the g3
  orbits, swapped by g2. Sites 4 and 6 carry no 3-body defect. The g3 fingerprint symmetry is **not** a verified LU symmetry: the polar-ascent
  overlap |<psi|U psi o g3>| reached only 0.763 (2 restarts, 100 sweeps; 0.334 with conjugation) and g3^-1 only 0.357. So the state is at best a
  weak deformation of a Z3-LU-symmetric point, or the ascent is stuck. Local basis: max_U IPR gives effective support ~950 (computational 35,207),
  and all cuts are full rank (min 256*lambda 0.244).
  **r6s2 s1 (0.6195, index-4 additive support):** support = a 10-dim F2-subspace of F2^16 (XOR-closed, contains 0), with generic phases and released
  moduli (|psi| CV 0.31). It has the same defect motif: **A_3 = 0.301, of which 0.2999 is on the single triple (0,2,3)**. Cut errors fall in about 7
  bands (0.62 x8, 0.562-0.563 x13, 0.548-0.550 x14). The best fingerprint permutation (dev 0.016) is not an LU symmetry (overlap 0.125). r6s1 s1
  (0.6176) is the equalised graph-basin type: CV 0.017, A4(T) flat, 72 near-null Schmidt values, A_3 spread over all 56 triples.
  **Common mechanism, now seen in r4s2 s1, r5 exploit s3/s6, r6s1 s0 and r6s2 s1:** every sub-0.62 full-rank basin lowers A_4 (14-21, vs 25-26
  in the equalised graph basins and 35 on the plateau) by paying a 3-body defect localised on 1-2 disjoint triples. The best one has the most
  symmetric version of this (two triples exchanged by an involution).
  Ansatz suggestions: (1) **Z3-equivariant search on the 3+3+2 partition.** Parametrise psi with an exact LU symmetry
  psi = (V (x) ... ) psi o g3 for g3 = (0 5 7)(1 2 3) (V_i acting on the 6 cycled sites, sites 4 and 6 fixed, V^3-consistency), optionally also g2,
  and seed it from the Z6-symmetrised r6s1 s0 point (average psi over U-aligned g3 images, then descend). This cuts the variables about 3x and, under the full Z6, leaves
  only the 9 cut orbits listed above to equalise. (2) **Triple-defect pinning.** Use the r6s1 barrier
  descent with an augmented-Lagrangian constraint A3(T) <= epsilon on the two defect triples (or on all 56). If the max error rises back to the
  0.59-0.62 equalised level, the 0.506 basin's progress comes entirely from the triple escape, and that is evidence for a positive floor. If it
  does not, the escape is not essential.
  (structure, round 6)
