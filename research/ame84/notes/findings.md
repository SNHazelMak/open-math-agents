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
