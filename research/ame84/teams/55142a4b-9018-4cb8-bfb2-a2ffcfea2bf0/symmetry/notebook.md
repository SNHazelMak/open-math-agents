# Symmetry team (55142a4b…/symmetry) — notebook

## Session 1 plan
Incumbent evo/best_state.npy, max_err 0.4771070263198721. Code reused from the earlier team
(teams/ca83a689…/symmetry: twist.py, opt.py, fit_lu.py copied unchanged). New job script `symfit.py`:
- **A.** Purity fingerprint P(T) = tr rho_T^2 over all 256 subsets (LU-invariant). Score all 40320 party permutations by
  rms |log P(T) - log P(pi T)|. Keep the near-preserving group (score < 1e-5). Pick up to 3 cyclic subgroups per admissible
  cycle type (draft_2 Theorem 1), plus the best single permutation for types outside the group ((7,1), (5,1^3)).
- **B.** Polar-ascent LU-twist fit (x)U_i P_pi: 6 random restarts × 20 sweeps, then 40 refinement sweeps. Gauge to
  D P_pi, round the monodromy phases to grids 6/12/24, and scan the eigenvalue mu. Rank candidates by the excess projection
  weight w - dim/4^8.
- **C.** For the top candidates: project the gauged incumbent onto V(T, mu). Descend there (smooth-max tau 1e-2 down to
  3e-4, then minimax; at most 300 s). Release to the full space (tau 1e-3, 3e-4, then minimax; at most 420 s). Use any
  remaining time for kicks of eps 0.02–0.06 from the best subspace optima. Subspace optima are saved as
  cand_V*.npy. Improvements are re-scored with Problem(8,4).metrics and saved atomically to best_state.npy. The log is
  symfit_log_1.jsonl.

Job (from research/ame84): `python -B teams/55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0/symmetry/symfit.py 2580 1`
(job_s1.json: {"script": "symfit.py", "args": ["2580","1"]}).

## Findings (session 1, before the job)
- **verified (exact re-score, numerical to 1e-6):** The incumbent's LU-invariant purity fingerprint has the following
  structure.
  - Every 1- and 2-party marginal is maximally mixed (scaled purity 4^|T|·tr rho_T^2 = 1 to 4e-8).
  - All 35 four-party cuts have equal purity 256·tr rho^2 = 1.227630 ± 4e-7, so the state equioscillates.
    1.22763 - 1 = 0.4771^2.
  - 48 of the 56 triples are maximally mixed. The other **8 triples** have 64·tr rho^2 = 1.22762, the same excess as a
    4-cut: {123, 034, 145, 016, 256, 247, 057, 367}. This is an (8_3) configuration: each party lies in 3 triples, and
    two triples share at most one party. It is the **Möbius–Kantor configuration**.
  - Counts over the 35 cuts, as (bad triples inside S, inside S^c): 24× (1,0) or (0,1); 16× (1,1); 6× (0,0). So the
    equal cut excess is not just inherited from the triples.

  Reproduce (from the team folder):
  `sys.argv=["x","60","0","A"]; import symfit as s; P=s.purities(s.BEST_PSI)`, then list 3-subsets with P·64 > 1.001.
- **numerical:** Exactly 48 party permutations preserve the fingerprint to rms < 1e-6. The next one is at 0.044. This group is
  the automorphism group of that configuration, of order 48 (presumably GL(2,3)). Its cycle types are:
  - 12× (8), 8× (6,2), 8× (3,3,1,1), 6× (4,4) and 1× (2^4) (= old G2 (0 2)(1 7)(3 5)(4 6), preserved to 1e-11);
  - 12× (2,2,2,1,1), a type that Theorem 1 excludes for plain permutation symmetries, so it can only appear as an
    LU-twisted near-symmetry;
  - none of type (7,1) or (5,1^3).

  Reproduce: `perms, sc = s.perm_scores(P)`, then count `sc < 1e-5` and group by `s.cycle_type`.
- **numerical:** The LU-twist fits are poor and multimodal. Polar fit from random Haar starts gives overlap 0.41–0.55 for
  the (8) element [4,0,6,1,5,7,3,2], 0.21–0.48 for G2 and 0.37–0.47 for the (4,4) element. The best eigenspace
  weights after gauging are 0.30 (dim 2742), 0.64 (dim 10965) and 0.34 (dim 5486). So the fingerprint symmetry is
  **not** close to an LU symmetry of the state: either the twist fits are stuck in local optima, or the symmetry acts
  only on the marginal spectra (e.g. it is antiunitary or not local). Smoke: projecting onto the (8) eigenspace
  (w = 0.28) and descending for 20 s gives 0.677. One-candidate runs need minutes.

  Reproduce: `s.polar_fit(s.BEST_PSI, pi, rng, sweeps=30)`, then `s.gauge` and `s.eig_space(..., grid)`.
- **conjecture:** The Möbius–Kantor triple pattern is a structural signature of the 0.477 basin. An AME candidate
  built from it would need the 8 configuration triples (and the 24 + 16 cuts that contain them) to lose their excess
  together. A GL(2,3)-symmetric ansatz with LU or antiunitary twists may be a better reduced space than any single cyclic
  twist.

## Session 1 outcome (recorded in session 2)
- **verified (re-scored by moderator and by me):** job `symfit.py 2580 1` ran 2559 s, status ok. Start: incumbent
  0.4771070263198715. The (4,4) twist candidate V1_44 (pi=[4,3,6,7,2,1,0,5], diag [1,1,-1,-1] on cycle starts, grid 6,
  mu angle -1/4, dim 8192, weight 0.737) descended in its subspace to **0.46410161513776**. After release, the value
  stayed at 0.4641016151377547 (t=808 s). `verified_s1.npy` = `../shared_best.npy`: max_err 0.4641016151377557, mean_err
  0.4641016151377552, sha256 6880649225bf…. Other candidates: V0_62 0.55291, V2_2222 0.72865, V3_3311 0.72879. Kicks
  gave no gain. Reproduce: `python -c "import numpy as np; from engine.core import Problem; print(Problem(8,4).metrics(np.load('teams/55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0/shared_best.npy')))"`
  from research/ame84.
- **numerical:** 0.46410161513775 equals 2*sqrt(3)-3 = 0.4641016151377546 to about 1e-15, and mean_err equals max_err.

## Session 2 findings (smoke, under 2 min total)
- **verified (exact re-score of the fingerprint, 1e-15):** shared_best (0.4641) has the **same Möbius–Kantor fingerprint**
  as the 0.4771 incumbent, but exact rather than approximate:
  - all 1- and 2-party marginals are maximally mixed;
  - the same 8 triples {123,034,145,016,256,247,057,367} have 64 tr rho^2 = 1.21539;
  - the other 48 triples are maximally mixed;
  - all 70 four-sets have 256 tr rho^2 = 1.21539, and 0.21539 = (2√3−3)^2.

  48 permutations preserve it to rms 5e-16; the next one is at 0.042. Overlap of shared_best with the incumbent:
  0.0013 (the LU frame differs).
  Reproduce: in symmetry/, `import symfit as s` (sys.argv=["x","60","99","A"]), `P=s.purities(psi)`, `s.perm_scores(P)`.
- **numerical:** polar LU-twist fits on shared_best (4 restarts × 25 sweeps, random Haar) plateau at recurring values:
  - 0.7321 (= √3−1?), 0.7081, 0.6001, 0.5746, 0.5086 and 0.3660;
  - best per element: (4,4) [6,5,4,1,0,7,2,3] 0.7321; (6,2) 0.7081; (3,3,1,1) 0.7081; (2^4) 0.6001; (8) 0.528;
  - antiunitary fits (target P_pi conj(psi)): identity 0.6001, (8) 0.7081.

  So random-start polar ascent does not recover the exact (4,4) twist that produced the state. Its subspace contains
  cand_V1_44 with the same value. The fits are strongly multimodal, so more restarts are needed.
- **conjecture:** 0.4641 = 2√3−3 is a structural value of a GL(2,3)-fingerprinted family. The equal value on the
  8 triples and the 70 four-sets suggests a one-parameter-like obstruction. The next twist subspace (a second
  generator) may lower it.

## Session 2 plan / job
`symfit2.py` is symfit.py with these changes:
- it loads only the allowed warm starts (shared_best, evo), so it starts at 0.4641;
- 10 restarts × 25 sweeps per twist fit;
- it runs rounds of A → B → C from the current best, up to 4 candidates per round, with the descent budget set
  automatically;
- kicks run only once less than 900 s remain;
- it logs to symfit2_log_2.jsonl and saves improvements atomically to best_state.npy.

Job (from research/ame84): `python -B teams/55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0/symmetry/symfit2.py 2580 2 ABC 4`

## Session 2 outcome (recorded in session 3)
- **verified (moderator re-score, verified_s2.json):** job `symfit2.py 2580 2 ABC 4` ran 2477 s, status ok, no improvement.
  verified_s2.npy is the carried-forward shared_best: max_err 0.4641016151377557, mean 0.4641016151377552, sha256 6880649225bf….
- **numerical (symfit2_log_2.jsonl):** 3 rounds of fingerprint -> twist fit -> descend from 0.4641. Subspace optima:
  R0V0_8, R0V1_44, R1V0_44 stuck at exactly 0.5; R0V2_3311, R0V3_62, R1V1_3311, R1V2_62, R2V0_44, R2V1_2222, R2V2_62 all
  return 0.46410161513775 (= 2√3−3, via a common intermediate 0.505501 -> 0.498837 -> 0.46439 path); R1V3_62 0.4945 -> 0.4864
  after release; R2V3_3311 0.5781; kick 0.4641016151380. So 2√3−3 is a strong attractor for twisted subspaces seeded
  from shared_best. Per-subspace descent costs only 40–90 s; the phase-B fits (~450 s/round) dominated.

## Session 3 plan / job
New `symfit3.py` (sector scan). Changes vs symfit2: twist fits are made on the **0.4771 evo incumbent** (not the 0.4641
state; fresh polar-fit rng 1000*SEED+round each round, 6 restarts × 25 sweeps); then, instead of descending only in the
best (grid, mu) eigenspace per twist, it enumerates **every** eigenspace (grids 6 and 12, all mu) whose projection
excess w − dim/4^8 ≥ 0.05, sorts them, and descends in up to 40 per round (110 s cap each, early abandonment if
best > ref+0.07 / +0.045 / +0.02 after tau 1e-2 / 3e-3 / 1e-3, ref = 0.4641). Each result is classified as attractor
(|e−(2√3−3)|<1e-7), below, new (<0.4771) or worse; the set of distinct plateau values is logged per round. Release to
the full space only for values below 2√3−3. Improvements re-scored by Problem(8,4).metrics, saved atomically to
best_state.npy. Log: symfit3_log_3.jsonl. Goal: either a sector that beats 2√3−3, or a catalogue of the sector values
(evidence on whether 2√3−3 is the floor of the whole twisted family).

Job (from research/ame84): `python -B teams/55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0/symmetry/symfit3.py 2560 3`
(job_s3.json: {"script": "symfit3.py", "args": ["2560","3"]}).

## Session 3 findings (smoke, ~3 min)
- **verified (re-score, exact to 1e-7):** the evo incumbent's fingerprint again gives the 48-element group (types (8),
  (6,2), (4,4), (3,3,1,1), (2^4), (2^3,1^2)) and the same Möbius–Kantor triples; (7,1) best 0.0444, (5,1^3) best 0.0573.
  Reproduce: `python -B teams/55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0/symmetry/symfit3.py 400 3 SMOKE` -> symfit3_log_3_smoke.jsonl.
- **numerical:** a cheap (2^4) twist fit on the evo incumbent (1 restart × 3 sweeps + 40 refine; overlap 0.743,
  pi=[2,7,0,5,6,3,4,1], grid 6, mu=1, dim 16384, w 0.871) descends in its subspace to 0.46701 in 20 s (not converged).
  Releasing that state to the full space went 0.46701 -> 0.46418 -> 0.4641016242 (minimax still running when stopped),
  i.e. **back onto 2√3−3 again**. This is a third independent route into the same value (after V1_44 in s1 and floor's
  frame/Schmidt moves).
- **conjecture:** 2√3−3 is the minimax value of the whole Möbius–Kantor-fingerprinted family (the common attractor of
  every twisted sector of the 48-group seeded from 0.4771); beating it needs a state whose 8 configuration triples are
  not all excess-equal, i.e. a fingerprint group other than the MK automorphism group.
