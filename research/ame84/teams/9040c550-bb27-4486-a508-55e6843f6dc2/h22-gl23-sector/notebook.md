# H22 notebook: GL(2,3)-invariant sector (team 9040c550, session 1)

Note: the "earlier work" folder `teams/9a05acc1-.../h22-gl23-sector` does not exist (H22 was not run in round 1), so everything here is new.

## Plan
Action: parties = 8 nonzero vectors of F_3^2 (lexicographic), digits 0..3 = lines <(1,0)>,<(0,1)>,<(1,1)>,<(1,2)> of P^1(F_3);
g in GL(2,3) maps word x to g.x with (g.x)_{g v} = [g line(x_v)]. Sectors: a_{g.x} = chi(g) a_x, chi in {trivial, det}.
Job `h22_job.py` (one unattended 42.5-min run): (0) build and verify sectors; (1) project the record (and conjugate) under all 48
MK-compatible party bijections x 24 uniform digit permutations, then LU-align (per-site Procrustes, also from 6 random LU starts)
to maximise sector weight; (2) multistart floor study in both sectors (record projections, Gaussian, flat random phase, graph-phase
starts), L-BFGS on the smooth max of the 3 orbit squared errors with beta 30 -> 3e5 (ends at minimax, 3 errors equal to ~1e-6);
(3) fingerprint the best distinct endpoints (35 cut errors, active cuts, 56 triple excesses, pair excess, generator residual) and release
them to the full 4^8 space (smooth max over all 35 cuts); (4) re-score best with engine.core. Outputs: job_log.txt, summary.json
(floor counts, quantiles, by start kind), sector_endpoints.npz (orbit coefficients), best_state.npy (team best, normalised, (4,)*8,
written via temp + os.replace).

Job command (from research/ame84): `python -B teams/9040c550-bb27-4486-a508-55e6843f6dc2/h22-gl23-sector/h22_job.py --minutes 42.5 --seed 2212 --release 6`

## Findings (smoke tests, < 2 min total)
Reproduce: `python -B h22_job.py --smoke --minutes 1 --release 1` (in this folder; writes smoke_log.txt, smoke_summary.json).

- **verified (exact enumeration):** trivial sector: 1,441 word orbits = 1,441 complex coordinates; det-twisted sector: 1,311 coordinates
  (130 orbits killed by a det = -1 stabiliser element). Both: 3 cut orbits of sizes 24, 3, 8 (reps 0123, 0125, 0234); random sector
  states have generator residual 0 and cut errors constant on each orbit (spread 2e-16). Matches the H22 census.
- **verified (exact):** the GL(2,3) party action on nonzero vectors *is* the automorphism group of the record's Moebius-Kantor
  triple set: |Aut(MK)| = 48 and exactly 48 bijections conjugate one onto the other.
- **verified (analytic gradient vs finite difference):** sector and full-space smooth-max gradients agree with central differences to 7e-10 (sector) and 3e-8 (full) relative.
- **numerical:** the record (`evo/best_state.npy`) carries only *generic* weight in either sector: projection weight 0.019-0.023
  over all 48 bijections x 24 digit permutations (generic value dim/4^8 = 0.022 triv, 0.020 det), and LU alignment raises it only
  to about 0.027. Projected record states have max error about 1.0. So ψ* is essentially orthogonal to this sector (consistent with the
  tournament note "ψ* is not in the sector"); record projections are not privileged starts here.
- **numerical:** short descents in the trivial sector end at minimax with all three orbit errors equal: 0.7265 (Gaussian start,
  1,280 evaluations), 0.798-0.812 (truncated runs from record projections). One 13 s full-space release of a 0.807 endpoint went to
  0.784 with 34 of 35 cuts active and all 56 triples non-maximal (not MK). This is in line with the earlier 0.65-0.73 floors of fully
  symmetric sectors.
- **conjecture (to be tested by the job):** the GL(2,3) sector floor is about 0.72 (far above 2√3 − 3), so the sector excludes nothing
  useful and AME(8,4) states, if they exist, are not GL(2,3)-invariant in this action.
