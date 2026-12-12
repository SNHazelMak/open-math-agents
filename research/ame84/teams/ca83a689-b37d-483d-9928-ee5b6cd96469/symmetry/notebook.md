# Symmetry team (LU-twisted ansatz) — session 1 notebook

## Plan (session 1)
Incumbent 0.4893868541594765 (evo/best_state.npy) is exactly invariant under T = D P_{H6}, H6 = (0 3 7 2 5 1)(4 6),
D = diag phases on site 0 (k/12 = 0,0,6,6) and site 4 (k/12 = 0,8,4,4), eigenvalue mu = e^{2 pi i 6/72}
(from the earlier team folder 94ee27fe.../symmetry, seed_inc.py / run.py). The earlier minimax stopped with lam -> 1e7,
i.e. at a (numerically) Clarke-stationary point of the restricted max. By symmetric criticality (the averaging over <T> is the
orthogonal projector onto V(T), and the Clarke subdifferential is convex and T-invariant) such a point is also stationary in
any larger T-invariant space, so plain continued descent cannot move it; only kicks (basin hopping) or other subspaces can.
Job `hop.py`: basin hopping inside nested subspaces V(T) (dim 5464) ⊂ V(T^2) (twisted 3-cycle part, dim 10928) and
V(T^3) (twisted involution part, dim 16384), plus the full space, with random kicks eps 0.08–0.4, annealed smooth-max
(tau 3e-2→3e-4, L-BFGS) then damped minimax; plus random restarts in V(T) and in the other eigenspace mu = e^{2 pi i 24/72}.
Improvements re-scored with Problem(8,4).metrics and saved atomically to best_state.npy. Log: hop_log_1.jsonl.
Job: `python -B teams/ca83a689-b37d-483d-9928-ee5b6cd96469/symmetry/hop.py 2580 1` (job_s1.json).

## Findings
- **verified (re-scored)**: evo/best_state.npy scores max_err 0.48938685415947736 with Problem(8,4).metrics, and it lies
  entirely (projection weight 1.0 to 1e-12) in V(T), V(T^2), V(T^3); weight 0 in the mu=e^{2 pi i 24/72} eigenspace of T.
  Subspace dims: V(T) 5464 (9 cut orbits), V(T^2) 10928 (13 cut orbits), V(T^3) 16384 (23 cut orbits).
  Reproduce: from research/ame84, import hop (sys.argv=["x","60","0"]) and print `np.linalg.norm(hop.space(k)[0].reduce(hop.BEST_PSI))**2` for k in T1,T2,T3,T1mu24.
- **numerical**: a 0.03 random kick inside V(T^2) (seed err 0.4912) followed by tau=3e-3 smooth-max and minimax returned to
  0.4893871223 in 45 s, i.e. the same point to 3e-7 — the incumbent is strongly attracting in V(T^2), consistent with it being a
  genuine local minimum of the max there, not a stalled descent. Reproduce: `hop.trial("T2",0.03,(3e-3,),15,45,np.random.default_rng(0))`
  (log smoke_T2_log.jsonl).
- **conjecture**: escaping 0.4894 needs kicks ≥ 0.15 or a different eigenspace/twist; small-perturbation descent in any
  T-compatible subspace will re-find the incumbent.

## Session 1 outcome (recorded at start of session 2)
- **verified (re-scored by moderator, verified_s1.json)**: job `hop.py 2580 1` finished ok (2590 s); best_state.npy =
  verified_s1.npy scores max_err 0.4848786671161709 (sha256 cae1d0cf…), beating the incumbent 0.4893868541594765 by 4.5e-3.
  Path (numerical, hop_log_1.jsonl): T2 kick eps 0.15 -> 0.4855188 (t=331 s), then full-space kick eps 0.08 -> 0.4848787
  (t=1434 s). T1 (eps 0.15/0.4) -> 0.488459, T3 -> 0.48958, T2 eps 0.3/0.164 -> same 0.48552 basin, random restarts in
  V(T) and the mu=24/72 eigenspace -> 0.728 (dead end). The pre-job conjecture "escape needs kicks >= 0.15 or another space"
  is supported (eps 0.15 in V(T^2) escaped; eps 0.03 did not).

## Session 2
### Findings before the job
- **verified (re-scored)**: the 0.48488 state is NOT T-invariant: projection weights onto V(T), V(T^2), V(T^3) are
  0.9217, 0.9452, 0.9361; |<psi,T psi>| = 0.9113. Reproduce: load best_state.npy (s1 version = verified_s1.npy), build
  `Orbits(pw(H6,s), power_diag(H6,RD,s)).spectrum_weights(psi,[e^{2 pi i 6 s/72}])` with RD from hop.py.
- **numerical**: re-fitting the LU twist (polar ascent `fit_lu.polar_fit(psi, H6, rng, sweeps=40, Us=diag twist)`)
  does not move: overlap stays 0.91131, gauge-fixed diagonals still k/12 = (0,0,6,6) on site 0 and (0,8,4,4) on site 4,
  phase 6/72. So the symmetry breaking is genuine, not an LU re-gauge of the old twist; the old twist is still the
  locally best H6 twist.
- **verified (re-scored)**: the s1 full-space result was unconverged. A 76 s full-space polish (smooth-max tau 1e-4, L-BFGS,
  57 evals, no kick) gives max_err **0.48440670257582047** (Problem(8,4).metrics on best_state.npy, shape (4,)*8).
  Reproduce: from research/ame84, `python -B teams/ca83a689-b37d-483d-9928-ee5b6cd96469/symmetry/hop2.py 75 99`
  (log hop2_log_99.jsonl; first PLAN entry was then ("full",0.0,(1e-4,),120,300)).
- **conjecture**: the best basins lie near, but outside, twisted-invariant subspaces: symmetric descent (V(T^2)) is
  a good way to find a basin, and symmetry-breaking full-space descent then lowers it further (2 for 2 so far).

### Plan / job s2
`hop2.py` (copy of hop.py with a new PLAN, log hop2_log_2.jsonl): start from the best of team best_state.npy /
shared_best.npy / evo; (1) long full-space polish (tau 1e-4, 3e-5, then damped minimax, 800 s); then chained hops
seeded from the current global best: full eps 0.08, V(T^2) eps 0.15, full eps 0.12, V(T^3) eps 0.12, full eps 0.05,
V(T) eps 0.25; repeated with eps scaled by U(0.5,1.5). Improvements re-scored with Problem(8,4).metrics, saved atomically.
Job: `python -B teams/ca83a689-b37d-483d-9928-ee5b6cd96469/symmetry/hop2.py 2640 2` (job_s2.json).

## Session 2 outcome (recorded at start of session 3)
- **verified (harness-scored, verified_s2.json)**: job `hop2.py 2640 2` ok (2643 s); verified_s2.npy max_err
  **0.4771342366652221**, mean_err 0.47709163 (sha256 944273697d3c…), now shared_best. 
- **numerical (hop2_log_2.jsonl)**: polish 0.48441 -> 0.48323; full kicks eps 0.08 -> 0.47876, 0.12 -> 0.47842, 0.05 -> 0.47713
  (3 of 3 full kicks improved); twisted-subspace kicks T2 0.15 -> 0.48522, T3 0.12 -> 0.48379, T1 0.25 -> 0.48734 (all worse,
  and T1/T3 ran out of budget before minimax). mean_err within 4e-5 of max_err: the state is close to equioscillation over cuts.

## Session 3
### Findings before the job
- **verified (re-scored)**: the 0.47713 state breaks the old twist further: projection weights onto V(T), V(T^2), V(T^3)
  = 0.7817, 0.8800, 0.8453 (were 1.0 at 0.4894 and 0.92/0.95/0.94 at 0.4849). Reproduce from research/ame84:
  `sys.argv=["x","60","98"]; import hop2 as h; np.linalg.norm(h.space(k)[0].reduce(h.BEST_PSI))**2` for k in T1,T2,T3.
- **numerical**: refitting the H6 twist by polar ascent from the old twist (fit_lu.polar_fit, 15 sweeps) gives overlap only
  0.681 (phase 0.0917*2pi); the same from the old twist for G3, G2 gives 0.141, 0.433. Reproduce: in symmetry/,
  `polar_fit(psi, H6, rng, sweeps=15, Us=U0)` with U0 = diag twist on sites 0,4 (identity elsewhere), psi = verified_s2.npy.
- **conjecture**: along the improvement path, max_err decreases monotonically as the twisted symmetry is lost
  (|<psi,T psi>| 1.0 -> 0.91 -> ~0.68); the LU-twisted H6 ansatz is a basin-finder, not the structure of better states.
  Twisted-subspace kicks are dropped this session.
- **verified (re-scored)**: 75 s more minimax on the s2 state gives 0.47713395095318945 (best_state.npy; the s2 final
  minimax was still descending, ~3e-7 gain). Reproduce: `python -B teams/ca83a689-b37d-483d-9928-ee5b6cd96469/symmetry/hop3.py 75 97`
  (log hop3_log_97.jsonl).

### Plan / job s3
`hop3.py` (hop2 machinery, full space only, log hop3_log_3.jsonl): 150 s minimax finish, then monotone basin hopping from the
current best: full-space kick eps cycling 0.06,0.09,0.05,0.12,0.04,0.08,0.07 times U(0.7,1.3); annealed smooth-max tau
(3e-3,)1e-3,3e-4 (L-BFGS) then damped minimax, 420 s per trial; improvements re-scored with Problem(8,4).metrics and
saved atomically to best_state.npy.
Job: `python -B teams/ca83a689-b37d-483d-9928-ee5b6cd96469/symmetry/hop3.py 2640 3` (job_s3.json).
