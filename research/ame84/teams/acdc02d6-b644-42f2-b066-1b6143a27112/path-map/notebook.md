# Team path-map (acdc02d6, session 1): landscape mapping by minimum-to-minimum paths

## Plan
- Endpoints: psi* = evo/best_state.npy (2sqrt3-3) and its images under the 48 Mobius-Kantor automorphisms (GL(2,3) on sites)
  and under complex conjugation + each relabelling, LU-aligned to psi* (alternating polar sweeps over U(4)^8 x U(1), multi-start).
  Images with aligned overlap ~1 are counted as lifting (expected D8); one representative per LU class of the rest becomes an endpoint.
  The previous minima (evo/best_state_prev_*.npy) are NOT loaded: the job rules allow only evo/best_state.npy and shared_best.npy.
- Paths: simplified string method (16 images, 60 iterations, equal-arclength reparametrisation on the sphere, phase-fixed neighbours)
  on the log-sum-exp smooth max (beta = 60) of the 35 cut errors, then a climbing image. Barrier = max image max_err - endpoint max_err.
- Descents: minimax descent (L-BFGS on LSE, beta 60 -> 2000) from the 8 images nearest the saddle (plain and perturbed), long descents
  for the best 3; perturbed copies (eps 0.02-0.2) of the lowest-barrier band's saddle and lowest image; then paths between new pool minima.
- Minima deduplicated by an LU+permutation invariant signature (sorted 35 cut errors + sorted 56 triple excesses, 4 decimals).
- Outputs in run1/: log.txt, paths.jsonl (barriers), descents.jsonl, minima.jsonl, align.jsonl, best.jsonl; best_state.npy in team folder.

Job: `python -B teams/acdc02d6-b644-42f2-b066-1b6143a27112/path-map/pathmap.py --minutes 115 --out run1 --images 16 --string-iters 60 --seed 1`
(job_s1.json; run from research/ame84).

## Findings (smoke tests, 2026-12-21)
- [verified, re-scored] psi* max_err 0.4641016151377557 (engine.core Problem(8,4).metrics).
- [numerical] Analytic gradient of the LSE surrogate matches central finite differences (0.1675489338 vs 0.1675489339). dry60/log.txt.
- [numerical] Exactly 48 site permutations preserve the MK triple set (brute force over S8). dry60/log.txt.
- [numerical] Best LU-aligned overlaps |<psi*|U(x8) psi*_sigma>| for non-identity MK permutations (10 starts): 0.659-0.783,
  e.g. sigma=[0,3,2,1,6,7,4,5] gives 0.732051 (= sqrt3 - 1 to 6 digits?), [0,4,2,7,5,1,3,6] 0.783067. Alignment is multimodal
  (3 starts gave 0.566 for the same sigma), so these are lower bounds on the true maximum overlap.
- [numerical] conj(psi*) aligned to psi* (3 starts): overlap 0.732050807568876, i.e. sqrt3 - 1 = 0.7320508075688772 to 1.2e-15.
  Conjecture: conj(psi*) is not LU-equivalent to psi*, and max LU overlap is exactly sqrt3 - 1. dryfull/log.txt.
- [numerical] Crude 6-image string (3 iterations) psi* -> aligned conj(psi*): saddle 0.6247 (barrier ~0.16, upper bound on the
  true barrier); short descents from interior images return to the psi* class (0.4659 after 80 iterations, signature match).
  Reproduce: `python -B teams/acdc02d6-b644-42f2-b066-1b6143a27112/path-map/pathmap.py --minutes 1 --dry --out dryfull`.
