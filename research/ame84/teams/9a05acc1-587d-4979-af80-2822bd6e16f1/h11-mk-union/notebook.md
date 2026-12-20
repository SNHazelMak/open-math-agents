# H11 team notebook — non-additive union of the record's code with its GL(2,3) Moebius–Kantor images

## Plan (session 1)
Implement brief H11 (notes/cosci/ebd56bba/top.json) as one unattended 45-min job `h11_job.py` (internal deadline 42 min):
build the 96-column span W = span{P_σ E, P_σ conj E : σ ∈ 6 lexicographic left-coset reps of D8 in GL(2,3)},
orthonormalise (QR), then Phase 1 exact seed sweep (pair sums, colour-mixing ψ(0)/ψ(∞) seeds, 3×1024 six-image phased sums,
20 Haar calibration seeds), Phase 2 smooth-max L-BFGS (β = 30→300→3000, ≤150 it/stage, time-budgeted per seed) on top-40 distinct
seeds plus SLSQP epigraph polish on the best 8, optional enlarged W (+ P_gψ(0), P_gψ(∞), 48 g) if phase 2 ends before minute 30,
Phase 3 60-s full-space release from the best 3 non-record W endpoints below 0.55. Save rule: engine.core max_err < c−1e-6 →
best_state.npy (shape (4,)*8, unit norm, temp + os.replace), best_phi.npy, HIT.md. Census: 5 best non-MK states < 0.50.
ψ* is rebuilt from model.py constants (inlined), not loaded; the only state file loaded is evo/best_state.npy (control score).
Job: `python -B teams/9a05acc1-587d-4979-af80-2822bd6e16f1/h11-mk-union/h11_job.py --budget-min 42` from research/ame84.
Outputs: run.log, progress.jsonl, endpoints.jsonl, summary.md (every 5 min), census_<n>.npy, best_state.npy/HIT.md on a hit.

Deviation (numerical cost): value-only evaluation ≈0.09–0.18 s, value+gradient ≈0.2–0.45 s with 4 threads (brief targets ≤0.1 s),
so phase-2 descents are time-capped (~25–35 s/seed) rather than iteration-capped.

## Findings (smoke tests, 2026-12-20; reproduce with
`python -B teams/9a05acc1-587d-4979-af80-2822bd6e16f1/h11-mk-union/h11_job.py --budget-min 2 --smoke` from research/ame84, see run.log)
- verified (re-scored by engine.core): ψ* = coeffs(V0+u*V1)/norm, u* = (√(1+2√3)−1)/2, has max_err 0.464101615137753, spread of 35 cut errors 8.3e-16; evo/best_state.npy scores 0.46410161513775494.
- verified (exact to 1e-12): T = D0 D1 P_π gives Tψ* = −iψ* with residual 0.0 using P_p v = transpose(argsort(p)); |G| = 48, D8 ⊂ G, |D8| = 8.
- verified: lexicographic left-coset reps σD8: id, (0,4,2,7,5,1,3,6), (0,5,2,6,1,4,7,3), (1,0,7,5,4,3,6,2), (1,2,7,4,5,6,3,0), (3,0,5,7,6,1,4,2).
- numerical: W has rank 96; singular values range 1.131 … (min logged in run.log), many exactly 1.0 and 1.0607 = 3/(2√2) (6 copies); ||B†B−I|| = 3.8e-14, ||BB†ψ*−ψ*|| = 2.4e-14.
- verified: in-W evaluator agrees with engine.core cut_errors to 6.7e-15 at 3 points; finite-difference gradient rel. error 7.7e-9; fingerprint of ψ* is exactly the 8 MK triples (is_MK true); ψ(0) flat on 19 cuts, ψ(∞) on 16 cuts; phase-1(a) control returns c to 1e-12.
- numerical: in the 2-min smoke, a colour-mixing seed (ψ(0)−2ψ(∞), identity images) descended in W to 0.46552 with an MK fingerprint and only 3 active cuts, not flagged a record image by overlap (<0.97); SLSQP polish took it to 0.4641016151377695 with all 35 active (i.e. back to c; record).
- numerical: pair-sum seeds (P_σ4, P_σ3 images) gave non-MK endpoints at 0.4645–0.4830 after short descent/SLSQP; all overlap >0.97 with a record image (record-like, unconverged).
- numerical: one blind Haar seed in W reached 0.531 after ~20 s of descent (vs blind full-space floor 0.73–0.78 on the board) — W is a much better-conditioned search space, but no sub-c state seen in smoke.
- conjecture: inside W the record images are strong attractors; the full run will tell whether non-record W endpoints floor at c.
