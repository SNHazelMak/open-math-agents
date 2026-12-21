# H11b (b1ff2c77 H11): non-additive unions of 3/4 syndrome cosets of psi*'s [[16,3]] code

## Plan (session 1)
One unattended 42-minute job, `coset_unions.py` (brief H11 in notes/cosci/b1ff2c77/top.json, followed stage by stage):
psi = sum_{s in Sigma} t_s E phi_s with an exact sparse evaluator (only Paulis with syndrome in Sigma^Sigma; logical
blocks computed in closed form from REPS/CLS/PH), analytic gradients, smooth-max L-BFGS (T = 50, 300, 2000) then an
SLSQP epigraph polish. Controls first (abort on failure); Stage 1 syndrome histograms H3 (<= 3-party Paulis) and H4
(cut Paulis), pair ranking by (s3, s2, -s1), dedup by score tuple + (H3,H4) signature, top 300 + 100 random (seed 11);
Stage 2 five starts per Sigma; Stage 3 escalation (best 30 Sigma x 20 starts), affine quartet controls and non-affine
quartets {0,a,b,c} (50 c per pair, best 10 pairs); Stage 4 independent re-scoring (engine.core + eigvalsh) of endpoints
< 0.50. Outputs: progress.jsonl, endpoints.jsonl, rescore.jsonl, run.log, status.json (every ~2 min), best_nonrecord.npy/json,
best_mixed.npy/json, summary.md; best_state.npy + below_incumbent_k.* + HIT.md only for re-scored max error < c - 1e-6
(never overwriting a better state). Deviation/addition: endpoints at c concentrated in a single non-zero coset are
labelled `record-translate` (t_s is a local Pauli, so these are LU images of a record-type code state) and excluded
from "non-record"; best endpoint with all block weights < 0.99 kept as best_mixed.

Job: `python -B teams/2418b361-9d95-4a29-a983-23fbb39ab04b/h11b-coset-unions/coset_unions.py --budget 2520` (job_s1.json).

## Findings
- **verified (re-scored)** Controls pass: record point Sigma={0}, phi_0 = V0 + u* V1 gives max error c to 2.2e-16
  (evaluator) and 3.2e-15 (engine.core on the expanded vector); 12 random phi on Sigma sizes 1-4 agree with engine.core
  to 1.9e-14; expansion is an isometry to 6e-14; gradient/Jacobian finite-difference relative errors ~1e-10.
  Reproduce: `python -B teams/.../h11b-coset-unions/coset_unions.py --smoke --budget 175 --out <team>/h11b-coset-unions/smoke` (see smoke/controls.json).
- **verified (exact count)** No non-zero syndrome of the [[16,3]] code avoids all Paulis on <= 3 parties: min H3 = 10,
  min H4 = 162 (8191 syndromes). 39 syndrome-0 cut Paulis have nonzero expectation on psi* (party-0 sides). Top pair
  (160, 1040) has (s3, s2, s1) = (30, 750, 25). (smoke/stage1.json, smoke/run.log)
- **numerical** Smoke (99 endpoints on 11 Sigma, 3-coset, affine and non-affine 4-coset): every endpoint collapsed onto a
  single syndrome block (max block weight > 0.99 in all 99); 80 are the record value c (45 in the zero block,
  35 Pauli translates), the rest ~0.492168 single-block MK-fingerprint states, re-scored by engine.core to 6e-15.
  No genuine (mixed-weight) union endpoint yet; the large-off-zero-weight starts are repelled to one coset.
- **conjecture** Within syndrome-coset unions of this code, mixing cosets raises the max cut error (the cross-coset
  couplings add positive |<P>|^2 on cut Paulis without cancelling the in-code residuals), so the minima are single-coset
  states; the full 42-minute job tests this on ~300+ Sigma.
