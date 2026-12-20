# H32 — six perfect gates around a 34/35 Clifford seed (team h32-perfect-gates, session 1)

## Plan
Build H32 exactly: 4-wire circuit, layers (01)(23),(02)(13),(03)(12); gate k maps |x,y> -> e^{i theta_k(x,y)} |L_k(x,y)>
with L = 2231,1123,3133,3331,1211,1312 (row-major, acting on column vector (x,y), F4 with 2=w, 3=w^2, + = XOR);
U(4) on the 8 interlayer wires (wires 0-3 after layer 1, then wires 0-3 after layer 2), seeded by F4 Cliffords implementing
0110,3121,2103,2110,2221,1201,3002,1011 on column vector (x,z) (X(a)|y>=|y+a>, Z(b)|y>=(-1)^{tr(by)}|y>).
State = normalised Choi state psi[i0..i3,o0..o3] = U[o,i]/16. Parametrisation W_k = W_k^base expm(iH_k) (16 real each) + 96 phases.
Job (`h32_job.py`, 43 min): verify seed + 2-unitarity; screen 30 deterministic finite rotations (lift of the bad cut);
polar-fit the record (and shared_best if present) as Choi unitary across its two flattest cuts (with input reorderings) and
use the 3 best fits as starts; in-family minimax by LSE(squared cut errors) continuation tau=0.03..0.0004 with L-BFGS
(analytic gradients, checked by finite differences), many starts (screen, seed perturbations, record frame, random);
then release up to 4 distinct best family endpoints into the full 4^8 space (LSE, L-BFGS). Logs `log.txt`,
endpoint fingerprints in `results.json`, best (normalised) in `best_state.npy`, final independent Problem(8,4) rescore in log.

## Findings
- **verified (exact, re-scored with Problem-equivalent cut errors)**: with the conventions above, the Clifford seed has
  exactly 34 flat cuts; the bad cut is {0,2,5,7}|{1,3,4,6} with error sqrt(15)=3.872983 (Schmidt rank 16), matching the
  hypothesis statement `0257|1346`. Transposed conventions (L^T and/or M^T) give only 30, 24 or 26 flat cuts.
  All six gate permutations are 2-unitary (unitary, realigned and partial-transposed 16x16 all unitary) with random phases;
  det(L) = 3,1,1,1,3,1 (nonzero), all eight Clifford matrices have det 1.
  Repro: `cd teams\6c5d9742-3dda-46af-8433-2a59954972cf\h32-perfect-gates; python -B smoke_seed.py`
- **verified (numerical gradient check)**: analytic gradients of the in-family LSE objective, of the polar-fit objective and of
  the ambient objective agree with central differences to ~1e-9. Repro: `python -B smoke_grad.py` (same folder).
- **numerical**: deterministic finite rotations (random direction, |t|=1.2 rad scale) make the bad cut full rank (256) but
  with min singular value*16 only ~1e-3..5e-3; best screened max_err 1.0203. A 24-iteration (unconverged) in-family
  descent from it reached max_err 0.9467 (3 cuts still flat: the protected I/O cut plus two). Far above the record so far.
  Repro: from ame84, `python -B teams\...\h32-perfect-gates\h32_job.py --budget 50 --iters 6 --rel-iters 4 --tag _smoke`.
- Cost: one in-family objective+gradient ~0.35 s (35 cut transposes dominate), so the job gets ~11 family starts.

## Job command
From ame84: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h32-perfect-gates\h32_job.py --budget 2580 --seed 32`
(results to be appended after the job: family floor, counts, endpoint fingerprints from results.json / log.txt).
