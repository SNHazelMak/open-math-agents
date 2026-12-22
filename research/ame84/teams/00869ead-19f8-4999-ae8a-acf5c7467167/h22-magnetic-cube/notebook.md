# H22 magnetic-cube sector — team notebook (session 1)

## Plan
Brief: `notes/cosci/0b78dd0f/top.json` entry H22. One job `h22_job.py` (supervisor -> one child `python -B -X faulthandler`,
relaunched sequentially on abnormal exit; child resumes from `ckpt.json`, exits if supervisor dies, hard deadline 42 min
from supervisor start, 4 BLAS threads). No warm starts are loaded (sector mechanism starts from its own graph seed a=1).
1. Controls (group 32, 2080 word orbits, seed 32 flat + 3x sqrt15, symmetry residual, orbit constancy, FD gradients).
2. Stage A (<=8 min): 1000 character labels (84 wt-2, 336 wt-3, rest wt-4/5 seed 22), orbit projection, dedupe,
   lifted rank on the 3 bad cuts' 240x240 null-space blocks; pair mixtures of the top 50 (theta 0, pi/2, pi; 3pi/2 omitted
   because for real phi it is the complex conjugate of pi/2, identical errors/ranks); 30 best (all 3 cuts lifted) deformed
   a = 1 + t phi, t in {0.25,0.5,1,2}, engine-scored; 12 best distinct starts.
3. Stage B (<=28 min): SOS phase (40 s) then smooth-max L-BFGS-B beta 20/80/320/1280 (maxiter 300), decision rule after 6
   endpoints (all in [0.72,0.745] -> second wave wt 4-6 labels, triple mixtures, t up to 3, optimise best 4), polish best 3 at beta 5000.
4. Stage C (<=7 min): full-space release of the 2 best sector endpoints (beta 320 then 1280), saved separately as released_*.npy.
Outputs: progress.jsonl, screen.jsonl, endpoints/, best_state.npy (overall), best_sector.npy, best_released.npy, summary.json.

Job command (from research\ame84): `python -B teams\00869ead-19f8-4999-ae8a-acf5c7467167\h22-magnetic-cube\h22_job.py --total-min 42`
Dry run (all stages, ~2.6 min, mostly 55 s numpy/scipy import latency on this machine):
`python -B teams\...\h22-magnetic-cube\h22_job.py --total-min 2.6 --dry --out teams\...\h22-magnetic-cube\dry_run`

## Findings (session 1, before the timed job)
- **verified (exact/re-scored, dry_run/ckpt.json controls):** group order 32 with 4 constant digit translations in it, 2080 word
  orbits; seed a=1 has 32 engine-zero cuts and 0167|2345, 0257|1346, 0347|1256 at sqrt(15)=3.872983346207417;
  C L_i C^dagger residual 0.0 on a random sector vector; engine errors constant on translation cut orbits (spread 6.7e-16).
- **verified:** the translation group v -> v XOR t has exactly **14 orbits** on the 35 cuts (sizes 1,4,4,4,4,1,4,4,1,1,4,1,1,1:
  7 fixed cuts + 7 orbits of size 4); the 3 bad cuts are fixed. (The pilot's rep code returned 35; fixed by canonicalising
  each translate to the side containing party 0.) Fast 14-rep evaluator matches engine to 2.7e-15.
- **verified:** analytic sector gradient vs central FD: relative error <= 3.4e-6 (6 coords, smooth-max beta 20 and SOS);
  full-space gradient 1.4e-6.
- **numerical (dry run, 12 labels only):** each weight-2 character label lifts exactly two of the three bad cuts with lifted
  rank 16 and leaves the third at rank 0; pair mixtures lift all three but only to ranks 16-32 out of 240. Finite deformation
  1 + phi of such a pair has engine max 4.28 (worse than the seed); a 20 s in-sector run from it reached 1.81 and a 15 s release 1.54
  (pipeline test only, not a result). 8 of the first 12 labels project to zero on the sector.
- Results of the timed job: see progress.jsonl / summary.json (to be appended by whoever reads them; not yet run).
