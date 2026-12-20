# H23 — charge-preserving splits of a perfect tensor

Run from `research\ame84` in PowerShell:

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$job = 'teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py'
& $py -B $job --smoke
# Unattended production job:
& $py -B $job
```

Plan: compare identity and Fourier charge mixers at trace-phase amplitudes zero and pi/3 (record exact seeds, then perturb to leave stationary controls), plus eight independent Haar-block/random-phase starts. Minimize two log-sum-exp losses, then solve the epigraph minimax by three augmented-Lagrangian stages with analytic threshold elimination. Polish the best three restricted endpoints and release each after a small symmetry-breaking perturbation into the full complex sphere. No disk warm starts. Atomic team-best file contains the best engine-scored normalized state seen, not necessarily an incumbent improvement. `progress.jsonl` separates the restricted and released scores, counts, timing caps and triple fingerprints (zero-based sites, relative Frobenius defect above 1e-6).

- **Verified (exact):** Multiplication by 8 on binary-polynomial GF(16) modulo 0x13 fixes zero and partitions the other symbols into three 5-cycles. Each cycle contributes one vector of each charge. The pair-output charges have matching multiplicities 4,3,3,3,3. Independent block unitary maps therefore have 208 real parameters before gauge removal; the 256 seed entries contribute 52 phase orbits. The Cayley chart spans a dense open set of each unitary group relative to its start. The trace seed is invariant since the common multiplier has fifth power one. Reproduce the permutation, intertwining, orbit and numerical gradient checks with the smoke command above.
- **Verified (exact):** Any two seed coordinates specify a unique input, so each two-coarse-site flattening is a permutation matrix with unit phases scaled by 1/16. Local pair unitaries preserve its singular values. Thus all three protected four-site cuts are exactly flat. In particular **24 of the 56 triples must be flat**, since each triple containing a complete pair belongs to such a cut (4 choices of pair, 6 of extra site); only the 32 triples spanning three different pairs can carry defects. Reproduce the six projection-bijection assertions with the smoke command.
- **Verified (re-scored):** The seeded random control has engine maximum 1.00685794597. Largest protected defect was 1.41e-15, maximum all-cut SVD discrepancy 1.78e-15. Reproduce with the smoke command; details in `smoke.jsonl`.
- **Numerical:** The family gradient directional check differed by 6.33e-11. In the short end-to-end smoke run both restricted endpoints had 32 defective triples; the released endpoint had 56. This checks diagnostics, not the family floor. Reproduce with the smoke command; time-sliced endpoints can vary with CPU load.
- **Conjecture:** A restricted best seen repeatedly may identify a family-specific basin, not a lower bound. For a dead-ends entry use the production restricted/polished endpoint counts, their spread, and the separately reported releases; do not infer nonexistence of AME.

Numerical — restricted start 0, engine max_err 0.840933730926; observed family minimum 0.840933730926 over 1 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 1, engine max_err 0.846305973623; observed family minimum 0.840933730926 over 2 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 2, engine max_err 0.810521048693; observed family minimum 0.810521048693 over 3 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 3, engine max_err 0.811335821206; observed family minimum 0.810521048693 over 4 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 4, engine max_err 0.872101045838; observed family minimum 0.810521048693 over 5 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 5, engine max_err 0.911439908046; observed family minimum 0.810521048693 over 6 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 6, engine max_err 0.896548083832; observed family minimum 0.810521048693 over 7 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 7, engine max_err 0.838912561611; observed family minimum 0.810521048693 over 8 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 8, engine max_err 0.831767077603; observed family minimum 0.810521048693 over 9 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 9, engine max_err 0.917542097113; observed family minimum 0.810521048693 over 10 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 10, engine max_err 0.841953871873; observed family minimum 0.810521048693 over 11 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — restricted start 11, engine max_err 0.844442300764; observed family minimum 0.810521048693 over 12 starts. Fingerprints in progress.jsonl; this is not a lower bound. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — polished restricted start 2: 0.810521048693, of 12 screened starts. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — unrestricted release of start 2: 0.536931204702. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — polished restricted start 3: 0.811335821206, of 12 screened starts. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — unrestricted release of start 3: 0.591483854358. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — polished restricted start 8: 0.831767077603, of 12 screened starts. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.

Numerical — unrestricted release of start 8: 0.728224681901. Reproduce: `python -B teams\6c5d9742-3dda-46af-8433-2a59954972cf\h23-perfect-tensor-split\h23.py`.
