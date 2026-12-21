# H14 — paired extended-perfect-code supports

## Session 1 plan

Run the H14 brief as one unattended foreground job. Verify extended Hamming and 350 seeded Vasil'ev extended codes with integer Walsh transforms and XOR autocorrelation. Census all pairings for linear Hamming and the first 30 nonlinear samples, and 50,000 seeded pairings per remaining sample. Separate index-8 OA from just-surjective projections. Screen the retained candidates' graph patterns without treating a full-support failure as a no-go for its subsets. Run four seeded amplitude starts, temperature-annealed L-BFGS and an active-cut epigraph polish; log and atomically checkpoint official best states. Independently re-score endpoints below 0.6 and report any confirmed hit. No external states are loaded; the incumbent model is generated only for the CLS diagnostic.

All commands below are from `research\ame84` (PowerShell):

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$team = 'teams\2418b361-9d95-4a29-a983-23fbb39ab04b\h14-oa-index8'
& $py -B "$team\h14.py" --linear-control
& $py -B "$team\h14.py" --smoke
# Workflow job (job_s1.json):
& $py -B "$team\h14.py"
```

## Findings before handoff

- **Verified (exact):** Of 2,027,025 labelled-coordinate extended-Hamming matchings, 1,867,200 pass the OA and zero-pattern tests, in 18 AGL(4,2) orbits. The remaining 159,825 are non-surjective; none are surjective-only. Reproduce with `--linear-control`; `smoke\linear_control.json` lists orbit sizes. As a cross-check, all edges must stay inside cosets of a given subspace if their differences lie in it; subspace-lattice inversion gives `2,027,025 - 15*105^2 + 2*35*3^4 - 8*15 = 1,867,200` spanning matchings. In every passing linear cut the neighbors of a row are a coset of the column fiber, hence identical or disjoint; both projection fibers have size 8, so components are `K(8,8)`. The graph test passed explicitly on all 18 orbit representatives.
- **Verified (exact):** For a binary strength-seven support of size 2,048, an eight-bit projection has counts `8 ± W(mask)/256` by Fourier inversion; it is surjective if and only if `abs(W(mask)) < 2048`, and uniform if and only if `W(mask) == 0`. Complementary cut masks agree because all support words have even parity. The smoke test explicitly checked both signs of the classifier on selected OA and surjective-only supports by counting all 256 projection labels. Reproduce with `--smoke`; see `smoke\pairing_census.json` and `smoke\zero_patterns.json`.
- **Verified (exact, sampled):** The six explicitly screened smoke supports included two linear and one nonlinear zero-pattern pass. An OA support from the `(rank, kernel) = (12, 7)` random sample failed the shared-neighbor test despite uniform projections; that observation does not exclude its subsets. Reproduce with `--smoke` and inspect `smoke\zero_patterns.json`.
- **Verified (exact):** Incumbent model CLS class 0 is a binary affine dimension-11 coset, but its distance is 2 and its dual distance is 4. Its ten weight-8 dual words are in `smoke\controls.json`. Natural pairing is not OA. This is a diagnostic, not evidence against the H14 ansatz. Reproduce with `--smoke`.
- **Verified (re-scored):** `--smoke` reproduced the full incumbent model's official 0.46410161513775233; restriction to CLS class 0 has official error 2.64575131106459. The random-amplitude evaluator agreed with engine errors to `2.22e-16`, its finite-difference gradient residual was `6.06e-11`, and its fast and general sparse gradients agreed to `3.35e-16`. The AME(4,4) control had zero defect and the independent eigenspectrum control agreed with engine metrics. The saved smoke checkpoint had the stated SHA-256, unit norm, shape `(4,)*8`, and official score on re-read. Both BLAS libraries reported four threads. Reproduce the scoring and evaluator controls with `--smoke`; results are in `smoke\controls.json` and `smoke\progress.jsonl`.
- **Numerical:** The fast evaluator's median time for one value-plus-gradient evaluation on an OA control was 15.6 ms. All four tiny starts exercised all four temperatures and the epigraph step; the best smoke score was 0.916796102968673. This checks execution, not a floor or a claim about convergence. Reproduce with `--smoke` and inspect `smoke\summary.md`.
