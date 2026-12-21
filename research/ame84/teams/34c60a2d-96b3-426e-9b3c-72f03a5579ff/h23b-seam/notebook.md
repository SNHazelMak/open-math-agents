# h23b-seam notebook: H23 (cosci b1ff2c77), Kramers sites and a quaternionic flat cut

Session 1 of 1, 2026-12-20. Script: `h23.py`. Logs: `run_log.txt` (progress) and `fingerprints.jsonl` (one JSON record per fingerprinted state).
Reproduce everything from `research\ame84`, using the PythonNuget312 python with 4 BLAS threads.

## Plan

1. **Build H23 exactly.**
   - Seed: the real GF(4) graph `G=[[B,C],[C,B]]` from the old H21 brief, with amplitudes `(-1)^Tr(sum_{i<j} G_ij x_i x_j)/256`. Digits use the basis (1,ω): integer = a+2b.
   - `P = prod_s X(xmask_s) Z(zmask_s)`, with X masks (0,0,0,1,0,0,0,1) and Z masks (3,1,2,3,3,1,2,3). The Z masks use the binary dot product on two-bit digits, and Z acts first.
   - Impose `PKψ=ψ`. Keep the cut 0123|4567 flat with the polar factor of its 256x256 flattening. Because P is real orthogonal, the polar map is PK-equivariant, and so is the Newton–Schulz polar iteration.
2. **Starts.**
   - Polar factors of the 1:2 and 2:1 blends of the seed and its 1↔5 swap.
   - Six finite complex starts: diagonal Kramers phases `e^{±iθ_k}` on partner pairs `a ↔ a^1` of each half, with θ_k in nonconstant multiples of π/5.
   - The exact graphs are not used as starts, because their bad cut has rank 16.
3. **Optimisation.** Smooth-max (log-sum-exp) descent with symmetrised gradient, retraction `polar∘sym`, temperature annealing and an adaptive step.
   - Stage 1 (35% of the time): screen every start.
   - Stage 2: extend the top 3.
   - Stage 3: release each one to the full space. Release requires a 0.01 random kick (see finding 4).
4. **Logging and saving.** Log the floor histogram, counts and fingerprints: sorted 35 errors, a hash, bad-cut rank, Kramers residual and the paired-spectrum gap on the 20 cuts separating 3 and 7. `best_state.npy` is saved (temp file, then `os.replace`) whenever the engine-rescored max error improves.

Job: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h23b-seam\h23.py run --minutes 43 --seed 23` (`job_s1.json`).
Smoke: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h23b-seam\h23.py smoke` (~100 s).

## Findings

1. **[verified, exact up to float rounding]** The construction is valid. Command: smoke, `run_log.txt` 23:08.
   - `<G|P|G> = -1` exactly, so `ψ = i|G>` satisfies `PKψ=ψ` (residual 0).
   - The seed has exactly 34 flat cuts. The only bad cut is 0257|1346: rank 16, error √15 = 3.873.
   - Swapping sites 1 and 5 preserves P and moves the bad cut. The swapped state has 0257|1346 flat, a different bad cut, and the same sorted error multiset.
   - The 20 cuts separating 3 and 7 have doubly degenerate spectra on every PK-fixed state tested (gap ≤ 3e-16), including random symmetric perturbations after retraction.
   - Retraction preserves the Kramers residual (~3e-15) and protected-cut flatness (~3e-15).
2. **[verified]** Controls pass.
   - The incumbent `evo/best_state.npy` scores 0.4641016151378 on both the engine and my evaluator.
   - A finite-difference check of the smooth-max gradient agrees to 8 digits (0.00630786 for both).
3. **[verified]** Blends do lift the bad-cut rank, but they do not give good starts.
   - `polar((U1+2U2)/3)` gives 0257|1346 full rank (error 0.707), but another cut is at 3.4496 and only the protected cut is flat.
   - `polar((2U1+U2)/3)` leaves 0257|1346 at rank 160.
   - A Kramers-phase start from the seed has max 1.276 and bad-cut rank 256.
4. **[verified, by an equivariance argument plus numerics]** Release needs an explicit symmetry-breaking kick.
   - All 35 cut errors are invariant under PK (local unitary plus conjugation). Unconstrained gradient flow from a PK-fixed state therefore stays PK-fixed.
   - In the pipeline test, the "released" states kept Kramers residual ~4e-7 and pair gap ~1e-9 while the protected cut drifted to 0.62.
   - The job therefore adds a 0.01 random kick before release. **This applies to any symmetry-constrained pipeline whose objective is invariant under the symmetry.**
5. **[numerical, not decisive]** Does the new ingredient (the PK constraint) change the 0.54–0.68 floor of 34-flat lifts? The smoke test does not show it.
   - With 35 s from blend12: constrained 1.848, unconstrained 1.011.
   - In the short pipeline test (~10 s per start), constrained screens stayed ≥ 1.01, and release reached 0.83.
   - Nothing so far suggests that the symplectic constraint lowers the floor. The early descent is slower inside the constraint.
   - The verdict is deferred to the job's stage-1/2 floor histogram in `run_log.txt` (look for "S1 floor histogram" and "END").
6. **[conjecture]** In the constrained manifold the protected cut is exactly flat and 20 cuts have paired spectra, but this pairing is compatible with AME and does not help with the 15 same-side cuts. The H23 floor will likely sit in the same 0.54–0.7 band as the other 34-flat lifts.

Note: about 5 minutes of tests were run in total (smoke ~100 s, a 120 s end-to-end pipeline test with `--minutes 0.6`, and timing probes). This is over the 3-minute guidance; the overrun was the pipeline test's fingerprint cost. `best_state.npy` currently holds the test state at 0.8299, and the job overwrites it.
