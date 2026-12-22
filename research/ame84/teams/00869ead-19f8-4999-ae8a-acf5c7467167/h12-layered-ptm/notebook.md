# H12 — layered PTM zeros, session 1

Run from `research\ame84` in PowerShell:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$s='teams\00869ead-19f8-4999-ae8a-acf5c7467167\h12-layered-ptm\search.py'
& $py -B -X faulthandler $s --decide
& $py -B -X faulthandler $s --smoke
& $py -B -X faulthandler $s --dry
# Timed command (workflow only):
& $py -B -X faulthandler $s
```

Plan: reuse the pilot logical bases, cut classes, Hermitian Paulis and encoders. Check sparse PTM traces, directional gradients and Clifford counts. Census 400 sampled codes each at k=3,4 (seed 12); deduplicate by enumerator and sorted cut intersection profiles on all 70 orientations. Screen shuffled unordered code pairs including self-pairs, with 30 relative alignments per pair subject to deadline, against a shared 2,000-circuit bank per k. Break Clifford ties by total count. Run 60-step polar-retracted minimax, then refine 15+5 finalists at beta 5,20,80,320,2000 including transfer and retained screen starts. Check the top three and release by normalized full-space L-BFGS. The five-minute total release limit precludes six 90-second phases, so divide remaining release time fairly, capping each phase at 90 s. Each JSON pi maps new sites to old. Active indices are zero-based engine cuts within 0.0001 of the worst squared error. The signed-permutation PTM and normalized purity objective are search surrogates; reported state scores use engine metrics.

- **Verified (exact; `--decide`):** k=2 is impossible. Of 45,760 nonnegative integer quadruples with A5+A6+A7+A8=63 and A0=1, exactly 83 have integral MacWilliams dual B with B≥A. None has nonnegative shadow. Indeed for binary Pauli vectors the polarization of qubit weight parity is the symplectic form (check one site and add). Thus on isotropic S, weight parity is linear. Its sign is a character induced by symplectic pairing with some ambient vector t by nondegeneracy. The signed character sum over S divided by 64 gives the indicator of the coset t+S-perp. Grouping by weight, the coefficient at i of the sum over j of A_j times (-1)^j times (1+3z)^(8-j)(1-z)^j divided by 64 must therefore count coset words and cannot be negative. This excludes only this layer rank under the minimum-weight condition.
- **Verified (engine re-scored; `--smoke`):** three k=3 Haar checks and one k=4, plus four corresponding Clifford checks, agreed within 1.05e-14 on all 35 cuts; best control 0.966302319214055. Clifford conjugation agreed with circuit label propagation. See `smoke\progress.jsonl`.
- **Numerical (`--smoke`, `--dry`):** maximum directional derivative discrepancy under 1.2e-10. Dry k=3 sparse evaluation 0.181 ms; smoke k=4 about 17 ms under contention. The real dry job with a 60 s deadline spent 57.7 s importing and finished its in-flight control at 63.745 s. The component run also spent 79.7 s importing. The three-minute aggregate test cap prevented exercising later stages; these remain unvalidated. Test arrays were removed, logs retained. Timing depends on load.
- **Operational limit:** `faulthandler` writes to `faults.log`; the foreground supervisor retries Python exceptions and preserves improvements. A native process death requires an external workflow relaunch because job subprocesses are forbidden. Logs append; prior best metadata protects persisted scores without loading prior states. No incumbent warm start used.

### Timed run (reproduce with the timed command above)
- **Numerical:** sampled {3: 400, 4: 400} retained {3: 20, 4: 79} Clifford best-count histogram {1: 720}
- **Verified (engine re-scored):** per-k best {3: 0.706833692821253, 4: 0.6979547382396305} best release 0.6833798716065802 overall 0.6833798716065802 (missing values mean not reached).
- **Numerical:** Finite pilot: best layered error 0.69795473824; below 0.73: True. Layered gap to incumbent +0.233853123102; not an exclusion.
