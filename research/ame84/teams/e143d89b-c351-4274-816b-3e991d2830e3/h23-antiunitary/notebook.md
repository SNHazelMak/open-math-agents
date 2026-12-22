# H23, round 3 — free anti-affine ring

From `research\ame84` in PowerShell:

```powershell
$d='teams\e143d89b-c351-4274-816b-3e991d2830e3\h23-antiunitary'
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B "$d\h23.py" --dry
Get-Content "$d\dry_progress.jsonl" | Select-String 'controls|graph|slsqp|release|finish'
& $py -B "$d\h23.py"  # production job only
```

**Verified (exact): novelty and inclusion.** H23 is strictly inside the twisted translation eigenspace of the ring shift times `diag(1,ζ,ζ²,ζ⁴)` on the reference. The parent has 9,364 complex coordinates: four constant words in charge zero plus 2,340 long orbits per charge. H23 further imposes multiplier and reflection-conjugation, leaving 3,132 *real* coordinates before the two norms. It is not a single complex eigenspace (multiplying a fixed nonzero vector by i breaks reflection-conjugation), nor a plain ring-shift eigenstate: all four orthogonal reference branches are occupied with distinct charges. The fixed-site eigenvalue ratios have order seven, invariant under local change of basis and overall generator phase; a fourth-root-only reference twist cannot implement this generator. Unlike PSL or AGL on eight points, this action fixes the reference. Thus the restricted search is distinct, not a new cyclic parent mechanism. The tournament's claim of an exact parent sweep is not established by the aggregate 297-class count; I could not verify that this fixed-site spectrum was included. No historical floor is a lower bound here.

```powershell
Select-String LEARNINGS.md,notes\dead_ends.md,notes\findings.md -Pattern '297|PSL\(2,7\)|AGL\(1,8\)|Z7'
Select-String notes\cosci\0b78dd0f\*.md,notes\cosci\0b78dd0f\hypotheses.json -Pattern 'H23|anti-affine'
```

**Verified (exact):** `basis` builds charge-zero translation/multiplier orbits and charge-one translation orbits. Reflection either pairs orbits (two real coordinates) or fixes one up to phase (one real coordinate after half-phase correction). Constant words are omitted at charge one. `cuts` enumerates affine images of 013 and 016, checks disjointness, sizes 14 and 21, and equality with the full triple set. Reproduce via `--dry`. No H23 pilot or previous H23 directory was present at the named locations.

**Plan / conjecture:** graph coverage obstructs a frozen slice, not necessarily free slices. Project weight-one to weight-three graph characters with reflection averaging; mix finite zero-slice perturbations, rank by cross-reference Gram leakage, and free both slices immediately. Use two representative squared residuals, smooth-max L-BFGS at 4/40/320/1280/5000, then SLSQP epigraph in refreshed active-gradient and recent-step spans. Release top endpoints into all amplitudes with a 0.12 radian incumbent-directed kick (larger angles if time permits), using the two conference digests as leads. Only `evo\best_state.npy` supplies an external state. Production checks elapsed time from before imports, checkpoints at improvements and within 110 s between objective checks, and targets 5,395 s total. Dry mode shortens iteration limits; production does not load dry states.

**Numerical:** initial smoke exposed a character-array indexing issue, corrected before two real 60 s runs (~142 s cumulative). Translation, multiplier, reflection and reference Gram residual maxima respectively 5.23e-18 or less, 0, 3.71e-18 or less and 2.78e-16 or less; gradient directional discrepancy 8.94e-12. Representative max and engine agree to 1e-12 on a dense control. Both SLSQP and release executed. See `dry_progress.jsonl`.

**Verified (engine re-scored):** graph 1.0809104250301216; first completed dry sector/release 0.7731553969209458 / 0.7654193511630549, final dry 0.7743226114573115 / 0.7684926842325813. These short tests are time-dependent, not convergence claims. The initial `summary.json` and `best_state.npy` are the final dry run's copies, superseded by production. Re-score the saved state:

```powershell
& $py -B -c "import numpy as np; from engine.core import Problem; print(Problem(8,4).metrics(np.load(r'$d\best_state.npy'))['max_err'])"
```
