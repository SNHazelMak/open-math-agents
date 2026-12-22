## Session 1 — structured multi-cut polar

Plan: apply the seed-selection trick of Rather et al., arXiv:2104.05122, supplement III, Fig. S4 (literature_tricks search 1). Interleave incumbent, Z4 conference/Octacode, F4 extended binary Hamming over F4, mixtures and conjugates. Traverse all 48 MK permutations of each incumbent branch before adding noise there. Vary constant/quartic phases and output swaps; add unitary perturbations. Alternate lexical and grouped partial-transpose/reshuffle/base cut orders; use t = 1, .15, .035, .5. After 6 sweeps (24 on later rounds), polish the best post-sweep point in its real span with predecessor, seed and last iterate by epigraph SLSQP on exact restricted quartics. This is not full-space SLSQP. Save each new engine record atomically. Exclude `best_state_prev_*` because not allowed; shared_best absent at preparation.

From `research\ame84` in PowerShell:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d='teams\71d9b8ae-1d21-4575-bcac-069c9cfc493a\polar-seeds'
& $py -B "$d\polar.py" --seconds 60
& $py -B "$d\polar.py" --seconds 7190
Get-Content "$d\progress.log"
Get-Content "$d\summary.json"
```

- Verified (exact enumeration, `codes`, `mk` in either command): both additive 256-word codes have minimum distance 4 and 28 of 35 representative 4-column projections bijective; 48 permutations preserve the eight supplied triples. On the hexacode the amplitude-only control is exact in arithmetic: each flattening is monomial so one polar step equalizes all magnitudes.
- Numerical (commands above): S4 permutation with seed 99, right multiplication by exp(.001i H), H the real symmetric part of standard normal entries, cut indices 2,1,0, gave 0.47143672882 to 4.35e-11 in 200 sweeps. This was a selected positive control, not a random success-rate estimate. The perturbed hexacode went from .00079249 to 7.79e-8 after 80 sweeps and stalled there even at 250. Added the separate on-support control after these tests.
- Verified (engine re-score, 60-second dry run, originally four BLAS threads and 80-sweep hexacode cap): incumbent .46410161513775494; one completed undamped identity MK trial, first sweep 1.11818, last .99469, best sweep .99035, restricted polish .75103. No completed other classes in that dry run. Time check between sweeps allowed final sweep and SQP to finish at 74 s. A subsequent 10-second run used one BLAS thread and reproduced first sweep to 1e-6 in ~2.5 s rather than ~10 s; production therefore uses one. Distribution in summary.json is by completed trial, columns last/best post-sweep/polished and rows min/median/max plus raw triples. Inspect progress.log for incomplete runs. No evidence here against existence.
