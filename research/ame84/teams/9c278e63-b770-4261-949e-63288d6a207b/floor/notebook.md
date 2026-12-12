## Session 1 — split the eight Möbius–Kantor triple excesses

### Plan

Run one 2,580 s job, interleaving three independent routes from the better engine-scored allowed warm start. The gate routes rotate one MK triple or one pair inside it, choosing the best of six Hermitian directions and both signs by a triple-contrast diagnostic. Sweep the angle and affected block. The constrained route maximizes an MK split reward (half the variance plus a signed centered contrast to give a nonzero derivative at equality) against smooth-max, with a squared hinge on the smooth upper bound to the cap. Only canonically cap-feasible iterates are eligible to leave that stage. Sweep cap/strength and include contrasts both between and within the disjoint MK pairs. Every route drops the split reward, runs three decreasing smooth-max temperatures, and finishes with cut-bundle minimax. Every assigned endpoint logs the non-maximal triples and individual excesses, with support threshold `1e-8`. All state comparisons, including cap checks and checkpointing, use `Problem(8, 4).metrics(state)["max_err"]`. Save every strict checkpoint improvement atomically, but distinguish literal threshold crossings from improvements beyond `2e-12`. The production job appends an outcome here and writes `session1.jsonl`, with partial records immediately available even if stopped.

### Findings before the queued run

- **Verified (exact):** Define the excess of a set of dimension `d_S` as `E(S) = d_S * ||rho_S - I/d_S||_F^2`. For a triple `T` and an enclosing four-set `C = T ∪ {q}`, orthogonal projection under partial trace gives `E(C) - E(T) = 256 * ||rho_C - rho_T ⊗ I_q/4||_F^2`. The cross term vanishes because the remainder has zero partial trace on `q`. Thus at exact incidence saturation, the two excesses have the same first derivative on the normalized state manifold. A cut supports any disjoint pair of triples on its opposite sides; pure-state equality of the complementary four-set purities then implies that their first derivatives coincide if both incidences saturate. Enumerating the listed MK configuration gives 40 triple–cut incidences on 32 cuts and the disjoint matching `123–057`, `034–256`, `145–367`, `016–247`.
- **Verified (exact):** A unitary supported wholly inside an MK triple preserves the triple's spectrum and the five cut spectra whose side contains the triple. This holds for both the pair and triple gates. From an ideal equal-cut seed such a kick cannot lower the global maximum by itself; any record must come from the subsequent unrestricted descent.
- **Verified (re-scored):** `evo/best_state.npy` normalized locally scores `0.46410161513775494`; the optional shared seed was absent. The smoke checkpoint reloaded with shape `(4,)*8`, norm 1 and the same engine score as the last record; no staging file was left. The 8 incumbent excesses were all `0.21539030917347` to the shown precision, spread `4.72e-16`, off-MK maximum `4.64e-17`.
- **Numerical:** Largest incident cut/triple squared-loss discrepancy `1.09e-15`; largest incident tangent-gradient discrepancy `1.52e-7`. Matched disjoint triple gradients differed by at most `3.03e-8`, versus `3.71` maximum across all pairs. Directional finite differences for both plain and cap-active biased objectives matched their analytic gradients (absolute discrepancies below `8e-8`).
- **Numerical (smoke):** First smoke (six routes, `64.7 s`) produced two cap-feasible biased endpoints with MK spreads `0.00207` and `0.00326`, while all 48 off-MK triples stayed at numerical zero (largest below `4.1e-17`). The final smoke (three routes, `63.6 s`) found after re-descent: triple gate `0.4641277669967448`, pair gate `0.4641486159902578` (both still have faint off-MK excess); biased route `0.46410161685566`, with the split shrunk to `2.77e-9` and off-MK maximum `2.64e-17`. Neither smoke improved the incumbent.
- **Conjecture:** The contrast can split the eight excesses without creating new non-maximal triples, but the short unbiased descent almost completely undid this split. Neither that return nor any gate-only invariance proves a floor; the longer, stronger and within-matching routes are deliberately separate tests.

### Reproduction

Run from `research\ame84` in PowerShell (the launcher uses the production line and a 45-minute outer timeout):

```powershell
$d = 'teams\9c278e63-b770-4261-949e-63288d6a207b\floor'
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$env:OPENBLAS_NUM_THREADS = $env:MKL_NUM_THREADS = $env:OMP_NUM_THREADS = '4'
$job = Get-Content "$d\job_s1.json" | ConvertFrom-Json
$a = $job.args
& $py -B (Join-Path $d $job.script) @a # production
& $py -B (Join-Path $d $job.script) @a --smoke --seconds 69 --trial-seconds 20 --max-trials 3 # final smoke
# First smoke used --smoke --seconds 65 --trial-seconds 9 --max-trials 6.
Get-Content "$d\smoke_initial.jsonl","$d\smoke.jsonl","$d\session1.jsonl" -ErrorAction SilentlyContinue |
    Select-String '"event": "(endpoint|record|job_end)"'
& $py -B -c "import sys,numpy as np; from engine.core import Problem; x=np.load(sys.argv[1],allow_pickle=False); print(x.shape,np.linalg.norm(x),Problem(8,4).metrics(x)['max_err'])" "$d\best_state.npy"
# Use "$d\smoke_state.npy" instead immediately after a smoke run.
```

Reproduce the geometry enumeration, gradient contrasts, gate invariance check and finite differences:

```powershell
@'
import sys, itertools, numpy as np
sys.path.insert(0, sys.argv[1])
import split_excess as s
x = s.unit(np.load(r'evo\best_state.npy', allow_pickle=False).ravel())
v, g = s.loss_rows(x, s.MK_SPECS, True)
e, h = s.loss_rows(x, s.CUTS, True)
pairs = s.DISJOINT
inc = [(i,j) for i,(l,r) in enumerate(s.P.cuts) for j,t in enumerate(s.MK)
       if set(t)<=set(l) or set(t)<=set(r)]
print([(s.tag(s.MK[i]), s.tag(s.MK[j])) for i,j in pairs], len(inc), len({i for i,j in inc}))
print(max(abs(e[i]-v[j]) for i,j in inc),max(np.linalg.norm(h[i]-g[j]) for i,j in inc))
print(max(np.linalg.norm(g[i]-g[j]) for i,j in pairs),
      max(np.linalg.norm(g[i]-g[j]) for i,j in itertools.combinations(range(8),2)))
rng = np.random.default_rng(72)
p = s.contrast_profile(rng, 0)
for axes in (s.MK[0], s.MK[0][:2]):
    y = s.kick(x, axes, 0.3, rng, p)
    f = s.fingerprint(y)
    assert abs(f['mk_excess']['123'] - v[0]) < 2e-14
    print(axes, s.score(y), f['mk_spread'], f['off_mk_max'])
direction = s.unit(rng.normal(size=x.size) + 1j*rng.normal(size=x.size))
for bias in (None, (p, 2.0, 0.48, 5000.0)):
    eps = 1e-6
    _, grad = s.objective(y, 0.002, bias)
    fd = (s.objective(y+eps*direction, 0.002, bias)[0]
          - s.objective(y-eps*direction, 0.002, bias)[0])/(2*eps)
    print(grad @ direction.view(np.float64), fd)
print(s.score(x), s.fingerprint(x))
'@ | & $py -B - $d
```

### Queued run outcome

- **Numerical (engine-scored):** 2581.6 s; checkpoint `0.46410161513775494`; strictly below the computed threshold: False; below it by more than `2e-12`: False.
- **Numerical:** `triple_unitary`: 8 completed; best `0.46410161834619007`; 0 resolved improvements; minimax endpoints: 1 changed support, 6 split with unchanged support (both at `1e-08` tolerance).
- **Numerical:** `pair_unitary`: 8 completed; best `0.4641016164632739`; 0 resolved improvements; minimax endpoints: 0 changed support, 6 split with unchanged support (both at `1e-08` tolerance).
- **Numerical:** `biased`: 8 completed; best `0.46410161513820053`; 0 resolved improvements; minimax endpoints: 0 changed support, 3 split with unchanged support (both at `1e-08` tolerance).
- Reproduce with the production command above; inspect `session1.jsonl` (`endpoint`, `record`, `job_end`) and re-score `best_state.npy`.
