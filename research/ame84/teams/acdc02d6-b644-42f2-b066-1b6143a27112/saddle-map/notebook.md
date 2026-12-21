# Session 1 — Symmetry-resolved saddle map (Approach 7)

**Plan.** Use the positive KKT cut weights in a weighted log-sum-exp of squared cut errors (inverse temperature 12). Read only the permitted incumbent, rotate by the published local frame, project to the trivial stabilizer syndrome, and retain its logical amplitudes. Reuse the published analytic Hessian blocks at the nearby radical model; the extra softmax-covariance term affects only the zero syndrome. Diagonalize all blocks, omit the 120 LU zeros and remove radial/phase directions. Follow the lowest 30 non-gauge modes in both signs, interspersed with random two-mode mixtures. The nonlinear search moves freely inside the entire residual symmetry fixed space, not just along a line. Each chart explicitly removes the LU tangents inside it; the other LU generators map into orthogonal syndrome sectors. Record the near-max cuts and chart inertia, then descend on both sides with inverse temperatures through 600,000. Audit new stationary-point fingerprints in full dimension using analytic Hessian-vector products, explicitly deflating all LU tangents, phase and radius. Where possible, follow an additional negative transverse mode into a larger fixed space.

**Reproduction.** Run in `research\ame84`:

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d = 'teams\acdc02d6-b644-42f2-b066-1b6143a27112\saddle-map'
& $py -B "$d\saddles.py" --seconds 60
# Full job (same seed):
& $py -B "$d\saddles.py"
Get-Content "$d\progress.jsonl" | ConvertFrom-Json | Where-Object event -in 'crosscheck','origin','spectrum','index_audit','transverse_branch'
& $py -B -c "from engine.core import Problem; import numpy as np; s=np.load(r'$d\best_state.npy'); print(s.shape,np.linalg.norm(s),Problem(8,4).metrics(s)['max_err'])"
```

Two 60-second foreground dry starts ran; the second includes transverse refinement and is the final submitted job. `progress.jsonl` is append-only; each `start` resets trial and fingerprint-class numbering. Wall times and the number of trials completed depend on BLAS and machine load. The only persisted state used on a new run is the prior **score** for safe checkpoint replacement, not a local warm start.

- **Verified (engine re-score, command above).** The saved incumbent scored 0.46410161513775494. No improvement beyond roundoff. Trial 4's converged smooth stationary point scored 0.51949982279377; its two annealed exits returned to the incumbent fingerprint. Trial 14 reached a point scoring 0.528142730939238, with one exit scoring 0.500000694819307. Neither exit establishes a new unrestricted minimum.
- **Numerical (dry-start `origin`, `spectrum`, `crosscheck`).** Incumbent-to-chart projection leakage was 2.59e-8, and the weighted gradient residual was 4.25e-8. The lowest non-gauge curvature 0.21590339087 occurs in syndromes 1876 and 6372. Direct chart curvature differs from the block prediction by less than 3e-15 on the first ray; the chart quartic matches the squared engine score to 2.8e-16 at a nonzero displacement.
- **Numerical (dry-start `pass`, `index_audit`, `transverse_branch`).** Trial 4 had chart index one and smooth energy 0.2341350543, but a full quotient Krylov subspace already had **two** negative Ritz values (−0.40055, −0.03286). These are a negative-subspace lower bound, not converged eigenvalues. The added syndrome 996 gave a transverse curvature of −0.40096331. Following it reached another restricted index-one point (engine score 0.55754613081) which also had at least two descending directions in the full audit. No full index-one saddle is verified.
- **Conjecture.** Transverse instability is a useful filter on apparently low-dimensional passes. Neither an equal fingerprint (35 labelled cut errors and 56 triple second/third moments) nor two nearly equal endpoint scores proves LU equivalence. The search is not an exhaustive map or an existence test.
