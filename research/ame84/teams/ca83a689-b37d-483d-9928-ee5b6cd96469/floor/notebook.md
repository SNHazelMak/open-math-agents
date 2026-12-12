# Floor team — session 1

## Plan

- Controlled eight-cell test from the new incumbent: plain minimax, shifted log-det, pin both defect triples, and three matched-seed two-party escape kicks, each in full space and in the recovered twisted eigenspace. Each cell gets 305 seconds of optimizer time. Plain and barrier share temperature/stage timing and finish with the same nonsmooth proximal minimax method. The escape arm splits its budget equally between three kick strengths; local one-party kicks would leave the cut scores invariant.
- The twist is fitted from the incumbent alone. Fit the product unitaries for the order-six party permutation by polar sweeps and round the cycle holonomy in local spectral bases to a compatible finite order. The observed closure has operator order 12 with order-six party permutation; the extra local involution may restrict this test beyond a literal order-six operator. Cut-orbit multiplicities are included in the smooth objective. Full-space cut scoring is used even for the twisted arm.
- Pinning uses an augmented Lagrangian on both traceless three-party correlation tensors, followed by damped Newton restoration with a matrix-free pin Jacobian. A score counts as **pinned** only if both sector weights are at most `1e-10`; infeasible states can still qualify for the global, unconstrained checkpoint. Inspect `cell_end`, `pin_restore`, `bundle_end`, and `diagnostic` in `session1.jsonl`. Interpret matched endpoint comparisons with the logged overlaps, active-gradient norms, and termination reasons; no convergence or global bound follows from a timeout.

Commands below are PowerShell from `research\ame84`:

```powershell
$p = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d = 'teams\ca83a689-b37d-483d-9928-ee5b6cd96469\floor'
$s = Join-Path $d 'floor_test.py'
& $p -B $s --seconds 305 --fit-seconds 75 --tag session1
```

## Findings

- **Verified (re-scored):** `evo\best_state.npy` SHA-256 `f6ab83b9ad28c70e77d09b2d5f012238fcd1c5f984b086093f5164257e0d2173` scored `0.48938685415947714` on this host. One normalized step of length `1e-4` along the 29-cut active-set descent scored `0.48938674081649813`, a `1.13e-7` reduction. This directly beats the quoted incumbent; it does not resolve whether a nearby plateau remains. Reproduce without saving: `& $p -B $s --witness --tag verify_witness`.
- **Verified (re-scored):** The eight-second full/plain smoke run atomically wrote a normalized `(4,)*8` checkpoint scoring `0.48938668227833665` when independently reloaded and passed to `Problem(8,4).metrics`. This is a `1.72e-7` decrease. The timing-dependent smoke checkpoint was removed after verification; the deterministic witness is evaluated and saved again by the queued job. Reproduce: `& $p -B $s --space full --arm plain --seconds 8 --tag smoke_save`; then run the verifier below.
- **Numerical:** Both target weights initially equal `0.20581868404625`. The recovered twist had nine cut orbits, a seed projection distance `1.25e-10` in its LU gauge, and invariance residual `2.37e-16`, while re-scoring `0.489386854159478`. All eight cells reached their logging endpoints in the 3-second-per-cell smoke. The short pin run did not reach feasibility, so it gives no test of the pin hypothesis. Reproduce: `& $p -B $s --smoke --seconds 3 --fit-seconds 6 --tag smoke_job`. `--check --fit-seconds 6 --tag verify_impl` additionally checks directional derivatives, the cut objective against the engine, and the independent inclusion-exclusion identity for the sector weights.
- **Conjecture:** The localized third-order defects may be important to this basin; a materially worse *feasible* pinned result under similar convergence would support that mechanism but would not establish necessity. Re-evaluate against the eight-cell job, not the smoke trial.

```powershell
$env:OPENBLAS_NUM_THREADS = '3'
& $p -B -c "import numpy as np,sys; from engine.core import Problem; x=np.load(sys.argv[1],allow_pickle=False); assert x.shape==(4,)*8 and abs(np.linalg.norm(x)-1)<5e-15; print(Problem(8,4).metrics(x)['max_err'])" (Join-Path $d 'best_state.npy')
```

## Session 1 completion (recorded before Session 2)

- **Verified (re-scored by the harness):** The halted run on the older `0.5059005532295359` seed saved `0.5058001806742827` (`94ee27fe-…\floor\verified_s1.json`); the barrier was logged near `0.50590` (numerical). The subsequent matched run on `0.4893868541594765` completed in 2202 s (`job_s1.out.json`); its twisted escape checkpoint re-scored at `0.48938474905677815` (`verified_s1.json`, hash `05c76ac8…`). To reproduce the verification without using historical checkpoints as warm starts, apply the Python verifier above to `verified_s1.npy` instead of `best_state.npy`, and compare its SHA-256 to the JSON.
- **Numerical (logged, not independently re-scored here):** Full/twisted best scores were `0.4893864891 / 0.4893864734` (plain), `0.4893865048 / 0.4893865222` (barrier), `0.5466520741 / 0.5429023773` (best feasible pin), and `0.4893855308 / 0.4893847491` (escape). Pin endpoint weights were below `2e-28` and squared overlaps with the unpinned seed were `0.8462 / 0.8234`. The full-space last escape endpoint `0.73050` was not the cell best. Reproduce by running the Session 1 command above or extracting the records with `Select-String -Path (Join-Path $d 'session1.jsonl') -Pattern 'cell_end|pin_restore|diagnostic'`.
- **Verified (re-scored by the harness):** The moderator digest and allowed `shared_best.json` identify a different state at `0.4848786671161709`, materially below Session 1's floor trials. Apply the verifier above to `(Join-Path (Split-Path $d) 'shared_best.npy')`. **Numerical (moderator log summary):** An escape through the squared-twist subspace led to `0.485519`; the best shared point followed a full-space kick of size `0.08` and annealing. The floor arm's pin result is evidence of a cost for its tested path, not evidence that all feasible starts or converged pin solutions pay that cost. The `0.4894` level is neither globally optimal nor an exact minimum at the supplied seed; a practical local basin floor remains plausible.

## Session 2 plan

- Run eight matched cells on `evo\best_state.npy`, allocating 210 s per arm and space. Compare plain smooth-to-nonsmooth minimax, the shifted per-cut log-det barrier annealed out before the common minimax finish, two augmented-Lagrangian pin/restoration passes on the same triples (keep the best feasible result), and three matched-seed noisy or two-party-generator tangent kicks followed by a broader `0.03` to `3e-6` smooth-max anneal and minimax. Kicks are matched by projective radius after projection, not by generator angle. Use the full unprojected seed for the full-space cells and recover the twisted eigenspace exclusively from that same seed.
- Separately run full-space escape and plain polishing, 380 s each, from `shared_best.npy` if available. Both locations are read-only inputs. Save all accepted engine-scored improvements atomically, including unpinned points on the way to pin feasibility, but count only points with both weights at most `1e-10` as pin-arm results. The 2440 s combined optimizer allocation plus up to 65 s for twist fitting leaves margin under the 2700 s cap. Budgets are deadline-based, not guaranteed CPU time; check `optimizer_seconds` and `stage_end`.
- **Conjecture:** The new wider anneal after controlled perturbations can reveal directions the previous low-temperature continuation missed. In `session2.jsonl` compare `primary_end`, per-cell best and endpoint, `kick_end` overlaps, and active-gradient diagnostics. A drop of `1e-4` is the declared practical threshold (not a theorem); a tiny decrease rejects exact stationarity at the seed, but absence of a material decrease cannot certify a local minimum. The shared seed and its descendants do not contribute to the primary comparison. A pin gap with both restoration passes still does not imply a necessary cost.

```powershell
$s = Join-Path $d 'floor_s2.py'
& $p -B $s --seconds 210 --shared-seconds 380 --fit-seconds 65 --tag session2
Select-String -Path (Join-Path $d 'session2.jsonl') -Pattern 'cell_end|kick_end|pin_pass_end|primary_end|secondary_end|job_end'
# To reproduce the bounded smoke without changing the checkpoint:
& $p -B $s --seconds 2 --shared-seconds 3 --fit-seconds 8 --tag s2_smoke_replay --smoke
```

## Session 2 findings before the queued run

- **Verified (re-scored):** A deterministic `1e-4` active-set step from evo again scored `0.48938674081649813` (29 active cuts), improving the supplied seed by `1.13e-7`. The permitted shared file re-scored at `0.4848786671161706` after normalizing. Reproduce using the smoke command's `incumbent_witness` and `seed` events. An isolated smoke checkpoint replaced evo with the better shared state and reloaded at unit norm with shape `(4,)*8` and the same shared score; see `s2_atomic_smoke.jsonl`. Apply the independent verifier above to `best_state.npy` after the queued run to check the production file.
- **Numerical:** The new shared state retains nonzero weights on both triples, about `0.15894967` and `0.15894952` versus `0.20581868` each at evo (about 23% lower). This is a useful cross-team comparison, not evidence of causality. Reproduce with the smoke command and inspect the two `seed` records.
- **Numerical (smoke only):** All ten cells wrote endpoints, the fitted order-12 twist had residual `2.37e-16`, and the primary comparison excluded the shared score. The smoke found no material primary decrease and is only an execution check. Reproduce with the smoke command and inspect `symmetry_start`, `cell_end`, and `primary_end`. The previous checkpoint remained byte-for-byte unchanged.

## Session 2 outcome (recorded before Session 3)

- **Verified (re-scored by the harness):** `job_s2.out.json` records success in 2182 s. `verified_s2.json` records `0.4834409400840466` (SHA-256 `a2f7d3b4d870c918d94b6625f36c535fa73de53291035f4124b274d11fdb503a`), beating the supplied evo incumbent but not the newer shared checkpoint. The moderator's `conference_s2.md` reports the latter was harness-scored at `0.4771342366652221`; its provenance is not a discovery from this team. Inspect the harness records or reproduce the run with the Session 2 command above.
- **Numerical (engine-scored in job, no separate checkpoint for each cell):** From evo alone, the full-space radius-0.08 noise kick and re-descent reached `0.48525594669753097`; its squared overlap with the seed was `0.9446885179591378`. The full-space radius-0.18 pair tangent kick reached `0.489097108841492`. The best twist-preserving kick improved only `4.29e-7`. All plain/barrier arms improved only `3.57e-7` to `3.80e-7`. Best feasible full/twisted pin results were `0.5796572827002398` / `0.542818686912986`, with both weights below `4e-20`. From the then-shared `0.4848786671161706` seed, the full escape reached `0.4835607009060374` and the independent plain arm reached `0.48344094008404676`. Reproduce the comparisons from the archived run:

  ```powershell
  Get-Content (Join-Path $d 'job_s2.out.json'), (Join-Path $d 'verified_s2.json')
  Select-String -Path (Join-Path $d 'session2.jsonl') -Pattern 'seed|cell_end|kick_end|primary_end|secondary_end|job_end'
  Get-Content (Join-Path (Split-Path $d) 'conference_s2.md')
  ```

- **Conjecture:** The practical plateau is associated with the nearby twisted basin or the continuation schedule, not an inescapable floor. The small witness rejects a strict floor at the supplied seed; the finite kick establishes a practical escape, not a proof about local minima elsewhere in the basin. Pinning was costly for these trajectories only, not necessarily for every feasible state.

## Session 3 plan

- Compare the four arms exclusively on evo in eight cells, each with a 130 s optimizer allocation (a ceiling, not a guarantee; stages can converge early). Use the raw full-space seed and the same state in the fitted order-12 twist gauge. Plain and shifted log-det use the same annealing schedule and minimax finish; pin uses augmented-Lagrangian continuation and restoration, counting only candidates with both triple weights at most `1e-10`. Escape compares matched projective radii: `0.08` isotropic tangent (same random seed as the useful S2 kick) and `0.18` from three random two-party unitaries followed by projection and radial matching. Each gets half the cell budget and the same annealing schedule. Pure one-party LU kicks alone cannot move cut errors.
- Separately start from the allowed shared checkpoint, polish for up to 440 s with tau `1e-4` and `3e-5`, then chain progressively accepted full-space hops of radius `0.05`–`0.12`, with tau `3e-3`, `3e-4`, `3e-5`, and minimax. Each hop gets up to 205 s; run as many as fit through elapsed 2610 s. Each next anchor is the best engine-scored point in that hop, including the old anchor, so no worsening is required. If shared is absent, chain from the best in-memory evo descendant. The primary report excludes the shared seed and hops, but `best_state.npy` is the best across both experiments.
- **Conjecture:** A material drop (at least `1e-4`) restricted to the full-space escape arm would support a symmetry-associated numerical plateau under the tested schedules. This is not a local-minimum certificate. Across the chain, record whether the two triple weights rise, shrink, or separate; do not constrain them or treat smaller weights as a proxy for improvement.

```powershell
$s = Join-Path $d 'floor_s3.py'
& $p -B $s
Select-String -Path (Join-Path $d 'session3.jsonl') -Pattern 'seed|cell_end|kick_end|primary_end|polish_end|hop_end|chain_end|job_end'
# Bounded validation; delete old smoke log first if replaying the assertions below.
Remove-Item (Join-Path $d 's3_smoke.jsonl') -ErrorAction SilentlyContinue
& $p -B $s --smoke
$env:OPENBLAS_NUM_THREADS = '3'
$env:MKL_NUM_THREADS = '3'
& $p -B -c "import json,sys,numpy as np; from pathlib import Path; from engine.core import Problem; d=Path(sys.argv[1]); x=np.load(d/'s3_smoke.npy',allow_pickle=False); r=[json.loads(t) for t in (d/'s3_smoke.jsonl').read_text().splitlines()]; s=Problem(8,4).metrics(x)['max_err']; assert x.shape==(4,)*8 and abs(np.linalg.norm(x)-1)<5e-15 and abs(s-r[-1]['best'])<1e-13; assert len([t for t in r if t['event']=='cell_end'])==8 and len([t for t in r if t['event']=='hop_end'])==2 and r[-1]['event']=='job_end'; assert all(abs(t['overlap_sq']-(1-t['radius']**2))<1e-12 for t in r if t['event'] in ('kick','hop')); print(s)" $d
Remove-Item (Join-Path $d 's3_smoke.npy')
```

## Session 3 findings before the queued run

- **Verified (re-scored):** `shared_best.npy` (SHA-256 `944273697d3cab346dac3fd8a38e311ee5669ebe918cf922d0edca1bd74411d0`) scored `0.4771342366652218` in the independent reload of the atomically written smoke checkpoint. The output had shape `(4,)*8`, unit norm to `5e-15`, and matched `job_end`. The real checkpoint's hash was unchanged and the staging file was absent. Evo re-scored `0.48938685415947736`; the repeated length-`1e-4` witness scored `0.48938674081649813`. Reproduce with the smoke and independent check above; see `seed` and `incumbent_witness`.
- **Numerical:** The `0.4771342` shared state has triple weights about `0.22718184` each: greater than evo's `0.20581868` and the S2 shared seed's `0.15894967` / `0.15894952`. Lower values of these two weights do not track better max cut error across these checkpoints. Reproduce from S2/S3 `seed` events or the smoke.
- **Numerical (smoke only):** The 64 s run reached all eight cell endpoints and both chained hop endpoints; actual kick overlaps matched their requested projective radii to `1e-12`. The fitted twist residual was `2.37e-16`, pins did not reach feasibility, and neither shared hop improved the seed at this short budget. Reproduce with `--smoke`; inspect `symmetry_start`, `primary_end`, and `chain_end`.
