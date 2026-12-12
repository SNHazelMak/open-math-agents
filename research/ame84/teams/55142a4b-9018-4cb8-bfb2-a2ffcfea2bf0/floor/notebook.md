## Session 1 — structured basin hops

### Plan

- Run matched proposals from evo on the first five hops, one of each kind: a cross-cut two-party entangler, a one-party frame rotation controlled by a random half of the opposite Schmidt basis, a partial rotation of 48/80/112 Schmidt vectors on one side, LU-aligned interpolation, and LU-aligned Schmidt-subspace crossover. Sample from the five worst cuts; alternate between the two archived donors. Rotate at several strengths rather than extrapolating from one displacement.
- After each move, descend in full space with three squared-error smooth-max temperatures, then a minimax bundle finish. Use `Problem(8, 4).metrics(state)["max_err"]` for every reported score and every acceptance/record decision. Keep the best measured descent iterate rather than necessarily its endpoint.
- After the matched block, anneal on re-descended candidates, using the actual max-error delta and an exponential temperature schedule from `0.025` to `0.0004` over the wall-clock budget. Restart from the global checkpoint at every second sweep. The first block logs the Metropolis decision for comparability but does not feed the chain. `hop_end.feeds_chain` separates actual transitions from those controls. Report attempts, overall and on-chain acceptance, uphill acceptance, strict record hits and hits of at least `1e-4` per method after every completed hop. Persist each strict global improvement atomically.
- **Conjecture:** The closest archived basin may offer a bridge that survives re-descent more often than unstructured perturbations. The short smoke cannot establish whether it reaches a new basin, much less establish a floor.

### Reproduction (run from `research\ame84`)

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d = '.\teams\55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0\floor'
$env:OPENBLAS_NUM_THREADS = '3'
$env:MKL_NUM_THREADS = '3'
$env:OMP_NUM_THREADS = '3'
$job = Get-Content (Join-Path $d 'job_s1.json') | ConvertFrom-Json
$a = $job.args
& $py -B (Join-Path $d $job.script) @a --smoke  # two six-second sweeps
$log = 's1_smoke.jsonl'; $checkpoint = 's1_smoke.npy'
# Queued run instead of smoke:
# & $py -B (Join-Path $d $job.script) @a
# $log = 'session1.jsonl'; $checkpoint = 'best_state.npy'
Get-Content (Join-Path $d $log) | Select-String '"hop_start"|"hop_end"|"acceptance"|"record"|"job_end"'
& $py -B -c "import sys,json,numpy as np; from pathlib import Path; from engine.core import Problem; d=Path(sys.argv[1]); p=d/sys.argv[3]; x=np.load(p,allow_pickle=False); r=[json.loads(t) for t in (d/sys.argv[2]).read_text().splitlines()]; s=Problem(8,4).metrics(x)['max_err']; assert x.shape==(4,)*8 and abs(np.linalg.norm(x)-1)<5e-15 and abs(s-r[-1]['best'])<2e-14 and not p.with_suffix('.new.npy').exists(); print(s)" $d $log $checkpoint
```

### Findings before the queued run

- **Verified (exact):** An unconditional one-party unitary cannot change any Schmidt spectrum: in every cut it multiplies the flattened matrix by a unitary on one side. In the frame move, the unitary is conditional on an opposite-side projector, so this invariance no longer applies; treating the frame change as an unconditional random unitary would only change gauge. By contrast, the Schmidt reset intentionally preserves the selected cut's singular values: it multiplies a subset of left singular vectors by a unitary within their span, producing another orthonormal set while retaining the same coefficients and right vectors. Inspect `proposal` for both constructions.
- **Verified (re-scored):** The normalized atomic smoke checkpoint independently reloaded with shape `(4,)*8` and engine max error `0.4771070263198715`, matching its final log and the input incumbent to floating-point roundoff. The production filename was untouched, and the staging file was absent. The archive donors re-scored at `0.48938685415947736` and `0.5059005532295362` (`seed` events; no shared start was present). Reproduce with the smoke and independent re-score above.
- **Numerical (smoke only):** The 62.7 s smoke completed ten trials, thirty smooth stages and ten minimax finishes; all five arms accepted `0/2` and none lowered the record. Short-run minima were interpolation `0.48614`, pair `0.52260`, crossover `0.53219`, frame `0.56429`, and Schmidt reset `0.59853`. The best interpolation came from the `0.4894` donor at projective radius `0.200`; actual radii across the whole smoke ranged from `0.200` to `0.726`. Read `hop_start` and `hop_end` with the smoke command; numerical endpoints vary with time and BLAS speed.
- **Numerical (implementation check):** A central-difference check on the thirty-five internal squared-loss gradients at the incumbent agreed within `3.74e-11`. An additional short smoke verified that `job_end.stats` recounts both all Metropolis decisions and actual chain transitions from the log. Reproduce:

  ```powershell
  & $py -B -c "import sys,numpy as np; sys.path.insert(0,sys.argv[1]); import structured_hops as h; r=np.random.default_rng(26); x=h.load_seed(h.ROOT/'evo'/'best_state.npy'); u=h.rotation(r,4,1.0); assert abs(h.score(h.gate(x,[3],u))-h.score(x))<2e-14; v=h.unit(r.standard_normal(x.size)+1j*r.standard_normal(x.size)); _,g=h.residuals(x,True); k=1e-5; a=h.residuals(h.unit(x+k*v))[0]; b=h.residuals(h.unit(x-k*v))[0]; print(np.max(abs((a-b)/(2*k)-(g.conj()@v).real)))" $d
  & $py -B (Join-Path $d $job.script) @a --smoke --seconds 26 --hop-seconds 1.25
  # In the final stats compare chain_accepted with the count of feeds_chain=true events;
  # the first five hops do not count toward chain_attempted.
  ```

### Queued run outcome

- **Numerical (engine-scored):** Seed best `0.47710702631987151`; saved best `0.47710702631987151` (source `seed`). Reproduce with the queued command above; inspect `session1.jsonl` for the trajectory and use the independent re-score command.
- **Numerical:** `pair` accepted 6/6 (100.0%), 5/5 on-chain, 4 uphill; 0 record-lowering trials (0 with at least `1e-4` gain). See `acceptance` in `session1.jsonl`.
- **Numerical:** `frame` accepted 6/6 (100.0%), 5/5 on-chain, 4 uphill; 0 record-lowering trials (0 with at least `1e-4` gain). See `acceptance` in `session1.jsonl`.
- **Numerical:** `schmidt` accepted 6/6 (100.0%), 5/5 on-chain, 3 uphill; 0 record-lowering trials (0 with at least `1e-4` gain). See `acceptance` in `session1.jsonl`.
- **Numerical:** `interpolate` accepted 3/5 (60.0%), 2/4 on-chain, 3 uphill; 0 record-lowering trials (0 with at least `1e-4` gain). See `acceptance` in `session1.jsonl`.
- **Numerical:** `crossover` accepted 5/5 (100.0%), 4/4 on-chain, 3 uphill; 0 record-lowering trials (0 with at least `1e-4` gain). See `acceptance` in `session1.jsonl`.

## Session 2: carry-forward evidence

- **Verified (re-scored by moderator):** Session 1 completed in 2,600 s (`job_s1.out.json`). Its archived `verified_s1.npy` scored `0.4771070263198721`, equal to the incumbent (`verified_s1.json`). The earlier trial's own session 1 was a different comparison, `0.48938474905677815` against `0.4893868541594765` (`teams\ca83a689-b37d-483d-9928-ee5b6cd96469\floor\verified_s1.json`, historical provenance only; not a warm start).
- **Numerical:** The raw production log counted **28**, not 27 (the zero-based last trial was 27) or 31 as stated in parts of the digest. Pair/frame/Schmidt/interpolation/crossover accepted respectively `6/6, 6/6, 6/6, 3/5, 5/5`; on-chain `5/5, 5/5, 5/5, 2/4, 4/4`. No record improved. Best re-descent per arm in that order: `0.477107198, 0.477107077, 0.477107452, 0.477108676, 0.477110194`. These near-returns support, but do not prove, recurrence to the same basin.
- **Verified (re-scored by moderator):** `..\shared_best.npy` scored `0.4641016151377557` in `..\conference_s1.md`. Its 35 cut errors agree to roundoff; the agreement with `2*sqrt(3)-3` is **numerical**, not a derivation or floor proof. The digest's extra basins are not allowed donors; only the two specified evo archives are donors.

Reproduce from `research\ame84` with `$py` and `$d` as above:

```powershell
Get-Content (Join-Path $d 'job_s1.out.json'),(Join-Path $d 'verified_s1.json')
$ends = Get-Content (Join-Path $d 'session1.jsonl') | Select-String '"event": "hop_end"' | ForEach-Object { $_.Line | ConvertFrom-Json }
$ends.Count
$ends | Group-Object method | ForEach-Object { "$($_.Name): $(($_.Group | Where-Object accepted).Count)/$($_.Count)" }
& $py -B -c "import sys,numpy as np; from pathlib import Path; from engine.core import Problem; d=Path(sys.argv[1]); p=Problem(8,4); print([(f.name,p.metrics(np.load(f,allow_pickle=False))['max_err']) for f in (d/'verified_s1.npy',d.parent/'shared_best.npy')])" $d
```

### Session 2 plan: large hops from the shared basin

Start at the lowest engine-scored allowed seed (`shared_best.npy` when present); use the old evo incumbent as fallback, not a repeated control. Cycle through more aggressive cross-cut pair unitaries (including Haar), opposite-party-conditioned local-frame resets, large Schmidt-block resets (alternately flattening singular values or rotating both Schmidt bases), geodesic interpolation to a phase/LU-aligned older basin, and left/right Schmidt-sector crossover with an aligned older basin. Both archived donors are used by both recombination arms, alternating original and permuted site assignments. Sample distinct near-worst cuts when possible; there is no meaningful worst-cut ranking at the shared point. After each proposal alternate gentler and hotter smooth-max starts, then polish with bundle minimax. Metropolis decisions use the canonical maximum error and cool geometrically from `0.045` to `0.0015` on wall time; restart from the record every three sweeps. Save every strict canonical improvement atomically but separately count improvements beyond `2e-12` and those of at least `1e-4`. Per-arm summaries are flushed after each completed hop; final outcomes are also appended here automatically.

- **Verified (exact):** In the frame move, `P` is an orthogonal projector on one site, so the two orthogonal sectors evolve by identity and a unitary on the opposite site. In the spectrum-kept Schmidt move, independent rotations of the selected left and right basis subsets preserve their orthonormality and hence the selected cut's spectrum. In the flattening variant the selected coefficients are replaced by their RMS, preserving their squared norm while weakly reducing the sum of fourth powers by Cauchy–Schwarz. These statements apply to the move, not the eventual maximum error; inspect `hop` in `structured_hops_s2.py`.
- **Verified (re-scored):** Independent evaluation here gives `0.4771070263198715` on the archived session 1 checkpoint and `0.46410161513775466` on the shared checkpoint. The normalized smoke checkpoint was reloaded and gave `0.46410161513775466` (norm `1.0`, shape `(4,)*8`); the production checkpoint hash was unchanged and the staging file was absent. Use the carry-forward command above and the smoke re-score below.
- **Numerical (smoke only):** The 82.8 s run completed 10 trials with 30 smooth stages and 10 minimax finishes. No arm accepted either trial or improved the record. Best re-descent: crossover `0.50476`, interpolation `0.51714`, frame `0.51770`, Schmidt `0.56605`, pair `0.86385`. Squared anchor/kick overlaps ranged `0.00368–0.72614`. The smoke confirms large moves (sometimes nearly orthogonal), not successful basin escape. All logged Metropolis decisions and per-arm attempt/record counters reconciled. Run the smoke command below and inspect `s2_smoke.jsonl`.
- **Conjecture:** The strong crossover or controlled-frame moves may reach new low-error basins if given time to descend. A similar final maximum alone cannot distinguish arrival at the same basin from another state with the same error; the logged overlaps are diagnostics, not a test of local-unitary equivalence.

```powershell
$job = Get-Content (Join-Path $d 'job_s2.json') | ConvertFrom-Json
$a = $job.args
# From research\ame84, with 3 BLAS threads as above:
& $py -B (Join-Path $d $job.script) @a --smoke
$log = 's2_smoke.jsonl'; $checkpoint = 's2_smoke.npy'
# Queued run instead of smoke:
# & $py -B (Join-Path $d $job.script) @a
# $log = 'session2.jsonl'; $checkpoint = 'best_state.npy'
Get-Content (Join-Path $d $log) | Select-String '"event": "(seed|hop_start|hop_end|acceptance|record|job_end)"'
& $py -B -c "import sys,json,numpy as np; from pathlib import Path; from engine.core import Problem; d=Path(sys.argv[1]); p=d/sys.argv[3]; x=np.load(p,allow_pickle=False); r=[json.loads(t) for t in (d/sys.argv[2]).read_text().splitlines()]; s=Problem(8,4).metrics(x)['max_err']; expected=[t['score'] for t in r if t['event']=='record'][-1]; assert x.shape==(4,)*8 and abs(np.linalg.norm(x)-1)<5e-15 and abs(s-expected)<2e-14 and not p.with_suffix('.new.npy').exists(); print(s)" $d $log $checkpoint
```

### Session 2 queued outcome

- **Numerical (engine-scored):** Seed `0.46410161513775466`; saved best `0.46410161513775466`, source `seed`. Re-run `job_s2.json` and independently re-score as above. For the attempted/accepted counts see `session2.jsonl`.
- **Numerical:** `pair` accepted 3/7 (42.9%), 1 uphill; 0 canonical record-lowering trials (0 beyond `2e-12`, 0 at least `0.0001`), best `0.46678734165177793`. Inspect the last `acceptance` in `session2.jsonl`.
- **Numerical:** `frame` accepted 7/7 (100.0%), 3 uphill; 0 canonical record-lowering trials (0 beyond `2e-12`, 0 at least `0.0001`), best `0.4641016804035492`. Inspect the last `acceptance` in `session2.jsonl`.
- **Numerical:** `schmidt` accepted 4/6 (66.7%), 3 uphill; 0 canonical record-lowering trials (0 beyond `2e-12`, 0 at least `0.0001`), best `0.46410177027203564`. Inspect the last `acceptance` in `session2.jsonl`.
- **Numerical:** `interpolate` accepted 2/6 (33.3%), 1 uphill; 0 canonical record-lowering trials (0 beyond `2e-12`, 0 at least `0.0001`), best `0.4791601022011005`. Inspect the last `acceptance` in `session2.jsonl`.
- **Numerical:** `crossover` accepted 3/6 (50.0%), 2 uphill; 0 canonical record-lowering trials (0 beyond `2e-12`, 0 at least `0.0001`), best `0.47756438843766374`. Inspect the last `acceptance` in `session2.jsonl`.

### Session 2 handoff audit

- **Verified (re-scored):** `job_s2.out.json` records success (2602 s). `verified_s2.json` records max error `0.4641016151377557`, not an AME hit. The archived verified file and the allowed `..\shared_best.npy` have identical SHA-256 `6880649225bf4b18169d462abe08c1e53883e286d2ea35cd931cfa74a1da698e`. Re-scoring that allowed shared file locally gave `0.46410161513775466`; the allowed evo file gave `0.4771070263198715`. The prior `session2.jsonl` record events attribute both improvements to seed loading, not to a move; the last event reports 32 completed hops and zero record-lowering hops.
- **Numerical:** Acceptance was 19/32 overall, but neither relatively high acceptance nor a near-return by the frame/Schmidt arms established a different basin. The conference digest also reports multiple symmetry fits returning to the same floor and a candidate eight-triple fingerprint; use the fingerprint as a proposal bias, not a proof of optimality, uniqueness, or exact symmetry. The separate older-trial `floor` S2 attained a moderator-scored `0.4834409400840466`; it is not a donor here.

Reproduce from `research\ame84` (3 BLAS threads), with `$d` the current floor directory:

```powershell
Get-Content "$d\job_s2.out.json","$d\verified_s2.json","$d\..\conference_s2.md"
Get-Content "$d\session2.jsonl" | Select-String '"event": "(record|job_end)"'
Get-FileHash "$d\verified_s2.npy","$d\..\shared_best.npy"
& $py -B -c "import sys,numpy as np; from engine.core import Problem; p=Problem(8,4); print([(s,p.metrics(np.load(s,allow_pickle=False))['max_err']) for s in sys.argv[1:]])" "$d\..\shared_best.npy" 'evo\best_state.npy'
```

### Session 3 plan: triple-directed escape and a separate archive bridge

Do not repeat unguided shared-basin descent. Use the conference's eight-triple pattern to bias the directed chain starting at the shared record (evo fallback). Choose a near-worst compatible cut, breaking ties in favor of untried cut/triple orientations. Cross the cut within a split triple with one or two strong pair gates; Haar-reset the singleton's frame conditionally on a product sector of the opposite two parties (or its complement); or rotate both Schmidt bases on a rank-64–128 tail block across a cut containing a fingerprint triple while shrinking that block's squared coefficients toward their mean. The independent evo bridge chain alternates phase/LU-aligned geodesic interpolation and top/bottom Schmidt-sector crossover, alternating both allowed archive donors and periodically restarting at evo. Give extra trials to the directed arms. Every hop runs a three-temperature smooth-max descent and then bundle minimax. Metropolis decisions use canonical maximum error against the current chain state, with geometric wall-time cooling (`0.035 → 0.0018` directed, `0.028 → 0.0012` bridge). Score and atomically save each strict global improvement independently of acceptance. The 2540 s internal cap leaves margin under the launcher kill; log per-arm attempts, acceptances, uphill acceptances and record-lowering trials after each completed hop and append final totals here.

- **Verified (exact):** 32 of the engine's 35 bipartitions have a fingerprint triple wholly on one side, by finite enumeration. Thus the Schmidt arm uses the worst *compatible* cut rather than assuming the globally worst cut is eligible. Each frame gate is identity on the complementary control sector and Haar-unitary on the control sector, so the full conditional operation is unitary. The Schmidt stage is an orthonormal within-block basis change plus convex shrinkage of the squared singular values about their unchanged mean. It preserves norm and weakly reduces the selected cut's fourth-power sum, but makes no promise about the global maximum. See `target`, `projector`, and `propose` in `structured_hops_s3.py`.
- **Verified (re-scored):** The production checkpoint hash was unchanged by smoke. Its separate smoke checkpoint reloaded as shape `(4,)*8`, norm `1.0`, and scored `0.46410161513775466`, matching the last `record` event. No staging file remained. A final one-hop replay (`--smoke --max-hops 1`, 9.3 s) verified that the best allowed seed is selected before the first write, so it does not transiently overwrite the checkpoint with the worse evo seed. The disposable smoke checkpoint was removed after re-scoring.
- **Numerical (smoke only):** 12 hops in 98.8 s completed all 36 smooth stages and 12 minimax finishes. No acceptances or new records at this short budget. Bests: pair `0.58649` (0/3), frame `0.50158` (0/3), Schmidt `0.53119` (0/2), interpolate `0.49103` (0/2), crossover `0.50185` (0/2). Squared kick overlaps `0.1424–0.9736`. All logged Metropolis decisions and counts reconciled. A separate construction check exercised five variants of each move and confirmed normalization; all five Schmidt variants also reduced the selected cut's fourth-power sum.
- **Conjecture:** The triple fingerprint could mark a useful low-dimensional direction out of the plateau, or simply mark a stable basin. A record from the directed chain would support the usefulness of the bias, but a near-return or zero records would not prove a floor.

Reproduce from `research\ame84` (3 BLAS threads), with `$d` and `$py` as above:

```powershell
$job = Get-Content "$d\job_s3.json" | ConvertFrom-Json
$a = $job.args
& $py -B (Join-Path $d $job.script) @a --smoke
$log = 's3_smoke.jsonl'; $checkpoint = 's3_smoke.npy'
# Queued run: omit --smoke and use session3.jsonl and best_state.npy.
Get-Content "$d\$log" | Select-String '"event": "(hop_end|acceptance|record|job_end)"'
& $py -B -c "import sys,json,numpy as np; from pathlib import Path; from engine.core import Problem; d=Path(sys.argv[1]); p=d/sys.argv[3]; x=np.load(p,allow_pickle=False); r=[json.loads(t) for t in (d/sys.argv[2]).read_text().splitlines()]; s=Problem(8,4).metrics(x)['max_err']; expected=[t['score'] for t in r if t['event']=='record'][-1]; assert x.shape==(4,)*8 and abs(np.linalg.norm(x)-1)<5e-15 and abs(s-expected)<2e-14 and not p.with_suffix('.new.npy').exists(); print(s)" $d $log $checkpoint
& $py -B -c "import sys; sys.path.insert(0,sys.argv[1]); import structured_hops_s3 as s; print(sum(any(set(t).issubset(a) or set(t).issubset(b) for t in s.TRIPLES) for a,b in s.P.cuts))" $d
```

### Session 3 queued outcome

- **Numerical (engine-scored):** Seed `0.46410161513775466`; saved best `0.46410161513775466`, source `seed`. Re-run `job_s3.json` and independently re-score as shown above.
- **Numerical:** `pair` accepted 6/7 (85.7%), 4 uphill; 0 strict record-lowering hops (0 beyond `2e-12`), best `0.46410164514411667`. Inspect `job_end` or the last `acceptance` in `session3.jsonl`.
- **Numerical:** `frame` accepted 5/5 (100.0%), 1 uphill; 0 strict record-lowering hops (0 beyond `2e-12`), best `0.46410166023120464`. Inspect `job_end` or the last `acceptance` in `session3.jsonl`.
- **Numerical:** `schmidt` accepted 3/5 (60.0%), 3 uphill; 0 strict record-lowering hops (0 beyond `2e-12`), best `0.46410173679696276`. Inspect `job_end` or the last `acceptance` in `session3.jsonl`.
- **Numerical:** `interpolate` accepted 2/4 (50.0%), 2 uphill; 0 strict record-lowering hops (0 beyond `2e-12`), best `0.4771073731645455`. Inspect `job_end` or the last `acceptance` in `session3.jsonl`.
- **Numerical:** `crossover` accepted 3/4 (75.0%), 2 uphill; 0 strict record-lowering hops (0 beyond `2e-12`), best `0.4771212964776236`. Inspect `job_end` or the last `acceptance` in `session3.jsonl`.
