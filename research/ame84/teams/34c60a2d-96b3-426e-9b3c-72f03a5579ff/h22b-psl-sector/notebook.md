# H22 session 1

Commands from `research\ame84`, with four BLAS threads:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$job='teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py'
$env:OPENBLAS_NUM_THREADS='4'; $env:MKL_NUM_THREADS='4'
& $py -B $job --smoke
# Workflow job (no smoke flag):
& $py -B $job
```

**Plan:** Compute generator actions by transport through explicit sections. Propagate mod-seven phase exponents on word orbits and discard inconsistent orbits. Project all 40,320 party relabellings of both the record and its conjugate; keep uniform reservoirs of up to 96 distinct rays per source (deduplication rounded at 1e-9, not exact equivalence). Rank retained rays by the engine's full score, alternating promising and random frames with complex Gaussian starts and perturbations of the best sector endpoint. Follow three temperatures of smooth maximum by a three-constraint exact-maximum descent. Log each endpoint's canonical score and three Schmidt fingerprints, with counts. Reserve the final minutes for full-space descents after explicitly transverse perturbations of the best endpoint. A sampled floor is not a bound.

- **Verified (exact):** Integer word/phase traversal gives 432 surviving orbits, covering 65,440 words; the remaining 96 words have forced zero amplitudes. The generator party group has order 168; the balanced cut orbits have sizes 21, 7 and 7 (representatives 0123, 0124 and 0125). Both generators and their product passed their respective order relations including phases. Reproduce with the smoke command above.
- **Numerical:** Seed 220704 gave generator residual below 2e-16, idempotence residual below 1e-12, and directional derivative discrepancy below 1e-9. All 35 optimization losses agreed with their orbit representatives to 2e-12. Reproduce with the smoke command.
- **Verified (re-scored):** The identity-frame record projection after 35+35 smooth iterations and up to 16 minimax iterations scored 0.7308812897084137. A one-iteration transverse-release control scored 0.7310359080916173; neither beats the incumbent (0.46410161513775494 on this engine run). These are control endpoints, not floor estimates. Reproduce with the smoke command; the final `smoke_pass` line in `controls.jsonl` includes the fingerprints.

- **numerical:** Projected 40320 party frames each for record and conjugate; [40320, 40320] distinct nonzero projections at 1e-9 coordinate resolution. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 1, frame:16420375:1: new sampled sector floor 0.727396469816282. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 5, perturb-sector: new sampled sector floor 0.727315107469639. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 9, gaussian: new sampled sector floor 0.725767217679016. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 10, perturb-sector: new sampled sector floor 0.725653924337724. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 15, perturb-sector: new sampled sector floor 0.725557524132099. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 17, frame:40673251:0: new sampled sector floor 0.724394132384213. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 20, perturb-sector: new sampled sector floor 0.724382981394605. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 30, perturb-sector: new sampled sector floor 0.724373722253008. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 40, perturb-sector: new sampled sector floor 0.724365655529595. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 41, frame:70512346:0: new sampled sector floor 0.723977969712448. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 45, perturb-sector: new sampled sector floor 0.723623159567403. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 50, perturb-sector: new sampled sector floor 0.723560180441959. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 55, perturb-sector: new sampled sector floor 0.723452729869055. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 65, perturb-sector: new sampled sector floor 0.7233937714141. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 70, perturb-sector: new sampled sector floor 0.723391076421186. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 85, perturb-sector: new sampled sector floor 0.723389362123825. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 90, perturb-sector: new sampled sector floor 0.723388341020848. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 115, perturb-sector: new sampled sector floor 0.723388159635303. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Trial 125, perturb-sector: new sampled sector floor 0.723387591335783. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Best sector endpoint 0.723387591335783 across 184 finite-budget trials; rounded score counts {'0.727': 11, '0.729': 36, '0.732': 12, '0.728': 14, '0.731': 16, '0.726': 17, '0.730': 32, '0.724': 9, '0.725': 5, '0.733': 6, '0.723': 26}; fingerprints and start identities in progress.jsonl. Not a lower bound. Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Best sampled full-space release so far: 0.723467657347351 (noise 0.025). Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.

- **verified (re-scored):** Best sampled full-space release so far: 0.723443485037558 (noise 0.3). Reproduce: `python -B teams\34c60a2d-96b3-426e-9b3c-72f03a5579ff\h22b-psl-sector\sector.py`.
