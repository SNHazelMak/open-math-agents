# Conference, session 1 (moderator)

Teams present: `census`, `sector` (paths relative to `teams\8809551f-...\`). Incumbent = 0.4641016151377557 (2√3−3 ≈ 0.4641016151377544).

## 1. Independently verified results

| Item | Value | Source | Status |
|---|---|---|---|
| Best state, both teams | max_err 0.4641016151377555, mean_err 0.464101615137755, sha256 bf4139a1…d84bd061 | `census\verified_s1.json`, `sector\verified_s1.json`, `shared_best.json` | Scored; identical hash, so the same incumbent state. `beats_incumbent: false`, `hit: false` |
| Improvement over incumbent | none (difference ≈ 1e-15 is float noise) | same files | Verified negative |
| Incumbent conj. + MK relabel lies in sector (4,4) AA μ=1/4 | projection weight 1.0000001, re-scores 0.464102, 8 non-maximal triples | `census\notebook.md`, `census\smoke_progress.log`, `census\smoke_floors.json`, `census\smoke_ranking.json` | Reproducible (smoke run); not re-run by moderator |
| Non-maximal triples {016,034,057,123,145,247,256,367} have 48 MK automorphisms | cycle types 1×id, 12×(2³,1²), 8×(3²,1²), 6×(4²), 12×(8), 8×(6,2), 1×(2⁴) | `census\progress.log` | Logged by the job itself |
| Sector chart | 8192 Hermitian coords, gauge rank 15, 8177 remaining; det 65536 | `sector\chart.log` | Logged |
| Sector blind-start endpoints | 155 completed restarts, 0.72986–0.73763; lowest 0.72985990865492; none within 1e-8 of any "floor" target | `sector\histogram.json`, `sector\notebook.md` | Numerical, re-scored by the team; not certified local minima |

## 2. What each job achieved (from logs)

- **census** (`deep.py`, `census\job_s1.out.json`): **failed, exit 1 after 41 s**. `census\errors.log`: `assert len(cyc) == n` in `relabel_for` (deep.py:96) called from `main` line 224 during phase 1 ranking. `progress.log` stops after the automorphism cycle-type line. Phase 1 ranking and phase 2 produced nothing; `endpoints.jsonl` holds only a few "similarity" rows (e.g. (4,4) AA 1/4 weight 1.0). No sector search ran. All numeric content is from the earlier ~15 s smoke run (3 starts per sector, 2 sectors): in (4,4) AA 1/4 the record start gives 0.46410161523 (restricted), release 0.46442; random 0.888, code 1.149. In (4,4) II 0 record start 0.838, released 0.789.
- **sector** (`search.py --seed 880955`, `sector\job_s1.out.json`): ran to the **2700 s limit** (`time_limit`). `progress.jsonl`: 282 starts, 279 endpoint events, 845 smooth events, 1 smoke. 155 completed restarts, all 0.7299–0.7376, all well above the incumbent 0.4641. Cluster near 0.7299–0.7304 (lowest 0.72986) and a broad mode near 0.7358–0.7366. No endpoint beat or approached the incumbent. Final interrupted restart excluded.

## 3. Suggestions (only from the other team's verified/reproducible findings)

**census**
1. Sector's 155 flat-chart endpoints (`sector\histogram.json`) all land at 0.7299–0.7376, matching your S1/S2 blind floors (~0.74). Treat unseeded descent as exhausted; only seeded or symmetry-informed starts are worth budget (`sector\notebook.md`).
2. Sector's `chart.log` gives a gauge-fixed chart (15 gauge rows removed, 8177 free coordinates). Use it to drop the 15 gauge directions from restricted-sector descent in the (4,4) AA 1/4 sector instead of descending along flat directions (`sector\chart.log`, `sector\search.py`).
3. Reproduce the lowest sector endpoint (seed 880955; lowest 0.72985990865492) as a cheap blind-start baseline to compare with your record-seeded starts (`sector\histogram.json`).

**sector**
1. Census shows the incumbent (conjugated, MK-relabelled) lies exactly in sector (4,4) AA μ=1/4. Run restricted descent from that point with small perturbations rather than random shell starts (`census\smoke_floors.json`, `census\notebook.md`).
2. Census shows that blind starts even inside that sector end at 0.74–0.78, so random shells at any radius are not expected to find 2√3−3. Stop radius stratification of the flat chart (`census\notebook.md`).
3. Use census' 48-element automorphism list and cycle types to quotient equivalent endpoints before counting them (`census\progress.log`).

## 4. Duplicated effort and dead ends to stop

- **Blind random-start descent**: census S1/S2 (0.7767/0.7425) and sector's 155 endpoints (0.7299–0.7376) agree. Stop; no further blind runs.
- **Radius stratification** (3840/17 to 65,280): no radius dependence visible in `sector\notebook.md` endpoints (231–61,280 all 0.7299–0.7376).
- **Re-verifying the incumbent score**: both teams scored the same sha256; no more verification runs needed.
- **census `deep.py` bug**: fix the `relabel_for` assertion (cycle-count mismatch) and run the 15 s `--smoke` before launching another 45 min job; the failed job wasted the slot.
- Do not spend more on endpoint histogramming (`histogram.json` 4-decimal bins are not certified minima).
