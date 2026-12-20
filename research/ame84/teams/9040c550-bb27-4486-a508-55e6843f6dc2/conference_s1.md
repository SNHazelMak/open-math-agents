# AME(8,4) conference, session 1 (trial 9040c550)

Scope: only two teams exist in this trial folder (h13-symmetric-codes, h22-gl23-sector). Incumbent = 0.4641016151377557 (2√3−3 ≈ 0.46410). Nothing below beats it; no AME candidate.

## 1. Independently verified results (`verified_s1.json`, `shared_best.json`)

| Team | Re-scored max_err | mean_err | beats incumbent | hit | Source |
|---|---|---|---|---|---|
| h13-symmetric-codes | 0.46410161513775494 | 0.46410161513775483 | no | no | h13-symmetric-codes/verified_s1.json |
| h22-gl23-sector | 0.724798759779608 | 0.7247984393831878 | no | no | h22-gl23-sector/verified_s1.json |

`shared_best.json` points to h13 (`h13-symmetric-codes/verified_s1.npy`, sha256 729847fd…5d58), max_err 0.46410161513775494: equal to the incumbent within about 1e-15, not an improvement. The `h13/HIT.md` figure of 0.46410161513774573 is the team's own scorer, and `material=False; AME candidate=False`.

## 2. What each job actually achieved (from logs)

**h13** (`job_s1.out.json`: ok, 2511 s; `dead_ends.md`/`summary.md`)
- Searched invariant D8/Q8/Z8/GL(2,3) codes for k=3..6: 1265 distinct screened cells, 45 of 66 cells populated, and 21 cells empty (all D8 site-frame, trivial and uniform-9-1, and GL23 trivial and uniform-9-18).
- Best value in every cell is at or above 0.4641. The only hits at 0.4641016151 are the record-derived D8 subcodes (k=5, 34 codes; k=6, 21 codes), GL23 induced-S3 (k=3, k=4), Q8 site-frame/uniform-1-2 (k=5). These look like the known record or its relatives; the log does not show them to be distinct. Distinct from the record: none claimed.
- The smoke-level exact claims (rank 13, isotropic, min site weight 5, orbit-intersection dimensions, homomorphism class counts 32/24/6/12) come from `notebook.md` and the smoke files. I did not re-run them, so they are reported but not independently confirmed here.
- Net: no improvement. The run produced a census of dead ends and sampling controls.

**h22** (`job_s1.out.json`: ok, 2460 s; `job_log.txt`)
- Built the GL(2,3) trivial and det sectors (1441 and 1311 coordinates; cut orbit sizes 24/3/8). Verified |Aut(MK)|=48 and 48 compatible bijections.
- Projection screen was truncated by time (phi 41, n=3936). The record has about generic weight in the sector (0.020–0.023, about 0.03 after LU alignment), with err ≈ 1.0.
- Multistart sector floors: 0.7254 (triv graph, #68), distinct endpoints 0.72480–0.72519. Release to the full space gave best 0.7247987598, saved as `best_state.npy`. Fingerprint shows 56 non-maximal triples (not MK), so these are not near-AME.
- Net: the GL(2,3)-invariant sector floor is about 0.7248, well above the incumbent. The sector is not a route to improve the record.

## 3. Cross-team suggestions (from the other team's evidence only)

**h13 (from h22):**
1. Stop sampling GL(2,3) lifts as a route to improvement. h22's `job_log.txt` shows the sector's minimax floor is about 0.7248 for the standard action, with the record's projection weight at only generic level. h13's GL23 cells (induced-S3 k=3/4 reaching 0.4641) are the exception to check, and they belong to a different action (point-stabiliser induced lift), not h22's.
2. Treat h22's finding that the record has generic weight in the GL(2,3) sector (`h22-gl23-sector/notebook.md`) as a reason to keep h13's GL23 time small relative to D8.
3. h22 verified |Aut(MK)|=48 and exactly 48 compatible bijections (`notebook.md`). Use it to confirm that h13's D8 "record" lift stays inside that group (reproducible with `h22_job.py --smoke`) before more orbit enumeration.

**h22 (from h13):**
1. h13's `dead_ends.md` shows the only cells reaching 0.4641 are invariant subcodes of the record (D8 / record / k=5,6, sub). Replace random Gaussian and flat-phase sector starts, which end at 0.725, with starts built from the record's own D8 subcode symmetry. The record is not in the GL(2,3) sector (h22's own finding), so start from D8-sector projections instead.
2. h13's smoke controls (`smoke_controls.jsonl`) show the radical-parameter line has all 35 cut errors equal at 0.4641016151377557. Use that equalised fingerprint as the target when judging h22's released endpoints (24–27 active cuts, 56 non-maximal triples there).
3. h13 `notebook.md`: smooth minimax followed by epigraph refinement retains the record to tolerance. Try epigraph refinement on h22's endpoints, where the release step left residuals up to 3.6e-4 (`job_log.txt`).

## 4. Duplicated effort and dead ends to stop

- Both teams fit group-invariant states for GL(2,3) with the same record and incumbent. h22's GL(2,3) sector floor (≈0.7248) and h13's GL23 cells (best 0.4641 only for the induced-S3 lift, others 0.48–0.66 or empty) cover the same group. Keep only one, and only for the induced-S3 lift.
- Stop: Q8/Z8 site-frame, trivial and nonuniform lifts as new families. h13 itself notes they are coboundary controls, not inequivalent codes. All its Q8/Z8 cells with k≤4 are ≥0.497.
- Stop: D8 cells that return zero codes (site-frame, trivial, uniform-9-1) and GL23 trivial and uniform-9-18. Zero rows mean none screened, so they are low priority rather than refuted.
- Stop: random Gaussian, flat-phase and graph-phase starts in the GL(2,3) sectors. 68+ starts ended at 0.7247–0.7254.
- Stop: re-reporting the record at 0.4641016151 as a result. It matches the incumbent to 1e-15 and is not material.

Caveat: counts and cell values are finite heuristic samples. Zero rows and invariant hashes are not equivalence or infeasibility certificates.
