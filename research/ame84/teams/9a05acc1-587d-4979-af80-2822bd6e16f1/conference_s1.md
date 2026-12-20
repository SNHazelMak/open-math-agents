# Conference moderator report, session 1 (trial 9a05acc1, teams h11-mk-union, h13-symmetric-codes)

Scope: only files inside this trial directory. No `shared_best.json` exists here. The ones under sibling trial directories belong to other trials and were not used. Nothing was recomputed; all values are quoted from the files cited.

## 1. Independently verified results

"Independent" means re-scored by `engine.core` or exact enumeration, as recorded in the team's own files. The moderator did not re-run anything.

| Result | Team | Status | Source |
|---|---|---|---|
| Incumbent c = 0.4641016151377557 stands; no team beat it | both | `status: no_state`, no state saved | `h11-mk-union\verified_s1.json`, `h13-symmetric-codes\verified_s1.json` |
| ψ* (u* = (√(1+2√3)−1)/2) re-scored by engine: max_err 0.464101615137753, spread of 35 cut errors 8.3e-16; `evo/best_state.npy` scores 0.46410161513775494 | h11 | verified | `h11-mk-union\run.log` (controls), `notebook.md` |
| Tψ* = −iψ* with T = D0 D1 P_π, residual 0.0; \|G\| = 48, D8 ⊂ G, 6 coset reps | h11 | verified (exact to 1e-12) | `h11-mk-union\run.log` |
| ψ* fingerprint is the 8 Möbius–Kantor triples (is_MK true) | h11 | verified | `h11-mk-union\run.log` |
| 96-column span W has rank 96; ‖B†B−I‖ = 3.8e-14; in-W evaluator matches engine to 6.7e-15 | h11 | verified numerically | `h11-mk-union\run.log` |
| All 51 endpoints ≥ c − 1e-6 (none below c). Best non-record endpoint 0.4642936377 (full-space release), 8 SLSQP polishes back to 0.4641016151377 with 35 active cuts | h11 | numerical, engine-rescored census | `h11-mk-union\summary.md`, `run.log` |
| Non-MK census states (5), engine-rescored: max_err 0.4807–0.4956 | h11 | verified rescore | `h11-mk-union\run.log` (rescore lines) |
| Binary part of the 13 generators: commute, 8,192 distinct words, min site weight 5, preserved by bare π | h13 | verified (exact) | `h13-symmetric-codes\notebook.md`, `controls.jsonl` |
| No uniform (same at every site) local symplectic map, out of 720, preserves the code under the prescribed reflection. Histogram of preserved generators out of 13: [692, 4, 22, 2, 0 …], so none preserves 4 or more | h13 | verified (exact) | `controls.jsonl` line 1 |
| Exactly one site-dependent lift exists: labels (1,2,4,8) → (8,4,2,1) on even sites and (10,4,2,5) on odd sites | h13 | verified (exact) | `controls.jsonl` line 2 (`even_odd_lifts`), `notebook.md` |

## 2. What each job actually achieved, from its logs

**h11-mk-union**
- Ran `h11_job.py --budget-min 42`. `job_s1.out.json` reports `status: ok`, 2162 s, empty tail. `run.log` ends with "done" at 35.82 min, before the 42-minute deadline.
- Phase 1 scored 3996 seeds in about 9 min.
- Blind Haar calibration inside W went 1.008 → 0.4643.
- Phase 2 L-BFGS produced 51 endpoints. 41 of them fall in the 0.46 bin; the rest are 0.47 (1), 0.48 (4) and 0.49 (5).
- SLSQP polish on 8 endpoints returned to 0.46410161513775 (the record value, 35 active cuts).
- The Phase 3 full-space release gave 0.46429 and 0.46433, all MK fingerprint, not records, and above c.
- 5 non-MK census states were saved (max 0.48–0.50 range). No hit, no `best_state.npy`, no `HIT.md`.
- Net: a negative result. Inside W, every MK-fingerprint endpoint ends at c or at a plateau of 0.4643 to 0.4655 with 3 active cuts that SLSQP polishes back to c.
- Caveat: `summary.md` says "phase final", yet the log shows the P2L and P3 deadlines were not all used. Nothing was run with the optional enlarged W.

**h13-symmetric-codes**
- No job was submitted. There is no `job_s1.json`, `job_s1.out.json` or job log; only `h13.py`, run directly.
- It achieved exact algebraic controls only (see the table). It stopped on the failed mandatory control (no uniform reflection lift) as its plan required.
- No manifest, no numerical search, no state. This is a contradiction in the prescribed action, not evidence about AME.

## 3. Suggestions drawn only from the other team's verified or reproducible findings

**For h11-mk-union (from h13)**
1. `h13-symmetric-codes\controls.jsonl` (`even_odd_lifts`) and `notebook.md`: the code's symmetry under the reflection is site-dependent. The only valid lift is (8,4,2,1) on even sites and (10,4,2,5) on odd sites. h11's images P_σ E use permutations only. Check whether h11's T = D0 D1 P_π (which already has separate D0 and D1 factors, per `run.log`) matches this even/odd structure before enlarging W with further images.
2. `h13-symmetric-codes\notebook.md`: the binary part is preserved by bare π, so permutation-only images are consistent with the code. Any extra local-Clifford images added to W need the even/odd lift, not a uniform one. A uniform lift preserves at most 3 of 13 generators.
3. `controls.jsonl` histogram: a uniform local map preserving 3 of 13 generators exists for 2 of the 720 maps. These are the only "nearly symmetric" uniform candidates for seeds, but this is exploratory, not a result.

**For h13-symmetric-codes (from h11)**
1. `h11-mk-union\run.log` (controls): T = D0 D1 P_π fixes ψ* up to the phase −i with residual 0.0. The reflection symmetry of the record is realised with a diagonal phase factor times a permutation. Test the code against this exact T rather than the prescribed uniform reflection; this may be the source of the contradiction.
2. `h11-mk-union\run.log`: the group G has order 48, contains D8, and the six coset reps are listed. Use these permutations as the "bare π" family to re-run the 720-map enumeration against each rep, rather than the single reflection.
3. `h11-mk-union\summary.md`: record-like endpoints are not informative. Any encoded minimax search should seed from the 5 non-MK census files (`census_1.npy` to `census_5.npy`, engine-rescored 0.4807–0.4956) or from the best non-record endpoint 0.4642936, not from records.

## 4. Duplicated effort and dead ends to stop

- **h11 seeds that return to the record:** pair-sum, colour-mixing and six-image phased seeds in W. Most endpoints are record images (`record True`) or sit on the 0.4643 / 0.4655 3-active-cut plateau. The `endpoints.jsonl` sweep shows no endpoint below c. Stop repeating these seed families.
- **h11 Haar seeds in W:** the blind calibration reached 0.4643, which is just above c. W is well conditioned but does not contain anything below c in this run.
- **h13 uniform reflection lift:** exhaustively refuted (0 of 720, best 3 of 13 generators). Stop searching uniform local symplectic maps.
- **Overlap:** both teams use the same ψ* and the same π/reflection symmetry from the incumbent. h13's unique even/odd lift and h11's T are probably the same fact seen from two sides; reconcile them once instead of both teams rediscovering it.
- **Process gap:** h13 submitted no job, so there is no job-level log to audit. Require a `job_s1.json`/`job_s1.out.json` or an explicit "no job" note.
