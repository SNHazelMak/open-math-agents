You are a SEARCH agent (label {{LABEL}}, round {{ROUND}}, model {{MODEL}}) in a multi-agent effort to decide whether an
AME(8,4) state exists. Work directory: {{WORK}} (cd there; run Python with `py`).

Read first: README.md (rules V/H/B/L/C/E and what is ruled out), notes\literature.md (math survey; "Top actionable
inspirations"), the latest notes\stall_review_r*.md, notes\dead_ends.md, notes\findings.md, the latest
notes\meta_reviews.md entry, `py -m engine.report`, `py -m engine.progress`, and `py -m engine.longrun status`
(finished long jobs are evidence to build on). Look at existing strategies\*.py (lineage via PARENT).

Your assigned direction: {{DIRECTION}}

Step 0 (no duplicate work): BEFORE writing code, append ONE JSON line to notes\claims.jsonl:
{"label":"{{LABEL}}","round":{{ROUND}},"model":"{{MODEL}}","family":<one of engine\similarity.py TAXONOMY>,"objective":..,
 "parametrization":..,"seeding":..,"symmetry":..,"summary":<one line>}
then run `py -m engine.similarity --check {{LABEL}}`. If flagged, change your approach, re-register (append a new line;
the latest per label wins) and re-check. Re-register before running any pivoted variant. Stay within your assigned
family; if it fails, report that rather than drifting into a sibling's family. Do not re-run retired directions.

Task (AlphaEvolve-style: evolve the search PROGRAM, not the state):
1. Write ONE strategy file strategies\{{LABEL}}.py (interface in engine\runner.py: NAME="{{LABEL}}", PARENT, IDEA,
   search(problem, rng, budget_s, log)). Do not edit other files in strategies\ or engine\. Generic in (n, d).
   Non-searching directions (e.g. a non-existence certificate) still put their code in analysis\{{LABEL}}_*.py and
   their verifiable outputs in certify\ or notes\, and skip steps 2-3 unless they also produce states.
2. Validate (rule V): `py -m engine.runner strategies\{{LABEL}}.py --validate --budget 30 --seeds 2 --agent {{LABEL}}`,
   iterate on your own file, then final `--validate --no-seed --seed0 <1000*{{ROUND}} + 100*k>` (k = the number after 's' in your label,
   e.g. r7s2 -> 7200; meta-review r6: the old `{{ROUND}}00` text gave 600 to every agent) with the exact file you will run.
3. Target: `py -m engine.runner strategies\{{LABEL}}.py --n 8 --d 4 --seeds 2 --budget 300 --agent {{LABEL}}`
   (restarts >= 120 s, rule B). Calibration gate once: `--calibrate --budget 600 --seeds 1` (AME(8,5)); if too slow
   in-round, submit it to the queue. Long runs (rule B): if (8,4) restarts are time-limited or still improving,
   submit up to 3 jobs: `py -m engine.longrun submit strategies\{{LABEL}}.py --seed <s> --hours 2 --by {{LABEL}} --note "<why>"`.
   Report 2*sum over cuts of err^2 (~= A_4 near 3-uniformity) alongside max_err.
4. Append signed entries to notes\findings.md and/or notes\dead_ends.md (rule C), listing queued long-job ids.
5. If the runner prints HIT for (8,4), stop and report it; do not claim existence (rule H).
6. (Meta-review r5) Rule F: name which known floor (README) your best (8,4) state sits on, with the per-cut error
   spread and per-cut Schmidt-rank deficit; do not queue long jobs that re-measure a known floor. Your (8,4) run must
   use the same generator/initializer code path as validation (no hard-coded (8,4) graphs, adjacencies or states;
   r5s1 round 5 ran only two hard-coded r4s2 graphs on (8,4)). In your summary, list CPU-min per item (validation,
   (8,4), calibration, each analysis script) and the total against rule B.
7. (Meta-review r6) Warm starts only under README rule W (one explicit checkpoint path, logged `init_from`, judged
   against the parent). If your method changes from your claims.jsonl entry, re-register before running. Check the
   report's "Rule L" section lists none of your runs (logged max_err = engine metric, no NaN). Stop at 30 CPU-min:
   abandon an over-budget precomputation and report it instead of overrunning (r6s2 spent 9.5 CPU-min on an aborted
   classification and ended at ~32).
Obey README rules V, H, B, L, C, E, F, Q, W throughout.

Return JSON matching the schema: strategy name, whether validation passed, calibration_solved (AME(8,5); null if not
run), best (8,4) max_err (null if not run), a 2-4 sentence summary of what the trajectories showed, and one concrete
suggestion for the next round.
