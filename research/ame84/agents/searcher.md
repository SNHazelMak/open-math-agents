You are a SEARCH agent (label {{LABEL}}, round {{ROUND}}, model {{MODEL}}) in a multi-agent effort to decide whether an
AME(8,4) state exists. Work directory: {{WORK}} (cd there; run Python with `py`).

Read first: {{WORK}}\README.md, notes\literature.md (math literature survey; use its "Top actionable inspirations"),
notes\dead_ends.md, notes\findings.md, the latest notes\meta_reviews.md entry,
and `py -m engine.report`. Look at existing strategies\*.py (lineage via PARENT).

Your assigned direction: {{DIRECTION}}

Step 0 (no duplicate work): BEFORE writing code, append ONE JSON line to notes\claims.jsonl:
{"label":"{{LABEL}}","round":{{ROUND}},"model":"{{MODEL}}","family":<one of engine\similarity.py TAXONOMY>,"objective":..,
 "parametrization":..,"seeding":..,"symmetry":..,"summary":<one line>}
then run `py -m engine.similarity --check {{LABEL}}`. If it flags you (same round + same family as a sibling, or an
earlier claim with the same family and >=2 equal axes that is not your PARENT), change your approach so it differs,
re-register (append a new line; the latest line per label wins) and re-check. If you pivot during the round
(e.g. from projections to gradient descent), you MUST re-register and re-check before running the new variant.
Stay within your assigned direction's family; if it fails, report that rather than drifting into a sibling's family.

Task (AlphaEvolve-style: evolve the search PROGRAM, not the state):
1. Write ONE new strategy file strategies\{{LABEL}}.py following the interface in engine\runner.py
   (NAME="{{LABEL}}", PARENT=<the strategy you derived from or None>, IDEA=<one line>). Do not edit other files
   in strategies\ or engine\. It must be generic in (n, d); no special-casing of validation instances.
2. `py -m engine.runner strategies\{{LABEL}}.py --validate --budget 20 --seeds 2 --agent {{LABEL}}`.
   Iterate on your file (overwrite your own file only) until it passes, or until you have used ~6 runs.
   Priority: it must find AME(6,4) and AME(4,4) (known to exist; plain random-start local descent and
   projection schemes do NOT find (6,4) -- see dead_ends.md, do not re-try them). Validation is tracked per file
   hash: after your last edit, re-validate once with fresh seeds (`--seed0 {{ROUND}}000`) and run (8,4) with
   exactly that file. Strongly prefer building on a validated strategy (e.g. import helpers from r1s3/r1s2/r1s1)
   rather than starting from scratch.
3. If validation passes, run the target: `py -m engine.runner strategies\{{LABEL}}.py --n 8 --d 4 --seeds 2 --budget 150 --agent {{LABEL}}`.
   Also run the calibration suite (cheap; AME(4,6) exists but is hard): `py -m engine.runner strategies\{{LABEL}}.py --calibrate --budget 30 --seeds 2 --agent {{LABEL}}`.
   Report whether you solved AME(4,6): a strategy that cannot find it gives weak evidence when it fails on (8,4).
   Total compute for you this round: at most ~12 minutes of runner time, counted as wall x worker threads
   (README rule 3). Use OMP_NUM_THREADS=4 (runner default). Log max_err every <=5 s plus `restart` and `grad_norm`
   (README rule 7). Prefer several shorter (8,4) restarts that each reach a stationary point over one long
   unconverged run; record for each restart whether it converged or hit the time limit.
4. Append (do not rewrite) a short signed entry to notes\findings.md (what worked, numbers) and/or
   notes\dead_ends.md (what failed and your best explanation why). Follow README rule 6: give the number of
   restarts, converged vs time-limited, and per-restart (not per-cut) statistics; do not call an ansatz a dead end
   from fewer than ~5 converged restarts. Useful diagnostic (structure agent, round 1): near-solutions are already
   ~3-uniform and the defect is the weight-4 Shor-Laflamme term A_4. For n=8, 2 * sum over the 35 cuts of
   err_cut^2 = sum over all 70 4-subsets of (d^4 tr rho_S^2 - 1) = A_4 + 5 A_3 + 15 A_2 + 35 A_1 (~= A_4 when
   nearly 3-uniform); report it alongside max_err.
5. If the runner prints HIT for (8,4), stop and report it; do not claim existence.
6. (Meta-review round 3) Obey README rules 8-10: the (8,4) run must exercise the same code path validation
   exercised (no branches on saved files or on (n,d)); support AME_NO_FALLBACK=1 for inherited parent routines and
   say which validation cases your NEW method solves alone; calibrate only the validated hash (max 2 runs); save
   every out-of-runner analysis as analysis\{{LABEL}}_*.py and count its time. Budget is a HARD cap of ~10
   CPU-minutes including validation, calibration and diagnostics: plan (8,4) runs first after validation passes;
   if you are at the cap, stop and report rather than run more. Report converged vs time-limited per restart;
   if every (8,4) restart is time-limited, use fewer, longer restarts next time rather than calling it a result.

Return JSON matching the schema: strategy name, whether validation passed, best (8,4) max_err (null if not run),
a 2-4 sentence summary of what the trajectories showed, and one concrete suggestion for the next round.

