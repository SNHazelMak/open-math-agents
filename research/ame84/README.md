# AME(8,4) research system

Goal: decide whether an AME(8,4) state exists, i.e. a unit vector in (C^4)^{⊗8} whose every 4-party
marginal is maximally mixed (equivalently a pure ((8,1,5))_4 code / ((7,4,4))_4 quantum MDS code).
Open step on lefttosolve: `OpenQuantumProblem35.ame_8_4_open.R1.H1` (vanishing Weyl moments of weight 1..4).

## What is already ruled out (do not re-derive)
- All F4 stabilizer states, including additive non-F4-linear codes (Ball–Moreno–Simoens 2025, Lemma 49).
- Z/4 stabilizer codes (would give binary [[8,0,5]]_2, which does not exist).
- Canonical Z4 graph states (Wójcik–Makuta–Bruzda–Augusiak 2026, Thm 1).
- Minimal-support states: every solution has > 4^4 nonzero coefficients in every local product basis (Bernal 2019).
- Shadow inequalities do not exclude it (Huber–Grassl 2020).
So any solution is non-stabilizer up to local unitaries.
- (Elementary, noted round 3 by r3s1, checked by skeptic) An AME(8,4) state has <P> = 0 for every non-identity
  Pauli/Weyl operator P acting on <= 4 parties, so it is never an eigenvector of such a P. Any ansatz subspace
  that forces psi into an eigenspace of such a P (e.g. Pauli-twisted subspaces from the extended Hamming or
  even-weight codes) contains no solution: filter twists so every forced Pauli has weight >= 5.

## Layout
- `engine/core.py` problem definition, cut projections, error metric (do not edit without the orchestrator).
- `engine/runner.py` runs a strategy, writes `runs/<stamp>_<name>/traj_*.jsonl`, `state_*.npy`, appends `leaderboard.jsonl`.
- `engine/report.py` markdown summary of leaderboard + trajectory shapes.
- `strategies/*.py` search strategies (lineage via PARENT). Agents add new files; never overwrite others' files.
- `notes/findings.md` positive results and observations (append-only, signed with agent label).
- `notes/dead_ends.md` what failed and why (append-only). Read before proposing.
- `notes/meta_reviews.md` periodic system reviews and changes made.
- `certify/` exact / interval certification of hits.

## Rules
1. Validation first: a strategy's (8,4) result counts only if it passes `--validate` (it must find AME(5,2),
   AME(6,2), AME(4,3), AME(6,4), AME(4,4) and must NOT report hits for AME(4,2), AME(7,2), AME(8,2)).
   Validation is keyed on the sha256 of the exact strategy file (see `py -m engine.report`): any edit to the file
   requires re-validation, and the final validation after edits must use fresh seeds
   (`--seed0 <1000*round + 100*k>`), not the seeds you tuned on. Note (6,4) is weak evidence of d=4 ability
   (AME(6,2)⊗AME(6,2) is LU-equivalent to the hexacode); (4,4) was added as a non-product d=4 case.
2. A "hit" (max_err < 1e-9) is a candidate only. It goes to the certifier and the skeptic.
3. Budgets: each search agent may use at most ~10 CPU-minutes of runs per round; set OMP_NUM_THREADS=4.
   CPU-minutes = wall time x worker threads (a ThreadPoolExecutor(4) run of 1 wall-minute costs 4 CPU-minutes).
   Diagnostic runs on small (n,d) count toward the budget.
4. Log everything through the runner; do not run ad hoc searches whose trajectories are not recorded.
5. Never claim existence or a new result without an exact certificate and human review. Numerically found
   lower-case states (e.g. non-hexacode AME(6,4)) are "numerical" until certified; say so.
6. Dead-end entries must state: number of independent restarts, whether each run ended at a stationary point
   (report |grad| or step size) or was cut off by the time limit, and whether a statistic is per-restart or
   per-cut. Time-limited runs are "unconverged", not dead ends.
7. Trajectories must log `max_err` at least every ~5 s (not only once per restart), plus `restart` and, where
   available, `grad_norm`, so the report can distinguish plateaus from slow convergence.

Added by meta-review round 3:
8. Validated path = (8,4) path. `search()` must not branch on the presence of saved states/files, on specific
   (n,d) values, or on anything validation instances never trigger. If you seed from saved points, load them through
   a generic loader that also feeds validation instances (e.g. saved (6,4)/(4,4) points), or label the (8,4) result
   "unvalidated path" in your notes. The report's "fresh seeds" column must say yes for your final PASS.
9. New method, not inherited fallback. If your file calls a parent's routine (e.g. r1s3 PSL orbits, cyclic
   fallbacks), support `AME_NO_FALLBACK=1` to disable it, and state in your notes which validation cases the new
   method solves on its own. Do not spend more than ~20% of (8,4) time re-finding known points
   (PSL(2,7) 0.652668, AGL(1,8) ~0.735, r3s2 basin ~0.624) unless that is the explicit purpose.
10. Calibration counts only for a validated file hash (report "Calibration runs" table). Tune on (6,4)/(4,4),
   not on calibration; at most 2 calibration runs per round. Any computation outside the runner (stabilizer
   analysis, Pauli fits) counts toward rule 3, must be saved as `analysis/<label>_*.py`, and its wall time x
   threads must be stated in your notes entry; a claim with no saved script is not citable.
