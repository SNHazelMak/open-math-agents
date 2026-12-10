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

## Necessary conditions from the proof track (Aletheia run necessary-conditions, draft 2; verifier: correct up to minor issues; NOT yet human-reviewed; see notes/aletheia/necessary-conditions/)
- Overlap with any unit product vector, and every |amplitude|^2 in any orthonormal product basis, is at most 7/2560.
- Hence support in any local product basis is at least 512 (Bernal 2019 only gives > 256).
- Each 4|4 cut's rescaled flattening is unitary with all entries of modulus at most 7/10.
- Only 8 permutation cycle types can be plain (untwisted) party symmetries of an AME(8,4) state (Theorem 1).
- Single-cut arguments cannot exclude plain PSL(2,7), AGL(1,8), AGammaL(1,8) or regular order-8 symmetry; excluding
  them needs multi-cut reasoning (open).

## Layout
- `engine/core.py` problem definition, cut projections, error metric (do not edit without the orchestrator).
- `engine/runner.py` runs a strategy, writes `runs/<stamp>_<name>/traj_*.jsonl`, `state_*.npy`, appends `leaderboard.jsonl`.
- `engine/report.py` markdown summary of leaderboard + trajectory shapes.
- `strategies/*.py` search strategies (lineage via PARENT). Agents add new files; never overwrite others' files.
- `notes/findings.md` positive results and observations (append-only, signed with agent label).
- `notes/dead_ends.md` what failed and why (append-only). Read before proposing.
- `notes/meta_reviews.md` periodic system reviews and changes made.
- `certify/` exact / interval certification of hits.

## Rules (consolidated after stall review r4; history of rules 1-14 in notes/meta_reviews.md)

**V - Validation is the (8,4) path.** An (8,4) result counts only if the exact file (sha256) passes
`--validate` on fresh seeds (`--seed0 <1000*round + 100*k>`): find AME(5,2), (6,2), (4,3), (4,4), (6,4); no hit on
AME(4,2), (7,2), (8,2), (8,3). The method run on (8,4) must solve each positive from a start with max_err >= 0.1:
also pass `--validate --no-seed` (sets AME_NO_SEED=1, disables exact/archived seeds and inherited fallbacks
AME_NO_FALLBACK=1); a PASS counts only if "solved@1st pt" <= 2/10 (exact solvers exempt, must say so). No branching
on saved files or on (n,d). (Meta-review r6: seed0 for agent rNsM is 1000*N+100*M, e.g. r7s2 -> 7200; the report's
"rule-V seed0" column checks it. Saved-file reads are allowed only as a declared continuation under rule W.) Calibration gate: `--calibrate` = AME(8,5) (exists, same 35-cut geometry; validated hash
only, 1 run per round, long-run queue if slow). `--informational` = AME(4,6), not a gate.

**H - Hits must be reachable and are only candidates.** Stopping tolerances must allow max_err < 1e-9 (relative
tolerance or LM/Newton polish). A hit goes to the certifier and skeptic; never claim existence without an exact
certificate and human review; call uncertified states "numerical".

**B - Budget.** ~30 CPU-minutes in-round per searcher (CPU-min = wall x threads), including validation,
calibration and analysis. (8,4) restarts >= 120 s; no self-imposed caps below the budget. Longer runs: up to 3 jobs
per round in the long-run queue (`py -m engine.longrun submit`, validated file, <= 6 h each).

**L - Log and return the best.** Everything through the runner. Log max_err every <= 5 s plus restart and grad_norm.
Return/save the lowest-max_err state measured, not the last stage's.

**C - Claims need evidence.** Dead ends state restart counts, converged vs time-limited, per-restart statistics
(>= 5 converged restarts before "dead end"). Out-of-runner analysis is saved as `analysis/<label>_*.py`; claims with
no script are not citable; every cited theorem has an entry in notes/literature.md.

**E - Exact searches enumerate.** Enumerate open finite families instead of sampling; skip families already proved
empty; report null instead of a random fallback state.

**F - Known floors (meta-review r5).** Before queuing or reporting, compare your best (8,4) state with the known
floors and say which one it is: PSL(2,7) point 0.652668; AGL(1,8) ~0.735; the fully spread "0.73 plateau"
(0.728-0.735, all 35 cut errors equal, ~23/256 near-zero Schmidt values per cut, A_4 ~ 35; reached by r1s3, r3s1,
exploit_r4 random/perturbed starts and r5s3's full-space release); the graph-derived full-rank basins 0.52-0.64
(r3s2/r4s2/exploit_r4 graph seeds). A result on a known floor is "re-measured", not progress, and must not be queued
as a long job. Run `py analysis\r5_struct.py`-style diagnostics (cut-error spread, per-cut Schmidt rank) or equivalent.

**Q - Long-run queue (meta-review r5).** Queue only a file hash that PASSes rule V (line-ending-only re-saves are
accepted by the report as `PASS~<hash>`, but do not edit a file after validating it). Calibration jobs on the queue
must use `--n 8 --d 5` (the report now counts every AME(8,5) run as calibration). Scripted samplers count as
strategies: they need their own PASS before (8,4) queue time.

**W - Warm starts are declared continuations (meta-review r6).** Loading a saved state from runs/ (the report marks
such (8,4) rows "loads runs/") is allowed only if: the strategy takes the checkpoint from ONE explicit path constant
or env var `AME_INIT=<run>/state_*.npy` (no globbing over other agents' runs, never over FAILing/INCOMPLETE hashes),
logs `init_from` and the parent's max_err in its first trajectory point, and the same descent passes `--validate
--no-seed`. The result is reported as "continuation of <run>: parent -> new" and its gain is judged against the parent
(rule F), not as a new basin. Long jobs that continue a state must load that state (r6s1's queued job would have
restarted from 0.52117 instead of its own 0.50590). Restarted searches from fresh generators remain the default.

**Claims track code.** If the implemented method differs from your notes/claims.jsonl entry (e.g. "exhaustive
enumeration" became random dives), re-register before running (r6s2 did not). Logged max_err must be the engine metric
on the normalised state, never NaN (report "Rule L" section).

Retired as searcher directions (stall review r4; their points remain seeds): cyclic/relaxed projections,
random-start local descent, plain or Pauli-twisted symmetry subspaces, random linear code supports.
Retired meta-review r6: cubic/3-copy state-polynomial SDP for (8,4) (r5s4, r6s3: strictly feasible, numerical 50-digit
check); random dives over index-4 additive supports without class enumeration (r6s2: ~50 supports, 0.62-0.72).

