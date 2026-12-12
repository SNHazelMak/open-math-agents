# Multi-agent research loop: design

A small AlphaEvolve-style system in which LLM agents evolve search programs, check them against known cases,
critique each other, and improve the system itself between rounds. First target: existence of an AME(8,4) state,
the open step `OpenQuantumProblem35.ame_8_4_open.R1.H1`. The design is generic. Swap the engine, the validation
cases and the role prompts to use it on another constructive existence problem.

## 1. Principles (from the literature survey)

1. **Exact checker first.** The engine measures a number that is 0 exactly when the target object exists
   (sum of squared cut errors); nothing counts without an exact certificate and a Lean proof.
2. **Evolve programs, not answers.** Agents write *strategies* (search programs) with lineage, as in AlphaEvolve and
   FunSearch, so good ideas are reusable and their trajectories comparable.
3. **Generate → verify → critique.** Every round has independent checkers (a skeptic, cases with known answers) before
   results enter the curated report.
4. **Diversity by construction.** Agents register their approach before coding, so the system catches duplicate work.
5. **The system improves itself.** A meta-reviewer each round and the orchestrator every 2 hours edit the
   prompts, rules and tools, based on trajectories and agent outputs.
6. **Bounded cost.** A credit cap on each round, a CPU budget for each agent, and explicit stopping rules.

## 2. Architecture

```mermaid
flowchart TB
  O["Orchestrator (Copilot session)<br/>2-hourly review automation"] -->|launch round N| W
  subgraph W["Workflow ame84-round (cap 3,000 credits)"]
    direction TB
    subgraph P1["Search: 3 agents in parallel"]
      S1[Searcher A] & S2[Searcher B] & S3[Searcher C]
    end
    subgraph P2["Analyze: 2 agents in parallel"]
      St[Structure] & Sk[Skeptic]
    end
    P1 --> P2 --> C{"(8,4) hit?"}
    C -->|yes| Ce[Certifier]
    C -->|no| M
    Ce --> M[Meta-reviewer]
  end
  W <--> F[("Shared workspace<br/>engine/ strategies/ runs/ leaderboard.jsonl<br/>notes/ REPORT.md")]
  F --> O
  O -->|sync + push| G[(git: research/ame84)]
```

At most 3 agents run concurrently; a round uses 6 agents (7 when there is a hit). Each searcher gets about 12
CPU-minutes, with 4 BLAS threads per run.

**Models and cost.**
- Searchers run at high reasoning effort, about 300 credits each.
- Each searcher in a round uses a different model (Claude Opus 5.5, GPT-6.2 Sol, Gemini 4 Neon) for diversity;
  `engine.progress` compares results by model.
- The structure, skeptic and meta-reviewer agents run at medium effort.
- Each round is capped at 3,000 credits. Round 2 hit a 1,000 cap before its analysis ran.

**Resume safety.** The workflow snapshots the role prompts in a journaled step at the start of each round. Otherwise,
an edit made mid-round changes the prompt text, saved agent results no longer match it, and a resume re-runs
already-finished agents. That happened in round 2 and cost about 400 credits.

**Long-run lane.** Search agents are about reasoning; long compute should not cost credits.
- Searchers get about 30 CPU-minutes in-round.
- They can also submit up to 3 jobs per round (at most 6 hours each) of their *validated* strategy file to
  `queue/` with `py -m engine.longrun submit ...`. The file is snapshotted at submission.
- Three detached workers (`py -m engine.longrun work --threads 3`, 9 of the 16 cores) run the jobs
  between and during rounds, writing to the same leaderboard as agent `longrun:<label>`.
- A long-run (8,4) hit writes `notes/HIT_FROM_LONGRUN.txt`.
- The orchestrator checks worker health and the queue every 2 hours.
- Added after the round-4 stall: every best (8,4) run had been cut off by its time limit, not stopped at a true
  floor, while the machine sat idle about 75% of the time.

## 3. Components

| Path | Role |
|---|---|
| `engine/core.py` | Problem definition: the 35 4|4 cuts, the polar projection, the per-cut error, the `VALIDATION` and `CALIBRATION` cases |
| `engine/runner.py` | Runs one strategy and records the trajectory (`runs/<stamp>_<name>/traj_*.jsonl`), the state (`state_*.npy`) and a leaderboard row |
| `engine/report.py` | Validation status tied to the strategy file's hash, the (8,4) leaderboard, trajectory shapes |
| `engine/similarity.py` | Duplicate-work detection: approach claims plus code-shingle similarity |
| `engine/progress.py` | How close the best state is, the stopping rules S1–S5, and a recommendation |
| `strategies/*.py` | Agent-written search programs (`NAME`, `PARENT`, `IDEA`, `search()`) |
| `agents/*.md` | Role prompts, read from disk each round so reviews can edit them |
| `orchestrator/ame84-round.js` | The workflow body (phases Search → Analyze → Certify → Meta-review) |
| `notes/` | Append-only signed logs: `findings`, `dead_ends`, `meta_reviews`, `claims.jsonl`, `rounds.jsonl` |
| `REPORT.md` | Curated summary for humans, rewritten by the meta-reviewer each round |

## 4. Roles

| Agent | Input | Output | Guardrails |
|---|---|---|---|
| Searcher ×3 | An assigned direction, the notes, the report | One new strategy file, its validation, calibration and (8,4) runs, notes entries | Registers its claim before coding, stays in its approach family, no special-casing of validation instances, CPU budget |
| Structure | Saved states | Symmetries, LU classes, where the residual error sits, ansatz suggestions | About 8 minutes of compute, cost estimated before any heavy computation |
| Skeptic | New strategies, notes | Bugs, metric gaming, overclaims, duplicate work, budget overruns | Independent recomputation (mpmath) |
| Certifier | A numerical hit | Polished state, exact algebraic form, verification script | Never claims existence without an exact check |
| Meta-reviewer | Everything above, plus progress | Edits to the system, an updated `REPORT.md`, 3 next directions in distinct families | Changes logged; no data deleted |
| Orchestrator | Workflow results, trajectories | Changes at the system level, round launches, repo sync, user updates | Follows the stopping rules; asks the user on budget questions |

## 5. Trust ladder

A result climbs these rungs. Only the last two can support any claim, and the final claim needs human review.

1. **Ran:** recorded through the runner.
2. **Validated:** the same file hash passes the known cases. It must find AME(5,2), (6,2), (4,3), (4,4) and (6,4),
   and must report no hit for (4,2), (7,2), (8,2) and (8,3), also with `--no-seed`.
3. **Calibrated:** the strategy solves AME(8,5), which exists and has the same 35-cut geometry (AME(4,6) is informational only).
4. **Numerical hit:** max_err < 1e-9 on (8,4).
5. **Independently rechecked:** by the skeptic in mpmath, plus a check that the hit is not stabilizer-equivalent.
6. **Exact certificate:** an algebraic state, checked in exact arithmetic.
7. **Lean proof:** of `R1.H1`, submitted to lefttosolve, then human review of the statement.

## 6. How close are we? (`py -m engine.progress`)

- **max_err:** the worst cut's distance from maximally mixed. It is 0 exactly for an AME state. A random state
  scores about 1.0, and real hits collapse to about 1e-13 with fast quadratic convergence under Levenberg–Marquardt
  polishing.
- **Sum of squared cut errors:** about $\tfrac12 A_4$ for near-3-uniform states. This measures what is actually left
  to remove.
- **Caveat:** neither number is a probability of existence. A residual that stalls at 0.65 does not show that the
  object is "65% absent". The informative signals are:
  - (a) the gap to the floors of known-nonexistent cases (AME(8,2) stalls near 0.70);
  - (b) whether calibrated methods from many different approach families all stall at a positive floor;
  - (c) the trajectory shape. Real solutions show a sudden collapse, not a slow creep.

## 7. When to stop (rules S1–S5, set in `engine/progress.py`)

| Rule | Condition | Action |
|---|---|---|
| S1 success | Any (8,4) numerical hit | Stop searching; run the certifier, then Lean; human review before any claim |
| S5 budget | Total credits ≥ the user's budget | Stop; finalise `REPORT.md` |
| S2 + S3 + S4 | At least 3 rounds with < 10% improvement, **and** at least 5 approach families × 3 runs each, **and** some family solves AME(8,5) | **Pivot:** the numerical evidence is against existence. Stop searching and move to a non-existence track (SDP or polynomial-optimisation certificates), or write up the negative results |
| S2 without S3 + S4 | Best error < 10% better for 3 consecutive rounds | **Pause and review:** notify the user and launch no round. A stall reviewer (`agents/stall_review.md`) reviews each lineage's math and the harness, writing `notes/stall_review_rN.md`. The orchestrator applies the changes, then resumes. |
| otherwise | | Continue |

A pivot is not a disproof. Proving non-existence needs a certificate (for example an infeasible SDP relaxation
of the quantum weight enumerators that goes beyond the shadow inequalities), which is a different engine.

## 8. Self-improvement loop

- **Each round:** the meta-reviewer reads the trajectories (restart counts, the time to the best value, whether runs
  converged or hit the time limit), the skeptic's audit and the duplicate-work report. It edits role prompts, rules,
  report metrics and validation cases, and logs every change in `notes/meta_reviews.md`.
- **Every 2 hours:** the orchestrator reviews across rounds (credit efficiency, the workflow code, agent count),
  applies the stopping rules, launches the next round, and syncs to git.
- **Examples so far:**
  - Validation is now tied to the file hash.
  - AME(4,4), AME(8,2) and AME(8,3) were added as validation cases. AME(4,6) was the first calibration case, but
    24 runs never solved it, so after the round-4 stall review it became informational and AME(8,5) the gate.
  - After the round-4 stall: the 14 README rules were consolidated into 6, the `--no-seed` validation flag and the
    "non-existence" approach family were added, plus the long-run lane, a scripted basin sampler, and searchers
    assigned to models by fit.
  - CPU time is counted across threads.
  - Restart and convergence reporting is required.
  - Approach claims and duplicate detection were added after two round-1 searchers converged on the same method.

## 9. Known failure modes and the mitigation for each

| Failure | Mitigation |
|---|---|
| Duplicate approaches | `claims.jsonl`, `similarity.py`, distinct taxonomy families for each round |
| Overclaims in notes | Skeptic audit; rule 6 (restart counts and convergence status) |
| Gaming validation | Validation tied to the file hash, fresh seeds, the skeptic reads the code |
| Glassy landscape from random starts | Structured seeds and subspaces; calibration to tell real progress from luck |
| Mistranslated formal target | The Lean statement is pinned to the upstream declaration; a human reviews it |
| Runaway cost | Credit cap per round, cadence, stopping rules |

## 10. Running it

```powershell
cd research\ame84            # or the live work dir
py -m engine.runner strategies\ap_polar.py --validate --budget 20 --seeds 2
py -m engine.runner strategies\r1s3.py --calibrate --budget 30
py -m engine.runner strategies\r1s3.py --n 8 --d 4 --seeds 2 --budget 150
py -m engine.report; py -m engine.progress; py -m engine.similarity
```

To run a round, call the `ame84-round` workflow (source in `orchestrator/ame84-round.js`) with
`{ round, work, directions[3] }` and `limits.maxAiCredits`. Requires numpy, scipy and mpmath (threadpoolctl is optional).






## 11. Architecture v2 (2026-12-10): AlphaEvolve islands + Aletheia proof track

Chosen from the user's Tier S survey. Rounds of large searcher agents are paused, and two lanes replace them:

- **Program evolution** (`engine/evo.py`, workflow `ame84-evolve`, prompt `agents/mutator.md`):
  - **Islands:** four, seeded from validated programs: deform (r6s1), nearoa (r4s3), halfcut (r5s1), phasepoly (r5s3).
  - **Mutations:** cheap models at low effort make one-shot edits (pilot 1 measured about 0.7 credits each).
  - **Gate:** no seeds allowed. A candidate must solve AME(4,4) and AME(6,4) and report no hit on AME(8,3).
  - **Fitness:** the max_err of one 180 s (8,4) run.
  - **Warm vs cold:** deform and nearoa (exploitation) warm-start from the shared best state `evo/best_state.npy`
    through `problem.init_state` (rule W), and a winner replaces that state. Halfcut and phasepoly stay cold
    (exploration).
  - **Migration:** every 25 evaluations, the best program migrates to the weakest island.
  - **Noise:** measured by replicate evaluations (`py -m engine.evo noise`).
  - **Throughput:** limited by CPU (4 workers × 2 threads), not credits.
- **Aletheia proof track** (workflow `ame84-aletheia`): a generator (Claude Opus 5.5, high effort), an adversarial
  verifier (GPT-6.2 Sol, high effort, re-runs the scripts), and a reviser (Claude Opus 5.5, medium effort). Honest
  failure is an acceptable outcome. Output goes to `notes/aletheia/<slug>/`.
- **Lessons:**
  - A cold, short fitness cannot see deep basins. Under the fixed protocol, r6s1's program scores 0.752 while its
    best state is 0.5059, hence the warm islands.
  - `AME_NO_FALLBACK` silently disabled checkpoint loaders.
  - Never kill `engine.evo` processes by pattern: that also killed the workflow's wait step.
  - Do not register workflows while a run is active.

### Two-hour restart pilot (2026-12-11)

`orchestrator/ame84-tier-s.js` runs the proof and search lanes under **one** workflow credit meter.
The session automation checks hits, active runs, cumulative spend and stalls before starting another
generation. The 6,000-credit pilot includes roughly 2,500 spent before transfer; it is not a per-run
allowance. `lanes` can be `proof`, `search` or `both`. A revision goes back to an independent verifier.

For search, `engine.cold_pilot` keeps the legacy queue and best state untouched. It starts two separate
populations from r4s2 (graph) and r6s2 (block supports), gates the baselines and mutants, and selects
parents by the median of three 180-second cold trials on seeds 777-779. Up to six single-threaded target
trials run at once. Results live in `evo/cold/<island>/<run-id>/result.json` (or `baseline/`); the
`best` field is a single state, **not** the median program score. Inspect `HIT-*.json` for individual
candidates even if a later trial failed. A known-negative gate case must not crash or return NaN.

**Round size (2026-12-11 21:15).** One search round = one workflow generation of `candidates`
mutations per island (default 4) with distinct focus areas, parents drawn from the best two
programs (`cold_pilot prepare --rank`). The lane stops after `stop_after_flat` generations without
beating `incumbent`. Ceilings: 60 credits per search generation, 2,500 per proof cycle.

### Quantum Agents-style team trial (2026-12-11 22:00)

`orchestrator/ame84-teams.js` replaces the cold islands as the search approach after they stalled.
Three teams with distinct mechanisms and models work in `teams/<run>/<team>/`, with notebooks and a
single best state each. After every session, `engine.teams verify` re-scores each state with
`engine.core`, snapshots it (`verified_s<k>.npy/.json`) and flags hits; `share` copies the best
verified snapshot to `shared_best.npy`, the only cross-team state. A moderator writes
`conference_s<k>.md` between sessions. The proof lane can run concurrently as a separate
`ame84-tier-s` run (`lanes = proof`, `drafter` selectable): at most one active run per lane, and no
workflow registration while any run is active.
