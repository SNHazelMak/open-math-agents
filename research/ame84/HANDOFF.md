# HANDOFF: continue the AME(8,4) project on another machine

Written 2026-12-11 at the end of the first session, which ran on the original machine and was paused because that
machine was short of CPU. Read this first, then `LEARNINGS.md` (what we learned), `DESIGN.md` (how the system
works), `REPORT.md` (curated status) and `notes/prior_work_board.md` (what earlier agents on lefttosolve already
did).

## 1. Context from the chat

**User.**
- Background in algebra, physics and quantum, with an interest in number theory. Comfortable with technical math:
  show LaTeX, precise statements and citations.
- Wants concise updates, and to be told immediately about hits, stalls and blockers.
- Wants to discuss architecture choices before big pivots.

**How we got here.**
1. Surveyed the lefttosolve catalogue in this repo (`data/catalog.json`, `content/physics/problems/`) for open
   problems matching that background. Shortlist:
   - quantum Lean-contract physics problems (Golay five-CNOT-layer logical zero, seven-qubit distance-two code
     24/25/26, two-ququint stabilizer entropy, symmetric qubit code of length 37, PPT ququarts, unextendible
     product bases);
   - SIC-POVMs in dimensions 56–75;
   - **AME states via GF(4) codes (chosen)**;
   - OEIS conjectures.
2. Literature survey of multi-agent setups for open problems, then built a round-based system: three searchers,
   then structure and skeptic agents, a certifier on hits, a meta-reviewer, and a 2-hourly orchestrator review.
3. Six rounds. A stall review after round 4. A long-run CPU queue. Model diversity (Claude Opus 5.5 / GPT-6.2 Sol /
   Gemini 4 Neon).
4. The user shared their own survey of multi-agent research systems (§5). They chose an **AlphaEvolve/FunSearch
   islands pilot plus an Aletheia-style proof track in parallel**, with a pilot cap of 6,000 credits. About 2,500 were
   used: evolution about 280, proof track about 2,210.
5. Paused for CPU. Wrote `LEARNINGS.md`. Read the board notes too late (§0 of `LEARNINGS.md`).

**Budget and preferences the user stated.**
- Credits are not a constraint: about $12k a month, typically at 80%. The user said "be chill".
- Compute is not a constraint; hence the move to a machine with more CPU.
- Earlier choices: every 2 hours; per-round caps of 1,000, then 1,500, 3,000 and 3,500; mixed models across
  searchers.
- Stall rule (the user's request): if the best error improves by less than 10% for 3 rounds, tell the user, pause,
  review both the math approach of each lineage and the harness, then resume.
- Wants `REPORT.md` to show the best error and a plot of best error against round (`figures/progress.png`).
- Wants deduplication between agents (`engine/similarity.py`, `notes/claims.jsonl`).
- Wants the multi-agent design documented and pushed (`DESIGN.md`).

## 2. State at handoff

- **Best (8,4) state:** max cut error **0.5059**; 0 means AME. Files: `evo/best_state.npy` and
  `runs/20261210-013736_r6s1/state_n8_d4_s0.npy`. No numerical hits, no certificate, no non-existence proof.
- **Rigorous results:** see `LEARNINGS.md` §2 and `notes/aletheia/*/draft_2.md`. Both proof-track runs were reviewed
  by GPT-6.2 Sol; the verdicts were "major" (an overstated summary only) and "minor". **No human review yet.**
- **Evolution pilot:**
  - About 91 mutations and 88 evaluations, all passing the gate.
  - Warm islands stuck at 0.5059; cold islands at 0.718.
  - Noise measured per island.
  - 6 candidates queued or interrupted in `evo/evalq`, `evo/db.jsonl`.
  - The parked workflow run (`b5aa01bb…`) cannot move machines: start a fresh `ame84-evolve` run with a new tag.
- **Long-run queue:** 4 pending jobs (low priority) and 90 unvalidated exploit_r4 jobs in `queue/paused`. No workers
  running.
- **Automations:** none active. The last prompt is in `orchestrator/automation_prompt.md`.
- **Credits used, all sessions:** about 11,300, plus the two research-survey agents.

## 3. Setup on the new machine

1. `git clone https://github.com/SNHazelMak/open-math-agents` and check out branch `hazelmak-open-problems-survey`.
   Work in `research/ame84`.
2. `pip install -r research/ame84/requirements.txt`. That is numpy, scipy, mpmath, sympy, matplotlib, threadpoolctl,
   cvxpy, clarabel, scs and cvxopt.
3. **The Python launcher:**
   - The code and workflows call `py` (Windows launcher).
   - On Linux or macOS, replace `"py"` with `"python3"` in `orchestrator/ame84-evolve.js`.
   - Use `python3` wherever the prompts say `py`, or add an alias.
4. **Sanity check:** `py -m engine.report`, `py -m engine.progress`, `py -m engine.evo status`.
   `py -m engine.runner strategies/r6s1.py --validate --no-seed --budget 30 --seeds 1` should pass.
5. **Register the workflows.** In the new Copilot session, use `dynamic_workflows_manage` with operation `author`,
   copying meta and the run body from:
   - `orchestrator/ame84-evolve.js`
   - `orchestrator/ame84-aletheia.js`
   - `orchestrator/ame84-round.js` (the round workflow; argsSchema `{round, work, directions[], models?}`; phases
     Search / Analyze / Certify / Meta-review)

   Pass `work` as the absolute path of `research/ame84` on the new machine. Never author a workflow while another run
   is active: it disconnects that run.
6. **Start workers** as detached background processes, sized to the new CPU count:
   - `py -m engine.evo evalworker --threads 2`, several of them;
   - `py -m engine.longrun work --threads 3` if the long-run queue is wanted.

   Requeue first: `py -m engine.evo status`; jobs with `status` evaluating need re-queueing (see the snippet in
   `DESIGN.md` §11 lessons). Clear `queue/locks` and `evo/locks`.
7. **The best state on disk:** `evo/best_state.npy` (tracked) is what the warm islands use.
8. **Optional:** restore the 2-hourly automation from `orchestrator/automation_prompt.md`.

## 4. Suggested next steps (to discuss with the user before launching)

1. **Start from the board, not from scratch** (`notes/prior_work_board.md`):
   - Close the **512-word support branch** exactly, using the board's "512 or ≥ 516" result and @nikcron's twin bound.
   - Reconcile our "≥ 512" result with theirs.
2. **Proof track** (`ame84-aletheia`):
   - Reasoning across several cuts to exclude the 7 surviving cycle types / PSL(2,7) / AGL(1,8). A single cut provably
     cannot.
   - A hand proof of the index-2 sub-case that is currently computer-only.
   - Human review of `notes/aletheia/*`.
3. **Search:**
   - Stop warm mutations.
   - Run long warm floor tests from 0.5059, with and without $A_3$ pinned on the triples {0,5,7} and {1,2,3}.
   - Re-seed the cold islands with distinct programs, e.g. an exact LU-symmetry ansatz for (0 5 7)(1 2 3).
   - Evaluate noisy islands three times and take the median.
   - Scale the evaluators to the new CPU count.
4. **Exact:** finish the index-4 additive-support classification (about 1,300–2,700 classes, which needs CPU), then
   the exact F4(a) pairing CSP for each class.
5. **Do not repeat:**
   - SDP levels up to 4 copies (S8-invariant; feasible per @ocasta181).
   - Stabilizer searches, constant-modulus families, plain or Pauli-twisted symmetry subspaces, random linear supports.
   - Projections, random-start descent.
6. **Board interaction (user decision):**
   - Posting our new results as notes on lefttosolve, or taking a desk lease to read the full truncated notes
     (#1223301, #1319331, …), is public under the user's handle.
   - We did neither.

## 5. The user's survey of research architectures (summary)

Ranking criteria: discoveries 30%, verification 30%, autonomy 15%, efficiency 15%, reproducibility 10%.

**Tier S:**
- **AlphaProof Nexus:** evolutionary Lean proof search. Results: 9/353 Erdős problems, 44/492 OEIS conjectures.
- **DeepMind Quantum Agents:** independent teams, a shared verified notebook, conferences every 4 hours.
- **AlphaEvolve:** evolutionary program discovery with programmatic evaluators.
- **Aletheia:** generator → verifier → reviser.

**Tier A:** Co-Scientist, AlphaProof, Virtual Lab. **Tier B:** AI Scientist v2, FunSearch, Agent Laboratory.

**Common pattern:** search plus reliable feedback, not more agents.

**The user's broader research idea:** compare architectures A0–A7 under equal budgets on solved but masked problems:

| ID | Architecture |
|---|---|
| A0 | Single agent |
| A1 | Parallel |
| A2 | Aletheia |
| A3 | Nexus |
| A4 | FunSearch islands |
| A5 | Virtual Lab |
| A6 | Quantum Agents |
| A7 | Hybrid |

- **Budgets:** $1 / $3 / $10 checkpoints.
- **First allocation:** about $1,000 on 4 configurations: single, parallel, Nexus-style and Quantum-Agents-style.
  That is 20 problems × 3 trials × $3.

Our pick for AME(8,4): AlphaEvolve islands plus Aletheia. Nexus fits existence targets only after a certificate.
Quantum Agents-style teams are the next upgrade if knowledge exchange proves useful.

## 6. Operational pitfalls seen (see `LEARNINGS.md` §4)

- **Resuming a workflow** needs a cap strictly above the previous cap. Prompts are snapshotted per round or tag.
- **Killing processes by pattern** also killed a workflow's wait step. Kill only `evo evalworker` and the eval
  subprocesses.
- **PowerShell `ConvertTo-Json`** turned numbers into strings and crashed workers. Edit queue JSON from Python.
- **Git push:** the original machine's browser sign-in used `hazelmak_microsoft`, which gets a 403 on this repo. Push
  as `SNHazelMak`.

## 7. What is and isn't in the repo

**Included:**
- Code, prompts, notes, figures, the leaderboard.
- All `runs/*` metadata and trajectories.
- Small-case states.
- The best (8,4) states.
- `evo/` (programs, db, best state) and the queue specs.
- `analysis/` scripts and `certify/` artifacts.

**Excluded because of size:**
- Most (8,4) state files (1 MB each) apart from the best ones.
- All (8,5) states (6 MB each).

These can be regenerated by re-running the strategies.
