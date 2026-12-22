# RESUMED 2026-12-21 ~13:10 (user: plenty of budget, do what makes sense; upgrade models). Both lanes active; see LEARNINGS §7.

# PAUSED 2026-12-21 ~09:20 Pacific (user: keep the 41,000 cap, stop after the current runs)

State at pause
- Best (8,4) max_err **0.4641016151377557 = 2√3 − 3** (evo/best_state.npy, sha 6880649225bf...; exact, strict local minimum mod LU). No hits.
- Total workflow spend: about 33,230 of 41,000 credits. No workflow runs active; no session automation; no background jobs.
- Search: approaches #1–#6 retired (3 flat rounds each). #7 landscape mapping has 1 flat round (acdc02d6). Overall flat streak 16 of 30.
- Proof: twisted (4,4) no-go has L1, L2, L4, C1 and C2 proved; **C3 is open**. Closed C3 routes: interval slices (partial), unsymmetrised SDP windows,
  sector-refined diagonal LP (exact feasible point), first-moment orbit constraints (exact feasible point, 882ce4b8), joint PSD numerics (84ec098c).
- Nothing has been posted or submitted.

To resume
1. Raise the budget in chat. Re-create the two-hour session automation from the last prompt (orchestrator/automation_prompt.md plus the
   automation text recorded in LEARNINGS §7).
2. Search: continue approach #7 (ame84-teams, `prior` = teams/acdc02d6-...; for example, test whether the conjugate class at overlap √3−1 is a separate
   minimum and map paths from it), or switch.
3. Proof: next C3 idea is second-moment (two-copy) orbit constraints on top of the 882ce4b8 point, with Astra drafting (not Opus).

---
# PAUSED 2026-12-10 13:25 (user: machine low on CPU)

State at pause
- Best (8,4) max_err 0.5059 (r6s1; also evo/best_state.npy). No hits.
- Evolution: ~91 mutations, 88 evaluated (all gate-pass). Warm islands stuck at 0.5059; cold islands 0.718.
  Workflow ame84-evolve run b5aa01bb-... is parked in its wait step (no evaluators running). 4 candidates requeued.
- Long-run queue: 4 pending (low priority), 90 exploit_r4 jobs in queue/paused. No workers running.
- Proof track: necessary-conditions (verdict major: overstated summary only) and nogo-index12 (verdict minor) done.
- No session automation is active.
- Pilot credits used: ~2,500 of 6,000.

To resume (from this directory)
1. Evaluators: 4x `py -m engine.evo evalworker --threads 2` (detached). The parked evolve run continues by itself.
2. Long-run workers (optional): 2x `py -m engine.longrun work --threads 3`.
3. Proposed next steps (awaiting user): proof track on multi-cut exclusion of PSL(2,7)/AGL(1,8) symmetry; stop warm
   mutations and run 1 h warm floor tests on the queue; re-seed cold islands with distinct programs (e.g. exact LU
   symmetry (0 5 7)(1 2 3) ansatz); evaluate noisy islands 3x (median).
