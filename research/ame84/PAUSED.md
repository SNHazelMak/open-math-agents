# STOPPED 2026-12-24 ~10:25 Pacific (user decision: stop; final summary written; automation cleared)

Final state
- AME(8,4) remains OPEN (upstream too; Left to Solve root, R1.H1, R2.H1, R1.H1.R1.H2 all unsolved).
- Best numerical state: max cut error 2*sqrt(3) - 3 = 0.46410 (evo/best_state.npy, exact [[16,3]] code state, strict local minimum mod LU); 11 search approaches after it were flat.
- Refereed exact results (see REPORT.md, OVERALL STATUS and sections below it):
  * no AME(8,4) state supported on subgroup cosets of size 256/512/1024;
  * twisted (4,4) no-go: L1, L2, L4, C1, C2, S1, S2 proved; C3 open (S3 = Nullstellensatz statement; no certificate up to degree 5);
  * R2.H1 has no witness with k <= 2 (DRAT + portable RUP verified); any witness has k in {3..254, 256}; exact dyadic histogram test (L1, L2);
  * Pandya's three-copy method cannot disprove AME(8,4) (exact feasible lift).
- Nothing submitted to Left to Solve (no result closes a board step).
- Workflow credits used: about 53,119 of the 81,000 working cap.

To restart: re-create a session automation from orchestrator/automation_prompt.md; candidate next ideas (low odds):
four-copy extension of Pandya's inequalities; a structural lemma for k = 3 of R2.H1 (39 transport-orbit cases, all open);
a C3 certificate beyond degree 5. Re-register workflows only if the source changed (no run active).

---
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
