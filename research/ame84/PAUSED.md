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
