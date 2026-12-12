# Two-hour AME(8,4) research review

Work in this worktree's `research/ame84`. Read the board comparison, latest referee reports,
`LEARNINGS.md` and `DESIGN.md` before launching anything. Preserve the existing two-hour schedule.

1. Check for candidate hits in the leaderboard, worker notices and `evo/cold/**/HIT-*.json`.
   Alert immediately and independently certify before claiming a solution. Report checked exclusions,
   stalls and blockers. Keep the 512-word proof/SAT/SDP work distinct from numerical search.
2. Inspect active and finished workflow runs and their costs. Do not duplicate workers/generations,
   re-author during a run, or relaunch a declined run. Keep the **6,000-credit cumulative pilot**
   across architectures, including about 2,500 spent before transfer. Reserve unsettled spend and a
   margin for post-paid limits. If spend cannot be bounded, pause paid work. A pivot is not a new budget.
3. Start the new observation window **after** run `8b1a2379-587b-4fb2-99ec-b67fcb4221b4`,
   whose search results were already in at the time of the request. Both flat streaks start at 0; incumbent maximum
   cut error = **0.5059005532295359**. Count each distinct completed search round with a valid (8,4)
   target evaluation once, not each island, seed, timer tick, failed run, retry or proof review.
   Compare the best individual saved state on all 35 cuts using `engine.core.Problem(8, 4)`.
   A reproducibly lower global error resets both the per-approach and overall streaks; otherwise
   increment both. Don't use rounded displays, program medians, or an improvement on a worse local
   parent. Track proof progress separately. Before any pivot or new launch, if the overall streak is
   **30 or more consecutive flat search rounds**, pause the entire pilot: checkpoint results and
   lessons, clear the session automation, notify the user, and wait for an explicit restart.
4. For now use `ame84-tier-s`: distinct cold parents, the existing validation gate and three-seed
   median for *program selection*; no repeat of the stalled warm mutations. Keep the Aletheia
   proof track board-first and don't duplicate existing SAT/SDP work. Before the next launch after
   `8b1a2379-587b-4fb2-99ec-b67fcb4221b4` settles, re-register the updated `ame84-tier-s.js` source
   once while idle: new drafts use GPT-6.2 Astra at xhigh effort. Leave the referee, reviser and
   searchers unchanged. Record the resolved draft model, review findings and credit cost in the journal.
5. After **three consecutive flat search rounds**, pause that search and review what failed. Choose
   and try one materially different, evidence-backed approach within the remaining budget. First
   candidate: a bounded Quantum Agents-style trial with independent teams testing distinct mechanisms,
   sharing only checked findings. Keep the metric and comparison budget fixed. If the results point
   to a mathematical bottleneck instead, change the construction or exact search method and say why.
   Reset only the per-approach streak at every switch; carry the overall streak, incumbent and
   budget forward. Do not rotate back to failed ideas without new evidence. If no informative trial fits
   the budget, report and suspend rather than looping.
6. After each round, append a dated entry to `LEARNINGS.md`: run ID, harness, hypothesis, parent
   or starting state, seeds, gate, per-seed errors/median, global best before/after, both flat streaks,
   credits/runtime, conclusions, failures, open gaps and next decision. Cross-reference raw artifacts
   and distinguish unreviewed claims, numerical observations and verified results. Finalize costs by
   run ID without double counting. Keep `REPORT.md`, plots and design decisions current; checkpoint
   the journal and reproducible evidence on this branch. Respect runtime approvals; no public posts.
