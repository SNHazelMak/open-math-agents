# Session automation prompt (2-hourly orchestrator review). Cleared on 2026-12-10 01:44 (disk pause) and not restored.
# Restore in a new session with save_session_automation(interval="minutes", every_minutes=120, prompt=<text below>),
# after replacing the work-dir and repo paths. Under architecture v2 (evolution + proof track) step 5 should launch
# ame84-evolve / ame84-aletheia runs instead of ame84-round; see HANDOFF.md.

Periodic AME(8,4) system review. Work dir: <WORK>. Design: DESIGN.md there (mirrored to research/ame84 in the repo worktree). Budget is relaxed (user confirmed: credits and compute are not the constraint); cap 3,000 credits per round, 2-hour cadence.
0. HIT check first: if notes\HIT_FROM_LONGRUN.txt or notes\HIT_FROM_EVO.txt exists or any (8,4) leaderboard row has hit=true that has not been reviewed, tell the user immediately and run the certifier (agents\certifier.md) before anything else.
1. Long-run lane: run `py -m engine.longrun status`. Make sure the detached workers are alive (queue\logs\worker-*.log recent; processes `py -m engine.longrun work`); restart missing ones in async detach mode (`py -m engine.longrun work --threads 3 *> queue\logs\worker-N.log` from the work dir). Same for evo evaluators (`py -m engine.evo evalworker --threads 2`). Keep the queue non-empty when the best lineages are time-limited.
2. Check workflow runs (dynamic_workflows_manage runs / inspect-run). For each newly completed round, append {"round","run_id","credits","agents","cap","status","models"} to notes\rounds.jsonl. Never author/re-author a workflow while any run is active.
3. Look at the trajectories: `py -m engine.plot`, `py -m engine.progress`, `py -m engine.report`, `py -m engine.similarity`, `py -m engine.evo status`, `py -m engine.evo noise`; skim notes\*.md (literature.md, stall_review_r*.md, prior_work_board.md), REPORT.md and the last run's agent outputs. Keep REPORT.md's Progress section current.
4. Improve the SYSTEM based on evidence; record changes in notes\meta_reviews.md under "Orchestrator review"; keep DESIGN.md accurate.
5. Follow the engine.progress recommendation: CONTINUE -> launch the next run; PAUSE & REVIEW (best error < 10% better for 3 rounds since the last stall review) -> do NOT launch, tell the user, run agents\stall_review.md as a task agent, apply changes; STOP SEARCH (hit) / PIVOT / STOP budget -> tell the user immediately.
6. Sync to the repo (research/ame84), commit with the Co-authored-by trailer, push.
7. Report to the user in under 80 words.
