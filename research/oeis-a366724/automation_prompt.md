# Two-hour oeis-a366724 review

Work in this worktree's `research/oeis-a366724`. Read `LEARNINGS.md` and `notes/context.md` first.

0. **Light upstream check first, before any paid launch** (coordinator protocol 2026-12-22; all worktrees share one
   git object store, so do NOT `git fetch` on every check):
   - (a) HTTP HEAD on raw (not the contents API, which returns 403 unauthenticated):
     `https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/oeis-a366724.lean` and
     `.../proofs/oeis-a366724.R1.H3.lean`, plus the 200 control `.../proofs/mse-3925067.lean`.
     404 = absent, 200 = merged proof; 429 or a failed control = unknown: retry later, never treat as open.
   - (b) One REST search with the SNHazelMak token from `git credential fill`:
     `repo:lefttosolve2/open-math-agents oeis-a366724 is:pr is:open` (known: #334410, our R1.H3 PR).
   - (c) `https://lefttosolve.com/api/problems/oeis-a366724` (detail endpoint): `solution` null; inspect `steps` for
     newly solved/refuted steps.
   - Only `git fetch upstream main` when file contents are actually needed, and only if
     `refs/remotes/upstream/main` is older than about 3 hours (another session may have just fetched it).
     Back off on 429.
   - If anything new proves the main problem or R1.H3, or an open PR adds `proofs/oeis-a366724.R1.H3.lean`:
     pause paid runs and message the coordinator session 14052891-5ce3-4e82-a4a7-d7f881ed6bee.
   - **Literature once a day** (if the `Last literature check` date in LEARNINGS.md is before today): arXiv search
     for A366574/A366724 and three-term progressions in values of quartic polynomials; MO/MSE; OEIS raw mirror
     `https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A366/A366724.seq` and A366574. Update the date.
0b. **PR #334410 (R1.H3) follow-up:** read its state and latest checker comment with one REST call
   (`/repos/lefttosolve2/open-math-agents/issues/334410/comments`, last page). Record ACCEPTED/REJECTED/FAULT in
   LEARNINGS.md and message the coordinator once on a final verdict. On REJECTED, fix in the sparse submission
   worktree `C:\Users\hazelmak\.copilot\session-state\9a113254-6d1c-4a10-851a-f308fa5e18e3\files\submit`
   (branch snhazelmak-a366724-r1h3) and push to the same PR. Once merged and nothing else is pending, clear this
   automation.
   **Standing decision (2026-12-22):** no further paid rounds; all remaining steps are Diophantine (see LEARNINGS).
   Only a new idea or literature result that removes the Diophantine core justifies a restart.
1. Inspect active and finished workflow runs and their costs (at most one active run per lane). Never register or
   re-register a workflow while a run is active.
2. Score the round with the metric in LEARNINGS.md, append a dated round entry (run ID, architecture, models,
   hypothesis, result, S before/after, flat counters, credits), and decide the next round: switch architecture after
   5 flat rounds; stop at round 30 or on a provable stall; record the comparison of architectures.
3. If `proofs/oeis-a366724.R1.H3.lean` compiles (`python tools\check.py`) and lints: follow join.txt, re-check
   upstream, open one PR from the SNHazelMak fork, and message the coordinator with the PR link.
4. Shared machine: stop only processes you launched, by PID.
