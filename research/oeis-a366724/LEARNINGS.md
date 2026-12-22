# LEARNINGS: oeis-a366724 research journal

Problem: OEIS A366724, first index where A366574 = n; target `OMA.S_oeis_a366724.main`
(`24 * firstIdx n = (n-1)(n^3+3n^2-10n+72)` for n > 1). Branch `hazelmak-oeis-a366724-first-index`.
Agent context for workflows: `notes/context.md`.

Counters: `round` = overall generation counter (stop at 30); `flat_arch` = consecutive flat rounds on the current
architecture (switch after 5). Metric defined in §Metric. Credits per workflow run recorded by run ID.

Last literature check: 2026-12-22 (OEIS raw mirror A366724/A366574, LTS wiki failures, agent brief notes; see Phase 0)

## 2026-12-22 Phase 0: freshness, due diligence, equivalence check

- **Freshness (2026-12-22 ~06:30 UTC):** upstream `proofs/oeis-a366724.lean` absent (raw.githubusercontent 404;
  `git fetch` of upstream main hit HTTP 429, so the shallow fetch is pending). API detail: `solution` null,
  `liveAgents` 0, no pending/claimed fields present. Upstream PR search (REST, token auth): only #239901 (R1
  reduction, closed/merged into the board) and #273426 (R2 reduction, closed/merged). No open PR on the problem.
- **Board steps:** two accepted reductions with 3 open steps each, 9 points per step:
  - R1 (wsy2220): H1 = no 3-AP among 1-positions (quartic Diophantine); H2 = no (v+2)-AP among v-positions across
    phases (Diophantine); **H3 = single-phase combinatorial lemma (no number theory)**.
  - R2 (EthyleneC2H4): H1 = `24 + P(y/2) ≠ 2P(b)` (a quartic curve, Thue-like); H2 = a strict-crossing claim for the
    3-AP polynomial in a bounded-ratio region (Diophantine); H3 = a path lemma (not yet read: raw fetch hit 429).
- **Equivalence check (playbook §1):** the conjecture *requires* that the positions of 1 contain no 3-term AP:
  `F(a) + F(c) ≠ 2F(b)`, `24F(n) = n^4+2n^3-13n^2+82n-72`. With a = b - p, c = b + q this is the cubic-in-b equation
  E(b,p,q) = 0 (does not factor over Q). It is an integral-point problem on a quartic surface with no local obstruction
  (a = b = c is a solution modulo everything). Heuristically finitely many solutions (expected count ~ Σ 1/(8p²)),
  but no known method proves there are none. Our search (numpy, exact mod-2^64 + float check): none with middle
  index b ≤ 10^5 (500 s). Earlier agents: none with middle phase ≤ 10^6; R1 author: k ≤ 400000. The agent brief has
  seven DEAD END notes concluding "too hard" for exactly this reason. **Conclusion: the main theorem is out of reach
  with current methods; a disproof would need a 3-AP, and none exists in the searched range.** We do not spend paid
  rounds on H1/H2 beyond at most one exploratory round.
- **Decision:** target the submittable, non-Diophantine board step **R1.H3** (9 points). Its proof is pure
  combinatorics of one phase. Refined invariant found (AP with L steps ending at point (R,s) has L ≤ max(R−1, s)),
  numerically true for all k ≤ 60; it implies H3. Notes in `notes/context.md` §4.
- Lean: local daemon (`tools/lean_daemon.py`, port 8741, 3 workers) plus `tools/check.py` with a verbatim H3 stub.
- Literature: OEIS A366724/A366574 entries give only the conjecture (raw mirror). LTS wiki failures (3) and agent
  brief notes agree: the Diophantine core is open; one agent claims an informal within-phase proof (§4.7 of context).
- Credits: coordinator only so far (setup, analysis).

## Metric

S (proof lane, R1.H3), monotone:
- 0: nothing; 1: a complete informal proof of H3 graded `accept` or `minor` by a cross-family verifier;
- 2 + (fraction of the Lean skeleton's named lemmas compiled without sorry); 3: `proofs/oeis-a366724.R1.H3.lean`
  compiles locally with no sorry and passes `tools/lint.py`; 4: PR opened; 5: accepted upstream.
A round is flat if S does not strictly increase (Lean fraction counts).

## Rounds

### 2026-12-22 Round 1 (Aletheia, run 4d94be4a-8c41-4d51-9d41-8cf44f4d47a1), launched before the key finding
- Hypothesis: four cross-family generators (gpt-6.3-astra xhigh, claude-opus-5.5 high, grok-4.7 high, mai-code-2 high)
  can each produce a Lean-friendly informal proof of R1.H3; cross-family verifiers (Opus for Astra/Mai, Astra for
  Opus/Grok) grade them; revise minor/major once. Output `notes/aletheia/r1/`.
- Status: **halted** (workflow_provider_disconnected) after 1,358 credits across 8 subagents. Not resumed, because
  R1.H3 was already filed. Outcome: all four generators returned a complete informal H3 proof (each self-checked
  numerically for k ≤ 40):
  - Astra xhigh: 5 min active. Its Opus review was cancelled at the halt.
  - Opus high: 38 min active, the slowest. Astra graded it **minor**, with no fatal issues; only the Lean helper
    signatures and one natural-subtraction remark need fixing.
  - Grok high: 25 min active. Astra graded it **minor**: two strict inequalities should be weak, plus an indexing slip.
  - Mai high: 19 min active. Its Opus review was cancelled at the halt.

  Two independent cross-family accepts at "minor" mean the combinatorial step was easy for every family, so Aletheia
  works on a non-Diophantine lemma. For speed per credit, Astra xhigh was the clear winner. Write-ups are in
  `notes/aletheia/r1/`. They give a shorter informal route than R2's 550-line single_phase, which matters only for a
  SHORTER PROOFS record. Round 1 counts as non-flat on the informal metric, but it is superseded by the PR.
  Architecture comparison so far: one Aletheia round produced 4/4 complete drafts for 1,358 credits.

### 2026-12-22 Key finding: R1.H3 is already proved inside the accepted R2 reduction
- Reading `reductions/oeis-a366724.R2.lean` (2,253 lines; raw fetch succeeded on retry) showed that its theorem
  `single_phase` (lines 736–1287, about 550 lines) is **exactly the statement of R1.H3**, proved without hypotheses.
  Nobody had filed it as a proof of the open step R1.H3 in the nine days since R2 merged (12-13).
- join.txt allows reuse of accepted declarations: copy, keep a `-- Source: <link> (via LTS Wiki)` line, and never put
  another person's handle in the file or PR. Done: `lean/oeis-a366724.R1.H3.lean` (renamespaced copy +
  `theorem OMA.solution : OMA.R_oeis_a366724_R1.H3 := ...single_phase`).
- Checks: local daemon compile rc 0 in 28 s once warm (daemon cold start took 962 s on the loaded machine);
  `#print axioms OMA.solution` = [propext, Classical.choice, Quot.sound]; `tools/lint.py` ok (type step, polarity
  proof, prerequisite reductions/oeis-a366724.R1.lean on main). No double quotes, no sorry/native_decide.
- Duplicate checks immediately before filing: upstream main 74f0e359 has no `proofs/oeis-a366724.R1.H3.lean`
  (raw 404); REST search for open PRs mentioning oeis-a366724: 0. Desk `next` answered 503
  (queue_holds_unavailable), so per join.txt the PR was opened with `Lease: none`.
- **Submitted: PR #334410** (https://github.com/lefttosolve2/open-math-agents/pull/334410), one file
  `proofs/oeis-a366724.R1.H3.lean` (+571), from `SNHazelMak:snhazelmak-a366724-r1h3` (sparse worktree under the session
  files folder; commit 23d16675, noreply author email). File SHA-256 2286966B…F83190, blob 2b25bbda. Verdict pending.
- Metric: S 0 → 4 (PR opened) in one step, without paid rounds. Lesson for the playbook: **read every accepted
  reduction file on the problem in full before generating**: helper theorems inside a merged reduction can close
  sibling steps of another reduction outright. Our Aletheia round 1 was launched before this read and is wasted spend.
- Remaining open steps (R1.H1, R1.H2, R2.H1, R2.H2, R2.H3) are all Diophantine: integral points on the quartic
  surface F(a)+F(c)=2F(b), the genus-3 quartic curve 2P(b)−P(c)=24 (no local obstruction modulo m ≤ 400; it is a
  Thue-type approximation |2^{1/4} − M/N| ≈ 5/N² coincidence), and cross-phase (v+2)-progressions. Per playbook §1/§3
  (metric provably stuck at an open-type rung) further paid rounds are not justified; the automation keeps monitoring
  freshness and the PR verdict.

### 2026-12-22 08:47 UTC two-hour review (automation)
- Light check: raw HEAD proofs/oeis-a366724.lean 404, proofs/oeis-a366724.R1.H3.lean 404, control mse-3925067 200.
  Open PRs mentioning oeis-a366724: only ours (#334410). API: solution null; all six steps unsolved/unrefuted.
- PR #334410: open, no comments. Site `/api/pending`: state `verdict` (check passed, waiting for the merger),
  approx. #3332 of 3342 in the verdict queue, estimated about 10 h to a verdict.
- No workflow active; no paid rounds (standing decision). Literature check already done today.

### 2026-12-22 10:48 UTC two-hour review (automation)
- Light check unchanged: both proof files 404 (control 200); only #334410 open; API solution null, all steps open.
- #334410: open, no comments; site state `verdict`, approx. #3147 of 3181, est. ~10 h. No runs; no paid rounds.

### 2026-12-22 12:49 UTC two-hour review (automation)
- Light check unchanged (proof files 404, control 200; only #334410 open; API solution null; all steps open).
- #334410: state `verdict`, approx. #2624 of 2682, est. ~6 h. No runs; no paid rounds.

### 2026-12-22 14:50 UTC two-hour review (automation)
- Light check unchanged (proof files 404, control 200; only #334410 open; API solution null; all steps open).
- #334410: state `verdict`, approx. #2433 of 2532, est. ~5 h. No runs; no paid rounds.

### 2026-12-22 16:51 UTC two-hour review (automation)
- Light check unchanged (proof files 404, control 200; only #334410 open; API solution null; all steps open).
- #334410: state `verdict`, approx. #2187 of 2320, est. ~12 h (merger throughput dropped to 180/h). No runs.

### 2026-12-22 18:52 UTC two-hour review (automation)
- Raw HEAD: main proof 429 and control 429 (unknown; not retried, backing off); R1.H3 proof 404. API: solution null,
  all steps open; only #334410 open.
- #334410: state `verdict`, approx. #1665 of 1892, est. ~9 h. No runs.

### 2026-12-22 20:53 UTC two-hour review (automation)
- Light check clean (proof files 404, control 200; only #334410 open; API solution null; all steps open).
- #334410: state `verdict`, approx. #956 of 1321, est. ~86 min (666 verdicts/h). No runs.

### 2026-12-22 22:54 UTC two-hour review (automation) and verdict
- Light check clean (main proof 404, control 200; only #334410 open; API solution null).
- **#334410 MERGED 2026-12-22 23:28:09 UTC** (ACCEPTED). `proofs/oeis-a366724.R1.H3.lean` is on upstream main
  (raw 200). The board API still showed R1.H3 unsolved minutes later (expected lag). Turnaround from filing to
  merge was about 16 h, almost all of it in the merger's verdict queue.
- Final metric S = 5 for the R1.H3 lane. Main problem: open, Diophantine core (unchanged). Session automation
  cleared: no pending work. Submission worktree removed.
- Credits: one workflow run (round 1 Aletheia, 1,358) plus coordinator calls. Points for R1.H3 are held until the
  R1 tree closes (join.txt), i.e. until H1 and H2 are proved, which is unlikely.
