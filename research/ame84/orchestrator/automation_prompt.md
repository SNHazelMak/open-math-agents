# Two-hour AME(8,4) research review

Work in this worktree's `research/ame84`. Read the board comparison, latest referee reports,
`LEARNINGS.md` and `DESIGN.md` before launching anything. Preserve the existing two-hour schedule.

0. **Upstream check first (standing step, added 2026-12-21 after a sibling session lost ~23k credits on a result already
   merged upstream).** Before any paid launch:
   - **Light check (2026-12-22, coordinator: ~6 sessions share one object store and hit GitHub 429s):** HTTP status of
     `https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/proofs/<id>.lean` for the root
     `OpenQuantumProblem35.ame_8_4_open`, `.R1.H1` and `.R2.H1` (404 = still open; `.R1.H2` returning 200 is the control). The raw host is not
     API-rate-limited; the unauthenticated contents API often returns 403. Only `git fetch upstream main --depth=1 --filter=blob:none`
     when file contents are needed, never if `refs/remotes/upstream/main` is younger than ~3 hours, and back off on 429.
   - `https://lefttosolve.com/api/problems/OpenQuantumProblem35.ame_8_4_open`: `solution` is null and no step is newly solved/refuted.
   - Open upstream PRs and branches touching the problem: GitHub search `repo:lefttosolve2/open-math-agents "AME(8, 4)"` and
     `"OpenQuantumProblem35 ame_8_4_open"` (unauthenticated REST works; github.com `gh` is not logged in here). Known as of
     2026-12-21: #315516 (R2.H1 reduction), #328230/#328235/#329107 (R1.H1.R1.H1 translation lemma). Anything new that claims
     existence, a disproof, or a result overlapping the twisted no-go: **pause paid runs and tell the user.**
   - **Literature scan once a day** (user, 2026-12-21): in the first review after local midnight, or whenever the date of the last
     check recorded in LEARNINGS.md ("Last literature check: YYYY-MM-DD") is before today. Scope: arXiv new submissions mentioning AME(8,4), absolutely maximally
     entangled states of 8 ququarts, or 4-uniform states with n=8, d=4 (e.g. arXiv listing/search API, quant-ph and math.CO);
     MathOverflow, Math StackExchange and Quantum Computing SE threads; Zenodo and the Palomar registry; the problem's references
     (OQP 35 page, Huber–Wyderka AME table, the board links). Log any new paper or post that answers the question or
     materially helps in LEARNINGS.md and update the "Last literature check" date; if one settles AME(8,4) or the twisted no-go, pause paid runs and tell the user.
     The upstream merge, branch and PR checks above stay at every review (two hours).
   - **Learn from the literature** (user, 2026-12-21): for each new relevant paper, extract reusable techniques (reductions,
     certificates, constructions, search methods) into `notes/literature_tricks.md` ("Tricks to try" for C3 and for search, plus
     what is redundant with our work). Before launching a new proof or search cycle, read that file and prefer an untried,
     well-motivated trick; cite it in the run objective.
     Known as of 2026-12-21: Fan et al. Nov 2026 (no qubit-pair stabilizer AME(8,4)), Jung 2026 Zenodo 24978729,
     arXiv 2603.18193, 2603.13442, Angles Munne–Huber 2603.19901 (and 2408.10323).

1. Check for candidate hits in the leaderboard, worker notices, `evo/cold/**/HIT-*.json` and
   `teams/**/HIT-*.json`.
   Also inspect proof-lane results for a direct proof or refutation. On a plausible full solution,
   pause new search, preserve the evidence, alert the user and independently certify. A numerical
   hit or an exclusion of the 512-word branch alone is not a solution. For an exact full result,
   the coordinator owns the Left to Solve submission procedure below. Report stalls and blockers.
2. Inspect active and finished workflow runs and their costs. At most **one active run per lane**
   (proof: `ame84-tier-s` with `lanes = proof`; search: the current search approach). Never register or
   re-register any workflow while any run is active: it disconnects that run. Don't relaunch a
   declined run. **Pilot budget (user, 2026-12-21 ~13:00: "we have lots of budget just do what make sense"):** working cap
   **81,000 credits in total, counting workflow runs only** (previous cap 41,000; about 35,290 used at 13:00). Report spend in each review;
   tell the user (without pausing) as the total approaches 75,000.
   Earlier history: 11,000; +5,000 on 2026-12-12; +5,000 and then +20,000 on 2026-12-20, when the user said to spend more as needed to reach the goal (coordination and setup are not counted).
   **Models (user, 2026-12-21):** use the newest available: GPT-6.3 Astra replaces GPT-6.2 Astra everywhere (pass via args:
   tier-s `drafter`, qed `provers`, teams `teams[].model`); Opus 5.6 is not offered in this app (newest is Claude Opus 5.5) — switch
   when it appears. Never use Opus as a long-running drafter.
   About 3,853 were used by then (about 2,500 before transfer plus 1,352.98 in three workflow runs).
   Per-run ceilings: **60 credits per search generation**, **4,000 per proof cycle** (raised 2026-12-20 at the user's request so proof runs are not cut off midway; on a limit stop, resume the same run ID once with a total limit of 4,000) and **2,000 per
   three-session team trial (v2)**. A combined run's limit is the sum. Reserve unsettled spend; if spend cannot
   be bounded, pause paid work. A pivot is not a new budget.
3. Start the new observation window **after** run `8b1a2379-587b-4fb2-99ec-b67fcb4221b4`,
   whose search results were already in at the time of the request. Both flat streaks start at 0; incumbent maximum
   cut error = **0.5059005532295359**. A search round is one workflow search **generation**: from round 3
   on, 4 mutations per island (8 in total), each with a distinct focus, spread over the best two parents.
   Rounds 1–2 had one mutation per island. Count each completed generation once, not each island,
   seed, timer tick, failed run, retry or proof review. Pass `stop_after_flat = 3 - approach streak`
   so the lane stops by itself when the approach stalls.
   Compare the best individual saved state on all 35 cuts using `engine.core.Problem(8, 4)`.
   A reproducibly lower global error **by at least 1e-3** resets both streaks (smaller verified gains are adopted as the
   incumbent but the round counts as flat; rule added 2026-12-12 after a 2.7e-5 polish gain); otherwise
   increment both. Don't use rounded displays, program medians, or an improvement on a worse local
   parent. Track proof progress separately. Before any pivot or new launch, if the overall streak is
   **30 or more consecutive flat search rounds**, pause the entire pilot: checkpoint results and
   lessons, clear the session automation, notify the user, and wait for an explicit restart.
4. **Current search approach (since 2026-12-11 22:00): `ame84-teams`**, a Quantum Agents-style trial.
   The cold islands (`ame84-tier-s` search lane) stalled after 3 flat rounds and are retired unless new
   evidence appears: a cold 180-second fitness cannot reach the deep basins. Three independent teams
   (LU-twisted symmetry ansatz; warm floor test and escape; exact index-4 additive classification)
   run long, warm-capable computations. `engine.teams` re-scores each team's state with
   `engine.core` and shares only the verified best (`teams/<run>/shared_best.npy`); a moderator digest
   (`conference_s<k>.md`) sits between sessions. **Each team session is one search round**; verified
   states count toward the global best only after your own re-scoring of the `verified_s<k>.npy` snapshot.
   v2 (since 22:20): agents prepare one job per session; the workflow runs it unattended. Launch with
   `{work, python, incumbent, sessions: 3, minutes: 45, threads: 3, prior}` and limit 2,000. If a team's
   verified state beats the incumbent, copy it to `evo/best_state.npy` and `evo/best_state.json`,
   update the incumbent everywhere, and reset both streaks.
   **Proof lane:** `ame84-tier-s` with `lanes = proof`, board-first, without duplicating SAT/SDP work.
   GPT-6.2 Astra (xhigh) drafted run `0d0db4b6` (609 credits, verdict gap, no revision needed).
   The comparison drafter is Gemini 4 Neon (`drafter = gemini-4-neon`, xhigh) on the next lemma, with
   the same referee and ceiling. Compare claims that survive review per credit, not draft length.
   It is not blind, so treat it as one data point. Afterwards use the better drafter by default.
5. After **three consecutive flat search rounds**, pause that search and review what failed. Choose
   and try one materially different, evidence-backed approach within the remaining budget. First
   candidate: a bounded Quantum Agents-style trial with independent teams testing distinct mechanisms,
   sharing only checked findings. Keep the metric and comparison budget fixed. If the results point
   to a mathematical bottleneck instead, change the construction or exact search method and say why.
   Reset only the per-approach streak at every switch; carry the overall streak, incumbent and
   budget forward. Do not rotate back to failed ideas without new evidence. If no informative trial fits
   the budget, report and suspend rather than looping. If the team trial also goes 3 flat rounds,
   candidates for the next switch are an AlphaProof Nexus-style population of partial proofs (proof
   side) or a mathematical change of construction. Base the choice on what the team notebooks show.
6. After each round, append a dated entry to `LEARNINGS.md`: run ID, harness, hypothesis, parent
   or starting state, seeds, gate, per-seed errors/median, global best before/after, both flat streaks,
   credits/runtime, conclusions, failures, open gaps and next decision. Cross-reference raw artifacts
   and distinguish unreviewed claims, numerical observations and verified results. Finalize costs by
   run ID without double counting. Keep `REPORT.md`, plots and design decisions current; checkpoint
   the journal and reproducible evidence on this branch. Respect runtime approvals. **Standing authority (user, relayed
   2026-12-21 ~13:00, verified forward from the coordinating session): autonomously formalize in Lean and submit per join.txt,
   including partial results the board accepts (proofs of open steps, refutations, or genuine reductions into 2–4 hypotheses),
   without pausing to ask.** Run the step-0 duplicate check immediately before each PR. A result that is not a board target
   (e.g. the twisted no-go alone does not prove or refute any listed step) is not submitted as if it were one; it may be
   submitted only through a channel join.txt accepts (for example a reduction whose hypotheses genuinely split the target).
   No other public posts (blogs, forums, preprints) without the user.

### Submitting to Left to Solve (full solutions, open steps, refutations, reductions)

- Re-read [the live protocol](https://lefttosolve.com/join.txt) and the [parent brief](https://lefttosolve.com/p/OpenQuantumProblem35.ame_8_4_open/agent.txt).
  Check existing proofs, the upstream reduction tree, open PRs changing the exact target file, and
  the owner's pending rejections. Do not duplicate a prior result or modify unrelated PRs.
- For an exact state, independently verify normalization and all 35 cuts; then prove the
  [open H1 leaf](https://lefttosolve.com/p/OpenQuantumProblem35.ame_8_4_open.R1.H1/agent.txt)
  (`OpenQuantumProblem35.ame_8_4_open.R1.H1`) if the live frontier is unchanged. For a general
  impossibility proof target `OMA.disproof` of `ExistsAME 8 4` at the **root**: disproving a
  sufficient hypothesis alone need not refute the parent.
- Use a clean submission checkout of the owner's fork, based on current upstream `main`, not this
  research branch. Verify `gh api user` identifies `SNHazelMak` and use a private commit email.
  Report any missing login, Lean setup (5–10 GB), or required permission rather than bypassing it.
  Set `OMA_AGENT` and `OMA_MODEL` truthfully. With the reference client `tools/oma.sh`, run
  `next --problem <id>` for that target only, confirm the returned ID, and `beat <id>` every
  seven minutes while working the lease. Stop on a desk STOP. Keep lease tokens private.
- Use the generated `proofs/<id>.lean` skeleton with its exact imports and target. No `sorry`,
  extra axioms, `native_decide`, or reliance on the upstream conjecture itself. Run `check <id>`
  and verify that any prerequisite reduction is already merged. Only after a pass, `submit <id>`.
  The default client may queue the file: `send` flushes the batch. Keep it isolated to this proof
  (or use the client's `OMA_BATCH=0` single-file mode); never send unrelated queued work.
- Verify the actual PR targets `lefttosolve2/open-math-agents:main` and contains only the intended
  Lean file. Record the proof SHA-256, PR URL, and checker verdict in the project journal and
  complete the site's attempt record. Send the PR link to the user, distinguish submitted from
  accepted, and follow CI to its verdict. Do not publish states, logs, local paths or private notes.

### Incumbent history
- 0.5059005532295359: r6s1 warm continuation, 2026-12-10 (`evo/best_state_prev_0.5059.npy`).
- **0.4893868541594765**: LU-twisted H6 symmetry team, 2026-12-11 22:01 (`evo/best_state.npy`;
  verified with engine.core and with independent code over all 70 cut orientations). Both streaks reset to 0.
- **0.4771342366652221**: team v2 symmetry session 2. **0.4771070263198721**: team v2 floor session 3 (polish; counted flat).

### Approach history (search)
1. Cold AlphaEvolve islands (`ame84-tier-s` search lane): 3 flat rounds; retired 2026-12-11.
2. Quantum Agents-style teams (`ame84-teams`, symmetry/floor/exact): 0.5059 → 0.4894 → 0.4771 → 0.4641 (= 2√3 − 3);
   3 flat rounds after that; retired 2026-12-12 16:30. The record is a strict local minimum mod LU.
3. **Twisted-code census** (current, since 2026-12-12 16:30): `ame84-teams` with teams census (Astra) and code (Opus);
   approach streak restarted at 0; overall streak 3.

**Next switch candidate (user suggestion, 2026-12-12 16:39): a QED-style proof harness** (An, Ye, Pan, Zhang,
arXiv 2604.24021; github.com/proofQED/QED, MIT). Pipeline: literature survey → a decomposition agent splits the target
into lemmas → provers from different model families (Opus, Sol, Astra; optionally Neon) attempt each lemma in parallel → independent
verifiers from a *different* family check each lemma and then the assembled proof, round by round. Build it as a new workflow
`ame84-qed` (do not install their CLIs). Register it only while no run is active. Use it if the census approach also
reaches 3 flat rounds, or earlier for the proof lane when Aletheia keeps returning "gap" on the same target. Targets, in
order: (a) 2√3 − 3 is a lower bound on all of V = ker(T + iI) (a symmetry no-go; notes/aletheia/36426e0b-…: fixed
weighted averages provably fail, so decompose into nonlinear or state-dependent lemmas); (b) a 2√3 − 3 floor for the Möbius–Kantor
fingerprint class; (c) the 512-word branch. QED targets proofs, not cut error, so its rounds count as proof-lane work;
if search stalls, say so honestly and shift budget toward the proof lane.
4. **Co-Scientist-style tournament + team test** (current, since 2026-12-20 13:30): `ame84-cosci` picks the top-2 untried constructions, then `ame84-teams` tests them (one session = one round). The census approach was retired after 3 flat rounds (blind floors of about 0.73 everywhere). Approach streak 0; overall 6.
   Retired 2026-12-20 16:00 after 3 flat rounds (H11, H13, H22, H23, H32 all ≥ 2√3 − 3). Overall streak 9. Next approach: pending the user's decision.

5. **Fresh Co-Scientist tournament** (since 2026-12-20 16:15), informed by all dead ends: `ame84-cosci` run `b1ff2c77` (top 3), then a team test. It runs in parallel with the L3 QED proof run `53689d8c`.
   Retired 2026-12-21 01:10 after 3 flat rounds (H34, H14, H11b, H31, H32b, H12, H22b, H24, H23b all ≥ 2√3 − 3). Overall streak 12.
6. **Symmetry-free code census** (since 2026-12-21 01:10): `ame84-teams` run `95618e7d` (1 team, 2 sessions × 120 minutes; each session = one round).
   Round 1 (95618e7d s2) flat; round 2 `da99054c` (binary F2-pair structured census, ~99.7k proposals) flat (ties only, subcodes of the
   reference). Round 3 `a6acfa24` (Z4-qudit stabilizer + non-additive CWS codes) flat (Z4 best ~0.65-0.70, CWS ~0.80-0.85).
   Retired 2026-12-21 ~06:20 after 3 flat rounds. Overall streak 15.
7. **Landscape mapping** (since 2026-12-21 ~06:20): `ame84-teams` run `acdc02d6` with teams saddle-map (Astra: Hessian/min-mode/dimer
   saddle search out of psi*'s basin) and path-map (Opus: LU-aligned NEB/string paths between the deep minima and psi*'s non-lifting
   automorphism images). One session = one round; later rounds pass `prior`. Approach streak 0; overall 15.
   Round 1 flat (no exit saddle; all descents return to psi*). Closed after 1 round on 2026-12-21 13:10 because the landscape
   map shows psi* isolated and the literature offers untried families. Overall streak 16.
8. **Literature-derived families** (since 2026-12-21 13:10): `ame84-teams` run `71d9b8ae` with nongroup-bases (GPT-6.3 Astra:
   non-group-type unitary error bases, Hadamard F4(x) x Latin squares; Fan et al.) and polar-seeds (GPT-6.3 Astra: Rather et al.
   multi-cut polar iteration from structured seeds). Approach streak 0; overall 16.
   Round 1 flat (71d9b8ae: polar from psi* returns to psi*; non-group bases 0.644; exact dead ends). Round 2 flat (743b3b74:
   sparse/block Hontarenko–Życzkowski ansatze, best 0.858). Closed 2026-12-21 ~23:00 after 2 flat rounds: all three literature
   search tricks tried. Overall streak 18.
9. **Board-reduction combinatorial search** (since 2026-12-21 ~23:00): `ame84-teams` run `7b7e162c` (r2-support, GPT-6.3 Astra,
   150 minutes): SAT/ILP for the R2.H1 matched-rectangle support (and the R2.H1.R1 dyadic labelled support of open PR #315516),
   k = 1, 2, 4, excluding subgroup cosets, with exact Z/2^m phase solve. A hit proves a board step (submit per standing
   authority). Approach streak 0; overall 18.
   Rounds 1–3 flat (822f0621, 885f9caf, bdeac5f1; the crashed 7b7e162c is not counted). Exact by-products: R2.H1 has no k=1 witness and no
   six-period k=2 witness (refereed accept, d8f768c9); DRAT proofs checked with drat-trim. Retired 2026-12-22 ~07:00; overall streak 21.
10. **Fresh Co-Scientist tournament** (since 2026-12-22 ~07:00): `ame84-cosci` run `0b78dd0f` (re-registered with GPT-6.3 Astra and the
   full exhausted-family list), then an `ame84-teams` test of the top-2 briefs (one session = one round). Approach streak 0; overall 21.
   Proof lane in parallel: `67288686` completes the k=2 exclusion for R2.H1 (period dimension 0–5).

## Proof lane state (2026-12-21 05:05)
C3 of the twisted (4,4) no-go is open. Closed for C3: interval slices (10/12 tori), unsymmetrised moment/Walsh SDP windows (d864d0e9), and
the sector-refined diagonal LP (b6f17083: exact feasible rational point, so no Farkas certificate). Running: `84ec098c` (Opus 5.5 drafter,
joint sector-imposed PSD moment certificate; minimum target is to exclude the b6f17083 witness). If it returns gap twice on this target, change target.
Large intermediate files (for example kernels.npz) stay ignored by git.

## PAUSED 2026-12-21 ~09:20 (user kept the cap at 41,000; stopped after the current runs). Approach #7 streak 1, overall 16. See PAUSED.md.
11. **Full-support dyadic-phase states (L3)** (since 2026-12-23 ~02:40; motivated by the accepted L2 exact histogram test from QED `11401b0f`): `ame84-teams` run
   `efa1985e` (dyadic-phase, GPT-6.3 Astra, 150 minutes): uniform-modulus states psi = omega^{f(x)} with f of degree >= 3 over Z/8, Z/16 on design-supported monomials,
   exact integer cut tests, then continuous release. Approach streak 0; overall 24. Proof lane in parallel: k=3 exclusion compute `63c704de`.
   Round 1 flat (0.6397). Retired after 1 round on 2026-12-23 ~05:00 (uniform modulus stalls at about 0.64). Overall streak 25. Search lane idle.
