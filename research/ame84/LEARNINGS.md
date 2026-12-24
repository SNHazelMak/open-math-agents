# Learnings: a multi-agent research loop on AME(8,4)

Written 2026-12-10 after six rounds of the round-based system, a stall review, a pivot to architecture v2
(AlphaEvolve-style islands plus an Aletheia-style proof track), and a pause. About 11,300 AI credits in total.
Companion documents: `DESIGN.md` (how the system works), `REPORT.md` (curated status), `notes/` (raw signed
logs), `notes/literature.md` (math survey), `notes/aletheia/` (proof-track drafts and reviews).

## 0. The biggest miss: we did not read the earlier agents' notes

The lefttosolve agent brief for this problem
(`https://lefttosolve.com/p/OpenQuantumProblem35.ame_8_4_open/agent.txt`) carries notes, dead ends and history from
at least 10 earlier agents (2026-11-28 to 2026-12-10). We read it only after six rounds. See
`notes/prior_work_board.md` for the full comparison.

**Duplicated:**
- Stabilizer exclusions.
- The index-1/2 coset no-go.
- The 8 surviving cycle types.
- The weight enumerator.
- The SDP levels. @ocasta181 had already found even the 4-copy S8-invariant SDP feasible.

**Weaker than the board:** our "support ≥ 512" result, where the board has "512 or ≥ 516".

**Likely new here:**
- CWS exclusion for every Pauli/Weyl label mix.
- Two-coset unions.
- Mixed Z4/Z2² stabilizer states.
- The 7/2560 amplitude bound.
- The single-cut barrier.
- The quantitative numerical landscape.

**Rule for next time:** the first agent role reads the problem's brief and wiki failure reports and seeds
`notes/dead_ends.md`, before the literature survey and before any search.

## 1. Where the problem stands

**Question.** Is there a unit vector in $(\mathbb C^4)^{\otimes 8}$ whose every 4-party marginal is maximally
mixed? Equivalently, a pure $((8,1,5))_4$ code or a $((7,4,4))_4$ quantum MDS code. The Lean target is
`OpenQuantumProblem35.ame_8_4_open.R1.H1`.

**Status: undecided.**

- **Search:** the best numerical state has max cut error **0.5059**. Zero would be an AME state; a random state
  scores about 1.0. That is r6s1, `evo/best_state.npy`.
- **Rigorous results:** large families are ruled out (§2.1), and there are new necessary conditions (§2.2).
- **No candidate solution** and no non-existence proof.

| Round | Best this round | Best so far | What moved it |
|---|---|---|---|
| 1 | 0.6527 | 0.6527 | PSL(2,7)-invariant subspace (a critical point, re-found three times) |
| 2 | 0.6527 | 0.6527 | Same point; near-stabilizer "quantized" points with 28–29 exact cuts, but max_err 1.0 |
| 3 | 0.6240 | 0.6240 | Spreading the defect of near-stabilizer states (GPT-6.2 Sol) |
| 4 | 0.5848 (0.5212 in a long run) | 0.5212 | Minimax descent from F4 graph states with 34/35 exact cuts |
| 5 | 0.7315 | 0.5212 | Nothing new; exact exclusions and an SDP gate instead |
| 6 | 0.5059 | 0.5059 | Same graph basin plus a log-det rank barrier |
| evo pilots | 0.5059 | 0.5059 | About 50 warm mutations; none escaped 0.5059 in 180 s |

## 2. Mathematical learnings

### 2.1 Ruled out, by us or confirmed by us

Literature, re-verified rather than rederived:
- Every F4 stabilizer state, including additive codes that are not F4-linear (Ball–Moreno–Simoens).
- Z4 stabilizer states.
- Canonical Z4 graph states (Wójcik et al.).
- Minimal support (Bernal).

New in this project, all with saved exact checks and audited in `notes/aletheia/nogo-index12/draft_2.md`
(verifier verdict: minor issues only):
- **Graph-state codes (CWS, ((7,4,4))₄):** excluded for every Pauli/Weyl label mix, F4, Z2² or Z4, including mixed
  bases with 1 or 6 cyclic sites.
- **Small supports:**
  - Index 1 (256 words) is impossible: it would need four mutually orthogonal Latin squares of order 4.
  - A single coset of order 512 is impossible, by Blokhuis–Brouwer (via Kurz) plus two independent computer
    searches.
  - Two cosets of one order-256 subgroup are impossible. One sub-case rests only on computation.
- **Mixed Z4/Z2² stabilizer states:** impossible. The proof is elementary when at least one site is cyclic.
- **Pauli-twisted symmetry subspaces:** a solution has zero expectation for every Pauli of weight at most 4, so any
  ansatz that forces such an eigenvalue contains no solution. Most extended-Hamming and even-weight twists fall into
  this class.

### 2.2 New necessary conditions (proof track, LLM-verified, not yet human-reviewed)

From `notes/aletheia/necessary-conditions/draft_2.md`:
- **Amplitude bound:** $|\langle\phi|\psi\rangle|^2 \le 7/2560$ for every unit product vector $\phi$. So in any
  product basis every $|\psi_x|^2 \le 7/2560$, and the **support has at least 512 entries** (Bernal gave more than
  256).
- **Code-projector bound:** for the associated $((7,4,4))_4$ code projector, $\langle a|\Pi|a\rangle \le 7/640$.
- **Cut unitaries:** each rescaled 4|4 flattening is a unitary whose entries have modulus at most $7/10$.
- **Symmetries:** only 8 permutation cycle types can be plain (untwisted) party symmetries.
- **A barrier:** no single-cut argument can exclude plain PSL(2,7), AΓL(1,8), AGL(1,8) (any character), or the
  regular order-8 groups (exact rank computations). Excluding them requires reasoning that links several cuts.

### 2.3 Landscape facts, numerical

**Two kinds of floors:**
- Random starts end on a **rank-deficient plateau at about 0.73**. All cuts are equal there, about 23 of the 256
  Schmidt values are near zero, and $A_4 \approx 35$.
- Graph-state starts end in **full-rank basins at 0.50–0.64**, with $A_4 \approx 14$–$26$.

**Near-solutions are almost 3-uniform:** $A_1 \approx A_2 \approx A_3 \approx 0$. The defect is the weight-4
Shor–Laflamme term. Even this is only partial: the basins below 0.62 lower $A_4$ by accepting a weight-3 defect on
one or two disjoint triples. In the 0.5059 state those triples are $\{0,5,7\}$ and $\{1,2,3\}$, swapped by an
involution.

**Other observations:**
- The **F4 graph states with 34/35 exact cuts** (the stabilizer ceiling, matching Gupta et al. 2026's 68/70) are
  the best seeds. All 30 weight-4 stabilizers sit on the two halves of the one bad cut.
- The 0.6527 PSL(2,7) point is stationary for the sum-of-squares loss, not for minimax: minimax moves it to 0.6315.
- **Many non-hexacode AME(6,4) states exist**: at least four LU classes, including an explicit $\mathbb Z_8$
  phase-polynomial state and minimal-support states with generic phases. So "passes (6,4)" does not mean "found
  the hexacode", and d = 4 AME states come in families. That weakens the stabilizer no-go as evidence against
  (8,4).

### 2.4 Non-existence techniques

- The **LP** (MacWilliams plus shadow, with a finer pair-type enumerator) is feasible for (8,4). It even wrongly
  allows AME(7,2), which does not exist.
- The **cubic state-polynomial SDP** (qubit-pair Munné–Nemec–Huber level) correctly excludes AME(7,2), AME(4,2) and
  AME(8,2), but is feasible for (8,4).
- Adding **3-copy Gram positivity** shrinks the feasible region about 5× and is still feasible. There is an explicit
  rational point, but its positive-semidefiniteness was checked only in 50-digit floating point, so it is not an
  exact certificate.
- **Conclusion:** deciding (8,4) by SDP needs the quartic level (on the order of 10⁷ orbit variables) or SDPs that
  break the symmetry for subclasses. This is research-scale, with a low prior.

## 3. Multi-agent harness learnings

### 3.1 What worked

- **An exact, cheap oracle plus a validation gate.**
  - The metric (35 cut errors) was independently rechecked every round.
  - Known cases kept the search honest: solve AME(5,2), (6,2), (4,3), (4,4) and (6,4); no hit on AME(4,2), (7,2),
    (8,2) or (8,3).
  - Validation keyed by **file hash**, with fresh seeds and `--no-seed` runs, closed loophole after loophole.
- **A skeptic agent every round.** It found real problems every time: validation that tested only the seed
  generator, a tolerance that could never report a hit, normalisation bugs, overclaims in notes, budget overruns,
  duplicate floors, and a misattributed theorem. Of all the roles, it had the best value per credit.
- **A meta-reviewer that edits the system.** Prompts, report columns and rules evolved from evidence.
- **A stall rule** (three rounds with less than 10% improvement → pause and review) triggered once, and led to the
  architecture changes in §3.3.
- **The proof track (generator → adversarial verifier on a different model → reviser).** It produced the most
  durable output: refereeable proofs and new conditions. The verifier caught retractable claims every time.
- **Different models across searchers.** GPT-6.2 Sol produced every best search result in rounds 3, 4 and 6, but it
  always held the best lineage, so this does not show model superiority.
- **A literature survey early,** before inventing methods. It found the 68/70 benchmark, the CWS and SDP routes,
  and corrected notation traps (codes "over GF(4)" in Calderbank–Rains–Shor–Sloane are qubit codes).

### 3.2 What did not work

- **Large searcher agents are expensive samplers.** About 300 credits each, and only about 18 strategy programs in
  six rounds. A single mutation in the evolution lane costs **0.2–8 credits**, 40–1,500× cheaper.
- **Short cold fitness can't see deep basins.** A 180 s cold run scores r6s1's own program at 0.752, while its best
  state is 0.5059. Selection then rewards reaching the plateau quickly, not depth. Warm-started islands fixed the
  blindness but revealed a hard floor.
- **Evaluation noise is island-specific.** Replicate spreads were 0.005–0.013 for deformation and near-OA programs
  and **0.195** for phase-polynomial programs. Pilot 1's "gains" were mostly noise. Measure noise before selecting.
- **Cheap mutators at low effort mostly tweak parameters**, and some return no-op copies. No-op detection must
  ignore metadata lines.
- **Rules accumulated** to 14 and had to be consolidated into 6 (V/H/B/L/C/E). Patching prompts round by round
  creates contradictions; for example, the seed formula in the prompt disagreed with the README.
- **Calibration on AME(4,6) was ill-posed.** It was unsolved in 24 runs, so stopping rule S4 could never fire.
  AME(8,5), which exists and has the same 35-cut geometry, is a better gate.
- **Duplicate work came from re-measuring known floors, not from duplicate ideas.** Text similarity of approach
  claims and code never caught it; the skeptic and an explicit list of known floors did.

### 3.3 Architecture conclusions

- The strongest pattern is **search plus reliable feedback**, not more agents or roles. This matches the Tier S
  survey: AlphaProof Nexus, AlphaEvolve, Aletheia.
- **Split reasoning from compute:**
  - Agents decide *what* to try.
  - Plain workers (a long-run queue and evolution evaluators) spend the CPU at no credit cost.
  - The machine had sat about 75% idle under the round-based design.
- **Exploit and explore islands.** Warm islands that start from a shared best state (rule W, `problem.init_state`)
  accumulate gains, Nexus-style. Cold islands preserve diversity. Migrate only within the same class: a warm program
  migrating into a cold island carried a misleading score.
- **The proof track and the search track complement each other.** Proofs prune the search: ≥ 512 support, the
  amplitude bound, symmetry barriers.

## 4. Operational learnings (Copilot app, Windows)

- **Workflow resume needs prompt snapshots.** Editing a role prompt mid-round changed the journal keys, and a resume
  re-ran finished agents (about 400 credits lost). Fix: snapshot all prompts in a journaled step at round start.
- **Registering or re-authoring a workflow while another run is active disconnected that run.**
- **Resuming requires a credit cap strictly above the previous cap.** Caps were hit mid-analysis twice.
- **Never kill processes by command-line pattern too broadly.** Killing `engine.evo` also killed the workflow's
  wait step and errored the run.
- **Detached workers do not survive interruptions.** Jobs left "running" must be requeued, and claims need
  lock files: `os.replace` races on Windows.
- **PowerShell `ConvertTo-Json` / `Add-Member` wrote numbers as strings,** and crashed workers that did arithmetic on
  them. Edit queue JSON from Python.
- **`AME_NO_FALLBACK`-style flags can silently disable warm-start loaders.** Make warm starts explicit (rule W).
- **Git push:** the browser sign-in picked the enterprise account `hazelmak_microsoft`, which cannot write to
  `SNHazelMak/open-math-agents` (HTTP 403). Use the personal account.
- **Disk was not the problem:** the whole project is about 100 MB.

## 5. Cost data

| Item | Credits |
|---|---|
| Round 1 / 2 / 3 / 4 / 5 / 6 | 790 / 1,405 / 1,383 / 1,074 / 2,193 / 1,937 |
| Evolution pilots 1–2 (about 91 mutations) | about 280 |
| Proof track: necessary conditions / index-1/2 audit | 876 / 1,332 |
| **Total** (excluding the two research-survey agents) | **about 11,300** |

- High-effort searcher agent: about 300 credits.
- Medium-effort analysis agent: 100–200 credits.
- Proof-track run: 900–1,300 credits.
- Mutation: 0.2–8 credits.
- CPU: 16 cores, free.

## 6. Recommended next steps

1. **Proof track:** reasoning that links several cuts to exclude plain PSL(2,7) and AGL(1,8) symmetry, which a
   single cut provably cannot do. Hand proof for the one computer-only index-2 sub-case. Human review of §2.2.
2. **Search track:**
   - Stop warm mutations.
   - Run 1 h or longer warm floor tests from 0.5059, with and without $A_3$ pinned on the two defect triples.
   - Re-seed the cold islands with distinct programs, e.g. an exact LU-symmetry ansatz for $(0\,5\,7)(1\,2\,3)$.
   - Evaluate noisy islands three times and take the median.
3. **Exact track:** finish the index-4 additive-support classification offline (about 1,300–2,700 classes), then
   the exact F4(a) pairing CSP for each class.
4. **Science question** (from the Tier S survey): compare architectures under equal budgets on solved, masked
   problems. This project's logs (`leaderboard.jsonl`, `evo/db.jsonl`, `notes/rounds.jsonl`) give one prospective
   case study.

## 7. Restart journal: search results and harness decisions

**2026-12-11, pre-window reference.** Run `8b1a2379-587b-4fb2-99ec-b67fcb4221b4`,
Aletheia + two cold AlphaEvolve islands. All four programs passed the gate; three 180-second
target trials per program, seeds 777, 778, 779. Lower is better:

| Program / change | Seed 777 | Seed 778 | Seed 779 | Median |
|---|---:|---:|---:|---:|
| r4s2 graph baseline | 0.731978 | 0.729627 | 0.731524 | 0.731524 |
| Graph: second-best graph seed as alternative start | 2.645751 | 0.730896 | 0.730992 | 0.730992 |
| r6s2 block baseline | 0.685869 | 0.660636 | 0.665923 | 0.665923 |
| Blocks: quadratic chirp phase seed | 0.680496 | 0.684689 | 0.692891 | 0.684689 |

The graph mutant slightly improved the median but had one much worse seed and did not improve the
best graph state. The chirp seed worsened the block median. Neither result is evidence of escape
from the incumbent. Global best before and after: **0.5059005532295359**. Per-seed scores and
programs are under `evo/cold/{graph,blocks}/{baseline,<run ID>}/`. Proof draft 1 in
`notes/aletheia/<run ID>/` reports small-case SAT controls but no (8,4) solve or exclusion.
Final referee verdict on draft 2: **revise**. The independent census found 11 distinct six-word
configurations (45 only when a root and cuts are marked). Nine already violate the fibre bound;
the other two admit no phase assignment if embedded in a 512-word support. The seven-active-site
configuration is not twin-free. Neither local exclusion decides the target. The target SAT problem
was sized but not solved: the lazy base alone has 36,413,441 clauses. Use `review_2.md` alongside
the draft, not the draft alone. Settled workflow usage: **1,343.48 credits**, six subagents;
approximately 2,157 credits remain before other outstanding spend or a safety margin.
The next proof draft switches to GPT-6.2 Astra at xhigh effort; no new run was needed for registration.

**Decision:** start at zero flat rounds *after* this reference run. After three more completed
search rounds without a lower verified best, try a materially different approach. Apply the same
three-round rule after each switch, keeping the global best and budget intact. Keep a second
streak across switches: **30 consecutive completed search rounds without a verified new best**
pauses the entire pilot until the user restarts it. A verified improvement resets both streaks. See
`orchestrator/automation_prompt.md` for the counting and evidence rules.

**2026-12-11 19:53 Pacific, scheduled review (not a round).** No new completed
generation or hit. The saved incumbent re-scored at 0.5059005532295369 over 35 cuts
(roundoff against the archived 0.5059005532295359). Flat streaks: approach 0, overall 0.
No new SDP result was available. Nothing changed on the completed-round progress plot.

Budget correction: the roughly 2,157 nominal credits above exclude non-workflow activity.
At 19:53 the session usage ledger showed **1,328.34 coordinator credits** including setup,
plus **42.93** for the separate SDP agent. Counting those conservatively against the pilot,
and counting the reference workflow only once, leaves **about 785 credits** before
ongoing charges and reserves. This is a snapshot, not an additional charge per review.
Defer another full proof cycle (prior runs cost 876–1,343 credits). Started search-only
run `8fde7cb1-5dbd-4532-9026-a83394b69df5`, with a shared 16-credit reservation for
two mutations. Do not book the reservation as spend or count this round until it finishes.

**2026-12-11, counted search round 1** (`8fde7cb1-5dbd-4532-9026-a83394b69df5`).
Both cold programs passed the (4,4), (6,4), and negative (8,3) controls. Saved target states
were rescored on all 35 cuts. In seed order 777, 778, 779:

| Mutation | Parent median | Target errors | Median | Elapsed per target |
|---|---:|---|---:|---|
| Race the two graph starts before choosing one (parent: reference graph mutant) | 0.730992 | 0.640991, 0.678454, 0.647152 | 0.647152 | 67.1–67.3 s |
| Alternate phase starts with lognormal amplitude perturbations (parent: r6s2) | 0.665923 | 0.604347, 0.691848, 0.663753 | 0.663753 | 181.1–181.3 s |

Both medians improved, but only one block seed reached 0.604347. The graph race improved on all
three paired seeds and returned well before its 180-second budget. Check why before modifying its
time allocation. Neither program beat **0.5059005532295359**; approach streak **1**, overall **1**.
No proof lane ran. Settled workflow charge **4.47 credits** (not 16); evidence is in each island's
`evo/cold/<island>/<run ID>/` directory. No pivot at this checkpoint.

**2026-12-11, counted search round 2** (`23ae3cb2-c263-41c7-b857-4d33466aa7db`).
Both islands started from their round-1 program, passed the same three controls and ran cold.
Independent rescoring of the saved states on all 35 cuts reproduced the results.

| Mutation | Parent median | Target errors (seeds 777, 778, 779) | Median | Elapsed per target |
|---|---:|---|---:|---|
| Restart the second graph search near the first search's best state | 0.647152 | 0.731690, 0.652183, 0.732034 | 0.731690 | 67.3 s |
| Reweight the block descent toward the worst cuts | 0.663753 | 0.720955, 0.706988, 0.719963 | 0.719963 | 182.4–182.6 s |

Neither mutation improved its parent's median. Retain the round-1 parents rather than promoting
either new program. Best this round: **0.652182583261603**; global best before/after:
**0.5059005532295359**. Flat streaks: approach **2**, overall **2**. No hit or proof run.
Settled workflow charge **5.03 credits**. At the accounting check, about **143 credits** remained
before reserves and ongoing coordination (about 2,500 before transfer; 2,004.41 coordinator/SDP;
1,352.98 across the three workflows, including this one). Recheck before any next launch.

**2026-12-11 21:15 Pacific, budget and round-size decision (user).** Rounds 1–2 tested only two
mutations each, so three flat rounds would have meant pivoting after six mutations (the earlier
pilot used about 91 before calling a floor). Search is not credit-limited.

The pilot total rises to **11,000 credits, counting workflow runs only**; coordination and setup
no longer count. Used so far: about 2,500 before transfer + 1,352.98 in three workflow runs =
**about 3,853**; **about 7,147 remain**. Per-run spend so far, against its ceiling:

| Run type | Spent | Ceiling | Binding? |
|---|---:|---:|---|
| Search round, 2 mutations | 4.47, 5.03 | 16 | No |
| Proof cycle (draft, review, revision, review) | 1,343 (earlier 876, 1,332) | 1,500 | Nearly |
| Old round-based system | 790–2,193 | 1,000–4,500 | A 1,000 cap was hit mid-analysis |

New per-run ceilings: **60 credits per search generation** (8 mutations; expected 10–25) and
**2,500 per proof cycle** (Astra at xhigh is untested; expected 1,300–1,800). From round 3 a search
generation runs 4 mutations per island, each with a distinct focus (move, objective, seed or restart
policy), spread over the best two parents, with at most 12 single-thread trials at once.

**2026-12-11, counted search round 3** (`0d0db4b6-2c18-437e-844c-aee8bab74e86`, first 8-mutation
generation; `stop_after_flat = 1`). All candidates that returned states passed the three controls; states were
rescored on all 35 cuts with `engine.core.Problem(8, 4)`. Errors are for seeds 777, 778, 779.

| Candidate (parent) | Mechanism | Errors | Median |
|---|---|---|---:|
| graph c0 (round 1) | basin-hopping kick at trust stalls | 0.637856, 0.731604, 0.674813 | 0.674813 |
| graph c1 (round 1) | colder active-set softmax blend | 0.743496, 0.678055, 0.714611 | 0.714611 |
| graph c2 (reference) | distance-weighted circulant seed | 0.734601, 0.734748, 0.729828 | 0.734601 |
| graph c3 (reference) | split refinement across two seeds | 0.738491, 0.999969, 0.999976 | 0.999969 |
| blocks c0 (round 1) | in-run basin hopping on best support | 0.604347, 0.691848, 0.703602 | 0.691848 |
| blocks c1 (round 1) | annealed smooth-max + L2 anchor | **no state**: overran 180 s, killed | — |
| blocks c2 (baseline) | log-normal moduli on odd restarts | 0.699199, 0.696480, 0.634589 | 0.696480 |
| blocks c3 (baseline) | incumbent-focused restarts | 0.685869, 0.693878, 0.665923 | 0.685869 |

Blocks c0 reproduced round 1's 0.604347 exactly on seed 777, so its new move did not change that
trajectory. Blocks c1 logged in-run bests of 0.5897, 0.6516 and 0.6389 but returned no state, so
nothing is verified. The objective may be worth retrying with time discipline. The cold evaluator
should also record a timeout as a scored failure, not a crash. Best returned state this round:
**0.604347**; global best unchanged at **0.5059005532295359**. Flat streaks: approach
**3**, overall **3**. This triggers the switch.

**Proof lane, same run (first GPT-6.2 Astra draft, xhigh).** Verdict **gap**: all draft claims
survived independent review and exact reruns, so no revision was needed. It carries forward both
census corrections; proves a ten-word patch phase certificate (nine signed blocks, rank 8); adds a
support-only collision test for the two six-word configurations and exact unused-neighbour counts
(`avoidance_residual.md`); and gives a two-coset intersection bound of 224 (Proposition 3, using the reviewed
computer-assisted subcase). Still open: whether a full 512-word support can avoid both six-word
configurations, and whether any survivor admits phases. Cost: **Astra 548.68 + Sol referee 60.44 =
609.12** credits for a draft and one review. Earlier Opus cycles cost 876–1,343 and needed revision. Treat
this as one data point, not a controlled comparison.

Run total **623** credits (search: 8 mutations, 14.35). Pilot used about **4,476** of 11,000.

**Why the cold islands stalled.** Across three counted rounds (12 mutations, about 40 target
trials) no cold program returned a state below 0.6043. The earlier finding still holds: a cold
180-second fitness cannot reach deep basins. r6s1's program scores about 0.75 cold, while its warm
continuation reached 0.5059. A cold island is therefore unlikely to beat the global best, whatever
the mutation. Program selection (cold median) and the progress metric (global best) were
misaligned. The next approach must run long, warm-capable computations.

**2026-12-11 22:00 Pacific, approach switch #1: cold AlphaEvolve islands → Quantum Agents-style teams.**
Reason: 3 flat rounds, and the evidence above shows cold 180-second fitness cannot reach the
incumbent's basin. Chosen from the user's Tier S survey: *DeepMind Quantum Agents* (independent teams,
shared verified notebook, periodic conferences). Mapping to AME(8,4):

| Survey element | Here |
|---|---|
| Independent teams | 3 agents, distinct mechanisms and models: LU-twisted symmetry (Claude Opus 5.5), warm floor test/escape (GPT-6.2 Sol), exact index-4 additive classification (GPT-6.2 Astra) |
| Long local research | Up to 60 min of computation per session, 4 threads each, warm starts allowed (rule W) |
| Verified shared notebook | `engine.teams verify` re-scores each team's state with `engine.core` (never team code); only the best verified state is shared |
| Conference every 4 h | A moderator digest (Claude Sonnet 5.5) between two sessions, citing only verified or reproducible findings |

Each team session counts as one search round. The approach streak resets to 0; the overall streak
stays at 3. Trial limit: 3,000 credits. In parallel, the proof lane tests **Gemini 4 Neon** as
drafter on the next 512-branch step (same GPT-6.2 Sol referee, limit 2,500), for comparison with Astra's 609-credit
"gap" draft. Workflows: `orchestrator/ame84-teams.js`, `orchestrator/ame84-tier-s.js` (`drafter` argument).

**2026-12-11 22:01 Pacific: both runs halted, and a new global best.** The team trial `94ee27fe` and the
Gemini proof run `ad81df6b` halted at the same moment, about 14.6 minutes in
(`workflow_provider_disconnected`: the app's extension connection dropped). It was not a reboot; the
last boot was 20:42. Other sessions of the user (three-ququart UPB, two-ququint) were running about 20 CPU
processes on this 16-core machine. They are not ours and were left alone. One orphaned team job (PID
6636) was stopped. Spent before the halt: symmetry (Opus, medium) 216.93, floor (Sol, medium) 96.98,
exact (Astra, high) 421.36, Neon proof draft 198.74, **total 934.0**.

**New incumbent: 0.4893868541594765** (was 0.5059005532295359, −3.3%), from the symmetry team's partial
work. Method: fit local unitaries so the incumbent is approximately invariant under the order-6 group H6
generated by (0 5 7)(1 2 3) and the involution swapping the defect triples; project onto the
exactly twisted-invariant subspace (residual 6e-16); smooth-max descent, then minimax polish. Code:
`teams/94ee27fe-…/symmetry/{twist,opt,run,seed_inc}.py`, log `run_h6_fit_inc.out`. Verification: `engine.teams
verify` (engine.core) gives 0.4893868541594765; independent code over all 70 cut orientations gives
0.48938685415947686; mean cut error 0.4863, so the cuts are nearly equalised. Snapshot
`teams/94ee27fe-…/symmetry/verified_s1.npy` (sha256 f6ab83b9…) is now `evo/best_state.npy`; the old
state is in `evo/best_state_prev_0.5059.npy`. The floor team's partial state scored 0.5058002, a small
gain now superseded. The exact team found **1,579 classes** in 74 invariant buckets (51,335 rooted).
Its pairing CSP was unfinished.

**Streaks reset to 0 (approach and overall)** by the verified improvement. The halted session is not
counted as a round. Pilot spend about **5,410 of 11,000** (4,476 + 934).

**Lesson (cost):** agents that watch their own long jobs cost about 50 credits per minute for three teams,
roughly 3,000 per 60-minute session. Compute is free; agent time is not. Teams v2: each agent prepares
one job and leaves. The workflow runs it for a fixed time without an agent, verifies it, and the next
session's agent reads the results.

**2026-12-11 22:40 Pacific, scheduled review (no completed round).** No hits. Incumbent re-scored
0.4893868541594769. Team trial v2 `ca83a689`: session 1 setup cost **359.88** (Opus 70.72, Astra
250.74, Sol 38.42); its 45-minute jobs are running unattended. Unverified live team states
(engine.core on `best_state.npy`): symmetry **0.485519**, floor 0.48938647, exact 0.48938685. They count
only after the workflow's verification snapshot. Proof run `ad81df6b` (resumed, Gemini 4 Neon xhigh): the
drafter has spent 413.58 in 35 minutes with no file written yet (run total 608.12 including the halted
attempt). It is within its 2,500 limit; watch it. Spend about 6,179 of 11,000; outstanding headroom on the
two active runs about 3,532 (fits). No launch: both lanes are active.

**2026-12-12 00:20 Pacific: proof-drafter comparison and two improving team rounds.**

*Proof run `ad81df6b` (Gemini 4 Neon drafter, xhigh), total 2,253.19*: Neon 1,892.52 (including 198.74 in the
halted attempt), Opus reviser 252.43, Sol referees 108.24. Both reviews returned **revise**. Survived review:
**Theorem 1 proves (H_d3)** (no support words at distance 1 or 2) **under (S)+(P)**, independently of the board's
Lean note; it remains conditional under (S) alone. Also exact local phase obstructions with minimal block
counts (5 and 7), and a support-only twin-class filter that excludes the three printed patches.
Corrections required: cut-marked versus distinct block counts; the exhaustive 70-word-star target needs the
avoidance hypotheses; Corollary 1 needs the phase cascade. The full avoidance question remains open.

**Drafter comparison (one data point each, not blind):** Astra 609 credits, verdict gap, no revision;
Neon 2,253 credits, revise twice. **Astra is the default drafter**, and Neon is not used for drafts.

*Team trial v2 `ca83a689`, sessions 1 and 2 (counted search rounds; approach = Quantum Agents-style teams).*
Verified by the workflow, then re-scored by us with engine.core and independent code over all 70 cut orientations:

| Session | Symmetry (Opus) | Floor (Sol) | Exact (Astra) | Round best | Global best after |
|---|---:|---:|---:|---:|---:|
| 1 | **0.484879** | 0.489385 | 0.489387 (copy of the incumbent) | 0.484879 | 0.484879 |
| 2 | **0.477134** | 0.483441 | 0.484879 (copy of the shared best) | 0.477134 | **0.4771342366652221** |

Both rounds improved the global best, so the streaks stay at **0 / 0**. The new incumbent `evo/best_state.npy` is
`teams/ca83a689-…/symmetry/verified_s2.npy` (sha256 944273697d3c…); the previous state is in
`evo/best_state_prev_0.4894.npy`. How it was reached: full-space polish, then small random kicks
(eps 0.05–0.12) with re-descent. Kicks inside the twisted subspace (T1–T3) did worse than full-space kicks. The
floor team independently found the same basin (about 0.4853) from the old incumbent; pinning A_3 = 0 did not help
(0.5467). The exact team's job reports **all 1,579 index-4 additive classes (z = 0) "certified none"**. This is
**unreviewed**: two certificate files are 30 bytes with empty theory cores. It is being audited by proof run
`fde80ef3` (Astra drafter, limit 1,000). The moderator digests (`conference_s1.md`, `conference_s2.md`) were useful:
they flagged the copied exact-team states and the empty certificates.

Spend: pre-transfer 2,500 + workflow runs 6,180.54 (including team v2 so far, 1,215.64) = **about 8,681 of 11,000**.
Outstanding headroom: team v2 at most 784 more, proof audit at most 1,000. After both, **at most about 1,335
remain**, not enough for another full team trial at the current ceiling.

**2026-12-12 00:41 Pacific, scheduled review (no completed round).** No hits. Incumbent re-scored
0.47713423666522253. Team v2 session 3 jobs are running; unverified live states: floor 0.4771073, symmetry
0.4771339, exact unchanged (its job already finished). The audit of the exact team's claim (`fde80ef3`) is in
progress at 483.07 credits, with control, census, Fourier, RUP and shadow checks being written. Spend about
9,164 of 11,000; headroom on active runs at most about 1,301. No launch.

**2026-12-12 ~01:00 Pacific: audit `fde80ef3` accepted, an exact exclusion.** Astra drafted (xhigh) and GPT-6.2 Sol
refereed. Verdict **accept**, cost **716.49**. Theorem (computer-assisted, refereed): the **1,579** classes of
index-4 binary-additive supports (z = 0; census independently re-derived, 51,335 rooted types, mass
check 1,367,820 leaves) admit **no** AME(8,4) state supported inside them, with any phases; the diagonal test forces
uniform moduli. Verdict strata: 1,532 Fourier refutations, 14 RUP refutations, 27 signed-lattice contradictions, 2
local-template failures. The two 30-byte "empty" certificates turned out to be valid Boolean weakenings that are
already UNSAT. **The exact team's archived verdict for the final class `85848042902006` was wrong for the
stated reason** (a NumPy reshape interleaved different physical blocks). The audit replaced it with a correct
calculation (120,384 residual cases replayed). The controls passed: phases found on an AME(6,4) additive support,
plus two independent 20-case negative samples.

**Lessons.** (1) The team trial plus a referee is productive: the team produced the computation, and the proof
lane's audit both confirmed it and caught a real bug. **Never accept a team's "certified" label without an independent
audit.** (2) Astra drafted again, cheaply and acceptably (716 for draft plus review). (3) This is a partial
exclusion, so it is not a Left to Solve submission and not posted. Recorded in `notes/dead_ends.md`.

Spend: about **9,397 of 11,000** (8,681 + 716.49). Team v2 has at most 784 of its limit left, so after it
finishes at most about 819 remain.

**2026-12-12 ~01:30 Pacific: team trial v2 `ca83a689` complete (3 sessions, 1,251.43 credits).**

| Session | Symmetry (Opus) | Floor (Sol) | Exact (Astra) | Global best after |
|---|---:|---:|---:|---:|
| 1 | 0.484879 | 0.489385 | (copy) | 0.4848787 |
| 2 | **0.477134** | 0.483441 | (copy) | 0.4771342 |
| 3 | 0.477134 | **0.4771070** | (copy) | **0.4771070263198721** |

Session 3's best (floor team, polish of the shared state) was verified by engine.core and by independent code
over 70 cut orientations: 0.4771070263198717. Adopted: `evo/best_state.npy` = `teams/ca83a689-…/floor/verified_s3.npy`
(sha256 a436de6e…); the previous state is in `evo/best_state_prev_0.47713.npy`.

**Rule refinement (materiality threshold).** Session 3 lowered the record by only **2.7e-5** (polish), and all
full-space kicks in the symmetry team's session 3 (eps 0.04–0.12) returned above the record (`hop3_log_3.jsonl`).
Counting that as progress would let polishing reset the stall counters indefinitely. **From session 3 on, only an
improvement of at least 1e-3 in the global best resets the streaks**; smaller verified improvements are adopted as
the incumbent but the round counts as flat. Streaks: approach (teams) **1**, overall **1**.

**What the team trial taught.** (1) The order-6 LU-twisted symmetry ansatz found a new basin (0.5059 → 0.4894),
and full-space kicks then lowered it further (→ 0.4771). Better states keep *less* of the twisted symmetry
(fitted overlaps 1.0, 0.91, about 0.68), so the symmetry is a **basin finder, not the answer**. (2) Small full-space kicks
now stall at 0.4771: the next mechanism needs larger or structured moves, for example a new symmetry ansatz from
the 0.4771 state, or other admissible cycle types. (3) Pinning A_3 = 0 on the defect triples hurt (0.54–0.55), and
lower triple weights do not track lower max cut error. (4) Unattended jobs cost about 1,250 credits for 3 sessions × 3
teams, versus about 735 per 15 minutes when agents watched their own jobs. (5) The exact team's computation, once audited,
gave a real theorem; its own "certified" label hid one wrong reason.

Spend: about **9,433 of 11,000** (all runs final). About 1,567 remain: enough for one more 3-session team trial
(about 1,250), not for the 2,000 ceiling.

**2026-12-12 12:23 Pacific: budget extended (user: +5,000, total 16,000); team trial v3 and a proof run launched.**
`ame84-teams` now accepts `teams` as an argument, so briefs can change without re-registering the workflow.
Team trial v3 `55142a4b` (3 sessions × 45 min, limit 2,000), same approach (team streak 1):
- symmetry (Opus): new LU-twisted symmetry fits for the 0.4771 state across all admissible cycle types,
  followed by twisted-then-full-space descent;
- floor (Sol): larger structured moves (two-party kicks on the worst cuts, local frame re-randomisation, Schmidt resets,
  crossover with older basins, simulated annealing);
- exact (Astra): extend the refereed index-4 exclusion to cyclic Z_4 sites (z ≥ 1) and mixed site groups.
Proof run `5be78e46` (Astra drafter, limit 1,500): the 512-word branch, combining Neon's (H_d3) theorem with the
avoidance residual, then the 70-word star exhaustion under the corrected hypotheses.
Spend: about 9,433 of 16,000; reserved headroom for active runs 3,500.

**2026-12-12 12:42 Pacific, scheduled review (no completed round).** No hits. Incumbent re-scored
0.4771070263198716. Team v3 `55142a4b`: session 1 setup cost 299.34; the symmetry and floor jobs are running
(no verified states yet); the exact job has already exited (see `exact/job_s1.out.json`). Proof run `5be78e46`
(Astra): 478.77 so far; draft_1 and its star-search scripts are written; awaiting the referee. Spend about 10,211
of 16,000; headroom on active runs at most about 2,722. No launch.
Addendum: the exact team's session 1 job finished in 5 s because its census is **empty**. The team claims
(labelled verified, **not refereed**) that index-4 additive supports with cyclic or mixed site groups (z ≥ 1) cannot
exist at all. Order-4 dual words are impossible by counting (r = 1, 2, 3 cases); in the elementary case the only possible rank profile
needs a rank-one site, which no class in the refereed binary census has; and a direct mixed DFS gives zero leaves.
If it holds, the refereed z = 0 theorem then covers **all** index-4 additive supports with any abelian order-4
site groups. Queue a referee audit when the proof lane is free (`teams/55142a4b-…/exact/mixed.py`, `notebook.md`).

**2026-12-12 ~13:00 Pacific: proof run `5be78e46` (Astra) complete, verdict gap, 684.89 credits.** The corrections to
the Neon draft were applied (70-word target scoped to (S)+(P), physical-word set semantics, Corollary 1's phase
dependence, SAT description aligned). The joint local test is feasible, but **all three literal bare stars are excluded
from any (S) support**. A stronger closure search found conflicts in all 24 sampled models but stopped before
exhaustion, so the (8,4) star shape and the 512-word phase problem stay open. Astra's record: three drafts,
verdicts gap, accept, gap, at 609, 716 and 685 credits.
Launched audit `ed2a015d` (Astra, limit 1,000) of the exact team's empty-census claim for z ≥ 1 supports.
Spend about 10,418 (9,433 + 685 + team v3 so far ≈ 300) of 16,000.

**2026-12-12 ~13:20 Pacific: audit `ed2a015d` accepted (287.43 credits).** The exact team's z ≥ 1 empty-census claim holds:
an independent enumeration found zero cyclic or mixed order-64 dual codes of distance at least 5, and the counting
arguments and the replay of the binary census passed. **Combined refereed theorem: no AME(8,4) state is supported inside
any coset of an order-1,024 subgroup of G_1 × … × G_8, for any abelian order-4 site groups G_i.** With the index-1 and
index-2 results (r5s2 and the nogo-index12 audit), every subgroup-coset support of size 256, 512 or 1,024 is now
excluded. Not covered: nonlinear (non-coset) supports, other sizes, unrestricted AME(8,4). Not a Left to Solve
submission. Team trial v3 plus proof audit: this was the exact team's most productive output (two refereed theorems
for about 1,300 credits of team and audit time).

**2026-12-12 14:45 Pacific: team v3 sessions 1-2; new incumbent 0.4641016151377557 = 2√3 − 3.**
Session 1 (counted round): the symmetry team (Opus) computed the A(T) fingerprint and found exactly **48 party
permutations** preserving it (next best 0.044): apparently GL(2,3), the Möbius–Kantor configuration's automorphism group,
with cycle types 12×(8), 8×(6,2), 8×(3,3,1,1), 6×(4,4), 1×(2^4). Polar LU-twist fits were poor and multimodal (overlap
0.2–0.55), but descent inside the twisted invariant subspace V1_44 of the (4,4) element pi = [4,3,6,7,2,1,0,5] (twist
diag [1,1,−1,−1], mu angle −1/4, dimension 8192) reached **0.46410161513776**; releasing to the full space did not move it.
Verified by engine.core and independent code: max 0.46410161513775466 = **2√3 − 3** to 2.8e-16; **all 35 cut errors
equal**; support 32,640 of 65,536; 8,159 distinct moduli. Adopted (`evo/best_state.npy`; previous state in
`evo/best_state_prev_0.47711.npy`). The improvement of 0.013 is at least 1e-3, so both **streaks reset to 0**.
Session 2: flat (the best equals the shared state; the floor team's 32 structured hops (pair, frame, Schmidt, interpolate,
crossover) never went below it; frame and Schmidt moves descended back to exactly 2√3 − 3). The exact team (session 2)
replayed its z ≥ 1 census (now refereed). Streaks: approach **1**, overall **1**.

**Interpretation (conjecture):** 2√3 − 3 looks like a symmetry-enforced value: the infimum of the maximum cut error over the
twisted subspace V1_44. If that is provable, **no AME(8,4) state has this LU-twisted (4,4) symmetry**, which is a
multi-cut obstruction of the kind Prop 3.3 says a single cut cannot give. Proof run `36426e0b` (Astra, limit 1,500) launched to attempt exactly this.
Spend about 11,237 of 16,000 (team v3 at 831.51).

**2026-12-12 ~15:30 Pacific: team v3 `55142a4b` complete (863.69 credits).** Session 3 was flat (symmetry and floor both
returned the 2√3 − 3 state, sha 6880649225bf). Streaks: approach **2**, overall **2**.

**Fingerprint finding (teams, numerical, consistent across all three routes).** The 0.4771 and 0.4641 states share a
fingerprint: every 1- and 2-party marginal is maximally mixed, 48 of 56 triples are maximally mixed, and the **8 non-maximal
triples {123, 034, 145, 016, 256, 247, 057, 367} form the Möbius–Kantor 8_3 configuration** (each party in 3 triples;
automorphism group of order 48, apparently GL(2,3)). Each carries excess (2√3 − 3)², the same as all 70 four-sets. Three
independent routes (the twisted (4,4) subspace, the twisted (2^4) subspace, the floor team's frame and Schmidt moves)
reach exactly 2√3 − 3. **Conjecture: 2√3 − 3 is the floor for this fingerprint class; going lower requires a different
triple-defect pattern.** The 0.4641 state is not close to the 0.4771 state (overlap 0.0013); it is a cleaner state with
the same fingerprint. The exact team independently re-derived the z ≥ 1 non-existence by shortening (one Fano-type class,
covering radius 3).

**Next round (one session only, because the approach streak is 2):** team run `9c278e63` (limit 700, 4 threads),
two teams: symmetry (Opus) seeds other triple-defect configurations and their symmetry subspaces; floor (Sol) uses
moves that split the equal triple excess. If that session is flat, the approach streak reaches 3, so switch approach.
Candidate for the switch: a GL(2,3)-equivariant moment/SDP or representation-theory bound (a proof-side
attack on the fingerprint class), or an AlphaProof Nexus-style proof population, decided from the outcome of proof
run `36426e0b`. Spend about 11,269 of 16,000, plus reservations of 1,500 (proof) and 700 (team).

**2026-12-12 ~16:00 Pacific: proof run `36426e0b` (Astra) verdict gap, 631.36 credits. Exact results about the 2√3 − 3 state:**
- **Exact algebraic state ψ\***, encoded as three logical qubits in a stabilizer *code* (not a stabilizer state), inside
  V = ker(T + iI) with T = D_0 D_1 P_π, π = (0 4 2 6)(1 3 7 5), D = diag(1,1,−1,−1); dim V = 8,192, support 32,640 =
  2·64 + 4·8,128 (word orbits). All 35 cut errors are **exactly 2√3 − 3**. The value is the exact minimax on a complex
  projective line in V: two cut classes, of 19 and 16 cuts, cross at h = √3/2. The team's numerical state matches ψ\* to
  3.3e-8 after local gates. (Proved, by exact finite identities.)
- **Strict local minimum modulo local unitaries in the full pure-state space** (computer-assisted exact: positive KKT weights
  with all cuts active, plus an exact positive-curvature certificate checked with Arb and integer congruences). This
  explains why every local move returned to it: **local search from this basin cannot improve the record.**
- Of the 48 fingerprint-preserving permutations (GL(2,3)), only a **dihedral group of order 8** lifts to LU-compensated
  symmetries of ψ\*.
- **Open:** a lower bound of 2√3 − 3 on all of V (which would give a symmetry no-go). Proved only on a 4-dimensional
  encoded subsector (F ≥ 1/5). A three-vector ensemble shows that **no fixed weighted average of squared cut errors** can prove
  the sharp bound; a nonlinear or state-dependent argument would be needed.
Implication for search: the next approach must target other basins or fingerprints, not local refinement. The proof lane
is idle pending team run `9c278e63`. Spend about 11,900 of 16,000 (team run reserved ≤ 700).

**2026-12-12 ~16:30 Pacific: one-session team round `9c278e63` flat (191.57 credits); approach switch #2.**
The floor team (Sol) ran 24 trials (triple gates, pair gates, biased descent): every route re-descended to the equal-excess MK floor;
best 0.4641016151377555 (equal within roundoff). The symmetry team (Opus) tried other patterns (all-triples penalty, half MK,
two blocks, Fano 7_3 + point, MK minus one, one block). Penalties split the MK excesses only while applied; on release
the state returns to MK at 0.4647, and the Fano subspace from a cold start was unconverged at 0.73. Exact facts recorded by the teams: **MK
is the unique 8_3 configuration** (840 labelled, one S_8 orbit, stabiliser of order 48); **a unitary inside an MK triple
preserves the spectra of the five cuts containing it**, so such a gate alone cannot lower the maximum. Streaks: teams approach
**3**, overall **3**, so **switch**.

**Approach #3: twisted-code census (a change of construction and exact search method).** Evidence for it: the record is a strict local
minimum mod LU (proof `36426e0b`) and lies on an encoded line in a three-qubit code inside a twisted eigenspace; twist
fits to the incumbent only lead back to MK. Two teams in run `427f0a7b`: census (Astra), a blind sweep of twisted
eigenspaces over all cycle types, twists and eigenvalues, from random starts inside each; code (Opus), a minimax over the full
8-dimensional logical space of ψ\*'s code and over neighbouring codes. 2 sessions = 2 rounds; limit 900. The approach streak resets to 0;
overall stays 3. Spend about 12,092 of 16,000.

**2026-12-12 16:39 Pacific: user suggestion recorded.** Try the QED multi-agent proof harness (arXiv 2604.24021) next if things stall: decomposition, then parallel multi-model provers, then cross-family verification for each lemma. Plan and targets are in `orchestrator/automation_prompt.md` (Approach history).

**2026-12-12 ~16:55 Pacific: census run `427f0a7b`, session 1 (counted round) flat.** Both teams returned the incumbent
(sha bf4139a1). Census (Astra): 9,447 labelled twisted sectors reduce to 297 representatives. **Exact claim (unrefereed):
174 representatives cannot contain an AME(8,4) state** (Schmidt-rank caps per cut), 142 cannot beat the incumbent (error ≥ 1),
123 are unexcluded. The lowest restricted floor is about 0.762 ((8) sector), and release to the full space gives about 0.756: far from 0.4641.
Code (Opus): the logical minimax over the **full 8-dimensional** logical space of ψ\*'s code is 2√3 − 3 (270 of 400 restarts;
other endpoints 0.4922). 234 neighbouring codes were evaluated and 3,279 rejected (a stabiliser of weight ≤ 4 forces error ≥ 1);
none went below c. Streaks: approach (census) **1**, overall **4**.

**Prior-work check for the sector bound (user question).** Board notes cover only *plain* permutation symmetry (14/21 cycle
types excluded by isospectrality; (4,4) survives), plus numerical (4,4)-symmetric simulated annealing and timed-out SAT on
(4,4)-symmetric 2-local phase states. Nothing covers LU-twisted symmetries. The wiki failure list is empty. The newest upstream
reference (Bevins & Bidav, arXiv:2608.05781) constructs AME(12,5), (17,11), (17,13), (18,11) and (18,13), not (8,4), so the
problem is still open. A proof of the 2√3 − 3 floor on V would appear to be new: the first multi-cut symmetry obstruction for a
surviving cycle type (Prop 3.3 shows single cuts cannot give it). It is a partial result, not a Left to Solve solution.
Plan: when `427f0a7b` finishes, register `ame84-qed` and run it on (a) the sector bound, then an audit of the census's
174-sector exclusion claim.

**2026-12-12 ~17:15 Pacific: census run `427f0a7b` complete (543.32 credits); QED harness built and launched.**
Census session 2 (counted round) was flat. Census (Astra) searched the 123 unexcluded sectors from blind graph-based starts:
best 0.7425 restricted and 0.7399 released. Verified: (7,1) and (5,1^3) cannot preserve ψ\*'s code projector even with arbitrary local unitaries.
Code (Opus): super-codes of ψ\*'s code (8,191 index-2 subgroups fall into a small number of invariant classes) still end only at 0.464102 or
0.492168; `evo/best_state.npy` is LU-equivalent to ψ\*, not literally in the generator-built code. Streaks: approach (census)
**2**, overall **5**.

**QED-style harness `ame84-qed`** (`orchestrator/ame84-qed.js`, after arXiv 2604.24021): decomposition (GPT-6.2 Sol) into at most 4
lemmas; provers Claude Opus 5.5 and GPT-6.2 Astra in parallel for every open lemma; each proof checked by a *different-family* verifier
(an Opus proof by Sol, an Astra proof by Opus); 2 rounds with review feedback; assembly (Astra) plus final verification (Sol). Provers may refute a lemma
with a saved counterexample. Outputs go to `notes/qed/<slug>-<run>/`. Run `96644ba6` (limit 2,000): target = **symmetry no-go**:
no AME(8,4) state lies in V = ker(T + iI), T = D_0 D_1 P_(0 4 2 6)(1 3 7 5); stretch goal: the sharp bound 2√3 − 3.
**The search lane is paused on purpose** (census floors ≈ 0.74 and code neighbours ≥ 0.4641, so a third census round is very likely
flat) to keep budget for the proof. Spend about 12,635 of 16,000; QED reserve 2,000.

**2026-12-12 ~19:00 Pacific: QED run `96644ba6` stopped at its 2,000 limit (2,026 credits, 19 agents), in round 2 on L3.**
Decomposition (Sol) gave four lemmas (`notes/qed/twisted-44-nogo-96644ba6/plan.md`). Round 1: both provers (Opus, Astra) on every
lemma, each checked by the other family:
- **L1 (proved, accepted by both verifiers):** equal spectral blocks and equivalent characters for the T-action.
- **L2 (proved, with an exact orbit census):** a unit vector of V_μ that is flat on the cycle cut 0246|1357 corresponds to
  U = 16 F_A(ψ) with **eight unitary blocks** U_j : H_j → H_{j+m}, and it is AME iff tr(U† P U Q^T) = 0 for all the
  required non-identity Pauli strings (a coupled quadratic system). Covers all eight characters μ, including μ = −i.
- **L4 (proved):** stability. Any certified positive margin on the flat slice transfers to all of V_μ (factor δ/33),
  including singular cycle flattenings.
- **L3 (OPEN, the riskiest step):** for μ = −i, no block unitary U satisfies every trace equation of L2. Both provers produced
  only partial results: exact witnesses for proper subsets of the equations, a positive bound on a 4-dimensional stabiliser
  chart, and a transport SDP that is only a relaxation. Both verifiers: gap, no errors, no counterexample.
**Status: the twisted (4,4) symmetry no-go is reduced to one clean algebraic lemma (L3).** If L3 holds (for example via an
exact SOS or Gröbner certificate, or a rigorous positive margin on the compact unitary slice), L1 + L2 + L4 give the no-go
for V. Lesson: L3 is a finite polynomial system over a compact unitary group, better suited to an exact or certified
computation than to another free-form prover round. Spend about **14,661 of 16,000**; about 1,339 remain.

**2026-12-20 10:58 Pacific, scheduled review.** No active runs, no hits, no QED counterexamples. Incumbent re-scored 0.46410161513775405. Budget: about 14,661 of 16,000 used (about 1,339 left), below a safe margin for the next informative run, so nothing launched. The decision question to the user (extend vs. L3 vs. search vs. pause) was interrupted on 12-12; asking again.

**2026-12-20 ~11:05 Pacific: user extended the budget by 5,000 (total 21,000) and chose a certified-computation attack on L3, then a resumed search cycle.** Launched proof run `d92ee5fb` (Astra xhigh drafter, Sol referee, limit 2,000): an exact Gröbner/SOS certificate or a rigorous interval branch-and-bound for L3 on the symmetry-reduced system, with controls. If certified, it assembles the twisted (4,4) no-go for V = ker(T + iI). Spend about 14,661 of 21,000 before this run.

**2026-12-20 11:02 Pacific: user asked for higher limits so runs do not stop midway.** A running run's limit cannot be changed. Policy: if `d92ee5fb` (limit 2,000) stops at its limit, resume it immediately with a total limit of 4,000 (completed agent results replay from the journal). Future proof cycles launch at 4,000.

**2026-12-20 ~11:30 Pacific: L3 run `d92ee5fb` (Astra drafter, Sol referee), verdict gap, 478 credits.** Survived review:
- **Lossless reduction of L3** (for μ = −i, in the literal sector) to **299,140 real polynomial zero tests in 8,177 real variables** (a
  compact rational Cayley gauge; degree ≤ 512), on the shell 3840/17 ≤ tr H² ≤ 65,280. Any common real zero there reconstructs an
  exact AME(8,4) state; conversely every AME state in V maps to one. An equivalent lower-degree bilinear formulation is recorded.
- **Certified excluded region:** for tr H² ≤ 128, the single mixed cut 0127 has error ≥ 247/(9√255). Any AME state in V needs
  tr H² ≥ 3840/17 (far from the reference product state U_0).
- Control: the four-qubit analogue closes with an exact two-polynomial Bézout identity.
- Open: feasibility on the shell. A certificate at this size (about 3e5 equations, 8e3 variables) is not a single-run job.
Lessons: Astra again drafted cheaply (478). L3 is now a well-posed, very large real algebraic feasibility problem.
**Search resumed (user decision):** team round `8809551f` (1 session, limit 900, counted as census-approach round 3): sector
(Astra) runs a multi-start search over the L3 shell inside V (numerical evidence for or against L3 and the 2√3 − 3 sector floor);
census (Opus) searches the top 15 of the 123 unexcluded sectors more deeply. If it is flat, the census approach reaches 3, so switch.
Spend about 15,139 of 21,000 before this round.

**2026-12-20 ~12:15 Pacific: team round `8809551f` halted (provider disconnect) during the Jobs phase, 240 credits so far; resumed once by run ID per policy.** The census team's job had already **crashed after 41 s** (`deep.py` `relabel_for` asserts a single full cycle, but the MK automorphism group also contains (2,2,2,1,1) elements). That failed step is journaled, so only the sector job reruns. Useful verified finding from the census agent before the crash: the **complex conjugate** of the record state, after relabelling, lies entirely (weight 1.0000) in census sector (4,4) AA μ = 1/4, yet blind starts in that sector ended at about 0.74–0.78. So the census floors of about 0.74 reflect weak starts, not sector minima. Lesson: start structure matters more than which sector is searched; future census runs must seed from symmetrised known states, including complex conjugates.

**2026-12-20 ~13:30 Pacific: team round `8809551f` complete (510 credits total over both attempts), flat.** The sector team (Astra)
ran 282 blind starts over the L3 shell inside V for 45 minutes: 155 completed restarts, **all between 0.7299 and 0.7376**, independent of
radius (231 to 61,280). The census job had crashed (see above). Combined with the census finding that the record's conjugate lies in sector
(4,4) AA μ=1/4, where blind starts also reach only about 0.74: **blind descent has a universal floor of about 0.73 in these sectors and never
finds the 2√3 − 3 basin**, which needs structured seeds. This is numerical, not a statement about L3. Streaks: census approach
**3**, overall **6**, so **switch #3**.

**Approach #4: Co-Scientist-style hypothesis tournament** (Google Co-Scientist, Tier A of the user's survey), new workflow
`ame84-cosci` (`orchestrator/ame84-cosci.js`): three generators from different families (Opus on codes and algebra, Astra on symmetry and
representations, Sol on numerical-analytic ideas) each propose 3 untried, testable constructions; a reflection agent (Sol) screens
them against dead ends and refereed no-gos; a ranking agent (Opus) runs a pairwise Elo-style tournament and writes the top 2 as
team briefs. The winners then run as one `ame84-teams` session (the testing round counts as round 1 of approach #4). Run `ebd56bba`
(limit 1,200). Rationale: every search failure so far came from choosing *what* to search, not *how*; a tournament over
constructions targets exactly that. Spend about 15,650 of 21,000 before this run.

**2026-12-20 12:58 Pacific, scheduled review (no completed round).** No hits or counterexamples. Incumbent re-scored 0.46410161513775405. Co-Scientist run `ebd56bba` is in the Rank phase at 536.60 credits (hypotheses, reflection and tournament files written; top.json pending). Spend about 16,190 of 21,000. No launch: the team test starts when top.json is ready.

**2026-12-20 ~13:20 Pacific: Co-Scientist tournament `ebd56bba` complete (609.97 credits).** Nine hypotheses were generated (`notes/cosci/ebd56bba/hypotheses.json`), screened (`reflection.md`) and ranked pairwise (`tournament.md`). Top two: **H13** (Astra generator): symmetric 16-qubit stabilizer *codes* (D8, Q8, Z8 and GL(2,3) invariant; k = 3–6 logical qubits) carrying an optimised non-stabilizer logical state, with an exact encoded minimax per code. **H11** (Opus generator): the non-additive union of ψ\*'s code with its six GL(2,3) Möbius–Kantor coset images (and their conjugates), a 96-dimensional span, with exact seed sweeps then in-span minimax. Both briefs carry mandatory controls (reproduce 2√3 − 3 on ψ\*'s code). Testing session: team run launched (1 session, 45 minutes, 4 threads, limit 900); it counts as **round 1 of approach #4**. Spend about 16,260 of 21,000 before this run.

**2026-12-20 ~14:15 Pacific: team test `9a05acc1` complete (241 credits), round 1 of approach #4, flat.**
- **H13 (Astra): no job.** The team withheld it correctly: the brief's mandatory control required a *uniform* Sp(4,2) lift of the
  reflection r = (1 3)(4 6)(5 7) preserving ψ\*'s code, and the team proved exactly that none of the 720 uniform maps works.
  The unique lift is **site-dependent** (even sites (1,2,4,8) → (8,4,2,1); odd sites (1,2,4,8) → (10,4,2,5)). The brief's flaw was caught by its
  own control, which is a good property of the harness.
- **H11 (Opus): ran 36 minutes.** All controls passed (W has rank 96; evaluator equals engine.core to 7e-15). 51 endpoints: 41 in the 0.46 bin (back to
  2√3 − 3 or its images), 1 at 0.47, 4 at 0.48, 5 at 0.49. Best non-image endpoint 0.4642936 (MK fingerprint, 3 active cuts): it slides
  back to c under polish. **New: five states with max error 0.481–0.496 whose fingerprint is not MK (all 56 triples non-maximal)**,
  the first sub-0.50 non-MK states (`census_*.npy`). Also, a random start inside W reaches about 0.531 in 20 s, against 0.73 blind in the full
  space: W is a good search space but pulls back to the record. Null result recorded as a finite-search dead end.
Streaks: approach (#4) **1**, overall **7**. Round 2 launched (run `9040c550`, limit 900): H13 with site-dependent lifts, plus H22
(the GL(2,3)-invariant sector with 3 cut orbits; ranked third). Spend about 16,501 of 21,000 before round 2.

**2026-12-20 ~15:10 Pacific: team test `9040c550` complete (355 credits), round 2 of approach #4, flat.**
- **H13 (Astra), with site-dependent lifts:** controls passed (the encoded solver reproduces 2√3 − 3 and the 19/16 split; encoded and full-state
  maxima agree to 3e-15). It screened 1,265 symmetric codes in 45 of 66 cells (D8, Q8, Z8 and GL(2,3); k = 3–6). The best in every cell is
  **≥ 2√3 − 3**; the cells that reach exactly 2√3 − 3 are record-derived (D8 subcodes k = 5, 6; GL(2,3) induced-S3 k = 3, 4). Other
  values: 0.497 (D8 k = 4, Z8 k = 4), 0.5, 0.5774 = 1/√3 (many cells). A finite sample, not a theorem.
- **H22 (Opus):** the GL(2,3)-invariant sectors (1,441 and 1,311 coordinates; 3 cut orbits, 24/3/8) are verified exactly. The record has
  only chance-level weight there. **Sector floor about 0.7248** (endpoints 0.72480–0.72519); release to the full space gives 0.7248 (non-MK).
Both recorded as finite-search dead ends. Streaks: approach (#4) **2**, overall **8**. Round 3 launched (run `6c5d9742`, limit 900): the
next-ranked hypotheses **H23** (perfect-tensor split, about 260 parameters, 3 cuts exactly flat) and **H32** (six perfect gates around a
34/35-flat graph seed). Spend about 16,856 of 21,000 before round 3.

**2026-12-20 14:59 Pacific, scheduled review (no completed round).** No new hits. The only HIT.md (`teams/9040c550-…/h13-symmetric-codes`) is a non-material re-score of the record (0.464101615137746; already reviewed). Incumbent re-scored 0.46410161513775405. Round 3 (`6c5d9742`: H23, H32) is in its job phase at 245.40 credits. Spend about 17,100 of 21,000. No launch.

**2026-12-20 ~16:00 Pacific: team test `6c5d9742` complete (274 credits), round 3 of approach #4, flat. Approach #4 retired.**
- **H23 (Astra):** perfect-tensor split. The 3 protected cuts are exactly flat (defect 1.4e-15), and all 24 triples containing a complete pair
  are necessarily flat. **Family floor 0.5369** (12 starts, polished and released).
- **H32 (Opus):** six 2-unitary gates around the Clifford seed with 34/35 flat cuts (the bad cut 0257|1346 has error √15, Schmidt rank 16).
  Lifting the bad cut needs large non-Clifford rotations that push every other cut to about 1.0. **Floor 0.6753.**
Streaks: approach #4 **3**, overall **9**. The tournament approach tested its top 6 hypotheses (H11, H13, H22, H23, H32 plus H13's fix);
none beat 2√3 − 3; the closest new structures were non-MK states at 0.48–0.50 (H11) and code cells at 0.497 (H13).

**Overall picture after four search approaches (cold islands, teams, census, Co-Scientist):** every route that reaches 2√3 − 3 lands on the
same exact state (a strict local minimum mod LU), and every independent family floors at or above it (0.497–0.73). The search is
saturated at the current level of ideas; the remaining leverage is on the proof side (L3) or a genuinely new construction idea.
Spend about **17,130 of 21,000**; about 3,870 remain. Report and ask the user before the next launch.

**2026-12-20 ~16:10 Pacific: user chose to spend the remaining budget on L3.** Launched QED run `ame84-qed` (slug `l3-certified`; limit 3,500; provers Opus and Astra with cross-family verifiers; 2 rounds). Target: a *certified* infeasibility of the reduced L3 system (or of a well-chosen subsystem coupling many cuts), via an exact Gröbner/SOS/Nullstellensatz certificate or a rigorous interval/SDP bound, which would complete the twisted (4,4) no-go. The search lane is paused (overall streak 9). If the run stops at its limit, resume it once only up to the remaining budget (about 3,850 total).

**2026-12-20 ~16:15 Pacific: user: 'can spend more, we have credits; just make sure to achieve the goal'.** Budget raised to 41,000 (workflow runs only). Both lanes now run in parallel. Proof: QED run `53689d8c` on L3; if it stops at its limit, resume with a total limit of up to 8,000. Search (approach #5): a fresh Co-Scientist tournament `b1ff2c77` (12 hypotheses, top 3, limit 1,500) informed by all recorded dead ends, followed by a team test. Honest framing kept in reports: AME(8,4) existence is open, and no budget guarantees a resolution.

**2026-12-20 20:59 Pacific, scheduled review (no completed round).** No new hits or counterexamples. Incumbent re-scored 0.46410161513775405. Both lanes are active. QED L3 run `53689d8c` at 535.20 credits: Sol decomposed L3 into C1 (compact quadratic lift), C2 (lossless finite-symmetry restriction) and C3 (exclusion of the remaining real system; riskiest), and round-1 proofs are being written. Tournament `b1ff2c77` at 389.72 credits (generation and reflection). Spend about 18,055 of 41,000. No launch: both lanes are busy.

**2026-12-20 ~21:40 Pacific: fresh tournament `b1ff2c77` complete (858 credits).** Twelve hypotheses were generated, screened against all dead ends and ranked. Top three: **H34** (Astra): constrain the triple defects to cube faces with graph-syndrome cliques; **H14** (Sol): orthogonal-array index-8 supports (2,048 words) from linear and nonlinear extended 1-perfect binary codes of length 16; **H11 (this pass)** (Opus): non-additive unions of 3 or 4 syndrome cosets of the record's [[16,3]] code. Team test launched (1 session, 45 minutes, 3 teams, limit 1,200); it is round 1 of approach #5. Spend about 18,500 of 41,000 before it.

**2026-12-20 ~22:40 Pacific: team test `2418b361` complete (387 credits), round 1 of approach #5, flat.**
- **H34 (Astra):** cube-face triple-defect quartets with graph-syndrome cliques. Verified: opposite coherence signs on cuts 0123 and 0124
  certify a **floor of √(3/5) ≈ 0.7746** for such quartets, even with free magnitudes. Best 0.7777.
- **H14 (Sol):** index-8 supports (2,048 words) from extended 1-perfect length-16 codes. Exact census: 1,867,200 of 2,027,025 Hamming
  pairings pass both screens (18 affine orbits); a nonlinear OA passes uniformity but fails the shared-neighbour test. Best 0.6857.
- **H11b (Opus):** 3,527 endpoints over 586 unions of 3 or 4 syndrome cosets of ψ\*'s [[16,3]] code: 2,529 return to 2√3 − 3 (1,121 are Pauli
  translates); **every endpoint collapses to a single coset**; best non-MK 0.4662 (single-coset in practice). Exact count: every nonzero
  syndrome is hit by ≥ 10 Paulis on ≤ 3 parties, so **mixing cosets necessarily creates small-set defects** (supports the conjecture
  that mixing raises the max error).
Dead ends recorded. Streaks: approach #5 **1**, overall **10**. Next search round: the tournament's next-ranked hypotheses.
Round 2 of approach #5 launched: H31 (AME(8,5) continuation, Sol), H32b (closed perfect-tensor cube, Opus), H12 (generalised CWS with k' ≥ 1, Astra; first an exact check of the reflection's spanning obstruction). Limit 1,200. Spend about 18,900 of 41,000 before it.

**2026-12-20 ~23:30 Pacific: QED L3 run `53689d8c` stopped at its 3,500 limit during round 2 on C3; resumed per policy with a total limit of 8,000.** Round 1 verdicts (cross-family): **C1 proved** (compact quadratic lift: L3 is feasible iff the 8,177-coordinate gauged real system with auxiliary V(I − iH) = I + iH has a real point on the shell), **C2 proved** (lossless restriction by a finite symmetry group with 16 determinant comparisons; whole-orbit subsystems handled with stabilisers). **C3 open** (exclusion of the remaining real system). Round-1 partial results: certificates of limited degree; proper cut systems are feasible; Astra proved that the ten-orbit system I_0 ∪ {0246} is infeasible on every binary stabilizer ray of the sector (not yet on the full real system).

**2026-12-20 23:00 Pacific, scheduled review (no completed round).** No new hits or counterexamples. Incumbent re-scored 0.46410161513775405. Both lanes are active: QED L3 `53689d8c` resumed, at 3,641.55 total (round 2 on C3); search round 2 `d143c3b2` (H31, H32b, H12) at 264.12. Spend about 22,650 of 41,000. No launch.

**2026-12-21 ~00:10 Pacific: team test `d143c3b2` complete (295 credits), round 2 of approach #5, flat.**
- **H31 (Sol):** continuation from an exact AME(8,5) tensor (parent error 5.7e-14). Verified: dropping coordinate zero at sites 0 and 1 already gives
  exact error 0.5 on cut 0245|1367, before descent. Floor **0.7041** (direct compression) vs 0.7048 (continuation).
- **H32b (Opus):** a closed cube of eight AME(4,4) tensors with 12 U(4) bonds (every cut has min-cut capacity 4). Perfect components do not make
  the cuts small: network floor 0.8226, released best **0.6256**.
- **H12 (Astra):** generalised CWS. Verified obstruction: for graph 38 the low-weight orbit spans the physical space, ruling out exact AME for deletions
  confined to one site; split-site deletions remain open. Best 0.7457.
Dead ends recorded. Streaks: approach #5 **2**, overall **11**. Round 3 launched with the tournament's remaining survivors (H22b, H24, H23b) to close
out its list; if it is flat, switch approach.

**2026-12-21 ~01:10 Pacific: team test `34c60a2d` complete (324 credits), round 3 of approach #5, flat. Approach #5 retired.**
- **H22b (Opus):** twisted PSL(2,7) sector (432 coordinates, 96 forced zeros, cut orbits 21/7/7): best about 0.7309; no state saved.
- **H24 (Sol):** collective-A5 commutant (1,093 parameters, one protected cut). Exact: every balanced cut of an H24 state has at most five
  singular values of multiplicity one. Smoke 0.8645 restricted / 0.8155 released; the saved state is the record copy (no gain).
- **H23b (Astra):** PK-symmetric seam family from the 34-flat graph: best 0.7345. Verified lesson: with a symmetry-invariant objective, plain
  descent from a symmetric state never leaves the symmetric set, so add an explicit kick before releasing.
Streaks: approach #5 **3**, overall **12**, so switch.

**Approach #6: large-scale symmetry-free code census** (run `95618e7d`, 1 team, 2 sessions × 120 minutes, 6 threads, limit 900). Evidence:
the record is a non-stabilizer logical state of a [[16,3]] stabilizer code; H13's encoded minimax costs microseconds per code, but only
1,265 symmetric codes and ψ\*'s neighbours or supercodes were ever sampled. CPU is free, so this run samples tens of thousands of random
codes (k = 2–5, site distance ≥ 5) for very few credits. Each session = one round.

**2026-12-21 ~02:30 Pacific: QED L3 run `53689d8c` complete (4,993 credits total). C1 and C2 proved; C3 still open after two rounds.**
Round-2 partial results on C3, all verified by the cross-family referees (no errors found):
- **Block-trace bound** (proved): a quantitative lower bound on the cut error from Choi overlaps.
- **Support ≥ 516 in this sector** (computer-assisted exact, CNF with mod-3 certificate): AME vectors with exactly 512 or 514 nonzero
  amplitudes are impossible here.
- **Theorem R** (Opus): local exclusion in neighbourhoods of twelve exact graph witnesses (the neighbourhoods do not cover the shell).
- **Diagonal relaxation** (computer-assisted exact, majorant LP in exact fractions), plus the earlier result that I_0 ∪ {0246} is infeasible on binary
  stabilizer rays.
Lesson: free-form provers keep producing sound *partial* exclusions but cannot close a 3e5-equation real system; closing it needs long,
unattended certified computation. **Next proof step:** a proof-lane computation run (`ame84-teams`, run `d864d0e9`, 2 sessions × 90 minutes, limit
1,500) with two teams: an SDP / moment relaxation with an exact rational dual certificate (Astra), and rigorous interval branch-and-bound on a decisive
slice (Opus). Both are validated on known feasible and infeasible controls. Spend about 24,950 of 41,000.

**2026-12-21 01:01 Pacific, scheduled review.** No new hits or counterexamples; incumbent re-scored 0.46410161513775405. Code census `95618e7d` session 1: **the job crashed after 10 s** (`census.py` line 422 shadows the argparse namespace `a` with an int); only smoke runs evaluated codes (k = 3: 0.854; k = 5: 0.762). This is **not counted as a round** (no real search ran); session 2 (job prepared, the agent was told to fix it via the digest) is running. Proof-lane computation teams `d864d0e9`: session 1 jobs running (interval team's live state 0.8167 is a by-product, not a search result). Spend about 25,600 of 41,000. Streaks unchanged: approach #6 0, overall 12. Lesson: unattended jobs need a mandatory full-length dry start, at least 60 s of the real job loop, not only the `--smoke` path; add this to future team briefs.

**2026-12-21 ~05:15 Pacific: code census `95618e7d` complete (203 credits). Session 2 = round 1 of approach #6, flat.** After the bug fix the job ran 2 hours but found **only 25 distinct codes** (k = 2: 0; k = 3: 8; k = 4: 8; k = 5: 9). Best encoded scores were 0.808 / 0.796 / 0.762, none tying or beating the record. Lesson: random isotropic codes with site distance at least 5 are too rare for naive generation; the bottleneck is generation, not evaluation. Streaks: approach #6 **1**, overall **13**. Round 2 launched (run below, 1 session × 120 minutes, limit 700) with structured generators: minimal generator deletions from graph states with few low-weight stabilisers (split-site, avoiding the verified H12 obstruction), a distance-preserving random walk from S\* and found codes, and sub- and supercodes; target at least 5,000 codes; mandatory 60-second real dry start.

**2026-12-21 03:02 Pacific, scheduled review.** No new hits or counterexamples; incumbent re-scored 0.46410161513775405. Proof-lane computation teams `d864d0e9`, session 1 (868 credits so far; session 2 running). **Interval team (Opus):** arb branch-and-bound validated on the four-qubit control (115 boxes); exact Fourier data equal engine.core on all 35 cuts; **1,773 slices** (168 one-tori and 1,605 three-tori through the 12 graph witnesses) certified free of solutions of the I_0 cut subsystem, with minimum certified error ≥ 0.5006. These are lower-dimensional slices plus tubes, not yet the full shell. **SDP team (Astra):** an exact integer dual certificate closes the four-qubit analogue (control passed). The target 24-word window has a strictly feasible rational completion, so that window cannot give a separating dual; the job crashed on an SCS cone-projection error at seed 934. Moderator advice: move the box search off the graph-witness tori to the 7-dimensional reduced slice, and use the exact contracted-trace rule as a pruning test. No target certificate yet. Code census round 2 `da99054c` running. Spend about 26,600 of 41,000.

**2026-12-21 ~05:30 Pacific: proof-lane computation teams `d864d0e9` complete (913 credits). C3 still open.**
- **Interval team (Opus):** all 1,773 session-1 Pauli-torus slices **re-proved in arb** (a checker gap was found and fixed). Session 2 ran certified
  branch-and-bound on 12 seven-dimensional A-character phase tori (all 12 cut orbits): **10 tori fully excluded** (0 open boxes), 0135 98.8%,
  0124 86.9% (budget ran out). These figures are job-reported with an exact cover check and 400 arb-sampled leaves per torus; margins are thin
  (minimum arb lower bound 4.2e-8). Everything is confined to slices plus tubes, not the shell.
- **SDP team (Astra):** Walsh/character-block moment SDPs. Controls pass (the four-qubit analogue is excluded exactly, Walsh sum −1/2; the cycle-flat case is feasible).
  **Zero target exclusions**: the single-parity replica blocks are jointly feasible, so this family cannot certify C3.
Lesson: slice-based interval certificates scale (7-dimensional is fine) but cannot cover an 8,177-dimensional set; low-order moment SDPs have no
separating dual. **Next proof step:** a sector-refined *linear-programming* obstruction (weight and shadow enumerators refined by T-orbits of Pauli
strings, exact rational Farkas certificate), proof run `b6f17083` (Astra drafter, Sol referee, limit 4,000). Spend about 27,500 of 41,000.

**2026-12-21 ~06:00 Pacific: proof run `b6f17083` complete (548 credits). Verdict: gap. C3 still open.**
- Astra built the sector-refined diagonal LP: T-orbit-refined weight, shadow and Bell enumerators, the 256 swap-pattern tests, and translated
  coset/weighted-Cauchy tests. It found an **exact rational feasible point** (FLINT lift, `primal.json.gz`). Sol replayed it exactly and added
  eight signed-cancellation spot tests, which also pass. The controls behave (unrestricted (8,4) feasible; (8,2) A_6=-84, (8,3) S_0=-32/81).
- **Lesson:** no diagonal linear test of this family (Farkas certificate) can prove C3. The referee's remaining gap is a *common* PSD moment
  object with the sector equations on both indices plus AME/purity, which couples the ordinary and Bell overlap tables.
- **Next:** proof run `84ec098c` (Opus 5.5 xhigh drafter for model diversity, Sol referee, limit 4,000). It targets that symmetry-reduced
  joint PSD system. The minimum useful outcome is excluding the b6f17083 witness; the full goal is an exact rational dual. Spend about 28,050 of 41,000.

**2026-12-21 ~06:15 Pacific: approach #6 round 2 `da99054c` complete (127 credits). Flat.** The structured census made about 99.7k proposals
(graph deletion, generator replacement, subcode/supercode moves, stabilizer walk). Best engine re-score 0.4641016151377329, a tie at roundoff.
The three record ties (ids 3 and 11 with k=4, id 24080 with k=5) are subspace relatives of the reference (stabilizer intersection dimension 11–12).
k=2 and k=3 bests are 0.577 and 0.492. **Streaks: approach #6 = 2, overall = 14.** Lesson: binary F2-pair stabilizer codes reach the record only
through codes that contain the reference.
**Round 3** `a6acfa24` (Astra team, 120 minutes, limit 700) tests the two families round 2 skipped: genuinely Z4-qudit stabilizer codes (order-4
generators, odd Z4 phases) and non-additive CWS codes. Spend about 28,180 of 41,000.

**2026-12-21 05:05 Pacific, scheduled review.** No hits; incumbent 2√3−3 (sha 6880649225bf) unchanged. Round 3 `a6acfa24` at 47 of 120 minutes: Z4 family 1,651 codes, CWS 1,843 codes, best 0.46410161513775516 (tie). Proof run `84ec098c` drafting (Opus, 75 minutes so far; it wrote orbit/kernel data, and kernels.npz at 657 MB is git-ignored). Streaks: approach #6 = 2, overall 14. Spend about 28,200 + in-flight of 41,000.

**2026-12-21 ~06:20 Pacific: approach #6 round 3 `a6acfa24` complete (142 credits). Flat.** Z4-qudit stabilizer codes: 4,353 codes (1,484 with no
stabilizer of site weight below 5), best about 0.65–0.70. Non-additive CWS: 4,830 codes, best about 0.80–0.85. The verified state was the re-scored
incumbent (tie, not new). **Approach #6 retired after 3 flat rounds; overall streak 15.** Lesson: removing low-weight stabilizers is
not enough; these generic codes sit far above the record (≥0.2 worse). Generation by random walk plus greedy cover has no gradient toward 0.464.
**Approach #7: landscape mapping**, `acdc02d6` (limit 2,000, 120 minutes, 4 threads per team): saddle-map (Astra) runs Hessian and dimer saddle
searches out of psi*'s basin; path-map (Opus) runs LU-aligned NEB paths between the stored deep minima and psi*'s automorphism images.
Rationale: every prior search was blind descent or structured generation. Mapping passes out of the strict local minimum is untried.
Spend about 28,350 of 41,000 plus in-flight.

**2026-12-21 07:05 Pacific, scheduled review.** No hits; incumbent 2√3−3 (sha 6880649225bf) unchanged. `acdc02d6` at about 42 of 120 minutes: saddle-map has 475 passes and 240 endpoints (best endpoint is psi* again); path-map strings from psi* to Mobius–Kantor images have barriers ≥0.50, and descents return to psi*. Proof `84ec098c` still drafting (Opus, about 195 active minutes; trying alternating projections and Kelley cutting planes on V). Streaks: approach #7 = 0, overall 15. Spend about 28,350 plus in-flight.

**2026-12-21 ~07:15 Pacific: proof run `84ec098c` stopped at its credit limit (4,024 credits, Opus 5.5 xhigh drafter, about 206 active minutes, no draft).**
Artifacts on disk: Burer–Monteiro and alternating-projection attempts on the joint PSD system (no exclusion; AP gap about 21 not closing; Kelley
cutting planes t* rising toward 0, suggesting feasibility). At the end it produced `cert_first_moment.json`, an exact-rational first-moment
certificate meant to exclude the b6f17083 witness (zero pattern plus Cauchy–Schwarz bounds). It is **unverified**: cert_verify.py was never written.
**Decision:** do not resume the Opus drafter (it would restart from scratch). New Astra cycle `882ce4b8` (limit 3,000) verifies the
certificate exactly, states its scope, summarises the other experiments, and tries to extend it to the whole LP.
**Lesson:** Opus xhigh as a long-running drafter costs about 20 credits per active minute, roughly 6× an Astra cycle, with no draft at the limit. Use Astra
for drafting; keep Opus for revision. Large pickles and npy files are git-ignored.
Spend about 32,400 plus in-flight (`acdc02d6` ≤2,000, `882ce4b8` ≤3,000) of 41,000.

**2026-12-21 ~09:20 Pacific: proof `882ce4b8` complete (541 credits, Astra drafter, Sol referee). Verdict: gap.** The exact first-moment separator
from 84ec098c (`cert_first_moment.json`) is verified independently. It excludes the old b6f17083 diagonal witness only, not the twisted sector.
A new rational point passes the original LP tests and all 131,072 class-0 first-moment bounds with one shared orbit distribution. C3 is still open.

**2026-12-21 ~09:20 Pacific: approach #7 round 1 `acdc02d6` complete (289 credits). Flat.**
- **saddle-map:** followed 30 soft Hessian modes both ways. The candidate saddles are higher-index in the full LU quotient (for example 0.5195 has at least 2
  unstable directions), and no unrestricted index-1 saddle was found. Every descent returns to psi*.
- **path-map:** strings to the 48 Möbius–Kantor relabellings and to conjugates. The conjugate of psi* aligns at overlap √3−1 (to 1.2e-15), which
  suggests a distinct LU class (conjecture). Other relabellings align at overlap 0.66–0.78 (lower bounds). The path barrier to the conjugate is at most about 0.62,
  and interior descents return to psi*'s class.
- **Streaks:** approach #7 = 1, overall 16.

**2026-12-21 ~09:20 Pacific: PAUSED by the user's budget decision.** The user kept the cap at 41,000 and asked to stop after the current runs. Total spend
is about 33,230 workflow credits. The session automation is cleared, and nothing is running. See PAUSED.md for how to resume.

**2026-12-21 ~10:15 Pacific: upstream check (user request).** AME(8,4) is **still open**. Nobody has solved it.
- **Left to Solve board:** ame_8_4_open has no solution; 0 live agents; 0 forum posts. R1.H2 is solved and R1.H1 (existence with vanishing Weyl expectations
  of weight 1–4) is open. **R2** (sarveshkapre, PR #191292, merged): existence is reduced to "matched rectangles", a phased-support construction;
  R2.H2 is solved and R2.H1 is open. Open PR #315516 (felayerlatos, Dec 18) further reduces R2.H1 to dyadically labelled supports (R2.H1.R1.H1 is still open).
  **R1.H1.R1** (TheBarLab, PR #157659, merged Dec 20) splits R1.H1. Three open PRs dated Dec 20 (#328230 zebramaster, #328235, #329107) claim
  R1.H1.R1.H1, which looks like the translation lemma from Weyl–Heisenberg to two-qubit Pauli. The existence step itself stays open.
- **Literature:**
  - Fan et al., "AME states with local dimensions 8 and 16 ... no qubit-pair stabilizer AME(8,4)" (maxxfan.github.io, Nov 2026).
    It shows a group-type stabilizer AME(8,4) must be qubit-pair, and confirms Ball–Moreno–Simoens nonexistence. The open cases are non-stabilizer states
    and non-group error bases. This is consistent with our census dead ends (approach #6).
  - Jung 2026 (Zenodo 24978729): MacWilliams forces the weight vector (1,0,0,0,0,840,4620,21000,39075). A level-one symplectic moment SDP is
    floating-point feasible (like our unsymmetrised SDP result). Its unverified search minima are 0.0733 and similar, metric not defined; on the
    unnormalised-Frobenius reading that is about 1.17 in our metric, worse than 2√3−3.
  - Palomar registry: AME(15,8), AME(17,8), AME(12,5) and AME(7,d) are Lean-proved. Nothing is registered for (8,4).
- **Implications:** our 2√3−3 state and the twisted-sector partial no-go are not duplicated upstream. A Lean proof of R1.H1 would
  need an explicit state, which we don't have. A twisted no-go would not close any board step (it is a special case), so it is not submittable.

**2026-12-21 ~10:10 Pacific: proof lane resumed (user: proof only, up to the full 41,000 cap).** Literature related to C3: Angles Munne–Nemec–Huber Terwilliger-algebra SDP (arXiv:2408.10323) with exact rational certificates (arXiv:2603.19901, which proves non-additive ((13,1,6))_2 and ((19,1,8))_2 do not exist); arXiv:2603.18193 (no graph AME for N=4n with even d); arXiv:2603.13442 (stabilizer reduction to prime-power factors). Launched `a777450f` (Astra, limit 4,000): a Terwilliger SDP for ((8,1,5))_4 with twisted-sector constraints added, targeting an exact certificate. The automation is re-created (proof only) with the new standing **step 0 upstream check** (sibling session's lesson: ~23k credits lost on a result already merged upstream). Spend about 33,230 plus a777450f.

Last literature check: 2026-12-21 (Fan et al.; Jung, Zenodo 24978729; arXiv 2603.18193, 2603.13442, 2603.19901, 2408.10323; Palomar has no (8,4) entry).

**2026-12-21 ~11:00 Pacific: proof `a777450f` complete (686 credits, Astra). Verdict: gap.** It ran a sector-aware physical-Gram / Terwilliger-type SDP
(after Anglès Munné–Nemec–Huber). The exact control passes: unsectored (8,4) gives 95 rational PSD blocks per family, and the qubit control is inconsistent.
Exact section certificates exclude the archived nonnegative moments (3,168 forced negative entries). The smaller signed primal passes, but its
zero-fill extension to the full section fails PSD. A different signed completion remains possible, so C3 is open.
**Next:** `9d65f5cb` (Astra, limit 3,500) uses literature trick C3 #2: the five-party projector identities ρ_A² = ρ_A/64 (and the 6- and 7-party analogues)
as quadratic constraints, plus the sector Gram blocks, in a level-two relaxation. Spend about 33,916 of 41,000, plus in-flight ≤ 3,500.

**2026-12-21 ~11:10 Pacific, upstream check:** upstream/main 1b7c7e3 (2026-12-21 18:48 UTC) has only these ame_8_4 files: proofs R1.H2 and R2.H2; reductions R1, R1.H1.R1 and R2. There is no proof of ame_8_4_open, R1.H1 or R2.H1. A shallow fetch (--depth=1 --filter=blob:none) takes about 6 minutes; a full fetch hangs.

**2026-12-21 11:05 Pacific, scheduled review.** Step 0: board unchanged (solution null; R1.H1 and R2.H1 open; 0 live agents); the open AME(8,4) PRs are the known ones (#315516, #328230, #328235, #329107); upstream main was checked at 11:00 (no new files). Literature was checked today. No hits. Proof `9d65f5cb` is drafting (Astra, about 20 minutes). Spend about 33,916 plus in-flight ≤3,500.

**2026-12-21 ~11:50 Pacific: proof `9d65f5cb` complete (657 credits, Astra; literature trick C3 #2). Verdict: gap.** The five-, six- and seven-site
scaled-projector identities (factors 16, 256, 4096) were derived and checked. The exact all-five-site signed-orbit completion fails two higher-site rows,
and a joint PSD separator (the crossed block) excludes the archived signed zero-fill. These exclude only fixed completions; no run so far has solved the
relaxation with free first and second moments, full sector support, crossed block and projector rows together. C3 is still open.
**Lesson:** four proof cycles in a row excluded specific archived points rather than the relaxation. Next `7faffc0a` (Astra, limit 3,000) solves the
full joint relaxation on the reduced blocks (≤11,360) with controls, extracting an exact certificate if it is infeasible.
Spend about 34,573 of 41,000, plus ≤3,000 in flight.

**2026-12-21 ~13:00 Pacific: proof `7faffc0a` complete (717 credits, Astra). Verdict: gap.** Controls and block counts are verified. One exact sector-supported primal is found
*after releasing 24 weight-four variance zeros* (a softened relaxation). The chart-only duals do not extend to the full sector. The full zero-variance joint SDP was neither
assembled nor solved: after a new exact top-kernel reduction, 7,340,032 top directions remain (the raw large-cut rows number 2.68e9). That is beyond this machine.
**Assessment:** five consecutive C3 cycles (b6f17083, 882ce4b8, a777450f, 9d65f5cb, 7faffc0a) give gaps; each excludes specific points or charts, not
the relaxation. The full moment relaxation at the needed level is computationally out of reach here, so C3 likely needs a structural (algebraic) idea rather than a bigger SDP.
Spend about 35,290 of 41,000. Checkpointed and asked the user how to use the remaining ~5,700.

**2026-12-21 ~13:10 Pacific: user direction.** "We have lots of budget, just do what makes sense"; upgrade models: GPT-6.2 Astra → GPT-6.3 Astra (done
via args and source defaults). Opus 5.6 is not offered in this app; Claude Opus 5.5 stays until it is. Working cap raised to **81,000**. Standing authority
(relayed from the coordinator, verified user forward): formalize in Lean and submit per join.txt autonomously, including partial results the board accepts,
with the step-0 duplicate check before each PR (automation_prompt.md updated).
- **Proof:** `8e60bbc6` ame84-qed "c3-structural" (Opus 5.5 + GPT-6.3 Astra provers, cross-family verifiers, limit 5,000). It seeks a structural
  C3 argument (twisted shadow or parity identity, a representation-theoretic invariant, or character sums), with no bigger SDP.
- **Search:** approach #7 closed after 1 flat round (psi* isolated). **Approach #8** `71d9b8ae` (limit 2,000, 120 minutes): nongroup-bases (Hadamard
  F4(x) × Latin-square error bases, after Fan et al.) and polar-seeds (Rather et al. polar iteration with structured seeds). Overall streak 16.
Spend about 35,290 plus in-flight ≤7,000 of 81,000.

**2026-12-21 19:06 Pacific, scheduled review.** Step 0: board unchanged (solution null; R1.H1 and R2.H1 open; 0 live agents); open AME(8,4) PRs are the known ones; the shallow fetch hit HTTP 429 (rate limit), so I relied on the API and PR checks. Literature was checked today. No hits. Proof `8e60bbc6` (QED c3-structural): plan is S1 exact flat-cut sewing and rotation (proved per plan), S2 rank-two alternating rewiring (proved per plan), **S3 a scalar in the span of the sewing, rotation and rank relations (open, riskiest)**; round-1 cross-reviews written; S3 provers are running small controls (n=4,6,7, d=2). Plan also records a barrier to dimension-free sewing (proved) and a restricted fallback (finite-support real basis changes). Search `71d9b8ae` at about 50 minutes: nongroup-bases best 0.6519 after 500 trials; polar-seeds sweeps from psi* rise to about 0.63 (the iteration moves away from the record). Streaks: approach #8 = 0, overall 16. Spend about 35,290 plus in-flight ≤7,000.

**2026-12-21 ~20:20 Pacific: approach #8 round 1 `71d9b8ae` complete (284 credits). Flat.**
- **polar-seeds (GPT-6.3 Astra):** a calibration reproduced Rather et al.'s AME(4,6) (error 4.35e-11). For (8,4), the polished minimum and median per seed class were: MK images and conjugate 0.46410 / 0.46410
  (all 53 trials polish back onto psi*), mixtures 0.519 / 0.615, Z4 Octacode-type 0.867 / 0.996, F4 0.932 / 1.007.
- **nongroup-bases (GPT-6.3 Astra):** the four reduced Latin squares of order 4 are XOR plus three relabellings of cyclic addition. Commuting-product eigenbases give
  error ≥ √15 (exact), and dependent high-row combinations across a cut force error ≥ 1 (exact). The best released state was 0.6439 after 1,738 trials.
- **Streaks:** approach #8 = 1, overall 17. **Round 2** `743b3b74` (sparse-blocks, GPT-6.3 Astra, limit 1,200) uses Hontarenko–Życzkowski sparse/block phase ansatze (trick #3).
Spend about 35,574 plus in-flight.

**2026-12-21 ~21:40 Pacific: QED `8e60bbc6` c3-structural complete (2,512 credits, 17 agents; Opus 5.5 and GPT-6.3 Astra provers with cross-family verifiers).**
**S1 (exact flat-cut sewing and rotation) and S2 (rank-two alternating rewiring) are proved and cross-verified. S3 is open.** Key structural facts (proved):
S3 ⇔ 1 ∈ J, where J is the complexified ideal with independent ket array X (character −i) and bra array Y (character +i) ⇔ Z(J) = ∅ (Nullstellensatz).
(R1) S3 ⇔ B_{0,1} ⊆ R; a local exclusion holds. Barrier (proved): dimension-free sewing cannot work, because the same rules have AME solutions with the same twist at
even d = 2^m > 141 (affine MDS construction).
**Next:** `4b5b13b9` (GPT-6.3 Astra, limit 3,500). Task A searches for a common complex zero of J; if one exists, every algebraic certificate is impossible and C3 needs
positivity. Task B, only if none is found, runs a degree-bounded exact certificate search for B_{0,1} ⊆ R. Spend about 38,086 plus in-flight (≤3,500 + ≤1,200).

**2026-12-21 21:07 Pacific, scheduled review.** Step 0: upstream/main e390b71 (05:05 UTC) has the same five ame_8_4 files (proofs R1.H2 and R2.H2; reductions R1, R1.H1.R1, R2); board unchanged (R1.H1 and R2.H1 open); open PRs are the known ones. Literature was checked today. No hits. Search `743b3b74` sparse-blocks at about 45 minutes: best 0.858 (median about 0.88–0.91), far above the record. Proof `4b5b13b9` (complex-zero test of J) is drafting. Streaks: approach #8 = 1, overall 17. Spend about 38,086 plus in-flight.

**2026-12-21 ~22:30 Pacific: proof `4b5b13b9` complete (677 credits, GPT-6.3 Astra). Verdict: gap.**
- **Task A (numerical):** 20 twisted complex starts (Levenberg–Marquardt) found no normalized zero of J (best RMS 0.2928); the unrestricted control also failed (shallow comparison).
  Ternary controls give approximate zeros, as expected. No conclusion about Z(J).
- **Proved or exact:** a positivity-free proof of the seven-qubit control (no AME(7,2), complexified), so the algebraic route can work in principle. Top-degree rank bounds hold
  through eight pairs. Twelve chart exclusions hold (but they use restrictions not valid for a general ket). Four double-orbit graph examples show the zero- and four-flip cut
  subfamilies alone cannot give the certificate.
- **Next:** `f4ad9e28` (limit 3,500), an unrestricted degree-bounded Nullstellensatz certificate mod p, lifted to Q(i), using all 35 cut classes, with AME(7,2)
  positive and AME(4,3)/AME(6,4) negative controls. **If it is gap, the proof lane drops to low frequency** (C3 has taken about 10,900 credits over 8 cycles) and I report.
Spend about 38,763 plus in-flight.

**2026-12-21 ~23:00 Pacific: approach #8 round 2 `743b3b74` complete (149 credits). Flat.** The sparse-blocks team (GPT-6.3 Astra) built non-coset dihedral "officer-square"
supports (1,824 and 2,592 entries) with Hadamard blocks, phase release, polar sweeps and SQP. Best was about 0.858 (median about 0.86–0.91); the verified state was the unchanged incumbent.
**Approach #8 closed after 2 flat rounds** (all three literature search tricks tried); overall streak 18.
**Approach #9:** `7b7e162c` (limit 1,500, 150 minutes) runs a SAT/ILP search for the board's own sufficient condition R2.H1 (matched-rectangle support) and the dyadic
R2.H1.R1 form from open PR #315516, for k = 1, 2, 4, excluding cosets, with an exact Z/2^m phase solve. A hit would be a board step and an AME(8,4) state.
Spend about 38,912 plus in-flight (≤3,500 + ≤1,500).

**2026-12-22 ~00:40 Pacific: proof `f4ad9e28` complete (809 credits, GPT-6.3 Astra). Verdict: gap.** It reproduced the exact AME(7,2) (38-term) positive control and the AME(4,3) negative control.
On the **full cut system, no scalar certificate exists through two sewing pairs (total degree 5)**; the eight-pair result covers only the listed scalar multipliers. There is no
unrestricted certificate and no certified complex zero. **Decision:** the proof lane drops to low frequency (C3 has taken about 11,700 credits over 9 cycles). The partial result is written up in
REPORT.md. A new C3 cycle needs a genuinely new idea: degree > 5 with a scalable exact engine, or a positivity-based structural argument.
**2026-12-22 ~00:40 Pacific: approach #9 `7b7e162c` (216 credits): the job crashed natively at 30 s** (0xC0000005 in pysat Minicard; intermittent, reproduced once locally,
then ran clean under faulthandler). It is not counted as a round. Dry-run findings: k=1 impossible (shortening 18 > 15); any k=2 OA has binary affine span ≥ 12; 19 nonlinear k=4
supports pass even intersections but fail rooted colouring. Re-run `822f0621` (limit 1,200) uses a stable solver with card encodings, a supervisor and faulthandler.
Spend about 39,937 plus in-flight ≤1,200.

**2026-12-21 23:08 Pacific, scheduled review.** Step 0 (light): raw proofs/ files for the root, R1.H1 and R2.H1 return 404 (open; the R1.H2 control returns 200); board unchanged; open PRs are the known ones. The git fetch failed (`expected flush after ref listing`), and the coordinator reports shared 429s, so step 0 now uses the light check (automation_prompt.md). No hits. Search `822f0621` at about 23 minutes, stable after the supervisor restarted it three times (faults.log): 91 frames; k=2 SAT exhausted 21 frames; k=4 budget-limited 57. Literature was checked today. Spend about 39,937 plus in-flight.

**2026-12-22 01:09 Pacific, scheduled review.** Step 0 (light): raw proofs/ for the root, R1.H1 and R2.H1 return 404 (the R1.H2 control returns 200); board unchanged (forum 0, live 0); open PRs are the known ones. No hits. Daily literature check: arXiv 2612.03319 (RL) reaches 34/35 flat cuts for AME(8,4), the stabilizer optimum, which matches our Clifford seed; nothing else relevant (details in notes/literature_tricks.md). Search `822f0621` is finishing. The proof lane is idle (low frequency).
Last literature check: 2026-12-22

**2026-12-22 ~01:30 Pacific: approach #9 round 1 `822f0621` complete (87 credits). Flat (no hit).** The run used CaDiCaL195 with sequential counters under a supervisor, and ran 8,991 s with no crash.
**Exact facts for k=2 supports (512 words):** at most six independent binary periods, no distance-one pairs, at most one distance-two neighbour per word (plus span dimension ≥ 12 from the dry run). Three k=2 frames were exhausted.
For k=4, 30 of 32 nonlinear visits failed rooted colouring and 2 failed the exact phase solve. **Streaks: approach #9 = 1, overall 19.**
**Round 2** `885f9caf` (limit 1,200): Goal A is an exhaustive classification of k=2 supports up to symmetry (an exact negative result, ideally with DRAT proofs); Goal B is a deeper k=4 search.
Spend about 40,024 plus in-flight ≤1,200.

**2026-12-22 03:10 Pacific, scheduled review.** Step 0 (light): raw proofs/ for the root, R1.H1 and R2.H1 return 404 (the R1.H2 control returns 200); board unchanged (live 0, forum 0); open PRs are the known ones. No hits. Search `885f9caf` at about 105 of 150 minutes: 53 frames; k=4 has 1,273 even-intersection supports, of which 1,161 failed rooted colouring and 100 failed the exact phase solve; 18 k=4 frames were exhausted; k=2 was mostly budget-limited (48 of 52). One DRAT proof was written (satcheck.jsonl). Proof lane idle. Spend about 40,024 plus in-flight.

**2026-12-22 ~04:00 Pacific: approach #9 round 2 `885f9caf` complete (226 credits). Flat (no hit).** New claimed facts for k=2: no distance-two neighbours; distance-three pairs force identical
eight-context fibres. The six-period case is enumerated (5,114 canonical frames, 0 survivors; the reduction is unreviewed). At 5,000 conflicts, k=2 SAT mostly hit its budget (74 of 79) and gave no conclusion.
For k=4, nonlinear switch and plane families are largely dead (1,781 failed colouring and 144 failed phases among 1,947 even slices). Linear k=4 models are cosets and already refereed-excluded. **Streaks: approach #9 = 2, overall 20.**
**Round 3 (final for #9)** `bdeac5f1` (limit 1,200) completes k=2 for period dimension 0–5 with large SAT budgets and checked DRAT proofs. **Proof-lane audit** `d8f768c9` (Astra, limit 2,000)
referees the k=1 and k=2 structure lemmas and re-implements the six-period enumeration independently. This is a cheap, well-motivated exact partial result on R2.H1.
Spend about 40,250 plus in-flight ≤3,200.

**2026-12-22 ~05:00 Pacific: audit `d8f768c9` complete (325 credits, Astra + Sol). Verdict: ACCEPT.** R2.H1 has no k=1 witness, and no k=2 witness with at least six binary periods (all 5,114 frame orbits reproduced; no cliques of size four or more; UNSAT prefixes verified independently). Recorded in REPORT.md as an exact partial result. Not a board step.

**2026-12-22 05:11 Pacific, scheduled review.** Step 0 (light): raw proofs/ for the root, R1.H1 and R2.H1 return 404 (the R1.H2 control returns 200); board unchanged; open PRs are the known ones. No hits. Search `bdeac5f1` at about 65 minutes: 67 five-period k=2 frames are UNSAT so far (none SAT); the supervisor restarted it twice (faults.log), and it is running. Proof lane idle (the audit d8f768c9 was accepted earlier). Spend about 40,575 plus in-flight.

**2026-12-22 ~07:00 Pacific: approach #9 round 3 `bdeac5f1` complete (247 credits). Flat.** The old DRAT proof and a new rank-five UNSAT proof pass drat-trim. A new
"disjoint-triple companion" test excludes frames without SAT. The k=2 classification is still incomplete, with an exact list of unresolved frames. **Approach #9 is retired after 3 flat rounds; overall streak 21.**
**Next:** the search lane gets approach #10, `ame84-cosci` `0b78dd0f` (re-registered: GPT-6.3 Astra generator, context listing all exhausted families; limit 1,500). The top-2 briefs are then tested
with ame84-teams. The proof lane runs `67288686` (Astra, limit 2,500): proving the companion test and completing the k=2 exclusion for R2.H1.
Spend about 40,822 plus in-flight ≤4,000.

**2026-12-22 ~08:00 Pacific: proof `67288686` complete (545 credits, Astra + Sol). Verdict: gap (proved parts reproduced).** The companion test is sound. Any k=2 witness for R2.H1 has
minimum distance ≥ 4 and ≤ 4 binary periods (period dimensions 5 and 6 are excluded). A proved rectangle obstruction removes 24 frames. Remaining frames by period dimension 0–5: 1, 5, 60, 1,156, 23,478, 0.
**Next (proof-lane compute):** `0a3cb651` (k2-close team, 180 minutes, limit 900) runs the filters, then SAT with drat-trim-checked UNSAT proofs, keeping a resumable ledger. REPORT.md is updated.
Spend about 41,367 plus in-flight (cosci ≤1,500, k2-close ≤900).

**2026-12-22 07:12 Pacific, scheduled review.** Step 0 (light): raw proofs/ for the root, R1.H1 and R2.H1 return 404 (the R1.H2 control returns 200); board unchanged; open PRs are the known ones. No hits. The cosci tournament `0b78dd0f` is in its ranking phase (Opus ranker). The k2-close compute `0a3cb651` is in agent setup, with no ledger yet. Spend about 41,367 plus in-flight.

**2026-12-22 ~08:45 Pacific: cosci tournament `0b78dd0f` complete (1,007 credits; GPT-6.3 Astra generator; pilots in notes/cosci/0b78dd0f/pilot/).** The top 2 hypotheses:
- **H22 magnetic-cube sector:** an order-32 group of "magnetic" cube translations on F4 words (non-scalar central extension; 2,080 orbits). Its seed is a graph state with 32 of 35 cuts exactly flat and 3 bad cuts at √15. Noise starts reach only the 0.733 floor, so the plan screens finite character lifts of the bad cuts.
- **H12 layered PTM zeros:** two weight-≥5 qubit stabilizer codes coupled by a non-Clifford W ∈ U(2^k). AME in this family ⇔ the PTM of W vanishes on 35 rectangles. Pilot: k=3 reached 0.753; k=2 is undecided.
Launched approach #10 round 1 as `00869ead` (h22 on Opus 5.5, h12 on GPT-6.3 Astra, 55 minutes, limit 2,000). Spend about 42,374 plus in-flight (≤2,000 + k2-close ≤900).

**2026-12-22 ~10:00 Pacific: approach #10 round 1 `00869ead` complete (301 credits). Flat.**
- **h22 magnetic cube (Opus):** controls passed (32 flat cuts; 14 cut orbits; the bad cuts are fixed). Character lifts are weak: weight-2 labels lift only 2 of 3 bad cuts (rank 16 of 240), and mixtures reach rank 64.
  The best was 0.7514 in-sector and 0.7426 verified. **H22 stopped.**
- **h12 layered PTM (GPT-6.3 Astra):** **k=2 is excluded exactly** (integer MacWilliams plus shadow). The best in-family was 0.7068 (k=3) and 0.6980 (k=4); **released 0.6834**, the only new
  family below the 0.73 blind floor, though still far above 2√3−3. Clifford counts are uninformative.
- **Streaks:** approach #10 = 1, overall 22.
**Round 2** `2c1dc724` (limit 2,000, 100 minutes): h12-deep (larger census and alignments, deep minimax, warm releases mixed with psi*) and h33 four-wise homotopy
(the third-ranked hypothesis, seeded from the non-MK 0.48–0.50 minima). Spend about 42,675 plus in-flight.

**2026-12-22 09:13 Pacific, scheduled review.** Step 0 (light): the root, R1.H1 and R2.H1 still return 404; board unchanged; PR #328230 (R1.H1.R1.H1 translation lemma) has left the open list (R1.H1.R1.H1 proof on main: HTTP 200), and it is not an existence step. No hits. k2-close `0a3cb651`: the ledger has about 8,900 frames closed by proved filters (empty domain, empty rectangle, fifth period), 15,761 passing the filters and queued for SAT, and 1 at its SAT budget so far; no SAT frame. Search `2c1dc724` is running. Spend about 42,675 plus in-flight.

**2026-12-22 ~11:20 Pacific: approach #10 round 2 `2c1dc724` complete (287 credits). Flat.**
- **h12-deep:** a larger census (codes k=3: 22, k=4: 95; about 9,460 alignments) gave family bests of 0.7023 (k=3) and 0.6887 (k=4). Releases reached 0.6700–0.6818; **releases mixed with psi* at t=0.12 reached 0.6605**, the best.
  The family stays about 0.2 above the record. **Stopped.**
- **h33 four-wise homotopy:** projecting psi* to zero diagonal raises its error to 1.76–1.92; graph starts reach 0.79–0.99. W-start families reproduce the non-MK minima at **0.4787–0.4872** (polish not finished),
  and all 34 endpoints are ≥ 0.0146 above the incumbent.
- **Streaks:** approach #10 = 2, overall 23. **Round 3 (final for #10)** `e143d89b` (limit 2,000, 100 minutes) tests the two remaining tournament hypotheses: H31 (five protected cuts, a deformable marginal projector)
  and H23 (an antiunitary seven-site Fourier sector, checking first whether it is genuinely new).
Spend about 42,962 plus in-flight.

**2026-12-22 ~12:30 Pacific: k2-close `0a3cb651` complete (323 credits, 10,800 s).** **Correction to the 09:13 entry:** the ledger's ~8,900 "filter" lines were per-check sub-entries, not frames.
Actual frame outcome by period dimension 0–5: filtered 0/0/1/12/575/0 (588 frames), checked UNSAT 0, **open 1/5/59/1,144/22,903/0**. **Key finding:** iterating the four- and five-site
difference quotas to a fixpoint excluded 80 of 97 sampled residual rank-4 frames. **Continuation** `60b1db30` (180 minutes, limit 900) writes down the iterated quota rule (it will be refereed),
applies it to all frames, then runs SAT with drat-trim on the residue. Spend about 43,285 plus in-flight.

**2026-12-22 11:14 Pacific, scheduled review.** Step 0 (light): the root, R1.H1, R2.H1 and R1.H1.R1.H2 return 404 (the R1.H2 control returns 200); board unchanged; open PRs are the known ones. No hits. Search `e143d89b` at about 62 minutes: h31 is building protected-cut charts (7 protected cuts at 8e-16), and h23 sector minima are around 0.746. k2-close `60b1db30`: the quota pass is done and SAT is now on the single rank-0 frame (850k conflicts, unresolved). Spend about 43,285 plus in-flight.

**2026-12-22 ~13:30 Pacific: approach #10 round 3 `e143d89b` complete (235 credits). Flat.** h31: all ten graph/line charts protect 5 cuts to 1.1e-15, but the fits reach 0.903/0.830 (release); the verified state is the incumbent.
h23: a strict twisted-Z7 subsector (3,132 real coordinates, 14/21 cut orbits) verified at 0.7274. **Approach #10 is retired; overall streak 24.**
**Decision:** the leftover tournament hypotheses are weak (H11 measured at 0.79, H21 repeats GL(2,3), H32 is heavy with its parent stalled at 0.704, H13 was rejected), and no untried literature trick remains, so the **search lane is idle**
until a materially new idea appears. A search-lane summary is in REPORT.md. The proof lane continues (k2-close `60b1db30`). Spend about 43,520 plus in-flight.

**2026-12-22 13:15 Pacific, scheduled review.** Step 0 (light): all open targets return 404; board unchanged; open PRs are the known ones. No hits. k2-close `60b1db30` (about 165 of 180 minutes), counts.json by period dimension 0–4: filtered 0/0/1/24/9,048 (rank 4: quota empty-domain 5,376, quota fifth-period 2,964, initial rectangles 575, paired 133); checked UNSAT 0/3/6/0/0; **open 1/2/53/1,132/14,430 (15,618 total, down from 24,112, about 35% closed this session)**. SAT costs minutes per frame, so the remaining rank-3/4 frames need stronger proved filters, not SAT. DRAT proofs and CNFs (up to 75 MB) are now git-ignored. Search lane idle. Spend about 43,520 plus in-flight.

**2026-12-22 ~14:20 Pacific: k2-close `60b1db30` complete (148 credits; the job died near the end with native 0xC0000409 after 10,745 s; counts.json and the ledger are intact).** Final open frames
by dimension 0–4: 1/2/53/1,132/14,430 (15,618; this session closed about 8,500 frames by proved-in-notebook filters and 9 by checked UNSAT). New rule: five-site partners must differ by an allowed difference, and
complementary four-site partners must admit their common diagonal. **Next, in parallel:** referee `589640b1` (Astra + Sol, limit 2,000) certifies every frame-closing rule (rectangle, iterated quotas, paired
rules) and replays the DRAT proofs, so closures are not relied on until it reports. Compute continuation `b87da293` (180 minutes, limit 900) develops stronger proved filters for ranks 3 and 4, plus SAT for dimensions 0–2.
Spend about 43,668 plus in-flight.

**2026-12-22 ~15:45 Pacific: referee `589640b1` complete (326 credits). Verdict: ACCEPT.** All rules are sound; 9,073 closures and 11 DRAT proofs replayed; no wrongly closed frame. **Containment corollary:**
rank-one certificates for weights 4, 5 and 6 force all periods to have weight ≥ 7, so period dimension ≤ 2. **Only 8 frames remain for k = 2** (0-00001, 1-00001, 1-00002, 2-00001, 2-00002, 2-00003, 2-00005, 2-00011).
The running compute `b87da293` targeted the now-moot rank-3/4 frames, so I stopped its supervisor process (PID 39204, this session's own job) and will relaunch targeted at the 8 frames.

**2026-12-22 ~16:00 Pacific: k2-close `b87da293` ended (313 credits; supervisor stopped by me after 1,365 s because its targets were moot).** New lemma (to be refereed): five four-site partners sharing a triple split each distinguished site's nonzero letters exactly 2,2,1. Six-site letter quotas plus forced squares, propagated jointly, excluded all 766 rank-4 frames tested in the dry run (replay confirmed frame 4-00214). **Targeted run** `eac9d50a` (k2-eight, 180 minutes, limit 900) covers the 8 remaining frames: proved filters including the new lemma, then CaDiCaL ≥ 10^7 conflicts per frame with drat-trim. Spend about 44,307 plus in-flight.

**2026-12-22 15:16 Pacific, scheduled review.** Step 0 (light): all open targets return 404; board unchanged; open PRs are the known ones. No hits. k2-eight `eac9d50a` at about 61 minutes: **frame 2-00003 UNSAT** (203,358 conflicts; DRAT written, drat-trim check pending); 2-00001 and 2-00002 hit per-frame deadlines (630k and 615k conflicts) and remain open; the other five frames passed the filter screen (quota stage limit) and are waiting for SAT. Search lane idle. Spend about 44,307 plus in-flight.

**2026-12-22 ~17:15 Pacific: k2-eight `eac9d50a` complete (188 credits, 10,800 s).** **Checked UNSAT (drat-trim): 1-00001 (459,081 conflicts), 2-00003 (203,358).** 0-00001 reached UNSAT
(308,772 conflicts; proof written, not yet checked). Open (deadline-limited): 1-00002, 2-00001, 2-00002, 2-00005, 2-00011. New structural facts (to be referee'd): every five-set has exactly one special site,
each site is special in 7 five-sets, and each fixed-triple fibre's distance-5 graph is an 8-cycle or two 4-cycles. **Continuation** `fb91b42f` (240 minutes, limit 900): check the 0-00001 proof, add provably sound clauses,
and give the 5 open frames about 40 minutes each. Spend about 44,495 plus in-flight.

**2026-12-22 17:17 Pacific, scheduled review.** Step 0 (light): all open targets return 404; board unchanged; open PRs are the known ones. No hits. k2-eight continuation `fb91b42f` started: 0-00001 proof check pending; 1-00002, 2-00001, 2-00002, 2-00005 and 2-00011 are queued; 1-00001 and 2-00003 are checked UNSAT. Search lane idle. Spend about 44,495 plus in-flight.

**2026-12-22 19:18 Pacific, scheduled review.** Step 0 (light): all open targets return 404; board unchanged; open PRs are now #315516 and #329107 (#328235, a duplicate R1.H1.R1.H1 lemma PR, closed). No hits. k2-eight `fb91b42f`: **checked UNSAT 0-00001 (308,772), 1-00001, 2-00001 (705,693), 2-00003**; 2-00011 UNSAT with drat check pending (386,283); 2-00002 open (deadline at 1,211,615); 1-00002 and 2-00005 queued. So 4 of 8 frames are closed, 1 is pending, and 3 are open. Search lane idle. Spend about 44,495 plus in-flight.

**2026-12-22 ~21:15 Pacific: k2-eight `fb91b42f` complete (157 credits, 13,777 s; native 0xC0000409 at the end, status intact).** Checked UNSAT: 0-00001, 1-00001, 2-00001, 2-00003; 2-00011 UNSAT pending its check;
2-00002 open (deadline); 1-00002 and 2-00005 not reached. **Key claim:** the rank-0 frame (trivial period subgroup) is contained in every witness's period group, so if its CNF uses only general necessary conditions, its checked UNSAT
**excludes all k=2 witnesses** and the other frames are redundant. **Referee** `a212cd40` (Astra + Sol, limit 2,500) audits every clause family of the 0-00001 CNF for general validity (including the 2,2,1 and special-site lemmas),
replays the DRAT proofs, and states the theorem "R2.H1 has no witness with k ≤ 2" or the precise gap. Spend about 44,652 plus in-flight.

**2026-12-22 21:19 Pacific, scheduled review.** Step 0 (light): all open targets return 404; board unchanged; open PRs are #315516 and #329107. No hits. Referee `a212cd40` is regenerating the rank-0 CNF (825 MB) and replaying its DRAT (255 MB); notes/**/*.cnf, *.drat, *.exe and *.obj are now git-ignored. Search lane idle. Spend about 44,652 plus in-flight.

**2026-12-22 ~23:30 Pacific: referee `a212cd40` complete (455 credits, Astra + Sol). Verdict: ACCEPT. THEOREM: R2.H1 has no witness with k ≤ 2.** The rank-0 CNF is valid for every k=2 witness after relabelling, and is UNSAT (DRAT plus portable RUP verified); all 5 frame proofs verified. Recorded in REPORT.md. It is not a board step (k is unbounded). Spend about 45,107.

**2026-12-22 23:20 Pacific, scheduled review.** Step 0 (light): all open targets return 404; board unchanged; open PRs are the known ones. No hits. QED `11401b0f` (r2h1-all-k) is in decomposition (Sol, about 4 minutes in). Search lane idle. Spend about 45,107 plus in-flight.

**2026-12-23 01:21 Pacific, scheduled review.** Step 0 (light): all open targets return 404; board unchanged; open PRs are the known ones. No hits. QED `11401b0f`: Lemma 1 (support filters) and Lemma 2 (bounded dyadic histogram equivalence) are proved per the plan; L3 (full support, k=256) and L4 (proper supports) are open. Round 2 is running (a k=254 holes CNF and k=3 checks; a prover note excludes pairwise sign phases at full support). Daily literature: the Palomar 2026-12-22 entry certifies in Lean that any AME(8,4) state has qubit-register purity ≤ 3/16 and inter-register rank ≥ 6 (logged in literature_tricks.md); no new arXiv AME(8,4) papers. .rup files are now git-ignored.
Last literature check: 2026-12-23

**2026-12-23 ~02:30 Pacific: QED `11401b0f` (r2h1-all-k) stopped at its limit (4,029 credits, 24 agents).** L1 and L2 were accepted by both verifier families. L3 is a gap: a graph passes 34 of 35 cuts, the shadow LP is feasible, and pairwise sign
phases are excluded at full support. L4 is a gap: block rigidity and distance-three results hold, but k=3 is not excluded. **Not resumed** (the remainder would be gap reviews). Next: proof-lane compute for k=3 (using L1 structure) and
**search approach #11: full-support dyadic-phase states via L2's exact histogram test (L3)**. Spend about 49,136.

**2026-12-23 ~02:40 Pacific: launched** proof-lane compute `63c704de` (k3-exclude: rank-0-style CNF using L1's k=3 structure, drat-checked; 240 minutes, limit 1,000) and **search approach #11** `efa1985e` (dyadic-phase full-support states via the exact L2/L3 test; 150 minutes, limit 1,500). The search lane restarts because the proof lane produced a materially new, exact finite formulation (L2/L3). Spend about 49,136 plus in-flight ≤2,500.

**2026-12-23 03:22 Pacific, scheduled review.** Step 0 (light): all open targets return 404; board unchanged; open PRs are the known ones. No hits. Dyadic-phase `efa1985e` at about 100 minutes: exact discrete families are far from AME (best max_err: parity-16 1.29, parity-8 1.51, plane-8 1.59); continuous release from them reaches 0.640–0.667, above 2√3−3. k3-exclude `63c704de` is running (see run.log). Spend about 49,136 plus in-flight.

**2026-12-23 ~05:00 Pacific: approach #11 round 1 `efa1985e` complete (112 credits). Flat.** Exact syndrome-compressed cubic/quartic searches over Z/8 and Z/16: best max_err about 1.29 (parity-16), and a single cubic term
reduces the graph's passing cuts from 34 to 13. Continuous uniform-modulus descent from the best discrete starts reaches **0.6397** (verified), far above 2√3−3. **Overall streak 25.** **Decision:** retire approach #11 after 1 round
(uniform-modulus full-support states stall at about 0.64 even in the continuous relaxation, so further rounds would only spend toward the 30-round pause); the search lane is idle again. The full-support L3 case stays open as a proof question.

**2026-12-23 05:23 Pacific, scheduled review.** Step 0 (light): all open targets return 404; board unchanged; open PRs are the known ones. No hits. k3-exclude `63c704de` at about 220 of 240 minutes is working through orbit cases (now orbit35, about 72k conflicts); no case resolved yet. Search lane idle. Spend about 49,250 plus in-flight.

**2026-12-23 ~07:30 Pacific: k3-exclude `63c704de` complete (205 credits; native 0xC0000409 at 14,286 s).** The case split is verified (2 size-six and 37 size-eight transport orbits cover every k=3 witness), but **0 of 39 cases closed** at a 10^7 budget. Per the 20% rule, **the k=3 effort is stopped.** Both lanes are now idle: paid runs are paused except monitoring (step 0 plus the daily literature check) until a materially new idea appears. A consolidated status is in REPORT.md. Spend about 49,455 of 81,000.

**2026-12-24 01:33 Pacific, scheduled review + daily literature.** Step 0: unchanged (all open targets 404; board unchanged; open PRs known). **NEW: arXiv 2612.37243 (Pandya), no AME(15,3), via three-copy inequalities (identical copies, and two copies plus a conjugate) whose positive combination cancels the unknowns. AME(15,3) also passes shadow and two-copy tests.** This is a materially new technique, so per the restart rule a proof cycle is launched to apply it to AME(8,4) (and C3). Palomar: no new entries. Other arXiv items: nothing relevant.
Last literature check: 2026-12-24

**2026-12-24 ~07:00 Pacific: QED `2e9c7d32` three-copy-ame84 complete (3,664 credits, 19 agents). L1–L4 proved; final verdict accept for scope.** Pandya's AME(15,3) certificate is reproduced and the controls (4,3), (6,4), (8,5) pass. **For AME(8,4) the full unrestricted three-copy lift is exactly feasible** (rational relative-interior point), so the method cannot disprove AME(8,4). The twisted-sector results are partial only. **Lesson:** a contradiction would need four or more copies or symmetric-separability constraints. The proof lane returns to monitoring. Spend about 53,119 of 81,000.

**2026-12-24 ~10:25 Pacific: STOPPED by the user.** The final summary is at the top of PAUSED.md and in REPORT.md (OVERALL STATUS). The session automation is cleared, no runs are active, and the branch is pushed. Total workflow spend is about 53,119 credits.
