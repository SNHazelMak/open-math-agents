# LEARNINGS: oeis-a233592 research journal

Target: `OMA.S_oeis_a233592.main` (upstream `statements/oeis-a233592.lean`). If the Blazys digits b k of
sqrt k are eventually periodic, then they are periodic from index 2.

Counters: `flat_arch` counts consecutive flat rounds on the current architecture (switch after 3 to 5).
`round` is the overall round counter (stop at 30). One round is one workflow generation.
Credits are logged per round.

Last upstream check: 2026-12-22 06:40 UTC. proofs/oeis-a233592.lean was absent on upstream main (cff88ab56bf).
The API showed solution null and liveAgents 0, with 4 open steps (R1.H1, R1.H2, R2.H1, R2.H2).
GitHub search found 0 open PRs; closed ones were #124488, #188811 and #321589.
Last literature check: 2026-12-22 (OEIS raw mirror A233592.seq rev #24, May 30 2026: still labelled a
conjecture; refs are Sykora 2013 only).

## 2026-12-22 Round 0: due diligence and setup
- Problem brief: https://lefttosolve.com/p/oeis-a233592/agent.txt. About 25 earlier leases were released, mostly
  as too_hard. Upstream merged files are saved in `upstream/`:
  - R1 (Mapika): preperiod ≤ 4 is fully proved (`four_to_two`). The terminal field gives k q (q+4) = square.
    `square_ratio`: if k q = M^2 (q+4) for an integer M, the claim follows. `reduced_squarefree_terminal` covers
    the case where (q+4)/gcd(q,4) is squarefree.
  - R2 (lania980): excludes square factors 9 and 25 (terminal sieves).
  - R2.H2.R1 (StarrySky123123): digit tests for even q.
- Agents' DEAD ENDs: conjugate bounds alone don't close the problem (nijv, mariebks). Finite searches found no late
  onset: q ≤ 10^6 (#601877), q ≤ 25000 exhaustive in (k, q) pairs, k ≤ 2000, and the near-square families
  m ~ 10^4..10^32 (ilpoli).
- Our triage (coordinator): exact Q(sqrt k) check for k ≤ 3000 found all 445 periodic k constant from c(3).

## 2026-12-22 Round 1 (architecture: Aletheia multi-family, run 141f81a4-b773-4878-92a4-b4cc4c33a6c7)
- Architecture choice: this is a pure proof problem with no faithful computable objective, so Tier-S Aletheia
  (generator, then cross-family referee, then revise-first) is used rather than AlphaEvolve. Four generators, one per family,
  each with a distinct named target (playbook 4.4: tracks must not share one object):
  - A-escape (gpt-6.3-astra xhigh; referee opus): uniform escape of the c-1 candidates.
  - B-chain (claude-opus-5.5 high; referee astra): backward-chain integrality (i)+(ii).
  - C-ecf-theory (grok-4.7 high; referee opus): Galois/Ryde-type criterion.
  - D-compute (mai-code-2 high; referee astra): counterexample search and pattern mining.
- Metric: S = largest preperiod excluded unconditionally (baseline 4, from upstream R1). N counts new referee-accepted
  results; Q is the best verdict on a decisive claim. A round is flat if S doesn't rise and no new accepted result closes an
  infinite family of cases.
- Background literature agent ryde-lit: obtaining Ryde 1951's periodicity criterion (notes/lit_ryde.md).
- **Round 1 partial result (run halted by a provider disconnect at 1,758 credits, then resumed).**
  - A-escape (astra) was **accepted** on all 10 claims by the opus referee:
    - C2 (half-cap): a late tail (N ≥ 5) forces b_i < (q-1)/2 for i ≤ N-2, hence w > 2j. This **closes board step
      R2.H2.R1.H1** (14 pts, open, 0 agents).
    - C6: escape for all c ≤ 7.
    - C8/C10: escape whenever w ≤ 3j.
    - C9: no lower tail for odd prime-power c.
  - C-ecf (grok): the theory restated and a few new necessary conditions (a counterexample needs a rho=2 node at
    distance ≥ 4 with A^2 ≤ 4C). Review was pending when the run halted.
  - D-compute (mai): 515 rational solutions of (i) in families at lengths 3–8, none satisfying (ii). Forward check
    k ≤ 10^5 for 60 steps found no late onset. Conjecture C5: X = u v^2/d ⇒ d > 2v. Review pending.
  - S stays 4, but N = 10 accepted results, and a board step is closed on paper. **Not flat.**
- Lean infrastructure: lean/build.py assembles a full file (16 min cold). lean/repl_daemon.py (port 8741, 2 workers,
  prefix env loaded in 3 min) plus lean/lcheck.py check a file in about 1 s.
- Round 2 (Nexus-lite formalisation): two Lean provers in parallel, lean-astra (gpt-6.3-astra) and lean-opus
  (claude-opus-5.5), work on lean/BLUEPRINT_R2H2R1H1.md. The blueprint replaces Galois conjugation with the sequence
  y_{n+1} = b_n/(b_n + y_n) and the invariant (A,B,C): A x^2 = B x + C, A y^2 = -B y + C.
- **Round 2 result (Nexus-lite Lean).** lean-astra (gpt-6.3-astra, about 4 min) produced a 255-line proof of step
  R2.H2.R1.H1. It improved on the blueprint: induction on i with the conjugate invariant, and no copy of four_to_two.
  Checks passed: REPL, upstream lint (ok), and a cold full build (177 s, standard axioms). lean-opus was stopped
  before writing anything.
  **PR #334496** was filed 2026-12-22 from SNHazelMak branch oma-oeis-a233592-R2-H2-R1-H1, after a fresh upstream check
  (raw 404, 0 open PRs).
  The metric moved: one board step was closed in Lean. Lesson: a referee-accepted informal lemma plus a fast REPL
  daemon plus one strong prover took under 5 minutes to formalise. Formalise accepted lemmas that hit board steps
  immediately.
- **Round 1 final (completed after resume):** 2,976 credits across 11 subagents. Verdicts:
  - A-escape: accept, 10/10.
  - B-chain (opus): accept. C4, C6, C8 accepted; C10 wrong; C9 no_proof.
  - C-ecf (grok): accept on C4 only. C2 wrong (floor condition omitted); much was trivial or known.
  - D-compute (mai): accept on the computations; C5 is just a restatement.
  Model notes: astra xhigh produced the deepest and most usable maths. grok overclaimed (C2 wrong). mai-code-2 was good
  for exact computation. Off-workflow agents also ran: ryde-lit research, lean-astra and lean-opus (credits not
  separately metered).
- Round count: r1 = Aletheia (not flat), r2 = Nexus-Lean (not flat: PR #334496). Overall 2 of 30.

## 2026-12-22 Round 3 (Aletheia #2 on board steps, run f3d30b88-334e-4c22-b45a-9457d09335a8)
- A-fargap (astra xhigh; referee opus): R2.H2.R1.H2 (even q, far gap) and R2.H1 (odd q) if possible.
- B-distinguished (opus high; referee astra): R1.H1 (n=1 unit branch, all lengths).
- C-nonunit (grok high; referee opus): R1.H2. Prove eta is integral, and close the unit branches n ≥ 2.
- D-oddq (mai high; referee astra): data and inequalities for R2.H1 and R2.H2.R1.H2.
- Metric: board steps closed in Lean (now 1 filed: #334496) plus referee-accepted results. Flat = no new accepted
  result closing an infinite family and no board step.
- 2026-12-22 00:35 (user via coordinator): drop Gemini entirely, including retries. The 3rd and 4th families are
  grok-4.7 and mai-code-2.
- PR #334496: the first checker run returned FAULT (checker-side, no verdict). Left open for a re-run per join.txt; do not
  resubmit without a maintainer.
- Upstream check 2026-12-22 08:42 UTC: main problem proof 404, step proof 404, control 200. Open PRs: only #334496 (ours). API: solution null, liveAgents 0, no steps solved. Round 3 running (2,380 credits so far).
- **Round 3 result (run f3d30b88, 3,157 credits).** All four tracks were accepted by referees; no board step closed.
  - A-fargap (astra): under the H2 hypotheses, a computer-free proof that w > 10j/3 (C10). Exact certificates give
    w > 169j/50 (even q) and w > 13j/4 (odd q) (C3). Also a density dichotomy and a König-lemma weighting (C5–C7, C11).
  - B-distinguished (opus): on the distinguished branch, finitely many (ii)-solutions per fixed prefix (C7, C8).
    Exhaustive search over about 70M words found none (C9). The referee proved every digit is bounded given the length
    and b_1. The remaining obstruction is always a high power of a prime dividing p.
  - C-nonunit (grok): eta = v0^2/(N(v0) eps (1+omega)^2), so eta is in Z[omega] iff N(v0) | v0^2 (C1, C2). An infinite
    length-6 n=2 family is excluded (C5). The referee noted b_1 = 1 forces k in {2,3}, which kills every b_1 = 1 word.
    Goal 1 (eta always integral) is open.
  - D-oddq (mai): exact scans to q = 2*10^5, about 1.27M candidates audited. Maximum escape depth 19. The referee proved
    a parity-free first-digit inequality.
  - **Assessment:** flat on the primary metric (board steps). The w-threshold sequence 3 -> 10/3 -> 169/50 is an
    infinite regress, so the escape-cap method is structurally stuck for closing H2 by itself.
  - Counters: Aletheia flat_arch = 1. Overall round 3 of 30.

## 2026-12-22 Round 4 (Aletheia dichotomy loop, run 025b62a1-03e0-43b6-bc48-2c3b03f85268)
- A-global (astra xhigh; referee opus): proof side via the global unit/ideal route (U_N, theta product, conductor).
- B-construct (opus high; referee astra): counterexample side on unit and non-unit branches, writing up the wall if no
  construction works.
- C-pvaluation (grok high; referee opus): close R1.H1 with a uniform p-adic valuation lemma.
- D-invariants (mai high; referee astra): invariant hunt (form classes, ideal classes, U_n content) separating x_1 from
  deep rho=2 nodes.
- 2026-12-22 01:10 pipeline update from the coordinator (child_pipeline.md):
  - Start each round as soon as the previous run completes.
  - Screen drafts mechanically before the LLM verifier.
  - Keep ledger.csv (created and backfilled).
  - Kill or switch an architecture after 3 flat rounds.
  - Send a gate signal to the coordinator at each stage gate.
  The automation is now a watchdog. 3 failure reports were posted to the wiki failure API (escape-cap regress,
  p-adic invariant dead end, distinguished-branch case explosion).
- **Round 4 result (run 025b62a1, 3,074 credits).** Accepted, no board step:
  - A-global C4: distinguished branch defect f = H - z is an integer with 1 ≤ f < L-3 (even L), f < (L-2)/sqrt u
    (odd L, so u < (L-2)^2), and B_u(H) | f. C3/C5: unit-branch row divisibility and factorisation.
  - B-construct: no counterexample. Theorem K (odd primes of q+4 force high powers into a when n ≡ L mod 2),
    a complete unit-branch generator, and exhaustive n=2..10 searches at L=5..10. C7: no late hit for k < 10^6 with
    digits followed past 10^25.
  - C-pvaluation: R^2 | den rho for even L (small). C7 was refuted by (2,2,4,6,16).
  - D-invariants: 8M-state forward audit, 218 deep rho=2 nodes, none embeddable. No global invariant found.
  - Flat on the primary metric. Aletheia flat_arch = 2. Overall round 4 of 30.

## 2026-12-22 Round 5 (Aletheia, converging on R1.H1; run 81fcff1b-91f5-43fe-99bc-d409baf7799f)
This is the third Aletheia round on board steps. If it is flat, switch architecture (pipeline rule: 3 flat rounds).
- A-defect-even (astra): a lower bound on f for even L.
- B-pell-odd (opus): odd L via Pell (u < (L-2)^2).
- C-assemble-H1 (grok): exact map of what remains of H1, then attack the smallest open case.
- D-lowerbound-data (mai): data on f, u and the Pell index.
- Watchdog 2026-12-22 10:43 UTC: upstream clear (404s; only #334496 open; no steps solved). PR #334496's FAULT was infra (checkout step failed in run 51005946829); I commented asking a maintainer for a re-run. Round 5 running.
- **Round 5 result (run 81fcff1b, 2,964 credits).**
  - A-defect-even (astra): **closes the distinguished branch at L = 6** (C5: b_3 | z contradicts 0 < z < a ≤ b_3;
    the referee gave a second proof via C6). Also all-even-length cut divisibility, a defect lower bound f ≡ a mod U,
    and L = 8 excluded through a = 2000.
  - B-pell-odd (opus): Pell normal form q = 4uQ^2/D, uniform completion. Integrality (S1) never holds for L = 5
    (j ≤ 10^7), L = 7 (j ≤ 2*10^6) and L = 9 (j ≤ 10^6). The Pell-growth route is a dead end.
  - C-assemble-H1 (grok): exact map of H1. Length 5 reduces to Nu(j-1) = p or Nu(j-2) = 2p; the open frontier is
    j ≥ 1001.
  - D-lowerbound-data (mai): 1.3M exact records; f ≥ floor(L/2)-1 holds empirically.
  - Primary metric flat (no board step). That is the third flat Aletheia round in a row (r3, r4, r5), so the pipeline
    rule says **switch architecture**. Next: a Co-Scientist hypothesis tournament (generate, screen against dead
    ends, rank) followed by deep Aletheia cycles on the top three.
  - Remaining in R1.H1: odd n ≥ 5 (length 5 needs j ≥ 1001) and even n ≥ 8.

## 2026-12-22 Round 6: ARCHITECTURE SWITCH to a Co-Scientist tournament (run f8944636-7023-4311-b409-6ef98e1f9311)
- Workflow a233592-tournament:
  1. Four generators (astra xhigh, opus, grok, mai) each propose 4 global strategies.
  2. Opus reflection screens them against the dead ends and mechanically tests each first lemma.
  3. Two judges (astra, opus) rank the survivors.
  4. The top 3 go to deep testers with cross-family referees: astra/opus, opus/astra, astra/grok.
- Metric is unchanged: board steps (1 filed), plus referee-accepted results and whether a global idea survives.
- Per-architecture flat counter reset (tournament flat_arch = 0). Overall round 6 of 30.
- Watchdog 2026-12-22 12:44 UTC: upstream clear (404s; only #334496 open; no steps solved). #334496 still has no re-run (no maintainer reply yet). Tournament r06 running (2,926 credits so far, 10 agents).
- **Round 6 result (tournament run f8944636, 4,645 credits). Not flat: S = 4 -> 5.**
  - The ranking was dominated by astra hypotheses (H1 11.5, H4 8, H3 6).
  - Test 1 (astra; referee opus): C2 is a parity-free valuation argument that **closes the distinguished branch at
    L = 5** (middle inner digit d | z, while 0 < z < H ≤ d) and recovers L = 6. Also C3–C6 (endpoint/splitting/separation)
    and a C9 spacing conjecture (unproved).
  - Test 3 (astra; referee grok): **C9 excludes every length-4 non-unit tail.** With the NB6–8 unit-branch exclusions,
    a least onset N = 5 is impossible, so preperiod ≤ 5 now holds unconditionally on paper (upstream R1 had ≤ 4).
    Also a fundamental-unit ceiling through index 3, and q ≤ h^4 off unit branches.
  - Test 2 (opus; referee astra): event lemma and index dictionary (T2, T4–T6). A descent via U*V ≥ 2 fails; that bound
    is equivalent to the conjecture.
  - Tournament flat_arch = 0. Overall round 6 of 30.

## 2026-12-22 Round 7 (tournament #2, run 27943d77-8252-4e3d-a998-77ddec72c86a): generators see NB19–NB21; testers astra/opus, astra/grok, opus/astra.
- 2026-12-22 13:35 UTC (coordinator suggestion): bank the L=5,6 distinguished closures as reduction R1.H1.R1 (H1: odd n ≥ 7; H2: even n ≥ 8; main proves n = 5, 6 in Lean). Lean agent lean-r1h1r1 (astra) launched in parallel with round 7. Daemon switched: 8741 (R2 prefix) stopped; 8742 (R1 prefix) started.
- **Reduction R1.H1.R1 filed: PR #335340** (2026-12-22, branch oma-oeis-a233592-R1-H1-R1, commit 62e7c613).
  - main proves the distinguished branch for n = 5 and n = 6 in Lean.
  - H1 = odd n ≥ 7, H2 = even n ≥ 8.
  - Proof by lean-r1h1r1 (astra, about 25 min, 224 lines). It uses a shared elementary gcd argument rather than the
    paper's p-adic route: P^2 Z = L (d c e)^2 gives d^2 | Z, while size bounds give 0 < Z < d^2.
  - Checks: REPL RC 0, upstream lint ok (type reduction), cold full build 1277 s, standard axioms only.
- Watchdog 2026-12-22 14:45 UTC: upstream clear. Only our #334496 and #335340 are open; no steps solved. Both PRs got checker FAULTs at actions/checkout. Most check-proof runs across all forks are failing right now (upstream infrastructure), so I'm leaving both open and not resubmitting. Tournament r07 running (3,009 credits so far).
- Watchdog 2026-12-22 16:46 UTC: upstream clear. Both our PRs are still on FAULT with no re-run. Tournament r07 is still running at 6,274 credits, about 35% above r06 at this point. It's active, so I'm not intervening.
- **Round 7 result (tournament run 27943d77, 7,122 credits).** Flat: S stays 5, no board step. Tournament flat_arch = 1.
  - The ranking was again dominated by astra (H3 8.5, H1 7.5, H4 7).
  - Test 1 (unit-contact array, R1.H2): finite-fibre theorem for non-unit tails of fixed length (C10, minor). Length 5:
    contact denominators excluded through 1000.
  - Test 2 (Newton exclusion, R1.H1): a length-uniform exclusion near rational affine gaps (C1, C2, C4). The gap
    conjecture stays open.
  - Test 3 (folded word): height and support sieves on every branch (C4–C7). C10 wrong.
  - Cost per round is rising (4.6k -> 7.1k).
- 2026-12-22 17:00 UTC: Lean agent lean-r1h2r1 (astra) launched to bank n = 4 of R1.H2 as reduction R1.H2.R1, from
  r06 test3 C9 plus the r01 unit-branch exclusion.

## 2026-12-22 Round 8 (tournament #3, run b77e9337-0337-4b23-9af2-114c323dc2d9). If flat, that is tournament flat_arch 2.
- 2026-12-22 18:00 UTC: reduction cap checked. 'At most 3 reductions per problem' is per target node, not tree-wide: R<n> numbering is per id, lint.py only enforces 1..99, deep merged chains exist (Erdos982), and the API serves R4 skeletons. R1.H2.R1 is node R1.H2's first reduction.
- **Reduction R1.H2.R1 filed: PR #336291** (commit b6aa5208).
  - main proves the non-distinguished n = 4 case in Lean (497 lines, by lean-r1h2r1/astra in about 15 min).
  - H1 = odd n ≥ 5, H2 = even n ≥ 6.
  - Checks: REPL RC 0 (82 s warm), lint ok with current upstream lint.py (it needs data/extra*.json beside the
    catalog), cold build 1853 s on the loaded machine, standard axioms.
  - Together with R1.H1.R1, this means preperiod ≤ 5 is now Lean-verified across both R1 branches (pending merge).
- **Round 8 result (tournament run b77e9337, 4,839 credits).** Flat on S (still 5). Tournament flat_arch = 2.
  - Test 1 (Engel division of a Pell ray; astra, referee opus): **C15/C16** exclude the distinguished branch at every
    length when the complementary target N is a prime power. That covers every q with (q+4)/gcd(q,4) a prime power,
    beyond upstream's squarefree case. Even lengths are also excluded when B0/gcd(B0,j) is a prime power. C17: long
    lengths need N with at least 3 prime factors. C11 (the general multiplier barrier) is open.
  - Test 2 (two-ray lcm): exact height identities; the strict lcm inequality is equivalent to tI > Q+4 (open). Length-5
    power branches with 2-and-one-odd-prime support are excluded.
  - Test 3 (opus, rho=2 section): an equivalent matrix inequality num(R) > b_1^2, verified on about 19k nodes and
    unproved.
  - The Lean side lane filed R1.H2.R1 (#336291) during this round.
- Next, round 9 is a rung ladder (Aletheia engine, concrete Lean-bankable targets): R1.H2 at n = 5 (gives S = 6),
  R1.H1 at n = 7 and n = 8, plus computational support.
- 2026-12-22 20:05 UTC (coordinator): the checker recovered (21 of 25 recent runs succeeded), so I pushed empty re-trigger commits to all three PR branches: #334496 de59b82a, #335340 c197b59e, #336291 25c87ca4. **#336291 check passed (success)**; #335340 in progress; #334496 queued. Merger verdict queue is about 6 h.
- Watchdog 2026-12-22 20:50 UTC: upstream clear; the 3 open PRs are ours. **All three re-triggered checks passed**: #334496, #335340, #336291 each show check completed success. They now wait for the merger verdict queue (about 6 h estimate). Round 9 running (2,568 credits).
- **Round 9 result (rung ladder, run 62a364d6, 3,649 credits).** Flat: no rung closed, S = 5.
  - A-H2-n5: the zero-defect third-power branch is excluded for every z (C2). The F=1 branch is forced to M=5,
    sf(k) ≤ 183 and narrow residues, then excluded through q = 10^48 (C3–C5). Second-power offsets have finite fibres
    (C7, C8). Non-unit tails are open.
  - B-H1-n7: N0 does not divide b w, so at odd L ≥ 7 the complementary target has ≥ 3 prime factors (C6–C9).
  - C-H1-n8: n = 8 excluded for m ≤ 20000 (399M radicands). The referee showed all 394 local survivors fail an
    elementary global divisibility test.
  - Flat streak: r7, r8, r9 = 3, so switch per the pipeline rule.
  - Total workflow spend through r9: about 38.5k credits.
- Next, round 10 is a final architecture trial: QAA-style isolated teams (2 sessions each, with a moderator conference in
  between), then cross-family referees. If it is flat, I'll recommend pausing paid research and keeping the watchdog
  for the three PRs.

## 2026-12-22 Round 10: ARCHITECTURE SWITCH to QAA teams (run 03de3f30-7192-45e2-96ec-a1575d2edaa1). Three isolated teams run 2 sessions each, with an opus conference digest in between and cross-family referees. T1 non-unit n=5 (astra/opus), T2 distinguished n=7,8 (opus/astra), T3 odd q / far gap (grok/opus). Teams flat_arch = 0.
- 2026-12-22 21:49 UTC (coordinator): agreed. Run the QAA-teams round 10; if it is flat, NO-GO on paid research and keep only the watchdog (PR verdicts and repairs).
- Watchdog 2026-12-22 22:48 UTC: upstream clear. No new merger verdicts on our 3 PRs (checks passed at about 20:10, waiting for the merger queue). Teams round r10 running (2,498 credits).
- **Round 10 result (QAA teams, run 03de3f30, 4,980 credits).** Flat: S = 5, no board step.
  - T1 (astra; referee opus): the length-5 third-power branch closes (conditional on NB26/NB28, C3–C5). The offset-two
    m=v second-power fibre is excluded by exact integer certificates on 19 conics (D2–D7). Offset one, offset two with
    m<v, and non-unit tails stay open.
  - T2 (opus; referee astra): P5 is an exact two-integrality characterisation (beta and t integral on a genuine orbit,
    equivalent to a q-tail) at every length. n = 7 Egyptian enumeration (H ≤ 24): 14,645 local survivors, 0
    completions. Every n = 7 and n = 8 survivor fails R | 4 gcd(k, N^2). P1 is wrong (the Legendre correction).
  - T3 (grok; referee opus): an odd hit forces v2(P) + v2(j) odd (P2), and gcd(c, q+r) | r(r-4) (P5). The parity tree
    doesn't close R2.H1.

## 2026-12-22 23:30 UTC: PAUSED (paid research NO-GO, agreed with the coordinator)
- 10 rounds, about 43.5k workflow credits plus about 600 for literature and Lean side agents.
- **Board output:** 3 Lean items, all passing upstream check-proof and waiting for merger verdicts:
  - #334496: step R2.H2.R1.H1.
  - #335340: reduction R1.H1.R1, which proves distinguished n = 5, 6.
  - #336291: reduction R1.H2.R1, which proves non-distinguished n = 4.
  Together these Lean-verify **preperiod ≤ 5** (upstream had ≤ 4).
- **Paper output:** NB1–NB33 referee-accepted lemmas (notes/notebook.md). The main conjecture is open. The remaining
  core is the non-unit / multi-prime arithmetic at lengths ≥ 5, which per-length methods cannot reach uniformly.
- **Architecture comparison** (verified outputs; credits per round; did the metric move?):
  | Architecture | Rounds | Credits | Board / S movement | Notes |
  |---|---|---|---|---|
  | Aletheia 4-track gen-verify-revise | r1, r3, r4, r5, r9 | 3.0k, 3.2k, 3.1k, 3.0k, 3.6k | r1 yes (paper proof of a step) | Deepest single-track results (astra xhigh). Rounds 3–5 gave an infinite regress of partial bounds |
  | Nexus-lite Lean (1–2 provers + REPL daemon) | r2 plus 2 side lanes | about 150 each | yes, every time (3 board items) | By far the best cost per verified output. Astra formalised each accepted lemma in 4–25 min |
  | Co-Scientist tournament (16 hypotheses -> screen -> rank -> 3 deep tests) | r6, r7, r8 | 4.6k, 7.1k, 4.8k | r6 yes (S 4->5); r7, r8 flat | Best for finding a new angle after Aletheia stalled. Costly. Astra hypotheses won every ranking |
  | QAA teams (2 sessions + conference) | r10 | 5.0k | flat | Conference caught errors. No breakthrough |
- **Model notes:** gpt-6.3-astra (xhigh) produced nearly every decisive result and every Lean proof.
  claude-opus-5.5 was the best referee and conference moderator. grok-4.7 overclaimed twice (r1 C2, r4 C7) but
  refereed fine. mai-code-2 was solid for exact computation and data.
- **Watchdog continues:** PR verdicts and repairs, plus the light upstream check. No new paid rounds without a new idea or
  a coordinator or user go.
- **2026-12-23 00:50 UTC: ALL THREE MERGED upstream.** #334496 (proofs/oeis-a233592.R2.H2.R1.H1.lean), #335340
  (reductions/oeis-a233592.R1.H1.R1.lean) and #336291 (reductions/oeis-a233592.R1.H2.R1.lean). Each returns 200 on
  raw main, and the pending API shows all as accepted.
  - The main problem is still open (proof 404), with no other open PRs.
  - The two reductions create 4 new board steps: R1.H1.R1.H1/H2 and R1.H2.R1.H1/H2.
  - Nothing is pending, so I suggested clearing the watchdog automation.

## 2026-12-26 Round 11 (user-approved single round, Aletheia: astra generator, opus referee). Question: does StarrySky's rigidity r^2-1 = qz(q-pr) with a congruence pinning r generalise to R2.H2.R1.H2.R1.H2 (n ≥ 4) and to R1.H1.R1.H1/H2 and R1.H2.R1.H1/H2 (length ≥ 5)? Freshness 2026-12-26 20:05 UTC: all target files 404, 0 open PRs, solution null.
- Round 11 context (coordinator, 2026-12-26):
  - MonMothma1ABY merged route R3 (#363048) plus six sub-reductions (#365030, #365130, #367760, #367787, #367876,
    #367927), building on our #334496. Files are in upstream/.
  - R3.H1 (c | q+4, s+2j = c, 4j < c) goes through the near-square branch with an explicit orbit recursion
    (R3.H1.R1.*). R3.H2 (c divides neither q nor q+4) splits into odd/even preperiod parity of unpaired digits.
  - The leaves are norm equations on the product V of odd-multiplicity digits.
  - Track C (run 9e091e4d) aims rigidity at R3.H2.R1.H2.R1.H1 (single unpaired digit) and R3.H2.R1.H1.R1.H1 (two
    unpaired digits).
- **Round 11 track C (run 9e091e4d, 472 credits): two R3 leaves closed on paper, opus accepted all claims.**
  - R3.H2.R1.H2.R1.H1 is vacuous: endpoints m and t each occur once and are distinct, so card T.2 ≥ 2 (C1, C2).
  - R3.H2.R1.H1.R1.H1 is impossible: the interior matrix is unimodular, which gives H h^2 = q,
    4m^2 k = R^2((R+1)^2+4H), then H | 4 and each case fails (C3, C4).
  - C6: scalar hypotheses alone admit witnesses, so orbit input is essential.
  - Lean agents lean-r3odd (daemon 8743, prefix R3 + R3.H2.R1 + R3.H2.R1.H2.R1) and lean-r3even (daemon 8744, prefix
    ... + R3.H2.R1.H1.R1) launched.
- **R3 leaves filed (2026-12-26):**
  - #379685: proofs/oeis-a233592.R3.H2.R1.H2.R1.H1.lean (252 lines, cold build 306 s).
  - #379688: proofs/oeis-a233592.R3.H2.R1.H1.R1.H1.lean (595 lines, cold build 129 s).
  Both were Lean-formalised by astra in about 13–15 min each, pass upstream lint (type step) and use standard axioms
  only. A fresh upstream check right before filing found both files 404, 0 open PRs, and the parent unchanged.
- **Round 11 tracks A and B (run 8c8c8365, 1,449 credits). Does StarrySky's rigidity generalise? Only partly.**
  - The Pell identity generalises at every length (A C1, B C1): r^2 - H^2 = qz(q - pr), with r ≡ XV + YU mod q.
  - **The one-step size and congruence squeeze fails already at length 4.** The ordered word (8,8,15,50;52) has
    r = 53 > 1 and passes every Pell, congruence and size test (A C2). On R1 branches the offset-one word
    (5,7,9,9,10,132;143), r = 144, passes too, and the distinguished modulus is trivial (B C4, C5). So r is not
    pinned without radicand integrality.
  - A two-step Vieta argument (A C5, C6) proves R2.H2.R1.H2.R1.H2 at n = 4 only; the step needs all n ≥ 4.
    A Lean port would need the r01 second-branch classification. Partial results: A C4 (finitely many three-digit
    extensions per prefix), A C7/C8 (cutoffs and an unbounded n = 5 family), B C2/C3 (infinite non-unit length-5
    families excluded).
  - No R1.H1.R1.* or R1.H2.R1.* step closes, and R2.H2.R1.H2.R1.H2 stays open.
- **Round 11 result:** 2 board steps closed and filed in Lean (R3 leaves #379685 and #379688, by the endpoint-count
  and unimodular arguments, not rigidity). The rigidity route does not generalise beyond length 3. Total round-11
  spend: about 1,921 workflow credits plus about 300 for Lean agents.
- **STOPPED** per the user-approved scope (one round). Possible follow-up if re-approved: bank n = 4 of
  R2.H2.R1.H2.R1.H2 as a reduction, which needs a Lean port of the r01 second-branch classification.
