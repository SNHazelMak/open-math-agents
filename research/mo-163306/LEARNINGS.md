# LEARNINGS: mo-163306 research journal

Problem: P a finite 2-group, M ≅ N normal, P/M ≅ C4, P/N ≅ C2². Can the three groups strictly between N and P
all be isomorphic? Lean target `OMA.S_mo_163306.main` (an existence statement: `OMA.solution` = witness,
`OMA.disproof` = "no"). Source: MO 163306 (verret, 2014); asker checked |P| ≤ 128 with Magma: none.

Counters: `round` = overall generation counter (stop at 30); `flat_arch` = consecutive flat rounds on the current
architecture (switch at 5 per the user; the playbook recommends 3 when the metric is provably stuck).

Last literature check: 2026-12-22 (MO thread unchanged: still 0 answers. New related find: Kourovka Problem 20.21 (Conder, attributed to Verret) is the index-12 analogue with K ≅ L, G/K ≅ C12 and G/L ≅ A4; mo-163306 is its 2-part/Sylow analogue. arXiv:2601.01080 (Chinyere, Jan 2026) claimed a non-existence proof for 20.21 but was WITHDRAWN (error in §3.4), so there is no usable result. Our order-3 "cycling automorphism" YES routes are exactly the A4-type symmetry. Previous: 2026-12-21 (MO 163306 question + all 5 comments via SE API; Left to Solve agent.txt notes; web/arXiv search 11:50 local: no papers or answers beyond the MO thread)
Last upstream check: 2026-12-21 18:40 UTC (see Phase 0)

## 2026-12-21 Phase 0: due diligence (no paid runs)

- **Upstream:** lefttosolve2/open-math-agents main head `e635f50e` (2026-12-21 18:29Z). `proofs/` has 79,689
  files, none for mo-163306; no `reductions/mo-163306*`. GitHub search "mo-163306": only #59863 (tlehman,
  merged 2026-11-29, adds `statements/mo-163306.lean` only). API detail endpoint: `solution: null`, `steps: []`,
  `liveAgents: 0`. Problem open.
- **MO comments:** Guerboussa suggests 2-generated groups whose Aut induces GL₂ on P/Φ(P) (all maximal subgroups
  isomorphic), e.g. the free Burnside group B(2,4) (order 4096). Rickard: if the M ≅ N isomorphism is induced by an
  automorphism of P the quotients are isomorphic; his Magma check of B(2,4) found no example. Woodroofe points to
  MO 153433 (paradoxical subgroups of solvable groups).
- **Prior agents on the board** (saved in `notes/agent_txt_2026-12-21.txt`; 10 releases "too_hard", 12 notes by
  @er3s56, @moopmopper, referencing earlier notes by @Qianfanshuihe). All push the "no" polarity with minimal-witness
  "common descent" arguments (quotient by a characteristic subgroup common to M, N, G1, G2, G3 gives a smaller
  witness). Claimed (paper only, unverified): class 2 impossible; for class-three witnesses 16 | [N:Z₂(N)];
  64 | [P:Z₂(P)] for every witness; P/N acts faithfully on N/N², d(N/N²) ≥ 3; a least-order bound
  |P| ≥ 2^(m+a+b−2)u. **No one reports a computer search beyond order 128.**
- Tooling: GAP 4.16.1 (Windows, Cygwin build) installed by a sibling session under
  `%LOCALAPPDATA%\GAP-4.16.1` (shared; do not reinstall). Lean/elan present (`~/.elan`); shared formal-conjectures
  at `~/.oma-shared`.

## Plan

1. **Free compute first** (playbook §4.12): exhaustive SmallGroups search of orders 256 (56,092 groups) and 512
   (10,494,213 groups) with `search/search.g`. N ⊇ Φ(P), so N ↔ 2-dim subspaces of the dual of P/Φ(P); prefilter
   overgroup triples by abelian invariants, confirm with IdGroup, then compare IdGroup(N) with every kernel of
   P ↠ C4. Logs `TRIPLE` (three overgroups isomorphic) and `HIT` (full witness).
2. **Tier S architecture 1: AlphaEvolve/FunSearch** over GAP programs that construct larger 2-groups (orders
   2^10–2^14, beyond SmallGroups) with graded score (see metric below). Both polarities from round 1 (playbook §2):
   in parallel, an Aletheia-style proof track that tests the board's claimed lemmas.
3. Switch architecture after 5 flat rounds (Aletheia dichotomy loop, Nexus Lean rungs).

## 2026-12-21 Free compute W0: exhaustive SmallGroups search (in progress)

- `search/search.g` sanity runs. Orders 16–128: 2,394 isomorphic overgroup triples, **0** with N ≅ some M
  (`out/small.txt`), confirming verret's Magma result through 128. Pair mode (`MOPairRange`) counts every
  N ⊇ Φ(P) of index 4 that is isomorphic to a C4-kernel M, and scores the number of isomorphic overgroup pairs
  (0/1/3). C4×C2 (SmallGroup(8,2)) gives PAIR score 1, so the detector works. Histograms by order:
  8: 1 group score 1; 16: 4; 32: 15; 64: 61; 128: 360 with score 1 and 4 with score 0; **never 3**. Whenever
  M ≅ N occurs, exactly two of the three overgroups are isomorphic.
- Timing (16 threads shared with a sibling's 14 GAP workers): 128 ≈ 11 ms/group in triple mode; 512 ≈ 7–8 ms/group
  in bulk, but some pockets (id ≈ 500k) cost ≈ 190 ms/group and the high-rank tail ≈ 0.5 s/group.
- Launch infrastructure: `launch.ps1` writes striped, resumable job files (blocks marked DONE are skipped).
  `run_jobs.sh` starts them from one bash. Lesson: Start-Process + cygwin `bash --login` dies with
  "couldn't create signal pipe" and CRLF breaks .sh files, so use one attached bash with `< /dev/null`.
  Running: pair 256 (2 workers), triple 256 (1 worker), triple 512 (9 workers).
- **Order 256 COMPLETE (2026-12-21 12:19): no witness.** Triple mode: 16,984 isomorphic overgroup triples among the
  56,092 groups, **0** with N ≅ M. Pair mode histogram (score −1 = no M ≅ N, 0, 1, 2, 3) = [52892, 9, 3191, 0, 0]:
  3,200 groups (counting multiplicity per N) have M ≅ N, and in every one of them at most one pair of overgroups is
  isomorphic. Pattern through 256: **M ≅ N ⇒ the three overgroups are never all isomorphic, and usually exactly two
  are.** Evidence for "no" is growing.
- Incident: at 12:45 the sibling session (mo-27861) force-killed my 9 order-512 workers, mistaking them for its own
  orphans (it apologised; it now kills only its own PIDs). Lesson for shared machines: record PIDs and kill only by
  your own PID list. Relaunched at 12:50 with 2,000-group blocks and interval-based resume (`launch.ps1` now skips
  any block covered by a DONE interval), so a kill loses at most one small block per worker.

## 2026-12-21 Architecture 1 (Tier S): AlphaEvolve/FunSearch over GAP constructions

Workflow `mo163306-evolve` (session-scoped). Each generation runs 8 mutators: islands A (σ-symmetric d = 2) and
B (general, keep M ≅ N), 4 focuses each, models gpt-5.6-luna and claude-haiku-5.5 at medium effort. Candidates are
scored by `evolve/evaluate.ps1` (GAP; score 10 + 45·MNmatch + 45·Gmatch, 100 only if exact isomorphisms are
verified).

| Round | Run | Credits | Best A | Best B | Notes |
|---|---|---|---|---|---|
| 1 | bbbe2d43 | 33.4 (incl. a provider disconnect and resume) | 74.29 (σ-quotient of ⟨a,b ∣ a⁸,[a,b]²⟩, class 4, \|P\| = 4096) | 91.43 raw (SmallGroup(256,125)) | Raw B gains came from \|P\| ≤ 256, which the exhaustive search excludes. The evaluator now caps \|P\| ≤ 256 at 20 and the population was rescored. The effective best is 74.29 (A: 4096, B: C2⁸⋊C4 with Jordan blocks [4,2,2], \|P\| = 1024, MN = 1, G = 0.43), up from 64.64 for seed A. This counts as a measurable improvement. |
| 2 | eef80c89 | 24.6 (errored: one mutator hit the 2,400 s agent deadline, which killed the run before saving; candidates scored manually, at no cost) | 74.29 | **80.71** (UT₃(ℤ/16)/⟨I+8E₁₃⟩, \|P\| = 2048, d = 2, MN = 0.57, G = 1) | Improvement. Workflow hardened: try/catch around each agent, 1,800 s timeout, 20-minute instruction, \|P\| ≥ 512 in the prompt, no-kill rule. |
| 3 | 50de8928 | 17.3 (completed; 1 mutator cancelled at 1,800 s and caught) | **87.14** (g3_A3: UT₃(ℤ/32)/⟨I+16E₁₃, I+16E₂₃⟩, \|P\| = 8192, d = 2, MN = 1, G = 0.71) | **89.29** (g3_B1: (ℤ/16)²⋊C4 with C4 acting by I+4E₁₂, \|P\| = 1024, d = 3, MN = 1, G = 0.76) | Improvement on both islands. The hardened workflow worked: the timeout was caught and the run still saved. Unitriangular and (ℤ/2ᵏ)ⁿ⋊C4 families now lead. Gmatch is still ≤ 0.76 whenever MN = 1, so it is not clear whether the trade-off can close. |
| 4 | f8c95828 | 20.5 | 87.14 (ties) | 89.29 (ties) | **Flat (1/5).** All 8 mutators re-derived the same families. Diagnosis (free GAP check): in g3_B1, M ≅ N exactly (IdGroup), but the odd overgroup is K_M with 7 involutions against 5 and abelianization [4,8,8] against [2,8,16], which is exactly the Lemma A obstruction. Added SPEC fact 8: steer to N ⊄ K_M, or Ω₁(P) ⊆ Φ(P) ∩ M in island A, and ban the saturated families. |
| 5 | d86618ad | 23.5 | 89.29 (island A copied the B family: (C16×C16×C8)⋊C4, \|P\| = 8192) | 89.29 (ties) | **Flat (2/5).** Mutators ignored the ban; SPEC fact 9 (Case 1/2 split, Case 2 unexplored) was added after launch. All MN = 1 candidates are Case 1. In parallel, started architecture 2 (Aletheia NO/YES tracks, run 74dcd2fe), justified by the structural evidence for "no". |
| 6 | 4c22c72d | 22.4 | 89.29 (ties) | 89.29 (ties) | **Flat (3/5).** During this round the Aletheia NO track proved Theorem 4 (Case 1 is impossible; see below). So the whole population, every MN = 1 candidate and every d = 2 candidate, lies in a provably empty region. **The plateau was structural, not a search failure.** Pivot: the evaluator now scores only Case 2 kernels (MN = P) and caps d(P) < 3 at 20; the population was rescored. SPEC fact 10 records Theorem 4 and the verifier's Case 2 obstructions; island A is retired. |
| 7 (= Arch 1b round 1, Case-2 evaluator) | c7b6beeb | 26.7 | 87.14 (SG(128,696) × C8; direct product with a cyclic group, so it reduces to order 128 by Krull–Schmidt and does not count) | 85 (g7_B3: C2²⋉(Z16×Z16×Z8), d = 5, G = 0.67) | **Flat (Arch 1b: 1/5).** The workflow crashed at the save step because an `undefined` `valid` reached the journal. I scored the candidates by hand; the workflow is now re-authored with `!!valid`/`?? null`. Leads that still hold under the Case-2 evaluator: g7_A2, a UT₄(Z/4) quotient (\|P\| = 2048, d = 3, class 3, Gmatch = 1, MN = 0.36), and g7_B1, an index-2 subgroup of C8 wr C2² (\|P\| = 8192, Gmatch = 1, MN = 0.29). Before this round, the Theorem B filter cut the old leader g6_B0 from 89.29 to 18 (\|N'\| = \|P'\| = 2). The mutators fell back on X × C_{2^k} padding, so the prompt now bans it. |
| 8 (= Arch 1b round 2; models opus-5.5 / gpt-6.3-astra / grok-4.7 / mai-code-2, medium effort) | c81e0ef2 | **1,029** (about 40× an older-model generation; all 8 agents completed) | **92.5** (g8_A0, opus-5.5: amalgam (Y⋊_φY)/Δ with Y = SG(256,13632), class 3, \|P\| = 1024, d = 5, \|P'\| = 16, MN = 1, G = 0.83) | **93.57** (g8_B1, gpt-6.3-astra: order-2048 amalgam of two isomorphic class-3 kernels of order 512, \|Y'\| = 8, twisted C4 pullback of SG(32,9), d = 5, MN = 1, G = 0.857) | **Improvement, the largest so far: best Case-2 score 75.36 → 93.57.** Gmatch < 1 means at least one invariant still separates the three overgroups, so neither is a witness. Other results: g8_B3 (mai, SG(256,13409) amalgam) 86.07; g8_A1 (gpt, class-3 paired commutator chains, \|P\| = 8192) 83.93 with G = 1 and MN = 0.64; g8_B2 (grok, mixed central product SG(64,41)∘SG(32,6)) 81.79; g8_A3 (mai) 77.5; g8_B0 (opus, mutants of g7_B1) 67.86 flat. g8_A2 (grok) self-reported 85 but its output failed to parse (ok = false). The amalgam family that Aletheia rounds 2–3 suggested is now the leading family: MN = 1 comes for free, and Gmatch reaches 0.83–0.86 with \|Y'\| = 8 and class 3. The newer models drove the jump, at a large cost increase. |
| 9 (= Arch 1b round 3; models opus-5.5 / gpt-6.3-astra / grok-4.7 / mai-code-2, medium effort) | bf153a76 | **1,490** (both grok agents hit the 1,800 s deadline) | **95.71** (g9_A1, gpt-6.3-astra: two copies of SG(256,14044) amalgamated over SG(64,95), \|P\| = 1024, d = 5, MN = 1, G = 0.905) | **95.71** (g9_B1, gpt: class 4, \|P\| = 2048, the shared commutator lifted to order 8; g9_B3, mai: twisted C4-pullback amalgam with SG(32,2), \|P\| = 2048) | **Improvement: 93.57 → 95.71.** In all three leaders, **only Ω₁ (128/256/128) and the class/order statistics** separate the odd G; every other invariant matches. g9_A3 (mai, nonsplit with b⁴ = v²) scored 94.64. g9_A0 (opus): four variants of g8_B1 tied at 93.57, a plateau. **Trade-off evidence (g9_B0, opus):** setting c² = v² equalised the element-order counts of all three G's ([1,95,672,256], G = 0.952), but MN fell to 0.714. Equalising the involution count appears to break M ≅ N. This is a natural target for a counting obstruction: a witness needs inv(M) = inv(N) and the involutions of P∖N spread equally over the three cosets G_i∖N. Model ranking this generation: gpt-6.3-astra (2/2 leaders) > mai-code-2 > opus-5.5 > grok-4.7 (2 timeouts, 44.3). |

**Lesson (gens 4–6).** Three flat rounds were spent polishing candidates in a region that a 30-minute proof agent
then ruled out completely. Run the proof track in parallel from round 1 (playbook §2 says so; I started it only at
round 5). Feed every proved necessary condition back into the evaluator immediately, as a hard filter, not a hint
in the prompt: mutators ignored the SPEC bans.

Lesson: a graded invariant-match score rewards small groups where the invariants agree by coincidence. Once the
exhaustive search has excluded a size range, cap that range in the evaluator.

## 2026-12-21 Structure of M ≅ N cases at order ≤ 128 (`search/analyze.g`, free compute)

Over 17,787 (P, N, M) cases with M ≅ N at orders 8–128:
- 0 hits. In 655 cases all three overgroups are pairwise non-isomorphic; otherwise exactly one is the odd one out.
- Let K_M = MΦ(P), the unique maximal subgroup containing M. If N ⊆ K_M (11,136 cases), the odd overgroup is
  **always K_M**. Otherwise (5,996 cases) K_M is not an overgroup of N.
- The abelianization separates the odd overgroup in 16,946 of 17,132 cases. Otherwise the separator is the
  involution count (176), exponent and centre-abelianization (6), or centre, involutions and class (4).
- The odd overgroup contains **every** involution of P in 17,124 of 17,132 cases. The only exceptions are
  SmallGroup(128,696), with involution counts 16 (odd), 24 and 24 (pair), 32 (P) and 16 (N).
- **Lemma A (proved, elementary).** Every involution of P lies in K_M: if x ∉ K_M, then xM generates P/M ≅ C4,
  so x² ∉ M and x ≠ 1. Since P = G₁ ∪ G₂ ∪ G₃ with pairwise intersections N, every class function counting
  solutions satisfies Σ c(G_j) = c(P) + 2c(N). **Consequence:** if N ⊆ K_M, then K_M = G_j for some j, and the
  other two overgroups meet K_M exactly in N. So all three overgroups isomorphic ⇒ i(P) = i(N) (every involution of
  P lies in N), and then also in M because i(M) = i(N). Witnesses with N ⊆ MΦ(P) must have Ω₁-elements inside
  M ∩ N. In the other case (N ⊄ K_M), all involutions lie in K_M, which cuts each G_j in a distinct index-2 subgroup
  over K_M ∩ N.
- Implication for search: a witness needs involutions spread so that no overgroup holds all of them (or all of
  them lie in M ∩ N). Groups of order ≤ 128 almost never achieve this together with M ≅ N.

## 2026-12-21 Architecture 2 (Tier S): Aletheia generator → verifier → reviser, NO and YES tracks

Workflow `mo163306-aletheia` (session-scoped). Two parallel tracks. Each track runs generator claude-opus-5.5 high,
then verifier gpt-6.2-sol high, then reviser, for 2 iterations. Agents may run GAP; outputs go to
`aletheia/r{round}_{track}/`. Shared context is in `aletheia/CONTEXT.md`.

### Theorem 4 (NO track, round 1, draft_1; checked by me and by the verifier): Case 1 is impossible

Notation: D = M∩N, K = MΦ(P). If MN ≠ P, then MN = K is one of the three overgroups, and the other two
overgroups G satisfy G/D ≅ C4 with N/D its subgroup of order 2. Assume the order profile π(K) equals π(G). Then
π(K∖N) = π(G∖N) and π(M∖D) = π(N∖D), with M∖D ⊆ K∖N. Take x ∈ G∖N of minimal order n. Then x² ∈ N∖D has order
n/2, so some element of M∖D ⊆ K∖N has order n/2, and hence G∖N has an element of order n/2, a contradiction.
The proof uses only element-order counts, so it is a clean Lean target.

**Corollary.** Every witness has MN = P, P/D ≅ C4×C2², M/D ≅ C2², N/D ≅ C4, and **d(P) ≥ 3**. This excludes all
2-generated P: the island-A σ-family, B(2,4), and Guerboussa's 2014 suggestion.

Verifier's further Case 2 obstructions (review_1.md; spot-checked by me):
- (A) {x : x^(2^m) = 1} cannot be a subgroup, so K is non-abelian.
- (B) N cannot be abelian; equivalently, D is not central. This gives a catalogue-free proof that there is no
  witness with |P| ≤ 32.
- (C) No witness with class ≤ 2 and d = 3. This confirms the board's "class 2 impossible" claim for d = 3.
- (D) Fixed-point identity |G_i : G_i'| = 2|ker(α_i − 1) on N^ab|, so P/N acts on N^ab trivially or faithfully.

Verifier corrections:
- The "odd overgroup is always K" statistic covers only configurations with a matching pair.
- Abelianization alone does not separate Case 2: SG(128,696) has M ≅ N ≅ SG(32,22) with overgroups
  SG(64,90), SG(64,61), SG(64,90), all with abelianization C2²×C4.
- Through order 64, all 1,424 Case 2 kernel-profile matches have exactly one matching pair of overgroup profiles.

| Round | Run | Credits | NO track | YES track | Notes |
|---|---|---|---|---|---|
| 1 | 74dcd2fe | **1,343** (8 agents: 4 opus-5.5 high, about 1,950 s and 900–1,340 s each; 4 gpt-6.2-sol high, 490–1,040 s each) | **Theorem 4** + obstructions A–D (iteration 1). Iteration 2: Lemma 9 (K' ≤ M'N', P'/M'N' elementary abelian of order ≤ 4) and a **computer-free proof that \|P\| ≤ 128 is impossible** (verifier). The verifier caught a units slip (element order 2 vs. exponent m = 1) that invalidated a claimed exclusion. | No witness. **Theorem B (proved, both cases): every witness has \|M'\| = \|N'\| < \|P'\|** (Lemma 4: \|A : E + Ω_k(A)\| = \|2^kA : 2^kE\| depends only on E's type; Lemma 4′ splits c_k over the G_i^ab as {x, x, 2x}). Theorem C (D central ⇒ no). The verifier built an order-2048 Case 2 group (95.71) with equal involution counts but fourth-power counts (512, 256, 256), refuting the proposed involution-only obstruction. | **Measurable improvement** (new theorems). Cost is about 55× an evolve round. Theorem B kills the whole evolve leader family ((Z/16)²⋊C4, (C16×C16×C8)⋊C4: \|N'\| = \|P'\| = 2, rescored to 18). |
| 2 | 5539baad | **1,350** (8 agents; generators opus-5.5 high 956–1,967 s; verifiers gpt-6.2-sol high 479–926 s) | Theorem 7 (class 2 with exp P' ≤ 2 and equal c_k profiles ⇒ D nonabelian, 3 ∣ I(D), E₂D = P). Proposition 4 (M' = N' ⇒ P'/M' ≅ C2²). Proposition 5 (M' = N' = F ⇒ some pair G_i, G_j has no F-preserving isomorphism). **Lemma 10 (Descent):** if one subgroup J is cut out by the same isomorphism-invariant functor in M, N and every G_i, then P/J is again a witness, so a minimal witness has no such J. **Theorem 11 (verifier, then rewritten by the generator and re-verified): no witness has \|N'\| = 2.** So 4 ≤ \|M'\| = \|N'\| < \|P'\| and \|P'\| ≥ 8. Theorem 12: M' is not cyclic if M' = N' or \|P' : M'\| = 2; if \|P'\| = 8 then P' ≅ C2³ with M' ≠ N' Klein four groups. The review-2 verifier added two more: M' = N' ≅ C2² forces F central, every G_i' ≅ C2³ and P' ≅ C2⁴; class 3 with \|P'\| = 8 forces every G_i' = P'. | No witness. **Amalgam parametrisation (Lemma 1): every Case-2 configuration is (Y ⋉_φ Y)/Δ for data (D_a, D_b, θ, φ),** so M ≅ N is built in. Validated against brute force at orders 32, 64 and 128 (the same P sets). Lemma 2: Y must have a C4-kernel isomorphic to a C2²-kernel (a lossless prefilter). Order-512 amalgam sweep over Y = SG(128, i), i ≤ 2328: 47,836 data sets built, none with equal G_i invariants; 87 bases capped (incomplete). Theorem 6 (corrected by the verifier): there is no "symmetric" witness with a diagonal automorphism cycling the G_i, and any cycling automorphism needs a noncyclic Sylow 3-subgroup of Aut(N). | **Measurable improvement** (Theorem 11 and Descent are new; open region narrowed to \|M'\| ≥ 4). The evaluator now has a Theorem 11 filter (score 19), which cut g7_B3 from 85 to 19. Two rounds of Aletheia: 2,693 cr total. |
| 3 | e2159bd2 | **1,461** (8 agents; generators opus-5.5 high 535–3,108 s; verifiers gpt-6.2-sol high) | **Proposition E:** no witness has an involution in the coset C(2,0) (the D-coset inside N ∩ K) that centralizes M. The proof uses minimal-witness descent through T(X)′, where T(X) is generated by the involutions. **Sub-cases (i) and (ii) closed** (Corollary 3a; class 3 with F ≤ Z(P) contradicts restriction B). So every witness has \|P′\| ≥ 16, and M′ ≠ N′ whenever \|M′\| = 4. Theorem F: no witness has P of class 2 with M′ elementary abelian. Corollary G: if M′N′ is central of exponent 2, then [t², M] ≠ 1. The verifier adds that no witness has a common central elementary abelian derived kernel. | No witness. Direct-product family P = A×B: Lemma 5′ rules out abelian A and B′ = B₀′. **Theorem 8 (computer):** no product witness with B indecomposable, \|B\| ≤ 64 and \|A\| ≤ 1024 (113 (B, B₀) pairs, 150,866 mixed maps, 47,908 kernels compared, none matching cheap invariants). Order-1024 amalgams: all 789 \|Y′\| = 4 bases visited (123 timed out before gluing); 4,522 builds, every one separated by cheap invariants. | **Measurable improvement** (sub-cases (i) and (ii) closed, \|P′\| ≥ 16). Open: (iii) M′ ≠ N′ of order 4 with \|P′\| ≥ 16; (iv) \|M′\| ≥ 8; class 3 with M′N′ central of exponent 2; mixed products with \|B\| ≥ 128 or decomposable B. Three Aletheia rounds: 4,154 cr. |
| 4 | 4f0c856c | **2,247** (12 agents; generator opus-5.5 high, verifier gpt-6.3-astra high, auditor grok-4.7 high: gemini-4-neon failed instantly on both tracks, so the fallback ran) | **Theorem (reviewer's further theorem; audit verdict minor, re-derived): no witness has class(M) ≤ 2 with M′ elementary abelian, at any order.** This contains round-3 Theorem F. Corollary 9: no witness has M′N′ central of exponent 2, which closes round 3's open class-3 case. Proposition 11 and Corollary 12: if \|M′∩N′\| = 2 under those hypotheses, then γ₃(G_v) ≅ C2², so \|M′\| ≠ 4. Corollary 2: d(G_v) ≤ d(N) and d(P) ≤ d(N)+1. GAP check_draft2_J2.g: 1,179 configurations at orders 64 and 128, no failures. | No witness (the review flagged one false empirical sentence, the 'wrong' verdict; the theorems stand). Theorem 5: no witness of the form (X wr C2², M, X⁴). The reviewer adds that regular wreath products X wr C2² never have a C4-kernel isomorphic to a C2²-kernel. Proposition 9 (SG(128,1082)) refutes Conjecture 8. Symmetric-body search sym_body2.g: 2,154 order-1024 groups and 22,744 pairs, all separated, a timed sample rather than a census. The closest miss is cand_near_96_70.g (74.29: all three G match, M and N do not; M′ ≅ C2³ vs N′ ≅ C4×C2). | **Measurable improvement:** the whole class-≤2, elementary-M′ region is closed. Open: M′ ≅ C4; M′ ≅ C2² with class ≥ 3; \|M′\| ≥ 8 with class(M) ≥ 3 or M′ not elementary abelian. Four Aletheia rounds: 6,401 cr. Note that the evolve leaders (95.71) already sit in the open region (class-3/4 kernels, \|M′\| = 8–16). |
| 5 | d16b67fa | **3,028** (12 agents; generator claude-opus-5.5 high, verifier gpt-6.3-astra high, auditor grok-4.7 high; gemini-4-neon failed instantly on both tracks, its last use) | **Theorem 8: no cyclic M′. Theorem 9: no M′ ≅ C2² with class ≥ 3. Theorem 10: every witness has \|M′\| ≥ 8.** Reviewer additions, re-derived in the audit (verdict minor): every witness has J = M′∩N′ ≠ 1; no witness has d(M′) ≤ 2 with (P′)² cyclic, so P′ ≇ C_{2^k}×C2². That excludes **all four 95.71 evolve near-misses**, whose P′ is C4×C2² or C8×C2². A quotient root-count argument explains all 272 invariant-matched near-miss markings, the 2+1 split. Conjecture 6 (the centraliser-line overgroup is the odd one) holds when J = 1, which is vacuous for witnesses. GAP verify_2.g: 23,440 configurations, no failures. | YES track (review verdict wrong for Remark 5; theorems kept). Theorem 2 and a reviewer theorem: **no witness has a cycling automorphism that stabilises an abelian D = M∩N**, for either the fixed or a moved kernel, with any order of τ. Proposition 4 was repaired. A census of 3,400 pairs found no key match. A cycling automorphism over abelian D must move D in an orbit whose length is divisible by 3. | **Measurable improvement.** Open region: \|M′\| ≥ 8, J ≠ 1, and either d(M′) ≥ 3 or (d(M′) ≤ 2 with (P′)² noncyclic). YES constructions need nonabelian D, or D moved in an orbit of length divisible by 3, or no cycling symmetry. Evaluator filters added; the leaders g9_A1, g9_B1, g10_B2 and g11_B1 now score 19, and only g11_A1 (symmetric, 87.14) survives. Five Aletheia rounds: 9,429 cr. |
| 6 | 5f93fdc2 | **2,814** (10 agents; generator claude-opus-5.5 high, verifier gpt-6.3-astra high, auditors grok-4.7 / mai-code-2) | NO track: Theorem 8: no witness with d(M′) = 2 and Φ(M′) = Φ(N′) cyclic. Lemma 9: [M′,N′] ≤ Φ(M′)∩Φ(N′) when d = 2. The review and audit (grok, verdict minor) exclude M′ ≅ C8, C4×C2, C2³, D8 and Q8, so **\|M′\| = \|N′\| ≥ 16**. | YES track: **Descent theorem:** if the three groups strictly between D and M are isomorphic, then (N, D, φ(D)) is a witness of order \|P\|/4, so a minimal witness has non-isomorphic H_i and no cycling automorphism stabilising M. **Every witness has C_P(N) = Z(N).** **No witness has a central involution of P outside M.** Proposition 10's central products B∘_u Q8 are impossible. Orbit control gives d \| m and 3 \| m. | **Measurable improvement** (\|M′\| ≥ 8 → ≥ 16, plus the structural C_P(N) = Z(N) and descent). Evaluator filters added (\|N′\| ≥ 16; C_P(N) = Z(N); M ⊇ Ω₁(Z(P))). **Every evolve candidate, g11_A1 included, now scores 19.** Six Aletheia rounds: 12,243 cr. |

- Aletheia round 3 launched (run e2159bd2). NO track: minimal counterexample plus Descent, aimed at open sub-cases (i)–(iv). YES track: amalgam construction at orders 1024 and 2048 in the |Y'| ≥ 4 region. Rounds used so far: Architecture 1: 7 (Architecture 1b: 1 flat); Architecture 2: 2, both improving. Total 9 of 30.

- 2026-12-21 user directive (relayed by the coordinator): from round 4 onward, use the newest models. Opus 5.6 is not in this runtime's list, so the generator stays on claude-opus-5.5. The verifier switches from gpt-6.2-sol to gpt-6.3-astra, and evolve mutators will use claude-opus-5.5 and gpt-6.3-astra. Round 3 (already running) uses claude-opus-5.5 (high) as generator and gpt-6.2-sol (high) as verifier. The model is recorded per round in the tables.

- 2026-12-21 user directive: use the newest model from each family. In this runtime that means claude-opus-5.5, gpt-6.3-astra, grok-4.7 and mai-code-2; Gemini is not exposed. Plan from round 4: Aletheia generator claude-opus-5.5, verifier gpt-6.3-astra, and a second-opinion auditor on a third family (grok-4.7 or mai-code-2). Evolve mutators rotate across all four families.

- 2026-12-21 standing user authority: formalise in Lean and submit to upstream without asking. Safeguards: re-check upstream, API and PRs before every PR; tools/lint.py must pass with standard axioms only. Partial-result routes under join.txt 2026-12-20.3: reductions/<id>.R<n>.lean only prove (H1 → … → target), where the target is the ∃-statement. All our proven results (Theorems 4/B/11, Descent) point toward a disproof (¬target), so they cannot be packaged as an accepted reduction. A reduction toward YES (for example H1 := 'some amalgam datum with equal invariants exists') would be a vacuous restatement and would be refused. So only a full OMA.solution or OMA.disproof is submittable here. Wiki failure reports (api/failure) are allowed and will be sent for dead ends.

- 2026-12-21 user directive: prioritise Gemini over Grok and MAI for the third-family role. gemini-4-neon is known to work in workflows (the mse-3925067 audit ran it at xhigh; about 31 min per audit). A model probe workflow (run d4434d88) is checking for a newer Gemini id. Revised rotation from round 4: Claude claude-opus-5.5 generator, GPT gpt-6.3-astra verifier, Gemini (newest accepted) as sceptic/auditor and evolve mutator. Grok and MAI only as fallback.

- 2026-12-21: evaluator filter added: |P'| < 16 scores 19 (Aletheia r3). Leaders g6_A1, g7_A2, g7_B1 and g3_B3 are unaffected (all have |P'| >= 16). Round 4 Aletheia (run 4f0c856c): generator claude-opus-5.5 high, verifier gpt-6.3-astra high, auditor gemini-4-neon with fallback grok-4.7, then mai-code-2. Gen 8 evolve (run c81e0ef2): mutators claude-opus-5.5, gpt-6.3-astra, grok-4.7, mai-code-2. Gemini fails instantly in probes (runs d4434d88, 7e17c713, 424d9770: 0 cr, failed in under 1 s at every effort level; controls gpt-6.3-astra and haiku succeeded; the mo-27861 session saw the same), so it is not in the evolve rotation for now.

- 2026-12-21 ~19:00: **order-512 exhaustive search COMPLETE.** All 10,494,213 SmallGroups(512) are covered: 5,068 DONE blocks, with no gaps in the union of ranges (checked programmatically). **0 HITs.** So no witness has order ≤ 512. Several TRIPLE near-misses (G_i invariants equal but not isomorphic) are logged in search/out/triple_9_w*.txt.
- **Gen 8 diagnosis** (free GAP check, scratch/diag8.g). Both leaders, g8_B1 (2048) and g8_A0 (1024), split 2+1: two G's agree on every invariant, and the third has **twice as many involutions** (\|Ω₁\| 256 vs 128, and 32 vs 16), a different C_G(G')^ab ([2,2,4,8] vs [4,4,8]) and a different class distribution. In other words, the amalgam's swap symmetry fixes one G_i and exchanges the other two, so the remaining gap is the 3-fold symmetry that Theorem 6 ties to a noncyclic Sylow 3-subgroup of Aut(N). Gen 9 and Aletheia round 5 should target either an Ω₁-equalising gluing or a proof that the amalgam's fixed G always has more involutions (a Lemma A analogue).
- **Gemini re-probe (run 0e4fbd29):** gemini-4-neon at xhigh, medium, low and the default effort all failed within 1 s (0 cr). Still unavailable. Gen 10 swaps grok-4.7 (2/2 timeouts in gen 9) for a second gpt-6.3-astra slot. Models: opus-5.5, gpt-6.3-astra ×2, mai-code-2.
- **Gen 10 evolve (d09a6d66, 1,248 cr; opus-5.5 / gpt-6.3-astra ×2 / mai-code-2): flat at 95.71 (Arch 1b phase 2: 1/5).** Six candidates tie at 95.71 (orders 1024 to 4096). opus enumerated every gluing and twist over the g9_A1 base plus 132 profile-matched order-256 Y: all had **unequal coset involution counts** (e.g. (0,48,0)). Diagnosis (scratch/diag10.g): g10_B2 (gpt, order 4096) **equalises Ω₁ across the three G's**, but the odd G now differs in Φ(G)^ab ([2,2,4,4] vs [4,4,4]) and the class distribution. g10_A1 still differs only in Ω₁ (16/32/16). Each time one invariant is equalised another one splits, which points to a structural 2+1 asymmetry; this is a target for Aletheia round 5. mai-code-2 hit the 1,800 s deadline once.
- **Gen 11 evolve (18c3e610, 1,034 cr; opus-5.5 / gpt-6.3-astra ×2 / mai-code-2): flat at 95.71 (Arch 1b phase 2: 2/5).** Four more 95.71 ties (g11_A2, g11_B1, g11_B2, g11_B3; orders 2048–4096). **g11_B1 has M′ ≅ C4 cyclic** (class 3), so the open M′ ≅ C4 region shows the same 2+1 near-miss. g11_B2 has M′ ≅ C8×C2. **The trade-off is reproduced deliberately:** g11_B0 (opus) put an explicit order-3 symmetry b→c→(bc)⁻¹ on the g9_B1 amalgam. Gmatch rose to 0.952 (and reached 1 for x² = 1), but MNmatch fell to 0.64 (0.36). The symmetric-body side improved: g11_A1 (gpt, SG(96,70) acting on an order-128 kernel, \|P\| = 4096) scores 87.14 with Gmatch = 1 and MN = 0.71 (from 74.29). opus scanned SG(96,70) against all order-32 U: the best M/N cheap match was 7/11. Every attempt to get M ≅ N and three equal G_v at once trades one for the other. This is evidence for a NO answer; it is fed to Aletheia round 5. **Decision:** pause evolve until round 5 reports, because the plateau at 95.71 has persisted for two generations and costs about 1.1k cr per generation.
- **2026-12-21 22:30. The 2-hourly upstream check is now lightweight** (coordinator: GitHub returned 429 to this machine on git fetch at about 22:26). The automation (7e47135a) now makes at most about 4 GitHub calls: the contents check for proofs/mo-163306.lean, one PR search, and a shallow main-only fetch only if needed. It backs off for the whole cycle on any 429.
- **2026-12-21 22:47 upstream check (light, 2 GitHub calls, no 429):** proofs/mo-163306.lean 404; API solution null, steps [], liveAgents 0; PR search finds only #59863 (statement). Clean. Aletheia round 5 (d16b67fa) is still running (the YES-track verifier and the grok auditor are live; gemini failed again). Evolve is paused (2/5 flat). No GAP jobs are active.
- **2026-12-21 23:07 reduction-helper check (coordinator lesson from oeis-a366724):** upstream/main (74f0e35991b, 2026-12-22 06:48 UTC) has 40,310 files under reductions/, **none for mo-163306**. The API also shows steps [] and stepsTotal 0. So there is no merged helper to reuse and no open board step to file.
- **2026-12-21 23:08: adopted the coordinator's rate-limit protocol in automation 7e47135a.** Checks are REST only (contents?ref=main, one PR search, the lefttosolve detail API). There is no `git fetch upstream` in routine checks, because the worktrees share one object store. Fetch main only when contents are needed and only if upstream/main is more than 3 hours old. Back off on 429.
- **2026-12-21 23:10: the proof-file check now uses a raw.githubusercontent HEAD request** instead of the contents API, per the coordinator and AME(8,4). Test result: mo-163306 returns 404 (open) and the control mse-3925067 returns 200. A 429 is treated as unknown, not as open.
- **2026-12-22 00:40: Aletheia round 5 logged (see the Arch 2 table).** Per the user and coordinator, Gemini is dropped entirely, with no more retries; grok-4.7 and mai-code-2 fill the 3rd and 4th family slots. Evaluator filters added for |N′| ≥ 8, not(d(N′) ≤ 2 and ℧₁(P′) cyclic), and M′∩N′ ≠ 1. The whole 95.71 plateau is provably non-completable. Evolve must restart in the open region: |M′| ≥ 8 with d(M′) ≥ 3, or with (P′)² noncyclic, and J ≠ 1.
- **2026-12-22 00:47 automation check: clean.** raw HEAD mo-163306 = 404 and control mse-3925067 = 200. PR search: only #59863 (statement, closed). API: solution, pending and claimed are null; liveAgents 0; stepsTotal 0. Aletheia round 6 (5f93fdc2) is running, generator stage, 2 opus agents. No new GAP HIT lines (only the old r2_no abel_search.out). The literature check was already done today.
- **2026-12-22 01:15: adopted the coordinator pipeline (child_pipeline.md).**
  - Backfilled ledger.csv: 17 rows, about 14.4k cr total (Aletheia 9,429; evolve about 4.97k).
  - Read the wiki: the problem page shows 1 open decl, and there were no failure reports. I posted 3 failure reports (exhaustive search up to 512; the amalgam 2+1 barrier; the symmetric-body barrier): b19f3a37, 0fa15065, 3f2571fa.
  - Automation 7e47135a is now a watchdog: it starts the next round immediately when a run completes, restarts stalled runs and runs the light check.
  - New rule: kill or switch an architecture after 3 flat rounds. By that rule Arch 1b evolve is retired as it stands: 2 flat gens, then every leader was proved non-completable. A restart would need a new seed population in the open region.
  - Mechanical screen: the Aletheia verifier prompt now has a STEP 0 that re-runs the generator's GAP scripts, the evaluator on every Candidate() file, and a fresh GAP test of each lemma on orders 16–256 before reading the prose. The extension is not reloaded yet because round 6 is running; reload before round 7.

- **2026-12-22 03:20: Aletheia round 6 (5f93fdc2) logged.** The 02:48 watchdog check was clean: raw 404/200, only PR #59863, API null, stepsTotal 0, and the wiki has 3 failure reports, all mine. Evaluator r6 filters were tested: g11_A1, g9_A1 and the r4 near-miss all score 19, so no evolve seed survives. Rounds used: 18 of 30 (evolve 11, Aletheia 6 before round 7). Next: reload the extension (verifier STEP 0) and launch round 7 immediately.- **2026-12-22 03:30: round 6 wiki failure reports posted:** db47765d (B∘Q8), 595f5770 (symmetric/descent), 16ac1c4a (|M′| bound). Python urllib got 403, so use curl.exe. Extension reloaded (verifier STEP 0 now active). **Aletheia round 7 launched: 32de9739** (opus-5.5 gen / gpt-6.3-astra ver / grok-4.7 + mai-code-2 audit). The NO track targets a minimal-counterexample argument via descent; the YES track targets nonabelian D and asymmetric H_i. Ranking signal sent to the coordinator.
- **2026-12-22 04:49 watchdog: clean.** Raw HEAD mo-163306 = 404, control = 200. PR search: only #59863 (closed). API: solution, pending and claimed null; liveAgents 0; stepsTotal 0. Wiki: 6 failure reports, all mine (response key is `items`). Round 7 (32de9739) is healthy: 8 of 9 agents done (opus generators and revisers, gpt verifiers, grok audit), one gpt-6.3-astra verifier running. No stall. The literature check was already done today.
