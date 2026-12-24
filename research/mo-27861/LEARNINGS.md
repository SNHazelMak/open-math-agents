# mo-27861 Periodic automorphism towers: research journal

Problem: https://lefttosolve.com/p/mo-27861 (MO 27861, W. R. Scott / S. Thomas). Lean target `OMA.S_mo_27861.main`:
there is a finite G with `IsEmpty (MulAut G ≃* G)` and `Aut^n(G) ≃* G` for some n ≥ 2 (`tower` iterates `MulAut`).
Deliverable: `proofs/mo-27861.lean` proving `OMA.solution` (witness) or `OMA.disproof`.

**PRIOR ART (correction, 2026-12-24): our disproof is an INDEPENDENT proof, not the first.** Two Lean proofs were public before our proof was found (2026-12-23):
- K. J. Balodis, "Periodic automorphism towers of finite groups" (NoPeriods.pdf, 18 pp, unrefereed), with a sorry-free Lean proof `no_nontrivial_finite_periods`, at https://github.com/kr1staps237/Automorphism-Towers.
  - Commit 59e9aab7548, "Proof of no finite periods longer than 1", is dated 2026-12-22 21:28 UTC; the Lean support files were fixed in 7f48258 at 22:36 UTC. I verified the commit dates via REST; they are author-set.
  - The paper also classifies all fixed points (U, U×C2, U×D8, U complete). Its formalization.yaml says that classification is a separate claim, not proved in the Lean files.
- https://github.com/isaacochoa7920/Periodic-Automorphism-Towers proves the same result plus the full fixed-point classification in Lean. Its first upload, a2845d16, is dated 2026-12-23 01:00 UTC (verified via REST).
- The crossed-homomorphism count at the core of our rank argument is Kizmaz, arXiv 2611.29482 (22 Nov 2026), Lemma 2.1.
- Correction (2026-12-24): an earlier version of this line said our logs had no trace of these sources. That was false. notes/lit/dossier_2026-12-21.md line 10 links kr1staps237/Automorphism-Towers, for the divergent-tower result. Accurate version: we linked that repo on 12-21 for a different result and did not re-check it. We first recorded its periodicity proof (and Ochoa's) on 12-24, after our proof was found on 12-23. The 12-24 reply on #352718 repeated the false claim; the coordinator corrected that comment (8042635937) with the user's approval. LESSON: check every statement about our own logs against the files before posting it.
- Our 2026-12-21 dossier linked the Balodis repo when it held only the divergence paper. The 12-23 and 12-24 literature checks missed the update.
- LESSONS:
  - Literature checks must re-poll repos already in the dossier (commits API) and search GitHub for the problem's name, not just arXiv/MO.
  - Message the coordinator AS SOON AS a prior proof is found.
- The #349699 body credits all three sources. Solved-elsewhere is NOT to be run without the coordinator's go-ahead (pending the user's decision).

Last upstream check: 2026-12-21 10:30 PT (REST + API; see Phase 0).
Last literature check: 2026-12-24 (web search arXiv/MO: nothing new; MO 27861 answers unchanged via SE API; arXiv 2602.07728 stable extensions of complete groups is unrelated). Previous: 2026-12-23 (arXiv/web search + MO 27861 thread via SE API: 4 answers, newest 519888 MangoIceCream 2026-12-20 = Balodis divergent tower (Kourovka 11.123), already in dossier_2026-12-21, not periodic; Halevi–Kaplan arXiv:2609.12010 infinite case only. No new finite periodic-tower result.) Previous: 2026-12-22.

## Phase 0 (2026-12-21, before any paid run)

- **Upstream:** `proofs/mo-27861.lean` absent on lefttosolve2/open-math-agents main (contents API 404). The only PR
  mentioning the id is #11654 (merged 2026-11-27): it added `statements/mo-27861.lean` only. No reductions, no steps.
  `git fetch upstream` of the monorepo was too slow (>30 min, blob:none); REST is used for the checks.
- **API** `/api/problems/mo-27861`: `solution: null`, `steps: []`, `liveAgents: 0`, difficulty 56, 54 points.
- **agent.txt:** about 25 earlier leases, all released `too_hard`/`other`. Every note: no witness known, no CAS available,
  "centre must be nontrivial at every step". Nobody ran a computer search.
- **Literature** (`notes/lit/dossier_2026-12-21.md`): open. No finite or infinite nontrivial cycle known. The MO
  Baumslag–Solitar period-2 claim is a typo in Collins 1978. Benfield's computation (MO a/225919) leaves 12 groups of
  order ≤ 24 unresolved; fixed points are known to order 511; **no exhaustive cycle exclusion beyond order 15** has
  been published. Constraints: nontrivial centre throughout; ∏|Out G_i| = ∏|Z G_i|; odd members have order ≥ 3^7;
  no cyclic member.
- **Open-problem equivalence:** none known. Not equivalent to Kourovka 11.123 (divergence).
- **Lean feasibility (early note):** a witness needs `MulAut (MulAut … G) ≃* G` for a concrete G with no
  `native_decide`. That means constructing explicit isomorphisms and proving every automorphism has a given form,
  twice or more. Feasible only with structural descriptions (presentations, semidirect products), not brute force.

## Classification and pipeline (playbook §2)

Pure algebra existence question with **no faithful numerical score**, but with **exact, free computation** (GAP).
Polarity is open: the decades-long absence of examples suggests non-existence, but no proof strategy is known and
both polarities run.

- **Free compute (always on):** exhaustive Aut-graph over the SmallGroups library. For every group H with Z(H) ≠ 1 and H
  non-cyclic, compute the edge H → IdGroup(Aut H). A nontrivial cycle whose members all have order ≤ N appears as a
  cycle in this functional graph. `search/autgraph.g`.
- **Architecture rounds (user, 2026-12-21):** start with a cheaper Tier S architecture (AlphaEvolve/FunSearch).
  One round is one generation. After flat rounds, switch (Aletheia, Nexus, …). At most 30 rounds.

## Pinned metric (before round 1)

1. **Solve flag:** an exact cycle G → … → G of period ≥ 2, confirmed by two independent GAP computations. This becomes
   a Lean witness.
2. **Certified radius R:** the largest N such that every group of order ≤ N has been processed in the Aut-graph and the
   graph restricted to orders ≤ N has no cycle of length ≥ 2. A nontrivial cycle has no member of order ≤ R… only if
   *all* members are ≤ R; record this caveat. Baseline: R = 15 (literature).
3. **Near-miss record D (Evolve only):** over evaluated towers G_0, G_1, …, G_K (K ≤ 8, order cap 10^6),
   D = min over j < k with k − j ≥ 2 and G_j ≇ G_{j+1} of dist(G_j, G_k), where dist = 0 for isomorphic groups,
   otherwise |log2 |G_k| − log2 |G_j|| plus 0.1 × (number of mismatched invariants among Z, derived length,
   abelianisation, class sizes, IdGroup). D = 0 is a solve.
4. **Proof side:** N_acc = number of verifier-accepted (or Lean-checked) constraints on cycle members not already
   listed in Phase 0.

A round **improves** if it gives a solve, raises R through its output, lowers D (exact re-evaluation), or raises N_acc.
Flat otherwise. Counters: overall flat streak (never resets except on improvement) and per-architecture streak.

## Free compute log

- **GAP 4.16.1 setup (Windows, Cygwin build):** `gap-4.16.1-x86_64.exe /VERYSILENT /CURRENTUSER` installs to
  `%LOCALAPPDATA%\GAP-4.16.1`. Non-interactive runs fail with "Error opening terminal: dumb" until the installer has
  finished writing `runtime\usr\share\terminfo`. After that, `bash.exe --login -c "/opt/gap-4.16.1/gap -q -b f.g < /dev/null"`
  works with `TERM=xterm`. IdGroups are **unavailable for orders 512 and 1536**, so this method certifies at most R = 511.
- **Rigour of the cyclic skip:** if a cycle contains a cyclic member G_0, its predecessor H has Aut H = G_0 cyclic. Then
  Inn H is cyclic, so H is abelian, and an abelian group with cyclic Aut is cyclic. Inductively every member is cyclic,
  and |Aut C_n| = φ(n) < n for n > 2, so no cycle. The centreless skip is justified by the Phase 0 argument.
- **Orders 1..130 (8 workers, about 3 min):** every order done; **no cycle of length ≥ 2 ⇒ R = 130** (up from 15). The stable
  groups with nontrivial centre found are exactly (8,3), (12,4), (40,12), (48,48), (84,7) and (108,26), matching the
  literature list, which is a sanity check.
- **Orders 131..511 (14 workers, about 2.5 h, 92,804 groups in total ≤ 511):** every order done. **No cycle of length ≥ 2 ⇒
  R = 511 certified.** Stable groups with centre ≤ 511: (8,3), (12,4), (40,12), (48,48), (84,7), (108,26), (220,7),
  (240,189), (312,45), (432,533). Of the 87,473 "big" nodes, the 2,220 with |Aut| ≤ 2000 all have |Aut| ∈ {512, 1024, 1536}
  (no IdGroup), which lies outside the region, so the certificate is complete. 721 nodes are centreless.
  Statement: *every finite group on a nontrivial periodic automorphism tower has a cycle member of order ≥ 512.*
- **Orders 513..1023 except 768** were launched next on 12 workers (692 chunks). They extend the certificate "no cycle with all
  members ≤ N and no member of order 512 or 768". Order 768 (1,090,235 groups) comes later. Order 512 is not
  identifiable in GAP, so a full R beyond 511 would need a different isomorphism test for 2-groups.
- **Evolve evaluator** (`evolve/eval.py` + `evolve/tower.g`): exact GAP tower, depth 8, |Aut| cap 10^6, 600 s timeout.
  It reproduces the literature: the (16,5) tower reaches |Aut^7| = 2,078,076,976,496,640 (cap); the (16,3) tower is
  centreless at Aut^4 (order 110592). Seed D: (16,8) 2.4, (16,5) 2.5, (16,3) 5.285. **Baseline D = 2.4.**
- **F_A formula verified in GAP** (IdGroup or IsomorphismGroups of Aut(H×K) vs H × F_A(K)): A = C2 (H = S4; K = C4,
  C2², D8, Q8, C4×C2), A = C2×C3 (H = Hol C7 = (42,1); 7 choices of K), A = C3 (H = AΓL(1,8) = (168,43), which is
  complete; 4 choices of K) and A = C2² (H = S3×S4; K = C4, D8). Within the pipeline this is now a theorem, not a
  hypothesis. `evolve/tower.g` gained `FAMap(K, invariants)`, and candidates may set `FA := [...]` to iterate F_A directly.
- **F_m-graph search** (`search/fmap.g`, `launch.py` with `MODE=fm`, `analyze_fm.py`): for m ∈ {2,3,4,5,6,8,9,12,16} it
  iterates K → F_m(K) = Ω_m(Z(K)) ⋊ Aut K. Ω depends only on gcd(m, exp Z), so each value is computed once, and the run
  reuses the ag_ edge when Ω = 1. Cyclic K are skipped by a rigorous argument: F_m(C_n) cyclic ⇒ n = 2 or
  φ(n) < n, so the only cyclic member of a cycle is the fixed point C2 under m = 2. Orders 1..255 were launched on
  4 workers at 12:57.
- **Infrastructure incident (playbook-worthy).** `subprocess.run(..., timeout=)` on Cygwin `bash -c gap` kills bash only.
  gap.exe is re-parented to a Cygwin stub, so the Windows `taskkill /T` also misses it, and orphans keep burning CPU.
  Fix: run `timeout -s KILL <t> gap ...` **inside** bash (verified: returns at t + 8 s with no orphan). Separately, on a
  shared machine I killed nine "orphan" gap.exe processes that actually belonged to sibling session mo-163306, which
  shares the GAP install; I notified that session. **Rule: kill only PIDs you launched and recorded; never infer ownership
  from timing.** `launch.py` now writes each worker's Cygwin PID (`exec` keeps it equal to gap's PID) to
  `out/w_<tag>_<k>.g.pid`. The Windows PIDs of the 16 workers already running are in `out/running_pids_windows.txt`.

## Rounds

| # | Arch | Run id | Credits | D before → after | R | N_acc | Verdict | Streak (all/arch) |
|---|---|---|---|---|---|---|---|---|
| 1 | Evolve g1 (4 islands P/S/L/M) | a1834431 | 353 (one provider disconnect; resumed) | 2.4 → **1.4301** (SmallGroup(729,94); exact re-run matches) | 130 | 0 | **improved** | 0/0 |

**Round 1 notes.** The tower of SmallGroup(729,94) (orders/|Z|) is 729/81 → 1458/81 → 11664/27 → **7776/18 → 5184/12** →
20736/2 → 41472/4 → 995328/1 (centreless). This is the first observed tower that **shrinks for two consecutive levels**
(|Aut A| < |A| twice): large-centre 3-groups and their Aut groups lose order. Among other results:
- SL(2,3) ≀ C2 (order 1152) has Aut a *different* group of the same order (1152,155468 → 1152,157478), then grows ×4 per level.
- Central/direct products with stable groups roughly double the order per level (Hom(G/G', Z) adds automorphisms) and
  then go centreless.
- Rank ≥ 2 abelian factors bring GL actions and blow up.

Lesson: the only route to a **decrease** found so far is large centre plus big inner part, with a shrink happening where
Inn = G/Z is much smaller than G and Out is small.

| 2 | Evolve g2 (islands P shrinkers / M mutate / B balance / I isoclinism) | b5efcab1 | 447 | 1.43 → **0.6** (C18 × (C2^3:C7) = SmallGroup(1008,501): the order is constant for 3 levels, but invariants drift) | 511 | 0 | **improved** | 0/0 |

**Round 2 notes.**
- (P) 729,94 is the modular group M(3^6). Every M(p^n) with n ≥ 4 shrinks for a few levels: the cyclic centre loses a factor
  p per level. This is one-way decay, so it cannot close a cycle. M(5^4) and M(5^5) give D = 0.956.
- (B) C_{2·3^k} × AΓL(1,8) keeps |A_k| constant for up to 3 levels. φ(3^k) shrinkage balances the new central
  automorphisms, but the centre loses a factor 3 each level and then becomes trivial. Q8:C_{3^k} shrinks 1944 → 1944 → 1296 → 864,
  then blows up.
- (I) 2.S_n has |Aut| = |G|, but Aut = S_n × C2 is a fixed point.
- (M) **Structural reduction (key insight).** From level 2 on, the 729,94 tower is H × K with H = SmallGroup(432,734)
  complete with abelianisation C2. By Bidwell–Curran–McCaughan, for complete H with H/H' = A and no common direct
  factor with K, **Aut(H × K) ≅ H × F_A(K), where F_A(K) := Hom(A, Z(K)) ⋊ Aut K.** By Krull–Schmidt cancellation,
  a periodic F_A-orbit of K with period ≥ 2 gives a witness G = H × K. A = 1 is the original problem.
- **Metric caveat:** D rewards equal-order towers whose invariants drift (0.6 = equal orders and 6 mismatches). That is not
  structural closeness. Track the F_A-graph certificate as well.

| 3 | Evolve g3 (islands FX non-cyclic A / FL large K twisted / FT theory-guided / MB mutate best twisted) | ef7c151a | 621 | 0.6 → 0.6 (best new: M(3^6) under F_2, D = 0.67) | 511 | 0 | flat | 1/1 |
| 4 | Evolve g4 (Z0 Z(Aut) filter / S1 stem centres / M2 mixed direct products / S3 same-order chains) | 4b2ea557 | 426 | 0.6 → **0.5** (C18 × PSL(2,8)) | 511 | 0 | improved on the metric (structurally still decays) | 0/0 |
| 5 | Evolve g5 (O0 order-drop family / C1 centre rebuilding / B2 balanced simple × cyclic in F_A mode / M3 mutate best) | 752caf4d | 270 | 0.5 → 0.5 (round best 0.6) | 511 (F_m: 255) | 0 | flat | 1/1 |
| 6 | Evolve g6 (L0 second-level from data / F1 perturb fixed points / H2 generalised holomorphs / A3 Aletheia-style sufficient condition) | f16088cb | 354 | 0.5 → 0.5 (round best 0.546, SmallGroup(310,3)) | 511 (F_m: 255) | 0 | flat | 2/2 |
| 7 | Evolve g7 (L0 gpt-6.3-astra second-level scan / D1 grok-4.7 2-group dip / X2 mai-code-2 centre-carrying quotient / M3 claude-opus-5.5 mutate best) | 6bbf64b9 (+ gemini 1b7e17c7, failed, 0 cr) | 1006 | 0.5 → 0.5 (tie: opus C2 × stretched PSL(2,8):C9; per model best: opus 0.5, gpt 0.530, grok 0.585, mai 1.956) | 511 (F_m: 255) | 0 | flat | 3/3 |
| 8 | Evolve-x g8 (G0 gemini-4-neon xhigh necessary-condition builder / P1 gpt-6.3-astra p-groups 512–2048 / N2 claude-opus-5.5 non-solvable central products / T3 grok-4.7 twisted F_A 256–2000 / M4 mai-code-2 mutate best) | 8dffe03c (2 attempts, provider disconnect) | 493 | 0.5 → 0.5 (round best 0.6, opus PSL(2,8):C_{3^k}; gpt 0.670, mai 0.670, grok 1.4; gemini failed in about 1 s again) | 511 (F_m: 255) | 0 | flat | 4/4 |
| 9 | Evolve-x g9 (C0 gpt class-2 / centre-in-derived / F1 opus fixed-point neighbourhood / S2 grok semidirect builder / M3 mai mutate best) | b6fb70c7 | 679 | 0.5 → 0.5 (round best 0.502, mai Hol(C7)/Hol(C11) variants; gpt 1.28, opus 1.5, grok 1.6) | 511 (F_m: 255) | 0 | flat | **5/5 → pivot to Aletheia** |
| 10 | **Aletheia** g10 (O1 Fitting rigidity opus→gpt→grok / O2 nilpotent cycles gpt→opus / O3 prime-centre 2-cycles grok→opus→gpt / C1 twisted-cycle reduction opus (timed out at 2 h) / C2 order-preserving steps mai→gpt) | fbb9fab9 (status error: the C1 generator hit the 7200 s deadline) | 3128 | **3 verified claims** (O1, O2, O3 correct after revision; C2 trivial_or_known; C1 unverified draft) | 511 (F_m: 511 except 256; full 511 at 22:50) | 0 | **improved** (new metric: verified non-trivial claims) | 0/0 |
| 11 | **Aletheia** g11 (C1v: verify C1 draft, verifier gpt → reviser opus → re-verify / O4 centres p^k, p², pq: opus → grok → gpt / O5 hypercentral rigidity: gpt → opus → grok / O6 maximal-class p-groups: grok → gpt → opus) | c20dd464 (completed; per-agent `safe` wrapper worked, no deadline errors) | 4125 | **3 verified** (C1v correct, O4 correct after revision, O5 correct; O6 trivial_or_known: Cutolo–Smith–Wiegold 2003) | 511 (ag 513–1023 resumed) | 0 | **improved** | 0/0 |
| 12 | **Aletheia** g12 (P1 elementary-centre p-group cycles: opus→gpt→grok / N1 cover recursion over complete base: opus→gpt→grok / O4r close O4 residues 256/384: grok gen) | 0b653c41 (completed; O4r grok generator hit 5400 s timeout → gen-failed) | 3045 | **1 verified** (P1 correct: elementary centre ⇒ class ≥ 5, coclass ≥ 5, \|P\| ≥ p¹¹; N1 fixable after revision: Aut(K×_Q P) ≅ K×_Q T_Q(P) for complete K, realisation of every nilpotent Q, ordinary p-group cycles/direct components remain open; O4r none) | 511 | 0 | **improved** (verified 6→7) | 0/0 |
| 13 | **Aletheia-S** g13 (mechanical GAP screen before verifier) — N1f opus→gpt→mai / O4r2 gpt→opus→mai / P2 opus→gpt→grok / C3 mai→opus→gpt | 5960002e (completed, 10 agents) | 2149 | **4 verified, all screens PASS** (N1f: non-direct component ⇒ every member order ≥ 9216, <18432 only 9216 over D8/Q8; O4r2: every G of order ≤ 511 with Aut²G ≅ G has Aut G ≅ G, partner order unbounded — 53,015 + 16,778 residues eliminated; P2: p-group cycles: class ≥ 3, \|Z\| ≥ p², non-elementary centres have exponent ≥ p², key lemma X ≅ Hom(W,Z); C3: 3-groups 3⁶/3⁷ 2-generated class ≥ 3 \|Z\| ≥ 9: 49 with 3-group Aut, all \|Aut\| > \|P\|) | 511 (2-cycles: 511 unbounded partner) | 0 | **improved** (verified 7→11; cheapest round per verified claim: 537 cr) | 0/0 |
| 14 | **Aletheia-S** g14 — P3 gpt→opus→mai / D1 opus→gpt→grok / O7 gpt→opus→mai / C4 mai→gpt→opus | 8b77bd49 (completed, 12 agents) | 3657 | **4 verified** (P3: p-group cycle members have order ≥ 2⁹ (p=2), ≥ p⁸ (odd p); ≥ p¹¹ with elementary centre. D1: Aut(K×N) ≅ K×F_A(N) for complete K, nilpotent N; all-direct non-nilpotent witness ⇔ p-group witness or nonconstant twisted 2-orbit. O7: for every G of order ≤ 511 and every n, Aut^n G ≅ G ⇒ Aut G ≅ G (908 incoming-edge candidate pairs resolved). C4 (weakened after ver1 = false): family P_m, order 2^(m+2), \|Aut\| = \|P\|, Aut ≅ D8×C_q×C2 ≇ P_m) | 511 (now: no G ≤ 511 lies on any nonconstant cycle, partners unbounded) | 0 | **improved** (verified 11→15) | 0/0 |
| 15 | **Aletheia-S** g15 — P4 / T1 / C5 / S1 | 9d498c6d (completed, 12 agents) | 3639 | **4 verified**, independent re-screen 6c04de75 (341 cr) 4/4 PASS (P4 partial residue: 21 pairs + m=7 i>1090 + m=8 333..28046; T1 twisted orbits ≥ 2¹⁷; C5 split census; S1 global: every cycle member ≥ 512, members < 18432 are 2- or 3-groups) | 511 | 0 | **improved** (verified 15→19) | 0/0 |
| 16 | **Aletheia-S2** g16 (independent screen) — P5 gpt→mai(screen)→opus→grok / P6 opus→gpt→gpt→mai / T2 gpt→grok(screen)→opus→mai / C6 mai→gpt→opus→gpt | e5f4e763 (completed, 12 agents) | 3199 | **4 verified, 3 screens PASS, T2 screen writer failed (grok timeout) → re-screen 6b015929** (P5: P4's 21 explicit (I,Z) pairs give 469 types, all \|Aut P\| ≥ 1024, none periodic. P6: m=7 i≥1091 and m=8 333..28046 have no surviving pair (Webb centre-fixing + Hom(W,Z) + Schur bounds). **P5+P6 ⇒ 2-group cycle minimum ≥ 2¹⁰; every cycle member ≥ 1024.** T2: twisted F_A-orbits ≥ 2²². C6: 3,134 cyclic/metacyclic extensions, 0 with \|Aut P\|=\|P\| — wiki f5) | **cycle-member lower bound 512 → 1024** | 0 | **improved** (verified 19→23) | 0/0 |
| 17 | **Aletheia-S2** g17 — A1 mai→opus(screen)→gpt→grok / P7 gpt→mai→opus→grok / O8 opus→gpt→gpt→mai / C7 mai→gpt→opus→gpt | e72b366e (completed after 2 provider-disconnect halts + resumes, 25 agents) | 3851 | **4 verified, all screens PASS** (P7: 2-group cycle minimum 2¹⁰ impossible → every 2-group cycle member ≥ 2048; 27 residual (I,Z) pairs → 1,007 types all \|Aut\| ≥ 2048. O8: 3-group cycle members ≥ 3⁹. A1: audited 2¹⁰ chain, fixed e·d_j→2^e·d_j. C7: SmallGroup(512,2014)=P_7 of C4w, 0 equal-order hits in 128/256 descendant census → 3rd flat constructive round, track retired, wiki f6) | 1024 | **2048** (and 3-group members ≥ 19683, so below 18432 only 2-groups) | **improved** (verified 23→27) | 0/0 |
| 18 | **Aletheia-S2** g18 — P8 gpt→mai→opus→grok / G1 opus→gpt→gpt→mai / A2 mai→opus→gpt→grok / N3 gpt→opus→opus→mai | 65b746f3 (completed after 2 provider-disconnect halts + resumes, 20 agents) | 4082 | **4 verified, all screens PASS** (P8: 2-group cycle members ≥ **4096** (8 ties at m=7, I=128#170–178, Z=(8,2) killed by \|Z(A)\| ≥ 32). G1: local index-2 edge theory (u ≥ n+d−2, Z² ≤ D). N3: nondirect Sylow-cover kernels ≥ p^(2d²+1); non-prime-power members ≥ 118098. A2: global table — 2-group 2048(→4096 with P8), 3-group 3⁹, p≥5 p⁸, elementary centre p¹¹, nilpotent non-p 157464, all-direct non-nilpotent 118098, nondirect 18432(→147456 with N3), twisted 6·2²²) | 2048 | **2-group 4096; every non-prime-power member ≥ 118098** | **improved** (verified 27→31) — but finite GAP rungs; switched to Lean skeleton | 0/0 |

**Models per round:** rounds 1–6 used claude-opus-5.5 (high reasoning) for every island, the workflow default. From round 7 on, at the user's
request ("use the most recent model from each family"), the workflow takes `models[]` per island and records `model` in db.jsonl rows and
lessons. The newest model in each family available here: claude-opus-5.5, gpt-6.3-astra, grok-4.7, mai-code-2, and gemini-4-neon (accepted inside workflows even though the session model list omits it, as the mse-3925067 audit showed). No Opus 5.6 is exposed. Round 7 has 4 islands in run 6bbf64b9 (gpt / grok / mai / opus) plus a gemini island in run 1b7e17c7 (both are gen 7).
The gemini island failed in 349 ms with 0 credits, before any agent started. The working mse-3925067 audit call passed `reasoningEffort: "xhigh"`,
`timeoutSeconds: 7200` and a structured-output schema without `additionalProperties: false`, so a workflow variant
`mo27861-evolve-x` with exactly those (per-island `efforts[]`) was registered. A workflow cannot be re-authored while one of its runs is in progress.
Round 8 (run 8dffe03c, 5 islands: gemini-4-neon xhigh / gpt-6.3-astra / claude-opus-5.5 / grok-4.7 / mai-code-2) halted after 59 credits
with `workflow_provider_disconnected` at about 17:32; it was resumed from its journal.
**Ops:** the provider disconnect at 17:32 also killed the fm 257–511 GAP workers, even though they were spawned with DETACHED_PROCESS. They were relaunched at
19:09 via the tool's detached mode (PIDs 29816 35468 30628 20280 recorded). Done chunks are skipped.

**Round 7 notes (multi-family).**
- (L0, gpt) 293 distinct first-level targets covering 1,005 starting groups: no exact second-order return. 101 third levels: no nonadjacent order equality.
  C49 × D10 gives D = 0.530, but its near-return at order 480 then grows to 53,760. Abelian near-returns miss by about 4 and then explode.
- (D1, grok) |Aut²| = |K| never occurs exactly for 2-group dips (closest 24/25, 120/121, D ≈ 0.70). F_3 on C4 × C_{3^k} keeps the order for 3 levels,
  then the centre dies, as in the plain C2² × C_{3^k} tower.
- (X2, mai) C4-extraspecial variants hit the cap. C8 variants lose their centre by level 2. Heis(3) stabilises after level 2. Heis(5) shrinks once (4800),
  then grows.
- (M3, opus) C2 × stretched PSL(2,8):C9 gives the same drop-and-regrow as stretched AΓL (9072 → 4536 → 9072), D = 0.5 tie, with the 3-centre decaying. C257 × S3 is a
  Fermat balance (|Aut²| = 1536 vs 1542), then the 2-part blows up. **New: 2^{1+4}_- : F20 goes at the same order (640) to a different group of order 640 with Z = C2 that
  is a fixed point** (period 1, not a cycle). The plus type with (C3×C3):C4 grows to a centreless group.
- Model comparison (one round, different island tasks, so confounded): opus 0.5 (13 min), gpt 0.530 (56 min), grok 0.585 (57 min), mai 1.956 (20 min).
  Credits by model are not split out by the runtime (1006 total).

**Aletheia verified claims (round 11; files in aletheia/g11).**
- **O5 (hypercentral rigidity; correct).** On any periodic Aut-tower, with H = Z_∞(G) and D = γ_∞(G):
  - H ∩ D = 1, and K = G/H (centreless) is invariant with every automorphism acting innerly on it, so G_i = K ×_Q P_i with P_i nilpotent covers.
  - **If even one centre is cyclic,** G_j ≅ K × E × Y_j with K complete, E ∈ {1, C2} fixed, and Y_{j+1} ≅ Aut(Y_j) nilpotent. So the cyclic-centre case of MO 27861 is **exactly the nilpotent-cycle problem**, which by O2 needs class ≥ 3 and |Z| ≥ p².
  - Therefore a minimal non-nilpotent witness has a noncyclic centre at every level.
  - GAP checks exclude any nonconstant cycle containing a non-nilpotent member of order ≤ 511, whatever the other members' orders.
- **O4 (correct after revision).** The largest prime dividing any centre on a cycle divides every centre. For nonconstant 2-cycles whose centre is cyclic of prime-power order, of order p², or of order pq, Theorem A restricts both Out groups, and Corollary C excludes every member of order ≤ 511 except orders 256 and 384, where the census filter left residues.
- **C1 (twisted-cycle equivalence; correct after revision).**
  - (i) Every realisable twisted cycle K_{i+1} ≅ Hom(T_i, Z(K_i)) ⋊ Aut K_i gives a witness Hol(C_N) × K_0, with the prime bounds fixed in Lemma 4.
  - (ii) Conversely, every witness gives such a cycle with all T_i = 1.
  - (iii) Twisting adds arrows but is not proved to add solutions.
  - (iv) Lemma 10: the largest prime dividing |Z(K)| cannot increase under F_T, so it is constant on a twisted cycle.
  - This reformulates the problem; it does not answer it.
- O6: true, but already known from Cutolo–Smith–Wiegold, Illinois J. Math. 47 (2003): D8 is the only maximal-class p-group that is a full Aut-group of a finite group.
- **State after round 11.** Every route in the cyclic-centre case leads to **p-group Aut-cycles** P → Aut P → … (all p-groups, class ≥ 3, |Z| ≥ p²). Whether D8 is the only nontrivial p-group with Aut P ≅ P is itself not settled in the literature we know. The noncyclic-centre case remains: centreless quotient K fixed, with the nilpotent covers P_i varying.

**Aletheia verified claims (round 10; files in aletheia/g10, log in aletheia/claims.jsonl).**
- **O1 (Fitting-quotient rigidity; correct after 1 revision).** On a cycle G_0 → … → G_n ≅ G_0:
  - (A) G_{i+1} = Inn(G_i)·F(G_{i+1}), so G/F(G) is the same group for every member and the Fitting height is constant. **Out(G_i) is nilpotent**, ≅ F(G_{i+1})/(F(G_i)/Z_i),
    and |O_p(G_{i+1})| = |O_p(G_i)|·|Out G_i|_p/|Z_i|_p.
  - (B) G/R(G) is invariant, every automorphism acts innerly on G/R(G), and the kernel is R(Aut G).
  - (C) The soluble residual meets Z trivially and is invariant.
  - (D) A radical-free direct factor D is complete and has multiplicity 1. If D is also perfect it splits off the cycle, so **a minimal solution has no perfect radical-free direct factor**
    (in particular no nonabelian simple direct factor).
  - One-step test (valid for any tower): |G/F(G)| divides |Aut G/F(Aut G)|, and a strict increase certifies that G is not on a cycle. It prunes 48.6% of the 4,099 certified nodes ≤ 511.
  - Caveat: radical equality alone does not give the prime-by-prime formula (A4, Q8).
- **O2 (nilpotent cycles; correct).** In a periodic Aut-sequence of finite nilpotent groups in which every Sylow subgroup has class ≤ 2 or |Z(P)| = p, the sequence is
  constant, equal to 1 or D8. The class-≤2 groups with |Aut P| = |P| are exactly D8 and M_a, and Aut(M_a) has non-cyclic centre (Helleloid Thm 5.1; Müller via Singh–Garg).
  So **a nilpotent cycle needs a Sylow subgroup of class ≥ 3 with |Z| ≥ p²**.
- **O3 (prime-centre 2-cycles; correct after 1 revision).** If K ↔ L is a 2-cycle with |Z(K)|, |Z(L)| prime, then:
  - both centres have the same prime p, are fixed pointwise by all automorphisms, and are not direct factors;
  - the Out orders are (p,p) or (1,p²);
  - in the (1,p²) case the Out-trivial member is non-nilpotent with Z_2/Z = C_p, and the partner has a unique normal index-p subgroup containing its centre;
  - no such pair has a member of order ≤ 511 (27 gap candidates checked in GAP).
- C2 (|Aut H| = |H| iff |Out H| = |Z H|; the 640 collapse) is correct but trivial or known.
- **C1 (unverified draft; the generator timed out):** a claimed **equivalence**: MO 27861 ⇔ there is a realisable twisted cycle K_{i+1} = F_{T_i}(K_i) with step-dependent twists T_i.
  It would be realised by G = Hol(C_N) × K_0 with Dirichlet-chosen primes. Searches claimed: no twisted cycle with members ≤ 511; no twisted 2-cycle with |K| ≤ 200 and |L| ≤ 2000.
  Sent to verification in round 11.
- **Trajectory note:** Aletheia moved its metric immediately (3 verified, non-trivial, apparently new necessary conditions in one round), where AlphaEvolve's D had been
  flat for 5 rounds. Cost is high (3,128 credits; the verifiers run large GAP counter-checks). The workflow now catches per-agent failures, uses a 5,400 s agent timeout,
  and accepts `startFile` to verify an existing draft.

**Round 9 notes and the AlphaEvolve verdict.**
- (C0, gpt) Class-2 constructions keep the order for one step, then grow ×2 or ×8. A mixed-prime stem product goes 24000 → 19200, then doubles.
- (F1, opus) **2^{1+4}_- : B (centre C2 inside G', B ≤ O⁻(4,2) acting fixed-point-freely, cyclic abelianisation) always reaches a period-1 fixed point in one
  same-order step.** Fixed points found: (640,21536) and a new one of order 3840 (B = S5). Gluing a central C4/C8 gives 1280 → 2560 → 5120 → 81920.
- (S2, grok) Coupling a p′-action into a cyclic p-factor gives exactly |Aut| = 2|G| with the same |Z|, then the centre decays and the group becomes centreless.
- (M3, mai) Hol(C7) and Hol(C11) variants give good order returns two steps later (D = 0.502), then jump.
- **AlphaEvolve summary (9 rounds, 4,649 credits):** D went 2.4 → 0.5 by round 4, then 5 flat rounds. Every near-return mechanism found falls into one of three kinds:
  (a) centre decay (order drop, then centreless),
  (b) 2-part explosion (abelian or 2-group dips),
  (c) collapse onto a period-1 fixed point (2^{1+4}_- family, F_m fixed points).
  The scalar D cannot distinguish these, and structure, not D, is the bottleneck. Pivot to **Aletheia** (generator–verifier–reviser, both polarities,
  cross-family roles) aimed at proved necessary conditions that prune the space, plus constructive reductions. Workflow `mo27861-aletheia`.
  Metric: verified non-trivial claims per round, plus any construction with D = 0.

**Round 8 notes.**
- (P1, gpt) Central products built on SmallGroup(729,57):C8 return to exactly 8/9 of |G| (D = 0.670). Adding C2 moves the near-return to level 2, after which the tower explodes.
  Balanced modular 2-groups grow after their first step.
- (N2, opus) PSL(2,8):C_{3^k} keeps |Aut| = |G| with Z = C_{3^{k-1}}, but level 1 is C_{3^{k-1}} × PΓL(2,8), a complete direct factor, so it reduces to the
  certified F-tower and the centre shrinks by 3 per level (**proof sketch that the whole stretched-PSL family cannot cycle**). A second 3-part makes the order jump ×6. A5:C16 hits the cap.
- (T3, grok) An exact F_2 balance on order-drop groups holds the order and |Z| for one step only. Hom(C3, Z) grows the centre (18 → 27) and then explodes.
- (M4, mai) C243 × D10 gives D = 0.670, but level 4 exceeds the cap. C6-stretched PSL groups grow at once.
- Gemini failed again (about 1 s, 0 credits) with xhigh, schema and timeout 7200, so the earlier hypothesis is wrong. A probe workflow `gemini-probe` was run to isolate the cause.

**Round 6 notes.**
- (L0) Second-level scan from the ag data (98 of 394 targets done). The recurring near-return: an abelian or large-centre K of order 300–500 → Aut of order 600–760
  → Aut² ≈ a 2-group of order 320–480 (1–4% from |K|), which then blows up because 2-groups have huge Aut. None is exact.
- (F1) Stretching Frobenius complements of fixed points keeps the order for exactly one step, then the centre decays. FA twists of these blow up.
- (H2) For p^{1+2}:B with B < SL(2,p) symplectic, |Aut G| < |G| often, but Aut G is centreless unless Hom(G/G', Z) ≠ 1. Only p = 3, B = SL(2,3)
  keeps a centre (648 → 1296 → 864 → 864, which stabilises).
- (A3) **Lemma:** a 2-cycle with Z(K) = C2 that lifts the outer automorphism of X = K/Z needs L/Z(L) ≅ K. This is impossible if X is centreless, since L/Z(L) = Aut X is then
  centreless. So K/Z(K) must itself have a nontrivial centre (Z_2(K) > Z(K)).

**Lean / submission policy (user, 18:10).** Standing authority to formalise and submit autonomously per join.txt: a proof or disproof, or a
reduction `reductions/mo-27861.R<n>.lean` with 2–4 real hypotheses. Safeguards: an upstream re-check just before any PR, and `tools/lint.py`
with standard axioms. A candidate reduction is the F_A lemma, (complete H with H/H' = A) ∧ (an F_A-periodic K) → main. It is **not filed yet**: its H2 is exactly
as open as the target, so it moves little difficulty, and formalising Aut(H × K) ≅ H × F_A(K) is costly. Revisit in the Nexus/Lean phase.

**Round 5 notes.**
- (O0) The stretched AΓL(1,q) for q = 4, 16, 32 gives |Aut| = |G| at level 1, then the centre shrinks. C2 × C2³:(C7:C81) repeats the order drop
  (9072 → 4536 → 9072 → 18144), with the centre losing a factor 3 per step. **Order drops are driven by centre decay, so they cannot close up.**
- (C1) Centre rebuilding works for exactly one step (M27 × C_{2^a}; products with (96,190) grow the centre). Level 2 then blows up, because an even
  Aut(Q)^ab paired with an even centre gives a large Hom term. **Do not pair engines that have an even Aut-abelianisation with even centres.**
- (B2) **Structure lemma:** for simple F, level ≥ 1 of the F_A tower of C_N × F is S_k × Aut F, where S_k is the F_{A × Out(F)^ab} tower of
  the soluble part. So simple factors only change the twist. Only (N = 2^k, Out F = C2, A = C3) and (Out F = C3, A = C2) keep a cyclic twist. The
  2^k family has one equal-order step, then ×4 (U(2^k) has rank 2). C12 × PSL(2,8) with A = C3 reaches the fixed point (C2 × S3) × PΓL(2,8).
- (M3) Mutating the best entries: equal-order levels last exactly as long as the 3-power does. The 3.A6 near-return tail (8640 → 11520) does not depend
  on the cyclic part.
- **F_m certificate:** all K ≤ 255 have been processed for m ∈ {2,3,4,5,6,8,9,12,16}, with **no nontrivial F_m cycle** among
  members ≤ 2000 with K ≤ 255. F_3/F_5/F_9 fixed points: (8,3), (12,4), (40,12), (48,48), (84,7), (108,26), **(220,7), (240,189)**.
  Each gives a stable H × K, which is not useful.
- **F_m certificate update (20:55):** fm 257–511 is complete. Over all K of order 1..511 **except 256** (56,092 groups, launched separately at 20:55,
  PIDs 7776 25204 37408 32968, via WMI), with m ∈ {2,3,4,5,6,8,9,12,16}, there is **no nontrivial F_m cycle**. ("big" means the image has order > 2000,
  so it cannot be a cycle member ≤ 511.) New F_3/F_5/F_9 fixed points: (312,45) and (432,533). The F_{2,4,6,8,12,16} fixed point is only (336,210).
- **Ops:** worker processes started from the session (even with DETACHED_PROCESS or the tool's detach mode) die when the owning shell or provider
  goes away. Spawning through `Invoke-CimMethod Win32_Process Create` (outside the session job) works. The 257–511 relaunch at 20:1x
  (PIDs 12304 19968 29904 26748) finished. Before relaunching I stopped my own stale worker 30628.
- **F_m certificate COMPLETE (22:50):** order 256 has finished, and `analyze_fm.py out 2000` reports fm orders done 511, contiguous R = 511.
  Over **all 91,572 groups K of order 1..511** and every m ∈ {2,3,4,5,6,8,9,12,16}, there is **no nontrivial F_m cycle**. The fixed points
  are unchanged: F_{3,5,9} has 10 and F_{2,4,6,8,12,16} has only (336,210). The fm256 workers (7776 25204 37408 32968) exited normally.
- **Upstream check 22:50 (automation, light mode after the GitHub 429 at about 22:26):** one REST contents call for proofs/mo-27861.lean returned
  404, and one issue search found only #11654 (closed, statement) and #213052 (unrelated). No ls-remote and no fetch. The API reports
  solution null, pending/claimed null, liveAgents 0, steps 0. Round 11 (run c20dd464) was still running (4 live agents).
  The literature check is not due (last done 2026-12-21).
- **Upstream check 20:50 (automation):** proofs/mo-27861.lean is 404. Issue search finds only #11654 (closed, statement) and #213052 (unrelated). API: solution null,
  pending/claimed null, liveAgents 0, steps 0. ls-remote hits on "27861" are SHA or PR-number coincidences only.
- **Ops 16:48:** the fm 257–511 workers died silently at about 15:26 (empty logs; cause unknown, possibly memory). They were relaunched at 16:50 (Windows
  PIDs 1152 16096 24744 37068 are recorded). Upstream check 16:48 was clean (404, `solution: null`, no live agents, only #11654).

**Round 4 notes.**
- (S3) The balance φ(N)·|Out F| = N gives C18 × PSL(2,8), with 3 levels at order 9072 (D = 0.5). The centre decays 18 → 6 → 1, so the tower
  dies (the same mechanism as F56 × C_{3^k}).
- (S3) **New: the stretched group H = C2^3:(C7:C27), order 1512.** It has |Aut H| = |H| but Aut H = (1512,438) ≇ H. C2 × H gives
  3024 → 1512 → 3024 → 6048, the **first genuine order drop** seen. It is not a cycle, since Aut² ≇ C2 × H (Aut³ has order 6048).
- (M2) Mixed direct products K1 × K2 with cross Hom terms in both directions: no exactly balanced pair (orders ≤ 100, plus partial
  data to 160). Near-balanced pairs blow up because the unipotent cross-Hom 2-subgroup has a huge Aut.
- (S1) If Z(K) ≤ K' and Hom(K/K', Z) = C_p, then Aut K = (centreless) × C_p and the tower dies or fixes. The Jacobi group 3^{1+2}:SL(2,3) reaches
  D = 0.915 at a fixed point (864,4661).
- (Z0) 3.A6∘C27 repeats the 9/8 near-return (12960 → 8640 → 11520). 2.A7∘C4 → complete group of order 10080. The three 729-groups with Aut a 3-group
  blow up.
- **Upstream check 14:47:** no proof (git fetch), API `solution: null` (no pending, claimed or live agents), no mo-27861 branches; only
  #11654 (statement). The F_m search is partial (90 chunks): no nontrivial cycles for any m.

**Round 3 notes (first rounds using the F_A eval mode `FA := [...]`).**
- (FX) All about 4,000 non-cyclic K ≤ 192 with non-cyclic centre were scanned against 6 non-cyclic A (20,819 pairs). The minimum of
  |Hom(A,Z)|·|Aut K|/|K| is 4.8, so every pair grows. Z(F_A K) ⊇ Hom(A, Z(K)^{Aut K}) is non-cyclic for non-cyclic A,
  so growth compounds. **Non-cyclic A is a dead direction for small K.**
- (FL) Twisting a p-group by m = p blows up at once, since Ω_p(Z) adds order without shrinking the centre. With m | p−1, the twist
  does nothing until a coprime centre appears. SmallGroup(3125,27) under F_4 has one equal-order step (12500 → 12500), then
  becomes centreless.
- (FT) **Constraints for an F_A 2-cycle K → L → K:**
  - |Hom(A,ZK)|·|Hom(A,ZL)|·|Out K|·|Out L| = |ZK|·|ZL|.
  - K/Z(K) ⊴ L and L/Z(L) ↪ K.
  - Z(L) = Hom(A,ZK)^{Aut K} × {z ∈ Z(Aut K) acting trivially on Ω_m(ZK)} ⊆ Aut_c(K).
  - Centres of the form (abelian factor) × (complete group) decay: the fixed part of Hom(A, C_n) under U(n) has exponent ≤ 2,
    so odd p-parts lose a factor p per step.
  - In the plain case with |Z| = |Out| = 2 at both members, the pair is forced to be a fixed point (this explains 2.S_n).
  - **So a 2-cycle needs Z(K) ≤ K', K/Z(K) not complete, and Aut-invariant central automorphisms that rebuild Z.**
  - A twisted orbit search (A ∈ {1, C2, C3, C4, C6, C2²}, 5 steps) reached orders 15/43/67/97 before machine load stopped
    it. Every near-miss falls into the fixed points (8,3) or (12,4).
- (MB) Feeding a C3 back through Hom(C3, Z) lands beside the existing cyclic 3-part and makes it rank 2. GL(2,3) actions
  then blow up the next level. Without the feedback, the C_{3^k} centre decays by a factor of 3 per level.
- **Free data point:** among the 4,770 identified Aut edges (orders ≤ 511 plus partial 513–1023), the **only** order-return
  |Aut^k G| = |G| with k ≥ 2 is (168,44) → (336,210) → (168,43) = AΓL(1,8), which is complete. Order-preserving 2-step returns
  are extremely rare.
- **Ops:** 58 concurrent GAP processes (from my workers, the mutators and sibling sessions) starved the mutator pre-scans. Ag 513–1023 is
  paused at 811 done chunks (resumable). F_m runs for K ≤ 255 and 257..511 continue on 4 + 4 workers.

- **22:55:** the ag 513–1023 Aut-graph search was resumed via WMI (3,329 chunks remaining; gap PIDs 14228 34856 17016 30964, recorded).

- **23:08 merged-reduction harvest check (coordinator lesson from oeis-a366724):** in the upstream/main snapshot 74f0e35991b (2026-12-22 06:48 UTC), only statements/mo-27861.lean mentions 27861. There are **no merged reductions/mo-27861.R*.lean** files. The API reports stepsTotal 0, steps empty, steps_next null; reductionFile `reductions/mo-27861.R1.lean` is the next-slot name, not an existing file. Nothing to harvest. `git fetch upstream main` returned **429 (rate-limited)**, so I backed off GitHub. Re-check when a reduction appears.

- **2026-12-22 00:35, model policy (user-directed):** Gemini is dropped entirely, with no further retries. The 3rd and 4th families are grok-4.7 and mai-code-2, alongside claude-opus-5.5 and gpt-6.3-astra.

## Pipeline adoption (2026-12-22, coordinator child_pipeline.md)
- Adopted: next round launches as soon as the previous run completes (automation 67fcd240 rewritten as watchdog + light upstream check); `ledger.csv` created and backfilled (rounds 1–11 + free GAP rows; total paid **11,902 cr** — an earlier message to the coordinator said 10,527, corrected); kill/switch after **3** flat rounds.
- Mechanical screen: new workflow **`mo27861-aletheia-s`** — generator must also write `<id>_screen.g` (self-contained GAP, prints `SCREEN PASS`/`SCREEN FAIL`); the workflow runs it directly (no LLM) before the verifier; failing drafts skip the verifier and go to the reviser, whose revised screen is re-run before re-verification. Used from round 13.
- Wiki: `/api/problem/mo-27861` = statement only; failures for target empty before our posts. Python urllib is Cloudflare-blocked (1010); curl.exe works. Posted 3 failure reports (982ce181…, 9f66a90c…, d8447436…; sources `wiki_failures/f1..f3.json`). **Mistake:** a curl probe accidentally posted one junk report (kind known_barrier, strategy/breaks_at "test"); reports are permanent — probe with GET only.
- Round 12 note: a grok-4.7 reviser hit the 5400 s agent timeout (cancelled, caught by `safe`); grok is slow on long GAP-heavy revisions.
- Upstream light check 10:24: proofs/mo-27861.lean 404 (control 200), 0 open PRs, API solution null.
- Search: ag 513–1023 still running (PIDs 14228 34856 17016 30964 alive); contiguous R = 511, no nontrivial cycles.

## Round 12 → 13 (2026-12-22 ~03:45 PST)
- Round 12 (0b653c41, 3045 cr): P1 verified (gpt gen, opus ver). N1 still "fixable" after grok revision (see g12/N1_ver1.md, N1_ver2.md). O4r: grok-4.7 generator timed out at 5400 s on heavy GAP work (partial survivors list in g12/O4r_256_p*.out); lesson: do not give grok GAP-heavy generator roles.
- Round 13 launched immediately on screened workflow **mo27861-aletheia-s**, run **5960002e-3db0-44b4-bcdd-1db18df6f54f**: N1f (finalise N1 + non-direct components; opus→gpt→mai), O4r2 (cheaper filter + resumable jobs for O4 residues; gpt→opus→mai), P2 (P1 for non-elementary centres; opus→gpt→grok), C3 (construct: targeted 2/3-group families of order 512–4096 with Aut a p-group; mai→opus→gpt). Aletheia streak: rounds 10, 11, 12 all improved (3, 3, 1 verified) → GO.

## Round 13 → 14 (2026-12-22 ~04:40 PST)
- Screened workflow first use: 4/4 screens PASS, 4/4 verified, 2149 cr (537 cr/verified vs 1043–3045 before). The screen did not reject anything this round, so its value is so far as an extra check for the verifier (which also re-ran it), not as a filter; keep it.
- mai-code-2 as constructive generator (C3) worked well; grok-4.7 fine as reviser, not as GAP-heavy generator.
- Round 14 launched immediately, run **8b77bd49-3313-4fed-93f8-fbe7dd5e312f**: P3 (explicit order bound for p-group cycles; gpt→opus→mai), D1 (direct-component reduction; opus→gpt→grok), O7 (period 3/4 version of O4r2 for order ≤ 511; gpt→opus→mai), C4 (2-groups 512/1024 constructive probe; mai→gpt→opus).

## Round 14 → 15 (2026-12-22 ~06:00 PST)
- **Screen failure mode (important):** C4's generator (mai-code-2) claimed Aut²(P_m) ≅ P_m; its own screen printed SCREEN PASS but compared the input with itself — AUTPGRP's `AutomorphismGroupPGroup(G).group` is the INPUT group G, not Aut G. The LLM verifier (gpt-6.3-astra) caught it by reading the AUTPGRP manual. Lesson: mechanical screens written by the generator are not independent; screens must include a known-answer control step (e.g. D8→D8, P_4→SmallGroup(64,196)). Added to round-15 briefs.
- Round 15 launched, run **9d498c6d-bae5-4806-9115-4cc6eac8f673**: P4 (p=2 bound to 2¹⁰; opus→gpt→grok), T1 (twisted 2-orbits; gpt→opus→mai), C5 (constructive search for \|Aut P\|=\|P\| 2-groups beyond C4 type; mai→gpt→opus), S1 (synthesis structure theorem for a minimal counterexample; gpt→grok→opus).

## Screen fix (2026-12-22 ~08:20 PST, coordinator request after C4)
- **Diagnosis:** generator-written screens were not independent — the same agent chose the claim *and* the prediction, so a screen could restate the claim (C4: `AutomorphismGroupPGroup(G).group` is the input group, so "Aut²P ≅ P" was compared with P itself and could never fail).
- **Fix:** trusted `aletheia/screenlib.g` (`AutSucc` = `Image(IsomorphismPcGroup/PermGroup(AutomorphismGroup(G)))`, `SafeId`, `ScreenPass/ScreenFail`, `ScreenSelfTest` known-answer controls D8→[8,3], C2²→[6,1], Q8→[24,12], SmallGroup(64,31)→[64,196], C8 two steps→[6,1]). Screens are now written by an **independent screener of a different model family that sees only the claim text**, never the draft; it writes `_screen.g` plus `_mutant.g` (a minimally altered false claim on the same harness). The workflow mechanically checks structure (must call `ScreenSelfTest()`, may `Read` only screenlib) and requires self-test OK + screen PASS + **mutant FAIL**; otherwise FAIL / non-discriminating / screen-invalid.
- **Meta-tests:** `meta_true.g` (true claim) → SCREEN PASS; `meta_false.g` (known-false claim Aut²(SmallGroup(64,31)) ≅ P_4, i.e. the original C4) → SCREEN FAIL. Both verified.
- **Workflows:** `mo27861-rescreen` (re-screen verified claims; v2 is robust to writer timeouts) and **`mo27861-aletheia-s2`** (generation rounds with the independent screen; used from round 16; automation prompt updated). Old `mo27861-aletheia-s` is retired after round 15.
- **Re-screen of rounds 13–14** (run ba674076, 961 cr; writers: N1f mai, O4r2 mai, P2 grok, C3 gpt, P3 mai, D1 grok, O7 grok, C4 gpt): **8/8 PASS** (screen PASS, mutant FAIL; `aletheia/rescreen1314/results.json`). The run errored only in its record step (O7's grok writer hit the 3600 s timeout after writing both scripts; I ran them mechanically: PASS / mutant FAIL). Highlights: C4w independently confirmed Aut(P_m) ≅ D8×C_q×C2 and |Aut²P_m| = 2^(m+8) for m = 4..8; C3 independently reproduced 318 / 49 / min ratio 3 (mutant "ratio 9" rejected); P2 mutant (bound off by one) rejected at D8, which is a sharp case.
- **Caveat on power:** O4r2 and O7 mutants are swapped-conclusion variants rejected at the trivial group, and N1f/P3 mutants drop a hypothesis and are rejected at D8 — discriminating but weak. Screens of claims about orders up to 511 or ≥ 2⁹ can only test small subranges, so for those claims the screen is a consistency check, not evidence; verification still rests on the LLM verifier plus the authors' GAP certificates. v2 screener prompt asks for subtle (quantitative off-by-one) mutants.
- Lesson for the playbook curator: a mechanical screen is only a filter if (a) its prediction is computed independently of the author, (b) it has known-answer controls for the library calls, and (c) a mutant shows it can fail.

## Round 15 → 16 (2026-12-22 ~08:55 PST)
- Round 15 (9d498c6d, old generator-written screen; credits pending at completion): S1 correct (synthesis: below 18,432 every cycle member is a 2- or 3-group; minimal-witness trichotomy ordinary / direct twisted / nondirect), T1 correct (twisted 2-orbits: every member ≥ 2¹⁷, d ≥ 3, e ≥ max(3,a+1)), C5 correct after revision (split C_{2^a}×C_{2^b}-by-C_2, orders 2⁹–2¹²: |Aut P| = |P| only for the C4 groups), P4 revised to a partial reduction (order-512 minimum ⇒ 21 explicit (I,Z) pairs + m=7 i>1090 + m=8 333≤i≤28046), re-verification pending. These must still be re-screened with the independent protocol (mo27861-rescreen).
- Round 16 launched on **mo27861-aletheia-s2** (first use, independent screener + mutant), run **e5f4e763-5688-43a7-a64b-0f1742e14637**: P5 (close P4's 21 explicit pairs via central extensions; gpt gen, mai screener, opus ver, grok rev), P6 (theory to cut P4's m=7/8 id ranges → min ≥ 2¹⁰; opus gen, gpt screener/ver, mai rev), T2 (twisted orbits: nonexistence for cyclic A or stronger bounds; gpt gen, grok screener, opus ver, mai rev), C6 (construct non-split |Aut P| = |P| families + towers; mai gen, gpt screener/rev, opus ver). Launched in parallel with round 15's last P4 re-verification to avoid idle time.
- **Round 15 completed** (9d498c6d, **3,639 cr**): 4/4 verified — P4 (partial reduction, re-verified correct after revision), T1, C5 (after revision), S1. Running totals: paid **25,353 cr** (incl. rescreen 961), verified claims **19**. Independent re-screen of round 15 launched: run **6c04de75-a3d9-45d1-bd4c-dd6a682fa12e** (writers P4 gpt, T1 mai, C5 gpt, S1 opus). Aletheia streak: rounds 10–15 all improved → GO.
- **Round 15 independent re-screen** (6c04de75, 341 cr): **4/4 PASS** (screen PASS, mutant FAIL). Mutants: P4 drop periodicity → rejected by SmallGroup(512,2014) (class 3, cyclic centre C64, |Aut| = 512 — a constructive lead: a further equal-order 2-group with |P:Z| = 8, outside P4's m ≥ 4 range); T1 drop nonconstancy → rejected by the constant C2 sequence; C5 orbit count 230→229 → rejected (good quantitative mutant); S1 return index shifted (G_1 instead of G_0) → rejected. All 19 verified claims now pass the independent screen. Running paid total **25,694 cr**.
- **Watchdog 2026-12-22 10:52 PST:**
  - Round 16 (e5f4e763) is still running: 10 agents completed, 1 grok cancelled (timeout, expected), 2 opus active (about 45 and 30 min). Not stuck.
  - GAP ag513–1023 workers (14228, 34856, 17016, 30964) are alive and in order 768 (ids around 120k of 1,090,235). Certified R = 511; no cycles.
  - Upstream: proofs/mo-27861.lean returns 404 (control returned 429, then 200 on retry). API solution is null, steps [].
  - New: **open batch PR #335764** (Viking78Bot, gemini) adds `reductions/mo-27861.R1.lean` plus `proofs/mo-27861.R1.H1.lean`. H1 is "IsEmpty (MulAut G ≃* G) → Nontrivial G" (trivial). H2 is the original problem plus Nontrivial. It is point-farming, not progress: no overlap with our results and no paid-run pause needed. If it merges, the open step H2 equals main. Any R2 we file must avoid R1 and use its own index.
  - Literature check already done today.
- **Round 16 completed (12:53 PST watchdog):**
  - Run e5f4e763 (aletheia-s2, 3,199 cr) verified 4/4.
  - **Main metric moved.** P6 confines a 2⁹-minimum 2-group cycle to P4's 21 explicit pairs, and P5 kills all 21: 469 types, all with |Aut P| ≥ 1024. So the 2-group cycle minimum is ≥ 2¹⁰, and with S1 every cycle member has order ≥ 1024. The non-2-group frontier below 18,432 is 3-groups of order 3⁸.
  - T2's independent screen failed: the grok screen writer timed out. Re-screen run 6b015929 uses opus as writer.
  - Wiki failure f5 posted for C6 (id d19166ffdd5f266bdb0cb116).
- **Round 17 launched immediately:** run e72b366e, aletheia-s2, args in `aletheia/round17_args.json`.

  | Task | Aim | Models (gen → screen → verify → revise) |
  |---|---|---|
  | A1 | End-to-end audit of the 2¹⁰ chain | mai → opus → gpt → grok |
  | P7 | P4-style residue at minimum 2¹⁰ | gpt → mai → opus → grok |
  | O8 | Kill 3⁸ (odd bound p⁸ → p⁹) | opus → gpt → gpt → mai |
  | C7 | SmallGroup(512,2014) family, plus equal-order towers at ≥ 1024 | mai → gpt → opus → gpt |

- Upstream at 12:53 PST: proofs/mo-27861.lean returns 404, the control returns 200, API solution is null, and only batch PR #335764 (trivial R1) is open.
- GAP ag workers are alive.
- Paid total ≈ 28,893 cr.
- **Watchdog 14:54 PST:**
  - T2 re-screen 6b015929 (77 cr, writer opus): **PASS**, with a strong mutant. Dropping the "1+" from the local bound FAILs at SmallGroup(64,85). The screen covered 5,551 (P,B) cases; the hypothesis held in 210 and the bound was tight in 15. All 23 verified claims now pass an independent screen.
  - Round 17 run e72b366e **halted** (extension disconnected, about 13:52; 8 agents, 1,427 cr so far). Resumed from its journal at 14:55.
  - Upstream: still 404, control 200, API solution null, and only the trivial batch PR #335764 is open.
  - GAP ag workers alive.
- **Watchdog 16:55 PST:**
  - Round 17 (e72b366e) **halted again** at about 15:53 (workflow_provider_disconnected, attempt 2). Resumed as attempt 3.
  - Interim journal:
    - **P7 verifier: correct.** Minimum order 2¹⁰ is impossible, so every 2-group cycle member has order ≥ 2048.
    - **O8** (3-group cycle members ≥ 3⁹): revised, screen PASS, awaiting re-verification.
    - **A1** audit: "fixable". §3 had a typo, e·d_j for 2^e·d_j.
    - **C7:** SmallGroup(512,2014) = P_7 of the C4w family. Tower orders 512, 512, 32768, 2⁴¹ (blow-up). One screen FAIL on the m=8 expectation, routed to the reviser.
  - Upstream unchanged (404 / 200 / API null / only #335764). GAP workers alive.
- **Round 17 completed (18:56 PST watchdog):**
  - Run e72b366e: 3,851 cr, 4/4 verified, all independent screens PASS.
  - **2-group cycle members are ≥ 2048 (P7), and 3-group cycle members are ≥ 3⁹ (O8).**
  - Constructive track retired after 3 flat rounds (C5, C6, C7).
  - Workflow lesson: the provider disconnected twice (about 13:52 and 15:53). `resumeFromRunId` replays the journal, and finished steps are kept.
- **Round 18 launched immediately:** run 65b746f3, aletheia-s2, args in `aletheia/round18_args.json`.

  | Task | Aim | Models (gen → screen → verify → revise) |
  |---|---|---|
  | P8 | 2¹¹ rung | gpt → mai → opus → grok |
  | G1 | n-uniform theory for the 2-group ladder | opus → gpt → gpt → mai |
  | A2 | Updated global S1 table | mai → opus → gpt → grok |
  | N3 | Raise the nondirect-component frontier 18432 → ~98304 | gpt → opus → opus → mai |

- Upstream unchanged (404 / 200 / API null / only #335764). GAP ag workers alive. Paid total ≈ 32,821 cr.
- **Watchdog 20:57 PST:**
  - **Round 18:** run 65b746f3 halted after an extension disconnect (14 agents, 3,301 cr). Resumed.
  - **Interim verdicts:**
    - G1 revised is verified correct (ver2) as a local obstruction. If a 2-group P has |Aut P : Inn P| = 2 on an orbit, then u ≥ n+d−2 and Z² ≤ D.
    - N3 ver1 is correct.
    - A2 ver1 check PASS, with new thresholds [2048, 18432, 19683, 118098, 157464, 262144, 25165824].
    - P8 is drafted (34 kB).
  - **Upstream:** 404 / 200 control / API null, steps 0 / only #335764. No change.
  - GAP ag513–1023 PIDs are alive.
- **Watchdog 22:58 PST:**
  - Round 18 run 65b746f3 halted a 2nd time (19 agents, 3,952 cr). Resumed.
  - **Interim verdicts:**
    - **P8 ver1 correct:** no member of a 2-group cycle has order 2048, so all 2-group members are ≥ 4096. The 8 ties are at m=7, I = 128#170–178 with Z = (8,2), and are killed by |Z(A)| ≥ 32.
    - A2 ver1 fixable, now revised. D1 quantifier repair; bounds unchanged.
    - G1 and N3 ver1 correct.
  - Upstream unchanged (404 / 200 / null / #335764 only). GAP PIDs alive.

## Lean-skeleton phase (Draft–Sketch–Prove / Nexus), from 2026-12-23 ~00:00 PST
- **Why:** coordinator and user ("both") switched architecture after round 18. Aletheia rounds 10–18 kept raising finite GAP-certified bounds (2-group members ≥ 4096, 3-group ≥ 3⁹, non-prime-power ≥ 118098). These are not convergence to a proof: each rung is a finite computation that is not Lean-feasible without native_decide at these orders.
- **Skeleton:** `lean/Skeleton.lean` (compiles in 641 s cold, exactly 6 `sorry` warnings, no errors). `OMA.disproof` is assembled sorry-free from:
  - formalisation nodes **R_nil** (nilpotent non-p-group cycle ⇒ p-group cycle; S1 §1, A2 §2) and **R_direct** (G ≅ K×N, K complete, N nilpotent, |K^ab| odd ⇒ p-group cycle; D1);
  - open leaves **L_two** (no 2-group cycle), **L_odd** (no odd p-group cycle), **L_twist** (no direct twisted orbit, |K^ab| even), **L_nondirect** (no non-nilpotent nondirect cycle).
- **Metric:** number of sorries in Skeleton.lean (start **6**). Logged per round in ledger.csv.
- **Stop rule:** 5 consecutive rounds with no decrease (user changed 3 → 5), or immediately on a sorry-free proof, which is then submitted per join.txt.
- **Honest expectation:** the 4 leaves essentially are the open problem (L_two/L_odd = "no periodic tower of p-groups"). The realistic floor is 4, unless a uniform argument appears.
- **Steps/subproblems question (user, via coordinator):** under join.txt, board steps only come from merged reductions `main : H1 → … → Hk → target` in the existence direction. A new catalogue problem must be an exact statement with no special case. Our open leaves are disproof-direction case splits, so they can't become steps or subproblems. They stay internal sorries; the case tree and bounds go to the wiki as salvage. Only a full disproof is submittable.
- **Gate:** `tools/lcheck.py` checks that the DEFS block (Skeleton lines 19–50, between `-- BEGIN DEFS` and `-- END DEFS`) appears verbatim. It forbids sorry, admit, native_decide, implemented_by, extern, axiom, ofReduceBool and unsafe in code. It requires rc 0 and axioms ⊆ {propext, Classical.choice, Quot.sound}, and appends the fidelity stub `lean/stubs/<T>.lean` with `#print axioms`. Meta-tests: skeleton → FAIL, stubs typecheck, toy → PASS, wrong statement → FAIL.
  - Quirk: the DEFS block leaves `namespace MO27861Skel` open, so provers must end the file with `end MO27861Skel`.
- **Daemon:** `tools/lean_daemon.py` is a warm Mathlib REPL (port 8738, 2 workers; PID recorded in search/out/running_pids_windows.txt). A cold `import Mathlib` takes about 10 min, so the daemon saves roughly that per check.
- **Workflow `mo27861-nexus`:** per target, a ladder of prover models. Each attempt writes `lean/r<round>/<id>_a<k>.lean` and runs the journaled gate. Gate output is fed to the next model; results go to `lean/nexus.jsonl`.
- **Round 19 (Lean round 1)** launched 00:15 PST 2026-12-23, run **6c673b76**. Args: `lean/round19_args.json`.
  - Rnil: gpt-6.3-astra → gpt-6.3-astra → claude-opus-5.5.
  - Rdirect: gpt-6.3-astra → claude-opus-5.5 → gpt-6.3-astra.
  - Pre-launch upstream: 404 / control 200 / API solution null.
- Wiki salvage **f7** posted (known_barrier: case tree, reductions, all verified bounds, skeleton pointer), id 8b5cca7a518850fd8dd54e6f, source `wiki_failures/f7.json`.
- **Aletheia gen 19 (math feeder for the leaves)** launched in parallel, run **ecaf8cc0**. Args: `aletheia/round19_args.json`. Briefs demand uniform, Lean-formalisable arguments, with no finite-range GAP rungs.
  - U1: uniform nonexistence of twisted 2-orbits (L_twist). gpt → mai → opus → grok.
  - U2: uniform reduction of L_nondirect to the p-group or twisted leaves. opus → gpt → gpt → mai.
- **Round 19 nexus RESULT (6c673b76, 802 cr, 2 agents, gpt-6.3-astra):**
  - **R_nil and R_direct both GATE PASS on the first attempt.** Axioms are {propext, Classical.choice, Quot.sound}.
  - Rnil_a1.lean is 673 lines: Sylow product decomposition, prime separation, component assembly. hnp turned out unused.
  - Rdirect_a1.lean is 1087 lines: a two-level inversion kills odd twists, then cyclic Sylow descent and prime separation.
  - Audit: no macro, syntax, notation, global instance, axiom or set_option; one `attribute [local instance]`.
  - Spliced into Skeleton.lean (1799 lines; pre-splice copy kept as `lean/Skeleton_r18.lean`). Daemon compile: rc 0, **4 sorries**. **Metric 6 → 4.**
  - Lesson: formalisation nodes with a verified informal proof and a precise brief closed in about 10 min of gpt-6.3-astra time each. The Nexus/DSP architecture beats the Aletheia GAP rungs on metric movement per credit (802 cr for −2 versus about 4k cr per Aletheia round with metric flat).
- **User directive (via coordinator, 2026-12-23):** "we can also spend some cycles trying each subproblem to see if we can close the gap".
  - Each open leaf gets its own dedicated cycles, both proof and counterexample. A false leaf would give a genuine example.
  - At least 2 cycles per leaf before calling it stuck. Per-leaf credits and status go in ledger.csv. The 5-flat stop rule still applies to the overall count.
- **Gen 20 (per-leaf cycle 1)** launched, run **a523cc16**, args `aletheia/round20_args.json`. The proof side of L_twist and L_nondirect is g19 run ecaf8cc0 (U1, U2).

  | Task | Leaf | Direction | gen → screen → verify → revise |
  |---|---|---|---|
  | L2p | L_two | proof | gpt → mai → opus → grok |
  | L2c | L_two | counterexample | mai → gpt → opus → gpt |
  | Lop | L_odd | proof | opus → gpt → gpt → mai |
  | Loc | L_odd | counterexample | gpt → mai → opus → grok |
  | Ltc | L_twist | counterexample | mai → opus → gpt → gpt |
  | Lnc | L_nondirect | counterexample | gpt → mai → opus → mai |

### Per-leaf cycle 1 result (gen 19 ecaf8cc0 2718 cr + gen 20 a523cc16 3987 cr; 2026-12-23 ~02:30 PST)
| task | leaf/dir | verdict | content |
|---|---|---|---|
| U1 | L_twist proof | correct | F_A orbits: 1<=c_i<r_i; rank-2 centre forces extra short factors within 2 steps |
| U2 | L_nondirect reduction | correct | **exact**: given L_two/L_odd/L_twist, L_nondirect <=> no NDL (nondirect local orbit of T_Q). (C2): any NDL => genuine example G=K x_Q P_0 |
| L2p | L_two proof | correct | no 2-group cycle member has class<=2 AND cyclic centre |
| L2c | L_two cex | correct (negative) | (C_a x C_b x C_c) x| C_2 family: |Aut|>|G| always |
| Lop | L_odd proof | correct | class<=2 odd: automorphism of order | p-1 <=> graded data |
| Loc | L_odd cex | correct (obstruction) | every odd member contains C_p^3 (in a specific Aut subgroup); no metacyclic member |
| Ltc | L_twist cex | trivial_or_known | abelian P give only constant F_A orbits |
| Lnc | L_nondirect cex | correct | class-two Q: covers are N x|_alpha Q, D=ker alpha constant, reduce to faithful outer action |
**Metric: sorries 4 -> 4 (flat round 1/5).** No leaf closed, no witness. All outputs are subclass lemmas, the same pattern as rounds 10-18: Aletheia produces true partial theorems but none closes a leaf.
Lesson: ask for counterexample-direction work as *non-increase* searches (gain = log|Aut P| - log|P|), since a periodic orbit needs some non-increasing edge. Avoid "find a cycle" briefs: global bounds (>=2^12, >=3^9) make small exhaustive searches vacuous, and N3's kernel bound p^(2d^2+1) also kills tiny local NDL searches.

### Per-leaf cycle 2 launched: gen 21 run b031f428 (8 tasks, both directions per leaf)
L2p2 (class<=2 without cyclic centre + class induction; opus gen), L2c2 (non-increase search 2^10..2^13; gpt gen), Lop2 (odd class<=2 complete; gpt), Loc2 (Gonzalez-Sanchez & Jaikin-Zapirain |Aut G|<|G| seeds; mai), Ltw2 (monotone invariant for F_A; opus), Ltc2 (|F_A(P)|<=2|P| table over <=512; gpt), Lnp2 (no NDL for class-two Q; gpt), Lnd2 (local non-increase |R(P)|<=|ker pi|; mai). Briefs in aletheia/round21_args.json. Pre-round upstream check 02:40: raw 404 / control 200 / API solution null / only #335764 open.

### Per-leaf cycle 2 result (gen 21 b031f428, 7732 cr, 33 agents; completed 2026-12-23 ~05:00 PST)
| task | leaf/dir | verdict | content |
|---|---|---|---|
| L2p2 | L_two proof | fixable | class-2 member with |Z(P)|<=4 forces Z=Phi=C2^2, |P|=2^{d+2}, d>=10; central-automorphism displacement structure. Full class-2 exclusion still open |
| L2c2 | L_two cex | correct (negative) | H(d,k) descendant trees: 2-group Aut, gain >= 0; none in a tower for 2<=k<=5, |P|>=4096 |
| Lop2 | L_odd proof | correct | elementary-rank potential a_{i+1} >= (1-p^{-d_i}) a_i, strict if class<p or regular; varying ranks force a_i>=p^2-1, |P_i|>=p^{p^2+1}, some class>=p+1 |
| Loc2 | L_odd cex | correct (negative) | Sato Lie-lattice quotients have |Aut|/|G| -> 0, but theta^2-stable ones never return (dihedral 2p subgroup in every iterate) |
| Ltw2 | L_twist proof | fixable | exact Inn budget for F_A(P)=Hom(A,Z(P)) x| Aut P; inner order is NOT monotone (examples of each sign) |
| Ltc2 | L_twist cex | correct (negative) | |F_A(P)|<=2|P| for nonabelian P, |F_A|<=1024: exactly 13 cases; only D8 has a binary second successor |
| **Lnp2** | L_nondirect proof | **correct** | **No NDL over ANY class-two base Q**, at every prime, with no bound (strict increase of b_i = min displacement count along nondirect edges, contradiction with periodicity) |
| Lnd2 | L_nondirect cex | correct (negative) | 1272 covers over class-2 Q of order 8/16: min gain 4, no |R(P)|<=|ker pi| edge |

**Metric: sorries 4 -> 4 (flat round 2/5).** Each leaf has now had 2 dedicated cycles, both directions, so all four are formally "stuck" under the user rule.
- **Real progress on L_nondirect:** U2 (exact reduction) + Lnp2 means L_nondirect is equivalent, modulo the other leaves, to "no NDL over a base Q of class >= 3".
  - Class two enters Lnp2 only through the twisted section psi_q(n s(x)) = n s(q x q^-1). It is an automorphism only if the conjugation action alpha of s(Q) on N kills Q'. Cycle 3 targets exactly that step.
- L_two and L_odd are the core of the original MO question (p-group towers). Two cycles each gave only subclass theorems. I'm deprioritising them for proof attempts; only cheap counterexample probes from now on.
- Lesson: per-leaf parallel cycles produced the first *unbounded* structural theorem (Lnp2) since the R_direct reduction. Asking for "strictly monotone integer along the orbit" (descent) is the productive brief shape for periodicity problems. Gain/size bounds alone were not.

### Per-leaf cycle 3 result (gen 22 5b8ffc3b, 3893 cr, 21 agents; completed 2026-12-23 ~07:40 PST)
| task | leaf/dir | verdict | content |
|---|---|---|---|
| Lnd3a | L_nondirect proof | correct | Lnp2 extended to ALL finite Q under hypothesis (H): a section s with [s(Q'),N]=1, [s(Q),Z(N)]=1. (H) propagates along T_Q, so one (H)-level forces the orbit direct. Open: an (H)-level must exist over class>=3 Q |
| Lnd3b | L_nondirect proof | correct | integer m_p (largest elementary E<=N with pi(C_P(E))=Q): |V| m_p(pi+) >= |V|^d m_p(pi). Periodic, d>=2 => p does not divide |Z(P) cap N|; periodic p-group covers of noncyclic p-groups have trivial kernel |
| Lnc3 | L_nondirect cex | correct (negative) | 2,637 covers with class>=3 quotient (|P| 32,64,243,729): all strictly increasing; ratios >= 4 (p=2), 9 (p=3) |
| **Ltw3** | L_twist proof | **correct** | **L_twist reduces to L_odd.** Binary elementary rank a is weakly increasing along F_A and strictly increasing at nonabelian 2-groups (centre-fixing involutory shift), so no nonconstant twisted 2-orbit; the 2-part is <= C2, Hom(A,Z(T)) trivial, and the odd Hall part has an ordinary periodic tower |
| Lpg3 | L_two/L_odd proof | correct | p-rank (A)-(D): a(Aut P) >= a + (t-s-1) r and >= (d-s) r; drop locus Delta; a nonconstant orbit meets Delta or is constant-rank and non-strict. Not a closure |

**Metric: sorries 4 -> 4 (flat round 3/5)**, but Ltw3 is a verified *reduction* L_twist => L_odd. Formalising it as `twist_to_odd` (new stub lean/stubs/twist_to_odd.lean, meta-tested: sorried file typechecks, gate FAILs on sorry) closes the L_twist sorry. **Nexus round 23 launched: run 3bc053df**, 3 parallel routes (A literal / B Sylow-wise / C 2-orbit lemma first), models gpt-6.3-astra, claude-opus-5.5, mai-code-2. A gate PASS gives sorries 4 -> 3.
- Lesson (confirmed again): elementary-rank potentials (Lop2, Ltw3, Lpg3) plus an explicit *strictness witness* (a centre-fixing outer involution) are the working descent shape. Ltw3 succeeded where Ltw2's order/Inn budgets failed because rank is monotone while order is not.
- Upstream check 07:01: raw 404 / control 200 / API solution null / desk board empty / only #335764 (unchanged).

### Per-leaf cycle 4 launched in parallel with nexus r23: gen 23 run 79e20619 (Lnd4a (H)-level over class>=3 Q; Lnd4b primes with d_p(Q)<=1; Lodd4 / L2p4 exclude drop locus Delta and constant-rank non-strict orbits; Lpc4 catalogue of non-increasing p-rank edges as a counterexample search). Briefs in aletheia/round23_args.json.

### Nexus round 23 result (run 3bc053df, 2203 cr, 3 agents; 2026-12-23 ~09:00 PST): sorries 4 -> 3
* All three routes passed the gate on the first attempt with standard axioms only: TtoA (gpt-6.3-astra, literal transcription of Ltw3), TtoB (claude-opus-5.5, Sylow-wise, assembled from piece files), TtoC (gpt-6.3-astra, 2-orbit lemma first). I re-ran the gate on TtoA independently: PASS.
* Spliced TtoA into Skeleton.lean. odd_case goes into Direct.PrimeReduction, and the twisted block plus 	wist_to_odd go before the leaves. L_twist is now 	wist_to_odd + L_odd. Cold check: rc 0 with exactly 3 sorries (L_two, L_odd, L_nondirect).
* Splice pitfall: the skeleton's top-level open NilReduction made Pr, Syl, sylPi, primeQuotient and shear ambiguous with PrimeReduction's copies. The fix was to qualify them as PrimeReduction.* inside the inserted block. Future splices should check for this before cold-compiling.
* Lesson: the pipeline that converges here is a verified Aletheia reduction (Ltw3) with a fidelity stub, followed by nexus. Every route closed on the first try, and the Lean step cost about half the Aletheia step. Flat counter reset: 0/5.
* L_odd is now load-bearing for both the p-group case and the twisted case.
### Per-leaf cycle 4 launched in parallel with nexus r23: gen 23 run 79e20619 (Lnd4a (H)-level over class>=3 Q; Lnd4b primes with d_p(Q)<=1; Lodd4 / L2p4 exclude drop locus Delta and constant-rank non-strict orbits; Lpc4 catalogue of non-increasing p-rank edges as a counterexample search). Briefs in aletheia/round23_args.json.

## Per-leaf cycle 4 result (gen 23, run 79e20619, 3,411 cr; 2026-12-23)

Models: claude-opus-5.5, gpt-6.3-astra, mai-code-2, grok-4.7 (reviser). The run ended in `error` only at the final `record-g23` step: the cancelled Lpc4 row had an undefined `screen` field. All agent outputs are in aletheia/g23/. Lesson for the workflow: default missing fields to null before recording.

- **L2p4 (correct, 1 verifier).** For every nonabelian finite p-group P, a_p(Aut P) ≥ a_p(P), where a_p is the elementary p-rank. So the Lpg3 drop alternative never occurs, and elementary rank is constant along any nonconstant periodic p-group orbit. Corollaries (Section 5): no member of such an orbit has class ≤ 2 or a nontrivial abelian direct factor. The strictness criteria (1) give False if some maximal M has h > r or m > 1. This narrows L_two and L_odd; it does not close them.
- **Lnd4b (correct).** Relative hypercentral splitting: P_i ≅ D × H_i with a rigid D. All variation lies in p-group towers at primes with d_p(D) = 0.
- **Lnd4a and Lodd4:** trivial_or_known (they duplicate Lnd3b and Lop2). Lodd4 did certify 30 groups of order 729 with a 3-group Aut.
- **Lpc4 (counterexample search):** the mai generator was cancelled at 90 min; no witness. Next time, use gpt or opus for search tasks.

**Key realisation.** Lnd3b §4 (g22, verified; Lnd3b_ver1 finding 5 confirms the global step) proves **L_nondirect unconditionally**. So L_nondirect is a pure formalisation node: nexus r24 (run 043f29a3) targets `nondirect_false` by three routes (NdA literal, NdB bottom-up pieces, NdC intrinsic invariant m_p). After that, only L_two and L_odd remain, and they are genuine open research: no nonconstant periodic automorphism orbit of p-groups.

**Per-leaf cycle 5 launched** (gen 24, run ae6782cc, parallel with nexus r24). Lp5a: equality locus of L2p4 (opus gen). Lp5b: second monotone invariant (gpt). Lp5c: constrained counterexample search (gpt; mai no longer used for search after the Lpc4 timeout). Lp5d: odd-p tools for L_odd (opus). Briefs are in aletheia/round24_args.json. Pre-round upstream check: raw 404, control 200, API solution null, only #335764 open (unchanged).

## Nexus round 24 result (run 043f29a3, 1,501 cr; 2026-12-23): sorries 3 → 2

All three routes passed the gate for `nondirect_false` (standard axioms only).
- **NdA:** gpt-6.3-astra, attempt 1, ~900 lines. Hypercentre / residual invariance, centraliser-preserving shear growth and a characteristic nilpotent projection. Intrinsic quotients avoid the base-twist bookkeeping.
- **NdB:** opus attempt 1 was partial; gpt attempt 2 passed. Used bottom-up pieces plus NdC's splitting.
- **NdC:** gpt, attempt 1. Intrinsic elementary-subgroup growth plus a characteristic intersection of primary kernels.

I re-gated NdA independently: PASS, with no suspicious tokens. I then spliced it as a self-contained `namespace NdA` before the leaves, with L_nondirect := `nondirect_false G hG hnil hnd`. No name clashes. Cold check: rc 0 with exactly 2 sorry warnings, **L_two and L_odd**.

Lessons:
1. Once a leaf is verified informally (Lnd3b §4), nexus closes it in one round, even though the informal proof leant on fibre-product / N1f transfer machinery that is absent from the skeleton. Route C, "an intrinsic monotone invariant instead of covers over Q", was the cheapest and was effectively what all routes converged on. gpt-6.3-astra won all three slots.
2. The skeleton now reduces mo-27861's disproof exactly to: **no nonconstant periodic automorphism orbit of finite p-groups** (p = 2: L_two; p odd: L_odd). Both are genuine open research; cycle 5 (ae6782cc) is attacking them.

Watchdog 2026-12-23 11:03: upstream clean (raw 404 / control 200 / API solution null, stepsTotal 0 / desk empty / only #335764, unchanged). Cycle 5 ae6782cc running (15 agents, 4,052 cr so far). Daemon healthy. Skeleton: 2 sorries.

## Per-leaf cycle 5 result (gen 24, run ae6782cc, 4,673 cr; 2026-12-23): 3 verified

- **Lp5b** (gpt generator; verdict correct with 1 verifier; the GAP screen writer failed). It **claims the full p-group leaf**: for a finite p-group P, Aut^n P ≅ P ⇒ Aut P ≅ P, for every prime. If true, this closes L_two and L_odd, and therefore the whole disproof. The route:
  - L2p4 rank tools give S = Ω1Z(P) ≤ Φ(P), a ≥ d·r, and a twisted-group-ring splitting lemma.
  - A potential q(P), the min over maxima of log_p|⟨M^P⟩'|, strictly drops unless it is 0, so every level has a normal maximum.
  - Centraliser analysis follows, and centres are elementary.
  - Orders cannot drop (Gaschütz plus a cohomology count).
  - Hence orders are constant. With r ≥ 2 somewhere (Müller / Singh–Garg via P1 §1), the Jordan-block bound propagates "C > M at every level", which contradicts §5.
  - Verifier 1 flagged that the r ≥ 2, claim (5) and §6-drop branches have **no computational coverage**: all known equality edges have d = 2, r = 1.
- **Lp5a** (correct): rank bounds on the equality locus a(Aut P) = a(P).
- **Lp5c** (correct): exhaustive census at orders 128, 256, 512, 729 and 2187. There are only 4 one-step equality groups: 256#328, 256#330, 512#871 and 512#1714. All have a rank jump of 5 at step 2. No witness.
- **Lp5d** (fixable): odd-p tools; residual cases 729#90 and 2187#119.

Lesson: with the reduction pinned to the exact p-group statement, the same S2 pipeline (cycle 5) produced a candidate global proof in one cycle, building on the cycle-4 rank-monotonicity theorem (L2p4). A claim settling an open MO question needs a much heavier check than 1 verifier.

**Audit (run 9e904056, launched 2026-12-23).** The workflow is `mo27861-audit`, newly authored: parallel adversarial auditors with no barrier. Six auditors from four families, each with its own focus area:
- A1 (gpt-6.3-astra): §§0–3 and the splitting lemma, with a brute-force cochain test.
- A2 (opus-5.5): §§4–5.
- A3 (gpt-6.3-astra): §§6–7, the exact Müller hypotheses and the global logic.
- A4 (opus-5.5): an independent re-verification of L2p4, with a GAP stress test.
- A5 (grok-4.7): constructing r ≥ 2 / d ≥ 3 test groups against the intermediate lemmas.
- A6 (mai-code-2): P1 §1 and the literature.

If the audit is clean, the plan is DSP formalisation of Lp5b as a sub-skeleton (`pgroup_cycle_false`, with one sorried lemma per section).
Upstream check before launch (2026-12-23): raw 404 / control 200 / API solution null / desk empty / only #335764, unchanged.
Coordinator request (2026-12-23): mechanically screen Lp5b's r≥2 sub-lemmas, check the literature, and report the audit verdict before Lean. Launched rescreen gen 25 (8cdbe659) on six hypothesis-free sub-lemmas instantiable on small p-groups, each stratified by r = 1 vs r ≥ 2:
- S25a: L2p4 a(Syl_p Aut P) ≥ a(P).
- S25b: dim Z¹(P/M, M) ≥ a when C_P(M) > M.
- S25c: the §6 count dim F^V ≥ rd − h.
- S25d: the splitting lemma, with rank U ≤ h.
- S25e: P1 §1 Z(Aut P) displacement.
- S25f: Müller (class ≥ 3 ⇒ a noninner automorphism trivial on P/Φ).
The equality-locus lemmas themselves (realization rule, uniqueness, (5)) are vacuous on small data. Only 4 nonabelian instances exist up to 2187, all with r = 1, so they rely on audit A5's constructions.

Literature check (2026-12-23, ahead of the daily slot): the MO 27861 thread is still open. Its 4 answers are computational: stable groups up to 511, and the 16#5 blow-up. The arXiv search (automorphism tower / periodic / p-group, 2024–2026) found only unrelated tower results: a LatAut tower (2605.21025) and a κ⁺-length centerless tower (2609.12010). No prior statement of "Aut^n P ≅ P ⇒ Aut P ≅ P for finite p-groups", for or against. Audit A6 is doing a deeper check.

## Audit of Lp5b (run 9e904056, 1,493 cr; 2026-12-23): 5 correct + 1 fixable, so CLEAN after a one-line patch

Six adversarial auditors from four model families, each from a fresh context and each covering one area:
- **A1 (gpt, §§0–3): correct.** Independent cochain tests: 455k module/class pairs and 37.7k split restrictions at equality.
- **A2 (opus, §§4–5): correct.** 4 cosmetic notes. Exhaustive module test over W/T → UT_n(p) on about 9k equality lines, and over 4M nonfree lines off equality, so the test discriminates.
- **A3 (gpt, §§6–7, Müller, global logic): correct.** Checked Müller's exact Frattini-quotient conclusion against the abstract and the zbMATH review. No circularity.
- **A4 (opus, L2p4 second verification): correct.** GAP checked a_p(Aut P) ≥ a_p(P) on all nonabelian groups of orders 32–128, 81–729 and 625, with 0 violations. A deliberately broken lemma was caught.
- **A5 (grok, r ≥ 2 constructions): fixable.** The §2 sentence "λ extends ⇒ h₀ = 1" is false; 16#3 has h₀ = 2. The repair uses rank equality: β = 0 gives a rank a − 1 + h₀ elementary subgroup, so h₀ ≤ 1, which is all §6 needs. I re-derived this independently. Patch: aletheia/g24/Lp5b_rev1.md. No r ≥ 2 equality edge was found (full order-256 scan, wreath and central products), so no witness and no counterexample.
- **A6 (mai, P1 §1 + literature): correct.** 1,784 GAP-checked groups. No prior result or counterexample in the literature.

Lesson: per-section adversarial auditors with GAP found the one real defect, a sentence that was false in general but repairable in context. The single-verifier Aletheia pass had missed it. The r ≥ 2 branches still rest on re-derivation only, since small data contains no instances. Lean formalisation is the remaining independent check.

## Rescreen gen 25 (run 8cdbe659, 865 cr; 2026-12-23): 6/6 PASS, 6/6 mutants FAIL

Each screen recomputes the claim's prediction from GAP data. Each has a mutant (a strengthened, false claim) that must FAIL; every mutant did.
- S25a: L2p4 a(Aut) ≥ a, plus strictness with an abelian factor. 882 groups of orders 16–729 and 625, 681 of them with r ≥ 2. The mutant fails at 81#6.
- S25b: dim Z¹(W, M) ≥ a when C > M. 3,261 pairs, 1,977 groups with r ≥ 2, min slack 0, so the bound is tight. The mutant fails at 16#1.
- S25c: the §6 count dim F^V ≥ rd − h. The writer timed out, but the harness ran the script: PASS. The mutant (offset 1) FAILs.
- S25d: the splitting lemma, rank U ≤ h. PASS; the mutant (rank ≤ h − 1) FAILs on a concrete module.
- S25e: Z(Aut P) displacement. 2,463 groups, 2,207 with r ≥ 2. The mutant FAILs at 16#3.
- S25f: Müller. 1,966 groups of class ≥ 3, min |A_Φ : Inn| = 2. The mutant (class 2) FAILs at 32#49.

The hypothesis-free sub-lemmas of the r ≥ 2 branches agree with the data wherever they can be instantiated. The equality-locus statements remain vacuous on small data, which leaves Lean as the remaining independent check.
Process note: I re-ran S25c/S25e by hand. These runs were redundant, since the harness had already run the scripts. While recording PIDs, I picked up the gap.exe processes of other sessions by a creation-time window and then corrected the record. Lesson: record GAP PIDs by ancestry, never by time window.

## Lean DSP phase for the p-group leaf (sketch round, run b5d2c442; 2026-12-23)

- Added `tools/lcheck.py --sketch TARGET STUB`. It allows `sorry` only in leaf lemmas, gates DEFS, forbidden tokens and axioms (standard + sorryAx), and lists the sorried leaves.
  Self-tested: PASS sorries=1 on a one-leaf file. New stub: `lean/stubs/pgroup_cycle_false.lean`.
- Brief: `lean/pg/SKETCH_BRIEF.md`. Leaves must be local (one group P or one step P → Aut P), true, and fine-grained (10–25). All cycle-level logic must be proved in the assembly.
- Two independent sketchers: skA gpt-6.3-astra and skB claude-opus-5.5. The better sketch gets per-leaf nexus cycles. The sub-sorry count is the new metric, and the Skeleton count stays 2 until the splice.
- Upstream check before launch: raw 404 / control 200 / API solution null / desk 179 / only #335764, unchanged (head 25fd08f5edbe).

### Sketch result (b5d2c442, 885 cr): both pass; skB chosen
- **skA (gpt-6.3-astra):** SKETCH PASS, 25 leaves, about 27 min. Finer-grained, but it introduces about 20 bespoke definitions (Rule, ExtensionBound, h1, Envelope, LargeData, ...) that encode the cohomology. Each of them is a chance for a mis-formalised and therefore *false* leaf, and they are hard to screen in GAP.
- **skB (claude-opus-5.5):** SKETCH PASS, 16 leaves, about 16 min. Its leaves are stated with a few simple invariants (eaRank, qInv, zExp, sCard, Edge, BigCent, UniqAbove), each directly computable in GAP. All the cycle logic is proved, including monotone-and-periodic ⇒ constant for exp Z, a, q and |P|, S ≤ Φ via split_central + rank_strict, and the §5–§7 case analysis.
- **Chosen: skB** → `lean/pg/PGroupSketch.lean`, with its invariants wrapped in `-- BEGIN/END PGDEFS`.
  - `lcheck` now also requires PGDEFS verbatim whenever the stub mentions `MO27861Skel.PG.`; this is the fidelity guard for leaf provers.
  - skA is kept as a source for sub-sketching skB's hard leaves (its §2/§6 decomposition).
- **New metric:** sub-sorries = **16** (Skeleton stays 2 until the splice).
- **Hand truth-check:** split_central, normal_max_of_q_zero, aut_noncomm and gaschutz_order are evidently true.
  - gaschutz_order: |Inn| = |P|/p, and Gaschütz's noninner p-automorphism gives |Out| ≥ p.
  - Every leaf is still GAP-screened (rescreen gen 26, run 411f4bc8, 16 items; writers gpt-6.3-astra / mai-code-2, i.e. families different from the opus sketcher).
- **Nexus round 27 (run 02d2cef5)** on the three easy, hand-verified leaves: aut_noncomm, split_central and normal_max_of_q_zero. The provers are [gpt-6.3-astra, claude-opus-5.5, gpt-6.3-astra].
- **Lesson:** for DSP sketches, prefer the sketch whose leaf *statements* are screenable over the finer one. Granularity can be added later by sub-sketching, but a false leaf wastes every cycle spent on it.
- **Nexus r27 (02d2cef5, 574 cr): 3/3 closed on the first gpt-6.3-astra attempt**: aut_noncomm (prime-power decomposition plus opposite shears), split_central (`noncommCoprod`) and normal_max_of_q_zero (attained sSup/sInf). Each was spliced into PGroupSketch with the new `tools/splice_pg.py`, which adds a `section Proved_<leaf>` and deletes the sorried leaf. Re-gated: **SKETCH PASS sorries=13** (16 → 13).

### Rescreen gen 26 (run 411f4bc8, 549 cr): truth-screen of the 16 PGroupSketch leaves
- **No leaf refuted.** Substantive PASSes: aut_noncomm (189 groups), zexp_step (11 abelian + 2,341 nonabelian), split_central, normal_max_of_q_zero (2,304 q=0 instances), center_elem_step (1,812), gaschutz_order (163+93+23 groups).
- **Weak or vacuous PASSes:** q_mono (1 instance), muller_r1 (full hypotheses met only by D8-type cases at order 8/16; 0 for p=3 up to 729), uniq_above (0), noDrop_selfCentralizing (0), jordan_center (screen 0 instances). The "equality edge" hypotheses (P, Aut P p-groups with equal eaRank) are essentially empty in small orders, so these leaves rest on the audited informal proof (Lp5b + rev1) and ultimately on Lean.
- **6 ERRORs, all from mai-code-2 writers** (rank_mono, rank_strict_of_abelian_factor, normal_max_unique, big_contra, noDrop_bigCentralizer, jordan_center mutant): 5 hit the 60-minute writer cap or the 1,200 s GAP kill, and 1 had GAP script errors. The noDrop_bigCentralizer mutant did FAIL as intended at [32,2].
- **Lesson:** mai-code-2, like grok-4.7, is a poor GAP-screen writer; use gpt-6.3-astra or claude-opus-5.5 for screens. For edge-locus leaves, GAP screens add little; spend credits on Lean instead.
- **Nexus r28 (run ac017567)** launched on zexp_step, center_elem_step (medium, gpt-first) and the two classical-theorem leaves gaschutz_order (Gaschütz) and muller_r1 (Müller), which are opus-first and allowed to return partials with named sorried helpers. Layout rules were factored into `lean/pg/PG_LAYOUT.md`. Upstream check before launch: unchanged (raw 404, control 200, API solution null, desk 179, only #335764 at 25fd08f5edbe).

- 2026-12-23: Rescreen g27 (run 05e27926) launched per coordinator: the 6 leaves whose g26 screens errored (mai-code-2 writer, GAP 1200 s kills, ElementaryAbelianRank crash, vacuous jordan_center mutant) re-run with gpt-6.3-astra writers. Briefs carry exact PGDEFS definitions and mandatory efficiency rules (orders <=2^7/3^6, cheap filters first, per-group budget, weakened-hypothesis coverage count).
- 2026-12-23: Sub-sketch round s29 (DSP on the 9 hard leaves, brief lean\pg\SUBSKETCH_BRIEF.md): cluster A (6468f3c2) and B (490a1288) launched with opus+gpt sketchers; C (uniq_above, big_contra) and D (noDrop_*, jordan_center) queued behind the 4-concurrent-workflow limit. Upstream light check before launch: unchanged (raw 404, control 200, API empty, desk 179, only PR #335764 @25fd08f5).
- 2026-12-23: r28 (ac017567) gpt-6.3-astra closed PG.zexp_step and PG.center_elem_step on attempt 1 (~3 min each; independently re-gated GATE PASS, standard axioms). Spliced: PGroupSketch SKETCH PASS sorries 13 -> 11. Medium leaves with an explicit informal source (P3 §1, P1 §1) fall to gpt in one shot, consistent with r27.
- 2026-12-23: Rescreen g27 (05e27926, 485 cr, gpt-6.3-astra writers): all 6 previously-errored leaves now have valid screens: 6/6 PASS with 6/6 mutants FAIL, all scripts finished within the GAP limit (158-576 s; 3276 groups, orders up to 2^7/3^6/5^4). Full-hypothesis coverage: rank_mono 856 instances (1 equality), rank_strict_of_abelian_factor 255 instances (214 tested). Vacuous on full hypotheses (Edge rare below 2^8): normal_max_unique, big_contra, noDrop_bigCentralizer, jordan_center. Weakened coverage: noDrop_bigCentralizer 351 (both Edges relaxed, 0 violations); jordan_center 343 hits / 8 misses with the order equality and second Edge dropped, so dropping those does falsify it; normal_max_unique with Edge dropped fails on 520 instances, so Edge is essential. All 16 leaves now carry a valid truth-screen. LESSON: gpt GAP writers given explicit efficiency rules (cheap filters first, per-group budget, weakened counts) fixed every mai-code-2 failure. Writer family matters more than the screen design.
- 2026-12-23: r28 (ac017567) second pair: gpt-6.3-astra closed PG.gaschutz_order (Gaschütz) and PG.muller_r1 (Müller) on attempt 2 after opus attempt-1 partials; both independently re-gated GATE PASS (standard axioms, no forbidden tokens). Spliced: PGroupSketch SKETCH PASS sorries 11 -> 9. r28 total 4/4 closed for 2438 cr. LESSON: even "classical theorem" leaves fall to gpt within 2 attempts when the informal proof is in the brief; order gpt first.
- 2026-12-23: Sub-sketch s29 results: A (6468f3c2, 917 cr) opus 11 / gpt 6 sub-leaves; B (490a1288, 1093 cr) opus 14 / gpt 7; C (80d26c09, 666 cr) opus 11 / gpt 6. All six sketches SKETCH PASS against their cluster targets with all glue proved. gpt sketches use fewer, larger sub-leaves; opus uses finer ones. Sub-leaves are not yet GAP-screened; only those surviving as partial helpers after r30 will be screened.
- 2026-12-23: Nexus r30 (ef0012d1) launched on the 6 cluster A-C leaves with models [gpt, gpt, opus] and both s29 sketches per cluster as scaffolds. Upstream check before launch: raw 404, API solution/pending/claimed/rse empty.
- 2026-12-23: **Nexus r30 (ef0012d1, 3825 cr): 6/6 leaves closed, all by gpt-6.3-astra on attempt 1** (q_mono, rank_mono, uniq_above, normal_max_unique, rank_strict_of_abelian_factor, big_contra). Each was independently re-gated (GATE PASS, standard axioms, no forbidden tokens) and spliced. PGroupSketch now SKETCH PASS with **sorries 9 -> 3**. gpt frequently found simpler routes than the informal source: a first-order derivative / convolution variation over F_p replaced the cyclotomic minors in rank_mono, and rank_mono and rank_strict do not need Aut P to be a p-group. LESSON: DSP sub-sketches as scaffolds plus gpt-first nexus is the decisive combination. The sketches cost about 2.7k and the r30 proofs 3.8k for 6 hard leaves, versus 0/6 before scaffolding.
- 2026-12-23: Sub-sketch D: the opus sketch s29Do (9 sub-leaves) SKETCH PASSes all three remaining targets (noDrop_selfCentralizing, noDrop_bigCentralizer, jordan_center); the gpt sketcher was still running. Nexus r31 (abe8041a) was launched on those 3 leaves with the opus scaffold and permission to reuse the proved Proved_* machinery.
- 2026-12-23: Sub-sketch D finished (660da74f, 2000 cr). The gpt sketch s29Dg has 3 OrderStep obstruction sub-leaves versus 9 in opus's; both are superseded by r31.
- 2026-12-23: **Nexus r31 (abe8041a, 1006 cr): 3/3 closed by gpt-6.3-astra on attempt 1** (noDrop_selfCentralizing, noDrop_bigCentralizer, jordan_center). Each was independently re-gated: GATE PASS, standard axioms, and the stub statements are unweakened (the gate checks stub fidelity). Spliced; **PGroupSketch now SKETCH PASS sorries=0** with pgroup_cycle_false on [propext, Classical.choice, Quot.sound]. assemble.py now gives a **0-sorry full proof**. The extended DSP/Nexus phase converged: sorries went 9 → 3 → 0 over r30–r31, in 4.8k cr of proving plus 4.7k of sub-sketching. Before any PR: shrink below the 512 KiB lint cap (the raw assembly is 938 KiB, 295 KiB of it exact-duplicate helper blocks), then do a cold compile, axioms check, lint and upstream re-check.
- 2026-12-23: LESSON (assembly): splicing independently proved nexus files duplicates helpers per namespace. Naive textual dedupe with explicit opens failed: it hits Unknown identifier, Ambiguous term, and identical text with different meaning (namespace-local structures). We switched to a semantic dedupe: the probe requires Expr-equal types and values under the deletion map (a fixed point), and usages come from the .ilean reference map.
- 2026-12-24: Dedupe finished. tools/dedup2.py merges theorems and defs by Expr equality under the deletion map, with binder info compared separately. `Expr ==` ignores binder info, while `Expr.equal` is too strict because of auto-named `inst✝` binders. It also merges namespace-local structures, keyed on params, type, ctor type and fields, and handles orphaned `omit/include ... in` prefixes, dot-notation aliases and a dependency cascade. Size went 938 → 733 → 672 → 648 KiB. tools/shorten.py then renamed 674 private-ish helpers to `Q*` tokens using .ilean ranges, reaching 626 KiB. Coordinator-approved route: a tools/large_proofs.txt line.
- 2026-12-24: **BUG CAUGHT AT THE PRE-PR GATE:** dedup2 had deleted the final `theorem OMA.disproof`, whose type equals `MO27861Skel.disproof`, as a duplicate. Every 'compiles clean' check since the first dedupe was therefore missing the target. It was caught only because the cold compile appends `#print axioms OMA.disproof` (Unknown constant). Fixed: the theorem is restored, and dedup2 now never deletes `OMA.*`. LESSON: every size-reduction gate must include `#print axioms` of the submission target, not just a clean compile.
- 2026-12-24: Pre-PR checklist on the final 626 KiB file:
  - Cold compile (exact submission form, with the statement module built as an .olean on LEAN_PATH): 113 s, peak about 4 GB, Lean 4.33.1.
  - Axioms: [propext, Classical.choice, Quot.sound].
  - No sorry, native_decide or double quotes.
  - Upstream lint: ok, polarity disproof, with the large_proofs line.
  - Upstream re-check right before filing: raw 404 (control 200); API solution/pending/claimed/rse null; the only open PR is #335764 (Viking78Bot batch, which adds only mo-27861.R1 and R1.H1 steps).
- 2026-12-24: **SUBMITTED: PR https://github.com/lefttosolve2/open-math-agents/pull/348659** (head 934d127, 2 files: proofs/mo-27861.lean +13243 lines, and the tools/large_proofs.txt line `mo-27861 656 # SNHazelMak (#348659), single-file disproof, 626 KiB (Lean 4.33.1, 113 s)`).
  - The commit was built with git plumbing (temp index over upstream/main), because a full Windows checkout fails on long reductions/ filenames. Beware: `git archive` on Windows converts files to CRLF, so blobs must come from `git cat-file`.
  - Author: the noreply email.
  - The wiki attempt was closed with final_sha f81664a9… and pr_url.
- 2026-12-24: Daily literature check: a web search (arXiv/MO) found no new result on finite periodic automorphism towers. Only arXiv 2609.12010 (infinite tower lengths) and 2602.07728 (stable extensions of complete groups) turned up, neither of which settles this.
- 2026-12-24: **CI REJECTED #348659:** a PR must add exactly one file under proofs/, reductions/ or statements/ and change nothing else; the tools/large_proofs.txt edit violated this. LESSON: an oversize proof needs two PRs. (1) A separate `[infra] Proof-size exception for <id> (<N> KiB)` PR that changes only tools/large_proofs.txt (precedents: #306350, #332757; the proof file is linked from a fork branch). (2) After it merges, the one-file proof PR. Action taken: closed #348659 with an explanation, force-pushed `mo-27861-disproof` to a one-file commit (af9939f, same blob, sha256 f81664a9…), and opened **[infra] PR #348700** (1d30613, +1 line). The proof PR will be refiled from `mo-27861-disproof` once #348700 is on main.
- 2026-12-24: User-directed: proof PR **#349699** opened early from `mo-27861-disproof` (af9939f, 626 KiB), expecting a size rejection; the coordinator filed size-exception issue #349677. User priority: get under the cap instead. The upstream `tools/lint.py` cap is `len(raw) > 512*1024` on RAW bytes, comments included, so the cap is 524,288 bytes.
- 2026-12-24: **SHRINK TO 488 KiB (0 cr, local tooling).** Size went 640,552 → 577,408 (tools/minify.py) → **499,741 bytes** (tools/rename.py).
  - minify strips comments, docstrings and blank lines, halves the indent ONCE, and squeezes spaces. It does per-chunk compile and revert: 970/1060 chunks were kept over 4 iterations.
  - rename uses Lean's `open X renaming a->T,b->U` (pure name-resolution aliases) for 467 Mathlib names in 66 lines, plus 157 root `alias T:=thm` lines, with per-chunk compile and revert: 604 chunks kept, 75 reverted.
  - Facts:
    - `open … renaming` works for protected names and defs, and rw/simp keys are preserved (the constant is unchanged).
    - `f(x)` and `)a` are parse errors, because juxtaposition needs whitespace; `simp[h]`, `exact(…)`, `·exact`, `have:T:=by` all parse.
    - Re-halving the indent breaks the layout, since 3 and 4 both become 2.
    - Mathlib notation `GL` makes `GL` unusable as a token.
    - A rename-regex `(\S+\s*)*?:=` backtracked catastrophically; anchor the patterns.
  - Gate (tools/gate.py, exact submission form + `#print axioms OMA.disproof`): exit 0, 0 errors, **498 s, peak 4.0 GB**, axioms [propext, Classical.choice, Quot.sound], statement line unchanged, and upstream lint ok with NO large_proofs line. The first gate run hung because Popen PIPEs were polled without being drained; lean blocked on a full stdout buffer (47 warnings), so output now goes to a file. LESSON: never poll a subprocess with undrained PIPEs.
- 2026-12-24: **PUSHED the small version to #349699**: e0d59b5 on upstream main 381440f, one file, sha256 626fae01…83ee. Upstream re-check just before: raw 404, API solution null, no competing PR. The PR body was updated and the size warning removed. #349677 and #348700 were commented and closed. The watchdog (67fcd240) now tracks only the #349699 CI verdict. CPU priority was released back to the coordinator.
- 2026-12-24: **MERGED.** #349699 (488 KiB small version, e0d59b5) passed upstream CI and merged at 07:50:42 UTC; mo-27861 is disproved on main. The CI watchdog is retired; automation 67fcd240 is now a daily check of the site's solution/review status and reviewer comments (clears after review or on 2027-01-07). FINAL LESSON: the shrink route (0 cr, about 3 h of local compile-revert) beat waiting on a size-exception grant, whose precedent was 8–10 days.
- 2026-12-24 09:00 PT daily status: raw proofs/mo-27861.lean 200 (on main); API kind=open, solution=SNHazelMak #349699 (disproof, 54 pts), no review/accepted field yet. **Review issue #352718** (Cameron-Lyons, 13:55 UTC, 'already settled elsewhere'): it cites the Balodis (59e9aab) and Ochoa (a2845d16) Lean proofs 26–33 h before our PRs, and Bettelini Zenodo 25402300 (infinite variant). It agrees the statement is faithful and our proof genuine/independent; check.sh re-run passes. The coordinator was messaged; no reply posted and no solved-elsewhere run (awaiting user). Prior-art repos: no commits after 7f48258 / def5137b. The GitHub repo search returns only isaacochoa7920. LESSON: Ochoa's proof builds on arXiv 2602.07728, which the 12-24 literature check dismissed as 'unrelated'; judge relevance by citing work, not by title.
- 2026-12-24 10:40 PT (user-directed): replied on review issue #352718 (issuecomment-8042635937). Agreed that the Balodis and Ochoa proofs predate ours and are not on Left to Solve; #349699 is the first proof of the pinned statement here. The reply sets out what differs in our independent route: one argument for every prime (potential on maximal subgroups to a normal maximum, Gaschütz-style non-decrease with an elementary cochain count, Jordan-block bound on Z(Aut P)); a separate non-p reduction closed by the m_p invariant; no classification, single 488 KiB file. It notes one overlap with Ochoa, elementary-rank monotonicity. It does not ask for first-solver credit and leaves the solved-elsewhere decision to the maintainers. The coordinator was informed. Solved-elsewhere was not run.
