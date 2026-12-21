# mo-27861 Periodic automorphism towers: research journal

Problem: https://lefttosolve.com/p/mo-27861 (MO 27861, W. R. Scott / S. Thomas). Lean target `OMA.S_mo_27861.main`:
there is a finite G with `IsEmpty (MulAut G ≃* G)` and `Aut^n(G) ≃* G` for some n ≥ 2 (`tower` iterates `MulAut`).
Deliverable: `proofs/mo-27861.lean` proving `OMA.solution` (witness) or `OMA.disproof`.

Last upstream check: 2026-12-21 10:30 PT (REST + API; see Phase 0).
Last literature check: 2026-12-21 (arXiv, zbMATH API, MO 27861 in full + linked MO answers, MSE, Kourovka v52; `notes/lit/dossier_2026-12-21.md`).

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
