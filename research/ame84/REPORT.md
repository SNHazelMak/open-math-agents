# AME(8,4) research report (living document)

_Curated summary, updated by the meta-reviewer each round and by the orchestrator's 2-hourly review. Raw signed logs
live in `notes/`; numbers here should be traceable to `leaderboard.jsonl` / `runs/`._

**Question.** Is there a unit vector in $(\mathbb C^4)^{\otimes 8}$ whose every 4-party marginal is maximally mixed
(AME(8,4), equivalently a pure $((8,1,5))_4$ / $((7,4,4))_4$ quantum MDS code)? Lean target:
`OpenQuantumProblem35.ame_8_4_open.R1.H1`.

## Progress

**Best error so far: max_err = 0.4641016 = 2√3 − 3** (2026-12-12, team trial v3, symmetry team: descent in an LU-twisted (4,4)
invariant subspace found via an order-48 fingerprint symmetry, apparently GL(2,3); all 35 cut errors equal). Previous: **0.477107** (2026-12-12, team trial v2: symmetry team found 0.477134 via full-space kicks from the twisted-symmetric basin; floor team polished it to 0.477107 in session 3). Earlier on 2026-12-11: **0.489387** (Quantum Agents-style team trial, symmetry team: the 0.5059 state
fitted to an exactly LU-twisted symmetry under an order-6 group, (0 5 7)(1 2 3) plus an involution, then
minimax descent inside that subspace; verified on all 35 cuts by two independent codes). Previous: **0.5059** (r6s1, GPT-6.2 Sol, hash aff9255b5a, seed 0, run 20261210-013736_r6s1;
Σerr² 8.22, all 35 cuts full rank; 0 = AME state, numerical solutions reach ~1e-13). It is a 300 s, single-restart
**continuation of the r4s2 0.5212 graph basin** (warm start loaded from runs/, see rule W), still improving at the
cutoff, so **time-limited**. The hash passes no-seed validation, but that path does not load checkpoints.

![Best error vs round](figures/progress.png)

_Left: every (8,4) run (coloured by approach family), best per round, best so far; dashed line = best reached on
AME(8,2), which does not exist. Right: smallest $\sum_\text{cuts}\text{err}^2$. Regenerate with `py -m engine.plot`._

**Exact exclusion (2026-12-12, refereed):** no AME(8,4) state is supported on any of the **1,579** classes of
index-4 binary-additive supports (z = 0), with any phases ([theorem and audit](notes/aletheia/fde80ef3-27c7-4640-bbe5-bfc9c2ade798/draft_1.md),
[referee report](notes/aletheia/fde80ef3-27c7-4640-bbe5-bfc9c2ade798/review_1.md)). Computer-assisted; does not cover cyclic or mixed
site groups, nonlinear arrays, or AME(8,4) in general.

**The 2√3 − 3 state (2026-12-12, refereed, verdict gap):** an exact algebraic state with every cut error equal to 2√3 − 3,
encoded in a three-qubit stabilizer code inside an LU-twisted (4,4) eigenspace, and a **strict local minimum modulo local unitaries**
(computer-assisted). Whether 2√3 − 3 bounds the whole twisted eigenspace is open ([draft](notes/aletheia/36426e0b-0034-4477-afa5-8711502fdc9b/draft_1.md),
[review](notes/aletheia/36426e0b-0034-4477-afa5-8711502fdc9b/review_1.md)).

**Search status (2026-12-21, paused):** seven search approaches (cold islands, Quantum Agents-style teams, twisted-sector census, two Co-Scientist
tournaments with 15 tested constructions, symmetry-free stabilizer/Z4/CWS code censuses, saddle and path landscape mapping) all stall at or above
2√3 − 3; the record's passes lead back to it and its conjugate sits at aligned overlap √3 − 1 (numerical). See LEARNINGS.md §7 and notes/dead_ends.md.

**OVERALL STATUS (final, project stopped 2026-12-24; see PAUSED.md).** Pandya three-copy test (2026-12-24): AME(8,4) passes exactly. Earlier summary (2026-12-23 ~07:30): AME(8,4) is still open (upstream as well). The best numerical state is 2√3 − 3 (since 2026-12-12; 11 search approaches flat afterwards).
**Refereed exact results:** (i) no AME state supported on subgroup cosets of size 256/512/1024; (ii) ψ* is a strict local minimum mod LU; (iii) the twisted (4,4) no-go has L1, L2, L4, C1, C2, S1 and S2 proved
and C3 open (S3 ⇔ a Nullstellensatz statement; certificates excluded up to degree 5); (iv) **R2.H1 has no witness with k ≤ 2**, and any witness has k ∈ {3..254, 256} with an exact dyadic histogram test (L1, L2).
**Paid runs paused** except cheap monitoring; the next run needs a genuinely new idea (a literature trick, a structural lemma for k = 3 / full support, or a new construction).
**Three-copy test (2026-12-24, QED [2e9c7d32](notes/qed/three-copy-ame84-2e9c7d32/final_review.md), final verdict accept for its scope):** Pandya's method (arXiv:2612.37243, no AME(15,3) via
ordinary and conjugate three-copy inequalities) is reproduced exactly (qutrit sum −775168/729), and the controls AME(4,3), AME(6,4), AME(8,5) pass. **For AME(8,4) the complete unrestricted three-copy lift is
exactly FEASIBLE** (common rational relative-interior point; 57 parity coordinates; 51 ordinary and 83 transposed blocks verified), so no combination of these rows gives a contradiction: **this method cannot
disprove AME(8,4).** Sector (C3): only a partial-cut obstruction to certificates and one feasible mixed-swap subtest; C3 remains open. Stronger constraints (symmetric separability or more of the pure-state ideal,
i.e. four copies or more) would be needed.
**Search lane summary (2026-12-22, lane idle after 10 approaches; overall flat streak 24).** The best maximum cut error is **2√3 − 3 = 0.46410**, unchanged since
2026-12-12. It is an exact [[16,3]]-code state in the twisted eigenspace V and a strict local minimum mod LU. Approaches tried after it:
1. Cold AlphaEvolve islands. 2. Quantum Agents-style teams (reached the record). 3. Twisted-sector census. 4–5. Two Co-Scientist tournaments (15 constructions).
6. Symmetry-free stabilizer, Z4 and CWS code censuses. 7. Saddle and path landscape mapping (the record is isolated; all passes lead back).
8. Literature families: non-group-type error bases, Rather polar iteration, sparse/block. 9. SAT for the board's R2.H1 supports.
10. A fresh Co-Scientist tournament: magnetic-cube sector, layered PTM codes (best new family 0.6605), four-wise homotopy, protected cuts, antiunitary sector.
Typical floors are 0.73–0.78 (blind) and 0.66–0.70 (best structured new families), with non-MK minima at 0.479–0.50; nothing went below the record.
**Exact by-products:** R2.H1 has no k=1 witness and no k=2 witness with ≥5 binary periods (refereed; k=2 closure in progress); H12 k=2 is excluded; the commuting-product eigenbases give error ≥ √15;
the dependent-high-row seeds give error ≥ 1. The search lane restarts only for a materially new idea (from the literature or a structural insight).
**Board reduction R2.H1 (matched-rectangle support), refereed exact partial results (2026-12-22):**
- [d8f768c9](notes/aletheia/d8f768c9-4aaa-496a-b2ab-b240658d4924/review_1.md) (accept): **no witness with k = 1** (|C| = 256); **no k = 2 witness with ≥ 6 binary periods**.
- [67288686](notes/aletheia/67288686-1692-47aa-b62b-bfec5ca3de72/review_1.md) (gap; proved parts reproduced): the disjoint-triple companion test is sound. **Any k = 2 witness has minimum distance ≥ 4
  and at most four independent binary periods.** A rectangle obstruction removes 24 more frames. The remaining canonical frames in period dimensions 0–5 number 1, 5, 60, 1,156, 23,478 and 0. Session 1 (`0a3cb651`) filtered 588 more; open frames by dimension 0–4: 1, 5, 59, 1,144, 22,903. An iterated difference-quota filter (80 of 97 sampled rank-4 frames excluded) is being applied by `60b1db30`
  (filters, then SAT with drat-trim-checked proofs).
- [589640b1](notes/aletheia/589640b1-f10e-466e-ab37-7a8572dea4aa/review_1.md) (**accept**): every frame-closing rule is sound (rectangle, iterated difference quotas, paired rules); all 9,073 filter
  closures and all 11 DRAT certificates were replayed (`drat-trim`, s VERIFIED). **Containment corollary:** the three rank-one certificates force every nonzero period to have weight ≥ 7, so period
  dimension ≥ 3 is impossible. **Exactly eight frames remain for k = 2:** 0-00001, 1-00001, 1-00002, 2-00001, 2-00002, 2-00003, 2-00005, 2-00011. Since then 1-00001 and 2-00003 have closed (checked UNSAT; `eac9d50a`), 0-00001's UNSAT proof awaits its check, and 5 frames are open.
- **THEOREM (refereed, [a212cd40](notes/aletheia/a212cd40-b55d-46fd-b0db-b5fc386a23cc/review_1.md), verdict accept, 2026-12-22): R2.H1 has no witness with k ≤ 2.** Every k = 2 witness, whatever
  its periods, satisfies the rank-0 CNF after a valid relabelling, and that CNF is UNSAT: the DRAT proof was replayed with drat-trim, and a portable RUP proof was also verified. All five frame DRAT proofs verified.
  With d8f768c9 (k = 1) this covers |C| ∈ {256, 512}. **Open:** k ≥ 4 (|C| ≥ 1024; coset supports are already excluded).
- **QED `11401b0f` (r2h1-all-k; 4,029 credits, limit reached), cross-family accepted:** **L1** if R2.H1 has a witness then **k ∈ {3, …, 254, 256}** (k = 255 is impossible by balance); at k = 3 every cut
  graph is a union of K_{4,4} minus a perfect matching and the minimum distance is ≥ 3. **L2:** the matched-rectangle condition is equivalent to an exact dyadic histogram test (mod 2^{N−24}). **Open:** L3
  (full support, k = 256: a uniform-modulus dyadic-phase labelling of all 65,536 words passing all 35 tests) and L4 (proper supports 3 ≤ k ≤ 254). [plan](notes/qed/r2h1-all-k-11401b0f/plan.md)
- **k = 3 attempt** (`63c704de`, 2026-12-23): the witness space splits exactly into 2 size-6 and 37 size-8 distance-three transport orbits (verified), but **all 39 cases stayed open** at
  10^7-conflict budgets over 4 hours. The k = 3 SAT route is stopped; it needs a new structural idea.
This is not a refutation of R2.H1 (k is unbounded) and does not close a board step.
**Twisted (4,4) no-go: status of the partial result (2026-12-22, after 9 C3 cycles, ~11,700 credits).**
*Claim (open):* no AME(8,4) state lies in V = ker(T + iI), T = D₀D₁P_π, π = (0 4 2 6)(1 3 7 5), D = diag(1,1,−1,−1) (the eigenspace of the 2√3 − 3 record).
- **Proved and cross-verified:** L1, L2, L4; C1 (compact quadratic lift); C2 (lossless symmetry restriction); S1 (exact flat-cut sewing and rotation) and S2 (rank-two
  alternating rewiring) of the structural attack ([QED plan](notes/qed/c3-structural-8e60bbc6/plan.md)). S3 ⇔ 1 ∈ J ⇔ Z(J) = ∅ for the complexified ideal with independent
  ket and bra arrays, a Nullstellensatz reformulation of C3.
- **Proved barrier:** dimension-free sewing cannot close C3, because the same rules have AME solutions with the same twist at d = 2^m > 141.
- **Exact partial exclusions:** support ≥ 516 in the sector; a local exclusion near the graph witnesses; 10 of 12 seven-dimensional tori excluded by certified interval B&B (slices only);
  no scalar Nullstellensatz certificate through two sewing pairs (total degree 5) on the full cut system ([f4ad9e28](notes/aletheia/f4ad9e28-ec8d-4260-9ffa-84fdae027e76/review_1.md));
  a positivity-free proof of the AME(7,2) control in the same pipeline ([4b5b13b9](notes/aletheia/4b5b13b9-9fab-4c0a-bacb-01eda3593e62/review_1.md)).
- **Relaxations that cannot prove C3 (exact feasible points):** the sector-refined diagonal LP (b6f17083); first-moment orbit constraints (882ce4b8); fixed-completion
  PSD and projector tests (a777450f, 9d65f5cb); a softened joint SDP with 24 variance zeros released (7faffc0a). The full joint SDP has about 7.3M directions after exact reductions.
- **Assessment:** C3 needs either a higher-degree algebraic certificate (degree > 5) or a new positivity-based structural idea. The proof lane is at low frequency until one appears.
  The twisted no-go does not prove or refute any Left to Solve step, so it is not submitted.

**Twisted (4,4) symmetry no-go, partial (2026-12-12, QED harness):** lemmas L1, L2, L4 proved and cross-verified; the no-go now
reduces to one open algebraic lemma, L3 (no block unitary solves all the Pauli trace equations). L3 is now reduced exactly to
299,140 polynomial tests in 8,177 real variables on a shell, with a certified excluded inner region ([d92ee5fb](notes/aletheia/d92ee5fb-323e-4e01-afa9-c546b27d9322/review_1.md)). A second QED run
proved the lift (C1) and symmetry reduction (C2); the final exclusion (C3) is open, with sound partial results (support at least 516 in
this sector; local exclusions near graph witnesses) ([plan](notes/qed/l3-certified-53689d8c/plan.md)). See
[plan](notes/qed/twisted-44-nogo-96644ba6/plan.md).

**Extended (2026-12-12, refereed):** cyclic or mixed index-4 additive supports do not exist ([audit](notes/aletheia/ed2a015d-fec5-448b-83c5-8207eeb2955e/review_1.md)),
so no AME(8,4) state is supported inside any coset of an order-1,024 subgroup for any abelian order-4 site groups.
With the earlier index-1 and index-2 results, all subgroup-coset supports of size 256, 512 or 1,024 are excluded.

**Restart reference run:** neither cold-search island beat 0.5059. For the 512-word equality
case, the independent referee upheld two local six-word phase exclusions, but the full branch
remains open. See the [referee's corrections and exact scope](notes/aletheia/8b1a2379-587b-4fb2-99ec-b67fcb4221b4/review_2.md).

**19:53 Pacific review:** the archived best reproduced across all 35 cuts. The next
generation is search-only: the remaining pilot allowance, after accounting for coordination,
is below the measured cost of another full proof cycle. Both stall counters were zero at launch.

**Counted search round 1:** the best new state reached **0.604347** (block search, seed 777).
The graph search improved its three-seed median from 0.730992 to 0.647152. Neither beat the
global best.

**Counted search round 2:** the best new state reached **0.652183** (graph search, seed 778).
Both mutations worsened their parent's median. The global record remains **0.505901**.
**Counted search round 3** (8 mutations): best returned state **0.604347**; global record unchanged.
That makes **3 flat rounds** for the cold islands, so the search switches approach. A GPT-6.2 Astra proof draft on the
512-word case survived review (verdict: gap; partial results confirmed, branch still open).
Flat rounds: **3 for this approach, 3 overall**. In the restart plot below the
upper line is the best new mutant state in each run, excluding baseline replays; the lower line
is the global record.

```mermaid
xychart-beta
    title "Restart search: best maximum cut error (lower is better)"
    x-axis ["Reference", "Round 1", "Round 2", "Round 3"]
    y-axis "Error" 0.48 --> 0.72
    line [0.680496, 0.604347, 0.652183, 0.604347]
    line [0.505901, 0.505901, 0.505901, 0.505901]
```

| round | best this round | best so far | min Σerr² | note |
|---|---|---|---|---|
| 1 | 0.6527 | 0.6527 | 13.76 | PSL(2,7)-invariant critical point (r1s3) |
| 2 | 0.6527 | 0.6527 | 6.00 | same PSL point again (r2s1); r2s3 quantized points: 28–29 exact cuts but max_err 1.0 |
| 3 | 0.6240 | 0.6240 | 9.77 | r3s2 smooth-max descent from near-stabilizer seeds (time-limited) |
| 4 | 0.5212 | 0.5212 | 7.89 | r4s2 graph-seeded minimax: 0.5848 in-round, 0.5212 in a long-run continuation |
| 5 | 0.7315 | 0.5212 | 18.70 | no new best; r5s3 = 0.73 plateau, r5s1 0.855; r5s2/r5s4 exact, no states |
| 6 | 0.5059 | 0.5059 | 8.22 | r6s1 log-det-barrier continuation of the 0.5212 basin (−2.9%); r6s2 0.6195; r6s3 SDP feasible |

Round 6 improved by 2.9% (< 10%). **Stall rule S2: 2 rounds** below 10% since the round-4 reset → not triggered,
but round 7 triggers a stall review unless it reaches max_err ≤ 0.455.

## Status (after round 6)

| | |
|---|---|
| Best (8,4) max_err | **0.5059** (r6s1 continuation, time-limited); best from a fresh generator: 0.6195 (r6s2 s1, buggy-selection hash 58d00d8a5b) |
| (8,4) hits | none (54 logged (8,4) runs incl. 16 evo-pilot runs) |
| `engine.progress` | **CONTINUE**. S1 success no; S2 stagnation 2 rounds → no; S3 coverage 4 families (symmetry-subspace, code-support, seeded-deformation, global-stochastic) → no; S4 calibration YES (r5s1 solved AME(8,5)); S5 budget no |
| Validated (round 6) | r6s1 aff9255b5a (no-seed 18/18 + evo gate), r6s2 8d55a8f12b (18/18; queued 2548765a67 is a line-ending variant). All round-6 validations used seed0 600 instead of rule-V 6100/6200 |
| Retired this round | cubic/3-copy state-polynomial SDP for (8,4) (r6s3: strictly feasible) |
| Queue | r6s1 2 h job 986f50 pending (restarts from 0.5212, not 0.5059); two r6s2 2 h coverage jobs on the 0.52–0.64 floor; r5s1/r5s3 2 h jobs running; 90 exploit_r4 jobs paused (failing hash) |
| Credits | 8,415 logged (`engine.progress`); evo pilot running (cap 1,500) |

## What works

- **Graph-seeded minimax deformation (r3s2 → r4s2 → exploit_r4 → r6s1)**: 0.6240 → 0.5848 → 0.5212 → 0.5059. Every
  step is a time-limited continuation of the same basin, so the floor is unknown; gains are shrinking (−11%, −3%).
- **Exact enumeration with scripted no-gos (r5s2)**: closes index-1/2 group-code supports for (8,4) in seconds.
- **No-seed validation**: r6s1 and r6s2 solve (4,4)/(6,4) from random phases (0/10 solved at the first point); the
  skeptic re-ran both on fresh seed 6950 with `AME_NO_SEED=1 AME_NO_FALLBACK=1` (0.5–12 s per case).
- **Metric**: skeptic's SVD recomputation matches `engine/core.py` to ~1e-15 on the round-6 (8,4) states.

## What does not work (and why we think so)

| Approach | Result | Evidence strength |
|---|---|---|
| Cyclic / relaxed projections (ap_polar, r1s1) | AME(6,4) floor 0.56–0.94 | ~14 runs; retired |
| Random-start local descent (r1s2, r4s2 descent) | (6,4) 0.51–0.62 | converged restarts; retired |
| Plain PSL(2,7)/AGL(1,8) symmetry subspaces | 0.6527 / 0.73–0.78 | many converged restarts, rounds 1–3 |
| Pauli-twisted subspaces (r3s1) | 1.34–1.67 | 23 subspaces, converged; provably empty |
| Linear F_q code supports (r2s2) | 0.7205 | 2 × 150 s, 9 restarts each |
| Index-4 near-OA + full-space release (r4s3) | 0.7326 (0.645 in a 2 h job) | time-limited |
| Index-1/2 group-code supports (r4s1, r5s2) | no support exists | exhaustive enumeration + scripted no-gos |
| Random dives over index-4 additive supports (r6s2) | engine 0.6195 / 0.670 | ~48 converged restarts on ~50 of ~1,300–2,700 classes; selection bug (unnormalised scoring), not exhaustive |
| Cyclotomic cubic phase states (r5s3) | 0.7315 | 4 restarts; partly time-limited |
| Half-cut syndrome ansatz (r5s1) | 0.855 | 4 restarts, stalled at t = 3 s |
| Random/perturbed starts in any full-space descent | 0.7285–0.7304 plateau | exploit_r4 4 × 6 min, r5s3, r1s3/r3s1 |
| Evo pilot, 180 s cold fitness (12 mutants + 4 seeds) | 0.748–0.976 | 1 run each, time-limited; fitness protocol cannot see the 0.5 basin |
| Cubic (r5s4) and 3-copy (r6s3) state-polynomial SDPs | feasible for (8,4): does not decide | gates pass; retired |

Lesson: random starts fall into the rank-deficient 0.73 plateau; graph seeds reach full-rank 0.52–0.64 basins; only
continuation of one graph basin has gone below 0.52.

## Mathematical observations

- **(certified, elementary)** An AME(8,4) state has ⟨P⟩ = 0 for every non-identity Pauli on ≤ 4 parties (r3s1).
- **(exact, scripted: analysis/r5s2_nogo_abc.py)** No additive (8,2^6,5)_4 code with 1–2 rank-≤1 sites, and no
  (8,2^7,5)_4 or (8,2^8,5)_4 code, so index-1/2 group-code supports cannot carry AME(8,4); not yet human-reviewed.
- **(exact, structure r4)** 34/35 F4 graph states: A = (1,0,0,0,30,720,4800,20880,39105), covering radius 4.
- **(numerical)** 0.73 plateau: all 35 cut errors equal, ~23/256 near-zero Schmidt values per cut, A_4 ≈ 35.
- **(numerical, structure r6)** Every full-rank basin below 0.62 (r4s2 s1, exploit s3/s6, r6s1 s0, r6s2 s1) lowers
  A_4 to 14–21 by paying a weight-3 defect on one or two disjoint triples; in the 0.5059 state these are {0,5,7} and
  {1,2,3}. Its A(T) fingerprint is invariant under a 6-element group generated by (0 5 7)(1 2 3) and
  (0 2)(1 7)(3 5)(4 6), and cut errors are constant on its orbits; the 3-cycle is NOT confirmed as an LU symmetry of
  the state (overlap test 0.763).
- **(numerical, SDP)** The 3-copy Gram SDP (r6s3) stays strictly feasible for (8,4): its equations vanish exactly in Q
  at a rational point and positivity was checked in 50-digit arithmetic (worst eigenvalue −4e-48, so not an exact
  proof). Its gate negatives are already excluded by linear constraints, so the new constraints were not shown to bite.
- **(numerical)** AME(6,4) validation hits include several non-hexacode LU classes; round 6 adds full-support
  generic-phase (r6s1) and 256-entry equal-modulus non-stabilizer (r6s2) solutions.

## Already ruled out by literature (not by us)

F4 stabilizer and additive codes (Ball–Moreno–Simoens 2025); Z4 stabilizer; canonical Z4 graph states
(Wójcik et al. 2026); minimal support (Bernal 2019). Shadow bounds do not exclude it (Huber–Grassl 2020).

## System lessons (multi-agent process)

- Rounds 1–4: duplicated descent → repeats banned; seed-solved validation → no-seed validation; sampling → enumeration.
- Round 5: hard-coded (8,4) data, floors re-queued, failing sampler in the queue → rules F and Q.
- Round 6: (a) the searcher prompt said `--seed0 {{ROUND}}00`, contradicting rule V (1000·N+100·M), so all agents used
  600; (b) the round-5 direction "continue from checkpoints" contradicted rule V's ban on saved-file reads, so the best
  result's (8,4) path was never validated (and its queued job restarts from the older state); (c) r6s2 logged a metric
  on unnormalised vectors (logged 0.528 vs engine 0.6195, ~15% NaN points) and its claim said "exhaustive" while the
  code sampled; (d) r6s2 ~32 CPU-min (budget 30), 9.5 of it on an aborted classification; (e) the evo pilot's 180 s
  cold fitness lands every program near the 0.75 plateau. Fixes: report "rule-V seed0" column, "loads runs/" marker,
  "Rule L" section and NaN-safe trajectories; README rule W (declared warm starts) and claims-track-code; searcher
  step 2 seed formula and step 7; skeptic checklist.

## Next directions (round 7)

1. **symmetry-subspace** (lineage extension of r6s1, new group): descend inside states with an exact LU-twisted
   symmetry under (0 5 7)(1 2 3) (optionally with (0 2)(1 7)(3 5)(4 6)), free local unitaries as parameters, seeded
   under rule W from the symmetrised 0.5059 state and from fresh graph seeds; 9 cut orbits to equalise.
2. **seeded-deformation** (extends r6s1): controlled floor test from the 0.5212 checkpoint — equal-budget runs with/
   without the log-det barrier and with A_3(T) pinned to 0 on {0,5,7},{1,2,3}; if pinned runs return to 0.59–0.62,
   the gain is the triple escape; run ≥ 2 h actually used via rule W.
3. **algebraic** (extends r6s2): enumerate all index-4 additive (8,2^6,5)_4 z = 0 classes exactly (invariant bucketing
   before canonical forms, offline analysis script on the queue) and run the exact F4(a) second-difference pairing
   CSP per class, turning sampling into an exhaustive negative or a candidate support.
