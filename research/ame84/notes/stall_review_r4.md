# Stall review after round 4 (S2 triggered) — 2026-12-09, stall reviewer

**Round bests.** 0.6527, 0.6527, 0.6240, 0.5848, i.e. gains of 0%, 4.4% and 6.3%. There have been 21 (8,4) runs and 0
hits.

**Credits.** 4,652 in total (rounds.jsonl: 790 / 1,405 / 1,383 / 1,074). REPORT.md says 3,578 because it omits round 4.

**New quick checks.** About 3.5 CPU-min in total, all saved and not yet reviewed:
- `analysis/stall_r4_clarke.py` measures the minimax gap: the smallest norm of a convex combination of cut gradients
  ∇err_c², taken over the cuts within δ of the max.
- `analysis/stall_r4_bundle.py` runs 40–70 s of ε-active min-norm descent on the max.
- `analysis/stall_r4_pairlp.py` is a refined qubit-pair LP.

## 1. Math review per lineage

### Projections and random-start descent (ap_polar, r1s1, r1s2)

Search space and method: the full space, with polar, DR or RRR projections or L-BFGS on Σ‖DMM†−I‖².

They never pass (6,4). Their floors are 0.94 (ap_polar), 0.56–0.60 (about 12 r1s1 runs) and 0.52–0.62 (about 10
converged r1s2 restarts). This is a glassy landscape. The literature's iterations (A.4, A.5) work only from special
seeds.

**Verdict: retire.**

### Symmetry subspaces (r1s3 → r2s1 → r3s1)

Search space: PSL(2,7)/AGL(1,8)/Z8 orbit subspaces, plain and twisted.

Where it stalls:
- It found the point 0.652668 three times.
- AGL(1,8) stalls at about 0.735.
- The H8 twists stall at 1.34–1.67, and these subspaces are provably empty.

New check: the PSL point is stationary for the sum-of-squares loss (all-cut gradient norm 1.8e-8) but **not for the
max**:
- On its 21 active cuts, the smallest convex combination of gradients has norm 0.67 (0.27 relative).
- Bundle descent took it from 0.6527 to **0.6315** in 40 s, where it became stationary for the max (norm 3e-5).

**Verdict: retire as a searcher.** Keep its points as seeds.

### Code supports (r2s2)

Search space: phases on random linear strength-4 codes.

Results:
- With the p=1 loss, 6 of 6 restarts land on quantized A4 = 12 or 18 with max_err 1.73.
- With the p=2 loss, the best is 0.7205.
- With dim 6, all 6 restarts were time-limited at 0.74–0.81.

Stabilizer hubs, which BMS excludes, dominate this landscape.

**Verdict: modify** into the half-cut ansatz (§2.1).

### Seeded deformation (r2s3 → r3s2 → r4s2)

This lineage produced every best value so far.

History:
- r2s3 found quantized points with 28–29 exact cuts.
- r3s2 reached 0.6240; all 6 restarts were time-limited.
- r4s2 used minimax and reached 0.5848 (the r3s2 basin, LU overlap 0.972) and 0.5897 (a new basin from the 34/35 F4
  graph).
- Each r4s2 result was a single restart of about 56 s, against a 150 s budget per seed.
- The s0 trajectory ends in a creep: at τ = 0.028 it went from 0.5857 to 0.5852 over the last 21 s.

New check: both endpoints are close to local floors of the max.
- s0 (0.5848): the convex-combination gradient norm over the 29 cuts within 0.05 of the max is 0.0072 (0.0038
  relative).
- s1 (0.5897): the same norm over all 35 cuts is 0.047, so it was still unconverged.
- Bundle descent moved s0 to 0.58385 and s1 to 0.58833, then stalled at norms 3e-3 and 1.3e-4.

So "time-limited" mostly reflected the strategy's own 56 s cap, and the local floors are about 0.584–0.588. Pinning A3
can only raise these floors, so the provisional plan for a long continuation is mostly answered already.

The descent also fails (4,4) at 0.140 and (6,4) at about 0.51 when started from random points.

**Verdict: modify.** Stop extending single basins and turn this into a scripted multi-seed basin sampler (§2.3).

### Global stochastic (r3s3 → r4s3)

Method: index-d non-linear near-OA supports, then support phases, then full-space release.

(8,4) results:
- It returned 0.7326 but had measured 0.7117.
- 0 of 6 Stage-2b runs converged (they hit the 35 s caps). One (s1 r2) broke the A4 = 18 shelf, reached 16.79 and was
  still falling.

Strengths:
- It has the **only seeder-free validation** (solved@1st pt 0/10).
- It found non-hexacode (6,4) states (I = 1.02 and 4.85).
- It has the best validated AME(4,6) result, 0.1249.

**Verdict: modify.** Its near-OA supports become one seed source for the sampler. No further LLM round on (8,4).

### Algebraic (r4s1)

What it established:
- The CWS route to ((7,4,4))_4 is closed for F4, Z2² and Z4 labels, with a saved script.

What is still open:
- No-gos (a)–(c) are pen-and-paper.
- Claim (b) cites Bierbrauer et al., which is not in literature.md.
- Family (c) was only sampled, not enumerated: 564,669 draws, about 2/3 of them in families it had proved empty.

This is the only exact lineage: any success is certifiable, and any failure is a no-go.

**Verdict: continue narrowly.** First script (a)–(c), then enumerate family (c) exhaustively: |B| = 64, d(B) ≥ 5,
z ∈ {1, 2}, all 1024 characters.

### Cross-lineage reading

- Every basin probed has a local minimax floor of 0.58–0.63.
- Sum-of-squares losses fall into stabilizer hubs at A4 = 12 or 18.
- Round 3's tangent-space nullity says generic d=4 AME points are isolated.

If a solution exists, it is a rigid non-stabilizer point with a narrow basin. Seeds and exact algebra are the
bottleneck, not local optimisation.

## 2. New directions (ranked)

### 2.1 Half-cut block ansatz with a non-affine pairing

**Idea.** Take ψ = Σ_a c_a (P_a ⊗ Q_{π(a)})|G⟩ on the 34/35 graphs, with |c_a| = 1/4 so that the bad cut is exact.
If π is affine and c is a quadratic character, ψ is a stabilizer state, which BMS excludes. So search only non-affine
π or non-quadratic phases. This is a Pandya-style branch sum (literature #6). The phases must cancel the cross terms
exactly, because the covering radius is 4.

**Cheap test.** The (6,4) analogue on 9/10-cut graphs, using L-BFGS+LM on the phases with π annealed. Each (8,4)
evaluation is 35 matmuls of size 256³.

**Avoids:** BMS, Wójcik, Bernal.

### 2.2 Cyclotomic full-support phase states

**Idea.** ψ = 2⁻⁸ Σ_x ζ^{f(x)}|x⟩, with f a cubic in 16 bits valued in Z8 or Z16 (697 monomials). Reduce by
PSL(2,7) or AGL(1,8), then run discrete PT or SAT on the 35 complex-Hadamard conditions (literature #3, the Kitamura
precedent).

**Cheap test.** Solve (4,4) and (6,4) without seeds and find a non-hexacode (6,4).

**Avoids:** the Clifford-level no-gos and Bernal.

### 2.3 Scripted basin sampler

**Idea.** Run ε-active minimax plus smooth-max on at least 100 seeds: the 34/35 graph LC classes, RL-style 68/70
states, the PSL and AGL points, r2s3 points and r4s3 supports. Report the floor histogram.

**Cost.** About 100 CPU-min and 0 LLM credits.

**Value.** This gives evidence for S3 rather than a likely discovery.

### 2.4 Exhaustive r4s1 family (c)

This family is finite and exact, so the result is decisive either way. Prior: low.

### 2.5 Non-existence track: qubit-pair state-polynomial SDP

**Idea.** A ququart's operator basis can be the 16 two-qubit Paulis, which pairwise commute or anticommute. So the
**Munné–Nemec–Huber quasi-Clifford hierarchy applies directly** to 16 qubits, with the constraints ⟨P⟩ = 0 for every P
supported on at most 4 pairs, plus purity. The problem is symmetric under S8 × Sp(4,2)^8, since local Cliffords are
local unitaries.

**Calibration.** My LP finds AME(7,2) feasible under shadow constraints, but AME(7,2) does not exist. AME(4,2) and
AME(8,2) come out infeasible, as they should. So the SDP must first certify AME(7,2) and ((7,1,4))_2.

**Feasibility.** About one round to reproduce those. The chance of a decisive (8,4) certificate within about 3k
credits is roughly 5–10%.

**Also retired:** the refined pair-type LP (165 variables, qubit MacWilliams plus shadow) is **feasible for (8,4)**.

## 3. Harness review

### Compute

- The whole project has spent 42.2 runner wall-min on (8,4), and the best lineage only 3.7 (r3s2 1.8 + r4s2 1.9).
- That is about 110 credits per (8,4) wall-minute. Searchers cost about 300 credits each, so LLM tokens dominate and
  CPU is nearly free.
- An exploit budget is needed. Since the basins are near their floors, it should be a ≥100 CPU-min multi-seed scripted
  job, not one long LLM-driven continuation.

### Validation

solved@1st pt was r4s2 20/20, r3s2 12/20, r3s3 8/20, r2s2 7/10, and r2s1 and r3s1 6/10 each. Most PASSes tested
seeders. Only r4s3 (0/10) and r2s3 (1/10) validated an actual search.

### Calibration

AME(4,6) is ill-posed as a gate:
- It is a rigid, special-seed point with n = 4 and only 3 cuts.
- 30 s × 2 seeds cannot reach it, and the 24 runs fall into exact traps at sin(π/36) and sin(π/18).
- S4 may never fire, which makes the pivot rule unreachable.

A better gate would be an n = 8 positive with the same 35-cut geometry: AME(8,5), recovered by 2612.03319. Add it to
literature.md first.

### Models

The per-model comparison is confounded:
- Slot i always gets models[i % 3], and seeded deformation was slot 2 (GPT) in both rounds 3 and 4.
- Claude's "13 runs" are all from rounds 1–2, before models were diversified.

Observed fit: GPT for numerical ansatz design, Claude for exact proofs and solvers (r4s1), Gemini for population and
discrete search (honest validation, best calibration, but 49–54 KB files).

### Rules

14 README rules plus searcher steps 0–7 is too many. Rules 1/8/9/11, 3/10 and 4/7/13b/14 overlap, and violations still
recur every round.

### Reporting and duplication

- Every lineage's "root" shows as ap_polar.
- The (8,4) run count is 19 in progress.py and 21 in REPORT.md.
- engine.similarity has never flagged a pair (Jaccard ≤ 0.17). The real duplication came through imports and repeated
  critical points (0.652668 found three times).

## 4. Concrete changes

1. **Round 5 = 2 LLM searchers + 1 scripted exploit job** (cap 3,000):
   - (a) **code-support, GPT-6.2 Sol**: §2.1. Validate on (6,4) 9/10-graph seeds with `AME_NO_SEED=1`.
   - (b) **algebraic, Claude Opus 5.5**: script no-gos (a)–(c) and add Bierbrauer et al. to literature.md. Then
     enumerate family (c) exhaustively, logging progress counts.
   - (c) **global-stochastic, Gemini 4 Neon**: §2.2, with the file kept at or under 25 KB.
   - (d) **Exploit, no LLM**: a generalised `stall_r4_bundle.py` plus r4s2's minimax, run via the runner on at least
     100 seeds. 120 CPU-min, 4 processes × 1 thread. Output: a histogram of floors.
2. **Non-existence spike** (Claude, ≤400 credits): add the TAXONOMY family "non-existence" and build the qubit-pair SDP,
   gated on certifying AME(7,2).
3. **Budgets.** 20 CPU-min per searcher. (8,4) restarts of at least 120 s, and no self-imposed caps below the budget.
   One calibration run.
4. **Calibration.** Make AME(4,6) informational only. Redefine S4 as "solves AME(8,5), or (6,4) without seeds from
   max_err ≥ 0.1". Add AME(7,2) as the calibration case for the SDP.
5. **Validation.** Add a runner flag `--no-seed`. A PASS counts only if solved@1st pt ≤ 2/10; exact solvers are
   exempt but must declare it.
6. **Consolidate the README to 6 rules** and move the history to meta_reviews:
   - V: the validation path is the (8,4) path, starting from non-solutions, with fresh seeds, keyed by hash, and with
     no fallbacks.
   - H: tolerances must permit < 1e-9, and every hit goes to the certifier.
   - B: the budget includes analysis.
   - L: log every ≤5 s and return the best iterate.
   - C: restart counts, saved scripts and literature entries are required.
   - E: enumerate open families, and return null rather than a fallback.

   Searcher steps 6 and 7 then reduce to "obey V/H/B/L/C/E".
7. **Model assignment** should follow fit, as in change 1. progress.py should label rounds 1–2 as "pre-diversity".
8. **Engine fixes.**
   - report.py: define the lineage root by claim family, and add a minimax-gap column (from `stall_r4_clarke`).
   - progress.py: apply S2 only when lineage endpoints have a gap below 0.01, and count converged restarts per family.
   - REPORT.md: take credits from rounds.jsonl.
9. **Retire** projection, random-start descent, symmetry-subspace and random linear supports as searcher directions.
   Their points remain available as sampler seeds.
