# LEARNINGS: mo-163306 research journal

Problem: P a finite 2-group, M ≅ N normal, P/M ≅ C4, P/N ≅ C2². Can the three groups strictly between N and P
all be isomorphic? Lean target `OMA.S_mo_163306.main` (an existence statement: `OMA.solution` = witness,
`OMA.disproof` = "no"). Source: MO 163306 (verret, 2014); asker checked |P| ≤ 128 with Magma: none.

Counters: `round` = overall generation counter (stop at 30); `flat_arch` = consecutive flat rounds on the current
architecture (switch at 5 per the user; the playbook recommends 3 when the metric is provably stuck).

Last literature check: 2026-12-21 (MO 163306 question + all 5 comments via SE API; Left to Solve agent.txt notes)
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
