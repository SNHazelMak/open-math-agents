# Symmetry team (9c278e63…/symmetry) — notebook, session 1

## Plan
Mechanism: leave the Möbius–Kantor (MK) fingerprint class. Script `leave.py` (twist.py and opt.py copied unchanged from
teams/55142a4b…/symmetry). Warm start: the best of evo/best_state.npy and ../shared_best.npy (if present). For each
target triple-defect pattern C (the triples allowed to stay non-maximal):
1. Relabel the parties of the warm start so that as many of its MK defect triples as possible lie in C. Relabelling
   leaves max_err unchanged.
2. Optionally ("_sub" variants), descend inside a plain permutation eigenspace V(pi, mu). Here pi is in Aut(C), its
   cycle type is admissible under Theorem 1, and mu is Lemma-1.1 admissible with the largest projection weight. Use
   opt.run with the cut loss.
3. Steer: a full-space smooth-max (L-BFGS) and active-set minimax over the 35 cut errors plus w·(triple excess) on the
   penalised triples.
4. Release: the same descent with the pure 35-cut loss.
5. Fingerprint: the non-maximal triples (excess > 1e-6), their excesses, the 4-set excess range, whether the pattern is
   MK, and the automorphism-group order of the defect set.

Variants, in order:
- hered_all_1.5: weight 1.5 on all 56 triples;
- MK_half_2.0: weight 2 on 4 MK triples, for unequal excess;
- two_blocks: C = the 8 triples inside {0123} and {4567};
- fano+pt: C = Fano 7_3 on {0..6};
- two_blocks_sub;
- MK_minus1_sub (C = 7 MK triples);
- one_block (4 triples);
- MK_all_1.5;
- fano+pt_sub.

Budgets: steer 130 s, release 130 s, subspace 110 s. Any time left goes to kicked repeats of the best 3 variants.
Improvements are re-scored by Problem(8,4).metrics and saved atomically to best_state.npy. The log is
leave_log_1.jsonl (records with stage "fingerprint" and "variant_done" give the floor and fingerprint per pattern).

Job (from research/ame84): `python -B teams/9c278e63-b770-4261-949e-63288d6a207b/symmetry/leave.py 2600 1`
(job_s1.json: {"script": "leave.py", "args": ["2600","1"]}).

## Findings (session 1, before the job; smoke ≈ 2.5 min)
- **verified (exact enumeration):** MK is the **unique** combinatorial 8_3 configuration. Backtracking over all sets of 8
  triples on 8 points (each point in 3 triples, each pair in at most one triple) finds 840 labelled configurations, which
  form a single S8 orbit with stabiliser order 48 = 40320/840, the MK class. So "another 8_3" does not exist. Patterns
  outside the MK class must be non-linear (some pair in 2 triples, e.g. the two-blocks pattern
  {triples of 0123} ∪ {triples of 4567}, which is 3-regular), have a different count (Fano 7_3 plus a point, one block of
  4, none), or carry unequal excess. Reproduce: the inline enumeration (itertools backtracking with orbit removal under
  itertools.permutations(range(8))); its code is in the session transcript, and `leave.aut(leave.MK)` gives 48.
- **verified (re-score):** the warm start evo/best_state.npy has max_err 0.46410161513775494, and its fingerprint is
  exactly MK:
  - the 8 triples {016,034,057,123,145,247,256,367} each have excess 0.2153903 = (2√3−3)²;
  - all 70 four-sets have excess in [0.21539030917347, 0.21539030917348];
  - all pairs have excess 0;
  - Aut of the defect set has order 48.

  Reproduce: `python -B teams/9c278e63-b770-4261-949e-63288d6a207b/symmetry/leave.py 85 1 SMOKE 0` (first fingerprint
  line of leave_log_1_smoke.jsonl).
- **numerical:** with weight 1.5 on all triples, steering for 25 s pushes the cut max to 0.5454. The 8 MK triples
  split into **two classes of 4 with unequal excess**: {016,034,057,123} at 0.19571 and {145,247,256,367} at 0.20183,
  while the other 48 triples stay exactly maximal. A 20 s release goes back to 0.46465 with the split shrinking
  (0.21497 / 0.21586) and still MK, so the release moves back toward the equal-excess MK floor. Same command as above.
- **numerical:** for the Fano 7_3 plus point pattern, at most 4 of the 8 MK defects can be relabelled into Fano lines.
  The (3,3,1,1) element [0,2,4,6,1,3,5,7] of PSL(2,7), with mu = 1 and dimension 22016, has essentially zero projection
  weight from the warm start (excess 2e-4), so it is a cold start. 25 s of subspace descent reached 0.7313, with all 56
  triples non-maximal (excess about 0.008) and the four-sets at about 0.534. That was not converged.
  Reproduce: `... leave.py 75 2 SMOKE 8` (variant index after the final reorder; it was index 7 during the smoke run).
- **conjecture:** the MK pattern with equal excess is an attractor of the cut-only release from nearby states, so
  steering must move far (or start cold in another symmetry class) for the release to land in a different fingerprint.
