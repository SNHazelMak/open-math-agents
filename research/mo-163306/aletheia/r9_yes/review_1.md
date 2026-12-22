# Review 1: round 9 YES draft (`draft_1.md`)

**Verdict: no_proof.** The draft does not claim a witness, and no mechanical failure was found. Lemmas 1–4 are correct. Theorem 5 and Corollary 6 are correct as computer-assisted results, conditional on the earlier-round results they cite and restricted to the family they state.

## Mechanical screen

All reruns are in `verify/`. GAP 4.16.1 was used. The machine was shared with about 14 other GAP sessions, so wall-clock limits were tight.

### 1. Evaluator (`evolve/evaluate.ps1 <cand> 900`)

| candidate | score | valid | order | MNmatch | Gmatch | matches draft |
|---|---|---|---|---|---|---|
| cand_Q128.g | 87.142857 | false | 2048 | 0.714 | 1 | yes |
| cand_Q256.g | 87.142857 | false | 4096 | 0.714 | 1 | yes |
| cand_R53066.g | 87.142857 | false | 4096 | 0.714 | 1 | yes |

Outputs are in `verify/*.eval`. None is a witness, which is what the draft says.

### 2. Generator drivers rerun and diffed against the originals

Lines were compared after stripping the trailing CPU-time field.

- **Identical outputs** (0 substantive diffs):
  - bases4b (`ALLDONE 11371 961 78`) and bases5 (`ALLDONE 28653 845 209`).
  - census4a, census4b, census4c (64 / 91 / 138) and census5a, census5b, census5c, census5d (28 / 80 / 19 / 82).
  - correctedA (7) and correctedB (9).
  - outerA (`724 7 [144,568,0,0,12]`) and outerB (`1554 9 [0,1554,0,0,0]`).
  - exactF2 (160), checkA (72), checkB (168), finalcheck (6), compare (VISITED 2) and probe (VISITED 3).
  - small (`LINEAR [3,15,8022,3,1]`), omega5 (2074), omegabest (23), last4 (`256 [196,60,…]`) and quotient4 (12).
  - The only differences are the line numbers in "Syntax warning: Unbound global variable in evolve/evaluate.g". That file is being edited concurrently by another session.
- **bases4:** the rerun was stopped by the 600 s wall-clock limit at `VISITED 14060`, under CPU contention. All 194 lines printed are identical to the original. The original's `LIMIT 15602 …` comes from a CPU-time cap, and the draft says this split point is CPU-dependent. This is a timeout, not a discrepancy.
- **mixed4 / other4:** still running or not started when the time budget ran out. Their results are diagnostic only (§4 of the draft) and are not used in any proof.

### 3. Count checks against the §5 table

- Aut computed, rank 4: 4041 + 961 = 5002.
- Eligible: 215 + 78 = 293 = 64 + 91 + 138 for rank 4, and 209 = 28 + 80 + 19 + 82 for rank 5.
- "Rejected on mod-two Aut image order": the `SKIP` lines in the census outputs give rank 4: 26 + 18 + 34 = **78**, and rank 5: 0 + 13 + 0 + 5 = **18**. Both match.
- "Tuples tested" is the sum of `st[6]` over the `DONE` lines: rank 4 gives **60,074** and rank 5 gives **122,172**. Both match.
- outerA/outerB rows: 144 + 568 + 1554 + 12 = 2278. Last four rows: 4 · 64 = 256 = 196 + 60.

### 4. Independent lemma test (`verify/lemmatest.g`, `verify/lemmatest2.g`)

All caps are CPU time (`Runtime()`), and the scripts print the number of IDs visited.

**T1 (Lemmas 1 and 3).** Over all SmallGroups P of orders 16, 32 and 64, and of order 128 up to ID 361 (CPU cap reached), the script enumerated every normal D of index 4 with P/D ≅ C2² or C4. It checked:

- the Lemma 1 formulas for Φ(M), N', Φ(N) and Φ(N)';
- the rank formulas for d(M) and d(N);
- the fourth-power fact used in Lemma 2;
- Lemma 3's Z(M) ≤ D when every outer coset acts nontrivially on D/Φ(D);
- the Lemma 1 invariance claim. For this, extensions with the same (IdGroup(D), Aut(D)-class of the outer-action image) were compared on Id(Φ(M)'), Id(N'), Id(Φ(N)') and the lower central orders.

| order | IDs | extensions | compared | Lemma 3 cases | fails |
|---|---|---|---|---|---|
| 16 | 14 | 90 | 82 | 0 | 0 |
| 32 | 51 | 649 | 614 | 18 | 0 |
| 64 | 267 | 5781 | 5558 | 393 | 0 |
| 128 (IDs 1–360) | 360 | 2912 | 2335 | 189 | 0 |

The GAP records are cumulative, and the rows above are per-order differences. Cumulative totals are 692 IDs, 9432 extensions, 8589 comparisons, 600 Lemma 3 cases and **0 fails**.

**T2 (Lemmas 2 and 4).** Over every D of order 4, 8 and 16, giving |P| = 64, 128 and 256, the script took every order-3 t (one per conjugacy class), every involution b with c = b^t, [b,c] = 1 and c^t = bc, every α ∈ C(⟨b,t⟩) with α⁴ inner, and every admissible d. For each it built P and checked:

- **Lemma 2:** whenever d(M0) = d(N) and N∖D contains an involution, b acts nontrivially on E/U and dim E/U ≥ 3.
- **Lemma 4:** for every admissible central s, the rotated group has order 16|D|, and B→C, C→BC, z→z, D→t is a bijective endomorphism. It cycles G1→G2→G3, and B² = s0, C² = s1, (BC)² = s2.

Results (cumulative): 21 D IDs, 369 tuples, 369 built, 45 rank-equality cases with an involution and **0 Lemma 2 failures**. There were 1059 rotated builds (21 at order 8, 1038 at order 16), with **1059 Lemma 4 successes and 0 failures**. Total CPU was 31.9 s.

An earlier attempt at T2 failed because of a bug in my own `Jgrp` helper (`lemmatest.out`). It was fixed in `lemmatest2.g`; the fix does not affect the draft.

**Mechanical screen result: no failure.**

## Argument check

- **Lemma 1** (invariants depend only on D and the outer action): correct.
  - Modulo Φ(D)[D,M], the elements x², y² and [x,y] are central and are determined modulo Z(D).
  - Φ(M)' is unchanged because Z(D) is central in Φ(M)Z(D) ≤ D.
  - N' = D'[D,z], Φ(N) = Φ(D)N'⟨z²⟩ and Φ(N)' = B'[B,z²], and the lower-central recursion is right.
- **Lemma 2** (A4 acts faithfully on E/U and d(N) ≥ 4): correct.
  - The involution z²w forces d̄ ∈ X²E.
  - d(N) = 1 + r − dim U and d(M) = 2 + r − dim(B + ⟨d̄⟩).
  - If V were trivial on E/U, then B ⊆ U, a contradiction.
  - U is A4-invariant, and the normal-subgroup argument (V ⊲ A4, GL(2,2) ≅ S3) is right.
- **Lemma 3:** correct. Inner automorphisms are trivial on E, so every outer coset is noncentral and Z(M) = Z(M0) ≤ D. Central changes therefore preserve M/Z(M) and the upper central series.
- **Lemma 4:** correct.
  - J ≤ C4² × Q8 has order 32, with S², T² and [S,T] independent central involutions.
  - The relators are central, and the quotient has order 16|D|.
  - (BC)² = s2, and the rotation is consistent with the GAP conventions b^t = c, c^t = bc.
  - The coset order-multiset correction is right. The draft correctly notes that the exclusion does not depend on it.
- **Theorem 5 / Corollary 6:** the audit of `screen.g`, `bases.g`, `late.g` and `post.g` matches the description.
  - Filters: |E/U| ∈ {8,16}, b nontrivial on E/U, |F| ∈ {16,32}, and the d-conditions.
  - Coverage arguments: Sylow-3 class representatives for t, C_L(t) class representatives for α, and b = g⁻¹g^t constant on cosets.
  - The base prefilter (no repeated cyclic order ⇒ unitriangular flag ⇒ no A4) is sound.

## Issues

1. **(minor; Theorem 5, statement and §4)** The exclusion covers only the standard F1/F2 family with central twists u, v, k ∈ A = Z(M0) ∩ H, and the Lemma 4 rotations. It does not cover non-central or non-standard modifications of the cocycle. The draft largely says this, but the theorem statement should name the twist family explicitly so it is not read as "|D| = 256 is excluded".

2. **(minor; Theorem 5 and Corollary 6, dependencies)** The result is conditional on several earlier-round results:
   - round 6 (|F| ≥ 16, centralizer and central-involution restrictions);
   - round 5 Theorem 8 (rank(F) ≤ 2);
   - round 8 Corollary 28 (d(M') = 2 ⇒ |P| ≥ 8192) and round 8 NO Theorems 6, 18 and 21;
   - round 4 (no class-≤2 kernel with elementary abelian derived group);
   - the round-8 SmallGroups ID intervals (`info256.out`).

   It is also conditional on correct GAP code. Corollary 6 ("standard F1/F2 needs |P| ≥ 8192") should carry the same qualifiers and should be labelled as computer-assisted.

3. **(minor; §4 Lemma 3 application at outerA/outerB)** Since u, v, k range over all of A, the twisted M groups need not glue into one P. The draft says this, and it makes the exclusion stronger, not weaker. It should be explicit that the "unequal second centre orders" obstruction (568 + 1554 rows) compares M against N for every twist simultaneously, which `outer*.g` does.

4. **(minor; §6 reproducibility)** The bases4/bases4b split point depends on CPU speed (`LIMIT 15602`). My rerun hit the wall-clock limit at 14060 because of CPU contention, although its prefix is identical. The draft should record the exact restart ID so that anyone replaying the run gets the same split.

5. **(minor; reproducibility)** The drivers read the shared `evolve/evaluate.g`, which other sessions are editing concurrently; warning line numbers already differ between runs. The draft should pin the version of `evaluate.g` it used, for example by commit or hash.

6. **(cosmetic; §5 table)** The "rejected on mod-two Aut image order" count is 78 for rank 4, which numerically equals the bases4b eligible count. It comes from the census `SKIP` lines (26 + 18 + 34). A sentence giving its source would prevent confusion.

## proved_partial

- Lemma 1 (outer-action invariance of Φ(M)', N', Φ(N)' and the lower central orders): correct by hand, and checked on orders 16–64 and part of 128.
- Lemma 2 (A4 acts faithfully on E/U and d(N) ≥ 4 under rank equality with an involution in N∖D): correct by hand, and checked on all F1/F2 models with |P| ≤ 256.
- Lemma 3 (central twists preserve Z(M), M/Z(M) and upper central orders): correct.
- Lemma 4 (rotated central squares, with a cycling automorphism): correct by hand, and checked on 1059 models.
- Theorem 5 and Corollary 6: correct as computer-assisted, conditional statements for the stated family. All reruns reproduce the original outputs.

