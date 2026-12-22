# Review 1 of r8_yes/draft_1.md (verifier: opus, round 8, YES track)

**Verdict: no_proof.** The draft does not claim a witness or a solution of MO 163306. It claims these partial results:
- Lemmas 1–7 about the moved-A4 families F1/F2;
- computational closure of F1/F2 at |D| = 128 (conditional on the proved facts in CONTEXT.md);
- exclusion of |D| = 256 for d(D) ≥ 6, plus a sample at ranks 4–5;
- three near-miss candidates.

The mechanical screen found no discrepancy. Every lemma I read is correct, with the minor presentation issues listed below.

## Mechanical screen (done before reading the prose)

### A. Evaluator: `pwsh -File evolve\evaluate.ps1 <file> 900`

| candidate | score | valid | \|P\| | matches draft / stored .eval |
|---|---|---|---|---|
| cand_128_1621.g | 87.142857 | false | 2048 | yes |
| cand_256_53064.g | 87.142857 | false | 4096 | yes |
| cand_256_53089.g | 80.714286 | false | 4096 | yes |

None of the candidates is a witness, which agrees with the draft.

### B. Reruns of the generator's GAP scripts

Outputs were compared line by line after stripping trailing timing fields.

**Identical outputs:**
- `replay.g`: 19 CHECK lines.
- `checkrank.g`: RANK lines with 1 + 16 + 4 = 21 mod-2 matches, all of which fail mod 4.
- `checksmall.g` and `verify128.g`: MARK/GROUPS/SHAPES/PDER, with |P'| = 64 and |J| = 4 for all three candidates. The invariants separating M from N match the draft:
  - 1621: M has 64 elements squaring to one, N has 80; classes 4 vs 5.
  - 53064: cyclic centres of order 4; classes 4 vs 5.
  - 53089: Z(M) ≅ C2⁵ vs Z(N) ≅ C2⁴.
- `scan128a`, `scan128b`, `scan256a`, `scan256b`, `order256b` and `postall`.
- `posttail`: 183/183 SHAPE lines.
- `high1`: 3223/3223 lines.

**Partial matches:**
- `high2`: all 90 DONE/ALLDONE lines are identical, and so are the first 11 fields of every ROW line. Only the automorphism representatives printed inside ROW lines differ, because GAP chooses conjugacy-class representatives nondeterministically. The histograms and the verdict are unaffected.
- `high3`: the first 196 of 802 lines are identical, which is as far as the rerun got under my time budget.
- `bases128`: the first 24 of 245 lines are identical, again limited by the time budget.

**Checks with `audit.py`:**
- order 128: 243 bases; histograms [430,124,80,0,0] and [954,284,336,8,0]; 2216 rows.
- order 256: 250 unique eligible bases. In the high runs, 233 bases are listed and there are 233 DONE lines, with histograms [4424,5626,1230,916,16] and [18756,15712,4190,2080,802].
- postall 730/24/80 and posttail 176.
- Every saved .out file ends with ALLDONE and has no LIMIT or error lines.
- `info256.out` confirms that SmallGroup ids 55626–56091 are exactly the groups of order 256 with rank 6 or 7.

### C. Independent lemma test (`vrf_lemmas.g`, my own code)

The script enumerates every configuration (D, t, α, b, d) up to Aut(D)-conjugacy. It builds P = D⟨z,b,c⟩ directly and tests:
- **Lemma 1:** the marking, and IdGroup of the three G_i.
- **Lemma 2:** the formulas for N' and M'; P' ≤ N' when the action is nonfaithful; Z(M) ≤ D when V acts nontrivially on W.
- **Lemma 3:** abelian D with M ≅ N forces |M'| ≤ 8.
- **Lemma 4:** the norm condition d̄ ∈ X²T when N∖D contains an involution, the elementary-abelian claim, and the Burnside step.
- **Lemma 5:** M ≇ N when d(D) ≤ 3 and α is trivial on F0, plus the mod-4 chain.
- **Lemma 6:** the transversal agrees with brute force, and ord(α) divides |D|.
- **Lemma 7:** the abelianisation formula for k = 2..32, and the formula for coset powers and orders.

**Results.**
- |D| ∈ {2,4,8,16}, so |P| from 32 to 256: **759 configurations, 0 failures.** Coverage:
  - 42 configurations with V acting faithfully and 717 nonfaithful;
  - Lemma 4 invariant cases: 479; Lemma 4 elementary-abelian cases: 207;
  - Lemma 5 cases: 696; Lemma 6 cases: 193; Lemma 7 cases: 759.
  - No configuration had M ≅ N, consistent with the earlier exhaustive exclusion up to order 256.
- |D| = 32 (|P| = 512) and |D| = 64 with rank ≤ 3 (|P| = 1024): **not completed.** Single Aut(D) enumerations ran past the per-run time cap and produced no lines. This is not a failure, but these orders are untested by my own code.

**Untriggered hypotheses.** The hypotheses of Lemma 3 (abelian D with M ≅ N) and of the Lemma 5 mod-4 chain never occur at |D| ≤ 16. These two lemmas are therefore checked mechanically only through the generator's `rank.g` abelian models (21 mod-2 matches, all of which fail mod 4) and otherwise only by reading the proofs. Because the hypotheses never fire, this is not a counterexample.

**Mechanical result: no failure.**

## Lemma-by-lemma reading

- **Lemma 1 (construction).** The relations define P of order 16|D|. The central relation z⁴ = d with d ∈ Z(D) ∩ Fix(α, t) is consistent. t permutes the three G_i cyclically. **Correct.**
- **Lemma 2 (N', M', faithfulness).** The commutator formulas are correct. The faithful/nonfaithful dichotomy follows from the list of normal subgroups of A4 together with Theorem B in CONTEXT.md. The classification for |W| ≥ 8 is correct, and so is Z(M) ≤ D. **Correct.**
- **Lemma 3 (abelian D).** Both pairing cases give |M'| ≤ 4. The remaining case gives |M'| ≤ |[D,c]|·|[D,bz²]| ≤ 2·4 = 8, which contradicts |M'| ≥ 16. The "rotation" step is valid as t²-conjugation in Aut(D). **Correct** (see issue 2).
- **Lemma 4 (norm condition).** The norm equation d·x^{α²}·x = 1 is correct, as are the projection by 1 + t + t² and the bound dim T ≥ 3. **Correct** (see issue 3).
- **Lemma 5 (d(D) ≤ 3).** I verified each step in full: α is trivial on F0; the rank count; R ≅ C4²; B = S ⊕ U with S = C2; d = 0; and |N^ab/4| ∈ {128, 32}, which is never 64 = |M^ab/4|. **Correct.**
- **Lemma 6 (transversal).** The transversal is complete. ord(α) divides |D| for nonabelian D. **Correct.**
- **Lemma 7 (abelianisation and powers).** I checked the formula by hand, including the lcm case. **Correct.**
- **`screen.g` filters.** Every filter is justified by a lemma: the n = 128 fixed-vector filter, the Tight8 filters taken from Lemma 4, and the M^ab/N^ab and order-profile invariants. Isomorphism tests are applied only after the invariant filters, so no false negative can arise from a filter.

## Issues

1. **(minor) §0 context.** The draft says CONTEXT.md "ends with round-6 material". This is false: CONTEXT.md contains a Round 7 section. The draft's use of the Round 7 facts is nevertheless consistent with it.
2. **(minor) Lemma 3, pairing case.** The draft writes "z² ∈ B". The correct statement is z²x ∈ B for some x ∈ D. Because D is abelian, both elements act on D in the same way, so the bound is unaffected.
3. **(minor) Lemma 4, last step.** The "successive squarings" argument that Y is elementary abelian is terse. It is correct, but it should cite Burnside's basis theorem or Gorenstein, *Finite Groups*, 5.1.4, and spell out the step.
4. **(minor) Test coverage.** The Lemma 3 and Lemma 5 chains never fire at small orders, so their mechanical support rests on the `rank.g` models. My own test reached only |D| ≤ 16. Adding a targeted test at |D| = 32 and 64 would strengthen them.
5. **(minor, honest scope) |D| = 256.** The exclusion covers only d(D) ≥ 6, plus a sample at ranks 4–5. The draft states this correctly; it must not be cited as "F1/F2 closed at |D| = 256".
6. **(minor) Reproducibility.** The ROW lines of the high runs contain nondeterministic conjugacy-class representatives. Only the histograms and DONE lines are reproducible, and the draft should say so.
7. **(minor) Candidate description.** The description of 53064 as "a central-product extension of 1620/1621" was not checked independently. It affects nothing proved.
8. **(scope) Conditional exclusions.** Every F1/F2 exclusion is conditional on the CONTEXT facts |N'| ≥ 16 and Theorem B, and on the correctness of `screen.g`. I read `screen.g` and reran it, but the result is computational, not a pen-and-paper proof.

## proved_partial (checked and found correct)

- Lemma 1: F1/F2 construction and marking.
- Lemma 2: formulas for N' and M', faithfulness dichotomy, Z(M) ≤ D.
- Lemma 3: abelian D is impossible in F1/F2.
- Lemma 4: norm condition and elementary-abelian reduction.
- Lemma 5: d(D) ≤ 3 is impossible in F1/F2.
- Lemma 6: transversal completeness and ord(α) | |D|.
- Lemma 7: abelianisation and power formulas.
- Computational: F1/F2 at |D| = 128 have no witness, conditional on CONTEXT.md (reproduced).
- Computational: F1/F2 at |D| = 256 with d(D) ≥ 6 have no witness (reproduced), and the sampled ranks 4–5 are clean.
- The three candidates score 87.14, 87.14 and 80.71 and are not witnesses.
