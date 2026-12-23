# Faithfulness review L1: `lean/Skeleton.lean` against `lean/CASETREE.md`

## Checker result (unchanged file)

`py lean\check.py lean\Skeleton.lean` returned `RESULT rc=0 errors=0 sorries=25`.

I also checked a scratch copy, since deleted, that appended `#print axioms`:

- `disproof`: `[propext, sorryAx, Classical.choice, Quot.sound]`. The `sorryAx` comes only from the intended leaf and split placeholders.
- `leaf_L2`, `leaf_L4` and `descent`: `[propext, Classical.choice, Quot.sound]`. These are sorry-free.

## Checklist

1. **MainStmt is the upstream statement.** PASS. I compared it with the body of `OMA.S_mo_163306.main` in `statements/mo-163306.lean` after normalising whitespace, and the two are identical. The `Four` and `Klein` abbreviations appear only in `Witness`, and `disproof` builds a `Witness` from a `MainStmt` proof by definitional unfolding.
2. **Assembly has no sorry.** PASS.
   - `disproof`, `no_minWitness`, `branch22`, `branch21` and `branch11` contain no `sorry`. They only call `exists_minWitness` (proved), the `split_*` lemmas and the `leaf_*` lemmas.
   - Every split is either proved or a documented CLOSED-VERIFIED `sorry`.
3. **Leaf and split statements are faithful.** PASS, with the minor notes below.
4. **All OPEN leaves O1–O9 appear.** PASS. Each has the CASETREE path hypotheses: O1 (2,2), O2 and O3 (2,1), O4 and O5 (1,1) with b = 1, O6–O9 (1,1) with b = 2.
5. **No hidden axioms.** PASS.
   - A grep for `axiom`, `native_decide`, `admit`, `implemented_by`, `unsafe`, `opaque`, `extern` and `set_option` finds nothing.
   - The definitions (`Rule`, `elementaryCenter`, `centerRule`, `squareRule`, `CD.*`, `r`, `s`, `d`, `b`, `q`, `imageN`, `Independent`, `Common`, `Safe`, `Branch`) contain no `sorry`.
   - `decide` is used only on `Four` and `Klein`.

## Sorry accounting (25)

- OPEN math (9): O1, O2, O3, O4, O5, O6, O7, O8, O9.
- Formalisation debt for CLOSED-VERIFIED results (16):
  - 13 leaves: L3, L6, L7, L8, L9, L10, L11, L12, L13, L14, L15, L16, L17.
  - 3 splits: `split_N12` (c3 H5.5/H5.7), `split_N16` (c3 H5.7), `split_N18` (c3 H5.5).
- Proved in Lean, with no sorry: L1, L2, L4, L5, the descent lemma F13 (`descent`), F12 (`rank_bounds`), `r_le_s`, and the splits N0–N11, N13–N15, N17 and N19.
- The `|P| >= 8192` bound and r13 are not used, so there is no CONDITIONAL leaf. Every leaf cites only sources outside the do-not-cite lists.

## Definition audit (non-vacuity)

The hypotheses are consistent with the intended objects:

- `Witness` copies the six conjuncts of `main` exactly.
- `IsMinWitness` quantifies over all smaller witnesses `Q : Type`.
- `B X` is the elementary centre Ω₁Z(X), evaluated on the abstract group ↥X. `mem_B` proves the intended characterisation. This gives U, W, R and S_D.
- `CD.weight` is |A|·|C_G(A)| in the abstract group. `CD.greatest` is the join of the maximum-weight subgroups, which is H_X by the CD lattice theorem. `bottomRule` is C(H_X) = K_X.
- Both CD rules are proved to be isomorphism-invariant.
- `imageN` is |H_N D / D|.
- `q` is `[H_M : H_D ⊓ H_M]`, which equals the source's [H_M : H_D] once H_M ∩ D = H_D (c3 H5.5).
- `Common` and `Independent` are stated through the kernels K_{G_v} of the H5.7 characters.

No definition makes a branch hypothesis impossible.

## Issues

1. **(minor; `Witness.d`, `Witness.b`, leaves L6, L16, L17, O6–O9 and `split_N16`)** `d` and `b` are defined as the maximum over the three lines, not as "the common value".
   - Hypotheses of the form `2 ≤ d` or `b = 2` therefore only say that *some* line has that value. This makes those leaves formally slightly stronger than the source statements.
   - The gap is covered by facts proved in the sources: d is independent of v (F8/F11, c2/test2 H2.5 and c3 H5.1), and b is independent of v (c3 H5.5 and H5.7).
   - Whoever proves these leaves must first re-derive uniformity, which is extra formalisation debt hidden inside the leaves.
   - For `b = 1` and `d ≤ …` hypotheses the max encoding is equivalent or stronger, so there is no issue.
   - No change was made: the choice is sound and documented in the comment above `lineMax`.
2. **(minor; `split_N18`)** The CASETREE node N18 sits below "b = 2, common characters". The Lean split drops those two hypotheses and assumes only `Branch 1 1` (which includes minimality) and `2 ≤ s`.
   - This is still faithful. c3 H5.5 proves q ∈ {1,2,4} for d = 1 and s ≥ 2 without any assumption on b, and q = 1 ⇔ H_M ≤ D is excluded by `moving`.
3. **(info; `Independent`)** The Lean predicate is "the three K_{G_v} are pairwise distinct". c3 H5.7 states linear independence of the λ_i.
   - The two are equivalent: an odd relation fails on W, and a pair equality is excluded in H5.7.
   - So `split_N16` is faithful to the H5.7 dichotomy, and `leaf_O6` is the CASETREE O6.
4. **(info; `leaf_L4`)** CASETREE marks L4 as "CLOSED-ELEMENTARY given F8, F13". The Lean proof avoids F8 by a square-subgroup comparison and is fully proved, so there is no faithfulness risk.
5. **(info; docstrings)** Status tags and sources in the docstrings match the CASETREE leaf table. L2 and L4 are proved even though they are tagged as sources.

No faithfulness defects requiring changes were found, so **Skeleton.lean was not modified**.

## Counts after review (no changes)

compiles = true, sorries = 25, open math sorries = 9, formalisation debt sorries = 16, open leaves not encoded = 0.
