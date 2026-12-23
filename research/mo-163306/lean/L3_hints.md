# L3 per-target hints

## leaf_O3_I_ab [lean]

Formalisation debt. Informal proof: L2/leaf_O3_draft.md O3.I.ab + L2/leaf_O3_review.md (paths relative to lean/). Skeleton.lean now contains a large proved Chermak-Delgado toolkit (namespaces CD, L6, L8, L10, L12, N12, N16, N18, L15, L16, Stationary, O4: Pair, Opt, cdH_eq_of_le_iso, maximal_centralizer, replacement lemmas, weight_* lemmas...). REUSE these helpers instead of re-deriving; grep the file first. If the informal argument has a gap when formalised, report it precisely.

## leaf_O3_II_ab [lean]

Formalisation debt. Informal proof: L2/leaf_O3_review.md (additional closure O3.II.ab) (paths relative to lean/). Skeleton.lean now contains a large proved Chermak-Delgado toolkit (namespaces CD, L6, L8, L10, L12, N12, N16, N18, L15, L16, Stationary, O4: Pair, Opt, cdH_eq_of_le_iso, maximal_centralizer, replacement lemmas, weight_* lemmas...). REUSE these helpers instead of re-deriving; grep the file first. If the informal argument has a gap when formalised, report it precisely.

## split_O4 [lean]

Formalisation debt. Informal proof: L2/leaf_O4_draft.md setup (1)-(2), D = FL and residual split; L2/leaf_O4_review.md sections 3-5 (paths relative to lean/). Skeleton.lean now contains a large proved Chermak-Delgado toolkit (namespaces CD, L6, L8, L10, L12, N12, N16, N18, L15, L16, Stationary, O4: Pair, Opt, cdH_eq_of_le_iso, maximal_centralizer, replacement lemmas, weight_* lemmas...). REUSE these helpers instead of re-deriving; grep the file first. If the informal argument has a gap when formalised, report it precisely.

## leaf_O4_equalSmall [lean]

Formalisation debt. Informal proof: L2/leaf_O4_draft.md equal weight q=4, D=L; review 4(b) (paths relative to lean/). Skeleton.lean now contains a large proved Chermak-Delgado toolkit (namespaces CD, L6, L8, L10, L12, N12, N16, N18, L15, L16, Stationary, O4: Pair, Opt, cdH_eq_of_le_iso, maximal_centralizer, replacement lemmas, weight_* lemmas...). REUSE these helpers instead of re-deriving; grep the file first. If the informal argument has a gap when formalised, report it precisely.

## leaf_O4_equalMixedTwo [lean]

Formalisation debt. Informal proof: L2/leaf_O4_draft.md (no equal weight with a=2, j=4) (paths relative to lean/). Skeleton.lean now contains a large proved Chermak-Delgado toolkit (namespaces CD, L6, L8, L10, L12, N12, N16, N18, L15, L16, Stationary, O4: Pair, Opt, cdH_eq_of_le_iso, maximal_centralizer, replacement lemmas, weight_* lemmas...). REUSE these helpers instead of re-deriving; grep the file first. If the informal argument has a gap when formalised, report it precisely.

## leaf_O4_strictTwo [lean]

Formalisation debt. Informal proof: L2/leaf_O4_draft.md strict weight, central case (paths relative to lean/). Skeleton.lean now contains a large proved Chermak-Delgado toolkit (namespaces CD, L6, L8, L10, L12, N12, N16, N18, L15, L16, Stationary, O4: Pair, Opt, cdH_eq_of_le_iso, maximal_centralizer, replacement lemmas, weight_* lemmas...). REUSE these helpers instead of re-deriving; grep the file first. If the informal argument has a gap when formalised, report it precisely.

## leaf_O4_strictMixedSmall [lean]

Formalisation debt. Informal proof: L2/leaf_O4_draft.md (mixed projection j=4 forces a>=4) (paths relative to lean/). Skeleton.lean now contains a large proved Chermak-Delgado toolkit (namespaces CD, L6, L8, L10, L12, N12, N16, N18, L15, L16, Stationary, O4: Pair, Opt, cdH_eq_of_le_iso, maximal_centralizer, replacement lemmas, weight_* lemmas...). REUSE these helpers instead of re-deriving; grep the file first. If the informal argument has a gap when formalised, report it precisely.

## leaf_O4_strictFour [lean]

Formalisation debt. Informal proof: L2/leaf_O4_draft.md (excluding e=4, j=2 and remaining index) (paths relative to lean/). Skeleton.lean now contains a large proved Chermak-Delgado toolkit (namespaces CD, L6, L8, L10, L12, N12, N16, N18, L15, L16, Stationary, O4: Pair, Opt, cdH_eq_of_le_iso, maximal_centralizer, replacement lemmas, weight_* lemmas...). REUSE these helpers instead of re-deriving; grep the file first. If the informal argument has a gap when formalised, report it precisely.

## leaf_O9 [lean]

Formalisation debt. Informal proof: L2/leaf_O9_draft.md + L2/leaf_O9_review.md (ACCEPT) (paths relative to lean/). Skeleton.lean now contains a large proved Chermak-Delgado toolkit (namespaces CD, L6, L8, L10, L12, N12, N16, N18, L15, L16, Stationary, O4: Pair, Opt, cdH_eq_of_le_iso, maximal_centralizer, replacement lemmas, weight_* lemmas...). REUSE these helpers instead of re-deriving; grep the file first. If the informal argument has a gap when formalised, report it precisely.

## leaf_O1 [math]

CYCLE 2. Start from L2/leaf_O1_draft.md and L2/leaf_O1_review.md: the review accepts the split O1a/O1b/O1c (closed with the lift choice and rank argument given in the review) and O1d open, and warns NOT to use the draft's unqualified level-one inequality. Write the final split cleanly (so it can be encoded) and attack O1d. leaf_O5 is the same plane-transport lemma at r = 1: say explicitly whether your O1d argument transfers. Lean statement in Skeleton.lean is authoritative; the docstring cites sources.

## leaf_O5 [math]

CYCLE 2 (cycle 1 was folded into leaf_O1 in L2). Plane transport at r = 1. Read L2/leaf_O1_draft.md and L2/leaf_O1_review.md (the O1a-c closures and the O1d obstruction) and adapt to r = 1: either the same split with the r=1 analogues of O1a-c closed, or a direct proof. Lean statement: leaf_O5 in Skeleton.lean. Lean statement in Skeleton.lean is authoritative; the docstring cites sources.

## leaf_O2 [math]

CYCLE 2. L2/leaf_O2_draft.md + L2/leaf_O2_review.md: review accepts the exclusions in sections 2, 3a-3d, 4, 4a as sub-branch closures (fill the two small justification gaps the review lists, and add the omitted fact a != 2), the section 5 remainder is exhaustive and open, and it gives |P| >= 2^15. Produce the clean split for encoding and attack the section 5 remainder. Lean statement in Skeleton.lean is authoritative; the docstring cites sources.

## leaf_O3_I_na [math]

CYCLE 2 of O3. O3.I.na = full transport, nonabelian D. Read L2/leaf_O3_draft.md + L2/leaf_O3_review.md: the abelian-D halves were closed; understand exactly where nonabelian D breaks that argument (e.g. D' != 1 lets D-conjugation move the transported subgroups) and try to recover it via D' <= Phi, the CD-duality toolkit, or a descent mod D' / mod Z(D) cap D'. Lean statement in Skeleton.lean is authoritative; the docstring cites sources.

## leaf_O3_II_na [math]

CYCLE 2 of O3. O3.II.na = middle transport, nonabelian D. Read L2/leaf_O3_draft.md + L2/leaf_O3_review.md (abelian-D halves closed, incl. the additional closure O3.II.ab in the review). Attack the nonabelian-D middle-transport case; descents by characteristic subgroups of D (D', Z(D), Omega_1) are the natural tools. Lean statement in Skeleton.lean is authoritative; the docstring cites sources.

## leaf_O4_equalEven [math]

CYCLE 2 of O4, equal-weight residuals: cover BOTH leaf_O4_equalEven (e >= 4, j = 2) and leaf_O4_equalMixed (e >= 4, j = 4) — a single argument if possible. Read L2/leaf_O4_draft.md + L2/leaf_O4_review.md: the five closed sub-cases show which parameter values die and how (e = 1,2 vs e >= 4); find what the closed arguments use about e small, and either remove that dependency or induct on e via a descent. Lean statement in Skeleton.lean is authoritative; the docstring cites sources.

## leaf_O4_strictEven [math]

CYCLE 2 of O4, strict-weight residuals: cover BOTH leaf_O4_strictEven (e >= 8, j = 2) and leaf_O4_strictMixed (e >= 8, j = 4). Read L2/leaf_O4_draft.md + L2/leaf_O4_review.md (closed: strictTwo, strictMixedSmall, strictFour). Identify why e >= 8 escapes and try a descent or a counting argument on m(P) = 4 m(D). Lean statement in Skeleton.lean is authoritative; the docstring cites sources.

## leaf_O6 [math]

CYCLE 2. Read L2/leaf_O6_draft.md + L2/leaf_O6_review.md (verdict major): the split is usable AFTER correcting the definition of parity (as printed 'odd' includes residue-2 lifts) and weakening the mixed-case 'iff'. Redo the split correctly, close what genuinely closes (both-odd under the corrected definition?), and attack the both-even case. The review's semidirect-product control F2^6 : (C2 x C2 x C4) is a useful test model. Lean statement in Skeleton.lean is authoritative; the docstring cites sources.

## leaf_O7 [math]

CYCLE 2. Read L2/leaf_O7_draft.md + L2/leaf_O7_review.md (NO_PROOF; most of the reduction checks out with local repairs; no sub-branch closes without an extra order hypothesis the skeleton lacks). Take the reduction, apply the repairs, and either remove the need for the order hypothesis (the skeleton has minimality: use a sub-witness/descent instead of an order bound) or split precisely. Lean statement in Skeleton.lean is authoritative; the docstring cites sources.

## leaf_O8 [math]

CYCLE 2. Read L2/leaf_O8_draft.md + L2/leaf_O8_review.md: split O8a (one rank-one line) / O8b (two) is valid, both open; the review's binary-vector models show zero-line models lack the CD length condition of Lemma 4. Attack O8a and O8b; use the CD length condition as the key constraint. Lean statement in Skeleton.lean is authoritative; the docstring cites sources.

## leaf_O1_c2 [yes]

O1/O5 plane transport: minimal witnesses here need |P| >= 2^17 (O5: 2^16), but a NON-minimal witness of any order is acceptable. Near-miss lessons from L2 are in lean/L2/<leaf>_yes.md and yes_<leaf>/cand_*.g — start from them, do not repeat failed shapes. Every L2 near-miss failed on M ~ N symmetry or abelianization matching: design the exotic isomorphism M ~ N first (e.g. P = N : <t> style constructions where t induces an outer-like map, or fibre products / central products glued so that a swap of factors realises M ~ N). A non-minimal witness is fine (it still answers YES); the evaluator caps at 2^14 — above that use a targeted GAP check of the exact conditions.

## leaf_O2_c2 [yes]

(2,1), H_P not <= N, H_P <= K; L2 best 68.9. The L2 draft's local q=2 / q=4 models (orders 2048 / 8192) are natural seeds. Near-miss lessons from L2 are in lean/L2/<leaf>_yes.md and yes_<leaf>/cand_*.g — start from them, do not repeat failed shapes. Every L2 near-miss failed on M ~ N symmetry or abelianization matching: design the exotic isomorphism M ~ N first (e.g. P = N : <t> style constructions where t induces an outer-like map, or fibre products / central products glued so that a swap of factors realises M ~ N). A non-minimal witness is fine (it still answers YES); the evaluator caps at 2^14 — above that use a targeted GAP check of the exact conditions.

## leaf_O3_I_na_c2 [yes]

(2,1), H_P = P, nonabelian D (both O3 nonabelian halves). Abelian D is excluded, so D' != 1 is required. Near-miss lessons from L2 are in lean/L2/<leaf>_yes.md and yes_<leaf>/cand_*.g — start from them, do not repeat failed shapes. Every L2 near-miss failed on M ~ N symmetry or abelianization matching: design the exotic isomorphism M ~ N first (e.g. P = N : <t> style constructions where t induces an outer-like map, or fibre products / central products glued so that a swap of factors realises M ~ N). A non-minimal witness is fine (it still answers YES); the evaluator caps at 2^14 — above that use a targeted GAP check of the exact conditions.

## leaf_O4_equalEven_c2 [yes]

(1,1), b=1, s=1 residuals: e >= 4 (equal weight) or e >= 8 (strict weight), j in {2,4}. L2/leaf_O4_yes.md has the L2 attempts. Near-miss lessons from L2 are in lean/L2/<leaf>_yes.md and yes_<leaf>/cand_*.g — start from them, do not repeat failed shapes. Every L2 near-miss failed on M ~ N symmetry or abelianization matching: design the exotic isomorphism M ~ N first (e.g. P = N : <t> style constructions where t induces an outer-like map, or fibre products / central products glued so that a swap of factors realises M ~ N). A non-minimal witness is fine (it still answers YES); the evaluator caps at 2^14 — above that use a targeted GAP check of the exact conditions.

## leaf_O6_c2 [yes]

(1,1), b=2, independent characters; review's semidirect control F2^6:(C2 x C2 x C4) is a seed (not a witness). Near-miss lessons from L2 are in lean/L2/<leaf>_yes.md and yes_<leaf>/cand_*.g — start from them, do not repeat failed shapes. Every L2 near-miss failed on M ~ N symmetry or abelianization matching: design the exotic isomorphism M ~ N first (e.g. P = N : <t> style constructions where t induces an outer-like map, or fibre products / central products glued so that a swap of factors realises M ~ N). A non-minimal witness is fine (it still answers YES); the evaluator caps at 2^14 — above that use a targeted GAP check of the exact conditions.

## leaf_O7_c2 [yes]

(1,1), b=2, common, s=1; L2 best 65.7 (identical abelianizations C4^2 x C2^3, derived C2^4, but MN-match 0.5). Near-miss lessons from L2 are in lean/L2/<leaf>_yes.md and yes_<leaf>/cand_*.g — start from them, do not repeat failed shapes. Every L2 near-miss failed on M ~ N symmetry or abelianization matching: design the exotic isomorphism M ~ N first (e.g. P = N : <t> style constructions where t induces an outer-like map, or fibre products / central products glued so that a swap of factors realises M ~ N). A non-minimal witness is fine (it still answers YES); the evaluator caps at 2^14 — above that use a targeted GAP check of the exact conditions.

## leaf_O8_c2 [yes]

(1,1), b=2, common, s>=2, q=4, H_N D = N; L2 best 77.5 at order 8192 (MN-match 0.5, Gmatch 1: the three overgroups ARE isomorphic, only M ~ N fails!). Start from L2/yes_leaf_O8/cand_*.g and sym_search_filtered.g; target: repair M ~ N while keeping the three overgroups isomorphic. Near-miss lessons from L2 are in lean/L2/<leaf>_yes.md and yes_<leaf>/cand_*.g — start from them, do not repeat failed shapes. Every L2 near-miss failed on M ~ N symmetry or abelianization matching: design the exotic isomorphism M ~ N first (e.g. P = N : <t> style constructions where t induces an outer-like map, or fibre products / central products glued so that a swap of factors realises M ~ N). A non-minimal witness is fine (it still answers YES); the evaluator caps at 2^14 — above that use a targeted GAP check of the exact conditions.
