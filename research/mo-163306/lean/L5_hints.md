# L5 hints (Phase 2, round L5; 2026-12-23)

State at L5 start: Skeleton.lean has 20 sorries. O5 is CLOSED in maths (two cross-family ACCEPTs, see CASETREE "## L4b results"), which leaves 11 OPEN maths leaves. **READ CASETREE.md section "## L4b results" FIRST.** Its table lists, for each leaf, the sub-cells already CLOSED (accepted; do NOT redo them) and the OPEN residual sub-cells. Your job is the residuals only.

New elementary NO-side facts you may use (proofs are in L4b/_results/L4b_leaf_O6_plane_s1_strict_c2rep_yes.json; re-check them yourself, they are short):
- Lemma C (every witness): each G_i∖N contains exactly (inv(P)−inv(N))/3 involutions. So either all three lines carry exterior involutions or none does, and a 2+1 split is impossible.
- Lemma Y1 (planeStrict): B=K_N has no elementary abelian complement in N (likewise C=K_M in M).
- Lemma C′ (planeStrict): exhaustive split (a) every line has exterior involutions (forced if C is elementary) / (b) Ω1(P) ≤ D.

Common instructions: Skeleton.lean's Lean statement is authoritative (read the leaf's docstring). Goal is a complete proof of the leaf (⇒ False), OR closure of as many residual sub-cells as possible, with the rest stated precisely. Screen every lemma mechanically with GAP (C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime, small groups of order ≤64/128) before relying on it. The do-not-cite list and accepted facts are in aletheia/CONTEXT.md and lean/CASETREE.md. BOTH DIRECTIONS: if a residual looks consistent, write down the exact constraints that a witness in it would satisfy (for the YES side). Also say whether your argument transfers to sibling leaves.

## leaf_O2 [math]

CYCLE 4. Read L4b/leaf_O2_draft.md and L4b/leaf_O2_review.md. The review accepts both (α) rows AND shows that (β) closes in both rows (Ω1(P) ⊄ H ⇒ J=[C,K] is a descending rule ⇒ smaller witness). It also gives a partial descent when e′=3 and E ⊄ R (the line XC∩YC descends). Only branch (γ) survives, plus the other eight L3 rows. First write the repaired, cleaned exhaustive case list for O2 with the (α)/(β) closures. Then attack (γ): Ω1(P) ≤ H. Try to combine it with Lemma C (all lines or none) and the e′=3 partial descent, and handle e′=4.

## leaf_O4_equalMixed [math]

CYCLE 4. Read L4b/leaf_O4_equalMixed_draft.md and its review. The review verdict was no_proof: Lemma J is usable; Lemma H is true, but its second sentence needs the two-line fix given in the review. From L4, κ=1 always, so A1/B1 are vacuous. Produce an exhaustive split with at least one closed cell, using Lemma J and corrected H plus Lemma C. Try especially a descent rule (an intrinsic characteristic subgroup J with α(J)=J) in the style of the O2 (β) argument.

## leaf_O4_strictEven_fullLarge [math]

CYCLE 4. Read L4b/leaf_O4_strictEven_fullLarge_draft.md and its review (MAJOR: correct, but only for k=4). Residual: k ≥ 8. Find where the k=4 argument uses k=4, and generalise it (induction on k via a characteristic quotient? a 2-adic valuation count?). Alternatively, split k ≥ 8 into a closable part plus a precise residual.

## leaf_O4_strictEven_partialOne [math]

CYCLE 4. Read L4b/leaf_O4_strictEven_partialOne_draft.md and its review (no_proof, but the exhaustive split is verified). The residual cells are aOne_alpha_eps0, aOne_alpha_eps1, aOne_beta and aLarge. Close as many as you can. Start with aOne_beta and aLarge, and test the Lemma C involution balance and the O2 (β) descent trick on each.

## leaf_O4_strictEven_partialLarge [math]

CYCLE 4. Read L4b/leaf_O4_strictEven_partialLarge_draft.md and its review (ACCEPT as a split). Residuals:
- (i) s_B=2, ¬deep, inner, movingSquare, z∉K, zy∈Φ(N′), I non-elementary;
- (ii) s_B=2, deep, ¬clean, largeMap (I non-elementary or k≥8);
- (iii) s_B ≥ 4.
Attack (iii) first: generalise the s_B=1,2 closures. Then attack (i) and (ii).

## leaf_O4_strictMixed [math]

CYCLE 4. Read L4b/leaf_O4_strictMixed_draft.md and its review (ACCEPT as a split; fullFour closed). Residuals: fullEight, fullLarge and partial. Generalise the fullFour argument to fullEight/fullLarge; the strictEven fullEight Lean leaf (proved) and the fullLarge k=4 proof may transfer.

## leaf_O6_plane_s1_eq [math]

CYCLE 4. Read L4b/leaf_O6_plane_s1_eq_draft.md, its review and L4b/_results/L4b_leaf_O6_plane_s1_eq_math.json. E4a and E2a are closed (E2a via the Prop 3 cyclic-top obstruction). Residuals: E4b, E4c, E2b, E2c and E2d. Try the Prop 3 obstruction and Lemma C′ on each.

## leaf_O6_plane_s1_strict [math]

CYCLE 4. Read L4b/leaf_O6_plane_s1_strict_draft.md and its review. The review is MINOR: the closure (C non-elementary with C² ≤ B²) is proved; the split S2/S4a/S4b is exhaustive only after the review's two-line repair; and the draft's repaired L4 and transfer paragraph must not be copied. Use Lemma Y1 (B has no elementary complement), Lemma C′ and L4b/leaf_O6_plane_s1_strict_yes.md (why all YES amalgam families failed; this may be a NO-proof sketch) to attack S2 (imageN=2), S4a and S4b.

## leaf_O6_line_evenEven_s1_big [math]

CYCLE 4. Read L4b/leaf_O6_line_evenEven_s1_big_draft.md, its review and L4b/_results/L4b_leaf_O6_line_evenEven_s1_big_review.json. Three sub-branches are closed. Residuals: imgEven and imgMixed. Note Lemma C: the L3/L4 near-witness (line-shaped, order 8192, score 91.43) fails exactly by a 2+1 split of exterior involutions, which Lemma C forbids. Can you prove that, in imgEven/imgMixed, exterior involutions are forced onto one line?

## leaf_O7 [math]

CYCLE 4. Read L4b/leaf_O7_draft.md and its review (MINOR: the new exclusion O7.I.zIn-allz is valid for both λ; two proof repairs needed; the false rank formula must be removed). Repair the draft first. Then list all O7 cells, closed and open (including the L3 closures O7.II.c1..c5 and n2), and attack the open ones.

## leaf_O6_plane_strict_y5 [yes]

YES cycle following the "Next YES step" (5) in L4b/leaf_O6_plane_s1_strict_yes.md: K_Y abelian of index 8, Y/K_Y containing a non-split C4, and C elementary, so that exterior involutions are symmetric across the three lines by construction (Lemma C requires equal counts on all three lines). Read that file and L4b/_results/L4b_leaf_O6_plane_s1_strict_c2rep_yes.json first. Keep 8192 ≤ |P| ≤ 16384 (proved lower bound; evaluator cap). Evaluate with `pwsh -File evolve\evaluate.ps1 <cand.g> 900` from the work dir. Report the score and the exterior involution counts per line for each candidate.

## leaf_O6_plane_s1_eq_y [yes]

YES cycle in O6_plane_s1_eq residuals E4b/E4c/E2b–E2d. Read L4b/leaf_O6_plane_s1_eq_yes.md (best 85, cand_7) and the draft/review for the cell definitions. Build candidates in a residual cell, with all three lines carrying equal exterior involution counts (Lemma C). Use the same size bounds and evaluator as above.

## leaf_O4_strictEven_partialLarge_y [yes]

YES cycle in O4_strictEven_partialLarge residual (iii) s_B ≥ 4 or (i). Read L4b/leaf_O4_strictEven_partialLarge_yes.md (best 74.29) and the draft/review. Use the same size bounds and evaluator as above.

## leaf_O7_y [yes]

YES cycle in leaf_O7's open cells (see L4b/leaf_O7_draft.md and review). Start by writing down the precise constraints of the open cells; then build pc-presented candidates. Use the same size bounds and evaluator as above.
