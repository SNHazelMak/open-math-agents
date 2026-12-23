# L6 hints (Phase 2, round L6; 2026-12-23)

State: Skeleton.lean has 14 sorries after the L4c/L4d Lean merges (being finalised). There are 11 OPEN maths leaves, and L5 closed none: the flat counter is 1/5, so a leaf must be CLOSED in full to move the metric. **READ CASETREE.md section "## L5 results" FIRST.** For your leaf it lists the accepted closed sub-cells (do not redo them) and the CURRENT residual cells. Your job is to close ALL the residual cells of your leaf: a complete proof of the leaf. Partial splits are worth much less this round. If you cannot close everything, close the largest number of residual cells you can, and state precisely what remains.

Read your leaf's L5 draft and review (L5/<leaf>_draft.md, L5/<leaf>_review.md; for O4_equalEven, L4b/leaf_O4_equalEven_draft.md + L4d/leaf_O4_equalEven_review.md). Reuse their proved lemmas, applying every repair the review demands.

Tools that killed many cells in L4b/L5 and that you should try on every residual cell:
- (T1) Descent: find an intrinsic characteristic J ⊴ P with α(J)=J that is computed by the same rule in M, N and all G_i. Then P/J is a smaller witness, a contradiction. This is the O2 (β) argument, the equalMixed T-descent and the equalEven "paired first exit" rows.
- (T2) Lemma C: an equal number of exterior involutions on all three lines (any 2+1 split is impossible), and inv(P) ≡ inv(N) mod 3.
- (T3) Cyclic-top obstruction (O6 Prop 3, T1 in L5 s1_eq): H/A cyclic kills the cell.
- (T4) Order bounds: |P| ≥ 8192 overall, and the s1_strict residuals need |P| ≥ 32768. If you can push a cell's lower bound past what its own structure allows, the cell dies.
Screen every new lemma with GAP first (C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime; small groups ≤64/128). The do-not-cite list is in aletheia/CONTEXT.md.
BOTH DIRECTIONS: if a residual cell looks consistent, write its exact witness constraints, which feed the YES side.

## leaf_O4_strictEven_fullLarge [math]
ONE residual cell: k ≥ 8, saturated S (every exterior b has Δ_N^(c−1)b ⊄ γ_c(N)), plus the Γ_J reduction when a silent exterior lift exists. Close it and the leaf is done. Read L5/leaf_O4_strictEven_fullLarge_draft.md/review and L5/fullLarge_gamma*.g.

## leaf_O2 [math]
Residual cells in (γ): "only ξy hit", "one short class hit with mixed orientations (with or without ξy)", and "both short classes hit (with or without ξy)". The L5 review notes that the other eight L3 rows were not addressed. Check the review for which of those rows are already closed (L4b closed (α)/(β) in R1.2a/R3.2a). List EVERY remaining open cell of O2 explicitly, then attack them.

## leaf_O6_line_evenEven_s1_big [math]
Residual: imgMixed.extraMember, imgEven.Sat* and imgEven.nonSat. Use Lemma C heavily: the 2+1 exterior-involution pattern is exactly what killed every near-witness.

## leaf_O4_equalMixed [math]
Residual: EM-ext-res, EM-ker-conf and EM-ker-mov (all with L/X noncyclic, a ≥ 4, p ∈ [4,2a]). T-descent closed c=0; try to extend it.

## leaf_O6_plane_s1_strict [math]
Residual: S2-full, S2-partial, S4b-full and S4b-partial, each requiring |P| ≥ 32768. Combine with Lemma Y1, P1/P2 (L5/_results/L5_leaf_O6_plane_s1_strict_y5_yes.json and L5/leaf_O6_plane_s1_strict_yes.md: amalgams never give Da≅Db, and d(Da) > d(Db) is conjectured). A proof that d(M) ≠ d(N) or d(G_i) differ in a residual cell would close it.

## leaf_O7 [math]
Residual: O7.I.low, O7.I.in, O7.I.out, O7.IIa.large and O7.IIb-3 (q0 ≥ 8). L5b YES found C_W(G_v)=R on every line in the full-top shape; use it.

## leaf_O4_equalEven [math]
Residual rows: EE1r, EE2s, EE2t, EE2l, EE3s and EE3l (all with a "paired exit"). Every row WITHOUT a paired first exit closes by descent, so attack the paired-exit mechanism uniformly.

## leaf_O4_strictEven_partialOne [math]
Residual: aOne_alpha_eps0, aOne_alpha_eps1, aOne_beta and aLarge_Q_noncyclic. aLarge_Q_cyclic is closed; generalise it.

## leaf_O4_strictEven_partialLarge [math]
Residual: iii-cyc-alpha (the review demands repairs to 4.5(a) and 4.5(c)), iii-nc, and the L4b residuals (i) and (ii). Grok's L5b Lemmas A/B exclude abelian rank-3 D (L5/_results/L5_leaf_O4_strictEven_partialLarge_y_yes.json); check them and use them.

## leaf_O4_strictMixed [math]
Residual: fullEight_(0,0)_exponent_four, fullEight_(1,1)_drho0_a_gt_8, fullEight_(2,1)_a8_p_eq_v_pi_line, fullEight_(2,1)_a8_p_ne_v_pi_plane, fullEight_(2,2)_split_b1_eq_c1_eq1, fullEight_(2,2)_field_a_gt_8_z_notin_Y, fullLarge and partial. Finish fullEight first: 12 of its cells are already closed.

## leaf_O6_plane_s1_eq [math]
Residual: E4b, E4c-nc, E2b-I, E2b-II, E2d-I and E2d-II. The noncyclic-H/A analogue of T1 is the natural target. The L5b gpt YES agent proposed T_N > Z ⇒ |P| ≥ 32768 in this leaf (L5/leaf_O6_plane_s1_eq_yes.md); check it.

## xcut [math]
CROSS-LEAF UNIFIER. The leaf name 'xcut' is not a Skeleton leaf. Read CASETREE "## L5 results" in full. Many residual cells across DIFFERENT leaves share features: "paired exit" (equalEven), "L/X noncyclic, a ≥ 4" (equalEven, equalMixed), "saturated" (fullLarge, s1_big Sat*) and "noncyclic H/A" (s1_eq). Find ONE lemma, proved rigorously and screened with GAP, that kills residual cells in at least two different leaves. State exactly which cells it closes. The verifier will check the lemma and each claimed cell closure.
