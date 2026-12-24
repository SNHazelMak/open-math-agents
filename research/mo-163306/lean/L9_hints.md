# L9 hints (Phase 2, round L9, the DECIDER; 2026-12-23/24)

State: Skeleton.lean has **11 sorries = 11 open maths leaves** (Lean debt 0). L5 through L8 closed about 140 sub-cells but **no whole leaf**, so the flat counter is **4/5**. If L9 closes no whole leaf, the phase STOPS. **The ONLY thing that counts this round is closing a WHOLE leaf, meaning every residual cell.** Partial progress has zero value for the metric.

How to work (CLOSER round):
1. Read your leaf's L7 draft(s) and review(s): lean/L7/<leaf>_draft.md and _review.md, plus the _b versions if they exist. Read CASETREE.md "## L7 results" and "### L7 residual cells per attack", which is the exact residual list for your leaf.
2. Also read the L8 Co-Scientist outputs, cosci/c5L8/test{1..4}/report.md and referee.md. They supply accepted side lemmas:
   - H1, test 1: transvection orientation lemma L1 and the (1,1) trichotomy.
   - H5: Lemma FF is FALSE, so do NOT use it. In the rank-one leaves, at most one extra frame vertex is ≅ M.
   - H4: the common central sibling is SmallGroup(256,27002) × elementary, plus a seed-quotient exclusion.
3. Fix the review's repairs, then attack EVERY residual cell of your leaf. Prefer ONE uniform argument (induction on order, a minimal-counterexample descent to P/J for a characteristic J, Lemma X, Lemma C counting, the cyclic-top obstruction) that kills all residual cells at once, rather than cell-by-cell splitting, which has re-split every round so far.
4. Write ONE self-contained consolidated whole-leaf proof, citing accepted earlier work by file and section, plus a short final table of every residual cell from the L7 list and how it is closed. If any cell stays open, list it explicitly; do not hide it.
5. Screen every new lemma in GAP (C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime) on small 2-groups before relying on it. The do-not-cite list is in aletheia/CONTEXT.md.

Tools: (T1) descent to P/J for characteristic J computed identically in M, N and the G_i; (T2) Lemma C: equal exterior-involution counts on the three lines, and inv(P) ≡ inv(N) mod 3; (T3) the cyclic-top obstruction; (T4) order bounds, |P| ≥ 8192; (T5) Lemma X: a faithful action of a 2-group Q on an abelian 2-group V, with every involution of fixed index ≥ 4, satisfies exp(Q)² ≤ 2[V:C_V(Q)].

## YES repair (cand_10)
lean/L3/yes_leaf_O6/cand_10.g (O6Mark11, |P| = 8192) is the best near-witness, scoring 91.43/100. It fails only on the involution counts of the kernel M ≅ N or of the three intermediate subgroups (see that directory and the L3/L5 yes notes).
Task: a targeted neighbourhood search in GAP:
- vary the SetPower/SetConjugate tails, central extensions by C2, and twists of z-directions;
- keep the M, N and intermediate-subgroup definitions pattern, and try to equalise the involution counts while keeping everything else.
Write every candidate as a .g file plus a scoring log. A hit needs:
- P/M ≅ C4 and P/N ≅ C2²;
- M ≅ N, checked by IdGroup or IsomorphismGroups / pq-isomorphism (ANUPQ, or a careful StandardPresentation, if IdGroup is unavailable at 8192);
- all three intermediate subgroups pairwise isomorphic.
Alternatively, prove the mismatch is FORCED for this whole family. That would be a structural lemma for the O6 leaves; say which leaf it closes.
