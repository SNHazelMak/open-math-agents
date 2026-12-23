# L5 — leaf_O6_plane_s1_strict, YES direction (witness construction)

Scripts: `lean/L5/yes_leaf_O6_plane_s1_strict/` (`s1lib.g` search library, `runq<k>.g` drivers, `runq*.out` logs).
Outcome: **no witness; no candidate P could be formed** (0 evaluator calls used), because the
amalgam step needs Da ≅ Db and no planeStrict-shaped Y produced even a cheap-invariant match.

## 1. Shape forced by the branch (Y ≅ M ≅ N, amalgam P = (Y ⋉ Y)/Δ, r2 Lemma 1)

* E := K_Y abelian (elementary, per hint) of index 8; Q := Y/E acts faithfully on E (|E| = 256, |Y| = 2048, |P| = 8192).
* Da ⊲ Y, Y/Da ≅ C4 (N-side D) with [E·Da : Da] = 2 ⇒ E1 := E ∩ Da has index 2 in E, Da/E1 ≅ Q0 (index 2 in Q).
* Db ⊲ Y, Y/Db ≅ C2² (M-side f(D)) with E·Db = Y (plane) ⇒ E0 := E ∩ Db has index 4 in E, Db/E0 ≅ Q.
* Y' ≤ Da ∩ Db ⇒ [E, Y] ≤ E0 ∩ E1.
* Required: Da ≅ Db (θ).  Strictness: m(Y) = |E|², m(D) = |E|²/4.  imageN = 2 iff H_Y = E (cell S2).

## 2. Search (exhaustive over module shapes, sampled over H² classes)

For Q = SmallGroup(8,q), every faithful F2Q-module V of dim 8 that is a direct sum of indecomposable
sub/quotients of permutation modules and has coinvariant dim ≥ 2 (needed for E/E0 ≅ C2²), and up to 16
classes of H²(Q,V) (all when |H²| ≤ 16): Y = V.Q; Da ranges over all C4-kernels with [E Da:Da]=2,
Db over all C2²-kernels with E Db = Y (enumerated as 2-dim spaces of functionals independent on E).
Pairs were filtered by (abelian invariants, |D'|, |Z(D)|, exp, #involutions, d(D)); survivors would go to IsomorphismGroups.

| Q | Y built | Y with both Da and Db | cheap-invariant matches | Da ≅ Db |
|---|---|---|---|---|
| 1 (C8) | 44 (complete) | 42 | 0 | 0 |
| 2 (C4×C2) | ≥ 40 (stalled on a large Y; partial) | ≥ 27 | 0 | 0 |
| 3 (D8) | partial (first run, DIAG only) | several | 0 | 0 |
| 4 (Q8) | 608 (complete) | 370 | 0 | 0 |
| 5 (C2³) | 1359 (time cap) | 243 | 0 | 0 |

No candidate `cand_<k>.g` was produced (no Da ≅ Db ⇒ no amalgam P); best score: none in-branch
(reference: L4b best 91.43 was line-shaped, not planeStrict).

### Near-miss pattern (DIAG lines in `runq*.out`)
Systematically Da is "more abelian" than Db: larger abelianisation rank d(Da) > d(Db) (e.g. Q3: 5–6 vs 3–4;
Q4: [2,2,2,2,8] vs [2,2,2,2,4]/[2,2,4,4]), larger centre (|Z(Da)| = 16–32 vs 8–16), smaller derived subgroup.
Closest pair (Q2, V = split, class 0): Da = [2^6,4], |D'|=2, |Z|=128, 192 involutions vs Db = same except 256 involutions —
but this is the near-abelian case |D'| = 2, which is far from |N'| ≥ 16.
Reason: Da contains the index-2 piece E1 of E acted on by only Q0 (order 4), whereas Db contains only the
index-4 piece E0 acted on by all of Q (order 8); more of the abelian normal subgroup and less acting group
on the Da side.

## 3. NO-side lemmas (proof sketches)

**Lemma P1 (product splitting).** In planeStrict with E = K_Y (any abelian K_Y of index 8, Q = Y/E):
Y/E0 ≅ (E/E0) × Q ≅ C2² × Q; hence d(Y) ≥ 2 + d(Q) and [E,Y] ≤ E0 ∩ E1.
*Proof.* Y' ≤ Da ∩ Db (both quotients abelian), so [E,Y] ≤ E0 ∩ E1; thus E/E0 is central in Y/E0.
Db/E0 and E/E0 are normal in Y/E0, intersect trivially (Db ∩ E = E0) and generate it (E Db = Y). ∎

**Lemma P2 (abelian-index obstruction).** If Da ≅ Db then there is 1 ≠ R ≤ Q with |C_{E0}(R)|·|R| ≥ 2|E0|;
in particular (|R| = 2) some involution-class of Q centralises E0, or (|R| = 4) some R of order 4 has |C_{E0}(R)| ≥ |E0|/2, or |R|=8 with |C_{E0}(Q)| ≥ |E0|/4.
*Proof.* E1 is abelian of index 4 in Da, so Db has an abelian A with |A| = |Db|/4 = 2|E0|. A∩E ≤ E0 is centralised by A,
so by R := AE/E ≤ Q; |A| = |A∩E|·|R| ≤ |C_{E0}(R)|·|R|. R ≠ 1 since |A| > |E0|. ∎
(With Q faithful on E and [E,Q] ≤ E0, P2 forces Q to act on E0 with a large kernel/fixed space; every
searched module failed the full invariant comparison, consistent with P2 being the binding constraint.)

**Empirical claim E1 (not proved).** For |Q| = 8, dim E = 8, all module shapes from permutation-module
pieces: Da ≇ Db; the obstruction is always d(Da) > d(Db) or |Z(Da)| > |Z(Db)|. Suggested NO-route: prove
d(Da) ≥ d(Db) + 1 from P1 (Da/E1 ≅ Q0 vs Db/E0 ≅ Q with E/E0 split off in Y).

## 4. Structural lesson
1. planeStrict forces Y/E0 ≅ C2² × Q with E0 = E ∩ Db of index 4 and [E,Q] ≤ E0 ∩ E1.
2. Da gets E1 (index 2 in E) with a 4-group acting; Db gets E0 (index 4) with the full 8-group acting.
3. Hence Da is systematically more abelian (bigger d, bigger centre) than Db; no Da ≅ Db in ~680 Y with both kernels.
4. Da ≅ Db needs an index-4 abelian in Db, i.e. Q must centralise much of E0 (Lemma P2) — contradicting richness of E.
5. Yes-direction in this cell looks closed off; NO proof should target d(Da) vs d(Db) via Lemma P1/P2.
