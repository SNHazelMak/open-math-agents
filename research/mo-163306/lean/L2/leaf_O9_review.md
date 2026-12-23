# Review of `leaf_O9_draft.md` (adversarial verifier, round L2)

**Verdict: ACCEPT.** `leaf_O9` is closed. The proof uses only the hypotheses that `Skeleton.lean` supplies:
`Branch 1 1` (via `full`, `safe`, `r = 1`, `d = 1`), `b = 2`, `Common`, `2 ≤ s`, `q = 4` and `imageN = 2`. It does not
use minimality or `moving`. No new open sub-branches.

## 1. Mechanical screen

- `lean\L2\leaf_O9_check.g` (the author's script) was run from `research\mo-163306` with GAP 4.16.1, and every assertion
  passed. Output: middle model `|N| = 512`, `m(N) = m(D) = 4096`, `(|H_D|,|L|,|H_N|,|S|,|K_N|) = (64,128,256,16,16)`.
  The four parity models of order 512 give even patterns `[t,t,t]` (`[U:R] = 4`, `[S:U] = 2`) and three one-even
  patterns (`U = R`, `[S:U] = 8`).
- Independent screen (my code; it is not kept because it found nothing). Over all Case-2 markings (P, M, N) with
  `MN = P`, I tested the replacement conclusions (`m(G_i) = m(N)`, `H_N ≤ H_{G_i}`, `K_{G_i} ≤ K_N`, `W ≤ K_N`,
  `H_{G_i} ∩ N = H_N`), `m(M) = m(D)`, and the final obstruction (common `K_0`, `U ≠ R` ⇒ `S ∩ K_0 ≤ U`, `[S:U] ≤ 2`).
  Coverage: all order-64 groups (7,232 markings) and order-128 groups #1 to #1638 (62,816 markings in total). No
  marking met the hypothesis "W ≤ D, [W:R] = 2, C_W(G_i) = R on every line", so this screen is **vacuous** at these
  orders.
- `lean\L2\leaf_O9_review_check.g` (kept) recomputes every intermediate claim of the draft independently on the
  author's four order-512 models. The T1 hypotheses and conclusions hold in all four. In the all-even model:
  - `J ∩ G_i = H_{G_i}` for all i;
  - `C_P(U) = M H_N`;
  - `U ≤ K_0`, `S ∩ K_0 ≤ U`, `[S : S∩K_0] = 2`.

  In the three one-even models `U = R`, so the step "`C_P(U) = MH_N`" correctly fails there (`C_P(U) = P`): it needs
  `U ≠ R`, which the draft derives from `[U:R] = 2`. Where `[S:U] ≥ 4` holds, `m(M) = m(D)` was also confirmed.
  Nothing contradicts the draft.

## 2. Step-by-step check

Notation follows the skeleton: `q = [H_M : H_M∩H_D]`, `imageN = [H_N D : D]`, `b = max_G [H_G : H_N∩H_G]`,
`d = max_G log₂[W : C_W(G)]`, `s = log₂[S : U∩S]`, `r = log₂[W : R∩W]`.

1. **B(G_i) ≤ N.** Suppose z ∈ B(G_i)∖N. Then G_i = N ∪ Nz and (nz)² = n², so G_i² = N². Each G_j² ⊇ N² and has the
   same order (squareRule is iso-invariant), so G_j² = N². The cover gives P² ≤ N², hence M² ≤ N², and |M²| = |N²|
   gives M² = N². Take t ∈ N generating N/D ≅ NM/M = P/M ≅ C4. Then t² ∈ N² = M² ≤ M while t² ∉ D, a
   contradiction. ✔
2. **R ≤ W ≤ D, B(G_i) = C_W(G_i).** Each z ∈ R lies in some G_i, so z ∈ B(G_i) ≤ N and z ∈ W. B(G_i) consists of
   involutions of N central in G_i, which is C_W(G_i) since W ≤ Z(N). These have equal orders (B is iso-invariant).
   d = 1 and power-of-two indices give [W : C_W(G_i)] = 2 on every line. r = 1 gives [W:R] = 2, and R ≤ C_W(G_i)
   gives C_W(G_i) = R. Every x ∉ N therefore moves W. ✔
3. **U ≤ D, R ≤ U ≤ S, [U:R] = 2, [S:U] ≥ 4.** An element of U∖D is in M∖N and centralizes W ≤ M, contradicting
   step 2. Then |U| = |W| (iso-invariance of B) and s ≥ 2. ✔
4. **CD facts.** The commuting-pair formulation, closure of optimal first coordinates under joins (the
   product-of-weights argument), C_X(K_X) = H_X, and monotonicity (Y ≤ X, m(Y) = m(X) ⇒ H_Y ≤ H_X, K_X ≤ K_Y) are all
   proved correctly in the text. They are also CASETREE F15 (standard Chermak–Delgado). The definitions agree with
   `CD.greatest`, `topRule` and `bottomRule`, since the weight is taken inside the subgroup type. ✔
5. **Replacement in G_i.** For a pair (A,B), an exterior x ∈ A forces B ∩ W ≤ C_W(x) = R, a gain of ≥ [W:R] = 2,
   which pays for the loss [A : A∩N] = 2 (and symmetrically). So m(G_i) = m(N), H_N ≤ H_{G_i} and K_{G_i} ≤ K_N.
   Equal |H_{G_i}| with b = 2 gives [H_{G_i}:H_N] = 2 on every line. H_{G_i} ⊄ N, because otherwise
   (H_{G_i}, K_{G_i}) is optimal in N. Hence H_{G_i} ∩ N = H_N. W ≤ Z(N) ≤ K_N, W ⊄ K_0, and K_N = K_0 W. ✔
6. **Replacement in M with S.** An order-2 image costs 2 and gains ≥ 2 (the element moves W ≤ S). A full image costs 4
   and gains ≥ [S:U] ≥ 4, because B ∩ S ≤ C_S(⟨A, D⟩) = C_S(M) = U. Mixed cases pair off. So m(M) = m(D) = m(N),
   H_D ≤ H_M ∩ H_N and K_N ≤ K_D ≤ D. q = 4 is then [H_M:H_D] = 4, and |H_M| = |H_N| gives [H_N:H_D] = 4. ✔
7. **S ≤ K_N.** L = H_N ∩ D has [H_N:L] = imageN = 2 and H_D ≤ L, so [L:H_D] = 2. The pair (L, K_N S) commutes inside
   D. If S ⊄ K_N its weight is ≥ |H_N||K_N| = m(D), so L would be optimal in D and L ≤ H_D, a contradiction. ✔
8. **Obstruction.** J = C_P(K_0), using `Common`.
   - J ∩ G_i = C_{G_i}(K_{G_i}) = H_{G_i}, so J ∩ N = H_N, JN = P and [J:H_N] = 4.
   - MH_N/M ≅ H_N/L has order 2. Both M and H_N centralize U (U ≤ K_N = C_N(H_N)), and U ≠ R, so C_P(U) = MH_N
     (index 2).
   - J ∩ C_P(U) has index ≤ 2 in J, so it contains some h ∉ N. Then H_{G_i} = H_N⟨h⟩ centralizes U, so U ≤ K_0 and
     J ≤ C_P(U) = MH_N.
   - Dedekind gives J = (J∩M)H_N, hence P = (J∩M)N and M = (J∩M)D.
   - J ∩ M and D both centralize S ∩ K_0, so S ∩ K_0 ≤ Z(M) and S ∩ K_0 ≤ U. Then
     [S:U] ≤ [S:S∩K_0] = |SK_0|/|K_0| ≤ [K_N:K_0] = 2, which contradicts s ≥ 2. ✔

## 3. Citations

The draft uses only:
- the Case-2 quotient structure, which is elementary (N/D ≅ P/M, M/D ≅ P/N);
- iso-invariance of B, squares and the CD extremes (the skeleton `Rule`s);
- standard CD-lattice facts, re-proved inline (F15).

c3/test1 H5.5 is cited, but its replacement arguments are re-derived in full. Nothing comes from any do-not-cite list
in CONTEXT.md: no r12 lemmas, H4.3, H1.4, H8.4, C8, CJ1, the lift-independence of b_v, or the class-3 power descent.

The independent YES-track log `leaf_O9_yes.md` reaches the same parity obstruction, with C_P(U) = K = M⟨t²⟩, which
corroborates the argument.

## 4. Minor remarks (non-blocking)

- The equality S ∩ K_0 = U actually holds, since U ≤ K_0 and U ≤ S.
- For formalisation, the CD join lemma (F15) is the main infrastructure debt. The rest is elementary subgroup
  arithmetic plus `transfer`-style order invariance of B, squares and cdH under `overIso` and `iso`.
- CASETREE should mark O9 CLOSED with this proof and note that it needs neither `minimal` nor `moving`.
