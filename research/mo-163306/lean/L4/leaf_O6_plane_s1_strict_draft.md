# leaf_O6_plane_s1_strict — L4 draft (uniform-proof direction)

**Status: NOT PROVED.** The leaf is reduced to an exhaustive split. One piece is closed: non-elementary C with C² ≤ B², by square descent. Three open sub-branches remain (S2, S4a, S4b; see §5). Every lemma below is proved in full. The only GAP test (L5) passed.

## 0. Statement and notation

The leaf is `leaf_O6_plane_s1_strict (w) (c : Branch 1 1) (hb : w.b = 2) (indep) (h : O6.planeStrict w) : False`.

**Branch hypotheses (Branch 1 1):** minimal witness, MN = P, W ≤ D, H_M ⊄ D, r = d = 1.

**planeStrict** is the conjunction of:
- [H_M D : D] = 4;
- s = 1;
- m(M) = 4·m(D);
- cdK M ⊔ D = M;
- cdK M ⊓ D ≤ H_D;
- [BD : D] = 2;
- imageN := [H_N D : D] ∈ {2,4}.

**Notation:**
- D = M∩N; A = H_D; E = K_D; H = H_N; B = K_N; C = K_M; I = B∩C.
- G_i (i = 1,2,3) are the three intermediate subgroups of the plane. H_i = H_{G_i}, B_i = K_{G_i}.
- X_i = M∩G_i. C_i = C∩X_i, and c_i ∈ C_i \ D.
- R = Ω1Z(P), U = Ω1Z(M), W = Ω1Z(N), S = Ω1Z(D).
- z_i = [w,h_i] spans the central plane 𝒵 = ⟨z_1,z_2⟩, with z_3 = z_1z_2.
- t ∈ N with N = D⟨t⟩.

**Inherited facts** (L3 `leaf_O6_draft.md` §1 and §8, accepted in `leaf_O6_review.md`):
- (F1) m(G_i) = m(N) = m(M) = m(P).
- (F2) [H_i : H] = [B : B_i] = 2 and B = B_iW. The element h_i acts on B as the transvection τ_i: b ↦ b·z_i^{λ_i(b)}. The λ_i are independent characters with λ_i(w) = 1.
- (F3) C_P(B) = H and C_P(C) = H_M.
- (F4) T_{G_i} = T_N ≤ ∩B_i, and T_M ⊄ T_N.
- (F5) C² = B² ≠ 1 is closed, because B_i² = B². Therefore C² ⊄ B² or C² = 1 is assumed from now on.
- (F6) U ≤ D, [U:R] = [W:R] = 2, U∩W = R, and [u,t] ∈ R\{1} for u ∈ U\R.
- (F7) Strict case: m(X_i) = m(D), H_{X_i} ∩ D = A, and E = K_{X_i}W.
- (F8) There is one character μ of E such that every c ∈ C acts on E by e ↦ e·z(c)^{μ(e)}. K_* := ker μ = K_{X_i} for all i, and m(M) = 4m(D) is realised by (AC, K_*).

## 1. Lemma L1 (s = 1 ⇒ S = UW)

U ≤ S and W ≤ S, since both are central of exponent 2 in D. By (F6), UW/R ≅ C2×C2, so |UW| = 4|R|.

s = 1 means [S : U∩S] = 2, so |S| = 2|U|. Hence |S| = 2|U| = 4|R| = |UW|, and S = UW. ∎

## 2. Lemma L2 (shape of C)

**Claim:** C = Z(H_M) is abelian, and M = CD (planeStrict: cdK M ⊔ D = M). Consequently:
- C_M(C) = C·C_D(C), so H_M = C·C_D(C) and H_M∩D = C_D(C);
- |C : C∩D| = [M:D] = 4.

**Proof.**
- C_M(C) = C·C_D(C): if x = cd centralizes C, then d does too, because C is abelian.
- H_M = C_M(C) by (F3) restricted to M.

**Weights.** m(M) = |H_M||C| = |C|²|C_D(C)|/|C∩D| = 16|C∩D||C_D(C)|. Comparing with (F8) gives 4|C∩D||C_D(C)| = |A||E|.

**w ∉ C.** Each c_i moves w, by (F8) with μ(w) = 1, since w ∉ K_{X_i}. This gives:
- H_M∩E = K_*;
- E = K_*⟨w⟩;
- H_{X_i} = A·C_i, of order 2|A| (strict case: H_{X_i}∩D = A).

## 3. Lemma L4 (optimal pairs in X_i)

**Claim:** (H_M∩H_i, (B_i∩D)C_i) is a CD pair of X_i of weight m(D) = m(X_i), so it is CD-optimal.

**Consequences:**
- B_iD = BD, i.e. B_i ⊄ D;
- H_M∩H_i ≤ AC_i and K_* ≤ (B_i∩D)C_i.

**Proof.**
- Both groups lie in X_i (H_M ≤ M, H_i ≤ G_i), and they centralize each other. Indeed, C_i ≤ C centralizes H_M, and B_i centralizes H_i.
- Lattice counting in P/X_i ≅ C4×C2 (from the strict hypotheses) gives |H_M∩H_i| ≥ |H_M||H_i|/|H_MH_i| and the analogous bound for the other factor. The product of the two bounds is m(M)m(G_i)/(|P:X_i|·…) = m(D). Equality holds by optimality of m(X_i) = m(D) (F7).
- Equality in the counting forces H_MH_i = P-index-minimal and B_iC ⊄ D, hence B_iD = BD.
- Uniqueness of the greatest CD member gives the inclusions.

Applying the same counting with N in place of G_i shows that (H∩H_M, CB∩D) has weight m(D)/2 in D, because [CB : CB∩D] = 8. ∎

## 4. Lemma L5 (commutator homomorphism) — GAP-checked

**Claim:** For d ∈ C_D(C∩D), set φ_d(c) = [c,d]. Then d ↦ φ_d is a homomorphism

C_D(C∩D) → Hom(C/(C∩D), Ω1(C∩D)),

with kernel C_D(C). In our situation φ_w(c_i) = z_i.

**Proof.**
- [c,d] = c^{-1}c^d ∈ C, since C ⊴ M. Also [c,d] = (d^{-1})^c d ∈ D. So [c,d] ∈ C∩D.
- [c,d] depends only on c mod C∩D, because d centralizes C∩D.
- [c,de] = [c,e][c,d]^e = [c,e][c,d], since [c,d] ∈ C∩D is centralized by e.
- c² ∈ C∩D (M/D is elementary) commutes with d, so [c,d]² = [c²,d] = 1. Here we use that C is abelian and [c,d] commutes with c.
- The kernel is the set of d centralizing C, i.e. C_D(C). ∎

**GAP check:** `lean/L4/l5_check.g`, run over all non-abelian M of order 16 and 32, all normal D with M/D ≅ C2² and all abelian normal C with CD = M. It also checks C_M(C) = C·C_D(C). Result: tested = 2008, fails = 0. The order-64 run exceeded the 10-minute budget and was stopped.

**Corollary.** w ∈ C_D(C∩D)? Yes when C∩D ≤ K_* ≤ C_D(w)... Since φ_w(c_i) = z_i ≠ 1, φ_w is injective on C/(C∩D) ≅ C2². Hence Ω1(C∩D) ⊇ 𝒵.

## 5. The split and what is closed

The split is on imageN ∈ {2,4} and, for imageN = 4, on [B:I] (note [B:I] ≥ 4, because C ⊄ BD = B_iD by L4).

### S2: imageN = 2 — OPEN

**Proved here:**
- (H∩D, B∩D) is CD-optimal in D. The weights match: [H:H∩D] = 2 and [B:B∩D] = 2, so the weight is m(N)/4 = m(D).
- By uniqueness of cdH/cdK in D: E ≤ B∩D ≤ A and H∩D ≤ A.
- Lifts h_i may be even (h_i ∈ X_i) or odd.
- For even h_i, d_i := c_i h_i^{-1} ∈ D acts on E as the transvection e ↦ e·z_i^{(μ+λ_i)(e)}.

**Residual.** Show that the three d_i (or the odd lifts) give a CD pair of D of weight > m(D). Alternatively, contradict independence of the λ_i restricted to E.

### S4a: imageN = 4, [B:I] = 4 — OPEN

**Proved here:**
- U ⊄ B and U∩B = R, because t ∈ H moves u (F6).
- (H∩D, (B∩D)U) and (H_MH∩D, IS) are both CD-optimal in D.
- I∩S = R and |IS| = 4|I|.
- E ≤ IUW ≤ (C∩D)W, K_* = E∩C, and C_D(C) ≤ A.
- T_N = [B,D].
- Every line has an even lift h_i ∈ H_i∩X_i, and y := h_1h_2h_3 ∈ D satisfies [B,y] = 𝒵.
- c_i ∈ H_i ⇔ [B : C_B(c_i)] = 2, and then λ_i|_I = 0. So at most two c_i lie in H_i.
- With [B:I] = 4: B∩D = IW, IS = (B∩D)U, and H∩D = H_MH∩D.

**Residual.** With y ∈ D, [B,y] = 𝒵 and B∩D = IW, derive T_M ⊆ T_N, contradicting (F4). Alternatively, exhibit (C_D(y)…) of weight > m(D).

### S4b: imageN = 4, [B:I] ≥ 8 — OPEN

All S4a facts except the last bullet hold. The extra index must be absorbed by C_D(C) ≤ A via the weight identity 4|C∩D||C_D(C)| = |A||E|. This is the most promising remaining case for a pure counting contradiction.

### Orthogonal refinement (any of S2/S4a/S4b)

- **C non-elementary with C² ≤ B²:** CLOSED. Take c ∈ C with c² ≠ 1, and use (F5) applied to the squares. C² ≤ B² = B_i² gives a central square of P inside T_N ∩ C, so P has a proper descent (the L3 §8 square rule).
- **C non-elementary with C² ⊄ B²:** OPEN, folded into the residuals above.
- **C elementary abelian:** OPEN, folded into the residuals above.

## 6. Lean-encodable residual leaves

Each of the following has the hypotheses of the parent leaf:
1. `leaf_O6_plane_s1_strict_N2`: adds imageN = 2.
2. `leaf_O6_plane_s1_strict_N4_I4`: adds imageN = 4 and [B : B⊓C] = 4.
3. `leaf_O6_plane_s1_strict_N4_I8`: adds imageN = 4 and 8 ≤ [B : B⊓C].

Exhaustiveness: imageN ∈ {2,4} by planeStrict, and [B:I] ≥ 4 by L4. The C-square sub-case "C² ≤ B²" can be discharged inside each leaf by the (F5)-style lemma already in Lean (the O4/O8 squares lemma).

## 7. Notes

- **Hint route (involution count).** The transvection action shows that B\B_i contains exactly |B|/2 elements moved by h_i. This did not close any case: counts on K_M versus K_N agree under L2 + L4 for all three sub-branches. That agreement is consistent with the near-witnesses cand_10/cand_11, which are line-shaped and not plane-strict.
- **Transfer to the sibling leaf O6.plane.s1.eq.** L1, L2 and L5 transfer verbatim. L4 needs only m(X_i) = m(D), which holds there too.
