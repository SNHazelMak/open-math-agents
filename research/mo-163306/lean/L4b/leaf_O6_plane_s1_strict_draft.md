# leaf_O6_plane_s1_strict — L4b draft (uniform-proof direction)

**Status: NOT PROVED.** The leaf stays reduced to the three sub-branches S2, S4a and S4b from the L4 draft. This round adds the following, all rigorous unless marked otherwise:
- a repaired proof of L4;
- new general lemmas N1 (commutator with w), N2 (CD(P)-lattice transfer) and N4 (index and commutator identities);
- N3 (a self-similar second configuration), which is partly conditional;
- one closed orthogonal piece, C² ≤ B² with C non-elementary (already in L4, re-checked here).

## 0. Notation and inherited facts

The notation follows L3 `leaf_O6_draft.md` §1 and the L4 draft §0:
- D = M∩N, A = H_D, E = K_D, H = H_N, B = K_N, C = K_M, I = B∩C.
- G_1, G_2, G_3 are the overgroups of N, with H_i = H_{G_i}, B_i = K_{G_i} and X_i = M∩G_i.
- R = Ω1Z(P), U = Ω1Z(M), W = Ω1Z(N), S = Ω1Z(D).
- w ∈ W∖R. z_i = [w,h_i], and 𝒵 = ⟨z_1,z_2,z_3⟩ ≅ C2² with 𝒵 ≤ R.
- N = D⟨t⟩ with N/D ≅ C4, and D2 := D⟨t²⟩.
- T_X = [K_X, X]. imageN = [HD:D] ∈ {2,4}.

planeStrict means: plane, s = 1, m(M) = 4m(D), CD = M, C∩D ≤ A, [BD:D] = 2 and imageN ∈ {2,4}. These are the hypotheses of `O6.planeStrict`.

Inherited facts, accepted in the L3 review (`L3/leaf_O6_review.md`):

| Ref | Fact |
|---|---|
| (F1) | m(P) = m(M) = m(N) = m(G_i) = 4m(D). C_P(B) = H and C_P(C) = H_M. |
| (F2) | [H_i:H] = [B:B_i] = 2 and B = B_iW. h_i acts on B by b ↦ b·z_i^{λ_i(b)}, where the λ_i are independent and λ_i(w) = 1. |
| (F3) | T_{G_i} = T_N ≤ ∩B_i. |
| (F4) | T_M ⊄ T_N (descent; inclusion suffices for a contradiction). |
| (F5) | Square descent: C² = B² ≠ 1 is excluded. |
| (F6) | m(X_i) = m(D) (L3 §8). |

The standard theorem used below is that CD(G) is a sublattice of the subgroup lattice: it is closed under joins and intersections, and C_G(Y_1∩Y_2) = C_G(Y_1)C_G(Y_2) for members. This is Isaacs, *Finite Group Theory*, §1G. It is not on any do-not-cite list.

## 1. Audit of the L4 lemmas

- **L1 (S = UW), L2 (C abelian; H_M = C·C_D(C); 4|C∩D||C_D(C)| = |A||E|; w ∉ C), L5 (commutator homomorphism, GAP 2008/0).** Re-read: OK.
- **L4 (optimal pairs in X_i).** The L4 proof was hand-wavy. The repaired proof:
  1. The pair (H_M∩H_i, CB_i∩X_i) is commuting in X_i, since H_M centralizes C and H_i centralizes B_i.
  2. P/X_i ≅ C4×C2.
  3. Both H_M∩H_i and CB_i are CD(P)-members by N2 + sublattice, with CD(P)-product m(P). Intersecting the second with X_i, and using that H_M∩H_i ≤ X_i, the weight of the pair is m(P)/[CB_i : CB_i∩X_i].
  4. If B_i ⊆ D, then CB_i ≤ M, so CB_i ⊆ X_i and the weight is m(P) = 4m(D) > m(X_i) = m(D) by (F6). This is a contradiction. So B_i ⊄ D, and since [B:B_i] = 2 = [BD:D], we get B_iD = BD.
  5. The image of CB_i in P/X_i then has order 4 (C covers M/D ≅ C2², which meets X_i/D in order 2, and B_i adds a further factor 2 via BD/D). So the weight is m(D) = m(X_i), and the pair is CD-optimal in X_i.
  6. Hence H_M∩H_i ≤ H_{X_i} and K_{X_i} ≤ CB_i∩X_i.
  7. In particular, C ⊄ BD (otherwise X_i would carry a heavier pair), so [B:I] ≥ 4.

## 2. New lemmas

### N1 (commutators with w). Proved.

1. For every x ∈ P∖N, [w,x] = z_{i(x)} ≠ 1, where G_{i(x)} is the overgroup containing x.
2. Consequently C_P(w) = N, D = C_M(w) and C∩D = C_C(w).
3. The map c ↦ [c,w] is a homomorphism M → 𝒵 with kernel D. Its restriction to C has image 𝒵, so [C,w] = [M,w] = [P,w] = 𝒵.
4. 𝒵 ≤ T_M ∩ T_N.

*Proof.*
- (1) P/N ≅ C2². Write x = h_i n with n ∈ N. Since w ∈ Z(N) and z_i is central in P, [w,x] = [w,n][w,h_i]^n = z_i.
- (2) Since w ∈ W ≤ Z(N), (1) gives C_P(w) = N; the other two equalities follow by intersecting with M and with C.
- (3) The commutators [m,w] are central, so m ↦ [m,w] is a homomorphism, with kernel D by (2). MN = P, so M meets every G_i∖N and the image is 𝒵. CD = M (planeStrict), so C maps onto M/D, and [C,w] = 𝒵.
- (4) 𝒵 = [C,w] ≤ [C,M] = T_M, using w ∈ S ≤ D ≤ M by L1. And 𝒵 = [B,y] ≤ T_N for y = h_1h_2h_3 ∈ N (L4 draft, S4a list and (F2)). ∎

**Remark.** N1 does not use s = 1, CD = M only enters (3), and it holds throughout O6. So it transfers to `leaf_O6_plane_s1_eq` verbatim.

### N2 (transfer of CD-lattices). Proved, and GAP-checked (§4).

Let G be finite and X ≤ G with m(X) = m(G). Then CD(X) = {Y ∈ CD(G) : Y ≤ X and C_G(Y) ≤ X}.

*Proof.* For Y ≤ X, C_X(Y) = C_G(Y)∩X.
- (⊇) If Y ∈ CD(G) and Y, C_G(Y) ≤ X, then |Y||C_X(Y)| = |Y||C_G(Y)| = m(G) = m(X).
- (⊆) If Y ∈ CD(X), then m(X) = |Y||C_X(Y)| ≤ |Y||C_G(Y)| ≤ m(G) = m(X). So equality holds throughout, which gives C_X(Y) = C_G(Y), hence C_G(Y) ≤ X, and Y ∈ CD(G). ∎

**Consequences in planeStrict** (apply N2 with G = P and X ∈ {M, N, G_i}, using (F1)):
- (a) H_M, C, H, B, H_i, B_i ∈ CD(P). So H_M∩H, H_MH, CB and I = B∩C are in CD(P), with C_P(H_M∩H) = CB and C_P(H_MH) = I. The pairs (H_M∩H, CB) and (H_MH, I) are therefore CD-optimal in P. Also H_M∩H ≤ D and I ≤ D.
- (b) Define a := [C:I]. Then a = [CB:B] = [H:H_M∩H] = [B:I] = [H_M:H_M∩H]. Here |C| = |B| and |H_M| = |H| because M ≅ N and CD-subgroups are isomorphism-invariant. We have a ≥ 4 by repaired L4, and a ≥ [H : H∩D] = imageN because H_M∩H ≤ D.
- (c) K_P ≤ I (K_P is the least member of CD(P)), and w ∉ K_P (w ∉ C by L2).
- (d) The two optimal pairs of (a) give the weight identity |H_M∩H|·|CB| = |H_MH|·|I| = |H||B|.

### N3 (the dual configuration). Partly proved.

Fix an isomorphism f: M → N and set D' = f(D) and v = f(w). Note w ∈ S ≤ D ≤ M.

Proved, by transporting N1 along f:
- C_N(v) = D', v ∈ Z(D') and [N,v] = f(𝒵) ≤ Z(N), with N/D' ≅ C2².
- f(C) = B and f(H_M) = H.
- CD = M and H_M ⊇ C give BD' = N and HD' = N.
- t² ∈ D', since x ↦ [x,v] is a homomorphism to an elementary group. So D ≠ D', because N/D ≅ C4 is not elementary.
- DD' ∈ {D2, N}.

**[UNVERIFIED in this write-up]** The claim DD' = N, which would give N/(D∩D') ≅ C4×C2² and make (N; D, D') a second Case-2 configuration with isomorphic kernels. The L4b working notes asserted this, but the argument was not recorded, and it is NOT used below.

**Consequence (rigorous).** Since H centralizes B and HD' = N, T_N = [B,N] = [B,D'].

### N4 (index and commutator identities). Proved.

- (a) T_M = [C,D] always. For c, c' ∈ C and d ∈ D, [c',cd] = [c',d][c',c]^d = [c',d], since C is abelian (L2) and CD = M.
- (b) If imageN = 4 then T_N = [B,D], by the same computation with HD = N and H centralizing B. Together with N3, T_N = [B,D] = [B,D'].
- (c) If imageN = 2, the following hold:
  - H, B ≤ D2.
  - m(D2) ≥ |H||C_{D2}(H)| ≥ |H||B| = m(N), so m(D2) = m(N) and N2 applies to D2 ≤ N.
  - Transporting along f⁻¹: H_M, C ≤ D*2 := f⁻¹(D2), a subgroup of M of index 2. D ⊄ D*2, since otherwise C ≤ D*2 would contradict CD = M.
  - Hence m(D*2) = m(M), and by N2, CD(D*2) = CD(M) ∩ {Y : C_M(Y) ≤ D*2} contains H_M and C. In S2 both M and N therefore have a full-weight maximal subgroup (D*2 and D2) containing their CD-extremes. D2 ⊇ D, but D*2 ⊉ D. This asymmetry under f is the intended lever for S2, and it is not yet exploited.
- (d) (S2, sketch only, not used) (B∩D)(C∩D) = CB∩D and (H∩D)C_D(C) = H_MH∩D. Each "≤" is clear; equality is claimed from the weight identity N2(d) together with the S2 optimality of (H∩D, B∩D) in D. The order bookkeeping is unwritten.

### Γ-idea (recorded, inconclusive)

For X ∈ {M, N}, the set Λ(X) = {x ∈ X : [K_X, x] ≤ Z(X)} gives an isomorphism-invariant embedding Λ(X)/H_X ↪ Hom(K_X, Z(X)). In M, ψ_w : c ↦ [c,w] has rank 2 with kernel C∩D. In N, ψ_y and ψ_v have rank 2. Comparing the two images under f gave no contradiction.

## 3. Refined split and status

The leaf is exhaustively covered by the following branches. Each has the parent hypotheses.

| Branch | Added hypothesis | Status |
|---|---|---|
| S2 | imageN = 2 | OPEN. New facts: N4(c); H, B ≤ D2 with m(D2) = m(N). |
| S4a | imageN = 4, [B:I] = 4 | OPEN. New facts: a = 4 = imageN, so H_M∩H = H∩D and [H:H∩D] = 4; T_N = [B,D] = [B,D'], T_M = [C,D], 𝒵 ≤ T_M∩T_N. |
| S4b | imageN = 4, [B:I] ≥ 8 | OPEN. New facts: as S4a, plus H_M∩H < H∩D (a > imageN). |

Exhaustiveness: imageN ∈ {2,4} (planeStrict) and [B:I] ≥ 4 (repaired L4).

**Orthogonal refinement** (inside every branch):

| Piece | Status |
|---|---|
| C non-elementary, C² ≤ B² | CLOSED. C² ≤ B² with \|C\| = \|B\| and C ≅ B gives C² = B², and (F5) applies. |
| C non-elementary, C² ⊄ B² | OPEN. |
| C elementary abelian | OPEN. |

**S4a, sharpened residual.**
- Derived: since a = imageN = 4, H_M∩H = H∩D, so H∩D ≤ H_M and H∩D centralizes C. With B∩D = IW (L4 draft), the pair (H∩D, CB) is CD-optimal in P.
- Goal: show T_M = [C,D] ≤ [B,D] = T_N, contradicting (F4).
- Missing step: control of [C, D∖(H∩D)C_D(C)].

**S4b, sharpened residual.**
- The defect a/imageN ≥ 2 equals [H∩D : H_M∩H].
- The weight identity of L2 forces |C_D(C)| = |A||E|/(4|C∩D|).
- The missing step is an inequality |C_D(C)| > ... from H∩D, which would contradict optimality in D.

## 4. GAP check of N2 and the CD sublattice

File: `L4b/n2_check.g`, with output in `L4b/n2_check.out`.

Groups tested:
- all non-abelian groups of order 32;
- every 7th SmallGroup of order 64;
- for each such group, all maximal subgroups X with m(X) = m(G).

Checks:
- (i) CD(X) equals the restricted set in N2;
- (ii) CD(G) is closed under ∨ and ∧.

Result: `tested=297 fails=0`. The run completed within the 540 s timeout, with no LATTICE FAIL and no N2 FAIL.

## 5. Lean-encodable residual leaves (unchanged from L4)

1. `leaf_O6_plane_s1_strict_N2`: parent hypotheses plus imageN = 2.
2. `leaf_O6_plane_s1_strict_N4_I4`: parent hypotheses plus imageN = 4 and [B : B⊓C] = 4.
3. `leaf_O6_plane_s1_strict_N4_I8`: parent hypotheses plus imageN = 4 and 8 ≤ [B : B⊓C].

The split itself is Lean debt only: exhaustiveness needs repaired L4 ([B:I] ≥ 4), which needs (F6) and N2.

Recommended Lean helper lemmas, all generic and Mathlib-only:
- N2 (`cd_restrict_of_eq_max`);
- N4(a) (`commutator_abelian_mul`);
- N1(1)–(3) (`comm_hom_of_central_values`).

## 6. Transfer and compliance

- **Transfer to `leaf_O6_plane_s1_eq`.** N1, N2, N4(a) and repaired L4 use none of the strictness hypotheses beyond m(M) = 4m(D) and CD = M, so they transfer.
- **Do-not-cite compliance.** Nothing from the CONTEXT.md do-not-cite lists is used:
  - no lift-independence of raw squares;
  - no H8.4, C8 or CJ1;
  - no r12 Lemmas 6/18/27;
  - no "complementary planes lift to cyclic kernels".
  - The only external theorem used is the CD sublattice theorem (Isaacs FGT §1G).
- **Near-witnesses.** By the L4b addendum, cand_10/cand_11 are line-shaped, not plane-strict, so they give no evidence against S2, S4a or S4b.
