# L4b — YES attempt inside `leaf_O6_plane_s1_strict` (witness construction), continuation

Continues `lean/L4/leaf_O6_plane_s1_strict_yes.md` and `lean/L4b/yes_leaf_O6_plane_s1_strict/` (amY.g, run1, run2).
Evaluator: `evolve/evaluate.ps1 <cand> 900`. **Result: no witness found; best score 91.43.**

## 1. Shape forced by the branch (planeStrict, r = d = 1, b = 2, independent characters, s = 1)

- Case 2: MN = P, D = M∩N, P/D ≅ C4×C2², M/D ≅ C2² (plane), N/D = ⟨tD⟩ ≅ C4, d(P) ≥ 3, |P| ≥ 8192,
  P/N faithful on N^ab, |M'| = |N'| ≥ 16, class ≥ 3.
- C = K_M is abelian, CD = M (C maps ONTO M/D), C∩D ≤ A = H_D, H_M = C·C_D(C).
- B = K_N, [BD:D] = 2, so B ≤ D2 := D⟨t²⟩ and B maps onto 2C4 ≤ N/D.
- f : M → N an isomorphism with f(C) = B, f(H_M) = H, f(D) = D' ≠ D, D' ⊇ ⟨t²⟩-image (N3 of the NO draft).
- Central plane 𝒵 = ⟨z1,z2⟩ ≤ R = Ω1Z(P); w ∈ W∖R ≤ D with [w,x] = z_i for every x ∈ G_i∖N, C_P(w) = N,
  D = C_M(w); h_i ∈ H_i∖H acts on B as the transvection b ↦ b·z_i^{λ_i(b)}, λ_i independent, λ_i(w) = 1.
- S = Ω1Z(D) = UW, [S:U] = 2, [U:R] = [W:R] = 2. m(P) = m(M) = m(N) = m(G_i) = 4m(D).
- Generators: P = ⟨t, c_1, c_2, D⟩ with c_1, c_2 ∈ C a basis of M/D; the three overgroups are G_i = N⟨c_i⟩
  (c_3 = c_1c_2), and all of the G-asymmetry is carried by 𝒵 = ⟨[w,c_1],[w,c_2]⟩.
- Amalgam form (r2 Lemma 1): P = (Y ⋉ Y)/Δ with Y ≅ M ≅ N, E := K_Y abelian characteristic, a C2²-kernel Db with
  E·Db = Y (C side) and a C4-kernel Da with [Y : E·Da] = 2 (B side), and Da ≅ Db.

## 2. Candidates

| k | construction | |P| | d(P) | score | MN / G match | inv(M)/inv(N) | exterior involutions per line | near-miss |
|---|---|---|---|---|---|---|---|---|
| (L4b run1/run2) | amalgams Y = E ⋊ C4 and E ⋊ Q (|Q| = 8), E a permutation module, |Y| = 2048 | 8192 | — | not built | — | — | — | 0 isomorphic (Da, Db) pairs in every family visited |
| (run3) | amalgams Y = E ⋊ C2², E = ⊕ (Z/2^k)[Q/H], |Y| = 2048 | 8192 | — | not built | — | — | — | #Da = 0 in every family: explained by Lemma Y1 below (stopped early) |
| screen1/2/3 | cand_10 (L3 O6Mark11) with all square relations g1², g2², g3² re-tailed by words in ⟨g6..g13⟩ (512 variants) and central tails on 4 slots (256 variants) | 8192 | 5 | — | — | 128/192 or 192/192 or 64/192 | always [0,0,192] or [0,0,64] | only central (g12, g13) tails are confluent; exterior involutions never leave the g3-line |
| 1 | `cand_1.g`: cand_10 + g6^g3 = g6·g12 (central cocycle; L4 mutate3 base) | 8192 | 5 | **91.43** | 13/14, 37/42 | 192/192 | [0,0,192] | equalising inv(M) = inv(N) does NOT raise MNmatch (another class/element statistic still differs); G3 has twice the involutions of G1, G2 |
| 2 | `cand_2.g`: cand_1 + g3² = g12 | 8192 | 5 | **91.43** | 13/14, 37/42 | 64/192 | [0,0,64] | reducing the G3 excess from 192 to 64 still leaves the 2+1 split; scores identical |

Both evaluations finished well inside 900 s (≈ 4–5 min each). The cand_10 family is a LINE (L4 finding: H_M = E⟨g3⟩,
H_N = E⟨e⟩, A = E, q = 2), so it is not in planeStrict; it is recorded as the best available scaffold.

## 3. What the near-misses say

1. In the cand_10 family the lift of line 3 (g3) is an involution modulo the last layer, while the lifts of lines 1, 2
   square to non-central pc generators (g1² = g10, g2² = g8). The only confluent deformations of these square maps are
   central tails, which cannot create involutions in g1N or g2N. So the exterior involutions are confined to one line
   (2+1 split) throughout the family. By the counting identity this is fatal (Lemma C below).
2. Equalising inv(M) = inv(N) (cand_1) leaves MNmatch at 13/14: the remaining M/N difference is in the class-size /
   element-order distribution beyond involutions. So the involution count was not the only kernel obstruction.
3. Amalgam families with abelian E = K_Y and elementary Y/E never produce the B side (Lemma Y1). Families with
   Y/E ≅ C4 or |Y/E| = 8 produce both sides but never an isomorphic pair Da ≅ Db (run1/run2): Da contains the abelian
   subgroup Da∩E of index 2, while Db∩E has index 4 in Db, so Db needs an extra abelian subgroup of index 2 that the
   permutation modules never supply.

## 4. NO-side lemmas

**Lemma Y1 (no elementary complement to K_N).** In planeStrict, B = K_N has no elementary abelian complement in N,
and (via f, since f(C) = B) C = K_M has no elementary abelian complement in M.
*Proof.* Let χ : N → N/D ≅ C4. Then χ(B) = 2C4, because [BD:D] = 2. If N = B⋊Q with Q elementary abelian, write any
t ∈ N as t = qb. Then t² = q²·b^q·b = b^q b, and χ(t²) = χ(b^q) + χ(b) = 2χ(b) = 0 because χ(b) ∈ 2C4. So every
square of N lies in D, contradicting N/D ≅ C4. Transport along f gives the M statement. ∎ (This explains run3's #Da = 0.)

**Lemma C (exterior involution balance; every witness).** For each i, the number of involutions in G_i∖N is
(inv(P) − inv(N))/3, and all of them lie in K∖N. In particular inv(P) ≡ inv(N) (mod 3), and either every line carries
exterior involutions or none does.
*Proof.* G_i ≅ G_j gives equal involution counts, and G_i = N ⊔ (G_i∖N) with the three exterior pieces disjoint and
covering P∖N (counting identity). Lemma A puts every involution in K. ∎

**Lemma C' (plane-strict refinement).** Pick c_i ∈ C∩(X_i∖D), where X_i = M∩G_i (possible since CD = M). Then
c_i ∈ G_i∖N, and c_i(C∩D) ⊆ G_i∖N. If C is elementary abelian, each G_i∖N contains at least |C∩D| exterior involutions
in the coset c_i(C∩D), symmetrically in i.
Combined with Lemma C this gives an exhaustive split for the NO side: (a) every line carries exterior involutions,
which is forced when C is elementary; or (b) no line carries any, so Ω1(P) ⊆ N. Then inv(M) = inv(N) = inv(P)
forces Ω1(P) ⊆ M∩N = D. The cand_10 family behaves like neither (one line only), which is why it fails.

## 5. Structural lesson

1. planeStrict forces C = K_M abelian onto M/D and B = K_N onto 2C4. By Lemma Y1 the C4 direction of N must come from
   a non-split (or non-elementary) extension over B, so Y/K_Y needs elements of order 4 or a non-split cocycle.
2. The amalgam form requires Da ≅ Db with Da∩E of index 2 in Da but Db∩E of index 4 in Db. Permutation-module
   E ⋊ Q families never achieve this, so E must be a non-permutation (e.g. Z/4-lattice or non-split) module.
3. The cand_10 scaffold is a line, its exterior involutions sit on one line, and central cocycles cannot spread them
   (Lemma C). It is a dead end for planeStrict.
4. Equal kernel involution counts are not enough: cand_1 equalises them and MNmatch stays 13/14.
5. Next YES step: design Y = M with K_Y abelian of index 8 with Y/K_Y ⊇ C4 non-split, and enforce elementary C
   (Lemma C' (a)) so that exterior involutions are symmetric across the three lines by construction.

