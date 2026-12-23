# L4 — YES attempt inside `leaf_O6_plane_s1_strict` (witness construction)

Base: `lean/L3/yes_leaf_O6/cand_10.g` (function `O6Mark11`, |P| = 8192, d(P) = 5, score 91.43).
Tools: `twist_screen.g` (isoclinic twists), `mutate.g`/`mutate2.g` (central-cocycle hill-climb).
Evaluator: `evolve/evaluate.ps1 <cand> 900`.

## 1. Shape forced by the branch

Notation as in CASETREE §1 / L3 `leaf_O6_draft.md` §1, §8.

* Case 2: MN = P, D = M ∩ N, P/D ≅ C4 × C2², d(P) ≥ 3, |P| ≥ 8192 (minimum witness).
* O6 data: r = d = 1, i.e. [W:R] = [U:R] = 2, C_W(G_i) = R, W, U ≤ D.
* s = 1: [S:U] = 2.
* b = 2 with H_{G_i} ⊄ N: [H_{G_i}:H_N] = [B:B_i] = 2, B = B_i W.
* Independent characters: z_i = [w, h_i] (i = 1,2,3) span a *central plane* Z ≤ R;
  h_i acts on B = K_N as a transvection b ↦ b·z_i^{λ_i(b)} with λ_i(w) = 1, and for
  y = h_1h_2h_3 one has [B, y] = Z.
* plane: H_M D = M; strict weight m(M) = m(N) = m(P) = 4 m(D); m(G_i) = m(N) = m(M).
* C = K_M maps onto the plane M/D, C ∩ D ≤ A = H_D, |BD/D| = 2, [HD:D] ∈ {2,4}.
* T_M ≠ T_N (T_X = [K_X, X]); no exterior central involution.

So a witness in this branch is (generators) P = ⟨t, h_1, h_2 (or h_1,h_2,h_3 with
h_1h_2h_3 ≡ y), D⟩ with t of order 4 mod D generating P/M... (M = ⟨D, a t², b⟩ style),
the three overgroups G_i = N⟨h_i⟩ differing only in which transvection z_i the lift h_i
induces on B, and the central plane Z = ⟨z_1, z_2⟩ (z_3 = z_1z_2) carrying the
*whole* G-asymmetry. In the cand_10 model these are g12, g13, g12g13 (= `z` list), and the
lifts h_i are g1g4, g2, g3 with [g_{7+i}, h_i] = z_i.

## 2. Candidates

| k | construction | |P| | score | invM / invN | inv(G1,G2,G3) | near-miss |
|---|---|---|---|---|---|---|
| base | L3 cand_10 (O6Mark11) | 8192 | 91.43 | 128 / 192 | 192,192,384 | M≇N (inv count), G3≇G1 |
