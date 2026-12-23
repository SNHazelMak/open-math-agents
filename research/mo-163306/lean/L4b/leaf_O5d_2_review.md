# Adversarial review: `leaf_O5d_2_draft.md` (L4b)

**Verdict: ACCEPT.** The argument derives `False` from `Branch 1 1`, `b = 1`, `HM ⊔ N = ⊤`, `s ≥ 2` and `imageN = 2`. It never uses `O5.escaping`. So it closes `leaf_O5d_2`, and the same text is a proof of unsplit `leaf_O5`, hence also of `leaf_O5d_1`. No residual sub-branch.

The blank `RESULTS64` table in the draft is a documentation omission. The screen was rerun; it does not carry the proof.

## Mechanical screen

`o5d2_check64{a,b,c1,c2}.g` test the rank-one inequalities of §1, not the full hypothesis set (c4 H2.6: `|P| ≥ 2^16`, so no small model exists). T1 is the pairwise replacement inequality, T2 is the global gain hypothesis implying `m(M) = m(D)` and the plane conclusions `H_M ∩ D = H_D`, `K_D = K_M S`, and T3 is the index-2 gain. Syntax warnings about unbound globals are harmless.

Completed outputs, all with zero failures:

| range | source | T1 tests (nontrivial cost) | T2 (plane) | T3 |
|---|---|---:|---:|---:|
| order 16 | `L4/leaf_O5d_2_check.out` | 0 (0) | 0 (0) | 7 |
| order 32 | same | 1298 (1147) | 7 (7) | 50 |
| order 64, ids 1–90 | `o5d2_check64a.out` | 2733 (1693) | 5 (5) | 51 |
| order 64, ids 91–180 | `o5d2_check64b.out` | 3626 (2259) | 6 (4) | 55 |
| order 64, ids 181–225 | `o5d2_check64c1_rerun.out` | 6869 (5403) | 9 (9) | 43 |
| order 64, ids 226–267 | `o5d2_check64c2_rerun.out` | C2_PENDING | | |

The original `o5d2_check64c1.out` and `o5d2_check64c2.out` contain only the syntax warnings; those jobs died before the result line. c1 was rerun to completion. c2 was rerun in the same way; its result line is filled in below when the job exits. The script prints any `FAIL` immediately, and none had been printed when this review was drafted.

The rank-independent tail was already screened by `L3/leaf_O1_tests.g` (0 failures). I did not rerun it; `L3/leaf_O1_review.md` accepted §§2–4 and explicitly did not certify the rank-one transfer. That transfer is checked below.

## Reading of the hypotheses

Checked against `Skeleton.lean`, not against the draft's table alone.

- `relIndex`: `H.relIndex K = [K : H ⊓ K]`.
- `b = lineMax (HN.relIndex ∘ cdH)`, so `b = 1` means `H_{G_v} ≤ H_N` for every intermediate `G_v`.
- `s = log₂(U.relIndex SD)`. §1(b) proves `U ≤ S`, so `hs` is `[S : U] ≥ 4`.
- `d = lineMax log₂((fixed G).relIndex W)` with `fixed G = W ∩ C_P(G)`.
- `imageN = D.relIndex (HN ⊔ D) = [H_N D : D]`.
- `Branch 1 1` includes `Safe`: minimum witness, `MN = P`, `W ≤ D`, plus `¬ H_M ≤ D` and rank `(1,1)`. The plane hypothesis already implies the moving hypothesis.
- `O5.escaping` is the level-one residual with an escaping line (`Skeleton.lean`, `O5.escaping`). It is not `W ≰ D`. The draft's claim that `h` is unused is correct: no step mentions the level function, `R`, or an escaping line.

## §1, rank-one front end

**(a).** `Z(G_v)` centralizes `N`, so `Z(G_v) ≤ C_P(N) = Z(N)` by F8. Thus `B(G_v) = W ∩ Z(G_v) = W ∩ C_P(G_v)`. The three `G_v` are isomorphic and `B` is isomorphism-invariant, so `|W^v|` is independent of `v` (this is the content of F11 used here; the draft also re-derives it). `d = 1` therefore gives `[W : W^v] = 2` for every line. `P/N ≅ C₂²` (F3), so every `y ∉ N` lies in an intermediate `G_v = N⟨y⟩`, and `C_W(y) = W^v`. The stated gain is equality, not merely `≥ 2`.

**(b).** F10 gives `U ≤ D`. `U` is elementary and centralizes `M`, so `U ≤ S`. `C_S(M) = S ∩ Z(M) ≤ U`, hence `C_S(M) = U` and `[S : U] ≥ 4`. Also `W ≤ S`: `W ≤ D` by `Safe`, `W` centralizes `N ⊇ D`, and `W` is elementary.

**(c).** For a commuting pair `(B, E)` in `G_v`, `B' = (B ∩ N)W` and `E' = (E ∩ N)W` commute because `W ≤ Z(N)`. The product formula gives

`|B'| = |B| · [W : W ∩ B] / [B : B ∩ N] ≥ |B| · [W : C_W(E)] / [B : B ∩ N]`,

since `W ∩ B ≤ C_W(E)`, and the symmetric bound with `B` and `E` exchanged. The two writings of the product (draft's crossed pairing, and the pairing just written) are identical. Each ratio is `≥ 1`: the only possible nontrivial index is `2`, and a subgroup that leaves `N` contains some `y ∉ N`, so (a) pays the cost. Thus `m(G_v) = m(N)`. Every member of `𝒞(G_v)` lies under `H_{G_v}`, and `hb` puts that under `H_N ≤ N`.

**(d).** The same replacement with `(D, S)` is non-losing once `[S : C_S(Y)] ≥ [Y : Y ∩ D]` for `Y ≤ M`. The index is `1`, `2` or `4` because `M/D ≅ C₂²`. Index `2` uses `W ≤ S` and (a). Index `4` means `YD = M`, and `S ≤ Z(D)`, so `C_S(Y) = C_S(M) = U`, of index `≥ 4` by (b). Hence `m(M) = m(D)`. Transport by `f` gives `m(N) = m(M)`. This is an independent proof of the rank-one case of F17; F17 is not cited.

**(e).** An optimal pair in `D` remains optimal in `M` and in `N`, and the centralizers agree because the partner of an optimal subgroup is unique. So `K_M, K_N ≤ C ≤ A ≤ H_M, H_N`, with `C_M(A) = C_N(A) = C` and `C_M(C) = C_N(C) = A`. Also `S ≤ Z(D) ≤ C`, and `A, C` are characteristic in `D ⊴ P`, hence normal in `M` and in `N`. The interval lemma is re-proved, not quoted: if `C ≤ Y ≤ A` and `Y ∈ 𝒞(X)`, then `C_X(Y) ≤ C_X(C) = A ≤ D`, so the `D`-centralizer is the `X`-centralizer and `Y ∈ 𝒞(D)`.

**(f).** Dedekind and `plane` give `M = H_M D`. Replacing `(H_M, K_M)` costs `4` and `1`. Both are paid by (d), and `K_M S ≤ C`, so the replacement is optimal in `D` with first coordinate `≤ A` and second coordinate `≤ C`. Comparing with `A ≤ H_M ∩ D` forces `H_M ∩ D = A` and `K_M S = C`. Thus `[H_M : A] = 4` and `H_M/A ≅ C₂²`. Both factors are normal in `M`, so `[D, H_M] ≤ A`.

`[H_N : A] = 4` does **not** need `f(A) = A`. It uses `|H_N| = |f(H_M)| = |H_M| = 4|A|` and `A ∈ 𝒞(N)`, so `A ≤ H_N`. Then `middle` gives `[H_N : H_N ∩ D] = 2` and `[H_N ∩ D : A] = 2`.

**(g).** A CD member strictly between `A` and `H_M` meets `D` in `A` and projects to a line of `M/D`. It and its centralizer then form an optimal pair in the corresponding `G_v`, so (c) puts it in `N`, hence in `D`, a contradiction. The interval is exactly `{A, H_M}`.

**(h).** Finite modular lattices are graded (F15). Rank is additive on `K_X ≤ C ≤ A ≤ H_X`, duality identifies the two outer intervals, and (e) identifies the middle interval with `𝒞(D)`. An isomorphism `M ≅ N` preserves lattice length, so it preserves `ℓ[A, H_X]` without fixing `A`. Thus `H_N` covers `A`.

## §§2–4

These are the accepted O1 tail. I re-checked the steps that the rank-one front end feeds, not only the citation of the O1 review.

**No first escape.** `T_0 = C = K_M S` by (f). While the iterates stay in `D`, `A · f(T_{i-1})` is `A` or `H_N`; `middle` excludes `H_N`, so the next `T_i` lands in `𝒞(D)`. At a first escape `k ≥ 1`, `A S_k = H_N`. The iterates `S_{k-j}` for `j ≥ 1` lie in `D` and centralize `S`, and each intermediate image under `f` still lies in `D ≤ M`, so `[S_k, S_j] = 1` for `1 ≤ j < k`. This includes the empty range `k = 1`.

The two maps on cosets are correctly defined: `f(A) ≤ f(H_M) = H_N`, and `q` is injective because `f^{-1}(H_N) ∩ D = H_M ∩ D = A`. The witness `ℓ ∈ (S_k ∩ D) \ A` exists by Dedekind and `[H_N ∩ D : A] = 2`, and it is an involution in `H_N` centralizing `S_1, …, S_{k-1}`. The unique involution of `N/D ≅ C₄` is `eD`, so one of `f(x), f(x)e` lies in `D`; they commute because `f(x)` centralizes `S_k`. The counting `|𝓘| = |q(𝓘)| ≤ |p(𝓘)| < |𝓘|` follows. No off-by-one in the escape index.

**F-chain.** `F_i = A ∩ f(F_{i-1})` is nested by a trivial induction, equals `C_D(T_i)` because duals agree on `𝒞(D)`, and drops by index `1` or `4` because `A f(F_{i-1}) ∈ {A, H_N}`. The first stable term `B = F_n` is fixed by `f`, and every earlier drop has index exactly `4`.

**Terminal step.** `Sq(D/A) ⊆ Sq(N/A)` and `t²A ∉ D/A` for a generator of `N/D`, so the inequality of cardinalities is strict.

For `n = 0`, `f(A) = A`, and `M/A = D/A × H_M/A` because both factors are normal, they meet trivially, and `[D, H_M] ≤ A`. Exponent `2` on `H_M/A` identifies the square sets, contradicting (1).

For `n ≥ 1`, the squeeze `[D_{i-1} : D_i] ≤ 4` against `|F_i| = |A|/4^i` forces `|D_i| = |D|/4^i` and `D_i A = D`. The homomorphism `g : D_{n-1} → N/A` has kernel `B`: `A ∩ f(D_{n-1}) = F_n` because `A ≤ D` and `D_i ∩ A = F_i`, and `B ≤ D_{n-1}`. Surjectivity is the order computation `4[D : A] = [N : A]`. The membership rules `a ∈ F_n ⟺ f^{-j}(a) ∈ A` for `0 ≤ j ≤ n`, and the same for `D_n` with `D` in place of `A`, are exact. They put both `[x, z]` and `z²` in `B`, not merely in `A`. With `[a, b] = a^{-1}b^{-1}ab`,

`(xz)² = x² z² [z,x]^z ∈ x² B`,

using `B ⊴ D_{n-1}`. Every coset of `N/A` is `g(xz)`, whose square equals `g(x)²`. Thus `Sq(N/A) ⊆ Sq(g(D_n))` and `g(D_n) ≅ D/A`, contradicting (1).

## Citations

All cited facts are closed and off the do-not-cite list.

- F3: Case 2 quotient types, CONTEXT and CASETREE, CLOSED-ELEMENTARY.
- F8: `C_P(N) = Z(N)`, CONTEXT round 6 and CASETREE, from F7. `Branch.Safe.minimal` is the minimum-witness hypothesis F7 needs. The symmetric claim `C_P(M) = Z(M)` is not used; round 7 withdrew it.
- F10: `U ≤ D`, from `Z(M) ≤ D` (CONTEXT c2 H2.5; CASETREE F7/F10).
- F11: only the isomorphism-invariance of `|W^v|`, which §1(a) re-derives. The rest of F11 is not used.
- F15: CD lattice, characteristic extrema, duality, and gradedness of finite modular lattices. CASETREE CLOSED-VERIFIED (c4 H2.1/H2.3). The interval lemma is re-proved in (e). F15 is Lean debt, not a mathematical gap.
- F17 is not imported. Minimality is not applied except as the hypothesis of F8/F10. No order bound, no descent, and none of CJ1, the H2.10 remark, H8.4, C8, H4.3/H1.4, the r12 steps, the conditional class-3 descent, or the complementary-planes claim.

## What this closes

`leaf_O5d_2` is closed. Because `h` is idle, the same proof closes `leaf_O5d_1` (`O5.apart`) and `leaf_O5`. `split_O5` and O5a–c are then unnecessary for this branch; they are not contradicted. The argument does not touch O2, O3, O4, O6 or O7: those leaves lack `plane` or have `imageN = 4`, so (f)–(h) fail.

The suggested `PlaneTail` factorisation matches the dependency cut after (h). It is an encoding recommendation, not an extra mathematical claim.

## c2 result

C2_RESULT_PENDING
