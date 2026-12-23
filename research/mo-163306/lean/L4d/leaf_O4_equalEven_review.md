# Review: `lean/L4b/leaf_O4_equalEven_draft.md` (L4d adversarial verifier)

## Verdict: **major**. The partial result is proved, but the leaf is not closed.

The generator was killed just after its last write. The draft is nevertheless complete: 871 lines, ending with the §9 residual table and the list of mechanical checks. It does **not** claim to close `leaf_O4_equalEven`. It proves a set of cuts and splits the leaf into six named residual rows.

I checked every proved cut step by step. All of them hold. I found only presentational issues (listed in §4), and none of them affects a conclusion. The six residual rows remain open. Together with the closed cuts they cover the whole leaf. The leaf therefore remains `sorry`. It should be replaced by the six residual sub-branches listed in §5.

## 1. Mechanical screen

All scripts were re-run with GAP 4.16.1 (Cygwin) and Python 3. Each exited 0, and every number matches the draft.

| script | output | draft |
|---|---|---|
| `leaf_O4_equalEven_tensor.py` | equal-profile triples: 2835. Asserts that α is the unique profile maximiser on every line. | 2835 |
| `leaf_O4_equalEven_tensor.g` | 2835; EE2 `[228,128]`. Independently asserts that `P_1` has dimension 4 and strict profile dominance on all 228 triples and lines. | same |
| `leaf_O4_equalEven_check.g` | `[79,5,5,3,2]`; at 16: `[16,2,14]`; at 32: `[157,2,120]` | same |
| `leaf_O4_equalEven_rows.g` | `[107,51,138,98]`, `[64,256]`, `[144,1008]`, 48 pencils | same |
| `leaf_O4_equalEven_uniform.g` | `[5562,1060,5084]`; paired first exit 2/3/4: `[64,2]`, `[512,2]`, `[4096,2]`; `[4,24,24,16]`; candidate 6: `[256,[4,2],2]` | same |

I also read the script logic.

- **Exhaustive enumeration.** `tensor.py` enumerates by first-independence coding: each choice is an old vector `0..2^b-1` or the new basis vector `2^b`. Profiles are computed in the line's own span, canonically recoded with α = 1. The slice `cols=[...][1:]` correctly gives 15 nonzero `c` × 7 nonzero `g`.
- **Normalisation in `tensor.g`.** The script normalises to `(p,q) ∈ {(1,2),(2,1)}` and `b,d ∈ {0,2}`. This is justified for three reasons:
  - α ∈ `P_1 = [C,N]`.
  - `x` may be replaced by `x+c` when `q = α+p`, because `[c,h] = 0`.
  - `u` may be added to `c` or `x`, because `u ∈ U ≤ C_C(Y)`.

  The filter `Maximum<4 → skip` drops exactly the triples that lie inside `P_1`.

**Extra independent test.** I tested the §3 norm bound with my own script: an element of order `2^m` (`m ≥ 2`) with `|V_{m-1}| ≥ 4` has `|V_0| ≥ 2^{2m-1}`. The test covered matrices over `Z/2^4` (exhaustive), `(Z/4)^2` (exhaustive), `(Z/8)^2` (exhaustive), `(Z/4)^3` (random) and `(Z/2)^5` (random). I found no counterexample among 4703 cases with `m=2` and 1173 cases with `m=3`.

## 2. Citation audit

Everything cited is proved in CONTEXT.md, CASETREE or an accepted review:

- c4 H2.1;
- c4 H2.3 (equal-length formula `ℓ(C(X)) = ℓ(C(D)) + 2ℓ[H_D,H_X]`; index-4 cover elementary);
- F13 descent, F15 and F17;
- the L2 setup: `C_P(B)=H`, `C_P(C)=J` and the `z_v` injection;
- the L3 review repairs: `U ≤ I` via `J ≤ D⟨t²⟩`, and `Z(M)=U` for `a>1`;
- the equalMixed correction `κ = 1`.

Nothing on the CONTEXT.md do-not-cite lists (lines 127–229) is used. In particular, the draft does not use H8.4, C8, CJ1, H4.3, H1.4, the r12 lemmas, lift-independence of raw squares, the class-3 half of r8 Thm 21, `C_P(M)=Z(M)`, or the unverified O1, L21 or O2b. Where the draft needs `C_P(M)`, it uses only `C_P(M) ≤ C_P(B) = H ≤ M`.

## 3. Step audit

**§1 (inputs, no intermediate member inside L).** Correct as set up in L2/L3.

**§2 (paired first exit ⇒ descent otherwise).** Valid.
- The words are well defined: by minimality, proper subwords in both directions stay in X, and intermediate joins lie in `X ≤ H`.
- The pair isomorphism `(A_-,E) ≅ (E,A_+)` holds, and `XA_±` are members (as `S_i` joins).
- The index equality uses `C_P(E)=X`, `C_P(X)=E` and duality.
- `b_0 ≥ 4` follows by plane projection.
- If no paired exit exists, the subgroup S produced is preserved by every kernel isomorphism and every line isomorphism, and it is normal in M and N. Descent is then the F13 argument. F13 is stated for iso-invariant *rules*. The draft applies it in the form "a subgroup preserved by all kernel/line isos". This form is the same proof, via the third isomorphism theorem, and earlier reviews used it too. Acceptable.

**§3 (L/X cyclic, a > 1 ⇒ contradiction).** Valid.
- The norm bound holds: the last nonzero `V_i` is inverted, hence noncyclic, and the involution counting is correct. I also tested it as described in §1.
- `C_B(L)=I` follows by the strict weight bound.
- The D8 automorphism facts are correct.
- In the abelian `X⟨j⟩` case, the member forces `b_0 = 8` and `Y_N = J`, hence `[B,J] ≤ I`. This contradicts the order-4 action of ℓ on `B/I`.
- Equal length comes from H2.3 applied to `M ≅ N`.
- *Minor:* the exclusion of a cyclic index-4 cover re-runs the H2.3 proof on the section `X<Y` with E. It does not cite a literal statement. The draft says so, and the re-application is sound.

**§3a (nonabelian J/X).** Valid. Checked: the character χ, its extension `ψ: T → Z/4`, the splitting `A = K ⋊ Q`, the two involution counts, and the Φ argument.

**§3b (a = 2, H/X and J/X elementary).** Valid. K acts faithfully on `B/I`, by comparing the image of `gh-hg` (order 4) with the bound ≤ 2.
- *Minor wording slip:* in the order-4-element subcase, "kernel line jX outside L/X" is inaccurate. jX may lie in `L/X = Ω_1`. But then `X⟨j⟩ ≤ L` would be a member inside L, which §1 forbids. The conclusion stands.

**§4 (power cut).** Valid.
- `G_v/J = N/J × C2` gives `[C,G_v^{2^k}] = [C,N^{2^k}]`.
- The rule `Y ↦ [Z(H_Y), Y^{2^k}]` is iso-invariant, so F13 applies literally.
- The cyclic-A case closes with `2^k = e/2`, which uses `e ≥ 4`; this is available here.

**§5 (EE1, a = 1, [I:U] = 2).** Valid, including for nonabelian X.
- `e = 4`, A is elementary, and `r = Vi ∈ R`.
- §5a: d and t act trivially on `B/I` and `C/I`. Hence `[B,N],[C,N] ≤ I`, `[B,J],[C,H] ≤ R`, `T_1(I) = ⟨α,β⟩` and `2B, 2C ≤ U`.
- §5b: k = 0, so N/X is abelian and `r = α`.
- §5c: `c_g ∈ B`; `[h,ℓ²]` takes at most two values, so `f(ℓ)` is even and `f(I) = UW`.
- §5d: `f(α) = α` for every kernel isomorphism f.
- §5e: `R = Ω_1 Z(G_v)`, because `C_W(h_v) = R` by the injection `w ↦ [w,h]`. The biadditive map is intrinsic, the matrix shape and constraints are justified, and the certificate checks.
- Descent uses `⟨α⟩ ≤ R ≤ D`. α is fixed by all kernel isomorphisms, so it is characteristic in M and N, and it is fixed by all line isomorphisms. That is what the F13 proof needs.

**§6 (a = 2, e = 4 inclusions).** Valid.
- `[C,H] ≤ U`, `[B,J] ≤ U` and `2B, 2C ≤ U` all hold. This includes the order-8 alternative, argued via b, Ω, s and `p_*`.
- `[C,P] ≤ R` and `2C ≤ R` hold, via the linear map `H/F → F/X` and the resulting abelian line quotients.

**§7 (`|[C,H]| ≥ 8`).** Valid.
- If `|[C,H]| = 4`, the contractions are nonsingular. Then there is no intermediate member, so the pairing is full, and the transvection trace argument forces t to act trivially on the image. That is impossible.
- If there is no intermediate member, then `|[C,N]| ≥ 8`.
- *Minor:* the order of presentation is awkward but not circular.

**§8 (`|[C,N]| = 4`).** Valid.
- `P_1 ≠ P_0`.
- `16 ≤ |[C,H]| ≤ 32`.
- `b_0 = 4`, and the `[X,H]` interval is not a cover.
- `P_0 ∩ P_1 = ⟨α⟩`.
- The independence of `p_l` and the permutation argument check, and the tensor computation confirms them.

**§9 (residual table).** Exhaustive. The case split is a ≥ 2 with L/X cyclic or noncyclic, then a = 2 versus a ≥ 4, then e = 2a versus e > 2a, then the size of `[C,N]`. Every cell is either closed above or listed below.

## 4. Minor issues (no effect on conclusions)

1. §3: the cyclic-cover exclusion re-applies the H2.3 proof to a section. It is not a literal citation. Add one sentence saying so.
2. §3b: fix "kernel line jX outside L/X" (see §3 above).
3. F13 is used in its "preserved subgroup" form, which is the same proof. Make this explicit in §1.
4. §7: reorder so that the |[C,N]| statement comes after the pairing lemma it uses.

## 5. Result

**Closed sub-branches (fully proved):**
- (a) a > 1 with L/X cyclic. Consequently A is noncyclic in every surviving row.
- (b) a = 2 with H/X or J/X non-elementary.
- (c) The §4 power cut: any row in which `[C,N^{2^k}]`-type containment holds for some k. In particular, EE1 with A cyclic.
- (d) EE1 (a = 1) with `[I:U] ≤ 2`, i.e. `I = U` or `[I:U] = 2`, for nonabelian X too.
- (e) a = 2, e = 4 with any failure of `[C,H] ≤ U`, `[B,J] ≤ U`, `[C,P] ≤ R` or `2C ≤ R`, or with `|[C,H]| = 4`.
- (f) a = 2, e = 4, `|[C,N]| = 4` with any of the following: `P_0 = P_1`; `|[C,H]| ∉ {16,32}`; `b_0 = 8`; or the `[X,H]` interval a cover.
- (g) Every row without a paired first exit closes by descent.

**Open residual sub-branches (exhaustive).** Each has A noncyclic and a paired first exit.
- **EE1r**: a = 1, `[I:U] ≥ 4`, and the §4 power containment fails for every k.
- **EE2s**: a = 2, e = 4, `|[C,N]| = 4`, `|[C,H]| ∈ {16,32}`, `b_0 = 4`, `P_0 ∩ P_1 = ⟨α⟩`, with the §6 inclusions.
- **EE2t**: a = 2, e = 4, `|[C,N]| ≥ 8`, `|[C,H]| ≥ 8`, with the §6 inclusions.
- **EE2l**: a ≥ 4, e = 2a, L/X noncyclic.
- **EE3s**: a = 2, e > 4, H/X and J/X elementary.
- **EE3l**: a ≥ 4, e > 2a, L/X noncyclic.
