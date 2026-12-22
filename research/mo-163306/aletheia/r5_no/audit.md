# Round 5 NO — sceptic audit of review 2

**Model:** grok-4.7

**Scope.** Independent re-derivation of the three claims in `review_2.md` that future rounds will cite. Not a new attack on the remaining open region. The existence question is not solved; the review already says so.

**Claims audited**

1. Draft Theorems 8–10, which the review certifies: no witness has cyclic `M'`, and every witness has `|M'| ≥ 8`. This closes `M' ≅ C4` and `M' ≅ C2²`.
2. Review §A: every witness has `M' ∩ N' ≠ 1`, with no restriction on the derived groups.
3. Review §C: no witness has `d(M') ≤ 2` and `(P')²` cyclic. In particular no witness has `P' ≅ C_{2^k} × C2²`. This includes the derived types of the four named near-misses.

**Verdict on these claims: minor.** All three are correct. Two inferences are not immediate from the sentences written (the operator step in §A2, and the product-error step in §C); both fill in. One parenthetical in §B gives the wrong reason for a true conclusion. Nothing certified is false.

Notation follows the draft: Case 2, `H = M'`, `F = N'`, `J = H ∩ F`, `R = HF`, `X = P'`, `V = M/D`.

---

## 1. Theorems 8–10 (cyclic derived kernels, and `|M'| ≥ 8`)

Re-derived from Lemmas 7, 8a, 8b and the minimum-order lemma, using Theorem 11 (`|M'| ≠ 2`) and the round-4 exclusion of class at most 2 with elementary abelian derived subgroup as imported black boxes. Those imports are not re-proved here.

**Lemma 8b, re-checked.** If `J = 1` then `D' ≤ J`, so `D` is abelian and `P' ≤ D` is abelian. Cross actions land in `J`, so they vanish, and `R = H × F`. The conjugation image of `M` on `H` is a quotient of `V ≅ C2²`; the image of `N` on `F` is a quotient of `C4`. An isomorphism `N → M` identifies the two images, so each is a common quotient of `C4` and of `C2²`, hence has order at most 2. Thus `t²` centralizes `R`.

**8(A), `J ≠ 1`, minimal cyclic-derived witness.** `Aut` of a cyclic group is abelian, so `P'` centralizes `H` and `F`, and `R ≤ Z(P')`. Then `[P', P'] ≤ J` has exponent 2, `(P')² ≤ R`, and `R^{e/2} = T`, the common order-2 subgroup. The class-2 power formula with central corrections in `R` makes `v ↦ c_u^e` a homomorphism `V → T`. Equal exponents of the `A_v` kill it. The same formula modulo `T` makes `v ↦ c_u^{e/2} T` a homomorphism into `Ω₁(R)/T`, which has order at most 2 because `R` is 2-generated and abelian. For `e = 4` the binomial coefficient `binom(2,2)` in the usual notation is the wrong object: `binom(2,2) = 1`, but the power formula uses `binom(2,2)` wait — it uses `n(n-1)/2 = 1`, which is odd. The commutator correction is then in `T`, so the class in `Ω₁(R)/T` is still multiplicative. The review's sentence on this point is right. Equal orders of `A_v^{e/2} = T⟨c_u^{e/2}⟩` kill the second map. Lemma 7 with the functor `(·')^{e/2}` descends to a smaller cyclic-derived witness, contradicting minimality or Theorem 11. Minimality is only used in this branch; (B) and (C) do not use it.

**8(B), nontrivial action.** The norm relation `e | (1+a)(1+a²)` and `a ≡ -1 mod (e/2)` are correct, and `v₂(a-1) = 1` for a nontrivial action when `e ≥ 8`. The bounds `|A_y| ≤ 4e` and `|A_x| ≥ e²/2` kill `e > 8` and `e = 8`. For `e = 4` the action is inversion, `C_M(H) = D⟨y⟩` is abelian, and equality forces `A_x = A_{xy} = A_y = FH²`.

The sentence "x centralizes `FH²`" is true and does not contradict `[H, x] = H² ≠ 1`. Inversion on `C4` centralizes the unique order-2 subgroup, and `[F, M] = 1`, so `x` centralizes `F × H²` while `[D, x] ≠ 1`. Thus `C_{G_x}(G_x') = ⟨D, t², x⟩` is nonabelian and `C_{G_y}(G_y')` is abelian. This uses three-way isomorphism, as the review's issue 1 says. It is enough to kill a witness. It does not by itself kill a single matching pair; §B repairs that under `J = 1`, which §A then shows never occurs for a witness.

**8(C), trivial action.** Then `e | 4`, so `e = 4`, `R ≤ Z(P)`, and `K` has class at most 2. The identity `[k², w] = [k, w]²` (commutator central of order dividing 4, and here of order 2 on the relevant cosets) excludes involutions in `K \ N`, so `m = 2`; `m ≥ 3` would make `k ↦ k^{2^m}` a homomorphism and contradict Lemma M(3). Fourth powers on `D`-cosets of `K` are fibres of `d ↦ d⁴` because `[D, K]` has exponent 2, so the binomial correction vanishes. Elements outside `K` have order at least 8, so they contribute no fourth roots. Comparing `M` and `N`:

- if `t⁸ ∈ D⁴`, every nonzero `M`-coset contributes, and `M` has twice as many fourth roots as `N`;
- if not, equal fourth-root counts force every nonzero `f(v) = t⁸ D⁴`, so `|M⁴ : D⁴| = 2`, while `t⁴ D⁴` has order 4 in `N⁴/D⁴`.

No cyclicity beyond `|H| = 4` is used in the count. Both cases contradict `M ≅ N`.

**Theorem 9.** (D) For elementary abelian `H` with `J = 1` and nontrivial action, `(σ-1)² = 0` in characteristic 2, so `K` has class at most 3 and exponent of `K'` dividing 2. The fourth-power map is a homomorphism, and so is `k ↦ k^{2^m}` for `m ≥ 2`, contradicting Lemma M(3). (E) For `|H| = 4` and `J ≠ 1`, the fixed line of the unique involution in `GL₂(2)` is the same subgroup `T` of `H` and of `F`. Either some `γ₄(G_v) = T`, or every `γ₃(G_v) = T`. Lemma 7 then produces a derived kernel of order 2.

**Theorem 10** follows. Every witness has `|M'| ≥ 8`, `M'` noncyclic, and if `M'` is elementary abelian then `class(M) ≥ 3` and `J ≠ 1`. The last clause is strengthened by §A.

---

## 2. Review §A: `J ≠ 1` for every witness

Assume `J = 1`. Lemma 8b applies. Elementary abelian `H` is already excluded by Theorem 9(D). So `H ≅ F` is abelian, not elementary abelian, and the action image has order 1 or 2.

**A1, trivial action.** `R ≤ Z(P)`. Since `t` centralizes `F` and `t⁴ ∈ D`, `[d, t]⁴ = 1`, so `exp H = exp F = 4`. Then `[D, M] ≤ Ω₁(H)`. For basis lifts, `H = [D, M]⟨[u, w]⟩`, so `H/Ω₁(H)` is cyclic. The squaring isomorphism of an abelian 2-group gives `H²` cyclic of exponent 2. It is nontrivial, so `|H²| = 2`, and `|F²| = 2` because `H ≅ F`. The rest of 8(C) adapts verbatim with `[D, M] ≤ Ω₁(H)` in place of `[D, M] ≤ H²`, and with `[u, w]²` generating `H²` in place of `[u, w]` generating `H`. The fourth-root comparison never used cyclicity of `H`. This is a contradiction. No cyclicity of `H` is required, so the trivial-action disjoint case is impossible at every order.

**A2, nontrivial action.** The isomorphism `N → M` identifies `C_N(F)' = (1+t)F` with `C_M(H)' = (1+σ)H`, as subsets of `H`, because `φ(t)` induces the unique nontrivial action `σ`. So `W = [D, y] = (1+σ)H` and `|W| = |W_F|`. Also `2W = 0`. Both `[D, x]` and `[D, xy]` are inverted by `σ`, and the product formula `U_* = WU` passes inversion to `W`.

The review's sentence "`(σ-1)H ≤ U`, whence `W ≤ U`" is not an immediate inference: on a non-elementary group, `1+σ` and `σ-1` differ. The missing identity is `(1+σ)h = h² [h, x]`. Both factors lie in `U` (`2h ∈ U` from `[y², x] = [y, x]²`, and `[H, x] ≤ U`), and `W = ⟨(1+σ)h⟩`, so `W ≤ U`. Replacing `x` by `xy` gives `W ≤ U_*`, hence `U = U_*`. This is the one step a future round must not copy verbatim.

Then `|U| > |W|`. Otherwise `U = W` has order 2, `2h` and `(1+σ)h` both generate `U`, and `σ` fixes `h` and `U`, contradicting a nontrivial action. The derived-order comparison

`2|F||W| ≤ |F||U| ≤ |A_x| = |A_y| ≤ 2|F||W|`

forces `A_x = A_{xy} = FU` and, because `y` centralizes `R`, also `A_y = FU`. Odd elements act nontrivially on `F`, so `C_{G_y}(A_y) = ⟨D, t², y⟩`. Equal indices force `C_{G_x}(A_x) = ⟨D, t², x⟩`, so `x` centralizes `U` and also inverts `U`, hence `2U = 0`. Commutators of the generators then give `C_y' = WW_F` and `C_x' ⊇ UW_F`, of unequal orders because `|U| > |W|` and `H ∩ F = 1`. This contradicts `C_x ≅ C_y`.

The case `W = 1` is included: then `C_y'` is smaller than a subgroup of `C_x'` by the factor `|U| = 2`.

Thus no witness has `J = 1`. Combined with Theorem 10, every witness has `|M'| ≥ 8`, `M'` noncyclic, and `M' ∩ N' ≠ 1`.

---

## 3. Review §C: `d(H) ≤ 2` and cyclic `(P')²`

**The unstated input.** For any group, `G/℧₁(G)` has exponent dividing 2, hence is abelian, and `G' ≤ ℧₁(G)`. In particular `X/X²` is elementary abelian, `H' ≤ H²`, and `Φ(H) = H²`. So `d(H) ≤ 2` means `|H/H²| ≤ 4`, and `Aut(H/H²)` embeds in `GL_r(2)` for `r ≤ 2`. A 2-subgroup of `GL₂(2) ≅ S₃` has order at most 2, so is abelian. The review's phrase "a 2-subgroup of `GL₂(2)` or smaller" is therefore correct, including when `H` is nonabelian. GAP spot-check: no 2-group of order at most 256 has `G' ⊈ G²`, as this theorem predicts.

**The claim.** Let `T = H²`. Equal orders and uniqueness of subgroups of the cyclic group `X²` give `T = F²`. If `T = 1` then `H` has exponent 2 and order at most 4, contradicting Theorem 10. Conjugation by `P` on `H/T` has abelian image, so `[X, H] ≤ T`, and likewise for `F`. Since `T ◃ P`, `[R, X] ≤ T`. Modulo `T`, `R` is generated by two commuting groups of exponent 2, so `R² = T`.

Lemma 8a and the expansion `(r c_u^j)² = r² [r, c_u^j] c_u^{2j}`, with both correction factors in `T`, give `A_v² = T⟨c_u²⟩` and `|A_v² : T| ≤ 2`. Equal orders inside the cyclic group `X²` give a common `S = A_v²`.

If `S = T`, Lemma 7 with the functor `(·')²` descends to a witness whose derived kernel has order at most 4, contradicting Theorem 10.

If `S ≠ T`, then `|S : T| = 2` and `S` is cyclic, so every element of `S \ T` generates `S`. Thus each `c_u²` for `uD ≠ 1` generates `S`, and `c_u` centralizes `S`. Let `z = [c_x, c_y]`. Then `z ∈ X' ≤ X² ∩ R`, so `z² ∈ R² = T`. Squaring on the cyclic group `X²` has preimage of `T` equal to `S` (here `T = S² ≤ X⁴`), so `z ∈ S`. Hence `z` commutes with `c_x` and `c_y`, the class-2 identity applies, and `z² = [c_x², c_y] = 1`. So `z ∈ Ω₁(X²) ≤ T`.

Modulo `T`, `R` is central of exponent 2 and `z = 1`, so `c_x` commutes with `c_y`. The product formula gives `c_{xy} ≡ c_x c_y ε` with `ε ∈ R`, and

`c_{xy}² ≡ c_x² c_y² mod T`.

Both squares lie in the unique nontrivial coset of `T` in `S`, so their product lies in `T`. Thus `c_{xy}² ∈ T`, contradicting that `c_{xy}²` generates `S`. This is the product-error step. It is correct; the review only sketches it.

**The consequence.** No witness has `X ≅ C_{2^k} × C2²`. Such an `X` is abelian, so the claim applies (`X²` is cyclic, and the `d(H) ≤ 2` branch is the claim). If `d(H) = 3`, then `H` is abelian of rank 3, so `Ω₁(H) = Ω₁(X)` has order 8, and likewise for `F`. Both contain `Ω₁(X)`, and `X/Ω₁(X)` is cyclic, so equal orders force `H = F`. Lemma 3 makes `X/H` elementary abelian and cyclic, hence of order at most 2, and `β: V → X/H` surjective. Order 2 gives unequal `|A_v|`. Order 1 gives `A_v = H = P'` for every `v`, and Lemma 7 produces abelian kernels.

Independent check: `g9_A1` has order 1024 and `P'` of invariants `[2, 2, 4]`, with `(P')²` cyclic of order 2. The review's quotient table gives the same type, or `[2, 2, 8]`, for the other three named near-misses. None of those derived types can occur in a witness. That does not make the near-misses into witnesses; it explains why they cannot be completed.

---

## 4. What the verifier under-wrote, but did not get wrong

- **§A2.** "`(σ-1)H ≤ U`, whence `W ≤ U`" needs `(1+σ)h = h² [h, x]`. Do not cite the "whence" alone.
- **§C.** "The quotient by squares is abelian" is the exponent-2 fact above, not a special property of cyclic squares. The product-error calculation is a sketch. Both are filled in above.
- **§B, elementary extension.** `⟨D, t², y⟩` is abelian because `exp(G_y') | 2` forces `c_y² = 1`, hence `[y, t²] = 1`. The review's reason, "all squares in `G_y` are central", does not by itself give the commutator. The conclusion stands, and the index-2 obstruction in `G_x` is correct. §B is therefore a genuine pairwise theorem under `J = 1` and `|H| ≥ 4`. For witnesses that hypothesis is empty, by §A. It does not advance Conjecture 6 in the remaining region.
- **Remark 2 of the draft.** Confirmed false, as the review says. All five involutions in `Aut(C4 × C2)` satisfy `(σ-1)² = 0`. For exponent 4 the operator identity the draft wanted is zero, not nonzero. §A does not need this; it kills `J = 1` without a class bound on `K`.
- **§D.** Read as a sufficient condition, not a general proof of the 2+1 split. The printed quotient table matches the stated root counts. The 272 markings were not re-run here. The argument is not load-bearing for the three claims above.

---

## 5. Still open

No witness has cyclic `M'`, or `|M'| ≤ 4`, or `J = 1`, or `d(M') ≤ 2` with `(P')²` cyclic. In particular the derived types of `g9_A1`, `g9_B1`, `g10_A1` and `g10_B2` are impossible for a witness.

Still open: `|M'| ≥ 8`, `J ≠ 1`, and either `d(M') ≥ 3`, or `d(M') ≤ 2` with `(P')²` noncyclic. The smallest abelian possibilities inside that region are `M' ≅ C4 × C2` with `(P')²` not cyclic, and elementary abelian `M'` of rank at least 3, class of `M` at least 3, and `J ≠ 1`. Conjecture 6 remains open in that region. Section D does not close it.

---

## 6. GAP spot-checks

Scripts in this directory, each under a minute except the order-256 census (about five minutes). No process was stopped.

- `audit_nearmiss.g`: `g9_A1` has `|P| = 1024`, `P'` invariants `[2, 2, 4]`, `(P')²` cyclic of order 2.
- `audit_aut.g`: `|Aut(C4 × C2)| = 8`, five involutions, each with `(σ-1)² = 0`.
- `audit_sceptic.g`, `audit_sceptic2.g`: no 2-group of order ≤ 128, and no 2-group of order 256, has `G' ⊈ G²`. Same for two-generated groups. This only confirms the exponent-2 theorem; it is not an input to the proofs.
