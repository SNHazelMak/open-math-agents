# L5 review of leaf_O7_draft.md (adversarial verifier)

**Verdict: MINOR.** The leaf is NOT closed; the draft says itself that it is partial. Every Case II closure it claims is correct, and so is Lemma E. One Case I closure ("e = 2, T1∩Z ≠ 1") has a gap in the subcase Y = Z. A one-paragraph repair fixes it, given below. Once that repair is inserted, all claimed sub-branch closures stand.

## 1. Mechanical screen

I re-ran all three GAP scripts the draft left, in this session (GAP 4.16.1; each run took under 10 minutes):

- `leaf_O7_screen.g`
  - The fibre counts (same/different, by points) agree with §2. No configuration has a point value outside the fibre.
  - The Lemma E squeeze has `moving W = 0` at orders 16/32/64/128, and every full row is line-or-full.
  - The small-bottom rows behave as §4 claims: at order 64 there are 252 square-trivial-action rows, and all of them have non-elementary T.
- `leaf_O7_local.g`
  - The IIb-1 norm rows (896) and the small-bottom norm/interchange rows (64) pass.
  - The derived-size formula holds on 598 sections and 36544 elements.
  - Case IIa: 3906 rows are jointly injective and 42 are mixed. The mixed rows are exactly the C4×C2 rows that §5 excludes by the square/non-square case split.
  - The Case I rank 3 and rank 4 point tests (24/576 and 360/17280) pass.
- `leaf_O7_index4.g`
  - The `intrinsic` and `full` columns are 0 at orders 32 and 64. At order 128 there are 148 rows in `other` and 0 in `full`, consistent with §6.
  - The noncentral order-128 control and the three central extensions pass.

No assertion fired, and the output is identical to the saved `.out` files. These scripts only screen the lemmas; they do not prove them.

## 2. Step-by-step audit

### §2 repairs of the L4b draft: correct
- The point inequality holds.
- The point representatives lie in E(G_v) ≤ N; this is c4/test2 Cor 4, which is proved.
- The fibre counts are t_c and 1 + 2t_c.

These match the L4b review's requested repairs.

### §3 Lemma E: correct
Claim: if W ≤ D, then [E(M) : E(M)∩D] ≤ 2.

Suppose instead that E(M)D = M. Every d ∈ E(N)∩D has d² ∈ U and [d, M] ≤ U, so E(N)∩D ≤ E(M)∩D. E(N) has even projection, since x² ∈ W ≤ D. Hence |E(N)| ≤ |E(M)|/2, which contradicts M ≅ N.

The variant with one exterior s, using C_W(s) = R, is also correct. Lemma E closes **II.any-full** and the Case I row **[E(M):E(M)∩D] = 4**.

### §2 Case I, e = 2 (Claim I): one gap, repairable
These steps check out:
- x ∈ D, [x, D] = ℓ ≤ R, [wx, M] = Zℓ, and Y ≤ R.
- The only point value of N is z, so only the case z ∉ Z needs treating.
- E(G_v) = E(N). If not, the injection V → S/R gives z ∈ Y and then Y = Z, a contradiction.
- The Y0 dichotomy: either Y0 = Y, or z ∈ Y0.
- The points of G_v are exactly N and Q = C_{G_v}(u), with N∩Q = D⟨t²⟩.
- The two counts: Z∩Y0 ∈ {1, Z}, and Z∩T1 is not a line.

**GAP.** In the paragraph "Z ≤ T1", the draft asserts that "Z∩Y is a line". This is false when Y = f(Z) = Z. Then Z∩Y = Z, Y0 = Y = Z and T1 = Z⟨z⟩, so T1∩Z = Z ≠ 1. The claimed conclusion T1∩Z = 1 is therefore not proved in this subcase.

**Repair.** Use the intrinsic rule X ↦ [E(X), ∩{index-two CD members of X}]:
- On M, N and G_v it equals Y0, and Y0 = Z by the analysis above.
- f(Z) = Y = Z.
- So Z is a central normal subgroup that is intrinsic in all three groups and fixed by f.

Single-isomorphism descent through Z (accepted in the L2 review) then gives a smaller counterexample, contradicting minimality. This needs one paragraph in the final write-up.

The rows **e=2, E(G_v) ≠ E(N)** and **e=2, f(w) ∈ D** are valid as written. The second does not use T1∩Z = 1: y ∈ D forces Y0 = ℓ, which has rank one, so ℓ = ⟨z⟩; then z ∈ f(Z) gives z ∈ Z, a contradiction.

### §4 Theorem B (b0 = 2): correct
**Preliminaries.**
- q0 = 4, |T| = 4|R| and p ≤ 4. At j = 2, T is elementary.
- a0 = [x, d] ∈ R, and d² ∈ F by the CD weight test.
- [K, d] ⊄ U by Lemma E.
- x² = a0, K⁴ = ⟨a0⟩, and [k, d] ∈ U iff k² ∈ U. This excludes j = 2.
- Fourth-power descent gives C⁴ = ⟨f(a0)⟩ ≠ ⟨a0⟩.

**IIb-1 (p = 2).**
- t² ∈ AC, A = (A∩F)⟨w⟩, and the line bound gives [K, t²] = 1.
- Let k = f⁻¹(x). Then k ∉ T and [k, M] = ⟨k²⟩ = ⟨z_ν(k)⟩, so [k, t] ∈ R.
- Hence k ∈ Z₂(P) \ N, which contradicts c3 H8.3.

**IIb-2 (p = 4).**
- The norm and interchange formulas land in ⟨z⟩.
- The D-actions are trivial by the CD test, so [K, N'] = 1.
- The triple-map matrices are B_v = [[κ, ρ], [ρ, ρ]], and (κ, ρ) is injective by H8.3. This gives ranks 1, 2, 1.
- a0 ∉ γ3(N) by γ3 descent.
- The invariant Σ_g |[G_v', g]| distinguishes the groups: the rank-2 line is strictly larger.

### §5 IIa: correct
**q0 = 4.** The central plane ⟨wF, dF⟩ in D/F comes from f(w) = dc. Then [K, M] ≤ U, which contradicts Lemma E.

**b0 = 4, q0 = 8.**
- Q is abelian. C4×C2 is excluded by the square/non-square cases.
- In C2³, both operators map T into U. So [K, M, M] = [T, D] has order 2, and it equals [C, N, N] and the G_v value.
- The rule [K_X, X, X] therefore descends.

The side condition "B(D/F) has rank < 2" is vacuous, because the central plane always exists. This is harmless.

### §6 Theorem C (q0 = 4, p ≥ 2, b0 ≥ 4): correct
- Z(G_v) = C_C(N) = Z(P).
- C_C(F) = I, via the suboptimal pair (JF, C_C(F)W).
- Centre descent gives Z(M) = U, Z(N) = W and Z(P) = R.
- FA = D is excluded, so p = 2 and j = 4.
- If f⁻¹(e)H ≠ wH, then C_K(f⁻¹(e)) ≤ E(M) projects onto M/D, which contradicts Lemma E.
- Otherwise use the rule L*_X = C_{K_X}(C_X([K_X, X])). It gives T, IW and I, and [L*_X, X] = [I, D] ≠ 1 is common to all three groups, so descent applies.

## 3. Citation check
The draft cites c2 H2.5, c3 H8.3, c4/test2 Cor 4, r2 Lemma 10, r4 (through L3), and Lemma A. All are proved in CONTEXT.md.

It uses nothing from the do-not-cite lists: no H8.4, CJ1, C8, H4.3, H1.4, and no r12 lemmas. Single-isomorphism descent is valid mathematics (accepted in the L2 review). Formalizing it still needs the skeleton's `descent` Rule form, which is a Lean note and not a maths gap.

## 4. Cell table after L5

| Cell | Status |
|---|---|
| II.any-full | CLOSED (Lemma E) |
| IIb-1, IIb-2 (b0 = 2 entire) | CLOSED (Thm B) |
| IIa, q0 = 4 | CLOSED |
| IIa, b0 = 4 | CLOSED |
| IIb-3, q0 = 4 | CLOSED (Thm C) |
| I, [E(M):E(M)∩D] = 4 | CLOSED (Lemma E) |
| I, e=2, E(G_v) ≠ E(N) | CLOSED |
| I, e=2, f(w) ∈ D | CLOSED |
| I, e=2, T1∩Z ≠ 1 | CLOSED **after the Y = Z repair in §2** |
| I.low (λ = 2, 4): e=2, z ∉ Z, E(G_v)=E(N), T1∩Z=1, f(w) ∉ D, dim R ≥ 4 | OPEN |
| I.in: e ≥ 3, z ∈ Z, not allz | OPEN |
| I.out: e ≥ 3, z ∉ Z | OPEN |
| IIa.large: p = 1, b0 ≥ 8, 8 ≤ q0 ≤ 2b0 | OPEN |
| IIb-3: p ≥ 2, b0 ≥ 4, 8 ≤ q0 ≤ 2b0 | OPEN |

Leaf O7 remains OPEN.
