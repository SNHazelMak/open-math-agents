# Review: L5 `leaf_O4_strictMixed` draft (adversarial verifier)

**Verdict: ACCEPT as a split.** Every claimed sub-cell closure inside `fullEight` is
fully proved. The uniform restrictions for `fullLarge` and `partial` are correct as
restrictions. The leaf itself stays OPEN: the draft says "Partial" and lists its
residuals honestly.

## 1. Mechanical screen

I reran both GAP scripts. Both runs exited with code 0 and contained no `Error`
lines. The outputs are in `review_strictMixed_check_rerun.out` and
`review_strictMixed_local_rerun.out`.

- **`leaf_O4_strictMixed_check.g`.** Every count matched the saved output.
  - Through order 128, the counts [planes, scalar, active4, activeK, central, rank1, movedPhi] are [5044, 16, 0, 50, 6176, 144, 20].
  - Full doubling gives [split, field] = [3, 1].
  - The transvection control gives [before, after] = [1, 1].
- **`leaf_O4_strictMixed_local.g`.** Every count matched the saved output.
  - The D32×C2 fourth-term extras are [1, 2, 2].
  - The other counts are 32 columns, 7, 16, 1092, 263, 48 and 4.
  - The kernel index is [1344, 20, 0], the D16×D16 control gives 4, and the deep control gives 50.
- **Pencil classification.** I ran an independent Python enumeration over F2. It finds exactly 4 planes of 2×2 matrices in which no element L has L+L² of rank one and no pair has a rank-one anticommutator.
  - Three of the planes are split, i.e. {0, e, 1+e} for a rank-one idempotent e.
  - One plane is F4.
  - This agrees with item 4 and with the GAP count [3, 1].
- **Spot checks of the explicit formulas.**
  - Split pencil, in F2: A+A² = b1c1·1 + (1+a1+d1)·O.
  - Field pencil: A*+A*² = (c+c²+d*³)v + (1+c+c²)d*v².
  - Both coefficients of the field formula are binary.
  - The (1,1) table and the (2,1) displays all check out.

These are controls, not witness searches. The verdict rests on the proof audit below.

## 2. Scope and citations

The draft uses the following facts:

- **F13**, descent: CLOSED-ELEMENTARY.
- **F5**, class ≥ 3: only the unconditional part, CLOSED-VERIFIED. The conditional class-3 power descent is not used.
- **c4 H2.1**, ambient CD equality and the zero-or-full projection property: accepted in CONTEXT, line 223, via L4b review §2.
- **Standing facts S1–S7 and R1–R3** from the L4b mixed review.
- **Z(G_v) = R on every line.**
- **C_P(N) = W** (accepted r6). This appears only as an alternative justification.

Nothing on a do-not-cite list is used. In particular:
- The L4b "extra square assertion" is explicitly avoided.
- H8.4, C8, CJ1, the r12 steps and the conditional class-3 descent are not used.
- Lift-independence of raw squares is not used.

The draft also relies on N/D being cyclic of order four. This is the mixed case, so t² ∉ D. It is essential for every "element of Φ(J)−D acts injectively" step, and it holds.

## 3. Step-by-step verification

### 3.1 §§1–4: tools and uniform tests

These steps are all correct:

- Setup: C_B(L) = IU, the fixed-index bound, and the supplement test.
- (0), the centralizer cut.
- (1), the scalar-action test, including Q(P) = Q(N)V₂.
- (2), the power test. Its exceptional set is an intersection of kernels.
- The fourth-term test.

**§3 (transvection excluded).** I checked both cases, using the weak lift and the
ambient CD argument.

**§4.** I checked (5) and the stronger binary cut:
- A₀ ≤ H;
- (S′);
- N′ ≤ A₀W, αT ≤ R and a = k;
- 2b₀ ∈ U−R and 2q = z ∉ K(N).

### 3.2 §5: class three, depth restrictions, (7) and (8)

- **The claim [Σ,P] ≤ R.** The D_xD_g discrepancy vanishes by the fixed-index bound. A nonzero D_x then gives a common kernel S₁ of index two, and the fourth-term test contradicts this.
- **Class exactly three**, by F5.
- **Depth restrictions.** Φ(P) is abelian and K(P), Q(P) ≤ R.
- **(7) and (8)** are correct.
- **Items 1–2.** j₂ = 0 forces ρ = 0. r ≠ 0. At (2,1), |Y∩K(N)| = 2.
- **(1,1) with dρ ≠ 0: CLOSED.**
  - s₀ = z holds via the injective operators of t² and t²[h,t].
  - T₀/U injects into P/Φ(N)U.
  - The orders of Φ(G)R are unequal across the lines.
- **(1,2): CLOSED.**
  - x = t²[g,t]^{A₁} ∈ Φ(J)−D acts by a nonzero scalar. Its character cannot vanish on T, by the ambient CD argument.
  - Next, [B,Φ(J)] ≤ Q(N), and J′ acts trivially.
  - Finally, the order count of Φ(G)R is 2 versus 4 on the lines (0,1) and (1,0).
- **Item 4, the pencil classification.** Exactly split or field, as confirmed by enumeration.

### 3.3 Additional exclusions

**Injectivity at a = k = 8.**
- Φ(J) ≤ XC, since T₀ centralizes Φ(P) by §5.
- Elements of Φ(J)−D lie outside M, so they act nontrivially, with central (additive) differences vanishing on T = T₀.
- By the ambient CD argument their action on B/T is injective.
- Elements of XC₀ act by 0 or by Z_b = [·,w].

**Field pencil, a = 8: CLOSED.**
- Modulo z, g², [g,t] and t² act by 1, d*v² and the binary combination above.
- Some product t²(g²)^ε[g,t]^δ ∈ Φ(J)−D therefore acts into ⟨z⟩, a contradiction.

**Field pencil, a > 8, with z ∈ Y: CLOSED.** (This is a sub-claim of the stated residual "field with a > 8 and z ∉ Y".)
- ν(T) ≠ 0 would put Y in Q(N) and hence V₂ in Q(N), giving descent.
- By (0), t² moves T through α² into ⟨z⟩, so z ∈ [Φ(J),N]. Also Y ≰ Q(N).
- g² acts exactly by dρ and centralizes T. So it acts as w, and Y = [B,W].
- J′ acts through [g,t] alone: [h,t] acts into ⟨z⟩ and hence trivially, and [g,h] = 0 by commutativity.
- Φ(J) acts modulo z through span{dρ, dF*ρ}, since t² has binary coefficients.
- If [g,t] moves T, then z ∈ [J′,N] and F* is invertible. The rule [H_G′,G] then has orders differing across lines, because Y∩[J′,N] = ⟨z⟩.
- Otherwise [g,t] acts as 0 or as w, i.e. as dρ. The same contradiction then holds for [Φ(H_G),G], because Y∩[Φ(J),N] = ⟨z⟩.
- I checked each step.

**Split pencil.**
- **Formula (S).** I re-derived the exact index formula from:
  - Φ(M) = A₀(T₀∩Φ(M));
  - |T₀∩Φ(M)| = 4|U∩Φ(M)|, since doubles cover E;
  - |U∩Φ(M)| = |W∩Φ(N)|;
  - [Φ(N):D*] = 2, since t² ∈ Φ(N)−D;
  - A₀∩W = A₀∩R.
  
  Both branches of its consequence (A₀ meets U−R, or not) give T₀∩Φ(N)U = U, using T₀ ≤ H and W∩H = R.
- **ρ(T) = 0.** Suppose ρ(T) is an axis ⟨p⟩.
  - Then y = d(p) ∈ K(N)∩Q(N).
  - An exterior element of ker ρ gives z ∈ Y−K(N).
  - z ∉ Q(N), else V₂ ≤ Y ≤ Q(N).
  - ν|_T = ερ|_T, so t² acts on T into ⟨z⟩ ∩ Q(N) = 0. This contradicts (0).
- **ν(T) = 0.** Suppose not.
  - Then z ∈ Y, p = d⁻¹(z) is an axis, and αp ∈ ⟨z⟩.
  - The projector g gives a [g,t] acting into ⟨z⟩, hence trivially.
  - So D_g b ∈ A₀∩(U−R), and (S) excludes the lift of p in [T,t] ≤ D*.
- **Off-diagonal assertion (a > 8).**
  - α²T ≠ 0, so U ≤ Φ(N)R and T₀/U injects.
  - Φ(G)R has constant order |Φ(N)U|·|span| over the three lines (B/T ≅ E via ρ).
  - On the sum of the axes the span is E, so on each axis ν must leave the axis. Hence b₁ = c₁ = 1.
- **a = 8: CLOSED when b₁c₁ = 0.** Then t² or t²[g,t] acts into ⟨z⟩, a contradiction.
- **Conclusion.** Together with the off-diagonal assertion, split with b₁c₁ = 0 is closed at every index. The residual is exactly b₁ = c₁ = 1.

**(1,1) with dρ = 0, a = k = 8: CLOSED.**
- The table modulo z (g², [g,h], [h,t], [g,t], t² ↦ le₀, ls₀, χs₀, lτ+χe₀, χτ) is correct.
- Elements of XC₀ give 0 or Z_b, and l, χ are independent. This forces s₀ = z, e₀ ∈ ⟨z⟩ and τ ∉ ⟨z⟩.
- After normalizing, m = n = l, and J′ acts through Z_b.
- On (1,0), α(αb − n*·2b) = z puts U in Φ(G)R, and the span there is E. On (0,1) only ν contributes.
- Equal orders force a lift of p into Φ(N)U. Lifts off ⟨p⟩ are excluded, because their squares equal z ∉ K(N) and t² centralizes U. This gives z ∈ Q(N).
- K(G) = K(N)⟨z⟩ on all lines. The rule [H_G′,G]K(G) then forces τ ∈ Q(N)K(N).
- [T₀,P] ≤ ⟨z,τ⟩, so Q⁺(P) = Q⁺(N) ≠ 1, which is F13 descent.

**(2,1).**
- **Basic facts.**
  - (9) holds, since rank-one operators from M vanish by the fixed-index bound.
  - l(T) = 0 by the supplement test.
  - ν = v on ker l − T, so ν(T) = 0.
  - K(G) = K(N)Y.
- **z ∉ Q⁺(N).** Correct.
  - Indeed [T₀,P] ≤ Y always holds here, because [2B,P] = 2[B,P] ≤ 2T₀ = Y and [U,P] = ⟨z⟩ ≤ Y.
  - So Y ≤ Q⁺(N) would give Q⁺(P) = Q⁺(N) directly. The draft's line/plane case split is valid but unnecessary.
- **a = k = 8.** Φ(J) acts trivially on T: the values lie in ⟨z⟩ ∩ Q(N) = 0. Since t² centralizes T, (0) forces a = k.
- **p ≠ v with the p_i spanning a line: EXCLUDED.**
  - The expansion of [i,t] and t² on the direction χ = 0 vanishes modulo z, using A₁² = A₁. So [h,t] is trivial for p_h = 0, and λ_h(q) = z.
  - D_h b ∈ U−R when χ = 1.
  - No q+cp lies in Φ(N)U, since z ∉ Q(N).
  - So |Φ(G)R| on (1,1) is strictly larger than on (1,0). This holds in both sub-cases, p ∈ Φ(N)U or not.
- **p = v with the p_i spanning E: EXCLUDED.**
  - From (9): λ_g = d and λ_h(p) = λ_h(q) = y.
  - The displayed differences of t² and [h,t] are correct.
  - If A₁ = 0, t² acts into ⟨z⟩.
  - If A₁ = 1, the difference of t²[h,t] is ≡ 0 modulo z.
  - Either way a non-identity element of Φ(J)−D acts into ⟨z⟩, a contradiction.

### 3.4 §6: exhaustiveness of the residuals

The cells and their status:

| Cell | Status |
|---|---|
| (0,1), (0,2) | Excluded by item 1 |
| (1,0), (2,0) | Excluded by item 2 |
| (1,1) | dρ ≠ 0 closed; dρ = 0 closed at a = 8; open at a > 8 |
| (1,2) | Closed |
| (2,1) | a > 8 impossible; at a = 8, two of the four (v-position × span) configurations closed |
| (2,2) | Split or field; split closed unless b₁ = c₁ = 1; field closed at a = 8 and at a > 8 with z ∈ Y |

The transvection and class ≥ 4 are excluded beforehand. The residual list and the table are therefore exhaustive and consistent.

The `fullLarge` and `partial` restrictions are stated only as restrictions. The transfer remarks to strict-even are suitably hedged. They are not closures and are not credited here.

## 4. Minor presentation issues (no effect on the verdict)

1. **Conjugation factors.** Commutator-operator formulas omit conjugation factors and signs. Every place they are used has outputs that are central involutions (in Y + ⟨z⟩ ≤ R), or only nonvanishing outside ⟨z⟩ is needed. So this is harmless. A Lean formalization should state the "central difference" lemma once.
2. **Inverted conclusion in (2,1), p ≠ v line case.** "commuting with h gives z ∉ Q(N)" should read "would give z ∈ Q(N), contradicting z ∉ Q⁺(N)".
3. **Understated claim in (2,1), p = v plane case.** "rank at most one" understates the result: for A₁ = 1 the difference is ≡ 0 modulo z.
4. **Unnecessary case split.** As noted in §3.3, the proof of z ∉ Q⁺(N) can bypass the case split, since [T₀,P] ≤ Y.

## 5. Closed and residual sub-branches

**Closed (fullEight):**
- the transvection (moving odd action);
- class ≥ 4;
- (j₂,r) ∈ {(0,1), (0,2), (1,0), (2,0)};
- (1,1) with dρ ≠ 0;
- (1,1) with dρ = 0 at a = 8;
- (1,2);
- (2,1) with a > 8;
- (2,1) at a = 8 with p ≠ v and the p_i spanning a line;
- (2,1) at a = 8 with p = v and the p_i spanning E;
- (2,2) field at a = 8;
- (2,2) field at a > 8 with z ∈ Y;
- (2,2) split with b₁c₁ = 0 (all a).

**Open:**
- fullEight (0,0): exponent four, K(P) = 1, 2B ≤ R;
- fullEight (1,1) with dρ = 0 and a > 8;
- fullEight (2,1) at a = 8 with p = v and the p_i spanning ⟨p⟩ (A₁ = 1);
- fullEight (2,1) at a = 8 with p ≠ v and the p_i spanning E;
- fullEight (2,2) split with b₁ = c₁ = 1;
- fullEight (2,2) field with a > 8 and z ∉ Y (Y = [B,W]);
- fullLarge;
- partial.

All of these are subject to the restrictions in §§3–5 of the draft.
