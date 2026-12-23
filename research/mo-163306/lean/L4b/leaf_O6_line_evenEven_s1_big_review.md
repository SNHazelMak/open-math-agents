# Review of `L4b/leaf_O6_line_evenEven_s1_big_draft.md` (adversarial verifier, round L4b)

**Verdict: accept** for the three sub-branch closures and the reductions the draft claims.
The draft says plainly that it is a partial result. **The leaf `leaf_O6_line_evenEven_s1_big`
stays OPEN** and its `sorry` stays. No Lean change follows from this review.

## 1. Mechanical screen

- **The draft's script.** I ran `leaf_O6_line_evenEven_s1_big_check.g` from `research\mo-163306`
  (GAP 4.16.1, under a minute). The output is saved in `leaf_O6_line_evenEven_s1_big_review_check.out`,
  and every assertion passed.
  - **Seed, `cand_10`.** [D:A]=2 and the parities are [F,T,T], so it is not in this leaf. It only
    checks the CD computation.
  - **Plane bookkeeping.** For Y of order 4 to 128 with a unique central involution, this checks a
    triviality about Y×C2.
  - **Linear-algebra toys.** These cover square-zero commuting pairs, a mixed rank-one model for
    Lemma 5 (16 adjusted supplements) and the pair-pattern/radical table for Lemma 7, which gives
    radicals of size 8, 2, 2, 1 and 2 as claimed.
  - None of this is evidence about a witness, but no claim is contradicted.
- **My own screen.** I wrote `leaf_O6_line_evenEven_s1_big_review_screen.g`; its output is in
  `..._review_screen.out`, and both runs passed. It rebuilds the L3 both-even controls `s1`
  (order 32768, s=1) and `s2` (order 16384). On each it checks the setup facts the draft takes from
  L3, as they are stated in §1 of the draft:
  - [E,P] ≤ I;
  - T_M, T_N ≤ I, [I,M] = F ≤ T_N, T_N ≤ ∩K_{G_i}, each h_i centralizes T_N, and
    [T_N,G_i] = [T_N,N];
  - C_E(D) = UW and C_C(D) = U (s1 only);
  - [t,P] ≤ A and e ∈ H−A;
  - a = [k,e] is the same for every k ∈ C−I, is nontrivial, and lies in R ∩ T_N;
  - (2), first part, holds for every k ∈ C−I;
  - u ∈ U−R realizes the parity character on N: [u,x] = 1 ⇔ x² ∈ M.

  In both controls every h_iA contains involutions, so the conditional half of (2) was not
  exercised. The controls have [D:A]=2 and are not witnesses. (Witnesses are excluded through order
  4096 and conditionally through 8192, so no direct test of this leaf exists.)

## 2. Sources and the do-not-cite lists

The draft relies on the following:
- `L3/leaf_O6_draft.md` §§1, 2, 5 and 6. These are accepted in `L3/leaf_O6_review.md`, including the
  choice of t, (2) as a statement about Q_i, and the localization of largest elementary subgroups.
- c4 H2.1, the CD calculus, and H2.7 alternative 1. Both are accepted in CONTEXT.
- The descent rule, r2 Lemma 10.

It uses nothing from any do-not-cite list:
- r12 Lemmas 6, 18, 27 and 31, and Remark 9.1;
- c3 H8.4 and C8;
- CJ1;
- H4.3 and H1.4;
- the conditional class-3 power descent;
- lift-independence of b_v;
- "complementary planes ⇒ cyclic kernels".

## 3. Step-by-step check

### §1, setup. Correct.
- C_E(D) = UW needs S = UW, which holds because [S:U]=2 and UW ≤ S. Then C_C(D) = U because
  w ∉ C (B ≠ C).
- [E,P] ≤ I because P fixes the two lines B/I and C/I of E/I ≅ C2², hence fixes the third. This
  gives T_M, T_N ≤ I and c_i, g(d) ∈ I.
- J = ⟨h_1H_M, h_2H_M⟩ is a central Klein four of V. Then yA is a central involution of Y, with
  y ∉ A because [I,y] = Z.
- (1) is the L3 §1 descent for T_X and for [T_X,X].
- a ∈ R ∩ T_N:
  - k^g ∈ kI and e^g ∈ eA;
  - I and E are centralized by eA and A respectively;
  - a = (t−1)²k.
- (2) is L3 §6. I re-derived the second half: the difference of h_ie on k is c_i + a, and the
  fixed index of h_ie is ≤ 2.

### §2. Correct.
- (3) is the transport of the parity character of u. It factors through V.
- [C,L] = f⁻¹(F) because [B,DH] = [I,D].
- L ≠ Y because otherwise v ∈ C_C(D) = U is central.

**Lemma 1 (both images odd ⇒ contradiction): correct.**
- v ∉ I, because the lines ⟨z_1⟩ and ⟨z_2⟩ are disjoint.
- An involution in h_iA would map to an odd element of N, which has order ≥ 4.
- Hence z_* = a by (2), and T_M = F + ⟨a⟩ ≤ T_N, contradicting (1).
- This holds for **every** isomorphism f.

**Lemma 2 (|Ω₁Z(Y)| ≥ 4): correct**, given Lemma 1.
- Both images even: f̄(J) is a central Klein four inside DH/H ≅ Y.
- Mixed: χ(y) = 1, so Y = (Y∩L) × ⟨y⟩, with Y∩L ≠ 1 because |Y| ≥ 4.

### §3, mixed images. Correct.
- **Normalization c_j = a.** h_jA contains no involution, so c_j ∈ a+⟨z_j⟩; λ_j is nonzero on I,
  which lets k be adjusted.
- **Lemma 3.**
  - h_j centralizes T_M: its operator commutes with all of V's operators on C, and its image
    ⟨a,z_j⟩ is central. So f(h_j) centralizes T_N.
  - Then [T_N,N] = [F,N] = [F,D] ≤ [T_M,M], and (1) forces both to be trivial.
  - Products of differences now vanish, so V, V′ and Y are elementary.
  - The draft's wording here is muddled, but the argument is sound.
- **Lemma 4.**
  - v ∈ I and z_* = z_j.
  - z ∈ F would give f⁻¹(F) = F and hence T_M ≤ T_N. So z ∉ F.
  - Missing sentence: z_j ∉ F_*, by the same argument (F_* = F would give F ≤ f⁻¹(F)).
  - The commuting of t with M modulo A (from [t,P] ≤ A) gives [u_0,d] = [g(d),t] ∈ F ∩ ⟨z⟩ = 0.
    Hence T_M ≤ R (F is P-normal, so [F,t] ⊆ F ∩ ⟨z⟩ = 0), u_0 ∈ U−R, a = z, and T_N ≤ W∩I = R.
  - Index count: T_M ⊇ F+⟨a⟩ plus a vector of f⁻¹(F) outside T_N, so |T_M| ≥ 4|F|. Since
    T_N = F + f(⟨a,z_j⟩), |T_N| ≤ 4|F|. The two orders are equal, so both indices are 4.
- **Lemma 5 (rank-one replacement).**
  - f transports (C, L-action) to (B, DH/H-action), so the number of elements with image of order 2
    agrees on the two sides.
  - The I part on the M side and the I_0+⟨w⟩ part on the N side each contribute twice the I_0
    count.
  - On I_0, h_i and y act identically: h_0 is trivial on I and λ_j vanishes on I_0.
  - v has image ⟨z_j⟩ under Y, so C−I contains a rank-one element.
  - r ∉ T_N because [C,L] = F_* + ⟨r⟩ ⊄ T_N. The involution in h_iA then follows from (2).
- **Lemma 6 ([k,Y_0] ≠ 1): correct.**
  - Small gap: "otherwise its only exterior coset is h_ieA" skips the case where Q_i projects onto
    ⟨h_iA⟩ alone. L3 §6 (accepted) covers it: a lift in h_iA has fixed index 4 on E, which forces
    full projection.
  - I re-derived the following:
    - p = f⁻¹(k) ∈ A, because [p,w] would otherwise be z_0 ≠ z_j.
    - Members of 𝒟 lie in Y_0, because involutions map to even elements.
    - QE has order m for nonidentity cosets and for h_i, by strict CD suboptimality above A.
    - Case f(Q) ⊄ A: x′ = f(x)q′ ∈ D (since e² ∈ A), k commutes with x′, and
      (f(Q)∩A)⟨k⟩ has order m/4.
    - Case f(Q) ≤ A: p ∈ QE by maximality, so [k,f(x)] = χ(d)(r+a) + εa lies in F. This forces
      χ(d) = ε = 0, because a and r are independent modulo F (a = z ∉ F, and r ∉ T_N ⊇ F+⟨a⟩).
  - The injection (𝒟∖{A}) ∪ {h_i} → (copy of 𝒟)∖{H} is injective because D ∩ H_M = A and
    h_i ∉ DH_M. The source has one more element than the target, which is the contradiction.

### §4, Lemma 7 ([D:A]=4 ⇒ [T_M,M] = [T_N,N] = 1). Correct. This is a reduction, not a closure.
- Y = C2² by Lemma 2, so V ≅ V′ ≅ C2³.
- [T_N,N] = im(D_1T_1), because y's difference annihilates F and Z on both sides.
- On C:
  - X_{h_1}X_{h_2} = 0;
  - the pair products X_dX_{h_i} vanish on I and send k ↦ λ_i(g(d))z_i;
  - triple products vanish.
- The radicals correspond under f̄. If l > 0, the radical in V′ is ⟨y⟩.
- l = 2: the radical in V is 0. I checked this with the test vectors g(d) and c_1.
- l = 1: the radical in V is ⟨h_j⟩, so f̄(h_j) = y.
  - c_i ∉ a+⟨z_i⟩, so f̄(h_i) ∈ Y and L = J.
  - Replacing d by dy leaves the products unchanged.
  - dim im D_1 = 2, F = Z + im D_1, f⁻¹(F) = ⟨Z,c_i,c_j⟩, and c_j ∈ Z.
  - From (2), [C,h_j] = Z, so f(Z) = Z and [T_N,N] ⊂ Z.
  - By (1), [T_N,N] is a line different from ⟨z_i⟩. Then im D_1 = Z and dim F = 2 ≠ 3.

I found no mathematical error. The two missing sentences noted above can be filled from the draft's
own lemmas or from L3 §6.

## 4. Disposition

**Closed (verified; order-free; under the leaf hypotheses: minimum witness, Branch 1 1, b=2,
Independent, bothEven, s=1, [D:A] ≥ 4):**
1. **Both transported parities odd.** For any isomorphism f: M → N, χ_f(h_1) = χ_f(h_2) = 1 is
   impossible (Lemma 1).
2. **|Ω₁Z(D/H_D)| = 2**, which includes every cyclic Y (Lemma 2).
3. **Mixed transported parity with [k,Y_0] = 1** for some k ∈ C−I satisfying [k,h_j] = a and
   [k,L] = ⟨[k,h_i]⟩ (Lemma 6). Equivalently, every such Lemma-5 k has [k,Y_0] ≠ 1.

**Verified reductions (not closures):**
- Mixed branch: Lemmas 3–5 give V, V′, Y elementary, trivial second layers, a = z ∉ F,
  T_M, T_N ≤ R with index 4 over F, and an involution in h_iA.
- [D:A] = 4: Lemma 7 gives [T_M,M] = [T_N,N] = 1 for either parity pattern.

**Still open (residual sub-branches of O6.line.evenEven.s1.big)**, for a fixed f:
- **O6.line.evenEven.s1.big.imgEven:** χ_f(h_1) = χ_f(h_2) = 0 (so L = J ⊕ (L∩Y) in the
  elementary case) and |Ω₁Z(Y)| ≥ 4. If [D:A] = 4, the second commutator layers are trivial.
- **O6.line.evenEven.s1.big.imgMixed:** exactly one transported parity is odd, with the structure of
  Lemmas 3–5 and [k,Y_0] ≠ 1 (Lemma 6).

**Lean:** the leaf keeps its `sorry`. If it is split in the skeleton, the both-odd and |Ω₁Z(Y)| = 2
cases can be recorded as closed only after formalization. This review verifies them only on paper.
