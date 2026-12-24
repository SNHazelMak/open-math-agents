# Review of `L7/leaf_O4_strictMixed_draft.md` (adversarial verifier)

**Verdict: MINOR.** The draft does not claim to close the whole leaf, and it doesn't.

- Every sub-branch closure it claims is correct. In one place (§10) a step is asserted without justification. I give a complete repair below (R1); the step is true.
- One restriction in the tail of §11 is stated for the partial row only, so it is not a closure. As written, its arithmetic does not give the contradiction it claims (R2). Nothing closed depends on it.
- No do-not-cite item is used.

The leaf remains open. The residuals are exactly the ones in §17 of the draft, except that the partial-row binary restrictions are trimmed as described in R2.

## 1. Mechanical screen

**GAP script.** I reran `leaf_O4_strictMixed_check.g` (GAP 4.16.1, exit 0, about 39 s). The output is in `review_strictMixed_check_rerun.out`. Every count matches the draft's "Mechanical controls" paragraph:

| Check | Count |
|---|---|
| Split controls | 8/8 small-index and 8/8 large-index pass |
| Field scalar counts | [0,0,1] |
| Rank counts for (11) | [0,84,84,336] |
| SmallGroups: change-of-lift markings | 552, of which 52 nonzero |
| SmallGroups: kernel recoveries | 152 |
| SmallGroups: fourth-power evaluations | 20,672 |
| SmallGroups: cyclic quotient markings | 62, of which 8 have only even fourth torsion |
| Rank-set comparison | 17,656 elements; 1,228 rank-one; 44 involutions; 141 recoveries |
| Elementary rows (§§10–12) | 48 |
| Binary rank-one restrictions (17) | 4 |
| Normal forms for (18) | [8,16,0] |
| Tensor-rank checks (§16) | 256 |

**Independent brute force (Python, my own).**

- **§12, (18) ⇒ (19).** I enumerated every nonscalar L₀ over F₂², with:
  - M = L₀ + δ and L₀M = b_* (all choices of δ, b_*);
  - all A, k₁, j, z, s, r with AM + L₀A + k₁M + j = z⊗s;
  - Δ and Δ+1 injective.

  There are 144 solutions. In every one:
  - z is a nonzero eigenvector of L₀;
  - tr A + k₁ = 1 and s ≠ 0;
  - det(v,Mv) = s(v)det(v,z);
  - det(v,Δv) = 1 for all v ≠ 0;
  - some J′ bit is nonzero;
  - there is both an eigen-direction and a non-eigen-direction.

  The irreducible minimal polynomial (δ,b_*) = (1,1) never occurs. Failures: 0.
- **§10, local calculation.** I enumerated all y, P₁ ∈ Y and all bits n_j, m_j, r_j, s_g, s_h. The constraints were the h-discrepancy relations, a g-discrepancy that is zero or injective, and Δ and Δ + (g-discrepancy) both injective. There are 16 configurations. All of them satisfy y = z, P₁ ∉ ⟨z⟩, nonzero g-discrepancy, Zb₀ = z and n₀ = 1. Failures: 0.

## 2. Citation audit

These citations are used legitimately:

- **L4b review §2:** standing facts. These include J = H_G and R = Z(G) on lines, [U:R] = [W:R] = 2, W∩H = R, injectivity of b ↦ [b,w] on B/T, and no supplement E_B.
- **CASETREE F4:** exterior involutions in a minimum witness (CLOSED-VERIFIED).
- **CASETREE F13:** descent.
- **L5 (accepted by the L5 review):**
  - the centralizer cut (0);
  - tests (1), (2) and the fourth-term test;
  - the stronger binary cut of §4;
  - the depth restrictions of §5, which hold whenever [Σ,P] ≤ R, so in the binary case too;
  - (7) and (8);
  - (S);
  - the field display and the rank-one table;
  - the injectivity facts of L5 review §3.3 at a = k = 8;
  - [C:C₁] = 4a/k.
- **c4 H2.1** (ambient/strict CD), via CONTEXT.

I checked the do-not-cite list: H8.4, C8, CJ1, r12 Lemma 6/Remark 9.1/Lemmas 18, 27, the r13 O-lemmas, raw-square lift-independence, class-3 power descent, the L4b square assertion, H4.3 and H1.4. None is used.

In §4 the map n ↦ [b,n]² mod S is shown to be independent of the lift via [m,n]² ∈ K(N) ≤ S. That is a separate fact, not the banned raw-square lift-independence.

## 3. Step-by-step verification

### §§1–2 (setup, split data)
Correct. Φ(N) acts through Φ(J) because F ≤ C_N(B).

### §3 (split, a = 8)
Correct.

- Ω₁(B) = U, and W = Ω₁(C) and N = C_G(W) are intrinsic, using J = H_G and C = Z(J).
- The dimension tests (3), case (4), and the corrected L6 cut s₁ = s₂ = 1, τ(1,1) = 1 are all correct.

### §4 (a = 8, last eight tuples)
Correct.

- The list (5) is correct.
- The map Φ(G)R → Hom(N,R/S) is well defined.
- The characters g*, h*, t* are correct.
- ker t* is intrinsic in both cases.
- The image dimensions differ.

### §5 (split, a > 8)
Correct.

- (7) holds, and the four λ-tests are intrinsic and bilinear.
- On the p axis no λ with λ(Y) ≠ 0 passes; on the q axis one does.

### §6 (both (2,1) cells)
Correct. For p = v, the rank of Z̄ is not constant. For p ≠ v, Δ̄ is a nonzero scalar.

### §7
Correct.

- The dimensions are right.
- h ≤ m−1.
- φ and ψ are well defined because [C,F] ≤ C₁.
- (9) and (10) hold, and m ≠ h+1.
- Table (11) gives a ≥ 32.

### §8
Correct.

- (12) holds.
- The odd element of order four exists (via F4, with depth conditions).
- (13): the index formula retains the W factor, the bound after adjoining u₀ is ≤ 2, [K(N):K(D)] = 2, and Y∩K(D) is a line.
- Field with d_* ≠ 0: the fixed vector admits no λ with λ(Y) ≠ 0, while F_*(v₀) admits one. So that case is closed.

### §9
Correct as restrictions: b₀+u₀ ≤ 1 (trivial, since [W:R] = 2), (15), V = U/R, [T,D] ≤ U, d₀ = 2, r₀ = b₀ = 1, and the Aut(J)-character constraint.

### §10 (zero doubling, M/H elementary): correct after repair R1

- The pencil structure is correct: λ_gμ_h = λ_hμ_g; μ_g = lp and μ_h = lq with distinct lines p, q; λ_g(q) = λ_h(p) = y; and l kills T (no supplement).
- (S) applies. The draft's derivation of (S) uses "doubles cover E", which fails here. The needed equality |T₀∩Φ(M)| = 4|U∩Φ(M)| still holds because U[B,M] = T₀ (commutators replace doubles), and Φ(M) ≤ A₀T₀.
- The case "D_* meets U−R" gives unequal |Φ(G)R|: two directions of E on l = 1 against one on l = 0.

**Gap R1 (minor).** The draft asserts "D_*∩(U−R) = ∅, and D_gT, D_hT ≤ R" without justification. When a > 8, T ≠ T₀, so first differences on T could have E-components. Repair:

1. Write the E-component of D_i x (x ∈ T) as e_i(x).
2. Since g² fixes T and 2T₀ = 0, λ_g(e_g(x)) = 0, so e_g(x) ∈ ⟨p⟩. Likewise e_h(x) ∈ ⟨q⟩.
3. Since [g,h] fixes T and L fixes U, λ_g e_h + λ_h e_g = 0 on T. Hence e_g = c·p and e_h = c·q for one character c on T.
4. Suppose c ≠ 0. Then D_*∩T₀, which contains [T,L], covers E modulo U.
5. Now (A₀W)∩T₀ = (A₀∩T₀)R, because W∩H = R. So (S) caps the image of D_*∩T₀ modulo (A₀∩T₀)R at index 2/[A₀∩T₀ : A₀∩R].
6. That image cannot cover a plane in E in either case, [A₀∩T₀ : A₀∩R] = 1 or 2. This is a contradiction.
7. Hence [T,L] ≤ U, and with D_*∩(U−R) = ∅, [T,L] ≤ R.

After R1 the rest of §10 checks out:

- The case ν(T) ≠ 0 is impossible: D_* ≤ A₀W⟨v⟩ centralizes T, and ker λ_g ≠ ker λ_h.
- So αT ≤ R and t² fixes T, which with (0) gives a = k = 8.
- The local calculation is verified by hand and by the brute force above.
- P₁ ∉ Q(N), by descent.
- The final functional count is correct:
  - on the active lines, λ(z) = 1 gives an invertible g,h block, and λ(P₁) = 1 meets [g,t,b₁′];
  - on the weak line, λ killing Q(N) but not P₁ passes. Here m_{b₀} has only the t,t entry, X and C₀ contribute zero rows, and m_x is additive because [T₀,P,P] = 1.
- J and R are intrinsic (L4b), so the count is an invariant.

### §11 (uniform binary exclusion)
The closure is correct.

- From L5 §4: a = k, T = T₀, D_* ≤ A₀W, and A₀∩(U+⟨p⟩) = A₀∩R.
- The depth restrictions hold because [Σ,P] ≤ [T,P] ≤ R. So §8 gives Φ(N) = D_*⟨n²⟩, hence K(N) = K(D) = K(M) and y ∈ K(D).
- K(G) = K(D)⟨2αb⟩ on each line. This uses only N = D⟨t⟩ and U = R⟨u₀⟩ elementary, not the full-row properties.
- z and z_* are independent modulo K(D).
- u₀, p, q, r_* are independent modulo Φ(N)R.
- D_ib = c(i)2b mod R.
- (17) holds.
- D₁ = ker c ∩ ker e₁ fixes Σ, with |Σ| = 16|R|.
- F ≤ D₁, and the strict CD bound gives (16).
- So the binary case is closed in every full row (I = R, a = e), in particular `fullLarge`.

**R2 (restriction only, not a closure).** The tail of §11 makes several claims for the partial row:

- c|_L ≠ 0. **Correct**: [I,t] = 1 since I ≤ Z(J).
- c and e₁ independent on L give Σ∩IU = U. **Correct**.
- The CD contradiction "H(D₁∩L) has relative order a/4 and fixes IΣ of order 8|I|". **Not established.** Here [K:H] = a/4 for K = H(D₁∩L), and |B| = 4a|I|. So strict CD only gives |C_B(K)| < |B|/[K:H] = (4/a)|B| = 16|I|. A fixed subgroup of order 8|I| is no contradiction. One needs |IΣ| = 16|I|, which holds iff I∩U = R, or a different relative order. This is not shown.
- The consequences that follow are therefore not certified: e₁|_L = c|_L, the bits ε, δ, and the final normalization.

None of this affects any closure. In the residual description I keep only the certified partial-binary restrictions: (16), (17), K(M) = K(N) = K(D), z and z_* independent modulo K(D), and c|_L ≠ 0.

### §12 (zero doubling, a = k = 8, M/H not elementary)
Correct.

- g² ∈ XC₀ = XW acts as Z, so λ_gμ_g = Z.
- The lifts are well defined since [T,P] ≤ R.
- (18) and (19) are re-derived term by term and confirmed by brute force.
- Δ = A + det A + z⊗r, and det(v,Δv) = 1.
- [J′,b] = ⟨Zb⟩.
- The determinant of the first differences is s(v), which forces a nonzero class in (Φ(N)R∩T₀)/R. Then Y₀∩Q(N) is an eigenline.
- The functional count works: on a non-eigen line the symmetric 3×3 matrix with diagonal (0,0,1) has determinant λ(L₀v) = 1, so it fails; the eigenline gains a functional. A non-eigen direction always exists.

### §13
Correct as a restriction.

- "V → E onto" is excluded: [T₀,L] and [D_*,B] lie in S, α² lands in S+⟨z⟩, there is an exterior lift with Q(G) = S, and descent applies.
- The three remaining V cells are exhaustive, given V ≠ 0, dim V ≤ 2 and U/R one-dimensional.

### §14 (field pencil, all d_*)
Correct.

- D_*R∩T₀ = U.
- Squaring onto K(N)/K(D) uses one dimension (13), so b₀+u₀ = 1 and W ≤ D_*R.
- 𝒵_G = W:
  - 𝒵_G is intrinsic via J = H_G, C = Z(J) and R = Z(G).
  - y = nx with x ∈ U by the field multipliers and descent.
  - f⁻¹(R) ≤ U.
  - The exterior case fails because μ spans E.
  - The case T−T₀ fails: [b,t²] = 1 since Φ(P) is abelian and t² fixes U; t² = xc_* with [C:C₀] = 2; and strict CD needs |[b,C]| ≥ 4.
  - The case T₀−U fails because [b,L] = Y.
- So N = C_G(W) is intrinsic, while [W,G]K(N) has non-constant order because Y∩K(N) is a line.

### §15 ((1,1) row, d_ρ = 0, a > 8)
Correct.

- (20): Y_w = ⟨z, s₀ or e₀⟩. These lie outside K_* because z ∈ Q(N) gives K_* ≤ Q⁺(N).
- Involution analysis:
  - y = nx with both factors involutions, since 2T₀∩K(N) = 1;
  - involutions of D_*R lie in A₀R by (15);
  - y ∈ C₀ ⇒ y ∈ C₁W, by (0) with a > k;
  - y ∉ C₀ ⇒ [T,y] = ⟨z⟩ ⊆ K_*, so y does not count.
- Elements acting trivially count equally on every line. Z-acting elements fail on the weak line, while w counts on the active lines. So the counts differ.

### §16
Correct as a restriction: (21) holds, the rank is one, and the g/h normalization works. No closure is claimed.

### §17
The case tree matches the verified content, with the partial-row tail trimmed per R2.

## 4. Closed sub-branches (verified; R1 repair supplied)

- `fullEight` split, a = 8 (both axis and outside) — §§3–4
- `fullEight` split, a > 8 — §5
- `fullEight` (2,1), both cells — §6
- `fullEight` field pencil, all Frobenius parts and all indices — §§8, 14
- `fullEight` (1,1) with d_ρ = 0, a > 8 (both §9 alternatives) — §15
- `fullEight` (0,0) with M/H elementary — §10 (needs R1)
- `fullEight` (0,0), a = 8, M/H not elementary — §12
- `fullLarge` binary case [U[B,M]:U] = 2 — §11 (16)

## 5. Open residuals

1. `fullEight` (0,0), a > 8, M/H not elementary, V = U/R (a ≥ 32 if J′ moves T).
2. `fullEight` (0,0), a > 8, M/H not elementary, V an oblique line (§16 restrictions).
3. `fullEight` (0,0), a > 8, M/H not elementary, V a plane containing U/R that projects to a line in E.
4. `fullLarge` with [U[B,M]:U] ≥ 4 (L5 tests).
5. `partial` (4 ≤ a < e): either [U[B,M]:U] ≥ 4, or the binary case with the certified restrictions (16), (17), K(M) = K(N) = K(D), z and z_* independent modulo K(D), and c|_L ≠ 0. The draft's further claims (e₁|_L = c|_L, ε = 1, δ = 0) are unproved (R2).

## 6. Required corrections

- Insert the R1 argument into §10.
- Fix or remove the CD arithmetic in the §11 tail (R2).
- In §10, note that (S) is used with commutators covering E in place of doubles.
