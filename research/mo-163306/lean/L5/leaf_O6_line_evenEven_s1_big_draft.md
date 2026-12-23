# L5 — leaf_O6_line_evenEven_s1_big (maths draft, uniform-proof direction)

Status: **NOT closed.** There are new invariants and one more sub-cell is closed (imgMixed ∧ Sat). The residual list is in §6.
Scope: only the L4b residual cells **imgEven** and **imgMixed** (see CASETREE "## L4b results", L4b draft Lemmas 1–7).

## 0. Notation (L3/L4b, unchanged)

- Groups and lattices:
  - D = M∩N, A = H_D, E = K_D = Z(A), elementary abelian; A = C_D(E) and C_P(A) = E.
  - H = H_N = A⟨e⟩ with e = t² (t odd, [t,P] ≤ A); H_M = A⟨h_0⟩.
  - B = K_N = I⟨w⟩, C = K_M = I⟨k⟩, I = B∩C, E = I⟨w,k⟩.
  - For v ∈ {0,1,2}: H_v = A⟨e,h_v⟩, K_v = B_v; B_0 = I, B_v = C_B(h_v) with |E:B_v| = 4. H_0 = H_M H.
- Elements and quotients: y = h_0h_1h_2, Y = D/A acts faithfully on E.
- Commutators and characters: z_v = [w,h_v], a = [k,e], c_l = [k,h_l]; λ_l, λ′_l are the characters of L4b.
- Commutator subgroups: F = [I,D], T_M = [C,M], T_N = [B,N], with T_M ⊄ T_N (minimality).
- Residual cells:
  - **imgEven**: χ_f(h_1) = χ_f(h_2) = 0.
  - **imgMixed**: exactly one of h_i, h_j has odd image, with χ(h_j) = 1. Then (L4b):
    - Y, V, V′ are elementary;
    - [T_M,M] = [T_N,N] = 1;
    - a = z ∉ F, and T_M, T_N ≤ R with index 4 over F;
    - c_j is normalised to a, and c_i = r ∉ T_N with λ_1(r) = λ_2(r) = 0;
    - h_iA contains an involution.

## 1. The L5 hint ("exterior involutions on one line") is moot here

L3 §6 (Maximizers) applies in this leaf. Every G_v (v = 0,1,2) has a largest elementary abelian subgroup Q_v ≤ H_v that is **exterior** (not contained in D). So all three lines carry exterior involutions, and Lemma C cannot be contradicted by "all exterior involutions lie on one line".

The 91.43 near-witness (exterior counts [0,0,192]) violates the hypotheses of this leaf: it has [D:H_D] = 2, not ≥ 4. What remains is to compare **numbers**, not supports.

## 2. Elementary facts (proved)

**F1 (involution localisation).**
- Let f : M → N be any kernel isomorphism (it maps H_M → H and K_M → K_N) and put M_L := f⁻¹(N∩K) = f⁻¹(D⟨e⟩).
- By Lemma A, Ω1(N) ⊆ D⟨e⟩, hence Ω1(M) ⊆ M_L.
- M_L has index 2 in M and contains H_M.
- In imgMixed, h_j has odd image, so h_jA ⊆ M∖M_L contains **no involution**.

**F2 (top identities).** For S ⊆ G write ι(S) for the number of involutions in S.
- M ≅ N carries the CD top H_M = A ∪ h_0A to H = A ∪ eA, and A ↦ A (A = Z(K)-centraliser data). Hence ι(h_0A) = ι(eA).
- Each isomorphism G_v ≅ G_w sends H_v → H_w and H → H (H = C(K_?)-data shared by all three lines). Hence ι(h_vA) + ι(h_veA) is independent of v.

**F3 (E-coset count).** Let x ∈ H_v and a ∈ A. The map ε ↦ (xaε)² = (xa)²·[ε,xa] on E is affine with linear part ε ↦ [ε,x]. So
ι(xaE) = |C_E(x)| if (xa)² ∈ [E,x], and ι(xaE) = 0 otherwise.

## 3. Minimal Chermak–Delgado members (new invariant)

**Lemma CD.** Let G be a 2-group whose CD lattice has least member K and greatest member H, with C_G(K) = H. Then the members of order 2|K| are exactly the subgroups K⟨c⟩ with
c ∈ H∖K, c² ∈ K, |H : C_H(c)| = 2.
Their number n(G) equals the number of index-2 members of H and is an isomorphism invariant.

*Proof.*
- Every member X contains K, and K ≤ Z(X) because members are pairwise commuting with K = C(H). A subgroup of order 2|K| containing K is K⟨c⟩ with c² ∈ K.
- C_G(K⟨c⟩) = C_G(K) ∩ C_G(c) = C_H(c). So m_G(K⟨c⟩) = 2|K|·|C_H(c)|, which equals m_G(K) = |K||H| iff |H:C_H(c)| = 2.
- K⟨c⟩ ⊆ H is automatic, since members lie between K and H.
- Duality X ↦ C_G(X) is an order-reversing bijection of the CD lattice; it gives the count of index-2 members of H.

*GAP:* `o6big_cdcount_small.g` brute-forces all CD lattices of all groups of orders 16 and 32: **tested 65, bad 0**. The run at order 64 (`o6big_cdcount.g`) had not finished when this draft was written.

In G_v the lemma applies with K = B_v and H = H_v (C_{G_v}(B_v) = H_v by L3 §2). Split n(G_v) = n_E(v) + n_out(v) according to whether c ∈ E (mod B_v) or c ∉ E.

**n_E(v).** For c ∈ E∖B_v the conditions c² = 1 ∈ B_v and C_{H_v}(c) ⊇ A hold automatically, and H_v/A = ⟨e,h_v⟩A/A ≅ C2² (L3).
- Hence |H_v : C_{H_v}(c)| = 2 iff c is centralised by exactly one of e, h_v, h_ve. So the minimal members inside E are the hyperplanes-with-B_v of the form B_v⟨c⟩ with c ∈ (C_E(e) ∪ C_E(h_v) ∪ C_E(h_ve)) ∖ B_v.
- Each C_E(x) (x ∈ {e, h_v, h_ve}) contains B_v with index 1 or 2, because |E : B_v| = 4 and the three commutator maps have images of order ≤ 2 on E/B_v (L4b).
- C_E(e) = B.
- General formulas:
  - n_E(0) = 2 + [a ∈ ⟨z_0⟩]. Here e has image ⟨a⟩, h_0 has image ⟨z_0⟩, and h_0e has image ⟨z_0,a⟩ of order 4 unless a ∈ ⟨z_0⟩.
  - For l = 1,2: n_E(l) = 1 + [c_l ∈ a + ⟨z_l⟩].

**In imgMixed.**
- n_E(0) = 2, since C_E(h_0) = C, C_E(h_0e) = I and a ∉ ⟨z_0⟩.
- n_E(j) = 2, since c_j = a gives C_E(h_je) = ker λ′_j, a hyperplane ≠ B.
- n_E(i) = 1, since c_i = r with r, r+a ∉ ⟨z_i⟩ gives C_E(h_i) = C_E(h_ie) = B_i.

**Proposition 3.1 (imgMixed).** Since G_0 ≅ G_i ≅ G_j,
n_out(i) = n_out(0) + 1 = n_out(j) + 1 ≥ 1.
So G_i has a minimal CD member B_i⟨c⟩ with c ∉ E.

Constraints on such a c:
- c ∉ h_iA ∪ h_ieA, because those elements act with fixed index 4 on E, while |H_i : C_{H_i}(c)| = 2 forces |E : C_E(c)| ≤ 2.
- Hence c ∈ H∖E = (A∖E) ∪ eA, with |H : C_H(c)| = 2, c² ∈ B_i, and h_iH stabilising the H-class of c.
- X′ = C_{H_i}(c) is an index-2 member of H_i not containing A, and E⟨c⟩ = C(X′ ∩ A) is a member.

**Corollary 3.2 (closed sub-cell imgMixed ∧ Sat).** Define (Sat) by n_out(0) = n_out(i) = 0, that is, no minimal member of G_0 or G_i is generated outside E. Then imgMixed ∧ Sat is impossible: it would give 0 = n_out(i) = n_out(0) + 1 = 1.

**Proposition 3.3 (imgEven ∧ Sat).** Under Sat (n_out ≡ 0 on all lines), n_E(0) = n_E(1) = n_E(2) forces
- a ∉ ⟨z_0⟩, i.e. n_E(0) = 2;
- c_l ∈ a + ⟨z_l⟩ for l = 1, 2.

Then [k,y] ∈ Z = ⟨z_1,z_2⟩, so k can be replaced by kw′ (w′ ∈ B) centralising y. Moreover g(Y) ⊄ T_N, since otherwise T_M = [C,M] ≤ T_N, contradicting minimality. This sub-cell (imgEven.Sat*) stays **open**.

## 4. Module remark (not exploited)

- The B-module E has a trivial direct summand ⟨w⟩.
- In imgMixed, C = C′ ⊕ ⟨u⟩ with u ∈ U. Krull–Schmidt cancellation then gives I ≅ f̄*C′ as F_2Y-modules.
- In general |U ∩ T_M| = |R ∩ T_N|.

These could constrain n_out via the fixed-point structure of c ∈ A∖E, but this was not completed.

## 5. What would close the leaf

An intrinsic, isomorphism-invariant characterisation of A or E inside G_v, for example "E = the intersection of all minimal CD members" or "A = C_{H_v}(E)" detected by some invariant, would make n_E itself an invariant. Then:
- imgMixed dies (2 ≠ 1);
- imgEven reduces to the Sat* equalities above.

Candidates not yet checked: E = ⋂ of all members of order 2|B_v| (false in general when n_out > 0), and E = Ω1 Z(C_{H_v}(B_v)') (not checked).

## 6. Residual sub-branches (exhaustive refinement of the L4b residual cells)

| cell | status |
|---|---|
| imgMixed ∧ Sat (n_out(0) = n_out(i) = 0) | **CLOSED** (Cor. 3.2) |
| imgMixed.extraMember: n_out(i) = n_out(0)+1 ≥ 1, extra c ∈ (A∖E) ∪ eA, \|H:C_H(c)\| = 2, c² ∈ B_i | OPEN |
| imgEven.Sat*: a ∉ ⟨z_0⟩, c_l ∈ a+⟨z_l⟩ (l = 1,2), [k,y] = 1 after normalisation, g(Y) ⊄ T_N | OPEN |
| imgEven.nonSat: some n_out(v) > 0 | OPEN (same invariant, no contradiction yet) |

YES-side constraint for a would-be witness: any witness in this leaf must have, on the "mixed" line, a minimal CD member generated outside E.

**Transfer remark.** Lemma CD and the n_E formulas use only the H_v/B_v/E structure. They should apply verbatim to the siblings O6_plane_s1_eq and O6_plane_s1_strict.

## 7. Files

- `o6big_cdcount_small.g`: Lemma CD at orders 16 and 32 (65 groups, 0 failures).
- `o6big_cdcount.g`: the same check including order 64 (still running when this draft was written; output to `o6big_cdcount.out`).
