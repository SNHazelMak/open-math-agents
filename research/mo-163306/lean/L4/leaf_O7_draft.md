# leaf_O7 — L4 draft (cycle 3): repaired encodable split, new Case I lemmas

Status: **no full proof; no new residual closed.** This file does three things.

* §1–2: repairs `L3/leaf_O7_draft.md` as `L3/leaf_O7_review.md` asked (all seven review points).
* §3: gives the split as a **purely propositional decision list** that can go into Lean. Six closed cells, six residuals, and the exhaustiveness proof needs no mathematics.
* §4–5: proves new order-free lemmas for Case I (a = 1), GAP-screens them, and proposes a further Case I split along the new invariant. Nothing in §4–5 closes a residual.

The authoritative statement is `Skeleton.lean`, `leaf_O7`:

```lean
theorem leaf_O7 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
    (common : w.Common) (hs : w.s = 1) : False
```

Notation is as in `L3/leaf_O7_draft.md` §0 and `L2/leaf_O7_draft.md`:

* U = B(M), W = B(N), R = B(P), S = B(D), with B(X) = Ω₁Z(X).
* u ∈ U∖R, w ∈ W∖R, t ∈ N with π(t) generating P/M ≅ C₄.
* [u,g] = z^{π(g) mod 2} and [w,g] = z_{ν(g)}. Here v ↦ z_v is injective V → R, and Z = ⟨z_v⟩ = [W,M] is a plane.
* C = K_{G_i}, which is common to the three overgroups, and L = C_P(C).
* a = |π(C)|, λ = m(P)/m, δ = m/m(D).
* In Case II: H = H_M, K = K_M, F = H∩D, T = K∩D, C₀ = C∩D, J = H_N.
* b₀ = [T:U], q₀ = [M:H] = [D:F], n = [H:K], p = [C₀ : T∩C₀].

## 1. Repairs to the L3 draft (review items 1–7)

1. **§3, N1 corollary.** The sentence "By N1, H_K = K, m(K) = 2m and 𝒞(K) ⊆ 𝒞(P)" holds **only when λ = 2**.
   * |K||C_P(K)| = |K||U| = 2m. Here C_P(K) = U because C_P(M) ≤ C_P(D) = Z(D) ≤ M gives C_P(M) = Z(M) = U, and U centralises t².
   * So K ∈ 𝒞(P) iff m(P) = 2m, i.e. iff λ = 2.
   * At λ = 4 the statement is false: SmallGroup(32,18) shows that an index-2 non-member of 𝒞(P) need not inherit.
   * Encode: `λ = 2 → K ∈ 𝒞(P) ∧ H_K = K ∧ 𝒞(K) ⊆ 𝒞(P)`.
2. **Relabel R3.** R3 is the Case I λ = 4 typo in the cyclic-E₀ argument ("y^{2^{s−1}} is **not** central"; see L2 §"A further restriction in Case I at λ = 4"). It belongs to Case I.λ4. It is **not** a repair of the last row, and c5 does not cite it.
3. **R4.** Φ(F) ∩ Z = 1 is proved in L2 (§Aligned intersection, last paragraph: the common rule [Φ(H_X), X] descends). The false statement is Φ(F) ≤ R, and no closed cell uses it. Drop the R4 descent sketch.
4. **N2, narrowed.** Here is the statement to encode.
   * Let ρ_k(X) = [K_X, X, …, X] with k ≥ 1 commutations, and let ρ_sq(X) = ⟨x² : x ∈ K_X⟩.
   * In O7 (Common, so K_{G_i} = C and K_N = C × ⟨w⟩):
     * ρ_k(N) = ρ_k(G_i) for all k ≥ 1 and all i;
     * ρ_sq(N) = ρ_sq(G_i) = C².
   * Mixed square/commutator rules are not claimed.
   * Proof: as in L3 §2. h_i ∈ H_{G_i} ≤ L centralises C ⊴ P, w ∈ Ω₁Z(N), [K_N,N] = [C,N] ≤ C.
   * N2 is used in no closed cell.
5. **IIa excludes n = 2.** In the decision list of §3, n2 is tested first, so n = 2 is never part of a residual.
6. **Lean debt for the closed cells.**
   * c1–c4 finish by direct arguments.
   * c5 finishes by ordinary common-rule descent (`descent` with ρ = γ₃ on the kernels and the overgroups).
   * The intermediate L2 steps that use one isomorphism f with f(J) = J are needed only in the c1 bookkeeping (f(T) = C_{K_N}(f(w))). They are Lean-local: write them as statements about the given `w.iso`, not as a new `descent_of_iso` skeleton lemma.
7. **The sub-witness paragraph** (L3 §4, last block) was a failed attempt. It is withdrawn and must not be encoded.

## 2. Status of the inputs

The closed cells rest on:

* L2 §Small-index (c1, c2);
* L2 §Aligned index four (c3, c4);
* L2 §Last row (c5);
* the standard fact that H/Z(H) is never a non-trivial cyclic group (n2).

These were verified in `L2/leaf_O7_review.md` and `L3/leaf_O7_review.md`. Citable inputs: c2 H2.5, c3 H8.3, c4 H2.1, the r4 class-2 theorem, Lemma 10 descent, Lemma A.

Not used, and still do-not-cite: H4.3, H1.4, H8.4, CJ1, C8, the r12 printed lemmas, Remark 9.1, lift-independence of raw squares, and unconditional class-3 power descent. r11's conditional |P| ≥ 8192 is not cited either.

## 3. The encodable split (decision list)

### 3.1 Parameters as skeleton terms

Fix any intermediate G₀. `Common` makes every choice give the same `cdK G₀`, and one exists by `covered`.

| Name | Meaning | Lean term |
|---|---|---|
| `Cb` | C | `cdK G₀` |
| `aOne` | a = 1 | `cdK G₀ ≤ w.M` |
| `lam2` | λ = 2 | `measure ⊤ = 2 * measure w.M` |
| `T` | K ∩ D | `cdK w.M ⊓ w.D` |
| `F` | H ∩ D | `w.HM ⊓ w.D` |
| `b0` | [T:U] | `w.U.relIndex (cdK w.M ⊓ w.D)` |
| `q0` | [M:H] | `w.HM.relIndex w.M` (NB: not the skeleton's `w.q`) |
| `n` | [H:K] | `(cdK w.M).relIndex w.HM` |
| `p` | [C₀ : T∩C₀] | `(cdK w.M ⊓ w.D).relIndex (cdK G₀ ⊓ w.D)` |
| `R8` | \|R\| = 8 | `Nat.card w.R = 8` |
| `DFcyc` | D/F cyclic (meaningful at q0 = 4) | `∃ d ∈ w.D, d ^ 2 ∉ w.HM ⊓ w.D` |

`relIndex A B = [B : A ⊓ B]`, so `b0 = [T : U ∩ T]`. This is [T:U] because U ≤ T, but the split does not need that.

**Why `DFcyc` is the right test.** Suppose q₀ = 4. Then [D:F] = [M:H] = 4, because M = DH. F ⊴ D, since H is characteristic in M ⊴ P. A group of order 4 is cyclic iff it has an element whose square is not the identity. In D/F, that means some d ∈ D has d² ∉ F. This equivalence is used only inside the proofs of c3/c4, not by the split.

### 3.2 Decision list

Test the conditions in this order. Each closed cell is a separate lemma with the leaf hypotheses plus the stated condition. Each residual is a `sorry` whose hypothesis is "this condition, and none of the earlier ones".

| # | Cell | Condition (given the earlier ones fail) | Status |
|---|---|---|---|
| 1 | **O7.I.λ2** | `aOne ∧ lam2` | OPEN |
| 2 | **O7.I.λ4** | `aOne ∧ ¬lam2` | OPEN |
| 3 | O7.II.n2 | `n = 2` | closed (H/Z(H) not cyclic of order 2) |
| 4 | O7.II.c1 | `b0 = 2 ∧ p = 1` | closed (L2 Small-index (1)) |
| 5 | O7.II.c2 | `b0 = 2 ∧ p = 2 ∧ n = 4` | closed (L2 Small-index (2)) |
| 6 | O7.II.c3 | `p = 1 ∧ q0 = 4 ∧ DFcyc` | closed (L2 Aligned index four) |
| 7 | O7.II.c4 | `p = 1 ∧ q0 = 4 ∧ n = 1 ∧ ¬DFcyc` | closed (L2 Aligned index four + r4) |
| 8 | O7.II.c5 | `p = 1 ∧ q0 = 8 ∧ n = 1 ∧ b0 = 4 ∧ R8` | closed (L2 Last row; R3 not used) |
| 9 | **O7.IIa** | `p = 1` | OPEN |
| 10 | **O7.IIb-1** | `p = 2 ∧ b0 = 2` (so n ≠ 4, n ≠ 2) | OPEN |
| 11 | **O7.IIb-2** | `b0 = 2` (so p ∉ {1,2}) | OPEN |
| 12 | **O7.IIb-3** | true (so ¬aOne, n ≠ 2, p ≠ 1, b0 ≠ 2) | OPEN |

**Exhaustiveness is propositional.** Row 12 is the catch-all, so the list is exhaustive by `by_cases` on the displayed decidable predicates. No mathematics is needed.

The mathematics goes **into the residuals**, where it is available as lemmas but not needed for the split:

* a ∈ {1,2}, so ¬aOne means a = 2. Cyclic projection lemma, L2 §Two elementary estimates.
* b₀ ≥ 2. L2: "T = U is impossible".
* q₀ is a power of 2 with q₀ ≥ 4 and q₀ ≤ 2b₀.
* n ≥ p² and n ≠ 2.
* p = 1 ⇒ j = 2, and then K, C and K_P are elementary.

Carried into the residuals, these facts make the open cells equal to the L3 cells:

* Row 9 is L3's IIa: p = 1, b₀ ≥ 4, n ∉ {2}. Either q₀ ≥ 8 and not the c5 row, or q₀ = 4 with D/F ≅ C₂² and n ≥ 4.
* Rows 10/11/12 are L3's IIb-1/IIb-2/IIb-3.

In row 10 the earlier rows force n ∉ {2,4}, and n ≥ p² = 4 then gives n ≥ 8. In row 12, p ≥ 2 gives n ≥ 4.

**Lean shape.**

```lean
theorem split_O7 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2) (common : w.Common)
    (hs : w.s = 1) : O7.cell1 w ∨ O7.cell2 w ∨ … ∨ O7.cell12 w
```

Each `O7.cellk` is the conjunction of row k's condition with the negations of rows 1…k−1. The proof is `by_cases` on the displayed predicates followed by `tauto`.

* `leaf_O7` becomes a 12-way `rcases`.
* Rows 3–8 are Lean debt (closed maths).
* Rows 1, 2, 9–12 are the six `[OPEN]` sorries.

The open count is unchanged at six inside O7, so the skeleton's global open count still sees O7 as one leaf until the split is encoded. After encoding it is six leaves, and there are six new debt lemmas.

## 4. New order-free lemmas in Case I (a = 1)

### Recalled Case I structure (L2, verified)

* P = L.
* H_X = X for X ∈ {M, N, G_i}.
* K_M = Z(M) = U, K_N = Z(N) = W, C = Z(G_i) = R = Z(P).
* m(X) = |X||Z(X)| for these five groups:
  * m(M) = m(N) = m(G_i) = m;
  * m(P) = λm.
* N₂ := D⟨t²⟩ = N ∩ K = C_P(S), with Z(N₂) = S.
* C_P(D) = Z(D).
* C_P(u) = K := MΦ(P), the preimage of 2C₄, because [u,g] = z^{π(g)}. Also C_P(w) = N.

For a line ℓ_v = ⟨v⟩ ≤ V, G_v/N₂ ≅ C₂². Its three index-2 subgroups over N₂ are:

* N;
* K_v := G_v ∩ K;
* J_v := {g ∈ G_v : π(g) ≡ [ν(g) = v] (mod 2)}.

### Lemma I.1 (three CD members of each overgroup, and a z-test)

In Case I, for each line v:

* **(a)** C_{G_v}(K_v) = U, and K_v ∈ 𝒞(G_v).
* **(b)** C_{G_v}(N₂) = S, and N₂ ∈ 𝒞(G_v). Also N₂ ∈ 𝒞(N), with C_N(N₂) = S.
* **(c)** If z_v = z, then C_{G_v}(J_v) = R⟨uw⟩ and J_v ∈ 𝒞(G_v). If z_v ≠ z, then C_{G_v}(J_v) = R and J_v ∉ 𝒞(G_v).
* **(d)** N ∉ 𝒞(G_v), since C_{G_v}(N) = R.

**Proof.**

1. m(G_v) = |G_v||R|. Recall |U| = |W| = 2|R|, |S| = 4|R| and [G_v : N₂] = 4.
2. Each of K_v, J_v, N contains N₂. So its centraliser lies in C_P(N₂) = S, and S = R ⊔ {u, w, uw}·R.
3. **(a)** u is centralised by K ⊇ K_v. Pick g ∈ K_v with ν(g) = v and π(g) even. It exists because K_v/D = 2C₄ × ℓ_v. Then [w,g] = [uw,g] = z_v ≠ 1. So C_{G_v}(K_v) = R⟨u⟩ = U.
4. The weight is |K_v||U| = (|G_v|/2)(2|R|) = m(G_v). Every weight is ≤ m(G_v), so K_v ∈ 𝒞(G_v).
5. **(b)** S centralises N₂ = C_P(S). The weight is |N₂||S| = (|G_v|/4)(4|R|) = m(G_v). In N, the same weight is |N₂||S| = 2|N||R| = |N||W| = m(N).
6. **(c)** Both [u,·] and [w,·] are homomorphisms into the central R. For g ∈ J_v:
   [uw, g] = [u,g][w,g] = z^{π(g)} z_v^{[ν(g)=v]} = (z z_v)^{[ν(g)=v]},
   because π(g) is odd exactly when ν(g) = v. J_v contains such a g, which moves u and w. So:
   * C_{G_v}(J_v) = R⟨uw⟩ if z = z_v;
   * C_{G_v}(J_v) = R otherwise.
   The weights are m(G_v) and m(G_v)/2 respectively.
7. **(d)** w ∈ Z(N) is moved by every g with ν(g) = v, and C_{G_v}(N) ≤ W. ∎

**Corollary I.1′.** The interval [N₂, G_v] of the CD lattice of G_v is:

* the chain N₂ < K_v < G_v when z_v ≠ z;
* N₂ < K_v, J_v < G_v (two middle members) when z_v = z.

If z ∉ Z, every line is of the first kind. If z ∈ Z, exactly one line v₀ is of the second kind, because v ↦ z_v is injective.

### Lemma I.2 (the transported pair in M)

Let f : M → N be any isomorphism, and put M₂ := f⁻¹(N₂) and S′ := f⁻¹(S). Then:

* M₂ ∈ 𝒞(M), with C_M(M₂) = Z(M₂) = S′ elementary of order 2|U|;
* **D ⊄ M₂**, so M₂D = M and [D : M₂∩D] = 2;
* every s′ ∈ S′∖U lies in A_M (the preimage of Ω₁Z(M/U)), and the map [s′,·] : M → U is a homomorphism with kernel M₂ and image of order 2.

**Proof.**

1. f carries 𝒞(M) to 𝒞(N) and centralisers to centralisers. Lemma I.1(b) in N gives the first bullet.
2. Suppose D ≤ M₂. Then S′ ≤ C_P(D) = Z(D). S′ is elementary, so S′ ≤ Ω₁Z(D) = S, and |S′| = |S| gives S′ = S.
3. Then M₂ = C_M(S) = C_M(w) = M ∩ N = D, since u is central in M and C_P(w) = N. But [M:D] = 4 ≠ 2 = [M:M₂]. Contradiction.
4. For s′ ∈ S′∖U and x ∈ M∖M₂: s′^x ∈ Z(M₂^x) = S′, which is elementary, and x² ∈ M₂. So c := [s′,x] = s′·s′^x is fixed by x and by M₂. Hence c ∈ S′ ∩ Z(M) = U, and s′ ∈ A_M. ∎

This recovers L2's x = f⁻¹(u) ∈ A_M with [x,D] ≠ 1 from CD data alone.

**Corollary I.2′ (λ = 2 only).** K ∈ 𝒞(P) by §1 item 1, so 𝒞(K) ⊆ 𝒞(P) by N1. Also K_v ≤ K with C_K(K_v) = U, so K_v has weight m < 2m = m(K) in K. Hence K_v ∉ 𝒞(K).

### GAP screen

`lean/L4/leaf_O7_I1.g`, with output in `leaf_O7_I1.out`. It tests the centraliser bookkeeping of Lemma I.1 (a), (c) in the abstract setting:

* Z(G) = R is elementary;
* u, w ∈ A(G) have index-2 centralisers C(u) ≠ C(w);
* C_G(C(u) ∩ C(w)) = R⟨u,w⟩ has order 4|R|.

It checks C_G(C(u)) = R⟨u⟩, and C_G(J) = R⟨uw⟩ or R according as [u,g] = [w,g] or not.

| Order | Groups (nonabelian, elementary centre) | Configurations | z = z′ | z ≠ z′ | Failures |
|---|---|---|---|---|---|
| 32 | 31 | 480 | 480 | 0 | 0 |
| 64 | 184 | 1826 | 1494 | 332 | 0 |
| 128 (capped prefix) | 977 | 3938 | 2742 | 1196 | 0 |

No small group realises Case I. Like the L2/L3 scripts, this screens the local lemma only.

## 5. Attack on the residuals, and a proposed refinement of Case I

**Proposed encodable refinement of rows 1–2.** Split by `zIn : ⁅w.U, ⊤⁆ ≤ ⁅w.W, w.M⁆`, i.e. z ∈ Z. This works because [U,P] = ⟨z⟩ and [W,M] = Z.

* **I.λ·.zIn** (z = z_{v₀} for a unique v₀). By Corollary I.1′, the CD lattice of G_{v₀} contains the square N₂ < K_{v₀}, J_{v₀} < G_{v₀}. Lemma I.1 alone gives no such square through N₂ on the other two lines.
  * **To close the cell** one must show that the isomorphism type of the CD interval over N₂ is an invariant of G_v. One way is to prove that N₂ is characterised inside G_v, e.g. as the unique index-4 member of 𝒞(G_v) whose centre is elementary of order 4|Z(G_v)| and lies in A(G_v).
  * I could not prove this. The other index-2 members of 𝒞(G_v) correspond to the lines aR ⊆ A(G_v)/R with |G_v : C(a)| = 2 and C(C(a)) = R⟨a⟩, and A(G_v) is not controlled. Note A(G_v) ∩ N ⊆ A_N, but elements of A(G_v) outside N are not excluded.
* **I.λ·.zOut** (z ∉ Z). All three overgroups have the chain shape, and Lemma I.2 gives M₂ with D ⊄ M₂. No contradiction found.

**Case II residuals (rows 9–12).** No new closure.

* For IIb-1 (p = 2, b₀ = 2, n ≥ 8), the L2 small-index argument still gives:
  * q₀ = 4 and D/F ≅ C₂²;
  * T is elementary when j = 2;
  * [K,M] ≤ U;
  * one of [d,t] and t² acts on K as w;
  * a₀, z ∈ Z;
  * [T,J] = ⟨a₀⟩ ≤ J′ (for j = 2).
* The n = 4 proof ends with the scalar test on J/K_N, which is a plane only when n = 4. For n ≥ 8, J/K_N has dimension ≥ 3 and the alternating-form count is no longer determined by l = a₀ alone.
* A plausible route is to replace J′ = ⟨l⟩ by the radical structure of the commutator form on H_v^*/C restricted to the functionals with value 1 on z_v. I did not complete it.

## 6. Transfer to sibling open leaves

* Lemma I.1/I.2 use the full Case I structure (all tops full, Z(G_i) = R = Z(P), C_P(S) = N₂, and the [u,·], [w,·] formulas), established only under O7's `Common` with b = 2, s = 1.
* O6 (`Independent`) and O4 (b = 1) do not have C = R, so the lemmas do not transfer as stated.
* The propositional decision-list technique of §3 (residuals absorb the parameter facts; the split itself is `tauto`) transfers to any multi-parameter leaf, e.g. the O4/O6 splits.

## 7. Summary

* **Proved/repaired:** the encodable 12-row split (6 closed + 6 open, exhaustive by `tauto`), with review items 1–7 applied.
* **New lemmas, order-free and GAP-screened:**
  * Lemma I.1: K_v and N₂ ∈ 𝒞(G_v); J_v ∈ 𝒞(G_v) iff z_v = z.
  * Lemma I.2: M₂ = f⁻¹(N₂) ∈ 𝒞(M) and D ⊄ M₂.
* **Open:** O7.I.λ2, O7.I.λ4 (optionally refined by zIn/zOut), O7.IIa, O7.IIb-1, O7.IIb-2, O7.IIb-3.
