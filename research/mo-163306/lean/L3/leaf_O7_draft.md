# leaf_O7 — L3 draft (cycle 2): consolidated reduction, order-free split, two new lemmas

Status: **no full proof.** This file:

* consolidates the L2 reduction (`lean/L2/leaf_O7_draft.md`, which the review verified with local repairs) and folds in all five repairs from `lean/L2/leaf_O7_review.md`;
* adds two general lemmas, N1 (CD inheritance) and N2 (commutator-iterate rule);
* replaces the L2 "through order 8192" cut-off with an **order-free** exhaustive split of O7 into parametric sub-branches;
* marks each sub-branch CLOSED or OPEN.

The skeleton has minimality (`IsMinWitness`) but no order hypothesis, so nothing below uses an order bound.

## 0. Hypotheses and notation

The skeleton hypotheses for `leaf_O7` are `w : Witness P`, `c : w.Branch 1 1`, `hb : w.b = 2`, `common : w.Common` and `hs : w.s = 1`. Spelled out:

* the witness is minimal, `M ⊔ N = ⊤` and `W ≤ D`;
* it is in the moving case, `¬ H_M ≤ D`;
* r = d = 1 and b = 2;
* `Common`: the three intermediates G_1, G_2, G_3 (index-2 overgroups of N in P) all have the same `cdK`.

Notation:

* B(X) = Ω₁Z(X). Set U = B(M), W = B(N), R = B(P) and S = B(D).
* s = 1 gives S = UW and R = U ∩ W, with [U:R] = [W:R] = 2.
* π : P → P/M ≅ C₄ and ν : P → P/N ≅ V = C₂².
* For u ∈ U and w ∈ W: [u,g] = z^{π(g) mod 2} and [w,g] = z_{ν(g)}. The z_v span a plane Z ≤ R.
* Chermak–Delgado notation: m(X) is the CD measure, H_X is the top of 𝒞(X) and K_X = Z(H_X) is the bottom.
* G_1, G_2, G_3 are the three intermediates over N.
* C := K_{G_i}, the same for all i (Common).
* L := C_P(C), with |L| = 4h.
* λ = m(P)/m, δ = m/m(D), j = |π(H_N)| and a = |π(C)| ∈ {1,2}.

L2 facts reused (L2 §Hypotheses, §The split):

* K_N = C × ⟨w⟩ and H_{G_i} ∩ N = H_N;
* m(G_i) = m(N) = m, and λ ∈ {2,4};
* L ∩ G_i = H_{G_i} and L ∩ N = H_N.

## 1. Consolidated L2 reduction with the review repairs

The L2 argument stands as written, with these five repairs.

1. **(R1)** In "Y^g ≤ Y⟨z⟩": for y ∈ Y and g ∈ N we have y^g = y·s with s ∈ S = UW. W is central in N, so [W,N] = 1, and [U,N] ≤ ⟨z⟩. Hence [S,N] ≤ ⟨z⟩ and y^g ∈ Y⟨z⟩. The review only asked for this justification to be stated explicitly; the step itself is correct.
2. **(R2)** The δ/Z(D) step should read: *if [Z(D):S] = 2 then δ = 1, H_D = D and e ≥ 3.*
   * Also: if δ = 1 and Z(D) = S, then D is not a member of 𝒞(D), i.e. H_D ≠ D.
   * Both are used only in Case I (§3).
3. **(R3)** Typo in the last-row argument. It should read "y^{2^{s−1}} is **not** central".
4. **(R4)** "Φ(F) ≤ R" only follows as Φ(F) ≤ Z(P). Repair:
   * the rule X ↦ Φ(H_X)² is characteristic and uniform, and the standard descent applies to it;
   * this descent gives Φ(F) ∩ Z = 1;
   * Φ(F) ∩ Z = 1 is the only consequence used later.
5. **(R5)** Single-isomorphism descent. Several Case II steps use one isomorphism f : M → N (or N → M) with f(J) = J, together with a characteristic rule that is common to the G_i.
   * The mathematics is valid.
   * Lean needs a variant of the skeleton `descent` that takes an explicit f (see §5).

After these repairs the L2 reduction is:

* **Case I (a = 1, i.e. C ≤ M).**
  * P = L, and H_X = X for X ∈ {M, N, G_i}.
  * K_M = Z(M) = U, K_N = Z(N) = W and C = Z(G_i) = R = Z(P).
  * δ ∈ {1,2}.
  * N₂ := D⟨t²⟩ = C_P(S), Z(N₂) = S and C_P(D) = Z(D).
  * If λ = 4:
    * R[K_P,P]/R is noncyclic and [P:H_P] ≥ 8;
    * dim R = 2 forces W ≤ N′ and U ≤ M′.
  * The second-centre obstruction (L2 §second-centre) gives e ≥ 2, and e ≥ 3 when dim R = 2.
* **Case II (a = 2).**
  * Order-free facts:
    * λ = δ = 4 and ν(K_M) = V;
    * [K,C] = 1, X = KC = K_P U, and C_P(X) = (H∩L)C;
    * p := [H : H∩L] = [C₀ : T∩C₀], where T = K∩D and C₀ = C∩D.
  * Parameter bounds:
    * dim R ≥ 3;
    * b₀ := [T:U] ≥ 2 (T = U is impossible);
    * q₀ := [M:H] = [D:F] satisfies 4 ≤ q₀ ≤ 2b₀;
    * n := [H:K] ≥ p², and n ≠ 2 because H/Z(H) is never cyclic.
  * |P| = 16·q₀·n·b₀·|U|.
  * p = 1 ⇒ j = 2, and then K, C and K_P are elementary abelian (L2 §Aligned intersection).

## 2. New general lemmas

### Lemma N1 (CD inheritance)

**Statement.** Let H ∈ 𝒞(G) and A ∈ 𝒞(H). Then:

* A ∈ 𝒞(G);
* m(H) = |H||Z(H)|, so H is the top of its own lattice (H ∈ 𝒞(H)).

**Proof.**

1. C_H(A) and C_G(H) both centralise A, so C_H(A)·C_G(H) ≤ C_G(A).
2. C_H(A) ∩ C_G(H) = Z(H). Hence |C_G(A)| ≥ |C_H(A)||C_G(H)|/|Z(H)|.
3. Therefore m_G(A) = |A||C_G(A)| ≥ m_H(A)·|C_G(H)|/|Z(H)|.
4. A ∈ 𝒞(H) gives m_H(A) = m(H) ≥ |H||Z(H)|, so:
   m_G(A) ≥ |H||Z(H)||C_G(H)|/|Z(H)| = |H||C_G(H)| = m(G).
5. m(G) is the maximum, so every inequality is an equality. This gives m_G(A) = m(G) and m(H) = |H||Z(H)|. ∎

(This is folklore, essentially Brewster–Wilcox. The proof above is self-contained, so it does not depend on any do-not-cite item.)

**GAP evidence.** Script `lean/L3/leaf_O7_cd.g`, output in `leaf_O7_cd.out`. For every group G of the tested orders, every proper H ∈ 𝒞(G) and every A ∈ 𝒞(H), it checks both m(H) = |H||Z(H)| and |A||C_G(A)| = m(G). Results, as [groups, proper members, inheritance checks]:

| Order | Groups | Proper members | Inheritance checks | Failures |
|---|---|---|---|---|
| 16 | 14 | 27 | 27 | 0 |
| 32 | 51 | 284 | 624 | 0 |
| 64 (first 195 groups) | 195 | 928 | 1536 | 0 |

### Lemma N2 (commutator-iterate rule)

**Setup.** Let ρ be any rule built from K_X by repeatedly commuting with X and/or taking squares, for example:

* ρ_k(X) = [K_X, X, …, X] with k commutations;
* ρ(X) = K_X².

**Claim.** ρ(N) = ρ(G_i) for i = 1, 2, 3.

**Proof.**

* G_i = N⟨h_i⟩ with h_i ∈ H_{G_i} ≤ L = C_P(C).
* K_{G_i} = C, while K_N = C × ⟨w⟩ with w ∈ W central in N.
* For the first commutation: [K_N, N] = [C,N], and [C, G_i] = [C,N][C,h_i] = [C,N].
* C ⊴ P, so [C,N] ≤ C. Hence h_i centralises every later iterate, and induction on k finishes the commutator case.
* For squares: K_N² = C²w² = C², since w ∈ Ω₁.

**Consequence (standard descent).** Suppose ρ is uniform (the same characteristic rule on all five groups) and Y := ρ(N) = ρ(G_1) = ρ(G_2) = ρ(G_3) ≠ 1.

* If also ρ(M) = Y, then Y ⊴ P and P/Y is a smaller witness, contradicting `IsMinWitness`.
* Hence **ρ(M) ≠ ρ(N)**.
* The witness isomorphism carries ρ(M) onto ρ(N), so the two have equal order.

Where it applies:

* **Case II:** [K_M, M] = [K,D] ⊇ Z ≠ 1, while [K_N, N] = [C,N]. So [K,D] ≠ [C,N], but |[K,D]| = |[C,N]|. Likewise K_M² ≠ C² unless C² = 1 (in the aligned case p = 1, C is elementary, so this is automatic there).
  * This is a new uniform constraint for IIa/IIb.
  * I did not manage to turn it into a contradiction.
  * I did NOT verify that it removes the |R| = 8 hypothesis of row c5.
* **Case I:** vacuous, because all bottoms are central.

The L2 last-row argument is the special case k = 2.

## 3. New Case I facts

1. **(K, U) has weight 2m.** Let K := MΦ(P), the unique index-2 subgroup containing M. Then:
   * C_P(K) = U and Z(K) = U (Case I);
   * |K||C_P(K)| = 2|M||U| = 2m(M) = 2m.

   Consequences:
   * If λ = 2, then K ∈ 𝒞(P).
   * By N1, H_K = K, m(K) = 2m and 𝒞(K) ⊆ 𝒞(P). In particular K's lattice sits inside P's.
2. **If [Z(D):S] = 2 then D ∈ 𝒞(M) ∩ 𝒞(N).**
   * C_M(D) = C_N(D) = Z(D).
   * |S| = |UW| = 2|U| and [M:D] = [P:N] = 4, so the weight of D is |D||Z(D)| = (|M|/4)·2·2|U| = |M||U| = m(M) = m.
   * Hence D attains m in both M and N.
   * By N1 every A ∈ 𝒞(D) lies in 𝒞(M) ∩ 𝒞(N); combined with (R2), H_D = D.
3. **No contradiction yet.** All tops are full (H_X = X), as in O8, so the CD data carry little more information. No GAP example for Case I was found in L2's searches (orders ≤ 256 tested there). The case is genuinely open as maths.

## 4. Order-free exhaustive split of O7

Parameters are all relIndex/measure terms in the skeleton:

| Parameter | Definition | Skeleton term |
|---|---|---|
| a | 1 or 2 | the test `cdK G ≤ w.M` (G any intermediate) |
| λ | m(P)/m ∈ {2,4} | `measure` |
| δ | m/m(D) | `measure` |
| b₀ | [T:U] | relIndex of B(M) in cdK M ⊓ D |
| q₀ | = e = [M:H_M] | relIndex of cdH M in M |
| n | [H_M:K_M] | relIndex |
| p | [C₀ : T∩C₀] | relIndex over cdK G ⊓ D |

Here "split" means exhaustive case distinction under the hypotheses of `leaf_O7`.

| Sub-branch | Condition | Status | Where |
|---|---|---|---|
| O7.I.λ2 | a=1, λ=2 | **OPEN** | §3.1–3.2; optional sub-split by [Z(D):S] ∈ {1,2} |
| O7.I.λ4 | a=1, λ=4 | **OPEN** | L2 §Case I λ=4 restrictions; e ≥ 3 if dim R = 2 |
| O7.II.c1 | a=2, b₀=2, p=1 | CLOSED | L2 §Small-index (1) |
| O7.II.c2 | a=2, b₀=2, p=2, n=4 | CLOSED | L2 §Small-index (2) |
| O7.II.c3 | a=2, p=1, q₀=4, D/F cyclic | CLOSED | L2 §Aligned index four |
| O7.II.c4 | a=2, p=1, q₀=4, n=1, D/F ≅ C₂² | CLOSED | L2 §Aligned index four via the r4 theorem (verified, citable) |
| O7.II.c5 | a=2, p=1, q₀=8, n=1, b₀=4, \|R\|=8 | CLOSED | L2 §Last row with (R3)/(R4); dim T/R = 3 whenever b₀ = 4 |
| O7.II.n2 | a=2, n=2 | CLOSED | H/Z(H) is not cyclic |
| **O7.IIa** | a=2, p=1, b₀ ≥ 4, and either (q₀ ≥ 8) or (q₀=4, n ≥ 4, D/F ≅ C₂²), excluding c5 | **OPEN** | |
| **O7.IIb-1** | a=2, b₀=2, p=2, n ≥ 8 | **OPEN** | |
| **O7.IIb-2** | a=2, b₀=2, p ≥ 4 | **OPEN** | n ≥ 16 |
| **O7.IIb-3** | a=2, b₀ ≥ 4, p ≥ 2 | **OPEN** | n ≥ 4 |

**Exhaustiveness.**

* a ∈ {1,2} (L2 §The split).
* For a = 2:
  * b₀ ≥ 2 and p is a power of 2.
  * p = 1 with b₀ = 2 is c1.
  * p = 1 with b₀ ≥ 4 splits by q₀ ∈ {4, ≥8}. q₀ = 4 splits by D/F cyclic (c3) or not; D/F is a quotient of rank ≤ 2 by L2. The non-cyclic case splits by n = 1 (c4), n = 2 (n2) or n ≥ 4 (IIa). q₀ ≥ 8 is IIa or c5.
  * p ≥ 2 with b₀ = 2 splits by p = 2 (n ∈ {4 (c2), ≥8}) or p ≥ 4. Here n ≥ p² and n ≠ 2.
  * p ≥ 2 with b₀ ≥ 4 is IIb-3.

**Sub-witness / descent attempt (the hint's order-free route).**

* In Case II with j = 4:
  * L = C_P(C) satisfies L/(L∩M) ≅ C₄ and L/H_N ≅ V.
  * Its three intermediates H_{G_i} are pairwise isomorphic.
  * So L is a smaller witness iff L∩M ≅ H_N.
  * Minimality therefore gives L∩M ≇ H_N. This is equivalent to the already-known p ≥ 2, so the attempt yields nothing new.
* In IIa, the natural candidate Q = F·KCW has |π(Q)| = 2, so it is not a witness.
* No sub-witness removing the parametric residuals was found.

## 5. Lean notes

* **(R5)** Closed rows c1–c5 use a *single-isomorphism descent*. This needs a skeleton lemma `descent_of_iso`: given f : M ≃* N with f(J) = J and a characteristic rule ρ that agrees on the G_i, conclude ρ(M) maps to ρ(N). It is a small variant of the existing `descent`.
* N2 uses the standard `descent`. It needs `ρ(N) = ρ(G_i)`, which follows from `common` plus `L ∩ G_i = H_{G_i}`.
* N1 is a standalone CD lemma, about 30 lines over the existing `measure`/`cdH` API: two subgroup-product cardinality inequalities and `le_antisymm`.
* Suggested skeleton change: replace `leaf_O7` by the case split above.
  * Closed rows become lemmas: debt that is provable now, given (R5) and r4.
  * Open sorries: O7.I.λ2, O7.I.λ4, O7.IIa, O7.IIb-1, O7.IIb-2, O7.IIb-3.
