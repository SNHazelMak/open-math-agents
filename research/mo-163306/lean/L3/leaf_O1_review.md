# Review of `L3/leaf_O1_draft.md` (leaf_O1, plane transport at r = 2)

**Verdict: ACCEPT.** The proof in §§1–4 closes `leaf_O1` with no residual branch. I checked every step
by hand and found no gaps. The only facts it cites are CASETREE F8, F11 and F15 (with c4 H2.1/H2.3 as the
CD basics) and the leaf hypotheses (`Safe.full`, `Safe.safe : W ≤ D`, `Rank 2 2`, `plane`, `middle`). None
of these is on a do-not-cite list. The draft does not use minimality beyond the facts already on the path. The
optional §5 shortcuts (O1a–O1c) are not needed, and I did not verify them as part of this verdict.

## 0. Mechanical screen

* `leaf_O1_tests.g` (GAP 4.16.1, `-q -b --quitonbreak`) ran to completion with no assertion failures. The output
  matches the draft's report exactly:
  `16: [0,...]`, `32: [32,32,0,32,32,32,0]`, `64: [264,224,0,448,224,712,156]`, and the middle-image controls
  passed for lengths 0–5. The 712 positive chains on real Case-2 pairs (N/D ≅ C4), 156 of them of length at least 2,
  never have all drops of index 4. This is what §4 predicts. The 224 first-iterate escapes and the 448
  corrections `f(x) ↦ f(x)e` exercise the §2 injection nonvacuously.
* `g1.g` (interval lemma F15 on SmallGroups 16, 32, and every seventh group of order 64): see the appendix.
* The full hypothesis set of the leaf has no small model (the branch needs |P| ≥ 2¹⁷ by c4 H2.6), so the tests
  can only check the local implications. That is how the draft labels them.

## 1. Step-by-step check

### §1 (CD inputs)
* **W^v = R for each line v.** For x ∈ G_v∖N we have G_v = N⟨x⟩ and W ≤ Z(N), so C_W(x) = W^v. By F8,
  B(G_v) = W^v, and the G_v are isomorphic, so the index [W:W^v] does not depend on v (F11). Hence it equals
  2^d = 4 = 2^r = [W:R]. Since R ≤ W^v (F11), W^v = R. ✔
* **[S : C_S(M)] ≥ 4.** We have C_W(M) ≤ W ∩ C_P(MN) = W ∩ Z(P), and these are involutions, so C_W(M) ≤ R.
  Therefore [S : S∩C(M)] ≥ [W : W∩C(M)] = 4. ✔
* **m(G_v) = m(N), and every optimal pair of G_v lies in N.** Replace a commuting pair (B, E) by
  ((B∩N)W, (E∩N)W). This is still commuting because W ≤ Z(N). An exterior coordinate halves, but the opposite
  coordinate meets W inside C_W(x) = R and so gains a factor of at least 4. The gain is strict whenever either
  coordinate is exterior. So 𝒞(G_v) = 𝒞(N) and H_{G_v} = H_N. ✔
* **m(M) = m(D).** Replace a pair by ((B∩D)S, (E∩D)S). A line coordinate costs 2, and the opposite coordinate meets
  S inside C_S(x), which has index at least [W:R] = 4. A plane coordinate costs 4. Together with D it generates M,
  and S ≤ Z(D), so the opposite coordinate meets S inside C_S(M), which has index at least 4. ✔ Hence
  m(D) = m(M) = m(N) (the last equality by f).
* **𝒞(D) ⊆ 𝒞(M) ∩ 𝒞(N).** An optimal pair of D reaches the common maximum. In M and N it is a pair of mutual
  centralizers, so C_M(C) = C_N(C) = A and C_M(A) = C_N(A) = C. Also S = Ω₁Z(D) ≤ Z(D) ≤ K_D = C. ✔
* **H_M ∩ D = A and C = K_M S.** We have H_M D = M from H_M N = P. Since K_M ≤ C ≤ D, replacing (H_M, K_M) gives
  a pair of D of weight at least m(D). Its first coordinate is in 𝒞(D), so it is at most A, and it contains A.
  Hence H_M ∩ D = A, and the dual gives C = K_M S. Then [H_M:A] = [M:D] = 4, H_M/A ≅ M/D ≅ C₂², and
  [D,H_M] ≤ D ∩ H_M = A (both subgroups are normal in M). Since f(H_M) = H_N, [H_N:A] = 4. From `middle`,
  [H_N : H_N∩D] = 2, so [H_N∩D : A] = 2. ✔
* **H_M covers A in 𝒞(M).** A member X of 𝒞(M) with A < X < H_M has X/A of order 2, so X lies over a line v.
  Its dual is in C_M(A) = C ≤ D. That gives an optimal pair of G_v with an exterior coordinate, which contradicts
  the strict gain. ✔
* **H_N covers A in 𝒞(N).** 𝒞(X) is a finite modular lattice (F15), hence graded. Duality maps [A,H_X] onto
  [K_X,C], and the interval [C,A] equals 𝒞(D) in both lattices (interval lemma, F15; D ⊴ M, N and the weights
  are equal). So ℓ(𝒞(X)) = ℓ(𝒞(D)) + 2ℓ[A,H_X]. The lattice isomorphism induced by f gives ℓ[A,H_N] = ℓ[A,H_M] = 1. ✔

### §2 (no escape)
* The induction T_{i-1} ∈ 𝒞(D), T_{i-1} = ⟨K_M, S_0, …, S_{i-1}⟩ is correct. f(T_{i-1}) ∈ 𝒞(N), and
  A·f(T_{i-1}) ∈ [A, H_N] (because f(T_{i-1}) ≤ f(H_M) = H_N). If S_i ≤ D this join lies in D, so by the cover it
  equals A. Then T_i ∈ 𝒞(N) ∩ [C,A] = 𝒞(D). K_N ≤ C gives the generator description. ✔
* **At the first escape k:** A S_k = H_N. Dedekind gives H_N ∩ D = A(S_k ∩ D), so ℓ ∈ (S_k∩D)∖A exists, and
  e ∈ S_k∖D exists. The relation [S_k, S_j] = 1 for 1 ≤ j < k follows by transporting [S_{k-j}, S_0] = 1, where
  every intermediate iterate lies in D. ✔
* **The maps.** q is well defined because f(A) ≤ H_N, and injective because f⁻¹(H_N) ∩ D = H_M ∩ D = A. The map
  p identifies A with ℓA, and both cosets lie in 𝓘. For xA ∈ 𝓘, f(x) is an involution of N, so f(x)D ∈ {D, t²D},
  and eD = t²D. The element y ∈ {f(x), f(x)e} lies in D, satisfies y² = 1 (f(x) centralizes S_k ∋ e), and
  centralizes S_1, …, S_{k-1}. So yA ∈ 𝓘 and p(yA) = q(xA). The counts |𝓘| = |q(𝓘)| ≤ |p(𝓘)| < |𝓘| give the
  contradiction. ✔

### §3 (chain F_i)
* F_i = C_N(T_i) = C_D(T_i) ∈ 𝒞(D). This uses C_N(C) = A, C_N(f(T)) = f(C_M(T)), and the equality of the duals
  in D, M, N. ✔
* [F_{i-1}:F_i] = [A f(F_{i-1}) : A], and A f(F_{i-1}) ∈ [A, H_N] ⊆ 𝒞(N). So each step has index 1 or 4. The
  first n with F_n = F_{n+1} gives f(B) = B, and [A:F_i] = 4^i for i ≤ n. ✔

### §4 (terminal contradiction)
* **(1).** t²A ∉ D/A, so Sq(D/A) ⊊ Sq(N/A). ✔
* **n = 0.** Here f(A) = A and M/A = D/A × H_M/A (both factors normal, trivial intersection, product M). Since
  H_M/A has exponent 2, Sq(M/A) = Sq(D/A). This contradicts M/A ≅ N/A. ✔
* **n ≥ 1.**
  * D_i ∩ A = F_i, by induction using f⁻¹(A) ≤ H_M and H_M ∩ D = A.
  * [D_{i-1}:D_i] ≤ 4, and |D_i| = |F_i|[D_iA:A] (A ⊴ D). Together these give |D_i| = |D|/4^i and D_iA = D
    for i ≤ n.
  * g : D_{n-1} → N/A has kernel D_{n-1} ∩ f⁻¹(A). Its image f(D_{n-1}) ∩ A = F_n gives kernel f⁻¹(F_n) = B, so
    |image| = 4[D:A] = [N:A]. Hence g is **onto** N/A.
  * D_{n-1} = D_n F_{n-1} (Dedekind) and D_n ∩ F_{n-1} = B.
  * **(2).** The membership descriptions are right: F_n means the element and its inverse iterates of order 0..n
    lie in A, and D_n means they lie in D. The n-th inverse iterate of z ∈ F_{n-1} lies in f⁻¹(A) ≤ H_M. At each
    position [D,A] ≤ A, [D,H_M] ≤ A, A² ≤ A and H_M² ≤ A. So [x,z] ∈ F_n and z² ∈ F_n. ✔
  * Then (xz)² = x²·z^x z ∈ x²B, because [z,x] ∈ B, z² ∈ B and B ⊴ D_{n-1}. So Sq(N/A) ⊆ Sq(g(D_n)), and
    g(D_n) ≅ D_n/B ≅ D_nA/A = D/A. This contradicts (1). ✔

## 2. Citation audit
* **Cited:** F8, F11 (CASETREE, CLOSED-VERIFIED/ELEMENTARY); F15 CD basics, which include the interval lemma, the
  modular lattice and the duality (c4 H2.1/H2.3, referee accepted); the `Safe` path facts. The equalities
  m(G_v) = m(N), m(M) = m(D), q = 4 are re-derived inside §1 rather than imported. `L2/leaf_O1_yes.md` is quoted
  only for an idea, and that idea is re-proved in §2.
* **No do-not-cite item is used:** CJ1, the H2.10 remark, H8.4, C8, H4.3/H1.4, the r12 steps and the r8 class-3
  descent are all absent.
* No order bounds and no conditional results are used.

## 3. Remarks (non-blocking)
* For encoding, the split is simply: escape (§2), n = 0, n ≥ 1. §2 rules out escape for every i, so §3–4 need no
  further case split. The O1a–O1c list in §5 is optional and **not verified here**. In particular, its descent
  claims would need the overgroup rule spelled out.
* **O5.** The same §1 goes through with r = d = 1 if two changes are made. First, the strict gain in G_v is replaced
  by `hb` (b = 1), which puts every member of 𝒞(G_v) inside H_N ≤ N. Second, `hs` (s ≥ 2) gives
  [S:C_S(M)] ≥ 4, so the plane replacement in M is non-losing, and the line replacement (cost 2, gain at least 2) is
  non-losing as well. §§2–4 use only the §1 outputs. So the O5 claim looks correct too, but this review is scoped to
  leaf_O1.
* **Lean.** The proof needs F15, the graded-length identity for modular lattices, and finite iterated-preimage
  chains. These are heavy but standard. No minimality or descent call is required.

## Appendix: `g1.g`
See the result line appended below. If it is absent, the run exceeded the time limit; it is not needed for the
verdict, because F15 is already CLOSED-VERIFIED.

**Result:** `g1.g` completed: `G1 interval lemma: tests=447 failures=0`. There were only harmless syntax warnings about global variables. The interval lemma 𝒞(D) = 𝒞(X) ∩ [K_D, H_D] held in every case where m(D) = m(X).
