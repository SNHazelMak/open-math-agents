# leaf_O5d_2 (L4b): PROVED by the uniform two-chain argument; the proof closes all of `leaf_O5`

**Status: PROVED (informal, complete, no residual sub-branch).**

This is an independent line-by-line re-verification and tightening of `lean/L4/leaf_O5d_2_draft.md`. That draft
was written before the L4 interruption and was never reviewed. It transfers `L3/leaf_O1_draft.md` §§1–4 (review
ACCEPT) to rank one. I re-derived every step from the Lean definitions in `Skeleton.lean`. The places where L4 was
terse are now written out; they are marked ★.

The proof derives `False` from
`c : w.Branch 1 1`, `hb : w.b = 1`, `plane : w.HM ⊔ w.N = ⊤`, `hs : 2 ≤ w.s`, `middle : w.imageN = 2`.
**The leaf hypothesis `h : O5.escaping w` is not used.** So the same proof closes `leaf_O5d_1` and `leaf_O5`
outright (see §6).

## 0. Reading the Lean hypotheses

`relIndex` convention: `H.relIndex K = [K : H ⊓ K]`.

| Lean | meaning |
|---|---|
| `D = M ⊓ N`, `U = B M`, `W = B N`, `R = B ⊤`, `SD = B D` | B(X) = Ω₁Z(X), the elementary-central subgroup, computed intrinsically |
| `c.full : M ⊔ N = ⊤` | M/D ≅ P/N ≅ C₂², N/D ≅ P/M ≅ C₄ (F3) |
| `c.safe : W ≤ D` | non-escaping |
| `c.rank : r = 1 ∧ d = 1` | d = max over lines of log₂[W : W ∩ C_P(G_v)] = 1 |
| `hb : b = 1` | b = max over lines of [H_{G_v} : H_{G_v} ∩ H_N]. Every index is ≥ 1, so **H_{G_v} ≤ H_N for every v** |
| `hs : 2 ≤ s` | s = log₂[S : S ∩ U]. Since U ≤ S (§1(b)), **[S : U] ≥ 4** |
| `middle : imageN = 2` | [H_N D : D] = 2 |
| `plane` | H_M N = P |
| `cdH X`, `cdK X` | H_X = the join of all maximal-weight subgroups of X (intrinsic CD weight \|Y\|·\|C_X(Y)\|), and K_X = C_X(H_X) |

Fix an isomorphism f : M → N (`w.iso`). Notation: S = SD, A = H_D, C = K_D, m(X) is the CD measure, 𝒞(X) is the
CD lattice, and for a line v of P/N, G_v is the intermediate group and H_v = M ∩ G_v.

**Facts cited** (all CLOSED, none on a do-not-cite list):
- F3: quotient types.
- F8: C_P(N) = Z(N).
- F10: U ≤ D.
- F15: the CD basics, namely
  - modular sublattice with joins = products, closed under conjugation and intersection;
  - H_X and K_X are characteristic;
  - duality Y ↦ C_X(Y) is an order-reversing involution on 𝒞(X);
  - (B, E) is a commuting pair with |B||E| = m(X) ⟺ B ∈ 𝒞(X) and E = C_X(B);
  - finite modular lattices are graded.

The interval lemma is re-proved in (e) in the form needed. Neither minimality nor descent is used.
(F8 and F10 themselves rest on F7, which is available on this path.)

## 1. CD inputs at rank one

**(a) Line gain: [W : C_W(y)] ≥ 2 for every y ∈ P ∖ N.**
1. Let v be a line. Every z ∈ Z(G_v) centralizes N, so Z(G_v) ≤ C_P(N) = Z(N) (F8).
2. Hence B(G_v) = W ∩ Z(G_v) = W ∩ C_P(G_v) =: W^v.
3. The G_v are pairwise isomorphic (`overIso`) and B is isomorphism-invariant, so |W^v| is independent of v (this is F11).
4. d = 1 gives some v with log₂[W:W^v] = 1, so [W:W^v] = 2 for **every** v.
5. If y ∉ N, then G_v := N⟨y⟩ is an intermediate group, and W ≤ Z(N). So C_W(y) = W^v and [W : C_W(y)] = 2. ✔

**(b) Plane gain: [S : C_S(M)] ≥ 4.**
1. U ≤ D (F10). U centralizes M ⊇ D and is elementary, so U ≤ S.
2. C_S(M) = S ∩ Z(M) is elementary and lies in M, so it is ≤ U. Hence C_S(M) = U.
3. Therefore [S : U] = 2^s ≥ 4 by `hs`. ✔

Also W ≤ S: W ≤ D (`safe`), W centralizes N ⊇ D, and W is elementary.

**(c) m(G_v) = m(N), and every member of 𝒞(G_v) lies in N.**
1. Let (B, E) be a commuting pair in G_v. Put B′ = (B∩N)W and E′ = (E∩N)W. These commute, because W ≤ Z(N).
2. W ∩ B ≤ C_W(E), so |B′| = |B∩N|·[W : W∩B] ≥ |B|·[W : C_W(E)] / [B : B∩N].
3. The same holds with B and E exchanged. ★ Hence
   |B′||E′| ≥ |B||E| · ([W:C_W(B)] / [B:B∩N]) · ([W:C_W(E)] / [E:E∩N]).
4. Each bracket is ≥ 1. Indeed [B:B∩N] ∈ {1, 2} since [G_v:N] = 2, and if it is 2 then B contains some y ∉ N, so
   [W:C_W(B)] ≥ [W:C_W(y)] ≥ 2 by (a).
5. So m(G_v) ≤ m(N) ≤ m(G_v).
6. By `hb`, every member of 𝒞(G_v) is ≤ H_{G_v} ≤ H_N ≤ N. ✔

**(d) m(M) = m(D), via the per-subgroup gain [S : C_S(Y)] ≥ [Y : Y∩D] for all Y ≤ M.**
1. The replacement (B, E) ↦ ((B∩D)S, (E∩D)S) is commuting, since S ≤ Z(D). By the computation of (c)(3) with
   (N, W) replaced by (D, S), it is non-losing once the per-subgroup gain holds.
2. The index [Y : Y∩D] = |YD/D| is 1, 2 or 4.
   - Index 2: Y contains y ∈ M∖D ⊆ P∖N. Then [S : C_S(Y)] ≥ [S : C_S(y)] ≥ [W : C_W(y)] ≥ 2, using W ≤ S and (a).
   - Index 4: YD = M, and D centralizes S, so C_S(Y) = C_S(M) = U. The index is ≥ 4 by (b).
3. Hence m(M) ≤ m(D) ≤ m(M).
4. Applying f gives m(N) = m(M). So **m(D) = m(M) = m(N) = m(G_v)**. ✔

**(e) 𝒞(D) ⊆ 𝒞(M) ∩ 𝒞(N), common duals, and the interval lemma.**
1. Let (Y, C_D(Y)) be optimal in D. It is a commuting pair in M of weight m(M), so it is optimal in M and
   C_M(Y) = C_D(Y). The same argument works in N.
2. Hence C, A ∈ 𝒞(M) ∩ 𝒞(N), with K_M, K_N ≤ C ≤ A ≤ H_M, H_N, and C_M(C) = C_N(C) = A, C_M(A) = C_N(A) = C.
3. S ≤ Z(D) ≤ K_D = C.
4. A and C are characteristic in D ⊴ M, N, so they are normal in M and N.
5. ★ Interval lemma, in the direction needed. If X ∈ {M, N} and Y ∈ 𝒞(X) with C ≤ Y ≤ A, then
   C_X(Y) ≤ C_X(C) = A ≤ D. So C_D(Y) = C_X(Y), and |Y||C_D(Y)| = m(X) = m(D), giving Y ∈ 𝒞(D).
   Thus 𝒞(X) ∩ [C, A] = 𝒞(D). ✔

**(f) The plane decomposition.**
1. By Dedekind with `plane`, M = H_M(M ∩ N) = H_M D.
2. Replace the optimal pair (H_M, K_M). Since K_M ≤ C ≤ D, the result is ((H_M∩D)S, K_M S). This is non-losing by
   (d), because the costs are 4 and 1.
3. So it is optimal in D, and (H_M∩D)S ∈ 𝒞(D), which gives (H_M∩D)S ≤ A.
4. Also A ≤ H_M ∩ D, so **H_M ∩ D = A** and **K_M S = C_D(A) = C**.
5. Then [H_M : A] = [M : D] = 4, and H_M/A ≅ M/D ≅ C₂².
6. [D, H_M] ≤ D ∩ H_M = A, since both are normal in M.
7. f(H_M) = H_N, so [H_N : A] = 4. With `middle`, [H_N : H_N∩D] = 2 and [H_N∩D : A] = 2. ✔

**(g) H_M covers A in 𝒞(M).**
1. Let X ∈ 𝒞(M) with A < X < H_M. Then X ∩ D = A and 1 < [X:A] < 4, so XD/D is a line of M/D ≅ P/N.
2. Hence X ≤ H_v ≤ G_v for the corresponding v.
3. C_M(X) ≤ C_M(A) = C ≤ D ≤ G_v. So (X, C_M(X)) is a commuting pair in G_v of weight m(M) = m(G_v), and X ∈ 𝒞(G_v).
4. By (c), X ≤ N. Then X ≤ D, contradicting X ∩ D = A < X. ✔

**(h) H_N covers A in 𝒞(N).**
1. For X ∈ {M, N}, 𝒞(X) is graded (F15).
2. Duality maps [A, H_X] anti-isomorphically onto [K_X, C], and [C, A]_{𝒞(X)} = 𝒞(D) by (e).
3. So ℓ(𝒞(X)) = ℓ(𝒞(D)) + 2ℓ[A, H_X].
4. f induces a lattice isomorphism 𝒞(M) ≅ 𝒞(N), so ℓ[A, H_N] = ℓ[A, H_M] = 1. ✔

From here on only (e)–(h), `middle` and F3 are used. **§§2–4 are word-for-word O1 §§2–4.** I re-checked each of
them below.

## 2. No escaping iterate

Put S₀ = S and T₀ = C = K_M S₀. While S_{i−1} ≤ D, put S_i = f(S_{i−1}) and T_i = C·f(T_{i−1}).

**Claim (induction).** If S_0, …, S_{i−1} ≤ D, then T_{i−1} = ⟨K_M, S₀, …, S_{i−1}⟩ ∈ 𝒞(D).
1. f(T_{i−1}) = ⟨K_N, S₁, …, S_i⟩ ∈ 𝒞(N), and f(T_{i−1}) ≤ f(H_M) = H_N.
2. So A·f(T_{i−1}) ∈ [A, H_N]_{𝒞(N)} = {A, H_N} by (h).
3. If S_i ≤ D, the join lies in D, and H_N ≰ D by `middle`. So the join is A.
4. Then T_i ∈ 𝒞(N) ∩ [C, A] = 𝒞(D), and T_i = ⟨K_M, S₀, …, S_i⟩ because K_N ≤ C.

**First escape k (S_k ≰ D).**
1. S_1, …, S_{k−1} ≤ T_{k−1} ≤ A and K_N ≤ A. So A·S_k = A·f(T_{k−1}) is not A, hence equals H_N.
2. S_k = f^k(S) is elementary abelian.
3. Pick e ∈ S_k ∖ D.
4. By Dedekind, H_N ∩ D = A(S_k ∩ D). Since this has index 2 over A, there is ℓ ∈ (S_k ∩ D) ∖ A.
5. For 1 ≤ j < k, [S_{k−j}, S₀] = 1 because S_{k−j} ≤ D and S ≤ Z(D). All arguments of f stay in D, so applying f^j
   gives **[S_k, S_j] = 1**.

**The counting contradiction.**
- Let 𝓘 = {xA : x ∈ D, x² = 1, x centralizes S₁, …, S_{k−1}}, a set of cosets.
- p : 𝓘 → N/H_N, xA ↦ xH_N.
  - It is well defined since A ≤ H_N.
  - A and ℓA are distinct members of 𝓘: ℓ² = 1, ℓ ∈ S_k centralizes the S_j, and ℓ ∈ H_N. They have the same image.
  - So |p(𝓘)| < |𝓘|.
- q : 𝓘 → N/H_N, xA ↦ f(x)H_N.
  - It is well defined since f(A) ≤ H_N.
  - It is injective, since f^{−1}(H_N) ∩ D = H_M ∩ D = A.
- **q(𝓘) ⊆ p(𝓘).** Let xA ∈ 𝓘.
  1. x ∈ D centralizes S₀ as well, so f(x) centralizes S₁, …, S_k, and f(x)² = 1.
  2. f(x)D has order ≤ 2 in N/D ≅ C₄, and eD is the unique involution there. So y ∈ {f(x), f(x)e} lies in D.
  3. y² = 1, because f(x) and e commute and both square to 1.
  4. y centralizes S₁, …, S_{k−1}, using [S_k, S_j] = 1.
  5. So yA ∈ 𝓘, and p(yA) = f(x)H_N since e ∈ H_N.
- Hence |𝓘| = |q(𝓘)| ≤ |p(𝓘)| < |𝓘|, a contradiction.

**So S_i ≤ D and T_i ∈ 𝒞(D) for all i.**

## 3. The F-chain has only index-4 drops

1. Put F₀ = A and F_i = A ∩ f(F_{i−1}).
2. Inductively F_i = C_D(T_i). Indeed C_N(T_i) = C_N(C) ∩ f(C_M(T_{i−1})) = A ∩ f(F_{i−1}), and the duals agree
   by (e). So F_i ∈ 𝒞(D).
3. The chain decreases (induction through f).
4. [F_{i−1} : F_i] = |A f(F_{i−1})| / |A|. Since f(F_{i−1}) ∈ 𝒞(N), we have A f(F_{i−1}) ∈ {A, H_N}, so the index is
   **1 or 4**.
5. Let n ≥ 0 be least with F_n = F_{n+1}, and put B = F_n. Then B ≤ f(B) with equal orders, so f(B) = B.
6. [A : F_i] = 4^i for i ≤ n.

## 4. Terminal contradiction

Write Sq(X) = {x² : x ∈ X} for the *set* of squares.

**(1)** |Sq(D/A)| < |Sq(N/A)|. Indeed D/A ≤ N/A, and t²A ∉ D/A for tD a generator of N/D ≅ C₄.

**n = 0.**
1. f(A) = A, so M/A ≅ N/A.
2. By (f), M/A = D/A × H_M/A: both are normal, they meet trivially, and their product is M.
3. H_M/A has exponent 2, so Sq(M/A) = Sq(D/A) × 1. This contradicts (1).

**n ≥ 1.**
1. Put D₀ = D and D_i = D ∩ f(D_{i−1}). This chain is decreasing.
2. D_i ∩ A = F_i. If x ∈ D_{i−1} and f(x) ∈ A, then x ∈ f^{−1}(A) ∩ D ≤ H_M ∩ D = A, so x ∈ F_{i−1}.
3. [D_{i−1} : D_i] ≤ [N : D] = 4.
4. Therefore |D|/4^i ≤ |D_i| = |F_i|·[D_iA : A] ≤ (|A|/4^i)[D : A] for i ≤ n. Equality holds throughout, so
   |D_i| = |D|/4^i and D_iA = D.
5. Define g : D_{n−1} → N/A, x ↦ f(x)A (a homomorphism, since A ⊴ N).
   - ker g = f^{−1}(A ∩ f(D_{n−1})) = f^{−1}(F_n) = B. ★ So B ⊴ D_{n−1}.
   - |im g| = |D_{n−1}|/|B| = 4[D:A] = [N:A], so **g is onto**.
6. D_n ∩ F_{n−1} = D_n ∩ A = B. Comparing orders gives D_{n−1} = D_n F_{n−1}.
7. **(2)** For x ∈ D_n and z ∈ F_{n−1}, [x, z] ∈ B and z² ∈ B.
   - Membership characterization: a ∈ F_n iff f^{−j}(a) ∈ A for 0 ≤ j ≤ n, and x ∈ D_n iff f^{−j}(x) ∈ D for 0 ≤ j ≤ n.
   - The iterates z_j = f^{−j}(z) lie in A for j < n, and z_n ∈ f^{−1}(A) ≤ H_M.
   - The x_j lie in D.
   - Hence [x_j, z_j] ∈ [D, A] ∪ [D, H_M] ⊆ A and z_j² ∈ A for all j ≤ n, using A ⊴ D, [D, H_M] ≤ A and exp(H_M/A) = 2.
8. ★ (xz)² = x²·(z^x z) = x²·z[z,x]z = x²·z²·([z,x])^z ∈ x²B, using (2) and B ⊴ D_{n−1}.
   Hence g(xz)² = g(x)².
9. Every element of N/A is g(x)g(z) with x ∈ D_n and z ∈ F_{n−1}. So Sq(N/A) ⊆ Sq(g(D_n)).
10. g(D_n) ≅ D_n/B = D_n/(D_n ∩ A) ≅ D_nA/A = D/A. This contradicts (1). ∎

## 5. Mechanical screen

The rank-one specific steps are T1 (the replacement inequality of (c)/(d)), T2 (global (d) hypotheses ⇒ m(M) = m(D),
and, under the plane, H_M ∩ D = H_D and K_D = K_M S), and T3 (the index-2 gain of (c)). They come from
`L4/leaf_O5d_2_check.g`, which covered orders 16 and 32 with 0 failures (T1: 1298 tests, T2: 7 plane cases, T3: 50).
Order 64, which L4 could not finish in one 580 s run, is split here into `o5d2_check64{a,b,c}.g` (ids 1–90, 91–180,
181–267). The results are in `o5d2_check64*.out` and summarized in the table below.

The rank-independent §§2–4 were screened by `L3/leaf_O1_tests.g` (orders 16/32/64: 0/32/264 markings, 224
escapes, 712 positive chains, 0 failures). The full hypothesis set has no small model (c4 H2.6: |P| ≥ 2¹⁶), so
only the local implications are testable.

RESULTS64 (filled in below)

## 6. Consequences for the tree and for Lean

- **`leaf_O5d_2` is CLOSED.** The proof never uses `h`, so it is literally a proof of `leaf_O5`. It therefore also
  closes `leaf_O5d_1`, and makes `split_O5`, O5a–c unnecessary for this branch, though they remain harmless.
- **Recommended Lean encoding.** Factor the shared tail as one lemma and prove the two §1 front ends separately:
  - **`PlaneTail`** has hypotheses
    - an iso f : M ≃* N;
    - M/D ≅ C₂², N/D ≅ C₄;
    - 𝒞-data (e)–(h): H_M ∩ D = A, [D, H_M] ≤ A, exponent 2 on H_M/A, f(H_M) = H_N, f(A) ≤ H_N;
    - the covers of (g)/(h) in the form "every 𝒞(N)-member Y with A ≤ Y ≤ H_N is A or H_N";
    - [H_N∩D : A] = 2;
    - the interval lemma.

    Its conclusion is False.
  - **`front_O1`** (rank 2, plane gain from W) and **`front_O5`** (rank 1, plane gain from `hs`, line containment
    from `hb`) each produce the `PlaneTail` hypotheses.
  - `leaf_O1`, `leaf_O5` and, trivially, all O5 sub-leaves then follow.
- **Non-math Lean debt:** F15 (CD lattice, duality, modularity ⇒ gradedness, lattice transport under ≃*); product
  orders |XY| = |X||Y|/|X∩Y|; invariance of |Sq| under isomorphism; inverse-iterate membership for F_i and D_i.
- **Transfer to siblings.** The argument is specific to plane transport with `middle = 2`. It applies verbatim to
  O1 (already CLOSED informally). It says nothing about the O2/O3/O4/O6/O7 leaves, whose (e)–(h) inputs fail (no
  `plane`, or `imageN = 4`).
