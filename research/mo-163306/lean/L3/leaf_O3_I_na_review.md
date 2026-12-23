# Review of `leaf_O3_I_na_draft.md` (adversarial verifier, L3)

**Verdict: ACCEPT.** The draft proves `leaf_O3_I_na`. The same argument also proves `leaf_O3_II_na`: neither
`full` nor `na` is used, because §5 derives `D D_* = M` itself. A few justifications are compressed or misstated.
I supply the one-line repairs below; none of them changes the structure. This is an informal closure. No Lean
was written.

Closed: **O3.I.na, O3.II.na**. Together with the verified O3.I.ab and O3.II.ab, this closes all of O3. In fact
§§1–5 close O3 directly from `Branch 2 1` and `H_P = ⊤`. No new open sub-branches.

## 1. Mechanical screen

* `leaf_O3_I_na_check.g` reran without error (about 50 s). Output: local tests `[8,4,0,0,0]`,
  `[16,20,0,12,0]` and `[32,172,112,148,0]`; sections `[8,2,2,2,0]`, `[16,3,3,2,0]` and `[32,31,24,20,7]`; mixed
  extensions with defects 1, 1 and 2; split models at order 512 (15 tight projections, 30 maxima, counts
  `[6,2,6,6,6]`, rank indices `[4,2]`) and order 1024 (9, 12, `[6,2,4,4,4]`, `[4,2]`). This matches §6, where 29 and
  24 are totals over orders 8–32. These scripts test the action calculus only, as the draft says.
* My own screen is `leaf_O3_I_na_review_check.g`, with output in `.out`. It enumerates every (P, M, N) with
  P/M ≅ C4, P/N ≅ C2² and MN = P at orders 32, 64 and 128: 32, 1,632 and 47,264 triples. On each it tests the §1
  local data, including the full CD weight bound over all subgroup classes, and then the §2 lemmas and the Q-rule
  equality.
  * **No triple satisfies the local data**, so this test is vacuous (0 failures).
  * This is forced: |S| = 16|R| ≥ 32 and S ≤ D, so a local configuration has |P| = 16|D| ≥ 512.
  * The only concrete instances are therefore the draft's own split models of order 512 and 1024. On those, §2
    and the label sets pass.

## 2. Hypotheses and citations

* §1 rederives the local data from `Branch 2 1` (minimality, MN = ⊤, safety W₀ = B(N) ≤ D, r = 2, d = 1) and
  `allP`. It does this exactly as in `L2/leaf_O3_review.md` O3.1/O3.4, which is CLOSED-VERIFIED material.
  * I checked it against the skeleton definitions: `r = log₂[B(N) : B(P)∩B(N)]`, and `d` is the line maximum of
    `log₂[B(N) : B(N)∩C(G)]`.
  * The weight bound |X||C_P(X)| ≤ |P||Z(P)| follows from H_P = P. The CD join of maximizers is a maximizer.
  * The orders give C_P(N) = Z(N) = R W₀ and C_P(M) = Z(M) = U ⊇ R, with U = R U₀ and |U| = |W| = 4|R|.
  * The squares of the centres of M, N and G_v all equal R², so descent gives R² = 1.
* Every descent uses `descent` with one intrinsic rule, the same for M, N and every G_v:
  * ℧₁(Z(·)) in §1;
  * ⟨𝓔(·)⟩ and Q(·) in §4;
  * K(·) = ⟨Λ(·)⟩ in §4.

  All four are isomorphism-invariant. Each has its common value in D and nontrivial when used.
* Nothing on a do-not-cite list is used. The round-12/13 order-8192 "O3" is unrelated, and the false r12
  Remark 9.1 is not used.

## 3. Step-by-step audit

**§2.**
* S = Z(D) = UW = C_P(D) and C_P(S) = D: U ∩ W ≤ Z(MN) = R, then apply the bound at D and at S. ✔
* [S : S^J] ≥ |J|: apply the bound at the preimage of J, since C_P(X) ⊇ S^J. ✔
* F₀ = (F∩D)S has |F₀| ≥ |F|. So 𝓔 has one maximum order on [D, P], with F∩S = S^J and [S : S^J] = |J| for every
  maximum. ✔
* The pointwise stabilizer of S^J in P/D is J. Odd elements are excluded by β ∈ S^T, because
  (t−1)²β = (t−1)ρ = 0. ✔
* §2(1): |(F∩X_I)S^I| = 2|F|/[S:S^I] = |F|, since [S:S^I] = 2 for I = ⟨t²⟩ or ⟨v⟩. ✔
* §2(2): if z ≠ ρ, then [uw, g] = [u, π₁g][w, π₂g] with independent scalars, so S^J = U^{π₁J}W^{π₂J}. ✔
* The common image ⟨z⟩: each image line is V- and t-fixed, hence lies in R, and the sum of two rank-one maps with
  distinct kernels and distinct images has rank 2. ✔
* *Repair 1.* "t acts on U with order four (it fixes W)" gives the wrong reason. The correct one: the bound at U
  gives |C_P(U)| ≤ |P|/4, so C_P(U) = M ∌ t². Also C_U(t) = R because P = M⟨t⟩. Rank(t−1) = 2 together with order
  4 then gives a single 3-block. ✔
* The exterior labels z ∈ Λ(M) (take h ∈ W moved by J; [F,h] = ⟨z⟩ ⊆ R ⊆ F) and ρ ∈ Λ(N) (take α) are correct. ✔

**§3 (mixed-only obstruction).**
* The counts give exterior maxima for both kernels or for neither. If neither has them, then L_D = L_M = L_N ⊇ S.
* A J of dimension ≥ 2 in the 3-dimensional T meets V, which would give a pure-line maximum by §2(1). So every
  nontrivial V-projection is a mixed line ⟨t²v⟩, and §2(2) forces z = ρ.
* The lifts give [L, g_v] ⊆ ⟨z⟩, using L ≤ F₀ and [as, g] = [s, g]. Their pairwise products lie in M and project
  onto V. So |B_M| ≥ 4|B_D|.
* In N, odd elements have rank 2 on U ≤ L. Even qualifiers act as I + φ with image ⟨ρ⟩ ⊆ ker φ′, so
  x⁻¹y ∈ B_D and x₀² acts trivially. Hence B_N ⊆ B_D⟨x₀⟩ and |B_N| ≤ 2|B_D|.
* B is intrinsic and f(L_M) = L_N, which gives the contradiction. ✔

**§4.**
* If no G_v has an exterior maximum, the counts give 𝓔(M) = 𝓔(N) = 𝓔(D) = 𝓔(G_v), and descent applies. So every
  G_v has one, every v is hit, and §3 applies. ✔
* Q(X) = Q(D): c ∈ C_X(F) projects into J by the stabilizer fact. With u ∈ F having the same projection,
  cu⁻¹ ∈ C_D(F₀) and (cu⁻¹)² = c². Descent then gives Q(D) = 1, hence C_D(F₀) = F₀. ✔
* Label sets, case "projection of h outside J": h moves some element of S^J ⊆ F. If z ≠ ρ, that element can be
  taken in U^J or in W^J, giving ρ or z. In M only z is possible, because V is trivial on U. In N only ρ, because
  N is trivial on W. ✔
* Label sets, case "projection in J", subcase where h moves F∩D: the commutator map F → F is a homomorphism, so we
  may take [u,h] = 1. Then hu⁻¹ ∈ D is an involution acting on F₀ with image ⟨q⟩, so q ∈ Λ(D). ✔
* Same case, subcase where h centralizes F∩D: hu⁻¹ ∈ C_D(F₀) = F₀, so h acts on F like some s ∈ S. If z ≠ ρ, J is
  a product, and the single line forces q ∈ {ρ, z} according to the projections, as claimed. ✔
* z ∈ K(N) would give K(M) ≤ K(N), equality by order, and K(G_v) = K(N) ∋ ρ, so descent applies. Hence
  z ∉ K(N). ✔

**§5 (local induction).**
* §§2–3 use only the local data and f, never the overgroup isomorphisms or minimality, so the least-order local
  counterexample is legitimate.
* (1) and §3 give ρ ∈ K(N), so z ≠ ρ by (2). Every v then occurs as a pure-line maximum, so M has involutions on
  all three lines. These lie in the even preimage for M/D_* ≅ C4, which forces DD_* = M and D/A ≅ C4.

*§5a.*
* x = f(w) ∉ D for some w ∈ W∖R, since f(R) ⊆ f(U) = W ≤ D. Then [x, N] = f([w, M]) = ⟨f(z)⟩ and [α, x] = ρ, so
  f(z) = ρ.
* y = f⁻¹(α) ∉ D, because [y, w] = z.
* If dA is even, f(d) ∈ t^{2k}D, so [y, d] ∈ ⟨z⟩.
* The swap identities and the projection to M/D_* (y, z ∈ D_*) are correct. They give n₁(yD) = n₁(xD) and
  n_z(D) = n_ρ(D).
* Equal involution counts in M and N then put all exterior involutions of M in the one coset yD, which contradicts
  the three lines. *Repair 2:* [x, D] ≤ ⟨ρ⟩ follows from [x, N] = ⟨f(z)⟩. ✔

*§5b.*
* f(S) ≤ D ⇔ [S, f(S)] = 1, which gives S_* ≤ D and so S, S_* ≤ A.
* The new data (M, D_*, D, f|) satisfies:
  * Z(M) = U, Z(D_*) = S_* and Z(D) = S, all elementary and in A, with |S| = |S_*| = 16|R| = 4|U|;
  * D_*/A ≅ V acts trivially on U and by the old action on W, so the fixed hyperplanes UC_W(v) are distinct and
    the scalar is the same z;
  * the weight bound holds because |M||U| = |P||R| and C_M ⊆ C_P.
* (1) holds through the pure-line maxima. The projection to D_*/A is reduction mod D.
* (2) holds because Λ(D) ⊆ Λ(N).
* The order is |P|/4, which contradicts leastness. ✔

## 4. Remarks

* The theorem is stronger than the leaf. Under `Branch 2 1` with H_P = P, it closes O3 for every kernel
  isomorphism f. The `split_O3` cases and the abelian/nonabelian split are not needed.
* Formalisation will need:
  * the CD-lattice fact that a join of maximizers is a maximizer;
  * the maximum-elementary machinery of §2;
  * the local induction of §5, stated as a separate theorem over all local configurations by strong induction on
    order.

  This is substantial but contains no further mathematics.
