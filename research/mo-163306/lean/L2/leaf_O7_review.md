# Review of leaf_O7_draft.md (leaf O7: (r,d) = (1,1), b = 2, Common, s = 1)

**Verdict: NO_PROOF.** The leaf is not closed. The draft says so itself: "partial reduction, not a contradiction".
Most of the reduction it proves checks out (a few local repairs are listed below), but no `sorry` can be removed, and
no sub-branch of the skeleton's `leaf_O7` is fully closed without an extra order hypothesis that the skeleton does not
have.

## 1. Mechanical screen

`lean/L2/leaf_O7_gap.g` was re-run from the problem directory in GAP 4.16.1. All assertions passed.

- Section scan, `[groups, sections, escaping, sharp, rank1cyclic, escapedcyclic, controls]`:
  - order 16: `[9,72,45,45,3,3,0]`
  - order 32: `[44,690,462,380,16,13,0]`
  - order 64: `[256,7038,3870,2682,151,120,9]`
  - order 128 (CPU-capped prefix, 201 groups): `[201,2088,1179,925,248,148,37]`. The prefix length differs from the
    draft's run because of the time cap.
- Order-2048 product controls: 9 passed, 3 with matching bottom types.
- Aligned count models: 16 triples, 4 with equal counts (all with q = 0).
- Scalar-form triples: 448.
- Small-row quotients: 140 markings; surviving order-8 types `[8,2]` and `[8,5]`; 3906/42/126 matrix rows.
- Second-centre rows: 144. Cyclic norm rows: 10664.

These runs test local lemmas only: the double deficit, cyclic projection, the coset-count formula, the Pfaffian
test, and the norm valuation. None of them tests kernel isomorphism or minimality. That matches what the draft claims
for them.

## 2. Citations

Every external fact used is proved in CONTEXT.md, and none is on a do-not-cite list:

- c2 H2.5: C_P(D) ≤ N and C_M(D) = Z(D), for a minimum witness.
- c3 H8.3: Z_2(P) ≤ K ∩ N, for every witness.
- c4 H2.1: the CD product argument.
- r4: no witness has class(M) ≤ 2 with M′ elementary abelian.
- Lemma 10 (minimum-witness descent).
- Lemma A (involutions are even).

The draft does not cite c3 H8.4, CJ1, the r12 lemmas, or H4.3/H1.4.

**Descent form.** Several steps descend through R (or another subgroup J) using only one kernel isomorphism f with
f(J) = J, together with J = B(G_i) on the overgroups. That argument is mathematically valid: P/J is a smaller witness
because M/J ≅ N/J via f, and every G_i → G_j isomorphism preserves the characteristic B(G_i). It is **not**, however,
the skeleton's `descent` theorem, which needs a `Rule` that takes the same value on M and N. A Lean version needs a
variant of `descent` that takes an explicit f.

## 3. Step-by-step check (verified unless flagged)

**Setup.**
- z, z_v and the uniform fixed index: verified. B(G_i) = C_W(G_i) by c2 H2.5, and d = 1 forces C_W(G_i) = R.
- R = U ∩ W, [U:R] = 2 and S = UW: verified.
- m(G_i) = m by the W-replacement, H_{G_i} ∩ N = H_N, K_{G_i}W = K_N, b uniform, K_N = C × ⟨w⟩, and
  L = C_P(C) with |L| = 4h: verified.

**Second-centre obstruction.** Verified: e ≥ 2, and e = 2 implies f(Z) ≤ R and z ∈ f(R).
- *Repair (missing justification).* The step "Y^g ≤ Y⟨z⟩" is unjustified as written. It holds because
  y^g = ys with s ∈ S = UW, and [S,N] ≤ ⟨z⟩.
- With that repair, both consequences hold by single-iso descent:
  - dim R = 2 ⇒ e ≥ 3.
  - dim R = 3 with e = 2 ⇒ f(Z) = R ∩ f(R).

**Double deficit, cyclic projection, and the λ split.** Verified, including:
- λ = 2 ⇒ K_P = C, H_P = L and a = 1;
- λ = 4 ⇒ ν(K_P) = V, C ≤ K_P and |π(K_P)| = 2.

**Case I (a = 1).** Verified:
- j = 4, L ∩ M = H_M and K_M = CU.
- L is a witness, so L = P.
- The rule X ↦ K_X² descends, which gives C = R, K_M = U and K_N = W.
- δ ∈ {1,2}, N_2 = C_P(S) with Z(N_2) = S, and C_P(D) = Z(D).

*Ambiguity.* The draft says "in the strict case δ = 1, H_D = D". H_D = D follows only if [Z(D):S] = 2. If δ = 1 and
Z(D) = S, D is not a CD member. The e ≥ 3 argument assumes some y ∈ Z(D)∖S exists, so the statement should read
"if [Z(D):S] = 2, then δ = 1, H_D = D and e ≥ 3". The argument itself is correct.

**Case I with λ = 4: E_0/R is noncyclic and [P:H_P] ≥ 8.** Verified.
- The fixed-index-two prohibition, the H8.3 index-4 fact, the order-2 case (commuting actions, then
  [y,h]^{ρ_x(g)} = [y,g]^{ρ_x(h)}), the r_g-parity computation, and the valuation of the geometric sum are all correct.
- *Typo.* "y^{2^{s−1}} is central" should read "is **not** central": Z(P) = R and y^{2^{s−1}} ∉ R. That is what forces
  y^{2^s} ≠ 1 and some c_g ≡ 3 (mod 4). The argument that follows uses the corrected statement.

**Case II (a = 2).** Verified:
- λ = δ = 4 and ν(K_M) = V.
- The three optimal pairs in D.
- The coupled product: [K,C] = 1, X = KC = K_P U, C_P(X) = (H ∩ L)C and the index p.
- dim R ≥ 3 in Case II (single-iso descent).
- [T:U] ≥ 2, including the T = U argument via the k^{dt}/k^{td} comparison and H8.3.
- The p = 2, j = 4 variant.
- [M:H] ≥ 4.
- [H:K] ≥ p² and |P| = 16[M:H][H:K][T:U]|U| ≥ 2048p².

**Aligned intersection (p = 1 ⇒ K, C and K_P elementary).** Verified: (H_v*)′ = F′⟨z_v⟩, the coset count
1 + 1_{q=0} + 1_{q=r}, the bound |im q| ≤ 2, and the rank-one contradiction.
- *Minor slip.* The residual remark "Φ(F) ≤ R" only follows as Φ(F) ≤ Z(P). The repair is one more descent through
  the rule X ↦ Φ(H_X)², whose value Φ(F)² is common to M, N and every G_v. Only Φ(F) ∩ Z = 1 is used later, and that
  is proved correctly.

**Small-index exclusions.** Assertions 1 (b_0 = 2, p = 1) and 2 (b_0 = 2, p = 2, n = 4) are verified:
- T is elementary when j = 2.
- a_0 ∈ R, d² ∈ F, and D/F ≅ C2².
- ρ ≠ 0, and "[d,t] or t² acts as w".
- The γ3 index argument, using G ≤ Φ(F) and G ∩ Z = 1.
- The Pfaffian scalar test (Pf = φ(l)φ(z_v), so l ∉ Z), and the p = 2, j = 4, n = 4 brace contradiction.

**Aligned index four, and the last row (q_0 = 8, n = 1, b_0 = 4, |U| = 16).** Verified:
- The cyclic D/F operator count (dim B³T ≤ 1 against the plane Z) and the n = 1 class-2 exclusion via r4.
- The fourth-power lemma in Λ.
- The exclusion of each Q type: C8, Q8, D8, and C4×C2 (both sub-cases).
- For elementary Q: the mixed-product descent through [K_X, X, X], then G = [T,D] = γ3, G ∩ Z ≠ 1, and the final γ3
  descent.

The row enumeration is also correct. n = 2 is impossible because H/K = H/Z(H) cannot be cyclic. That leaves only the
(8,1,4,16) row when p = 1 and |P| ≤ 8192, and the (4,4,2,16) row when p = 2, which assertion 2 kills.

**Residual I at dim R = 2 (W ≤ N′ and U ≤ M′).** Verified.

## 4. Net status

**Proved** (modulo the local repairs above, none of which affects the conclusions):

- **O7 reduces to two branches.**
  - **I (a = 1):** P = L, all tops full, K_M = U, K_N = W, C = R, δ ∈ {1,2}, C_P(D) = Z(D). When λ = 4,
    R[K_P,P]/R is noncyclic and [P:H_P] ≥ 8.
  - **II (a = 2):** λ = δ = 4, dim R ≥ 3, [T:U] ≥ 2, [M:H] ≥ 4 and |P| ≥ 2048p², and **no Case II witness has
    |P| ≤ 8192**.
- This order bound closes nothing in the skeleton. The skeleton's `leaf_O7` carries no order hypothesis, and the
  |P| ≥ 8192 bound in CONTEXT (r11 Thm 18) is itself conditional.

**Not proved:** any contradiction in Case I (λ = 2 or 4), Case IIa (p = 1 and |P| ≥ 16384), or Case IIb (p ≥ 2 and
|P| ≥ 16384). The leaf stays OPEN.

**Lean note.** To formalise the reduction, the skeleton needs a single-isomorphism descent lemma. It would take an f
with f(J) = J and a characteristic overgroup rule, and conclude that P/J is a smaller witness.
