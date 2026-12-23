# c4 / test2 — H1 "second elementary-centre barrier" (deep researcher)

Notation: P is a putative witness, N ⊴ P with P/N ≅ C2², and G_1, G_2, G_3 are the three groups strictly
between N and P. D = M ∩ N and K = MΦ(P). Define:

- B(X) = Ω1(Z(X)); W = B(N), U = B(M), R = B(P).
- SR(X, R) = the preimage in X of Ω1 Z(X/R), and S(X) = SR(X, B(X)).
- The **Ω-upper tower** R_0(X) = 1, R_k(X) = SR(X, R_{k-1}(X)). Each R_k is characteristic, R_k(X) ≤ Z_k(X), and the tower
  reaches X.
- r = dim W/R and d = dim W/W^v (c3 H5 notation, non-escaping branch).

Scripts: `lib.g` (Lemma tests, tower), `mark.g` (M≅N markings), `runN.g`, `runMark.g`, `runNM.g` (near-miss files).
Outputs: `runN.out`, `runMark.out`, `runNM.out`, `mark_pat.txt`.

## PROVED

**Lemma 1 (all finite groups; no witness hypothesis).**
- **Hypotheses.**
  - N ⊴ P with P/N ≅ C2², and T ≤ R are normal subgroups of P with [R,P]R² ≤ T. R ≤ N is *not* needed.
  - x ∈ G_1\N and y ∈ G_2\N satisfy x², y² ∈ R and [x,N], [y,N] ≤ R.
  - Some z ∈ G_3\N has z² ∈ R.
- **Conclusion.** Modulo T, c = [x,y] is a central involution of P, and x, y ∈ Z_2(P/T), i.e. [[x,P],P] ≤ T.
- **Proof.** Work modulo T, where R is central and elementary.
  1. n ↦ [n,x] is a homomorphism N → R. Hence n^{xy} = n[n,x][n,y] = n^{yx}, so c centralizes N.
  2. Since x² is central, 1 = [x²,y] = c^x c, so x inverts c. Likewise y inverts c.
  3. Write z = xyn with n ∈ N. Then c^z = c, and [x,z] = s c with s = [x,n] ∈ R.
  4. Since z² is central, z inverts [x,z]. So sc = (sc)^{-1}, which gives c² = s^{-2} = 1.
  5. Therefore c is inverted, i.e. fixed, by x and y, and centralized by N, so c is central in P = N⟨x,y⟩. Since [x,N] ≤ R and [x,y] = c, the commutators of x with all of P are central. ∎

**Lemma 2 (all-or-none; all finite groups).**
- **Setup.** R ⊴ P with R ≤ N, S_v = SR(G_v, R), and A = the preimage of Ω1 Z(N/R).
- **Claim.** S_v ∩ N ≤ A for every v. If x ∈ S_1\N, then [A,x] ≤ R, so S_1 = A⟨x⟩ and |S_1| = 2|A| > |S_w| for every non-escaping S_w.
- **Consequence.** If |S_1| = |S_2| = |S_3|, then either all three S_v escape N or none does. If all escape, S_v ∩ N = A for every v.

**Brace lemma (every witness; this is c3 H8.3, accepted).** {x : [[x,P],P] ≤ γ3(N)} ≤ N, and in particular Z_2(P) ≤ K ∩ N.
- **Higher form (minimum witness; noted as valid in the c3 referee audit).** Z_i(P) ≤ N for 1 ≤ i ≤ class(N) − 1.

**Theorem 3 (every witness).**
- **Statement.** Let ρ be an isomorphism-invariant characteristic-subgroup rule with ρ(G_1) = ρ(G_2) = ρ(G_3) =: R ≤ N, and suppose [R,P]R² ≤ γ3(N). Then SR(G_v, R) ≤ N for all three v.
- **Proof.**
  1. R is normal in G_1G_2 = P.
  2. |SR(G_v, R)| is an isomorphism invariant, because any isomorphism G_v → G_w maps ρ(G_v) = R to ρ(G_w) = R. Lemma 2 then gives all-or-none.
  3. If all three escape, the escaping elements satisfy the hypotheses of Lemma 1 with T = [R,P]R². This includes the z-hypothesis, because S_3 also escapes.
  4. Lemma 1 then gives an element outside N that is second-central modulo T ≤ γ3(N), which contradicts the brace lemma. ∎

**Corollary 4 (every witness): if B(G_1) = B(G_2) = B(G_3) = R, then S(G_v) ≤ N for all v.**
- **Proof.** Here T = 1, since R is central and elementary.
- **Where it applies.**
  - The escaping-W branch: c2 H2.6 gives B(G_v) = R.
  - The non-escaping branch with d = r, i.e. (r,d) ∈ {(1,1), (2,2)}. There C_P(N) = Z(N) (every witness, CONTEXT) gives B(G_v) = W^v, and d = r means W^v = R.
- **Consequence.** In particular it covers every witness with |W:R| = 2.
- **Not covered.** The non-escaping (r,d) = (2,1) branch, where the B(G_v) are three distinct index-2 overgroups of R in W.

**Theorem 5 (tower descent).**
- **Every-witness form.** Suppose R_j(G_1) = R_j(G_2) = R_j(G_3) =: R_j ≤ N for all j ≤ k, and [R_k,P]R_k² ≤ γ3(N). Then R_{k+1}(G_v) ≤ N for all v. This is Theorem 3 with ρ = R_k.
- **Minimum-witness form.** If R_1, …, R_k are common and contained in N, and k ≤ class(N) − 2, then R_{k+1}(G_v) ≤ N for all v. No hypothesis on T is needed.
- **Proof of the minimum-witness form.**
  1. [R_j, G_v] ≤ R_{j-1} for each v, so [R_j, P] = [R_j, G_1G_2] ≤ R_{j-1}. Hence R_j ≤ Z_j(P).
  2. Use Lemma 2 with R = R_k: the sizes are isomorphism-invariant, so the escape is all-or-none.
  3. If all three escape, apply Lemma 1 with R = R_k and T = R_{k-1}. This is valid because [R_k,P]R_k² ≤ R_{k-1}.
  4. Lemma 1 gives an exterior x with [[x,P],P] ≤ R_{k-1} ≤ Z_{k-1}(P), so x ∈ Z_{k+1}(P)\N.
  5. This contradicts the higher brace when k + 1 ≤ class(N) − 1. ∎
- **Consequence (minimum witness).** Let k_0 be the last level up to which the tower is common and inside N. Either k_0 ≥ class(N) − 1, or the tower *diverges strictly inside N* at level k_0 + 1: the subgroups R_{k_0+1}(G_v) are all ≤ N but are not all equal. The tower must leave N eventually, because R_k(G_v) → G_v.

## COMPUTED

All screens are cumulative over our own runs, and every VIOL counter was 0. Here "allesc" counts the cases where Lemma 1's hypotheses hold nonvacuously.

**Local implications of Lemmas 1 and 2, over all N with P/N ≅ C2², ignoring M (`runN.out`):**

| Order | Coverage | Lemma 1 with T=1, R=B(P)∩N | Lemma 1 with T=γ3(N) | Tower level k>1 | Mixed escapes |
|---|---|---|---|---|---|
| 16 | complete | 27 cases, 23 allesc | — | 5 cases, 2 allesc | 0 |
| 32 | complete | 373 cases, 305 allesc | — | 111 cases, 81 allesc | 0 |
| 64 | complete | 4601 cases, 3599 allesc | 184 cases, 160 allesc | 2038 cases, 1496 allesc | 0 |
| 128 | SmallGroup ids 1–1177 (480 s cap); cumulative totals over orders 16–128 | 16863 cases, 10264 allesc | 682 cases, 160 allesc | 11658 cases, 7395 allesc | 0 |

- At order 64, all equal-size triples satisfied all-or-none (3679 for L1, 1529 for the tower).
- The c4/reflect stage independently screened the same H1 implication at orders 16–128 (complete) and 256 (partial), also with 0 violations.

**M ≅ N Case-2 markings at orders 64 and 128 (1628 markings; `runMark.out`, `mark_pat.txt`):**
- iso3 is false in every marking, as expected.
- No mixed-S violation occurred.
- The tower patterns observed are:
  - (escape levels [2,2,2], divergence 0, B(G_v) = R): S(G_v) escapes N in all three directions. h83 is false in all of these, so Corollary 4 is consistent.
  - Escape at level 3 with divergence at level 1 or 2.
  - Mixed escape levels such as [2,3,3] or [3,2,3] with divergence at level 2, where the |S_v| differ.
- No marking had a tower that stayed common beyond level 2.

**Named near-misses (`runNM.out`; all N with the three G cheaply matched, or with an M cheaply matched to N):**

| Name | |P| | B(G_v) = R? | Tower | Note |
|---|---|---|---|---|
| cand_128_1621 | 2048 | yes | escape [3,3,3] or [4,5,5], diverges at level 2 | 1621 and Q256 behave alike |
| cand_Q256 | 4096 | yes | escape [3,3,3] or [4,5,5], diverges at level 2 | |
| cand_256_53064 | 4096 | yes | escape [3,3,3] or [4,5,5], diverges at level 2 | |
| cand_R53066 | 4096 | yes, for all 28 cheaply G-matched N | escape [2,2,2]: all three S(G_v) escape N | Corollary 4 + H8.3 forbid this for any witness, so H1 alone excludes every placement of a matching M there |
| cand_stem | 4096 | yes, for the G-matched N | escape [2,3,3] or [3,3,2] | the sizes \|S(G_v)\| differ (Lemma 2), so S separates the three overgroups |

- For cand_stem, where M is cheaply matched, the |B(G_v)| are [8,16,8] (|W:R| = 2), so the B(G_v) already separate the overgroups there.
- Lemma-1 tower checks on these files: 274 cases, 0 violations.

## CONJECTURED

- **C1 (would extend Theorem 3 to the open branch).** In the (r,d) = (2,1) branch there is a characteristic rule ρ ≤ B with ρ(G_v) = R for all v. Candidates are Ω1Z(G_v) ∩ Φ(G_v) and Ω1Z(G_v) ∩ G_v′. If such a rule exists, Corollary 4 extends to every non-escaping minimum witness. *Untested on witnesses* (none exist at small orders).
- **C2 (global closure).** If a minimum witness always had a tower common up to level class(N) − 1, Theorem 5 plus one more step would close the problem.
  - The data argue *against* this route. Every marking and every near-miss diverges at level ≤ 2, and divergence is exactly what an isomorphism can hide, since R_k(G_v) is intrinsic but different subgroups of P.

## DEAD_END

- **Global disproof via the tower.** The descent stops at the first level where R_k(G_v) differ as subgroups of P.
  - Theorems 3 and 5 only constrain the *common* part of the tower. At the first divergence level they give nothing: Lemma 2 needs the common R, and Lemma 1 needs exterior elements relative to the same R.
  - All recorded markings and near-misses diverge at level 1 or 2, so this is the generic behaviour, not a corner case.
- **(2,1) non-escaping branch.**
  - Lemma 1 with R = W, T = [W,P] ≤ R gives exterior elements in Z_3(P). That contradicts the higher brace only when class(N) ≥ 4, a minimum witness.
  - All-or-none for S(G_v) is not available there, because the B(G_v) differ.
  - This branch remains open.

## WITNESS

None. No candidate was constructed: the track is disproof-only, so `evolve\evaluate.ps1` was not needed.
