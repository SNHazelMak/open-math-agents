# Review of r8_no/draft_1.md (verifier, round 8)

**Verdict: no_proof.** The draft does not claim the main result. It claims partial results only, and I found no false statement in them. Every numbered lemma and theorem was checked line by line, and the checked partial results are listed at the end.

## Mechanical screen (STEP 0, run before reading the prose)

1. **Generator scripts.** I re-ran all eight `.g` files in `r8_no` (common, faithful, index2, local, models, screen, threshold, trivial) from `research\mo-163306`, each with a `timeout 600`. Outputs are in `r8_no\vrun\*.out`. All eight exit with code 0 and print their `... complete` line. Every count line matches the committed `.out` files exactly. The scripts use `Assert(0, ...)`, so a failed assertion would have stopped a run before its completion line. The only extra output is the benign `Candidate` syntax warning from `Read("evolve/evaluate.g")`, as the draft says.
2. **Evaluator.** No `.g` file in `r8_no` defines `Candidate()`, and the draft proposes no witness. So `evaluate.ps1` had no file to score.
3. **Independent lemma test** (`vrun\vtest.g`, `vtest2.g`, `vtest3.g`). This is new code written by the verifier. It covers every Case-2 marking (P, M, N) with P/M ≅ C4, P/N ≅ C2², MN = P and d(P) ≥ 3. It does **not** require M ≅ N, so it tests only the parts of the lemmas that do not use the witness hypotheses. The run cap was 24 markings per group. It also ran group-level tests on every group.
   - Checks: Lemma 1 (A_v = F⟨[N,u_v]⟩); the Φ(M) and Φ(N) formulas of Lemma 4; d(G_v) = 1 + d(N) − dim⟨s(v)⟩ and the s(v+w) rule under trivial action; Lemma 3 (X = HF, [D,M] = J, the B₀ bounds, c² ∈ B₀) under its guards; the Lemma 5 root bijection count; Lemma 7 ([X,H] ≤ Φ(H)) and Lemma 8 (the identity for L) when d(H) = 2, plus the full Lemma 7 when Φ(H) = Φ(F); the Lemma 14 image/kernel dichotomy and its bounds; Lemma 16 (ker r ⇔ n-th root, and the formula |(G_v/A_v)[n]| = 2|B/nB| / |⟨d_v, r_v⟩|); Lemma 12 (all three parts, on every maximal subgroup); the Lemma 9 nonabelian step.
   - Coverage: complete at orders 16 and 32, and IDs 1–219 at order 64, before the CPU cap. Tests run there: L1 4680, L4 formulas 1560 + 1560, L4_dG 939, L5_count 174, L12 1954/36/1171, L14 294, L16 606 + 606.
   - **No failures.** A follow-up order 128/256 sample run (`vtest3`) hit the 330 s wall cap inside its first heavy groups and produced no data. So my own independent test does **not** cover orders 128–256. Coverage there comes only from the generator's sampled scripts, which I reproduced.
   - The guarded configurations of Lemmas 2, 9–11, 13, 15, 17, 18 and Proposition 19 need M ≅ N and isomorphic overgroups, so no small group realizes them (there is no witness of order ≤ 512). They were checked by reading only.

**Result of the screen:** no mechanical failure.

## Line-by-line check

- **Lemma 1.** Correct. If B = N/F is abelian and normal with cyclic quotient G_v/N, then (G_v/F)' = [B, u_v]. The images have equal orders, which gives the trivial-or-faithful dichotomy.
- **Lemma 2.** Correct.
  - R is monotone, so R(P) = R(N) gives a common descent.
  - Class-2 power formula: for k ≥ 2, binom(2^k, 2) is even. The line case fails the c_k counts. The minimality of k forces k = 2.
  - I(N) = 2I(D) uses Lemma A and K ∩ N = D × ⟨z⟩. Then 3 | I(D), and the common subgroup Ω₁(D)' follows. (Alternatively, z is a central involution of P outside D, which contradicts the known Ω₁(Z(P)) ≤ D.)
- **Lemma 3.** Correct.
  - P/F has class ≤ 2, so |X/F| ≤ 2.
  - [D,M] = J by the central-by-Klein argument.
  - Modulo B₀, F is central elementary in N, and conjugation fixes commutators and squares. This gives the three B₀ bounds.
  - The Ω₁ descent gives an involution in cJ, hence c² ∈ B₀. Then [c,M] ≤ B₀ would force R(P) ≤ R(N).
- **Lemma 4.** Correct.
  - s(v) is well defined modulo Φ(N), not modulo F, so it does not use raw-b_v lift independence. The formula for d(G_v) holds.
  - If all s(v) = 0, then Φ(P) = Φ(N) ⊇ Φ(M), which contradicts P/M ≅ C4.
  - Recomputed: [x²,y] ≡ a and [y²,x] ≡ b (mod B₀).
  - Rank-one case: s(y) ≠ 0 supplies independence. The independence is basis-invariant via s(v+w) = s(v) + s(w) + c.
  - Comparing d(M) = e − 1 with d(N) = e + 1 − dim⟨F/J, t⁴⟩ gives t⁴ ∉ FΦ(D), both lines disjoint from 2E, and the split complements are isomorphic.
- **Lemma 5 / Theorem 6.** Correct.
  - n ≥ 4 follows from t⁴ ∉ FΦ(D).
  - The image of the n-torsion has order 2, and M/H ≅ N/F together with D/H ≅ D/F gives exactly one line.
  - Odd roots are excluded, and the even cosets are matched by a root in t²D.
  - u^n ∈ Φ(D), so u^n ∈ F ⟺ u^n ∈ H.
  - The left-hand side of the count is intrinsic because A_v = F, but exactly one right-hand side is nonzero. **This excludes the whole trivial-action branch.** It strengthens the round-7 result d(M') ≥ 4 and uses no raw-b_v lift independence.
- **Lemma 7.** Correct. The 2-subgroups of GL₂(2) are abelian. U/T is elementary abelian. v ↦ c_vU is a linear surjection onto X/U. S_v = T⟨c_v²⟩, and the equality case gives a Φ(Y') descent.
- **Lemma 8.** Correct. L = Φ(T)[T,X] is intrinsic in both kernels. W_v = L⟨c_v⁴⟩. (Wording slip: see issue 1.)
- **Lemma 9.** Correct.
  - Nonabelian case: the fixed vector k, then [T,M] = ⟨k²[h,k]⟩ = H', so k² = 1 and |T| = 4. Since |[T,P]| ≤ 2, H' = F'. The two alternatives for A_v' both descend.
  - Abelian case: H ≅ C4². If [T,P] ≠ 1, then [T,M] = [T,N] = [T,P], and the groups [S_v, G_v] descend.
- **Lemma 10.** Correct.
  - [U,P] ≤ T, [U,X] = 1 and X/T abelian.
  - Counting gives |Ω₁(U)/T| = 16/|J| ≥ 4, hence J = T.
  - The identity [u_v²,t] = c_v²[c_v,u_v] ∈ F holds.
- **Theorem 11.** Correct. b_Y is alternating bilinear on Y/Φ(Y). The isotropic hyperplane gives rank ≤ 2 for every functional, and on the M side this holds by transport. The 2×2 block argument forces w = 0, and then a nonsingular block appears.
- **Lemma 12.** Correct, and confirmed by the group-level test above.
- **Theorem 13.** Correct.
  - J = B_H B_F = Φ(U), and U/B_H ≅ C4 × C2.
  - O = Ω₁(U) lies in J.
  - Both A_v alternatives descend, unless O ⊄ B_F, B_H. In that case Lemma 12 gives a common W, so Φ(J) = 1.
  - J = ⟨h², z, z^h⟩ has order 8. Then U' ≤ L is central, so J ≤ Z(U) and H is abelian, which contradicts C2³ ≤ H.
- **Lemma 14 / Theorem 15.** Correct.
  - Additivity of δ_v. Common image or common kernel. The bounds via K₀.
  - In the distinct-image case: F/J is cyclic, Φ(A_v) = B_F⟨h_v²⟩, H/L ≅ Q8, and the Aut(Q8) argument applies (a 2-subgroup of S4 has order ≤ 8, so its derived group has order ≤ 2).
- **Lemma 16.** Correct.
  - r and d are linear.
  - ker r is exactly the line carrying the n-th roots. I verified the "subtract an n-torsion element" step, including n = 2.
  - The torsion formula holds, the denominators are all 2, and exactly one direction y has d_y = 0.
- **Lemma 17 / Theorem 18.** Correct.
  - A_y ≤ Φ(N) is central elementary modulo R(N). So R(G_y) = R(N), and R(M) = R(N) because P = ∪ G_v.
  - With R = 1, the computation [u_xu_y, t] = c_x[c_x,u_y]c_y makes c_x central, so R(P) = 1.
  - The class-2 argument of Lemma 2 then applies; it uses no action hypothesis.
- **Proposition 19.** Correct as stated (conditional). The Z_v counts 2b·2 = b·4 force exactly two odd directions. Under the common-intersection hypothesis, n ≥ 8 is contradicted.

## Issues

1. **(minor, Lemma 8, sentence "Then Ω₁(S_v)=Ω₁(T) on all lines and descent by Y↦Ω₁(Φ(Y')) is impossible").** This is logically inverted. The descent **is available** (Ω₁(T) ≠ 1 is common to M, N and every G_v), and that contradicts minimality. The mathematics is fine.
2. **(minor, Part II preamble / Theorem 13).** The base cases depend on earlier-round exclusions: |M'| ≥ 16 (r6) and cyclic M' (r5 Theorem 8). Descents can shrink |H| below 16, and then the quotient is a witness that contradicts those global results. This should be said explicitly instead of only "ranks remain two".
3. **(minor, Lemma 2).** The final contradiction could cite the known Ω₁(Z(P)) ≤ D directly, because z is a central involution in N∖M ⊆ N∖D. The given argument is also correct.
4. **(minor, Lemma 17).** "For F = 1 existence is automatic" is vacuous, since N is nonabelian in any witness. Harmless.
5. **(scope, not an error).** Theorem 6 is new and stronger than the round-7 status (d(M') ≥ 4). Theorem 18 (M' = N' at every rank) and Theorems 11, 13 and 15 are partial. The draft correctly states what is left open: faithful action with 1 ≠ J < H and d(H) ≥ 3, or d(H) = 2 with unequal Frattini subgroups, [H:J] ≥ 4 and larger image sizes (or the common-image configuration). The main question is not settled.
6. **(coverage).** The test scripts sample orders 128–512 and do not cover them exhaustively. My own independent test covers orders 16, 32 and 64 (IDs 1–219) only. None of the scripts can reach the witness-guarded hypotheses. This is correctly disclosed in the draft.
