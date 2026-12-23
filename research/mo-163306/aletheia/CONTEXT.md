# mo-163306 context for the Aletheia proof loop

## Problem (MathOverflow 163306)
P is a finite 2-group with normal subgroups M ≅ N (abstractly isomorphic), P/M ≅ C4 and P/N ≅ C2×C2. Let
G1, G2, G3 be the three subgroups strictly between N and P (the maximal subgroups containing N). **Can G1 ≅ G2 ≅ G3
all hold?** The Lean target is existential: either an explicit witness (answer YES) or a proof that no such P exists
(answer NO).

## Proved facts (from this project; re-verify them before relying on them)
Notation: Φ = Φ(P), D = M ∩ N, K = K_M = MΦ(P).
- N ⊇ Φ(P), because P/N is elementary abelian. M ⊇ P' and M ⊇ P⁴. K is the unique maximal subgroup containing M,
  and K/M is the subgroup of order 2 in P/M.
- **Counting identity.** P = G1 ∪ G2 ∪ G3 with Gi ∩ Gj = N for i ≠ j. Hence for any element-count statistic c
  (for example c(X) = #{x ∈ X : x^(2^k) = 1}): c(G1) + c(G2) + c(G3) = c(P) + 2c(N). Similarly for subgroups H,
  counting only those H that are not supplements of N.
- **Lemma A.** Every involution of P lies in K. Proof: if x ∉ K, then xM generates P/M ≅ C4, so x has order ≥ 4.
  More precisely, for x ∉ K: x² ∈ K∖M and x⁴ ∈ M.
- **Case split.** Since |M| = |N| and M ≠ N, [MN : N] ∈ {2, 4}. P/D embeds subdirectly in C4 × C2².
  - Case 1: |P : D| = 8. Then P/D ≅ C4×C2, N/D = Φ(P/D) has order 2, M/D has order 2, MN = K is one of the Gi
    (say G1 = K), and G2, G3 contain N but not M. Lemma A and the counting identity give c₁(N) = c₁(P), so every
    involution of P lies in N, and by M ≅ N also in M, hence in D.
  - Case 2: |P : D| = 16. Then P/D ≅ C4×C2², MN = P, M/D ≅ C2² (= preimage of 0×C2²), N/D ≅ C4 (= preimage of
    C4×0), K/D = 2C4×C2², and the Gi are the preimages of C4×L for the three lines L ≤ C2²; K is not among them.
- Rickard (MO comment): the isomorphism M → N is not induced by any automorphism of P.
- Abelian P is impossible. Direct factors C_{2^k} reduce away by Krull–Schmidt.

## Round 1 results (proved and verified; see r1_no/draft_1.md and r1_no/review_1.md)
- **Theorem 4: Case 1 is impossible.** Assume π(K) = π(G), where π is the element-order profile. Then
  π(K∖N) = π(G∖N), and M∖D ⊆ K∖N with π(M∖D) = π(N∖D). Take x of minimal order n in G∖N. Then x² ∈ N∖D has order
  n/2, so some element of M∖D ⊆ K∖N has order n/2, and by π(K∖N) = π(G∖N) so does some element of G∖N, a
  contradiction. Consequently any witness is Case 2, and **d(P) ≥ 3**.
- Case 2 lemmas: Φ(P)D = K∩N. The minimal order 2^m outside N is attained only in K (even cosets), and minimal-order
  counts agree across the three pieces G_i∖N.
- (A) E = {x : x^(2^m) = 1} is not a subgroup, so K is non-abelian. This also kills class ≤ 2 when exp(K') | 2^(m−1).
- (B) N (hence M) is non-abelian; D is not central.
- (C) There is no witness with class ≤ 2 and d(P) = 3.
- (D) With α_i the action of x_i ∈ G_i∖N on B = N/N', |G_i : G_i'| = 2|ker(α_i − 1)|. P/N acts on N^ab trivially
  or faithfully.
- **Correction:** abelianization alone does not separate Case 2. SG(128,696) has M ≅ N ≅ SG(32,22) and overgroups
  SG(64,90), SG(64,61), SG(64,90), all with abelianization C2²×C4.
- Through order 64, every Case 2 kernel-profile match has exactly one matching pair of overgroup profiles. In
  SG(128,1614) and SG(128,1615) there are 40 Case 2 matches of both aggregate profile conditions; none has M ≅ N.
- **Open:** Case 2 in general (class ≥ 3 or d ≥ 4, non-abelian N). Element-order profiles alone are consistent with
  Case 2, so a disproof must use the actual isomorphism hypotheses: subgroup or Hom counts, characteristic
  subgroups, or induction.

## Round 1, iteration 2 results (r1_no/draft_2.md, review_2.md; r1_yes/draft_2.md, review_2.md)
- **Theorem B (both cases, proved): |M'| = |N'| < |P'|.** If M' = P', put A = P/P', E = N/P', E' = M/P'. Then
  f(k) = |A : E + Ω_k(A)| = |2^kA : 2^kE| depends only on E's type. Since A/E' ≅ C4, f takes the value 2, and
  Lemma 4′ gives c_k(G_i^ab) ∈ {x, x, 2x}.
- **Theorem C:** D ≤ Z(P) is impossible (Case 2).
- **Lemma 9 (Case 2):** K' ≤ M'N', and P'/M'N' is elementary abelian of order ≤ 4.
- **Corollary 11:** no witness with M'N' ≤ Z(K) and exp(M'N') | 2^(m−1). Careful: 2^m is the minimum order outside N,
  so an involution outside N means m = 1. A draft confused this with "element order 2 ⇒ m = 2".
- **Computer-free result:** no witness of order ≤ 128 (r1_no/review_2.md, "New verified partial disproof" A, B).
  This uses a derived-subgroup homomorphism δ: M/D → D/F with F = M' = N', and fourth-torsion counting.
- Surviving small Case 2 pairs (escaping Theorems B, C): 16 at order 64 (all in SG(64,111)) and 1,132 at order 128
  (43 groups). All have |M'| = 2, M non-split over D, and involution counts of G1, G2, G3 not all equal.
- **Refuted:** "equal involution counts are impossible when |M'| = 2". An order-2048 Case 2 group (a central product
  with D8; r1_yes/cand_equal_involutions_counterexample.g) has involution counts [48, 48, 48] but fourth-power counts
  [512, 256, 256]. Any NO proof needs stronger invariants (c_k for k ≥ 2, Hom counts, characteristic series).
- **Caution:** M ≅ N does not descend to quotients by M'N' or other non-canonical subgroups. Example: SG(128,696)
  has M ≅ N ≅ SG(32,22), but with R = M'N' (|R| = 4), M/R ≅ C2³ while N/R ≅ C4×C2.

## Round 2 results (r2_no/draft_2.md + review_2.md; r2_yes/draft_2.md + review_2.md), all verified
- **Theorem 11:** no witness has |N'| = 2. Hence 4 ≤ |M'| = |N'| < |P'|, |P'| ≥ 8.
- **Lemma 10 (Descent):** if J is cut out by the same isomorphism-invariant functor in M, N and every G_i, then P/J
  is again a witness. A minimal witness has no such J ≠ 1.
- Proposition 4: M' = N' ⇒ P'/M' ≅ C2². Proposition 5: M' = N' = F ⇒ some G_i, G_j have no F-preserving isomorphism.
- Theorem 7: class 2, exp P' ≤ 2, equal c_k profiles ⇒ D nonabelian, 3 | I(D), E₂D = P.
- Theorem 12: M' not cyclic if M' = N' or |P':M'| = 2. |P'| = 8 ⇒ P' ≅ C2³, M' ≠ N' Klein four, M, N class 2,
  P class ≤ 3. Verifier: M' = N' ≅ C2² ⇒ F ≤ Z(P), every G_i' ≅ C2³, P' ≅ C2⁴. Class 3 with |P'| = 8 ⇒ every
  G_i' = P', γ₃(G_i) = J = M' ∩ N', [M', N] = J.
- **Open:** (i) |P'| = 8, P' ≅ C2³, M' ≠ N' Klein four; (ii) M' = N' ≅ C2², P' ≅ C2⁴; (iii) M' ≠ N' of order 4 with
  |P'| ≥ 16; (iv) |M'| ≥ 8.
- **YES Lemma 1 (amalgam):** every Case-2 configuration with M ≅ N is (Y ⋉_φ Y)/Δ (see r2_yes/draft_2.md §1), and
  this was validated against brute force at orders 32–128. Theorem 6: no diagonal cycling symmetry exists, and any
  automorphism cycling the G_i needs a noncyclic Sylow 3-subgroup of Aut(N).
- Order-512 amalgam sweep: Y = SG(128, i), all i ≤ 2328 processed; 47,836 data sets, none with equal G_i invariants;
  87 bases capped (incomplete). The independent brute-force order-512 search in search/out is also running.

## Round 3 results (verified by gpt-6.2-sol; details in r3_no/draft_2.md, review_2.md, r3_yes/draft_2.md, review_2.md)
- **Proposition E:** no witness has an involution in the coset C(2,0) (the D-coset in N ∩ K) centralizing M. Proof by minimal-witness descent through T(X)′, T = ⟨involutions⟩.
- **Sub-cases (i) and (ii) are closed.** (ii): Corollary 3a. (i): class 2, and class 3 via F ≤ Z(P) ⇒ [M′, N] = 1, contradicting restriction B.
- So every witness has **|P′| ≥ 16**, and M′ ≠ N′ whenever |M′| = 4.
- **Theorem F:** no witness has P of class 2 with M′ elementary abelian.
- **Corollary G:** if M′N′ is central of exponent 2, then [t², M] ≠ 1 for every admissible t.
- Verifier addition: no common central elementary abelian derived kernel of any order.
- **YES side:**
  - Lemma 5′: a product witness A×B needs A nonabelian and B′ ≠ B₀′.
  - Theorem 8: no product witness with B indecomposable, |B| ≤ 64 and |A| ≤ 1024.
  - Order-1024 amalgams with |Y′| = 4: 789 bases visited (123 timed out before gluing) and 4,522 builds, all separated by cheap invariants.
- **Open:**
  - (iii) M′ ≠ N′ of order 4 with |P′| ≥ 16;
  - (iv) |M′| ≥ 8 (minus Theorem F);
  - the class-3 case with M′N′ central of exponent 2 (needs an invariant detecting whether t² is central);
  - mixed products with |B| ≥ 128 or decomposable B.

## Round 4 results (generator opus-5.5, verifier gpt-6.3-astra, audit grok-4.7; see r4_no/ and r4_yes/ draft_2.md, review_2.md, audit.md)
- **No witness has class(M) ≤ 2 with M′ elementary abelian, at any order.** This is the reviewer's further theorem in r4_no/review_2.md, re-derived by the audit, and it contains Theorem F.
- Theorem 8 (r4_no): if the kernels have class ≤ 2 and M′ is elementary abelian, a witness would need N′ central, M′ ≠ N′, D′ ≠ 1, M′∩N′ ≠ 1, every G_v of class 3, and an injective additive map b: V → N′. Corollary 9: no witness has M′N′ central of exponent 2.
- Proposition 11 and Corollary 12: if \|M′∩N′\| = 2 in that regime, then γ₃(G_v) ≅ C2², so \|M′\| ≠ 4.
- Corollary 2: d(G_v) ≤ d(N) and d(P) ≤ d(N)+1.
- YES track. Theorem 5: no witness of the form (X wr C2², M, X⁴). Regular wreath products X wr C2² never have a C4-kernel isomorphic to a C2²-kernel. Proposition 9 (P = SG(128,1082)): the centres C2×C4 and C2³ separate kernels with equal derived order and equal abelianization.
- **Still open:** M′ ≅ C4; M′ ≅ C2² with class(M) ≥ 3; \|M′\| ≥ 8 with class(M) ≥ 3 or M′ not elementary abelian.
- Evolve evidence (gens 8–10): the best near-misses are amalgams (Y⋊_φY)/Δ of orders 1024 to 4096 with class-3/4 kernels and \|M′\| = 8–16. They reach M ≅ N exactly, and two of the three G_i agree on every invariant. The third G_i always differs: first in Ω₁ (twice as many involutions), and when Ω₁ is equalised, in Φ(G)^ab and the class distribution. The split is persistently 2+1.
## Round 5 results (generator opus-5.5, verifier gpt-6.3-astra, audit grok-4.7; see r5_no/ and r5_yes/ draft_2.md, review_2.md, audit.md)
- Theorem 8: no witness has M' cyclic. Theorem 9: no witness has M' ~ C2^2 with class >= 3. **Theorem 10: every witness has |M'| = |N'| >= 8.**
- Every witness has J = M' meet N' != 1, with no bound on |M'| (review section A; the operator step is repaired by the identity (1+s)h = h^2[h,x]).
- No witness has d(M') <= 2 with (P')^2 cyclic. In particular P' is not C_{2^k} x C2^2, which excludes every 95.71 evolve near-miss (g9_A1, g9_B1, g10_B2, g11_B1).
- The quotient root-count argument explains all 272 invariant-matched near-miss markings (the 2+1 split). Conjecture 6 (the centraliser-line overgroup is the odd one) is still open where J != 1.
- YES track: if MN = P, M ~ N, D abelian and a cycling automorphism (of any order) stabilises D, there is no witness. Over abelian D, a cycling automorphism must move D in an orbit of length divisible by 3.
- OPEN: |M'| >= 8, J != 1, and either d(M') >= 3 or (P')^2 noncyclic. YES routes: nonabelian D, D moved by a cycling automorphism, or no cycling symmetry at all.
## Round 6 results (generator opus-5.5, verifier gpt-6.3-astra, audits grok-4.7 / mai-code-2; see r6_no/ and r6_yes/ draft_2.md, review_2.md, audit.md)
- NO Theorem 8: no witness with d(M') = 2 and Phi(M') = Phi(N') cyclic. Lemma 9: [M',N'] <= Phi(M') meet Phi(N') when d(M') = 2.
- The review and audit exclude M' ~ C8, C4xC2, C2^3, D8 and Q8. **So every witness has |M'| = |N'| >= 16.**
- **Descent theorem (YES track):** if the three groups strictly between D = M meet N and M are pairwise isomorphic, then (N, D, phi(D)) is a witness of order |P|/4. So a MINIMAL witness has non-isomorphic intermediate groups between D and M, and no cycling automorphism stabilising M.
- **Every witness has C_P(N) = Z(N).** (C_P(M) = Z(M) is NOT proved; round 7 withdrew the symmetric claim.)
- **No witness has a central involution of P outside M** Omega_1(Z(P)) <= D and Z(P) <= N. Z(P) <= D is OPEN, and any element of Z(P) outside D has order >= 4 and lies in the coset D t^2.
- Proposition 10's central products B o_u Q8 are impossible. Orbit control for a minimal witness with cycling automorphism of order m moving D in an orbit of length d: d | m and 3 | m. The ratios m/d in {1,2} (with 3 | d) are still open.
- OPEN: |M'| >= 16, J != 1, d(M') >= 3, or d(M') = 2 with Phi(M') != Phi(N') or Phi(M') noncyclic. YES routes: nonabelian D; minimal asymmetric witnesses.

## Round 7 results (generator opus-5.5, verifier gpt-6.3-astra, audit grok-4.7; see r7_no/ and r7_yes/ draft_2.md, review_2.md, audit.md)
- **Trivial action of P/N on N^ab forces d(M') >= 4 and d(P') >= 4** (reviewer theorem; the grok audit re-derived it, and |M'| >= 16 makes the terminal paragraph redundant).
- Theorem 6 (trivial action), with R(Y) = [Y',Y](Y')^2: J = [D,M], R(G_v) = R(N), R(P) = R(M)R(N) <= J, R(N) < R(P), R(M) != R(N). GAP check_r7c.g found no failures on 80 strict trivial-action markings.
- In the trivial-action case with d(M') = 2: X/Phi(H) ~ C4xC2, the joint quotient is C4xC4, and Omega_1(Y') is a common nontrivial descent, so there is no witness.
- Do NOT cite lift-independence of the raw squares b_v (it fails on 40 non-witness markings). Only s(v) is well defined.
- YES Proposition 7: in the moved A4 families F1/F2, A4 acts faithfully on W = D/N', so |D| >= 128. If |D| = 128 then W ~ C2^3, |N'| = 16, |J| in {4,8} (both A4 -> GL(3,2) embeddings occur), and in F1 D/M1' ~ C4xC2.
- YES Lemma 3: a cycling automorphism fixing D and the fixed kernel M0 gives a witness of order |P|/4. Lemma 5 (scoped): an F1 witness needs faithful A4, |rho(z)| = 4 and nonabelian D. Abelian D forces rho(z)^2 = 1 and descent.
- The F1/F2 searches at |D| = 128 are INCOMPLETE: F1 has 33 timeouts plus skipped bases 1121, 2221 and 2327; F2 has 11 timeouts. Best is cand_f1_128_1617_1.g (|P| = 2048) at 77.5: M1' ~ C4xC2^2 is abelian while N' is not; class 3 vs 5.
- OPEN: the faithful-action case (P/N ~ C2^2 acting faithfully on N^ab); trivial action with d(M') >= 4; C_P(M) = Z(M); Z(P) <= D.
## Round 8 results (generator gpt-6.3-astra, verifier claude-opus-5.5, audit grok-4.7; see r8_no/ and r8_yes/ draft_2.md, review_2.md, audit.md)
- **Theorem 6 (NO r8): trivial action of P/N on N^ab is IMPOSSIBLE.** Phi is read as the Frattini subgroup; the draft's "Phi(Y) = Y^2" wording is wrong. Verifier and grok audit both accept it. Hence in every witness P/N ~ C2^2 acts FAITHFULLY on N^ab.
- Theorem 18: M' != N'. Theorem 21: every witness has class >= 3. The class-3 power descent is CONDITIONAL on exp[X,P] | e/4; do not cite it as unconditional.
- Corollary 28: d(M') = 2 forces |P| >= 8192, [M':J] >= 8, and noncyclic derived Frattini subgroups. The |F| = 16 step needs the explicit class<=2 sentence ([HF,N] <= K_0 from Lemma 26).
- Lemmas 24 and 26 and Theorems 25 and 27 (the d(H) = d(F) = 2 analysis) are supported only by local models plus the written proof; no exhaustive test reached their hypotheses.
- YES r8: Lemma 2 (F1/F2: A4 faithful on W = D/N', |W| >= 8 with equality only for C2^3, Z(M) <= D). Lemma 3 (abelian D impossible in F1/F2). Lemma 5b, using the coset repair in audit.md: Y = D/D' ~ C2^5 is impossible, so elementary Y forces d(D) >= 6. Lemma 5a needs the hypothesis "there is an involution in N\D".
- F1/F2 at |D| = 128 is excluded (computational, conditional on screen.g). At |D| = 256 only ranks >= 6 with elementary Y are excluded; ranks 4 and 5 with non-elementary D/D' are OPEN.
- Best YES candidates (r8 evaluator, all directly indecomposable, class 5): cand_128_1621.g (|P| = 2048) and cand_256_53064.g (|P| = 4096), both 87.14 (G-invariants match, MN-match 0.71). Next: cand_chain_44 at 83.9 (no involution in N\D, so not admissible), then cand_256_53089 at 80.7.
- OPEN: the faithful-action case with d(M') >= 3; d(M') = 2 with |P| >= 8192; C_P(M) = Z(M); Z(P) <= D.
## Co-Scientist round c1 results (cosci/c1/; generators gpt-6.3-astra and opus-5.5, independent verifier)
- **H4.2 (accepted): |N/N'| >= 32, hence |P| >= 2048.** Established by a certificate pipeline over 1,209 parent markings (cosci/c1/test1/).
- **H4.4 (accepted, minor): no witness has class(N) <= 2** (the kernels have class >= 3). The proof is terse; see test1/report.md.
- **H1.1/H1.2 (accepted): no witness has a kernel N with an abelian maximal subgroup**, by maximal-subgroup descent (cosci/c1/test3/report.md). H1.3: if N has no irreducible character of degree 4, then |N' : R_2(N)| <= 8.
- P4 pinning principle (accepted, conditional): in a smallest witness the H_v = M cap G_v are not all isomorphic, and some G_v has at least 2 isomorphism types of C1-kernels.
- REFUTED (do not reuse): recovering H_v from Artin-transfer data (fails on SG(128,23) and on a Case-2 product of order 32768); equal Frobenius-Schur profiles of kernels and overgroups do not force isomorphism (order-1024 control, score 10).
- NOT citable: H4.3 (gap in step 4); H1.4 (the |P| >= 32768 bound when N has no degree-4 character is only sketched).
- YES: cosci/c1/test1/cand_stem.g (|P| = 4096) scores 85 with **all M/N invariants matched** but G-match 0.67 (pairwise non-isomorphic overgroups, C^2 orders [16,8,16]). It is complementary to the Aletheia r8 leaders (G-match 1.0, MN-match 0.71).
## Round 9 results (generator gpt-6.3-astra, verifier claude-opus-5.5, audits grok-4.7 / mai-code-2; see r9_no/ and r9_yes/ draft_2.md, review_2.md, audit.md)
- **Theorem 12 (NO r9): |P| >= 4096.** Accepted by the verifier and the grok audit.
- **Theorem 2 / Lemma 3: d(P) <= d(N) and d(N) >= 4.**
- **Theorem 16: if N' is elementary abelian, then |N/N'| >= 64.** At |P| = 4096 every witness has |N'| = 16, |N/N'| = 64 and d(N') >= 3.
- Proposition 17 excludes N/N' ~ C8xC2^3 at order 4096; it needs one extra exponent-8 sentence.
- OPEN NO cases: order 4096 with |F| = 16 and N/N' of type C4xC2^4, C4^2xC2^2 or C8xC2^3; every order > 4096.
- YES r9, computer-assisted and conditional (r9_yes/verify*): **Theorem 5:** standard moved F1/F2 with |D| = 256, ranks 4–5, non-elementary D/D' (plus same-outer-action twists) always gives M not~ N. **Corollary 6: a standard F1/F2 witness needs |D| >= 512, so |P| >= 8192.**
- A YES search must therefore go to |P| >= 8192 within F1/F2, or use a non-standard / non-F1/F2 construction at order 4096 that satisfies all the necessary conditions above.
- Order-4096 near-misses at 87.14 (G-match 1.0, MN-match 0.71): r9_yes/cand_Q256.g, r9_yes/cand_R53066.g and r8_yes/cand_256_53064.g. They are standard F1/F2 and so excluded by Corollary 6. cosci/c1/test1/cand_stem.g scores 85 (MN-match 1.0, G-match 0.67).
## Co-Scientist round c2 results (cosci/c2/; referee reports test*/referee.md)
- These are conditions on a MINIMUM-ORDER witness. They are not evaluator filters, because a non-minimal witness could violate them; use them in proofs.
- **H2.3 (accepted):** Sylow-aligned descent when |R| = 2. A minimum witness has noncyclic Z(P).
- **H2.4 (accepted):** for every monotone isomorphism-invariant subgroup rule C that is nontrivial on the kernels, a minimum witness has rank(Omega1 Z(P) cap C(P)) >= 2. In particular dim(Omega1Z(P) cap P') >= 2 and dim(Omega1Z(P) cap gamma3(P)) >= 2.
- **H2.5 (accepted, strongest):** [Phi(P):Phi(N)] >= 4, and P/N acts faithfully on E = D Phi(N)/Phi(N). Hence C_P(D) <= N, C_M(D) = Z(D) and Z(M) <= D. This holds for a minimum witness via descent.
- H2.1/H2.2: escaping U is impossible, subsumed by Z(M) <= D. H2.6 (minor; add the step T(M) cap D = T(D)) and H2.7 heavily restrict escaping W.
- OPEN case on this line: non-escaping W, where every elementary centre lies in D, with rank(R cap P') >= 2.
- H3 (square-root branching signature): proved to be a function of class data with power maps, so it adds no separating power. Zero RtSig(M) = RtSig(N) matches across all order-256 Case-2 eligible markings. Dead end.
- H4 (hybrid noncentral Frattini lift of cand_stem by the 7-dim augmentation module of Q = SG(64,194)): REFUTED. In all 1024 phi-compatible classes, G~_2 differs from the other two overgroups by centre order or generator rank. Cause: only G_2's image contains the point stabiliser, so L has more fixed points under G_2 (sizes 2,4,2). Lesson for YES: a seed module needs equal fixed-point dimensions and equal commutator dimensions under all three overgroups. Best scored candidate: cosci/c2/test*/cand_h4_frattini.g (|P| = 2^19), 76.43 (MN-match 1, G-match 0.48).
- Screen-stage REFUTATIONS from cosci/c2/reflect/screen.json. Do not reuse:
  - H1: cup-product rank signatures. Counterexample SG(256,27168): pairwise non-isomorphic overgroups with equal signatures.
  - H5: G_i ~ G_j does not imply H_i ~ H_j. Counterexample SG(128,696).
  - H6 "N-rigidity". Counterexamples SG(128,183/184/560): some isomorphism G_i -> G_j maps N to no conjugate of N.
  - H9: class/Phi^ab parity on F1/F2 rows.
  - H10: |gamma3(G_v)| pattern. Counterexample SG(128,560).
  - H11: Q8-deformation of the leaders stays at 87.14 / 67.9.
  - H12: no common quotient between the stem and the leaders.
- Screen-stage TRUE but weak:
  - H7 Lemma T: twisting by a central order-4 element leaves the G_v unchanged.
  - H8 C1: the degree-1 Clifford count is a genuine consequence of M ~ N (304 faithful order-128 configurations).
## Round 10 results (generator claude-opus-5.5, verifier gpt-6.3-astra, audit grok-4.7; see r10_no/ and r10_yes/ draft_2.md, review_2.md, audit.md)
- **Theorem 8 (NO r10; the review and grok audit re-derived it): no witness of order 4096 has N/N' ~ C8xC2^3.** Missing sentence: 2U = 2Y_M, from Lemma 1 (D/H ~ C8xC2), GAP-checked on all 28 copies.
- At order 4096, the module table rows 9–11 and every |Q| = 8 case are impossible (review sections I–IV, audit-confirmed). Section V's descent needs the inclusion Phi(A) <= Phi(B) for A <= B and R(N) <= R(G_v) written out before it can be cited.
- The coupled exact screen (r10_no/modules3.g) adds |H/J| = |(tau-1)(D/H)| and |X/F| = |(tau-1)(M/H)|. It leaves module classes rows 1–8 (C4xC2^4) and rows 12–13 (C4^2xC2^2). Lemma 6: sum_v (sigma_v - 1)Z <= HF/F. For C4xC2^4, |J| = 16/|S|.
- Corollary 7a(c)'s "C4xC2 alternative" is FALSE: every admissible order-8 Q is elementary.
- OPEN NO cases at order 4096: N/N' ~ C4xC2^4 (classify the rank-5 actions) and C4^2xC2^2 (t^4 in F, so the square condition needs a replacement). Exhaustive enumeration of N is blocked because the ANUPQ interface fails on this Windows GAP.
- YES r10, Proposition A (proved; 0 GAP violations): in Case 2 with d(P) = 3, D = M cap Phi(P) has index 2 in Phi(P), K = {x : x^2 in D} = M Phi(P), and an automorphism fixes D iff it fixes K.
- **No witness of order 4096 with d(P) = 3 has a cycling automorphism that moves K** (the review's obstruction, audited). The K-fixed branch at rank 3 stays open.
- Corollary B: standard F1/F2 commuting lifts with d(P) = 3 force P abelian, so a standard F1/F2 witness has d(P) >= 4.
- Lemma C(i): if a cycling automorphism exists, some power of it of order 3 also cycles.
- Abelian moved intersections are impossible at every order.
- Do not cite: "complementary planes lift to cyclic kernels" (false; SG(32,26)).
- Best r10 candidates: cand_s7.g (|P| = 4096) and cand_s8.g (|P| = 8192), both 77.5 with d = 3, MN-match 0.5 and G-match 1. Below the 87.14 leaders.
## Round 11 results (NO-only; generator gpt-6.3-astra, verifier claude-opus-5.5, audit grok-4.7; see r11_no/draft_2.md, review_2.md, audit.md)

- **Theorem 18 (review accept, grok audit accept): there is no witness of order 4096, so every witness has |P| >= 8192.** It is conditional on r9 Theorem 12, r9 Lemmas 3-4 (dim L >= 2) and r10 Theorem 8, which this round did not re-audit.
- Structure: Lemma 1 (descent and commutator layer); Lemma 2 (5-dim actions; the invariant profile [1,1,1,0] dies only by dim L >= 2); rows 1-6, 8 through Lemmas 3-10 (long cyclic case impossible, short case has a central plane, elementary and non-elementary derived kernels); row 7 through Lemmas 11-12; Proposition 13 (rank five, C4xC2^4, impossible); rows 10-13 (C4^2xC2^2 and dim 4) through the |K|=2 exclusion and Lemmas 14-17 (|K| = |K_M| = 4 impossible).
- Gaps the audit filled (all correct once supplied): Lemma 5 needs s=1 hence K_M=1; Lemma 17 needs ker(ad_m) to contain C_H(M); Lemma 15 needs exp(Y)=4; Lemma 14 needs the product-square identity (GAP: 0/3296 failures).
- **Evaluator filter: |P| < 8192 -> 20.** All order-4096 candidates (cand_Q256, cand_R53066, cand_256_53064, cand_stem) are now excluded.

## Co-Scientist round c3 results (cosci/c3/; referee reports test*/referee.md)

- **H5 (accept; minimum witness, non-escaping branch U, W <= D):** 1 <= r <= 2 (H5.1), and d = 2 forces |P| >= 32768 (H5.3-4a). Any non-escaping witness of order 8192-16384 therefore has d = 1. H5.5-6 is a structural reduction for s >= 2 (subwitness P0 = H_M H_N, m(P) = m(N), b = 2). H5.7 gives a dichotomy; b = 1 stays open.
- **H8.3 (accept; every witness): Z2(P) <= K cap N.** The H8 sibling-cover construction fails for every central cover of the marked parent. Do NOT cite H8.4 (class-3 cyclic exclusion): trilinearity gives only exp(gamma3) | 4.
- **H6 (accept: L2-L3, L9):** exterior involutions exclude the only nonzero restriction-kernel character, and the intrinsic hyperplanes transfer isomorphisms; involution cosets span K/D. Do NOT cite C8 (unguarded t^4 in U(M)): countercontrols exist at orders 8192 and 2^29.
- **Near-miss diagnostic:** hyperplane abelianisation separates every G-matched near-miss: H and L have elementary abelianisations of rank 7 vs 6 for both order-4096 leaders, and 6 vs 5 for cand_128_1621. Any future YES candidate should be checked for equal hyperplane abelianisation ranks first.
- YES flat for the third cosci round, so the cosci YES track is retired.

## Round 12 results (NO; generator claude-opus-5.5, verifier gpt-6.3-astra, audit grok-4.7; see r12_no/draft_2.md §9, review_2.md, audit.md)

- The |P| >= 8192 bound (r11 Thm 18) stays conditionally supported, but the r12 consolidation FAILED review. Do NOT cite these r12 steps: Lemma 6's criterion (it cannot distinguish rows 7 and 9); Remark 9.1 (the L6/E_0 transfer to O3 is false, with an order-256 counterexample model); Lemma 18 (the cyclic-quotient centrality argument does not transfer to a plane); Lemma 27 (missing radical/square transport); Lemma 31's printed sentence (the claim is true, by exhaustive lifts).
- **Lemma 31 (audited):** no regular action of C4^2 x C2^2 lifts to three commuting involutory automorphisms with equal eta-image orders (64 triples, orders always 8,4,8).
- **Proposition 33 (audited):** at order 8192, d(N') = 2 forces N' ~ M' ~ C4^2, |J| = 2, M'/J ~ C4 x C2, and D/N' non-elementary.
- **O5-2 excluded (audited; least witness):** every least witness of order 8192 has d(N') >= 3. The proof needs the Hall identity [d, m_v m_w] = [d, m_w][d, m_v]^{m_w}.
- **Open classes at order 8192** (F = N', Y = N/N'):
  - **O1:** |F| = 64, Y ~ C4 x C2^3, D/F ~ C2^3.
  - **O2:** |F| = 32, Y ~ C4 x C2^4, d(F) >= 3.
  - **O3:** |F| = 32, Y ~ C4^2 x C2^2, plane action with S = O; O3a has |Q| = 4, |J| = 8 and O3b has |Q| = 8, |J| = 4.
  - **O4:** |F| = 32, Y ~ C8 x C2^3, plane action, |J| = 8.
  - **O5-3:** |F| = 16, |Y| = 128, F in {C4xC2^2, C2xD8, C2xQ8, SG(16,13), C2^4}.

## Co-Scientist round c4 results (disproof-only; cosci/c4/; referee reports test*/referee.md)

- **H3 (accept; minimum witness): the escaping-W branch is impossible.** A minimum witness is therefore non-escaping (U, W <= D). See c4/test3/report.md, H3.2-H3.8.
- **H1 Theorem 3 (accept; EVERY witness):** let rho be an isomorphism-invariant characteristic-subgroup rule with rho(G_1) = rho(G_2) = rho(G_3) =: R <= N and [R,P]R^2 <= gamma3(N). Then SR(G_v, R) <= N for all v. **Corollary 4 (every witness):** B(G_v) common => S(G_v) <= N. This covers escaping-W and (r,d) in {(1,1),(2,2)}, but NOT the (2,1) branch. Theorem 5 gives tower descent (every-witness form, plus a minimum form for k <= class(N)-2). Lemma 1 (all finite groups) and Lemma 2 (all-or-none escape) are in c4/test2/report.md. Do NOT cite CJ1 (SmallGroup(128,479) blocks it).
- **H2 (accept):** H2.1 ambient Chermak-Delgado equality m(P) = m(N), with A <= N or AN = P (general). For a minimum witness: H_M N = P (H2.2); H2.3 excludes cyclic H_N/H_D when s >= 2; **H2.6: |P| >= 2^16 (r=d=1, b=1, s>=2) and |P| >= 2^17 (r=d=2)**; the H2.7 trichotomy; H_M not <= D (H2.8).
- **Open branches of a minimum witness:** non-escaping (r,d) = (2,1); (1,1) with s = 1; plane transport; rank-one b = 2 with independent characters.

## Round 13 results (NO-only; generator gpt-6.3-astra, verifier claude-opus-5.5; see r13_no/draft_2.md, review_2.md; review verdict MAJOR)
Everything here is about a least witness of order 8192 and is conditional on r11 Thm 18 (no witness of order 4096).
- VERIFIED (read + mechanical screen): Lemma 4 (every witness): N' is never SG(16,13); GAP 0 failures in 150 groups up to order 256. Lemma 1 identities (needs the exterior-involution hypothesis, true for witnesses by c3 H6). Thm 3: classes O2c and O3b excluded. Thm 6: nonabelian O5-3 excluded (given Lemmas 4-5). Lemmas 7, 18, 23, 24, 32t; Thm 32u counting core (the descent citations still need c3 H1 Thm 3/5 with their hypotheses checked).
- UNVERIFIED (do NOT cite as proved): O1 exclusion (Thm 22; reuses r9 Lemmas 7, 8, 13 at |F| = 64 without re-derivation); Lemma 21 (uses r9 L15 without its descent assumption); O2b (Lemma 30; the r11 L11/12 module tables are from order 4096); the reduction of O2a to m = 3 (Lemmas 31, 32m-32s); O3a/O4 (Lemmas 8-15, Thm 15).
- OPEN at order 8192: O2a with |J| = 8 (long case, m = 3), and O5-3 with |J| = 4 and abelian F (C4 x C2^2 or C2^4). |P| >= 16384 is NOT established.

## Computational evidence (GAP SmallGroups, exhaustive)
- No witness for |P| ≤ 256. Order 512 is COMPLETE (all 10,494,213 groups): no witness. So |P| >= 1024.
- Over 17,787 cases (P, N, M) with M ≅ N at orders 8–128, exactly one Gi (the "odd" one) is non-isomorphic to the
  other two in 17,132 cases; all three are distinct in 655 cases.
  - In Case 1 (11,136 cases) the odd one is always K = MN.
  - The abelianization separates the odd one in 16,946 of 17,132 cases, the involution count in a further 176, and
    a few others are separated by the centre or class.
  - The odd one contains all involutions of P in 17,124 of 17,132 cases (exception: SmallGroup(128,696)).
- Case 2 has 5,996 cases at order ≤ 128; there the odd one also contains all involutions and differs in abelianization.
- In LLM-evolved candidates up to order 8192 with M ≅ N exactly (Case 1), the odd overgroup K has more involutions
  and a different abelianization.

## Tools
GAP 4.16.1 is installed. From PowerShell:
`& "C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime\bin\bash.exe" --login -c "/opt/gap-4.16.1/gap -q -b /cygdrive/c/path/file.g < /dev/null"`
(convert paths with `cygpath -u`, call `SizeScreen([4000,24]);` first, IdGroup only for order ≤ 256,
`LoadPackage("smallgrp")`). Evaluator for explicit candidates: `research\mo-163306\evolve\evaluate.ps1 <file.g>`,
where the file defines `Candidate := function() ... return P; end;`. **Never stop or kill processes.** Other GAP jobs
share this machine. Keep each GAP run under 10 minutes.
