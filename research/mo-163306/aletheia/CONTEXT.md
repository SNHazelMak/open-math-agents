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

## Computational evidence (GAP SmallGroups, exhaustive)
- No witness for |P| ≤ 256. Order 512 is in progress (about 10% done, no hit so far).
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
