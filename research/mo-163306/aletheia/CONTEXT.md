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
