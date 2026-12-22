# mo-163306 evolve SPEC (AlphaEvolve/FunSearch-style search)

## Problem
Find a finite 2-group P with normal subgroups M, N such that M ≅ N, P/M ≅ C4, P/N ≅ C2×C2, and the three subgroups
G1, G2, G3 strictly between N and P are pairwise isomorphic. (MathOverflow 163306, open since 2014.)

## Candidate format
A GAP file defining a zero-argument function `Candidate()` that returns P (pc group preferred; permutation and
matrix groups are converted). Use only local variables or names that start with your candidate id; never redefine
anything whose name starts with `Ev`. GAP 4.16.1 with the default packages (smallgrp, autpgrp, polycyclic and so on).
`EpimorphismPGroup(fpgroup, 2, class)` is available (built-in p-quotient); ANUPQ is NOT.

Evaluate: `pwsh -File <evolve>\evaluate.ps1 <cand.g>` prints one JSON line with score, summary and size.
Hard limits: |P| ≤ 2^14, total evaluation < 300 s on a loaded machine (the evaluator inspects every N with
P/N ≅ C2² and computes conjugacy classes of every subgroup involved, so keep d(P) ≤ 4 and |P| ≤ 2^13 for speed).

## Score (max 100)
- 10 if P is a nonabelian 2-group with d(P) ≥ 2 and a C4 quotient (abelian P is capped at 10: impossible by an
  LR-coefficient argument).
- Otherwise 10 + max over N of [45·match(M*, N) + 45·mean pairwise match(G1, G2, G3)]. Here `match` is the fraction
  of 14 isomorphism invariants that agree (order, abelian invariants, centre, lower/upper central and derived
  series sizes, exponent, rank, derived subgroup, Frattini, Omega/Agemo sizes, C(G'), class-size/element-order
  statistics), and M* is the best C4-kernel.
- A score of 99 means all invariants agree but exact isomorphism failed. 100 = exact isomorphism confirmed, a full
  witness, so report it immediately.

## Known facts (use them)
1. **No witness of order ≤ 256** (verret's Magma ≤ 128; exhaustive GAP search here over all 56,092 groups of order
   256, both modes, 2026-12-21). Candidates with |P| ≤ 256 are capped at score 20. Order 512 is being searched
   exhaustively, so **aim for |P| ≥ 1024** (512 is allowed but is probably redundant).
4. When M ≅ N occurs in groups of order ≤ 256, exactly two of the three G's are isomorphic, never all three. A
   high "Gmatch" at small order is a false lead: the invariants agree but the groups are not isomorphic.
2. **[DEAD since gen 7: Theorem 4 forces d(P) ≥ 3, so every d = 2 construction is impossible.]** Symmetry trick (island A). If d(P) = 2 and some automorphism of order 3 permutes the three maximal
   subgroups, then N = Φ(P) and G1 ≅ G2 ≅ G3 hold automatically. Construction: F = <a,b>, σ: a↦b, b↦(ab)⁻¹ has order
   3. For any σ-closed relator set R (R ∪ σR ∪ σ²R), every 2-quotient P = EpimorphismPGroup(F/R, 2, c) inherits σ.
   Then only M ≅ Φ(P) is needed, for some M with P/M ≅ C4, which requires P^ab ≅ C_{2^a}×C_{2^a} with a ≥ 2. Seed
   `seedA.g` scores ≈ 64.6. Random σ-closed relators found nothing so far. Think about which relators control the
   invariants of M versus Φ(P) (abelianization, centre, exponent).
3. Rickard: if the isomorphism M → N were induced by an automorphism of P, then P/M ≅ P/N. So the isomorphism must be
   "exotic" (not induced by Aut(P)). M and N are not conjugate under Aut(P).
5. Unverified claims by earlier agents: class(P) ≥ 3 for any witness; 64 divides [P : Z2(P)]; P/N acts
   faithfully on N/N²; d(N/N²) ≥ 3. A witness that violates these would refute them (still welcome!).
6. Direct products P = X × C_{2^k} reduce to X (Krull–Schmidt), so avoid gratuitous cyclic factors.

**Rules:** never stop or kill processes (other GAP jobs share this machine). Keep a single evaluation under 300 s.

## Construction ideas (island B, d ≥ 2 general)
Semidirect products A ⋊ C_{2^k} with A abelian or class 2, central products, wreath-like products, Sylow 2-subgroups
of GL_n(Z/4), GL_n(Z/8), UT_n(Z/2^k) and their quotients, groups given by power-commutator presentations
(`PcGroupFpGroup`, or a collector via `SingleCollector`), and quotients of large groups by normal subgroups chosen to
equalise invariants. Combine the "two G's already isomorphic + M ≅ N" behaviour seen at order ≤ 128 with an extra
symmetry that makes the third G isomorphic as well.

7. **Lemma A (proved).** All involutions of P lie in K_M = MΦ(P). If N ⊆ K_M, then K_M is one of the three overgroups
   and a witness needs every involution of P inside M ∩ N. At order ≤ 128, whenever M ≅ N the odd overgroup almost
   always contains all involutions of P (17,124 of 17,132 cases) and the abelianization separates it (16,946 of
   17,132). Design P so that involutions are scarce (ideally Ω₁(P) ⊆ M ∩ N) and the G's have equal abelianizations.
8. **Plateau diagnosis (gens 3–4, all MN = 1 candidates stall at 87.14 or 89.29).** In g3_B1 ((Z/16)²⋊C4), M ≅ N
   exactly (IdGroup), but the odd overgroup is K_M with 7 involutions against 5, abelianization [4,8,8] against
   [2,8,16], and a different centre and Frattini. Tweaking (Z/2^k)^n ⋊ C4 actions or UT₃ quotients does not move this.
   Promising steers:
   (a) choose N ⊄ K_M, so that K_M is not one of the three G's (then involutions must spread evenly over the three
       cosets of K_M ∩ N in K_M);
   (b) island A: N = Φ(P) ⊆ K_M, so a witness needs **Ω₁(P) ⊆ Φ(P) ∩ M**. Pick σ-closed relators that kill
       involutions outside Φ(P), for example by making a and b of large order with a^(2^k) central;
   (c) build P with Ω₁(P) small and central (for example cyclic centre of order 2) before tuning M ≅ N.
   Do not resubmit (Z/16)²⋊C4, C2⁸⋊C4 or UT₃(Z/2^k) central quotients: they are saturated.
9. **Case split (proved).** Let D = M ∩ N. Since M ≠ N have equal order, [MN : N] ∈ {2, 4}.
   - **Case 1:** |P : D| = 8. Then P/D ≅ C4×C2, N/D = Φ(P/D), and MN = K_M is one of the three G's. A witness
     needs MN ≅ G₂ ≅ G₃, where G₂ and G₃ contain N but not M, and all involutions lie in D. Every candidate so far
     is Case 1, and the odd overgroup is always MN.
   - **Case 2:** |P : D| = 16. Then P/D ≅ C4×C2², MN = P, **M/D ≅ C2², N/D ≅ C4**, and K_M is not among the G's.
     The G's are the preimages of C4×L for the three lines L of C2². This case is unexplored; target it. Design
     sketch: choose D, then a 2-group P ⊇ D with P/D ≅ C4×C2² such that the preimage of 0×C2² (that is M) is
     isomorphic to the preimage of C4×0 (that is N). The three G's then share the normal subgroup N with
     G_j/N ≅ C2.
10. **Theorem 4 (proved and verified): Case 1 is impossible.** So any witness is Case 2: MN = P,
    P/(M∩N) ≅ C4×C2², and **d(P) ≥ 3**. The evaluator now scores d(P) < 3 at 20 and considers only Case 2 kernels M
    (summary prefix "Case2"). Old scores of 87–89 drop to about 67. Further proved Case 2 obstructions:
    (A) K = MΦ(P) is non-abelian. More generally, {x : x^(2^m) = 1}, where 2^m is the minimum order outside N, must
        not be a subgroup. This kills class ≤ 2 with exp(K') | 2^(m-1).
    (B) N, and hence M, must be **non-abelian**. Equivalently, D = M∩N is not central.
    (C) No witness has class(P) ≤ 2 and d(P) = 3.
    (D) Write α_i for the conjugation action of x_i ∈ G_i∖N on B = N/N'. Then the fixed-point counts
        |ker(α_i − 1)| must agree for i = 1, 2, 3, and P/N must act on N^ab either trivially or faithfully.
    The SG(128,696) Case 2 pair has M ≅ N ≅ SG(32,22) and G's SG(64,90), SG(64,61), SG(64,90). This is the nearest
    known Case 2 miss: abelianizations agree, so use it as a template.
    **Target now:** d(P) ≥ 3, class ≥ 3, non-abelian M ≅ N, P/N ≅ C2² acting faithfully on N^ab (or trivially),
    |P| ≥ 1024.
11. **Theorem B (proved): every witness has |M'| = |N'| < |P'|.** If N' = P', the three G_i^ab are distinct. The
    evaluator now scores such N at 18. This kills the whole (Z/2^k)^n ⋊ C4 family with an order-2 action, because
    there |N'| = |P'| = 2. Ban those families.
    **You need P' strictly larger than N'**: commutators between the a-direction (N/D ≅ C4) and the b,c-directions
    (M/D ≅ C2²) must generate commutators outside both M' and N'. Small-order data: surviving Case 2 pairs have
    |M'| = 2 and |P'| ∈ {4, 8}, with D non-central and M non-split over D. All three c_k(G_i) = #{x : x^(2^k) = 1}
    must agree for every k. An order-2048 example had equal involution counts but fourth-power counts (512, 256, 256).

12. **Theorem 11 (proved, Aletheia r2): no witness has |N'| = 2.** So 4 ≤ |M'| = |N'| < |P'| and |P'| ≥ 8. The
    evaluator scores |N'| = 2 kernels at 19. More restrictions: M' is not cyclic when M' = N' or |P':M'| = 2. If
    M' = N' ≅ C2², then P' ≅ C2⁴ and every G_i' ≅ C2³. If |P'| = 8, then P' ≅ C2³ with M' ≠ N' Klein four groups.
    **Descent:** if a subgroup J ≠ 1 is the same functor (γ₃, Φ(X'), Z(X') …) in M, N and every G_i, then P/J is
    a smaller witness. So aim for groups where no such common J exists.
    **Amalgam construction (r2 YES, Lemma 1):** every Case-2 configuration is P = (Y ⋉_φ Y)/Δ. Here Y ≅ M ≅ N,
    D_a ⊲ Y has Y/D_a ≅ C4, D_b ⊲ Y has Y/D_b ≅ C2², θ: D_b → D_a is an isomorphism, φ: Y → Aut(Y) with
    φ(d) = conj by θ(d) on D_b, θ(d)^{φ(m)} = θ(d^m), and φ(m) is trivial on Y/D_a. Δ = {d·θ(d)^{-1}}.
    Building P this way makes M ≅ N automatic. Code: aletheia/r2_yes/amalgam.g. Y needs a C4-kernel isomorphic to a
    C2²-kernel. No symmetric witness has one automorphism cycling the G_i on both copies (Theorem 6).

13. (Aletheia r3) Every witness has |P'| >= 16; if |M'| = 4 then M' != N'; P of class 2 with M' elementary abelian is impossible; no involution in the D-coset of N∩K centralizes M (Proposition E). The evaluator scores |P'| < 16 as 19.
