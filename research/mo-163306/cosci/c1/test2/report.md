# Co-Scientist c1 / test2 — strategy H2: "recover the three hidden subgroups by Artin transfer compatibility"

Work dir: `research/mo-163306/cosci/c1/test2/`. All GAP scripts here (`lib.g`, `e1.g` … `e7.g`, `e5t.g`, `e5ab.g`), runner
`run.ps1`, outputs `*.out`. Notation as in `aletheia/CONTEXT.md`: Case 2, D = M ∩ N, P/D ≅ C4 × C2², N = D⟨t⟩,
M/D ≅ C2², H_v := M ∩ G_v (the three maximal subgroups of M containing D), G_v = N H_v, G_v/H_v ≅ C4.

**Bottom line.** The strategy does not give a disproof. Its decisive step — that transfer compatibility forces an
isomorphism G_v → G_w to carry the marked kernel H_v to a kernel isomorphic to H_w, so that the descent theorem applies —
is **false** already in SG(128,696). The intrinsic transfer multisets remain an excellent *separating invariant*
(they separate every tested configuration), but no structural reason ties them to the hypothesis M ≅ N. What survives is a
proved reduction ("pinning principle"), a new necessary condition for a minimal witness, and computational
regularities, listed below.

## PROVED

**P1 (one-double-coset transfer identity).** If X, Y ≤ P with XY = P, then Tr_{P→Y}|_X = ι ∘ Tr_{X→X∩Y}, where
ι : (X∩Y)^ab → Y^ab is induced by inclusion.
*Proof.* A right transversal R of X∩Y in X is a right transversal of Y in P: |P:Y| = |X:X∩Y|, and Yr = Yr′ with
r, r′ ∈ X forces r′r⁻¹ ∈ X ∩ Y. For x ∈ X and r ∈ R write rx = y_r s with s ∈ R; then y_r ∈ X ∩ Y. Both transfers are
∏ y_r, taken modulo (X∩Y)′ and Y′ respectively, and the transfer does not depend on the transversal. ∎
Applied with X = G_v, Y = M (G_v M ⊇ NM = P): Tr_{P→M}|_{G_v} = ι_v ∘ Tr_{G_v→H_v}; with X = N:
Tr_{P→M}|_N = ι ∘ Tr_{N→D}. (Verified in GAP on 1,200 markings at orders 64/128 with no failure: `mackeyFail := 0`.)

**P2 (common generator).** Pick t ∈ N with N = D⟨t⟩. Since N ∩ H_v = D and N ∩ M = D, tH_v generates G_v/H_v ≅ C4 for
every v, and tM generates P/M. Hence, with transversal {1,t,t²,t³}, Tr_{G_v→H_v}(h) = h·h^t·h^{t²}·h^{t³}·H_v′ and
Tr_{G_v→H_v}(t) = t⁴H_v′. So Im Tr_{G_v→H_v} = ⟨t⁴⟩ · (1+t+t²+t³)H_v^ab, with the *same* t for v = 1, 2, 3.

**P3 (descent theorem, re-checked).** If H_1 ≅ H_2 ≅ H_3, then for an isomorphism φ : M → N the triple (N, D, φ(D)) is
a witness of order |P|/4. (D ⊴ N with N/D ≅ C4; φ(D) ⊴ N with N/φ(D) ≅ M/D ≅ C2²; D ≅ φ(D); the groups strictly
between φ(D) and N are the φ(H_v) ≅ H_v.) So in a minimal witness the H_v are not pairwise isomorphic.

**P4 (pinning principle).** Let C(G, L) be an isomorphism-invariant property of pairs (G, L), L ⊴ G, G/L ≅ C4, such that
in every witness each marked pair (G_v, H_v) satisfies C. If, in the common isomorphism type G of the G_v, all
C-kernels are pairwise isomorphic ("C pins G"), there is no minimal witness, hence no witness. Equivalently: **in a
minimal witness, G has C-kernels of at least two isomorphism types**, namely among ψ_v(H_v) (ψ_v : G_v → G).
*Proof.* ψ_v(H_v) satisfies C in G, so pinning gives H_1 ≅ H_2 ≅ H_3, contradicting P3. ∎
The property C1(G, L) := "∃ A ≤ G with |G:A| = 2, A ≅ N, L ⊄ A, and L isomorphic to a maximal subgroup of A" holds
for (G_v, H_v): take A = N; H_v ⊄ N because H_v ∩ N = D ≠ H_v; and H_v is maximal in M ≅ N.
*Corollary.* If in G the transfer triple (target type, image type, cokernel type) determines the isomorphism type of
C1-kernels ("τ-pinning"), then in a minimal witness the marked triples τ_v = Tr-type(G_v → H_v) are not all equal; if the
abelianization alone determines it ("ab-pinning"), then the H_v^ab are not all isomorphic.

## COMPUTED (GAP, SmallGroups; scripts and outputs in this folder)

- **C1 (separation; e1).** Case-2 markings with M ≅ N, N nonabelian, all three G_v^ab equal: 0 at order 64, 212 at
  order 128 (4 in ids 1–800, 208 in 801–1600, 0 in 1601–2328). In all 212 the cyclic-index-4 multiset T4 and the
  index-2 multiset T2 take ≥ 2 values on {G_1, G_2, G_3}. This agrees with the earlier reflection screen (h2eq = 0) and
  gen1 near-misses.
- **C2 (symmetric controls; e1).** Case-2 configurations with M, N nonabelian and G_1 ≅ G_2 ≅ G_3: 72 (order 64),
  0 + 704 + 4,896 (order 128). None has M ≅ N. In every one, T2(M) ≠ T2(N) and T4(M) ≠ T4(N) (31 have equal M^ab, N^ab).
  So transfer data separates whichever pair must differ, but the conclusion G_v ≇ G_w is available only through M ≅ N.
- **C3 (marked kernels are not recoverable; e7).** P = SG(128,696), marking with G = [SG(64,90), SG(64,61), SG(64,90)],
  H = [SG(16,10), SG(16,10), SG(16,14)]. Every isomorphism ψ : G_1 → G_3 (all of Aut(G_3)∘ψ₀ enumerated) maps H_1 to
  a subgroup of type SG(16,10), never to the type SG(16,14) of H_3, although some ψ maps N onto N. The C1-set of G_3 has
  exactly two members, SG(16,10) and SG(16,14), with transfer targets C2²×C4 and C2⁴ (images trivial). The same holds for the
  symmetric marking.
- **C4 (pinning on markings; e3).** Over all overgroups G_v of M ≅ N Case-2 markings: order 64, 48/48 C1-pinned;
  order 128, 600/996 (ids 1–800) and 2,560/3,168 (ids 801–1600) C1-pinned; ids 1601–2328: see addendum.
  **τ-pinning held in every overgroup (996 + 3,168 + 48).** The marked triples τ_v were never all equal
  (`tauMarkedEqual := 0` in every marking), and H_1 ≅ H_2 ≅ H_3 never occurred.
- **C5 (general 2-groups; e5, e5t).** For all G of order 32 and 64 and all types T of index-2 subgroups: C1-pinning
  fails for 3/23 (order 32) and 15/117 (order 64) pairs (G, T), 1 and 9 of them with T nonabelian. τ-pinning failures: 0
  and 0. Order 128: see addendum.
- **C6 (near-miss g9_A1, |P| = 1024; e4).** In every M ≅ N marking, H = [SG(128,658), SG(128,1622), SG(128,658)] (a 2+1
  split matching the 2+1 split of the G_v), each G_v is C1-pinned and τ-pinned, the marked triples are
  [[C2²×C4, 1, C2²×C4], [C2³×C4, 1, C2³×C4], [C2²×C4, 1, C2²×C4]], and T4 takes 2 values. By P4, pinning in G_1 *explains*
  why G_2 ≇ G_1 here: G_1 has no C1-kernel of type SG(128,1622).
- **C7 (transfer to M; e6, order 64).** Tr_{P→M} is trivial in all 1,096 Case-2 markings with M, N nonabelian (and all 16
  with M ≅ N), but the marked Tr_{G_v→H_v} is nontrivial (image C2) in the SG(64,111) markings. By P1, Tr_{P→M} = 1
  means Im Tr_{G_v→H_v} ≤ (H_v ∩ M′)/H_v′ for every v.

## CONJECTURED

- **K1 (τ-pinning), general form: REFUTED at order 128 (see Addendum C8).** The restricted form **K1′** survives: for
  every overgroup G_v of a Case-2 marking with M ≅ N, C1-kernels with equal transfer triples are isomorphic. Evidence:
  every marking overgroup at orders 64 and 128 (C4 + Addendum C9). Even if true, by P4 it only yields "the τ_v are not
  all equal in a minimal witness", which is not a contradiction.
- **K2.** In Case 2 with M, N nonabelian, Tr_{P→M} is trivial (C7; order 64 only).
- The original first lemma of H2 (T4 separates the G_v whenever M ≅ N is nonabelian and MN = P) remains consistent with
  all data (C1, gen1), but is equivalent in strength to the NO answer restricted to equal abelianizations; no proof route.

## DEAD_END

- **DE1 (recovery/descent via transfer compatibility).** The plan was to show that compatible transfer entries force
  the targets H_v^ab, then the H_v, to be isomorphic, and to descend by P3. C3 refutes the key step: in SG(128,696),
  G_1 ≅ G_3 (even by an N-preserving isomorphism) while H_1 ≇ H_3 and H_1^ab ≇ H_3^ab; transfer compatibility (P1, P2)
  holds there automatically. So compatibility does not force target isomorphism, and non-pinned C1-sets are realised.
- **DE2 (marked-triple equality).** Closing P4 with τ-pinning would need τ_1 = τ_2 = τ_3. This never holds in any
  M ≅ N marking (C4), so it cannot be proved from the Case-2 structure alone.
- **DE3 (intrinsic multisets as a proof).** T4(G_v) is an isomorphism invariant of G_v and sees M only through H_v.
  C2 shows thousands of configurations with G_1 ≅ G_2 ≅ G_3; any proof must use M ≅ N, and DE1 shows that H_v
  is not recoverable from G_v, so the multiset approach has no mechanism to import M ≅ N.

## WITNESS

None. No candidate group was produced, so evolve/evaluate.ps1 was not run.

## Consequence for the YES side (new necessary condition)

By P4 with C1, a minimal witness needs an abstract group G with two index-2 subgroups A, A′ ≅ N (possibly equal) and
C4-kernels L ⊄ A, L′ ⊄ A′ of different isomorphism types, each isomorphic to a maximal subgroup of N. In
SG(128,696) this is realised by two of the three overgroups. A search could filter seeds G by "C1-set has ≥ 2 types"
before any amalgam gluing. If K1 holds, the three marked kernels must have pairwise different transfer triples, or two
equal and one different.

## Addendum (order-128 runs completed)

- **C8 (general pinning at order 128; e5ab, all 2,328 groups).** Pairs (G, T) with non-empty C1-set: 528 + 250 + 32 = 810
  (ids 1–1000, 1001–1800, 1801–2328). C1-pinning failures: 84 + 12 + 0 = 96 (69 + 9 + 0 with G and T nonabelian).
  τ-pinning failures: 19 + 3 + 0 = **22**, so **K1 is false** in general. Example: G = SG(128,23), T = SG(64,113): the
  C1-kernels of types SG(32,5) and SG(32,12) both have transfer triple [C2×C8, C2, C2×C4]. Others: SG(128,182/184/185/186)
  with T = SG(64,112); SG(128,1006) with T = SG(64,195), kernels SG(32,23) and SG(32,24), both with triple [C2²×C4, 1, C2²×C4].
  Abelianization-pinning failures: also exactly 19 + 3 + 0 = 22. Since τ refines L^ab, every τ-failure is an ab-failure, so
  the two failure sets **coincide**: at orders ≤ 128 the transfer image and cokernel never resolve an ambiguity that L^ab
  leaves open. As a pinning invariant, the Artin transfer adds nothing beyond the abelianization of the kernel.
- **C9 (Case-2 marking overgroups, ids 1601–2328; e3).** There are 224 M ≅ N markings and 672 overgroups. 480 of the
  overgroups are C1-pinned (nTypes: 480 × 1, 192 × 2), and all 672 are τ-pinned, with tauMarkedEqual = 0 and
  HvAllIso = 0. Order-128 totals: 3,640/4,836 C1-pinned, all τ-pinned, and no marking with τ_1 = τ_2 = τ_3 or with
  H_1 ≅ H_2 ≅ H_3. So τ-pinning (K1′) holds on all Case-2 marking overgroups computed, although it fails for general 2-groups.
- **C10 (g11_B1, |P| = 4096; e4).** The first marking computed has G_v^ab all equal to C2³×C4×C8 and H_v^ab =
  [C2⁴×C8, C2³×C4², C2⁴×C8], again a 2+1 split matching the 2+1 split of the G_v (the pinning computations did not
  finish within the time box).
- **C6 completed (g9_A1).** All 64 M ≅ N markings give the identical pattern stated in C6.

**Net assessment.** H2 fails as a disproof. Its recovery step (DE1) is refuted by SG(128,696). Its pinning refinement
(transfer data pins the hidden kernel) is false for general 2-groups (C8), and where it holds it is no stronger than
abelianization-pinning. What survives is P4, a necessary condition for a minimal witness: some G_v must have a C1-set of
≥ 2 isomorphism types, and the marked H_v must not all be isomorphic. This can be used as a seed filter on the YES side.
