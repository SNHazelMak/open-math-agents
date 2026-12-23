# Review of `L4b/leaf_O6_plane_s1_eq_draft.md` (adversarial verifier, round L4b)

**Verdict: accept** for the two claimed sub-branch closures and for the exhaustive split.
The draft says plainly that the leaf is not closed. **`leaf_O6_plane_s1_eq` stays OPEN**
and its `sorry` stays. No Lean change follows from this review.

Closed: E4a (image 4, q = 4, A abelian) and E2a (image 2, q = 4, A abelian, H/A cyclic).
Both are impossible by Proposition 3. The five residuals E4b, E4c, E2b, E2c, E2d stay open.

## 1. Mechanical screen

- **The draft's script.** I reran `o6eq_check/lemma1.g` from `research\mo-163306`
  (GAP 4.16.1). The output is identical to `o6eq_check/lemma1.out` and is copied to
  `leaf_O6_plane_s1_eq_review_check.out`. All five order-8192 plane candidates satisfy
  Lemma 1(a). IdGroup numbers match the draft: M/L_M is SG(8,5) = C2³, and in cand_2
  (image 4) N/L_N is SG(8,2) = C4×C2. cand_2 has |H_M′| = 8 and |H′| = 4 with A abelian
  and H/A ≅ C4, so it is an E4a-shaped near-miss whose tops are not isomorphic. It does
  not contradict Proposition 3. The four image-2 candidates have D = L_N, as the draft's
  GAP-only observation says. None of these groups is a witness.
- **Independent screen** (`leaf_O6_plane_s1_eq_review_screen.g`, output in
  `..._review_screen.out`). Parser warnings on `One`/`Image` are noise; the runs finished
  and printed:
  - Counting invariant of Lemma 1(c), all 74 groups of order ≤ 32: `#{x : x² = 1}` is
    `4·#Ω₁(Q)` in Q×C2² and `2·#Ω₁(Q)` in Q×C4, and the two products are never isomorphic.
    Zero failures.
  - Algebraic core of Proposition 3, all groups of order ≤ 64: 451 pairs (H, E) with E
    abelian normal and H/E ≅ C4. Zero pairs have both C_H(E) = E and H′ central of
    exponent 2. Dropping C_H(E) = E leaves 357 pairs, so that hypothesis is necessary
    and the screen is not vacuous.
  - On the 89 of those pairs through order 32 in which H′ is already central of exponent 2,
    `[e, h²] = 1` for a lift h of order 4. Zero failures.

These are consistency checks, not a search for a witness. No claim is contradicted.

## 2. Sources and the do-not-cite lists

Used for the closures:
- `L3/leaf_O6_draft.md` §§1 and 8, accepted in `L3/leaf_O6_review.md` (equal-weight
  reductions "correct"; common CD facts, including K_X = Z(H_X), characteristic extrema,
  m(P) = m(N) = m(M), and the plane Z ≤ R).
- c4 H2.1 (mutual full centralizers, joins and intersections of optimal coordinates).
  Accepted in CONTEXT. I re-derived the load-bearing index chain of §8 from this plus
  M ≅ N, rather than taking the compressed "whence" sentence on trust.
- Case 2 structure and Theorem 4 from CONTEXT: every witness has P/D ≅ C4×C2², so
  M/D ≅ C2² and N/D ≅ C4.
- Skeleton `planeEqual`: s = 1, equal weight, q ≥ 4, imageN ∈ {2, 4}, and the plane
  H_M D = M. `q` is `HD.relIndex HM` = [H_M : H_D], and `imageN` is |H D : D|.

Not used for the closures, and correctly scoped where used:
- r8 Theorem 6 (faithful action on N^ab) and c2 H2.5 (minimum witness; this leaf is a
  minimum witness). Both are accepted in CONTEXT. They appear only in Lemma 1(d).
- r11 Theorem 18 is conditional. The draft's §4 only says the unaudited order-8192
  exclusion *would* combine with it. Do not cite that combination, and do not cite
  `leaf_O6_plane_s1_eq_yes.md` as a proof. The cyclic-top argument is re-derived here.

Nothing from a do-not-cite list is used: not r12 Lemmas 6, 18, 27, 31 or Remark 9.1;
not c3 H8.4 or C8; not CJ1; not H4.3 or H1.4; not the conditional class-3 power descent;
not lift-independence of b_v; not "complementary planes ⇒ cyclic kernels".

## 3. Step-by-step check

### Setup. Correct, and the index chain holds.

Equal weight gives m(D) = m(M) = m(N) = m(P), so optimal pairs keep their partners in P:
C_P(E) = A, C_P(H) = B, C_P(B) = H, C_P(C) = H_M, C_P(H_M) = C.
A is a CD member of both M and N, so A ≤ H_M ∩ H. The intersection is a CD member of P
contained in D, so it is ≤ A. Thus A = H_M ∩ H and E = C_P(A) = CB. Then
[H_M : A] = [E : C] because |H_M| |C| = |A| |E|, and |H_M| = |H|, |B| = |C| by the
kernel isomorphism. So q = [H_M : A] = [H : A] = [E : B] = [B : I] = [C : I].
Also W ≤ Z(N) ≤ B ≤ E ≤ A ≤ H_M, and [w, H_M] = Z with |Z| = 4: H_M surjects onto
P/N, N centralizes W, and the map P/N → R at w ∈ W∖R is injective (L3 §1).

### Lemma 1. Correct, with two wording nits that do not affect the closures.

(a) H_M and N are normal, so [N, H_M] ≤ H_M ∩ N ≤ D, hence ≤ L_M. The symmetric
argument gives [M, H] ≤ L_N.

(b) [D, H_M] ≤ L_M, both factors are normal, the intersection is L_M, and the product
is M. H_M/L_M ≅ M/D ≅ C2², so H_M′ ≤ L_M and H_M/L_M is central in M/L_M.
Thus M/L_M ≅ D/L_M × C2².

(c) For image 4, the same argument gives N/L_N ≅ D/L_N × C4 with the C4 factor central.
Any isomorphism M → N carries H_M to H, so D/L_M ≅ D/L_N. The products are not
isomorphic: if Q is that common factor, Q×C2² has twice as many solutions of x² = 1 as
Q×C4. Krull–Schmidt cancellation gives the same conclusion; the counting proof is the
one to encode. The Dedekind calculation for Y = L_M L_N is correct
(H_M ∩ Y = L_M, H ∩ Y = L_N, D ∩ H_M Y = Y), so M/Y ≇ N/Y either. The sentence that
image 4 would close if L_M, L_N or Y were cut out by one isomorphism-invariant rule is
a conditional reduction, not a closure. No such rule is proved.

(d) The phrase "P/N acts trivially on N/L_M" is slightly loose: that action of the
group P/N is defined only when N′ ≤ L_M. What is proved is that H_M centralizes N/L_M.
If L_M ≤ N′, both H_M and N centralize N/N′, contradicting r8 Theorem 6. So
L_M ⊄ N′. The Frattini strengthening is also correct for a minimum witness: if
L_M ≤ Φ(N), then [D, P] ≤ Φ(N), so P/N acts trivially on DΦ(N)/Φ(N), contradicting
c2 H2.5. Not used below.

### Lemma 2. The part used by E4a is correct.

[H_M : L_M] = 4 and [H_M : A] = q, with A ≤ L_M, so q = 4 forces L_M = A.
If imageN = 4 then [H : L_N] = 4 = [H : A], so L_N = A and H/A ≅ N/D ≅ C4.
If imageN = 2 then [L_N : A] = 2 and H/A has order 4, hence is C4 or C2².

The extra claim P/A ≅ D/A × C2² × C4 is true, but the write-up omits
[H_M, H] ≤ H_M ∩ H = A (both factors normal in P). One sentence. E4a does not need
the direct-product sentence; it only needs H/A ≅ C4.

### Proposition 3. Correct. This is the closure.

Assume q = 4, A abelian, and H/A cyclic. Then E = Z(A) = A and H = E⟨h⟩ with hA of
order 4.

- E is abelian and normal, so e ↦ [e, h] is a homomorphism E → E (the commutator lands
  in E and E is abelian, so the conjugation term in [e1 e2, h] is trivial). Its image
  is h-invariant, and [e, h²] = [e, h][e, h]^h lies in it. Since H/E is abelian,
  H′ ≤ E, and every commutator of H is in [E, h]. Thus H′ = [E, h].
- The kernel is C_E(h) = C_E(H) = E ∩ C_P(H) = B, because B = C_P(H) ≤ E.
  So |H′| = [E : B] = q = 4.
- Any isomorphism M → N carries H_M to H, so |H_M′| = 4. But w ∈ W ≤ H_M and
  [w, H_M] = Z with |Z| = 4, so H_M′ = Z ≤ R. Therefore H′ is central in N, hence in H,
  and has exponent 2.
- Then [e, h]² = 1 and h centralizes H′, so [e, h²] = 1 for every e ∈ E.
  Thus h² ∈ C_H(E) = H ∩ C_P(E) = H ∩ A = A, so hA has order dividing 2.
  Contradiction.

This does not use imageN. The small-group screen found no algebraic counterexample
through order 64.

**E4a.** imageN = 4 and q = 4 force H/A ≅ C4 (Lemma 2). Proposition 3 applies.
**E2a.** imageN = 2, q = 4, A abelian and H/A cyclic is exactly the hypothesis of
Proposition 3.

### Split. Exhaustive for this leaf.

imageN ∈ {2, 4} by `planeEqual`. q is a 2-power and q ≥ 4, so q = 4 or q ≥ 8.
At q = 4, H/A has order 4, so it is C4 or C2². Image 4 and q = 4 forces the cyclic
case, so there is no missing elementary cell there. The abelian C2² case at image 2
sits in E2b, which the draft correctly leaves open. The five open cells are
Lean-encodable as stated in §7.

Additional constraints that close nothing, and that I checked:
- In E4b, L_M = L_N = A, and no isomorphism fixes A, because M/A ≇ N/A.
  H/f(A) ≅ C2², so every square of H lands in f(A). The product A f(A) is A⟨h²⟩ or H
  because H/A ≅ C4 has a unique subgroup chain. "Modularity" is the wrong name for that
  chain; the claim itself is true. It is a constraint, not a closure.
- The observation that D ≤ H in the four image-2 candidates is GAP-only, as labeled.
  It is not proved in general and must not be imported.
- Section 4's order-8192 exclusion is computer-assisted and unreviewed here. It does
  not close E2b. Do not combine it with r11 Theorem 18.

### Transfer. Correct as stated.

Lemma 1(a) and (b) use only the plane H_M D = M and normality. They hold in
`leaf_O6_plane_s1_strict`. Lemma 1(c) needs image 4. Proposition 3 uses equal weight
(C_P(E) = A and B ≤ E) and does not transfer to the strict leaf.

## 4. What is not accepted

- The leaf is not closed.
- E4b, E4c, E2b, E2c and E2d are not closed.
- The order-8192 computer exclusion is not audited by this review.
- No isomorphism-invariant rule cutting out L_M is proved, so image 4 is not closed
  by Lemma 1(c) alone.
