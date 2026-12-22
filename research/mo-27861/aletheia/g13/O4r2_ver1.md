# O4r2 — Verifier report 1 (independent)

**Verdict: correct.** Every proof step in `O4r2_gen.md` checks out by hand. I found
no fatal or serious gap. An independent GAP replay of the whole computer-assisted
part gave the same outcome: all 56,642 binary sources were reclassified from
scratch, all 877 partner computations were rerun, and there were 0 disagreements
and 0 survivors. Direct brute force at orders 32 and 64 also agrees, and so does
a random lemma sweep at order 128. The result is new relative to the background
list: O4 Corollary C still left the 256/384 residues and assumed a centre
hypothesis, and the exhaustive census covers only cycles whose members **all**
have order ≤ 511.

## A. Step-by-step audit

1. **§1 reduction (fine).**
   - s ≤ 511 is excluded by the census of plain cycles within 511.
   - G is nilpotent by the O5 computational corollary, since (G, Aut G) is a
     nonconstant periodic tower. P is nilpotent by O1.
   - Prime separation follows O2 §1 (verified), using Helleloid Theorem 5.1.
     Each Aut(G_p) is nilpotent because it is a direct factor of P.
   - Odd Sylows are excluded as follows. For p = 3, 5, 7 the orders are 9…243,
     25, 125, 49 and 343; for p ≥ 11 only p² ≤ 511 is possible, and C_p² has
     GL₂(p). So G is a 2-group with 2 ≤ k ≤ 8.
   - The abelian case is excluded by O2 (both members would have class ≤ 2).
   - P has class ≥ 3 by O2 §2 together with n < s.
2. **(E) (fine).**
   - Each τ_b is an injective endomorphism: if x·b(xF) = 1 then x ∈ W ⊂ F, so
     x = 1.
   - The maps τ_b compose additively, giving T ≅ Hom(V, W).
   - Conjugating gives α τ_b α⁻¹ = τ_{α_W b α_V⁻¹}, so a central α acts as the
     same scalar on V and W. Over F₂ that scalar is 1.
   - f(x) = x⁻¹α(x) is a central homomorphism into Z∩F that kills W, and it
     factors through X^ab, so f(x)^{2^b} = 1.
   - Applying f to an element of order 2^j in Z∩F gives an element of order
     dividing 2^{j−1}. Hence f^i(x)^{2^{b−i+1}} = 1 and f^{b+1} = 1.
   - Binomial formula: v₂ C(2^b, i) = b − v₂(i) ≥ b − i + 1. So α^{2^b} = 1.
   - Applying (E) in both directions of the two-cycle gives equal centre
     exponents 2^a dividing both abelianization exponents. This step does not
     even need A to be a 2-group.
3. **(R) (fine).**
   - |A : C_A(I)| ≥ |I : Z(I)| ≥ 4 because X/Z is nonabelian.
   - T and Z(A) both lie in C_A(I). A cyclic subgroup of order exp Z(A) meets
     the elementary abelian T in at most 2 elements, which gives
     |A| ≥ 2^{dt+1}·exp Z(A).
   - Retraction: two central involutions that are independent mod Φ split off
     C₂², whose order-3 automorphism contradicts A being a 2-group. If
     r − t = 1, X = K × C₂ with K nonabelian, so d ≥ 3.
   - Together these give dt ≥ min(2r, 3(r−1)).
4. **(H) (fine).** |Out P| ≥ 2 by Gaschütz, so c ≥ 2s/n. The map α ↦ f is an
   injection of Z(Aut G) into Hom(G^ab, Z(G)), and the gcd product formula for h
   is correct.
5. **a = 1 branch (fine).** P is the unique maximum of the 2-orbit, so P1 (round
   12, verified) applies.
   - P1 gives m ≥ 11, d ≥ 2, u ≥ r(d−1)+1, v ≥ 2 and B ≤ F.
   - The chain Z ≤ B ≤ J∩F ≤ F gives m ≥ d+r+u+v ≥ 2r+5.
   - (H) with c = 2^r gives k ≥ m−r+1 ≥ (m+7)/2 ≥ 9, contradicting k ≤ 8.
   - The value m ≥ 11 is essential here: m ≥ 9 alone would only give k ≥ 8.
6. **a ≥ 2 branch (fine).** 2^{m−k+1} ≤ c ≤ 2^{ar} forces r ≥ R. Applying (R)
   to X = P with A ≅ G (a 2-group, P of class ≥ 3) and exp Z(G) = 2^a gives
   k ≥ dt + a + 1. Since min(2r, 3(r−1)) is monotone in r, this yields test (B).
   The code computes R = ⌈(m−k+1)/a⌉ correctly.
7. **(I) (fine).**
   - The maps x ↦ xφ(xZ) for φ ∈ Hom(Q, Z(P)) form a group ≅ Hom(Q^ab, Z(P))
     that centralizes Inn P.
   - The intersection with Inn P corresponds to Z₂(P)/Z(P) = Z(Q).
   - So D(P) divides |Aut P| by Lagrange.
8. **Code logic (fine).**
   - The predicates in `O4r2_expand.py`, `O4r2_check.g` and
     `O4r2_check_extra.g` match the proof: hom: hn < 2s; exponent: exp Z ∤ exp
     G^ab; outer: cn < 2s (written as 128c < s at n = 256); I: n mod D ≠ 0;
     exp: exp Z(P) ≠ exp Z(G).
   - The "base" category reuses only non-role decisions, and the 6 role rows
     were genuinely retested.
   - The O4-only "partner order" filter in `O4r2_filter.py` uses the O4 centre
     roles. That is legitimate for the O4 sub-statement and is not used by the
     unrestricted theorem.

## B. Independent recomputation (files `V1_*`)

9. **Source extraction (`V1_src*.txt`).** I wrote my own parser of
   `search/out/ag_2^k_*.txt` and checked ID completeness against `nr_*.txt`. It
   gives the same counts: 3 sources at order 32, 140 at 64, 2,040 at 128 and
   54,459 at 256 (noncyclic, |Aut| a power of 2, s > 511).
10. **Partition from scratch (`V1_part*.g/.out`).** GAP recomputed Z(G) and G^ab
    invariants directly, so the `O4_check3` data was not reused. I applied the
    tests in a different order (abelian, elementary, exponent, hom, (B)). The
    result left 877 rows needing a partner test. This set is exactly the 671
    O4r2 GAP rows plus 206 of their "base" rows. Every O4r2 GAP row is in my
    set, and no row outside the union was missed.
11. **Full partner replay (`V1_pt*`, `V1_pf*`).** I rewrote the partner tests
    and ran them on **all 877** rows.
    - My rejection counts: 726 exp, 85 I, 53 outer, 10 abelian, and 3 direct
      Aut computations.
    - The direct computations are (256,499) → 12288, (256,501) → 12288 and
      (256,6631) → 65536, all ≠ 256.
    - c, exp Z(P), tags and values agree with `O4r2_check0–3.out` on all 877
      rows (0 diffs).
    - The six former role rows give D(P) = 2048 (322, 323, 350, 351) and 4096
      (368, 381), as stated.
    - No survivors.
12. **Brute force (`V1_brute.g/.out`).** For all 143 sources at orders 32 and 64
    I computed |Aut(Aut G)| directly, without any lemma. None equals |G|, so
    there is no two-cycle. This independently confirms the elementary-centre
    (P1) branch and the (B)/(E) filters at these orders.
13. **Lemma sweep (`V1_lemma.g/.out`).** I checked 394 random nonabelian groups
    of order 128 with |Aut| ≤ 2²², whether or not Aut is a 2-group. There were 0
    violations of (E), (I), the first inequality of (R) (class ≥ 3), or the
    rank inequality (2-group Aut).

## C. Judgement of the screen

14. **The screen is partial but sound (fixable/cosmetic).**
    - `O4r2_screen.g` does check the lemmas (I), (E) and (R) on all sources of
      order ≤ 64 and on the embedded ID sets. It also checks the odd-prime
      exclusion completely and the elementary arithmetic.
    - It runs the full two-cycle test only on the embedded 157 + 714 IDs and on
      groups of order ≤ 64 with s ≤ 16384.
    - It does **not** re-derive the census-based partition of the ~56k order
      128/256 sources (the hom/elementary/exponent/(B) decisions). Completeness
      of the embedded lists therefore rests on the Python partition.
    - So the screen alone does not test the whole claim. Finding 10 closes that
      gap independently.

## D. Minor issues

15. **Cosmetic: notation clash.** §3 writes "m" for log₂|P| next to "in the
    notation of P1", but P1 uses m for the outer-count quantity in its (6).
16. **Cosmetic: implicit hypothesis.** The second part of (R) silently needs A
    to be a 2-group. It is satisfied in the application, and the stated setup
    in §2 does assume it.
17. **Cosmetic: dependencies.** The theorem depends on verified internal results
    (O1, O2, O5 corollary, P1), on the census, and on Helleloid Theorem 5.1 and
    Gaschütz. All of these are in the verified background or the literature.
