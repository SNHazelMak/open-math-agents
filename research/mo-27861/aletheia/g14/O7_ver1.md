# O7 — verifier report 1

**Verdict: correct.** Every proof step was checked by hand. The GAP screen was re-run, and four independent
counter-checks were added (scripts and transcripts `O7_ver1_*.g/.out` in this folder). No counterexample
or gap that affects the result was found.

## Step-by-step audit

* **§1 reduction.**
  * O5 §6 gives that G is nilpotent; O1(A) makes every member nilpotent; O2 §1 (Helleloid) separates the
    primes. Sound.
  * The odd primes are excluded correctly. The complete list of noncyclic odd prime-power orders ≤ 511 is
    3^2..3^5, 5^2, 5^3, 7^2, 7^3, and C_p^2 for 11 ≤ p ≤ 19, where inversion has order 2. These Sylows lie
    in G itself, so the order bound applies to them.
  * There is an edge X → A with |X| ≥ 512 and |A| ≤ 256 because 2-groups of order < 512 have order ≤ 256,
    and check3 excludes cycles inside orders ≤ 256 (no decrease; the 17 equality edges were resolved).
  * Class ≥ 3 for X follows from the O2 Lemma: |Aut P| ≥ |P| for class-2 and noncyclic abelian P.
* **(2) exponent bound** (re-proved inline). Checked in detail:
  * The shifts by Hom(V,W) are automorphisms, because the kernel is in W ⊆ Φ.
  * Commuting with rank-one shifts forces the actions on V and W to be the same scalar, which is 1 over F₂.
  * f is a homomorphism into Z ∩ Φ and kills W.
  * The order-halving under f holds: the involutory power of a value lies in W.
  * The binomial expansion is correct: the exponent of f^k is C(u,k-1)+C(u,k)=C(u+1,k), and
    v₂C(2^e,i) = e − v₂(i) ≥ e − i + 1.
  * W ≠ 1 holds for all relevant Y, since elementary abelian Y has a non-2-group Aut.
  * Periodicity then gives (3).
* **§2.** Checked:
  * C_A(Inn X) is the group of invertible central shifts, and |A| ≥ J|C| since C ∩ Inn = Z(Inn).
  * The h shifts killing Z are invertible.
  * Block-triangular invertibility on V ⊇ E.
  * The determinant is a polynomial on H/2H with p(0) = 1. The top-monomial summation argument gives a
    fraction ≥ 2^{-t} ≥ 2^{-b} of nonzero values.
  * d(X) = d + b; one Hom pair contributes 2^a by (3), giving (4).
  * Gaschütz gives |I| ≤ 128.
  * exp Z(I) | exp Z holds via [x^k, y] = [x, y]^k.
  * The 12 kernel types match a + rd ≤ 7 with d ≥ 2.
* **§3.**
  * The marked-extension count is the standard description of H²(I,Z). The fibre over φ ∈ Hom(M,Z) has
    size |Ext(I^ab,Z)| = |Hom(I^ab,Z)| = h, as claimed.
  * The surjectivity of F → S, the identification T ≅ M, and the criterion that the centre depends only
    on φ are all correct.
  * For the orbit–stabilizer step: the kernel of Aut X → Aut I × Aut Z is the h shifts killing Z. Hence
    Σ_X q/|Aut X| = b_*, which gives (5) and the strictness.
* **§4.**
  * Because b_* ≤ m−1, pairs with q ≥ 256m are excluded.
  * There are two ties (q = 256·b_* = 6144). Each has two nonisomorphic exact-centre middle groups
    (different exponent or |γ₃|), so the inequality is strict, which is a contradiction.

## Findings

1. **(cosmetic) Not strictly self-contained.** The proof depends on prior verified results: O5 §6
   (computational corollary), O1(A), O2 §1 and the O2 Lemma for class ≤ 2, and the census data
   `search/out/ag_*.txt` (|Aut| for all 2-groups ≤ 256). None of these was re-derived here. The census
   was cross-checked indirectly, because finding 6 uses it and is consistent with it.
2. **(cosmetic) §3 presentation.** The step "the only ambiguity is changing generator lifts" compresses
   the standard Hopf/UCT classification of central extensions. It is correct, but a citation would help,
   e.g. Brown, *Cohomology of Groups* IV.3, or Karpilovsky. The identity "h classes per φ" is
   |Ext(I^ab,Z)| = |Hom(I^ab,Z)|.
3. **(cosmetic) Relevance paragraph.** The paragraph says a noncyclic 2-group X with |X| ≥ 512 and
   exp X^ab ≥ exp Z(X) cannot have |Aut X| ≤ 256 "by §§1–4". This is true, but the class ≤ 2 and abelian
   cases need the O2 Lemma, not §§1–4.
4. **(cosmetic) Tie groups.** In the two tie pairs, (3) actually fails for the realised groups. For
   example, (32,2) with Z = C2×C8 gives X^ab = C4³, with exponent 4 < 8. So these could also be excluded
   by (3) directly. Not needed.
5. **Screen adequacy.** `O7_screen.g` re-derives the kernel types and re-enumerates all 908 pairs with
   the paper's filter. For the 37 refined pairs it builds every pushout from individual maps
   (independently of check2's kernel/injection formula) and tests the actual centre orders and the tie
   profiles. It also sanity-checks (2), (4) and (5) on small groups. So it tests the computational part
   of the claim faithfully. It does not test the census step (check3 does) or the theoretical reductions
   of §1. Re-run: `O7_ver1_screen_rerun.out` = `SCREEN PASS`.

## Independent counter-checks (all pass)

6. `O7_ver1_count.g` tests the exact identity Σ_{X} q/|Aut X| = b_* behind (5). It sums over all
   nonabelian X of order N with given (X/Z(X), Z(X)), uses census |Aut X|, and computes b_* by brute
   force over **all** maps M → Z. Results:
   * orders 8, 16, 32, 64: all 1 + 3 + 10 + 27 keys equal;
   * order 128: 82 of 88 keys equal, 6 skipped with m > 2048.

   There are **0 mismatches**. This verifies the §3 counting (and the census) directly.
7. `O7_ver1_bound.g` tests (4) against the census |Aut X| for **every** class-≥3 2-group of orders 16–256
   (1,526 groups up to 128, plus 24,328 at order 256). It checks:
   * the determinant bound J·|H|/2^b;
   * the shift bound J·h;
   * the rank bound J·2^{a+rd−1} when exp B ≥ exp Z;
   * Gaschütz;
   * exp Z(I) | exp Z.

   There are no violations. The bound is attained (ratio 1) in many cases, for example 7,292 at order
   256, so it is sharp but valid. No noncyclic 2-group of order ≤ 256 has |Aut| < |X|.
8. `O7_ver1_exp.g` tests (2) on every noncyclic, non-elementary-abelian 2-group of order 8–64, and of
   order 128 with |Aut| ≤ 4096 (1,783 groups in total). There are no failures.
9. `O7_ver1_tie.g` handles the two tie pairs directly. It builds all 24 exact-centre pushouts for each
   and computes |Aut| for the representatives of their invariant classes:
   * (32,2) with C2×C8: min |Aut| = 32768;
   * (128,2) with C2²: min |Aut| = 4096.

   Both are far above 256, which confirms the strictness argument concretely.

## Conclusion

The proof is complete and correct modulo already-verified background results (O1, O2, O5) and the
census data. It extends O4r2 (period 2) to every period, so it is not in the background list.
