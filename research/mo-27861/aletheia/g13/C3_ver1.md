# C3 — verifier report 1 (independent)

**Verdict: correct.** The claim is a finite census statement. I reproduced it exactly with a second, independent
GAP route. The "no orbit inside F" corollary follows from strict order growth. The scope is narrow: see findings 5 and 6.

## What I re-ran (all in g13, all time-limited)

| script | content | result |
|---|---|---|
| `C3_screen.g` (rerun) → `C3_v1_screen_rerun.out` | the generator's screen, unchanged | `SCREEN PASS` (about 1 min) |
| `C3_v1_indep.g` → `C3_v1_indep.out` | independent filters and Aut computation (details below) | identical result: fam 56/262, pg3 6/43, bad 0, profiles {3^7:2, 3^8:3, 3^9:1} and {3^8:5, 3^9:5, 3^10:28, 3^11:5}, the same 49 IDs as `C3_check9.out` |
| `C3_v1_small.g` → `C3_v1_small.out` | brute-force analogue: all non-abelian p-groups of order 2^3..2^7, 3^3..3^5, 5^4, 5^5 with Aut a p-group, listing those with \|Aut P\| ≤ \|P\| | see finding 7 |
| parse of `C3_check1..8.out` (broader filter cl ≥ 3, \|Z\| ≥ 9, any d) | minimum \|Aut\| over the 25 + 1,346 groups whose Aut is a 3-group | 729: min 2187; 2187: min 6561; **no case with \|Aut\| ≤ \|P\|** |

How `C3_v1_indep.g` differs from the screen:
- d(P) = 2 is tested as `Index(G, FrattiniSubgroup(G)) = 9`, not through `AbelianInvariants`.
- The class is taken from `Length(LowerCentralSeries)`.
- |Aut P| comes from the AutPGrp package (`AutomorphismGroupPGroup(G).size`), not from `AutomorphismGroup`.
- "Aut is a 3-group" is tested as "|Aut| is a power of 3".

## Findings

1. **(none fatal / none serious).** Every proof step checks:
   - (a) For a p-group, the number of AbelianInvariants equals d(G/G'G^p) = d(G). This holds for every p-group, not only those that pass the other filters.
   - (b) For each of the 49 IDs, the exact census gives |Aut P| ≥ 3|P|.
   - (c) A periodic orbit inside F would therefore have strictly increasing orders around a closed cycle, which is impossible.
   - The catalogue sizes (504, 9,310) are correct.

2. **Cosmetic.** Proof item 1 says the AbelianInvariants test is "precisely d(G) = 2 for the groups retained by the other filters".
   - The test is valid for all p-groups, so the qualifier is unnecessary.
   - "In this catalogue run it is also checked directly by the decomposition of the abelianization" is vague. No script performs a separate check.
   - My Frattini-index check confirms the same family (56 / 262).

3. **Cosmetic.** The broader chunks `C3_search729.g` and `C3_search2187.g` count only **equal**-order cases (`Size(A) = n`), not |Aut| < |P|.
   - So "zero same-order cases" alone does not establish growth for the broader family.
   - I parsed the logs: every one of the 1,371 broader-filter groups with a 3-group Aut has |Aut| ≥ 3|P|. The stronger statement is true, but it was not what those scripts tested.

4. **Cosmetic.** The broader chunk summaries are consistent with the text:
   - Order 729: 287 = 56+108+95+28 filtered groups, 25 = 6+13+5+1 with a 3-group Aut.
   - Order 2187: 7,035 filtered groups, 1,346 with a 3-group Aut.
   - The 43 "d 2" lines across checks 5–8 match `C3_check9`.
   - Coincidence noted: the d = 2 groups of order 729 all lie in IDs 1–126. This is consistent with the census being ordered by rank.

5. **Fixable (scope and relevance wording).** The corollary excludes only orbits that lie **entirely** in F. That needs |Aut P_i| ∈ {3^6, 3^7} at every step, which the census already refutes for the d = 2 family.
   - The real content is the bound |Aut P| ≥ 3|P| on F.
   - The corollary says nothing about a cycle that passes through F and leaves it. The text says so honestly in "Relevance".
   - For the order-729 half, the Phase-0 literature constraint ("odd members have order ≥ 3^7") already excludes order-729 members from any cycle, so that half adds nothing for cycle exclusion.
   - The non-trivial new piece is the order-2187 census.

6. **Cosmetic (novelty).** That |P| divides |Aut P| for groups of order p^7 is classical (the divisibility results of Gavioli et al.).
   - Strict growth for this filtered family is not in the background list.
   - So the claim is a new but modest exact census. It is not merely "known".

7. **Positive counter-check (the screen is not vacuous; the result depends on the prime).** At p = 2, the analogous filter does contain groups with |Aut P| = |P|:
   - non-abelian 2-groups with a 2-group Aut and |Aut| ≤ |P|: (8,3), (16,6), (16,8), (32,11), (32,17), (64,31), (64,51), (128,133), (128,160);
   - the class-3, d = 2 examples with |Z| ≥ 4 are (32,11) with Z of order 4, (64,31) with Z of order 8, and (128,133) with Z of order 16. They are all equal-order, so none has a smaller Aut.
   - No 3-group or 5-group of order ≤ 3^5 or 5^5 has |Aut| ≤ |P|.
   - So the p = 3 statement is genuinely prime-specific, and a filter of this kind can in principle catch equality cases. The 2-group equality cases have order ≤ 128 and are already covered by the ≤ 511 Aut-graph certificate.

8. **Screen judgement.** `C3_screen.g` tests the claim itself:
   - the catalogue sizes, the exact family and 3-group-Aut counts, the strict inequality |Aut| > n for every member, and the exact multiset of Aut orders;
   - it fails on any mismatch.
   - Weakness: it uses the same GAP primitives as `C3_check9.g`, so it is not independent of the generator's run. My AutPGrp/Frattini route closes that gap.
