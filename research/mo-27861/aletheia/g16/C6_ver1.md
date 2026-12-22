# C6 — verifier report 1

Verdict: **correct**. The bounded census holds exactly as stated in the
Claim. The surrounding "relevance" wording has one fixable overstatement
(finding 6), which my extra computation closes empirically.

## Findings

1. **Extension lemma (no issue).** Choose a lift t. Conjugation by t
   gives θ with θ^q = 1, because t^q ∈ A and A is abelian. The element
   z = t^q is θ-fixed. Replacing t by ta changes z to z·N_θ(a). Conjugating
   by α ∈ Aut A transports (θ, z) to (αθα⁻¹, α(z)). It is therefore
   exhaustive to take one θ per Aut(A)-class of elements of order dividing
   q, and one z per coset in A^θ/N_θ(A). N_θ(A) ≤ A^θ, so `RightCosets` is
   well defined. Every family in the claim has a > b, so A ≅ C_{2^a}×C_{2^b}
   is presented correctly.
2. **Decoding of θ and z into presentations (no issue).** The author's
   `DecodeInv` reads pcgs exponent vectors as x^i y^j. I checked this
   decoding against every element of A for all 24 (a,b) shapes, and for
   cyclic A of orders 2^5–2^11. It is correct in every case
   (`C6_ver1_dec.g/.out`). Each built group is also checked to have order
   |A|q.
3. **Filters and Aut order (no issue).** The scripts test class ≥ 3,
   `Exponent(Centre) ≥ 4`, and |P|/|Z| ≥ 16, matching the stated
   hypotheses. `AutomorphismGroupPGroup(P).size` is |Aut P|; the `.group`
   field is not used.
4. **Bookkeeping (no issue).** All 24 rank-two `SUMMARY` lines and 16
   metacyclic `META_SUMMARY` lines in the output files reproduce the table:
   486/146, 2168/908, 480/104, total 3134/1158, with 0 hits everywhere.
   C6_check6 was killed after three rows; its fourth row (a=7,b=3,q=4)
   completed in `C6_check6_last.out`. The ranges of a are correct for
   m = 9..12.
5. **Independent brute force at order 512, written from scratch**
   (`C6_ver1_lib.g`, `C6_ver1_b*.g/.out`, `C6_ver1_s*.g/.out`). The builder
   maps elements to words through a lookup table, and enumerates *all* θ
   with θ^q = 1 and *all* z ∈ A^θ, with no class or coset reduction.
   * Fully enumerated, all with 0 hits:

     | case | pairs | eligible |
     |---|---:|---:|
     | [128,2], q=2 | 1056 | 16 |
     | [64,2], q=4 | 832 | 108 |
     | [64,4], q=2 | 3360 | 512 |
     | metacyclic, q=2 | 388 | 0 |
     | metacyclic, q=4 | 264 | 2 |
     | metacyclic, q=8 | 176 | 6 |
     | metacyclic, q=16 | 96 | 28 |

   * Positive control: on [128,2], q=2 with the filters removed, 384 pairs
     have |Aut P| = |P|. These are the C4 / modular-type groups, so the
     pipeline can detect hits.
   * [32,4] q=4, [32,8] q=2 and [16,8] q=4 exceeded the time limit as full
     brute force. Uniform random samples of 400 pairs each (254, 313 and 234
     eligible) gave 0 hits.
   * The screener's pass (3134/1158 reproduced, 68 AutSucc samples, mutant
     rejected) is consistent with this.
6. **Fixable: overstatement in the "In particular" and "Relevance"
   sentences.** The claim says the three filters are *exactly* necessary
   conditions from P2/P3/S1, so that the census "excludes every group in
   these families satisfying all of P2/P3/S1". Per P2 and P3, exp Z ≥ 4 is
   forced only when no centre on the orbit is elementary abelian. In the
   elementary-centre case (e = 1) the bound is |P| ≥ 2^11 with class ≥ 5.
   At orders 2048 and 4096 the filter exp Z ≥ 4 therefore discards
   potentially relevant groups.
   * The census itself is unaffected, because it states its hypotheses
     explicitly.
   * The relevance claim needs either a restriction to m ∈ {9,10} for that
     condition, or the extra case.
   * I ran the extra case (`C6_ver1_elem.g`, `C6_ver1_e2–e4.g`): class ≥ 3,
     elementary centre, |P:Z| ≥ 16, all families, orders 2048 and 4096.
     There were 0 equal-order hits in every row except metacyclic q=16 at
     order 2048, which hit the time limit; the same row at 4096 completed
     with 0 hits.
   * Suggested fix: state the e = 1 case separately, or weaken the "exactly
     necessary" wording.
7. **Cosmetic.**
   * The wording "the requested equal-order first edge" depends on the
     brief. Equality |Aut P| = |P| is not shown to be necessary for every
     cycle member.
   * The |P:Z| ≥ 16 condition comes from P3's "D8 is fixed and hence
     absent" together with class ≥ 3. A one-line citation would help.

No fatal or serious errors were found.
