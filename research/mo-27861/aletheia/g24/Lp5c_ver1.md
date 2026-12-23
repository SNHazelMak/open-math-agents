# Lp5c — independent verification (ver1)

**Verdict: correct.** I found nothing fatal or serious. There are two fixable caveats about census coverage and some cosmetic notes.

The screener result was "writer-failed", so I did not rely on it. All the evidence below comes from my own hand checks and my own GAP runs (files `Lp5c_v1_*`).

## Hand verification of the proofs

1. **§4 theorem (no member of a nonconstant periodic p-group orbit is elementary-abelian-by-cyclic): verified step by step.**
   - Membership in E_p follows from L2p4 (a(Aut P) ≥ a(P)), with |P| ≥ 2^9 from P3.
   - For odd p, the involutory-automorphism argument agrees with Lop2 §3.
   - p = 2 argument:
     - M is a maximal elementary abelian subgroup of maximum rank, and there is at most one other maximum.
     - The count (d-1)r ≤ l+ ≤ r forces d = 2 and a single Jordan block.
   - Case split. The cases D > N, D = N = k and D = N > k are exhaustive. |P| ≥ 128 forces D ≥ 8, which is needed for the (Z/8)^× characters.
   - In the D = N > k case:
     - H ⊇ T, and d(H) ≥ 4 from four independent characters: λ mod 8 (two characters), the linear coefficient of u/f_λ, and the constant term of v.
     - The index is ≤ 2, and Schreier then gives d(A) ≥ 3.
     - The central involution lies in A'.
     - The escape bound a(Aut A) ≥ k + d(A) − 2 > k holds.
   - No gaps found.
2. **§1 (1) a(P) ≥ p^{d−1} − p + 1 and log_p|P| ≥ d + p^{d−1} − p: verified.** This covers the cocycle argument, including the degenerate case r = h = ε = t = 1 and the dual cyclic-module bound dim T ≤ p.
3. **§1 test (3) for cyclic pullbacks: verified.**
4. **§2 family P(k,D): verified.** The automorphism description, the four characters, Z(A) = C ≅ C_{2D/N}, the upper bound via j ≥ 3, and a(Aut A) ≥ k+2 all check out.
5. **§3 wreath control C2≀C_N, N ≥ 8: verified.** The upper bound holds, including the s = 2 case and the j = 4, N = 8 subcase.
6. **§5 filters are sound.** The Inspect5 tests, native tests 1–4, the exactness of Rank5 and the clique equivalence all hold up. The table arithmetic is consistent and the native count vector sums to 413804.

## Independent computation

My rank routine `VRank` is an exact elementary-rank computation by centraliser recursion. It is checked against brute force at orders 16, 32, 27 and 81 (`VRANK SELFTEST OK`). An earlier draft had a memoisation bug; I fixed it and re-ran every job.

7. **Seeds (`Lp5c_v1_seeds.out`).** For 256.328, 256.330, 512.871 and 512.1714, a(P) = a(A) and A is a 2-group. The data match the table. |Aut A| and a(Aut A) are:

   | Seed | \|Aut A\| | a(Aut A) | Exceeds a(A)? |
   |---|---|---|---|
   | 256.328, 256.330, 512.871 | 2^17 | ≥ 10 | yes |
   | 512.1714 | 2^18 | ≥ 11 | yes |

   Identifications: P(5,8,1) ≅ 256.328, P(5,8,0) ≅ 256.326, P(5,16,1) ≅ 512.871 and P(6,8,1) ≅ 512.1714.
8. **Family (`Lp5c_v1_fam.out`), exact ranks.**

   | (k,D) | P (order,a,…) | A (order,a,…) | Z(A) | Result |
   |---|---|---|---|---|
   | (5,16) | (512,5,…) | (4096,5,…) | C4 | equality |
   | (6,16) | (1024,6) | (16384,6) | C4 | equality |
   | (5,32) | (1024,5) | (8192,5) | C8 | equality |
   | (7,8) | — | (32768,7,…), d(A) = 6 | — | equality |

   - These confirm a(P) = a(A) = k, |A| = D·2^{2k−2} and Z ≅ C_{2D/N}.
   - Edge cases:
     - k = 3, 4 give a(A) > k, consistent with the hypothesis k ≥ 5.
     - The untwisted variant (7,8,0) is strict.
9. **Wreath (`Lp5c_v1_wr.out`).** For C2≀C8: |P| = 2048, |A| = 2^16, A is a 2-group, and a(A) = 8 = N. This matches §3.
10. **Independent censuses with minimal filters only (class ≥ 3, Ω1Z ≤ Φ, a ≥ dr):**

    | Order / range | Aut calls | Equality cases found |
    |---|---|---|
    | 64 | 32 | none |
    | 128 | 178 | none |
    | 512, d = 2 (all IDs 2..2044) | 1222 | exactly {871, 1714} |
    | 729 | 89 | none |

    Each agrees with the author.
11. **Counter-check of (1), (3) and a ≥ dr (`Lp5c_v1_ineq.out`).** I tested all nonabelian groups with S ≤ Φ and a_p(Aut) ≤ a_p(P) at orders 8, 16, 32, 64, 27, 81, 243 and 625.
    - There were 0 violations.
    - The only equality cases are small class-2/3 groups with d = 2 and r = 1, and none of them has a p-group Aut. No counterexample.

## Caveats

12. **(fixable) Order 512 with d = 3 (IDs 2045..60903) and order 2187 rest only on the author's filters.** These are the native C# filter, cross-checked on a 166-ID sample by `Lp5c_check6` ("SCREEN PASS"), and the logs `Lp5c_check3/4`. I re-ran d = 2 at order 512 and order 729 independently, but not these ranges. The census statement should say that d = 3 coverage depends on the native filter.
13. **(cosmetic) "Rank by theorem" in the author's logs.** Some log lines record a rank as "by theorem" rather than computed. The write-up should cite the result used.
14. **(cosmetic) Novelty.** The odd-p half of §4 restates Lop2 §3. The p = 2 exclusion of elementary-abelian-by-cyclic orbit members, and the two-step-escape family, are new. The claim is therefore not trivial or known.
