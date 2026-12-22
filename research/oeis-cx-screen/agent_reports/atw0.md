# Wave "all terms are X" — chunk 0 screening report (atw0)

All scripts and outputs are in this folder. Every search first reproduced the OEIS data. Each counterexample check used the exact Lean definitions from `upstream/main:statements/<id>.lean`.

## Searched candidates

| id | claim | OEIS checked range | extended range (this run) | result | Lean feas. (1-10) | likely-false (1-10) |
|---|---|---|---|---|---|---|
| oeis-a214788 | if n-3 = A214787(n) then n = 8 or n is prime | only data (n < ~300); no range stated | **every n ≤ 1.5·10^9** (`a214788_seg.py`) | none. 400 composite n satisfy F(n-4) ≡ -5 (mod n): 5777, 10877, … are Fibonacci/Lucas-pseudoprime-like. For each, -5 first appears at j ≈ (smallest prime factor) - 4, so b(n) ≪ n-3. Only 8 is a hit. | 8 | 2 |
| oeis-a024451 | numerator of Σ1/p_i is squarefree | factorizations known for n ≤ ~175 | no q² divides a(n) for any prime q < 10^6, for all n with p_n < q (n ≤ 78497). Uses recurrence a(n) = a(n-1)p_n + P_{n-1} mod q², validated against brute force. | none. Heuristic: the expected number of hits for q > 2·10^4 is about 0.1. | 5 | 2 |
| oeis-a064114 | unitary weird ⇒ 10 ∣ n | first 10^6 terms (≈ 6·10^8) | **every n ≤ 10^11** (`a064114.py`). Uses a DFS over primitive unitary-abundant numbers; any unitary weird n has a primitive unitary-weird unitary divisor. Reproduces the brute-force list < 14000. | none | 4 (a non-pseudoperfect proof needs a subset-sum certificate; `decide` over the powerset only works for ω ≤ 4) | 2 |
| oeis-a372891 | anti-elite p ≥ 97 dividing no Fermat number ⇒ p ≡ 1 mod 8 | data up to 3.9·10^8 | **every prime ≤ 3·10^9** (`a372891.py`; the all-residue mode reproduces the A372891 data exactly) | none. Heuristic: p ≢ 1 mod 8 forces v2(ord_p 2) ≤ 2, so p must divide Φ_{2^s d}(2) with a short cycle length, which is very rare. | 6 | 2 |
| oeis-a203529 | sf(n-1) ∣ Π_{i<j}(c_i+c_j) (c = nonprimes) | ~11 terms of data | **n ≤ 12000** (exact p-adic valuations, `a203529.py`) | none. The minimum valuation margin is 0 only at n = 3, 4, 5 and grows steadily after that. | 9 | 1 |
| oeis-a220848 | a(n) is injective | n ≤ 10^5 | **n ≤ 3·10^7** (double 31-bit modular hash, `a220848.py`) | none. Structural note: a(n) - 1 is divisible by spf(n), so a(composite) never equals a(prime) = p + 1. | 9 | 1 |
| oeis-a117769 | Lucas numbers > 18 whose digit product is a Fibonacci number contain a 0 | 1000 terms | every Lucas index ≤ 30000 | none. The last zeroless Lucas number is L_401. | 8 | 1 |
| oeis-a321610 | count = 0 only at n = 7; a k²+kτ+τ² prime permutation exists | small n (counts) | **n ≤ 5000** (incremental bipartite matching for both forms) | none. The only failure is n = 7. The IsSquare part is already a theorem (Alekseyev's matching argument). | 3 | 1 |
| oeis-a330433 | (Goldbach ⇒) terms are odd composites | data | k ≤ 6000 (capped prime-partition DP; data reproduced) | none: no even or prime terms. Note: the comment's argument needs a Goldbach pair with p > k/3, which is stronger than the stated Goldbach hypothesis. This is a possible proof gap, not a counterexample source. | 3 | 1 |

## Skipped (reason)
- a005235, a249241, a226525: Fortune-type. Witnesses need primality or semiprimality of numbers with 30 to 100+ digits, so Lean feasibility is poor.
- a053001, a143225, a077767, a069160, a333846, a189026, a101349: Legendre/Oppermann/cube-gap, famous.
- a145231: needs a Wall–Sun–Sun prime.
- a056777: already verified to 10^12.
- a092878: Shapiro's conjecture; sInf minimality over 2^n is infeasible.
- a087485, a396696, a225040, a397755: existence claims or non-termination claims, so there is no finite witness.
- a238268: Goldbach-like.
- a352233, a179538: finiteness claims.
- a309130: about the primality of a double-Mersenne-sized number.
- a195465: checked to 10^10.
- a263722: checked to 1.2·10^8 and Goldbach-like.
- a141345: 10^4 highly composite numbers already checked, and HCN minimality is infeasible in Lean.
- a210393: a counterexample needs every prime in (S_{n-1}, S_n] to fail, with probability about (1/log n)^n.
- a361831, a375204, a250070, a293555, a357573: minimality or record proofs are infeasible in Lean (or class numbers are involved).
- a347755: checked to 327680, and a witness needs a long sequence computation.

## Best lead
No counterexample was found in this chunk. The best (still weak) lead is **oeis-a214788**. A composite witness would be cheap to verify in Lean (Fibonacci mod n by `decide`, n ~ 10^9 borderline). Composites passing the pseudoprime filter do exist, about 400 below 1.5·10^9. Still, the -5 residue always recurs early at the smallest prime factor, so a hit looks structurally unlikely. Next most fragile: **a064114** and **a372891**. Both were extended well past the published ranges (10^11 and 3·10^9) with no hit, and heuristics suggest both are true.
