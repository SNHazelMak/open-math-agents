# Wave "all terms are X" — chunk 1 screening (atw1)

All searches reproduced the OEIS data first (and, where relevant, the exact Lean definitions/offsets). **No counterexample found.** No misstatement found among the tested entries.

| id | claim | OEIS checked range | extended range (this run) | result | Lean feas. (1-10) | likely-false (1-10) |
|---|---|---|---|---|---|---|
| oeis-a203533 | sf(n-1) ∣ ∏_{i<j≤n}(c_i+c_j), c = composites | n ≤ 20 (Mathematica) | n ≤ 40000 (exact p-adic valuations for every prime q<n) | none | 4 (huge products, Nat.nth composite) | 2 |
| oeis-a203523 | sf ∣ ∏_{i<j≤n}(p_i+p_j), primes | n ≤ 20 | n ≤ 30000 (same method) | none | 4 | 1 |
| oeis-a323250 | k^3 ≡ d(k) (mod σ(k)), k>1 ⇒ k even | k ≤ 5·10^9 | parity argument: odd k must be a square; all odd squares k = m², m ≤ 5·10^8 (k ≤ 2.5·10^17) | none | 7 (if found) | 1 |
| oeis-a105402 | rad(σ(k)) ∣ k, k>1 ⇒ k even (Pomerance) | b-file (10^4 terms) | odd k must be square; all odd squares k ≤ 2.5·10^17 | none | 6 | 1 |
| oeis-a141781 | composite A120292(n) are semiprime | n ≤ 8212 | n ≤ 5 761 454 (all p ≤ 10^8): numerator=(S−1)/gcd(S−1,∏(p+1)); Ω≥3 needs an uncancelled prime ≤ cbrt(S); only n=1,13 flagged, both fine | none (heuristically provable: uncancelled small primes vanish) | 5 | 1 |
| oeis-a270072 | each Life term has a new prime factor | n ≤ 28 listed | n ≤ 2999 (gcd-stripping vs. product of all earlier terms; no factoring needed); exact Lean `step` reproduced (incl. Lean-noted corrected terms) | none | 8 (decide on concrete `rows`) | 2 |
| oeis-a108393 | ∃k: p²+k² prime < (p+1)² unless p∈{23,83,113,811} | p < 2·10^5 (Lean note) | all primes p < 2·10^8 | none (exceptions still only 23,83,113,811) | 8 | 1 |
| oeis-a220847 | Engel-numerator sequence injective | n ≤ 100 | n ≤ 2·10^5 (num is already reduced: sum ≡ 1 mod n) | none | 6 | 1 |
| oeis-a398768 | no-0/1-digit k with prod·sum ∣ k ⇒ even | terms < 10^14 (via A049102 b-file) | all k with digits in {3,5,7,9}, ≤16 digits | none | 9 | 1 |

## Skipped (with reason)
- Famous/astronomical: a014085, a143226 (Legendre), a127441 (Oppermann, >6.7·10^18), a182134, a245396 (Firoozbakht), a252477 (Andrica), a339817 (Lehmer totient), a374670 (Collatz), a357039 (needs Goldbach-strength; x=pq gives x'=p+q), a185351 (odd perfect numbers), a348429 (Simmons), a083876 (checked < 2^64), a051451 (twin primes, n≤1000, counts grow).
- Witnesses huge / Lean-infeasible: a108518, a087200 (factorial/primorial + m; composite m would need m ≥ p_{n+1}^2 — essentially impossible), a047802 (terms only to n≈13), a249903 (a(5) ≥ 3^877000), a330777 (needs full factorizations of 600+-digit Lucas numbers), a238506 (primality of primorial-size numbers; count ≈10 each n), a357600 (class groups), a326929 (a(14) > 10^18).
- Non-finite / existential witnesses: a064402, a189027, a229019 (non-merging), a305058, a363011 (needs a lex-earliest sequence to 10^5+ terms in Lean).
- Robust by heuristics: a060064 (needs a gap ≥ 2n right after the first gap > n; Lean infeasible), a210394 (Sun; would need every prime in (S_{n-1},S_n] to fail), a284919 (multiples of 6 have many Goldbach pairs), a361897 (checked to 10^7), a380974 (decaying expected count; Branicky to ~10^22).

## Notes
- Parity reductions (a323250, a105402): if k is odd and not a square, σ(k) is even; then k^3 − d(k) is odd (d(k) even) resp. 2 ∣ σ(k) but 2 ∤ k, so only odd squares can be counterexamples. Search code validated against brute force (reproduces 2,110,…,153216 and 6,28,30,… when run on plain k).
- a203523/a203533 checker validated by detecting the known violation for x_i ≡ 1 (n=4, q=3).
- Scripts: a2035xx.py, oddsq.py, a141781.py, a270072.py, a108393.py, a220847.py, a398768.py; outputs *.out.

## Best lead
None of this chunk looks fragile. The only weakly plausible one is a203533 (composites): the first-order margin for v_q is ≈ n²/(2q) on both sides (unlike primes, where it is n²/(2(q−1)) vs n²/(2q)), but it holds through n = 40000. a270072 and a108393 would be the cheapest to formalize if a witness existed, but neither is close to failing.
