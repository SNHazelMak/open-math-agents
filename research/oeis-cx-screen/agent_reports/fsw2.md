# fs_chunk2 counterexample screen (fsw2)

Scripts: this folder (`phi_scan.py`, `a304689.py`, `a175931.py`, `a380354.py`, `a267826.py`, `a358619.py`, `a254337.py`; others run inline). Logs: `*_log*.txt`. Every search was checked against the OEIS data or listed solutions before I used its results.

## Results

| id | claim (short) | OEIS checked | extended to | result | Lean feas. (1-10) | likely-false (1-10) |
|---|---|---|---|---|---|---|
| oeis-a376338 | φ(k)/2−1=φ(k+1) ⇔ k=49 or prime 4p−1 | not stated (data ≤1171) | all k ≤ 1.1·10^10 (segmented totient sieve) | none (only 49 + primes 4p−1) | 7 | 2 |
| oeis-a066426 | φ(n+k)=φ(n)+φ(k) has no k≥1 for n=3,15,21 | k<10^8 | k ≤ 1.1·10^10 | none | 7 | 2 |
| oeis-a304689 | a(n)>0; a(n)=1 only n∈{1,10,90,66690,67452,22756020} | not stated | n ≤ 6·10^10 | none (all 6 known reproduced) | 6 | 2 |
| oeis-a175931 | A129363(n−1)=A129363(n)=A129363(n+1) only for 16 listed n (max 2103) | ≤26000 | n ≤ 10^7 (FFT) | none | 5 | 1 |
| oeis-a380354 | nested totient values ⊂ 15-set; n≥187 ⇒ 20 or 64 | b-file n≤1000 | n ≤ 2·10^5 | none (n≥187 values: 20 or 64 only) | 2 | 1 |
| oeis-a267826 | w³+2x³+3y³+4z³ misses exactly 122 numbers, max 41405 | ≤2·10^5 | ≤2·10^8 | none (122 reproduced) | 3 | 1 |
| oeis-a237705 | a(n)>0 for n>4; a(n)=1 only n∈{5,12,26,27,32,68} | not stated | n ≤ 2·10^7 (FFT) | none | 4 | 1 |
| oeis-a396570 | n≡2 (mod 6) not a sum of two distinct upper twin primes: exactly 16 listed | not stated | n ≤ 2·10^7 (FFT) | none | 4 | 1 |
| oeis-a358619 | gaps of A258037 ∈ {1,2,3} | A258037 b-file 1000 terms (k≲2000) | k ≤ 25000 (12498 terms, exact bigint differences) | none (gap counts 1:32, 2:12428, 3:37) | 1 | 2 |
| oeis-a254337 | lex-earliest sequence: range = {0,1} ∪ even numbers >2 | data | first 20000 terms (max 39998) | none (no odd term after 1, no even 4..39998 missing) | 3 | 1 |
| oeis-a302092 | Bell(n)·rev(Bell(n)) semiprime only 4, 25 | — | n < 1200 (Bell primes at n=2,3,7,13,42,55; reversals of 877, 27644437, B42 and B55 are composite) | none. The next Bell prime B(2841) has ~6500 digits, so it is out of Lean range | 1 | 1 |
| oeis-a276464 | fibbinary Fibonacci numbers end at 75025 | k<1500 | k < 2·10^5 | none | 9 | 1 |
| oeis-a056851 | n³−n=k! only n∈{2,3,5,9} | k<40, n<3000 | k ≤ 20000 (all n) | none | 8 | 1 |

All of the claims above reproduced the known terms or solutions exactly. I found no counterexamples and no misstatements in the statements I checked: a376338, a066426, a304689, a175931, a380354, a237705, a396570, a302092, a276464, a056851 and a358619 (their Lean definitions match the computations).

## Triage of the rest (not searched)
- **Too deep already, or witnesses infeasible in Lean:**
  - a002385, a046040, a014573, a030701, a037071, a057896, a064653, a070247, a117971, a121510, a164926, a218086, a272575, a343973 and a357678 are verified to a huge range or are famous problems.
  - a240886 needs sums over all primes below p. Heuristically the sum/p ratio drifts down (≈0.91·ln p/(ln p−1)), so the claim is likely true.
  - a356751 is unlikely to have more terms. The Hardy–Littlewood density of primes is ≈C/(2 ln m), far below 1/2 for m>20000.
  - a330162, a384004, a133604 and a354575 need minimality or greedy computations over huge ranges.
- **Finiteness or "∀ ∃" claims, where no finite counterexample is possible:**
  - Finiteness: a053289, a088113, a088288, a091340, a099302, a137295, a155190, a195100, a211167, a222219, a238266, a238855, a245569, a252482, a278919, a293663, a326181, a338578, a374464 and a401478.
  - "∀ ∃" or every-value claims: a110434, a226662, a230107, a240301, a289273, a308658, a320227, a349998, a365994 and a389926.
  - a086554 (∃ n, terminates) can only be *proved* by a witness. No terms exist <1.67·10^8.
- **Representation-count conjectures by Sun:** a254661, a262357, a262944, a270533, a271169, a273432, a275344, a282561, a291191, a299537, a300396, a306239, a335641, a214891, a100570, a231903 and a234808. Their counts grow like a power of n, and many are verified to 10^7–2·10^8. They are robust; I did not search them.

## Best lead
None of the searches found a counterexample. The most "fragile + Lean-cheap" items were the totient equations a376338 and a066426. A witness there would be a single k whose totients can be checked by factorization in Lean. Both are now clean to 1.1·10^10, so I score them only 2/10 likely-false. a304689 (a squarefree-count exception) is also clean to 6·10^10.
