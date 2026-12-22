# Chunk 0 screening report (fsw0)

All search scripts are in this directory: `common.py`, `sun_conv.py`, `goldlike.py`, `gilbreath_lucky.py`, `reps.py`, `reps4.py`, `misc.py`, and `extra.py`. Raw outputs are in the `*.txt` files.
Each search was first run on a small range. In every case it reproduced the OEIS data, the listed exceptional sets and the formalizer's control values, using the exact Lean definitions (offsets, `Nat` subtraction, `IsSquare` over ℤ, and so on).
**No counterexample was found in any of the 27 entries that were computed.** No misstatement was found either: every Lean definition reproduced the OEIS data.

## Results for the computed entries

| id | claim (short) | checked range (OEIS / formalizer) | extended range (this run) | result | Lean feasibility of witness (1-10) | likely-false (1-10) |
|---|---|---|---|---|---|---|
| a000959 | Gilbreath rows of (c,3,5,9,13,…lucky) start with 1, c∈{2,4} | not stated | rows k < 10^5 (lucky numbers ≤ 1 429 431); Lean `s` recursion checked to equal the lucky numbers | none | 3 | 2 |
| a276069 | 2n is not a sum of two A274987 primes only for 17 listed n (max 958) | list only | 2n ≤ 10^7 | none | 6 | 1 |
| a393460 | no witness p only for n=11 | not stated | n < 10^7 | none | 7 | 1 |
| a350694 | even non-terms of pq+r (p+q+r prime) are {2,4,6,10,12,30,48,60} | not stated | even n ≤ 10^7 | none | 7 | 1 |
| a237769 | a(n)>0 for n>8; a(n)=1 only for 9,34,35 | not stated | n ≤ 10^7 (FFT) | none | 3 | 1 |
| a238646 | a(n)>0 for n>3; a(n)=1 only for 7 listed n | 6·10^4 | n ≤ 10^7 | none | 3 | 1 |
| a239430 | a(n)>0 for n>4; a(n)=1 only for 5,6,20 | not stated | n ≤ 10^7 | none | 3 | 1 |
| a283366 | a(n)>0; a(n)=1 only for 13 listed n (max 15881) | formalizer <2000 | n ≤ 10^7 | none | 5 | 2 |
| a291123 | part (i): a(n)>0; a(n)=1 only for 0,3,6,23,44 | formalizer <1200 | n ≤ 5·10^6 (part i only) | none | 5 | 2 |
| a270488 | a(n)>0; a(n)=1 only for 15 listed n; x>0 rep for n>2 | not stated | n ≤ 10^7 (all 3 parts) | none | 6 | 2 |
| a275300 | a(n)>0; a(n)=1 only for 11 listed n | not stated | n ≤ 10^6 | none | 5 | 2 |
| a260418 | part (i): a(n)>0; a(n)=1 only for 10 listed n | not stated | n ≤ 5·10^6 (part i only) | none | 6 | 2 |
| a271824 | a(n)>0; a(n)=1 only in listed set ∪ 4^k·{1,22,38,278}; second part | not stated | n ≤ 2.5·10^5 (both parts) | none | 5 | 2 |
| a273134 | a(n)>0; a(n)=1 only in listed set ∪ 4^k·m families | not stated | n ≤ 2.5·10^5 | none | 5 | 2 |
| a300360 | a(n)>0 for n>1; a(n)=1 only in listed families | not stated | n ≤ 25 000 | none | 5 | 2 |
| a338119 | exactly 124 terms, max 10839 | formalizer 3·10^4 | n ≤ 10^7 (count is 124, max is 10839) | none | 6 | 2 |
| a230596 | a(n)=0 only for n=1,2,4,7 | not stated (3k, 3k+2 cases are proved) | n ≤ 2·10^5 | none | 7 | 1 |
| a301858 | the set is exactly {1,5,29,65} | [66,10^6] | n ≤ 10^8 | none | 7 | 1 |
| a035026 | listed last occurrences and counts of Goldbach counts k ≤ 30 | not stated | n ≤ 5·10^6 (min a(n) on (2.5·10^6, 5·10^6] = 31570) | none | 4 | 1 |
| a065712 | counts N(x) and last indices I(x) of #1's in 2^n | formalizer n ≤ 12000 | n ≤ 10^5 | none (all lists reproduced) | 5 | 1 |
| a071071 | minimal powers-of-2 set = {1,2,4,8,65536} | Shallit | 2^k, k ≤ 5·10^4: none avoids {1,2,4,8,65536-subsequence} | none | 4 | 1 |
| a136967 | k and k² use only digits 1-4 ⇒ k ∈ {1,2,11,12,21,111,1111} | k ≤ 4.4·10^11 | all k < 10^32 (exact right-to-left digit tree) | none | 9 | 1 |
| a249902 | 2n±1 and σ(n) all prime only for n=2,9 | — | proved reduction: n must be 3^(q-1) (q prime) apart from n=2; tested q < 6000, plus brute force n ≤ 10^6 | none | 8 | 1 |
| a116020 | 4·10^n+1 and (4·10^n−13)/9 both prime only for n=1,2,3 | — | n ≤ 2500 (gmpy2 PRP) | none | 2 | 1 |
| a144140 | no prime in (n^1.5,(n+1)^1.5) only for 15 listed n (max 1051) | — | n ≤ 10^7 (exact integer test n³ < p² < (n+1)³) | none | 4 | 1 |
| a278833 | records of digitsum(F(n))−n are the 13 listed indices | — | n ≤ 10^5 | none | 3 | 1 |
| a342839 | 876 terms, last 11895 | k < 10^5 | k ≤ 10^7 | none | 2 | 1 |

## Entries skipped without a search (main reason)

- **Finiteness-only statements, so there is no finite witness:** a006716, a025043, a116086, a088060, a088268, a090304, a124648, a213677, a220951, a229769, a233514, a234800, a253647, a266953, a276188, a293661, a298607, a305709, a307486, a330024, a343705, a379140, a382082, a396869.
- **Already checked to huge ranges:** a022566/a057905 (Deshouillers), a373613 (10^8), a152484 (10^9), a205616 (2·10^8), a089654 (2^77), a224887 (2·10^17), a400984 (2.8·10^19), a237284 (5·10^8), a262816 (10^9), a271076 (10^11), a257474 (10^7), a081237 (10^10), a242441 (10^7), a282251 (10^10), a216497 (formalizer 3·10^6), a174326/a387760 (huge primes).
- **Heuristically or essentially closed:**
  - a338567: a witness needs a prime gap of size about √p.
  - a069803: for palindromes with ≥5 digits, the gap between consecutive palindromes exceeds the maximal prime gap.
  - a093493(1): follows from a nontrivial Goldbach representation.
  - a071636 and a199331: Goldbach-type statements.
  - a036685: Grundy values are known far beyond the listed range.
- **The witness would need an unbounded search or is not Lean-checkable:**
  - a355518: p is unbounded.
  - a188672: the condition must hold for all r.
  - a354072 and a246502.
  - a120275: the witness would have more than 10^4 digits.
  - a087646: the witness would be huge.
- **Not discrete / sequences that are infeasible to compute in the kernel:** a048819, a101365, a352177, a226607, a360931, a373998, a322605, a318487.

## Best lead

None of the computed entries has a counterexample. The weakest remaining point is a000959. It is a Gilbreath-type statement with no structural reason to hold, and it is now checked through 10^5 difference rows for both c=2 and c=4.
This chunk has no proof-free win. On probabilistic grounds, the "finite exceptional set" claims here look true.
