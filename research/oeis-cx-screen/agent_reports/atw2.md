# Wave 2 ("all terms are X") counterexample screen: at_chunk2 (40 entries)

**Result: no counterexample was found, and no misstatement turned up that a search could expose.** Every search first reproduced the OEIS data, then extended it.

## Searched (6 entries)

| id | claim | OEIS checked range | extended range | result | Lean feas. | likely-false |
|---|---|---|---|---|---|---|
| a213653 | least semiprime with digit sum n ends in 9 (if >278, ≠10001) | about n≤100 (Hasler/Heinz/Johnson 2012) | **n ≤ 654** (witnesses up to 74 digits; Ω=2 decided with gmpy2 + flint factor) | none | 2 (a witness would be ≥40 digits; IsLeast needs a digit-combinatorics argument plus a large prime certificate) | 3 (heuristic chance is about 1e-3 per n, only through the even "…98" candidate at the end of the deficit-1 block when 3∤n) |
| a222580 | Sun: a(n)>0 (alternating prime sums, practical ends, p_m≤3n) | n ≤ 10^4 (b-file of A222579) | **n ≤ 10^6** (numba) | none; a(n)=1 last occurs at n=806, and every n in (806, 10^6] has a(n)≥2 | 3 | 1 |
| a203526 | superfactorial ∏_{i<n} i! divides ∏_{1≤j<k≤n}(f(j)+f(k)) | n ≤ 20 | **n ≤ 3000** (prime valuations) | none (heuristic margin about n/2 against sd √n) | 6 | 1 |
| a138004 | odd k with a single nontrivial binary Ducci cycle length is prime | b-file 310 terms (k ≲ 2500) | odd composite k < 2·10^6: the necessary condition ord_d(2) constant over d\|k leaves 39 candidates; **13 of them (m=ord_k(2) ≤ 52, including 2047, 3277, 4033, 8321, 65281, 80581, 85489, 220729, 253241, 256999, 486737, 838861) were checked exactly** | none. For example, k=2047 gives cycle lengths {23, 89, 2047}. 26 large-m candidates were not finished | 2 (2^k states; needs an algebraic proof) | 2 |
| a067874 | p#±1 squarefree for all primes p (primorial is a term) | (Euclid-number folklore) | all prime q < 65521, all p<q: q² ∤ p#±1 | none | 4 | 1 (Σ 2π(q)/q² converges) |
| a285320 | A048675-iteration hits 0/non-squarefree (finite counterexample = cycle) | none stated | searched for A019565 cycles from every start < 2·10^6, with all values < 2^62 | no cycle | 5 if a cycle existed | 1 |

Method validation:
- a213653: reproduced a(0..48), plus a(75), a(76), a(87), a(88) from the comments.
- a222580: reproduced a(1..100).
- a203526: checked n≤20.
- a138004: the algebraic criterion (min period = lcm of ord(1+ζ) over the factors of Φ_d) reproduced terms ≤ 89 and brute-force cycle sets for k=9, 15, 21.

## Triaged only (skipped)

These were skipped as famous, open-hypothesis, Lean-infeasible or robust. The other ids in the chunk not listed in either table are a191363, a210144, a214196 and a247834; they were judged robust by heuristic and not searched.

- **Legendre / Oppermann / twin-in-squares (famous):** a143224, a077766, a056927, a279931, a285786, a063790 (checked to 10^6).
- **Ratio of consecutive SHC/CA numbers is prime (four-exponentials, checked to 10^7):** a000705, a073751, a110464, a342011.
- **a351627:** a ratio of 1-2 numbers above 2·10^16 would need HCN proofs. Lean 1.
- **Lean-infeasible because a witness needs primality proofs of 1000+ digit numbers:** a108519, a087203 (n<643), a087201 (n<418).
- **Lean-infeasible because a witness needs minimality over about 10^8 greedy steps:** a383398, a375345 (10^6), a249943 (1.1·10^5; Yellowstone).
- **Already checked far:**
  - a190786: to 1.9·10^23.
  - a309027: to 10^24. The k=3 case is the Mordell curve Y²=X³−72; even k is impossible mod 4.
  - a325638: to 1.4·10^9; abundancy >2 is needed, and the expected count is tiny.
- **Counterexample would need a Wieferich prime > 2^64:** a360053. A q² factor with q ≥ p forces q to be Wieferich; 1093 and 3511 are excluded because 9 \| 2^(p−1)−1.
- **Infinite objects or Goldbach/Polignac:** a237671, a333779, a374916, a110673.
- **a354516:** the statement assumes NoMinusOne, which is unprovable as things stand.
- **a382261, a366278:** existence/∃f statements with no finite witness.
- **a187808, a258811:** Sun conjectures implied by twin-prime-type statements.

## Best lead

The only entry where a counterexample is heuristically plausible is **a213653**. When 3∤n, the even candidate "…98" at the end of the deficit-1 block can be 2·prime after all the odd "…9" candidates fail, at roughly 1e-3 per n. It is clean through n=654, though. Any witness would be a 70+ digit number whose IsLeast proof needs a digit-enumeration argument plus a large prime certificate, so it is a poor Lean target. Nothing else in this chunk looks fragile, cheap and Lean-feasible at the same time.

Files: `a213653_all.txt` (n=100..654 results), `a213653b.py`, `a222580.py`, `a203526.py`, `ducci_filter.py`, `ducci_orders.py`, `ducci_cands.json`.
