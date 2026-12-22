# fs_chunk5 screening report (fsw5)

All searches: Python/numpy/gmpy2, scripts in this folder (`<id>.py`, outputs `out_<id>.txt`).
Every search was first checked against the OEIS data / listed exceptions (all reproduced exactly)
and implements the exact Lean definition (offsets, sign conventions, `w>0`/`v>0` etc.).

**Result: no counterexample found in any of the 17 conjectures tested; no misstatements found.**

| id | claim (short) | checked range (OEIS) | extended range (this run) | result | Lean feas. of witness (1-10) | likely-false (1-10) |
|---|---|---|---|---|---|---|
| a297995 | 4u+v²+x³+y⁴+2z⁸: a(n)>0, a(n)=1 only for 16 listed n | b-file 1e4 | n ≤ 3·10⁸ (min a on [1e8,3e8] = 19) | none | 7 (bounded enumeration) | 1 |
| a282161 | x²+y²+z²+w², x□, (12x)²+(5y−10z)² □: a=1 only 16^k·m | b-file 1e4 | n ≤ 3·10⁷ | none (all 60 ones are 16^k·m) | 6 | 2 |
| a273108 | 4 squares, (x+y)²+(4z)² □: a=1 only 4^k·m ∪ {39,47,95,543} | b-file 1e4 | n ≤ 3·10⁷ | none (81 ones, all allowed) | 6 | 2 |
| a271724 | 4 squares, w(x+2y+3z) □: a=1 only 4^k·{1,23,71} ∪ {7,15,47,151} | b-file 1e4 | n ≤ 1.5·10⁶ | none | 6 | 2 |
| a349943 | a⁴+(b⁴+c²+d²)/9: a=1 only 0, 16^k·m | 1e5 | n ≤ 3·10⁷ | none | 6 | 2 |
| a270921 | x(3x+2)+y(5y+1)/2−z⁴: a=1 only 31 listed n | b-file 1e4 | n ≤ 5·10⁷ (min a on [1e7,5e7] = 10) | none | 6 | 1 |
| a270469 | x³+y(y+1)+z(3z+2): a=1 only 12 listed n | b-file 1e4 | n ≤ 10⁸ (min 89 on [1e7,1e8)) | none | 7 | 1 |
| a306462 | C(2w,2)+C(x+2,3)+C(y+3,4)+C(z+4,5): a=1 only 1,4,5,14,19 | a>0 to 5·10⁶ | n ≤ 3·10⁷ (min 215 on [1e7,3e7]) | none | 7 | 1 |
| a291047 | 4n+1=p²+q²+8r²: n≥1000 with a=1 exactly 8 listed | b-file 1e4 | n ≤ 10⁷ | none | 5 (needs primality of p ≤ 2√n only) | 1 |
| a283299 | (i) 2n+1=x²+2y²+3z², x+y+z □/2□: a=1 list; (ii) odd n=x²+y²+2z², x+2y+3z □/2□ | (i) a>0 to 10⁶, (ii) unstated | (i) n ≤ 2·10⁶, (ii) odd n ≤ 4·10⁶ | none ((ii) has a=1 at 281,485,515,1295,1353, then min ≥2) | 7 for (ii) zero (bounded search) | 2 |
| a057746 | even n not sum of 2 twin even-lucky: exactly 9 listed | none stated | n ≤ 10⁷ (min #reps 188 on [1e6,1e7]) | none | 3 (sieve-encoded lucky numbers in kernel) | 1 |
| a213525 | 5282 numbers not sum of three 9-gonal | b-file (last 1274522) | n ≤ 4·10⁸ | none (count stays 5282) | 3 (ncard needs 5283 non-rep proofs) | 1 |
| a036559 | non-attainable Barlow distances = {2,5,14,23,38,230} ∪ 4^e·{1,7,13,16k+10} | unstated | n ≤ 2·10⁷, zero mismatches either direction | none | 9 (attainable member = explicit x,y,z) | 1 (likely a theorem) |
| a292364 | Neder S = {n: gpf(2^n−1) < n²} = 20 listed | Lean note: n<400 | n ≤ 6000 (Φ_n(2) smoothness filter, then full check) | none | 7 (factor 2^n−1 into small primes) | 1 |
| a187563 | primes with no k<p, p(p−k)±1 twin = 11 listed | unstated | p < 2·10⁶ | none | 6 | 1 |
| a332242 | k! has exactly k nonzero digits only k ∈ {1,48,49,53,54,57} | unstated | k ≤ 5000 | none (heuristically impossible past ~80) | 9 | 1 |
| a387231 | fixed points only the 12 listed | 10⁵ terms | 10⁷ terms (a(n)/n ≈ 0.983 → 1⁻, no new fixed point) | none | 2 (noncomputable sInf sequence) | 1 |

Skipped (not refutable by a finite witness, already well-checked, or witness not Lean-feasible):
pure finiteness claims (a047704, a069137, a067864, a113918, a065406, a068890, a088260, a090303,
a092969, a114888, a233515, a302987, a249761, a253644, a257275, a260411, a276136, a277028, a301776,
a322293, a373116, a381762, a174682, a275418, a328010, a022831); checked to ≥10⁹ (a003679 1e11,
a046927/a337924 1e9, a152483 1e9, a262815 1e11, a218829 1e9, a136863 1e30, a399572 1e12, a174056
1e1000, a355240 2e9); witness infeasible in Lean (a087716 huge pseudoprimes, a242292/a236485 full
factorizations, a317518 HCN, a392548 Mordell, a101364 geometry, a120221, a223734 class numbers).

## Best lead
None of the tested statements produced a counterexample; every "a(n)=1 only for …" family above shows
a(n) growing steadily well past the last listed exception. The most fragile remaining target is
**a283299 part (ii)** (odd n = x²+y²+2z² with x+2y+3z a square or twice a square): it is a separate
conjecture with no stated verification range, has exact-one-representation cases up to 1353 and
growth only ~n^{1/4}, and a zero would be Lean-checkable by bounded `decide`; but it holds for all
odd n ≤ 4·10⁶ (min count 8 on the top range), so it is likely true. Overall this chunk looks
"probably true" throughout; recommend not spending prover time on counterexample hunts here.
