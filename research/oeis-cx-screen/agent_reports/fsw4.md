# fs_chunk4 screen: counterexample search report

Scripts and logs are in `fsw4\`. Every search first reproduced the known OEIS terms or solutions before its results were used. Definitions were checked against the pinned Lean statements (`upstream/main:statements/*.lean`).

## Triage

- **Not refutable by a finite witness.** These statements are `Set.Finite`/`.Finite` only, so no single counterexample can disprove them: a000797, a046061, a020665, a035064, a045911, a069136, a057659, a070993, a088256, a090086, a100351, a114887, a119748, a134650, a071089, a160678, a225106, a294179, a152458, a167023, a222424, a258429, a269666, a321883, a331022, a377466, a383730, and the finite part of a373443. Dynamics claims of Collatz type are also excluded: a341515, a261671, a399307, a355239.
- **Witness not feasible in Lean.** A counterexample would be a huge prime or PRP, or would need `Nat.nth Nat.Prime` at huge indices: a005479, a087714, a092559, a387060, a105403, a232465, a216468, a249759, a370662, a236102.
- **Already checked very far.** a066435 (k<1e11), a075791 (Pillai 6), a157409 (n≈2.7e6), a282014 (1e9), a300139 and a301303 (1e8), a373443 (1e8), a357377 (870k terms), a305931, a245853.
- **Searched below.** These are the entries that are fragile or cheap to check, and refutable by a finite witness.

## Results (all extended ranges are beyond the stated OEIS range; no counterexample found)

| id | claim | OEIS checked | extended to | result | Lean feas. | likely-false |
|---|---|---|---|---|---|---|
| a213523 | exactly 1348 m>0 not hept+hept+hept (k≥0) | not stated (~3e5 from program) | m ≤ 1e8 | none: still exactly 1348, max 273118 | 6 | 2 |
| a306382 | exactly 49 n not Pen+Pen+2Pen | not stated | n ≤ 1e8 | none: still 49, max 3793 | 6 | 1 |
| a349942 | a(n)>0; a(n)=1 ⇒ n=0 or 16^k·{7,8,23,44,47} | 3e5 | n ≤ 3e7 (FFT, exact) | none | 3 | 2 |
| a297475 | \|S(k)\|=2 or odd; 5\|endpoints ⇒ \|S\|≡1 mod 4 | k ≤ 2e5 | k ≤ 1.6e7 (x ≤ 1e8, Rosser–Schoenfeld cutoff) | none | 2 | 2 |
| a380415 | a(n) in 13-value set; a(n)=20 for n≥320 | unstated (~100 terms) | n ≤ 1e6 | none: last non-20 term is n=319 | 2 | 1 |
| a123365 | 3·#cubes(ZMod k)=k+2 ⇔ k=1 or prime ≡1 (6) | k ≤ 2000 | k ≤ 1e5 | none; multiplicativity argument suggests it is provable | 5 | 1 |
| a202940 | n^3 with ≤3 distinct digits ⇒ listed n or 10^k+1 | 1e8 | n < 1e12 (digit backtracking) | none | 10 | 1 |
| a337649 | exactly 34 primes are introduced as 3p | 161734 terms | 2e5 terms (all p ≤ 98627 introduced) | none | 1 | 1 |
| a256619 | exactly 13 prime-free rows | not stated | n ≤ 1.04e6 (b ≤ 1e9) | none; row length grows like x^{1/3}, beyond known maximal gaps | 8 | 1 |
| a328556 | 38 zeros, last at 340 | not stated | n ≤ 1e5 (mod two primes) | none | 2 | 1 |
| a065069 | listed n primitive non-squarefree Fib indices | partial | p·z(p) structure check, p < 25000 | consistent; refutation needs a Wall–Sun–Sun prime | 1 | 1 |

No misstatements were detected in the statements examined. The `hept` and `Pen` truncated subtraction, the A380415 nest order, the A297475 endpoint conventions and the A256619 `b(n)` all reproduce the OEIS data.

## Best lead

None of the refutable claims in this chunk broke under extension.

The only lead worth keeping is **a213523**. Its largest exception (273118) is relatively large. Ternary polygonal-number forms can have sporadic late exceptions, and a witness would be Lean-checkable as a bounded non-representability proof. However, it now holds through 1e8, and representation counts grow like √m, so it is unlikely to be false.

a202940 is the most Lean-friendly target (verifiable by `decide` on digits), but it is heuristically convergent (≈N^-1.57) and clean to 1e12.
