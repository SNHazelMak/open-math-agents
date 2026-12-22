# fs_chunk1 screen: counterexample searches (fsw1)

All scripts are in this folder. Each search first reproduced the known OEIS terms or exception lists, and the results were checked against the exact pinned Lean definitions (`git show upstream/main:statements/<id>.lean`).

## Triage of the ~90 entries
- **Not refutable by any finite witness:** pure `Set.Finite` / `.Finite` claims and "∀ x, {n | a n = x}.Finite" claims. These are a003001, a053403, a042978, a027870, a091443, a088110, a088280, a117896, a054030, a253646, a347391, a152519, a175403, a192931, a221211, a225522, a245046, a246699, a260965, a285770, a293662, a298904, a305934, a380070, a383780, a389680 and a401477.
- **Already checked to huge ranges, or proven/structurally impossible:**
  - a072808: Resta checked m ≤ 10^24.
  - a088983: checked beyond 10^40.
  - a262827: checked to 10^11.
  - a229899: proven by Cohen, Oliveira e Silva and Trudgian.
  - a330076: checked to 2·10^10.
  - a069804: prime gaps are far too small for this to fail.
  - a338566: would need gaps of about √p.
  - a093504: would need a gap ≥ √(2p).
  - a334810: would need prime clusters near p.
  - a065714: the N and I tables were already checked to n = 12000 by the formalizer.
- **a090483:** small case analysis shows the listed values 15 and 19 can never be hit. The other direction would need a proof that some n is never hit, which no finite search can give.
- **Lean witness infeasible:** a037059, a120561, a234470, a238766, a237839, a393931, a354074, a216590 and a121571. Their witnesses would need huge primality or minimality proofs, partition numbers, or nth-prime values at large indices.

## Searches run (reproduction checked in every case)

| id | claim | OEIS checked | extended to | result |
|---|---|---|---|---|
| a085264 | `lastTable` / `frequencyTable` and level 0 = {1,13} | not stated (table to 132300) | n ≤ 4·10^6; min r(n) for n > 2·10^5 is 104 > 100 | none; all 101 + 81 table values match |
| a270516 | a(n)=1 for n>1428 only at the 12 listed | unstated | n ≤ 10^8 | none; min a over n ≥ 10^7 is 12 |
| a257497 | a(n)=1 only at the 11 listed | unstated | n ≤ 10^7 | none; min over n ≥ 10^6 is 25 |
| a283239 | a(n)=1 only at the 11 listed | unstated | n ≤ 10^8 | none; min over n ≥ 10^7 is 19 |
| a282463 | a(n)=1 only for the list ∪ 16^k·m | unstated | n ≤ 10^7 | none; 47 values with a=1, all covered; min over n ≥ 10^6 with 16∤n is 11 |
| a271106 | a(n)=1 only at the 26 listed | unstated | n ≤ 10^7 | none; min over n ≥ 10^6 is 21 |
| a304523 | a(n)=1 only at the 11 listed | a>0 checked to 5·10^9 | n ≤ 2·10^8 | none; but a(n)=2 still occurs at large n (87610657, 99313051, 120062857) |
| a374140 | Toeplitz t = id minimises the permanent | none (only a(n) values given) | exhaustive over all t for n ≤ 11 (10! perms at n=11) | none; id is the strict minimum |
| a231883 | (i) a(n)≤1 only at {8,12,16}; (ii) (m,n) pairs, exception (29,26) | unstated | (i) n ≤ 2·10^5; (ii) every m ≥ n−1 for n,m ≤ 2000, plus m ∈ [n−1, n+39] for n ≤ 5·10^4 | none; only (29,26) fails |
| a276522 | zero set = the 25 listed | 2551 | n ≤ 10^6 | none; near-misses 2903 and 5911 have count 1; min over n ≥ 10^5 is 22 |
| a240714 | terms = the 14 listed | unstated | n ≤ 10^7 | none |
| a103677 | 30 listed m | unstated | m ≤ 20000 | none |
| a319012 | squares only at n=2,3 | unstated | n ≤ 4000 | none |
| a349997 | listed k are tail minima | empirical | j ≤ 20000 | none |

## Conclusion
No counterexamples were found, and no misstatements were detected: every Lean list and table agrees with the computation. The closest calls are:
- a304523, where a(n)=2 keeps recurring at about one n per decade up to 2·10^8.
- a276522, where the representation count drops to 1 at n = 2903 and 5911.
Even so, the trends make a new exception very unlikely in either case.
