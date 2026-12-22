# fs_chunk3 screening report (finite-exception / set-equality OEIS conjectures)

All searches: `C:\Users\hazelmak\.copilot\session-state\773f7748-f524-450f-b3c6-80025197953a\files\fsw3\*.py`
(logs `*.log`). OEIS text from oeisdata raw `.seq` files in `fsw3\seq\`. Each search was checked
against OEIS data, known solutions, or both before its results were trusted. Lean definitions were read from
`upstream/main:statements/<id>.lean`.

**Result: no counterexample was found in any extended search. No misstatement was found among the entries searched.**

## Searched entries

| id | claim (short) | checked range (OEIS/Lean note) | extended range (this work) | result | Lean feasibility of a witness (1-10) | likely-false (1-10) |
|---|---|---|---|---|---|---|
| oeis-a338790 | rad(n)^2 = sigma(n) only for n = 1, 1782 | not stated (Lean note: 2*10^6) | **complete for all n <= 10^14** (write n = r*k, r = rad n, r/k = sigma(n)/n < 6.5, enumerate k <= 10^7) | none | 9 (norm_num on a factored n) | 2 |
| oeis-a122537 | n^2 \| a(n) iff n in {1,2,4,5,10} | approx. 100 terms (Maple M=100) | n <= 2*10^4 | none; a(n)/n^2 -> approx. 0.80 (0.79-0.81 for n in [5000,20000]), so n^2 \| a(n) would need a(n) >= n^2, which is essentially impossible | 3 | 1 |
| oeis-a380414 | a(n) in {1,2,4,6,8}; a(n)=4 for n >= 1110 | data to n=90 (conjecture implies more) | n <= 10^5 | none (last non-4 at n=1109). The chains coalesce: for all n in [1110,2*10^4] the value at nesting level 15 is the constant 108 | 3 | 2 |
| oeis-a252865 | consecutive primes a(n),a(n+1) only at n = 2,10,38,50,56 | not stated (data approx. 60 terms) | 2*10^6 terms (values up to 2.8*10^7) | none | 2 (needs the greedy sequence evaluated in the kernel) | 2 |
| oeis-a262954 | a(n)>0; a(n)=1 only for 1,9,...,51334 | b-file range (approx. 10^5) | n <= 10^8 (exact counts) | none; min a(n) for n >= 10^7 is 13 | 4 | 1 |
| oeis-a273826 | a(n)>0; a(n)=1 only for 16^k*{1,14,56,91,184,329,355,1016} | b-file n <= 7000 | n <= 4*10^6 | none | 4 | 2 |
| oeis-a300791 | a(n)>0; a(n)=1 only for 16^k*{1,3,...,764} | b-file n <= 10^4 | n <= 10^7 | none | 4 | 2 |
| oeis-a296523 | a(n)>0; a(n)=1 only for listed 2^k / 4^k*m families (some with k capped) | b-file (approx. 10^4) | n <= 8*10^6 | none. The capped family members (4^4*47, 4^3*{15,...,71}, 16*{87,...,311}) all have a(n) >= 2 | 4 | 2 |
| oeis-a351692 | a(n)=0 only for the 17 listed n <= 127 | data approx. 90 terms | n <= 3*10^6 (max a(n) = 2869) | none | 2 (Nat.nth Nat.Prime at large index) | 1 |
| oeis-a007531 | n^3-n = k! only for n = 2,3,5,9 | not stated | k <= 2*10^4 | none | 10 | 1 |
| oeis-a087319 (n=55, 45) | tau(n^k+1) != tau(n) | k <= 255 | n=55: tau=4 forces k=2^j with (55^k+1)/2 prime; PRP-tested j <= 14 (k <= 16384). n=45: no (45^(2^j)+1)/2 is a square for j <= 14 | none | 1 (a hit would need a primality proof for a number with thousands of digits) | 2 |

## Triage of the rest of the chunk (not searched)

- **Finiteness claims, which no single witness can refute:** a046060, a032594, a088185, a089339, a092193, a100348,
  a137582, a070991, a292349, a164014, a213210, a218830, a222227, a226955, a240945, a245852, a258044,
  a275598, a292082, a321221, a369463, a377288, a390550, a360379, a350768. For a248007, the "finite" conjunct is not refutable this way, and the ∀∃ part is unlikely to fail.
- **Already checked very far:** a060003 (>10^9), a133802 (10^9), a070542 (10^8), a214922 (10^8),
  a270566 (10^11), a282013 (10^9), a304721 (2*10^9), a337143 (3.8*10^12), a401805 (10^9), a309655 (10^10),
  a306240 (2*10^7), a262747 (10^7), a237706 (1.5*10^7), a064915 (10^7), A105210 (10^8; a merge witness
  would require a kernel-evaluated trajectory), a102483, a111151, a008848, a039508, a066722, a075790
  (Pillai; any witness would be trivial in Lean, but these differences have been searched far).
- **Representation counts that grow with n (heuristically true):** a230121, a232270, a235703, a238405, a238878, a254668,
  a254687, a271365, a299924, a349778, a356756 (it would need a Hardy-Littlewood constant of about log m).
- **Not computationally refutable, or Lean-infeasible:** a058914, a119505, a208242, a267970, a272615 (more than 1000 digits),
  a276511, a290349 (BSD), a330165 (class numbers), a388408 (covering system), a176934 (m >= 2^23),
  a326381 (Goormaghtigh), a397705 (the statement assumes `Lemoine`, so refuting it would require proving Lemoine), a362809,
  a282814, a196750 (Kummer digit search; the swing numbers are huge), a222296 (Fibonacci popcount; heuristically
  impossible), a354727/a384275 (greedy permutations; the witness needs more than 10^5 terms), a305875 (ncard).

## Best lead

None of the searched entries is a strong lead.
- **oeis-a338790** is the most attractive target type. A witness would be a single concrete n, checkable with norm_num. The search is now complete to 10^14 and found nothing beyond 1 and 1782, so its likely-false score is only 2.
- **Sun-style "a(n)=1 only for" claims** with small b-files (a273826 b-file to 7000, a300791 b-file to 10^4) were the most fragile. They held to 4*10^6 and 10^7 respectively, with minimum counts growing.
