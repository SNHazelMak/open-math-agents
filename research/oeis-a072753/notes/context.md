# Context for agents: oeis-a072753 residual core

Read this file, ../LEARNINGS.md and upstream_R1.lean (the merged upstream reduction, Lean 4 + Mathlib) first.

## Definitions (statements/oeis-a072753.lean, namespace OMA.S_oeis_a072753)

- primeAt j = Nat.nth Nat.Prime (j - 1)  (1-based: primeAt 1 = 2, primeAt 3 = 5).
- Coverable m L: there are c d : N -> N such that every i in [1, L] satisfies, for some j in [3, m],
  i = c j or i = d j (mod primeAt j). Two residue classes per prime 5..p_m.
- sieveGap m = sSup {L | Coverable m L} = a(m) of OEIS A072753 (bounded, so a true maximum).
  Known: a(3..21) = 2,4,10,24,31,42,60,74,94,117,148,173,213,236,275,316,364,409,436.
- SieveIndex N m: 3 <= m, primeAt m ^ 2 < 2N, 2N <= primeAt (m+1) ^ 2.
- main: for all K, (for all N m, K < N -> SieveIndex N m -> 3 * sieveGap m < N - 2) ->
  for all N m, K < N -> SieveIndex N m -> exists primes p q with p + q = 2N.

## What is already proved (upstream R1, Lean-checked): main follows from H1 and H2

Write a = sieveGap m, p = primeAt m, q = primeAt (m+1), x = 2N.

H1 (x = 6a + 6, the N = 0 mod 3 edge):
  for all m >= 3, (for all r > m, 6 sieveGap r + 7 <= primeAt r ^ 2) -> p q + q <= x ->
  x + 13 + 12 ((p-1)/6) <= q^2 -> (no primeAt j with j in [3, m] divides x) ->
  (6a+5).Prime -> (6a+7).Prime -> exists primes u v with u + v = x.

H2 (x = 6a + 8, the N = 1 mod 3 edge):
  for all m >= 3, (for all r > m, 6 sieveGap r + 7 <= primeAt r ^ 2) -> p^2 + q <= x ->
  (p q + q <= x or (x - p^2).Prime) -> x + 11 + 12 ((p-1)/6) <= q^2 ->
  (no primeAt j with j in [3, m] divides x) -> not (6a+5).Prime -> (6a+7).Prime ->
  exists primes u v with u + v = x.

Each of H1, H2 is a separate board step worth 20 points; proving both closes the problem (41 points).
Disproving either needs a Goldbach counterexample, so only the proof direction is realistic, unless you
show H1 or H2 is equivalent to (or implies) a named open conjecture, which is a valuable stop certificate.

## Structure available in a hypothetical counterexample to H1/H2 (Goldbach fails for x)

- The symmetric sieve (classes 0 and x mod every p in 5..p_m) restricted to the relevant step-6
  progression covers a window of exactly a consecutive terms, hence is an optimal cover; the two end
  points are i = 1 and i = x - 1 (both survive because x - 1 is prime).
- Every one of the 2(m-2) slots has a private point in the window (slot_essential), else moving it extends
  the cover. For p_m this forces x >= p q + q (H1) or the stated alternatives (H2).
- x is coprime to all p in 5..p_m (otherwise the two slots of that prime coincide and one is free).
- Since x <= q^2, every i in [2, x-2] with i and x - i free of prime factors <= p_m is a Goldbach pair, and
  Goldbach failure says that for every i in [2, x-2] at least one of i, x - i is composite; pairs (r, x - r)
  with r a prime <= p_m are also excluded (so x - r is composite for each prime r <= p_m).
- Next block: a(m+1) >= a + 2 + 2 floor((p-1)/6) (extend_both) and 6 a(m+1) + 7 <= q^2.

## Known dead ends (do not repeat)

- Generic step-6 argument; extend_both against the next block (kills prime gap 2 only); other residue
  classes mod 6 (give i prime with x - i = 3k, not a Goldbach pair); CRT unit rescaling (maps to sieves
  of other even numbers). Ziller-Morack Conjecture 6 (h2(k) < p_k^2 - p_k) would close it but is open.
