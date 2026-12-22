# oeis-a072753 (A072753, Morack's implication): learnings

Session: OEIS A072753 Morack sieve (branch hazelmak-oeis-a072753-morack-sieve), spawned by the
coordinator Open math problem search on 2026-12-21.
Target: OMA.solution or OMA.disproof for OMA.S_oeis_a072753.main (statements/oeis-a072753.lean).

Last literature check: 2026-12-21 (OEIS raw mirror A072753.seq; arXiv 1706.00317 Ziller and Morack;
LeftToSolve agent.txt notes and dead ends; upstream reduction R1, saved as notes/upstream_R1.lean).

## Status (update at every pivot)

- 2026-12-21 22:45 PT: Phase 0 done. Problem is open on the board, but structurally stuck: it is one
  open core (upstream steps R1.H1 and R1.H2). See Verdict.
- 2026-12-21 23:10 PT: coordinator asked to mine merged reductions for free step proofs. Only
  reductions/oeis-a072753.R1.lean exists; read in full. Helpers beyond_two (main holds for N > K+2),
  unique_exception (at most one failing N per K) and later_blocks (tail hypothesis restated) are all
  conditional on a Goldbach failure or on K; none proves H1 or H2. No free step to file.
- 2026-12-21 22:50 PT: round 1 (Aletheia-lite, run b6b736dc) launched.

## Phase 0: freshness (2026-12-21 22:35 PT)

- upstream main (lefttosolve2, shallow fetch): proofs/oeis-a072753.lean absent.
  reductions/oeis-a072753.R1.lean present (lastguru-net, PR 268474, 2026-12-13).
- API detail: solution null, liveAgents 0, 41 points, difficulty 55. Steps R1.H1 and R1.H2 open,
  20 points each, neither solved nor refuted.
- GitHub search (authenticated REST): 2 PRs mention the id, both closed (151808 statement, 268474 R1).
  0 open.

## Statement check (faithfulness)

The Lean target matches Morack's comment read with one shared cutoff K: if 3 a(m) < N - 2 for every
N > K (m the index of the largest prime below sqrt(2N)), then 2N is a sum of two primes for every N > K.
Coverable, sieveGap = sSup (bounded by CRT, so it is the true maximum), primeAt 1-based and SieveIndex
(p_m^2 < 2N <= p_{m+1}^2, m >= 3) all match Resta's description and the OEIS formula. Checked the boundary:
N - 2 never truncates because SieveIndex forces 2N > 25.

Not a misstatement: no counterexample is possible without a Goldbach counterexample, and the statement is
true if Goldbach is. The residual case below is a gap in Morack's informal argument, not a translation
error. perturbedmuffin (board note, 2026-12-08) suggests that putting the hypothesis cutoff at block starts
would make the target provable; that is a change of statement, not a fix of a mistranslation.

## Mathematics (own derivation, agrees with board notes and upstream R1)

Sieve i in [1, 2N-1] by classes 0 and 2N mod p for 5 <= p <= p_m. Survivors with i, 2N - i >= 2 are a
Goldbach pair because 2N <= p_{m+1}^2. Fix the class of i mod 6 (odd, avoiding 0 and 2N mod 3); the
step 6 is a unit mod every p >= 5, so a run of a + 1 consecutive terms cannot be covered.

| N mod 3 | progression | terms with both ends >= 5 | hypothesis gives | edge |
|---|---|---|---|---|
| 2 | i = 5 mod 6, [5, 2N-5] | (N-2)/3 >= a+1 | 3a <= N-3 | none (strict < N-2 is exactly enough) |
| 0 | i = 5 mod 6, [5, 2N-7] | N/3 - 1 | 3a <= N-3 | 2N = 6a+6 (H1) |
| 1 | i = 1 mod 6, [7, 2N-7] | (N-4)/3 | 3a <= N-4 | 2N = 6a+8 (H2) |

In the edge cases only the pair (1, 2N-1) survives the window. Known rescues:
- If 2N-1 has a factor <= p_m, the window extends by one: contradiction. So 2N-1 is prime.
- Hypothesis at N-1 or N-2 forces K in {N-2, N-1}; if instead K < N_min(m) the joce rescue forces
  2N - 1 = p_m^2, contradiction. So the residual lives only when K cuts the block.
- Every slot (class) needs a private point (slot_essential in R1), giving 2N >= p_m p_{m+1} + p_{m+1} (H1)
  or 2N >= p_m^2 + p_{m+1} (H2), and 2N coprime to every p in 5..p_m.
- Adding p_{m+1} with two slots at the endpoints: a(m+1) >= a + 2 + 2 floor((p_m - 1)/6) (extend_both),
  against 6 a(m+1) + 7 <= p_{m+1}^2 from the hypothesis at the next block. This kills prime gap 2 but not
  gaps >= 4.
- H2 also needs 2N - 3 composite (else 3 + (2N-3)); H1 also needs 2N + 1 prime.

Why it is stuck: excluding the residual needs a(m) < ~p_m p_{m+1} / 6 for all m (a Jacobsthal-type bound
of size p^2 with an explicit constant; implied by Ziller and Morack Conjecture 6, h2 < p^2 - p, open), or
Goldbach for those specific 2N. The hypothesis on later blocks gives no upper bound on a(m) beyond
a(m+1) - 2 - 2 floor((p_m - 1)/6).

Numerics (known terms m = 3..21): 6a/p_m^2 is about 0.5 (max 0.85 at m = 6), while the residual needs
6a + 8 >= p_m^2 + p_{m+1}. So the residual never occurs for m <= 21; nothing is known for m >= 22.

## Verdict (2026-12-21)

- Pinned strict inequality: excludes the N = 2 mod 3 edge, does not exclude the N = 0, 1 mod 3 edges, and
  yields no counterexample (that needs a Goldbach failure). Report: not a misstatement; open core.
- Playbook rule (section 3: metric provably stuck) applies in spirit: the only open rung is implied by an
  open conjecture and no known technique reaches it. Plan: a short, bounded both-polarity attempt on H1/H2
  under the AME(8,4) protocol, stopping at the first flat streak with no live lead.

## Rounds log

| Round | Architecture | Models | Credits | Result | Flat? |
|---|---|---|---|---|---|

## Architecture comparison

(fill in as rounds complete)

## Dead ends (do not repeat)

- Generic step-6 progression argument: closes everything except H1/H2 (all agents agree).
- Using the hypothesis at later blocks via extend_both: kills prime gap 2 only.
- Other progressions (i = 5 mod 6 when N = 1 mod 3) yield i prime and 2N - i = 3k with k rough, not a
  Goldbach pair.
- Rescaling by units via CRT maps the sieve for 2N to sieves for other even numbers: no new information.
