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
- 2026-12-21 23:35 PT: round 1 done, 902 credits, best score 3 (two novel necessary conditions). STOPPED
  paid rounds (see Stop decision). Failure report filed on the wiki (id 110c5808c33da1427b2d8936).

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
  open conjecture and no known technique reaches it. Plan was a short, bounded both-polarity attempt on
  H1/H2 under the AME(8,4) protocol, stopping at the first sign of a stuck metric. Outcome: stopped after
  round 1 (see Stop decision).

## Rounds log

Metric pinned before round 1: best cross-family referee score of a novel result (4 closes H1 or H2,
3 strictly narrows the residual, 2 rigorous barrier or equivalence, 1 correct but not new, 0 wrong).

| Round | Architecture | Models (generator -> referee) | Credits | Result | Flat? |
|---|---|---|---|---|---|
| 1 | Aletheia-lite, 4 named targets, one per family | h2: gpt-6.3-astra -> opus; h1: opus -> astra; next-block: grok-4.7 -> astra; barrier: mai-code-2 -> opus | 902 | best 3: h2 accept (3), h1 minor (3), next-block major (3), barrier major (1, not new) | no |

Round 1 results (files in rounds/r01, referee reports appended):
- h1-structural (Opus, about 14 active min): Lemma 2, the first-pair inequality x + L + R + 1 <= q^2 with
  L, R, x+L and x+R all primes >= q (sharpens extend_both). Corollary 3 gives the gap-4 normal form for H1:
  p = 1 mod 6, x in [q^2-3q, q^2-2q-3], and x-pq, x-p^2 prime. Theorem 4 (needs the published Goldbach
  verification to 4e18, not Lean-usable): a counterexample needs m >= 98,222,287. Barrier sketch: the H1
  cover is a centered self-referential cover, so closing H1 needs a Conjecture 6 type bound or restricted
  Goldbach for x. The referee called the claim that every proof must do so unsupported.
- h2-structural (Astra, about 6 min): exterior order statistics x + s_u + s_v + 1 <= p_{m+h}^2. Moving only
  B_p and sliding the window gives y > s_1 unless p = 5 mod 6 and x+p is prime. Accepted.
- next-block (Grok, about 29 min, slowest): extending the free tail to q gives Delta about q/3, which still
  kills only gap 2. The claimed sharp barrier was rejected as unproved (missed one-sided optima).
- barrier (MAI, about 6 min): only restated known implications. Its fake-primes model was inconsistent.

## Stop decision (2026-12-21 23:35 PT)

Stopped after round 1 rather than running 5 to 30 rounds:
1. join.txt: points of a narrowing reduction are held until its whole tree closes, so the round 1
   conditions have no board value unless H1 and H2 are fully proved.
2. Closing H1/H2 needs either 6a(m)+8 < p_m^2 + p_{m+1} for all m or Goldbach for specific unknown x. The
   bound is Ziller-Morack Conjecture 6 territory: Iwaniec-type Jacobsthal bounds have the right order p^2
   but an ineffective constant, and paired versions are weaker still. Using t >= 2 later primes cannot
   help: p_{m+t}^2 - q^2 grows like 2tp log p, while gaps in the clean exterior set grow like t log^2 p.
3. Playbook section 3: a metric stuck on a rung equivalent to an open problem is a stop signal.
Restart only if new literature gives an explicit upper bound for the paired Jacobsthal function of
primorials (A288815) of size below p^2, or if H1/H2 change upstream.

## Architecture comparison

| Architecture | Rounds | Credits | Best | Notes |
|---|---|---|---|---|
| Aletheia-lite (4 cross-family generator -> referee pairs) | 1 | 902 | 3 | Astra was the fastest and most efficient (accept in about 6 min). Opus was deepest. Grok was slow and overclaimed a barrier. MAI added nothing new. Every referee caught an overclaim or a novelty problem. |

## Dead ends (do not repeat)

- Generic step-6 progression argument: closes everything except H1/H2 (all agents agree).
- Using the hypothesis at later blocks via extend_both: kills prime gap 2 only.
- Other progressions (i = 5 mod 6 when N = 1 mod 3) yield i prime and 2N - i = 3k with k rough, not a
  Goldbach pair.
- Rescaling by units via CRT maps the sieve for 2N to sieves for other even numbers: no new information.
- Abstract fake-primes slot models without periodic residue classes (round 1 barrier track): invalid.
- Reflection i -> x - i in H1: a relabelling automorphism that adds no constraint.
- Using t >= 2 later primes in the exterior extension: weaker than t = 1 asymptotically.
- Mining merged reductions for free step proofs: only R1 exists, and none of its helpers closes H1 or H2.

## Automation

The 2-hourly freshness automation was cleared on 2026-12-21 at 23:40 PT, when paid work stopped (no runs left to pause). Re-create it from the coordinator's protocol if the problem is reopened.

