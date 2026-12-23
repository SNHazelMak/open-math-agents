# T3-oddq session 1

Target: R2.H1 (odd eventual digit never occurs), with the even far-gap step R2.H2.R1.H2 only as a comparison. Exact integers only (`py -X utf8`). Nothing outside this folder was written.

Notation matches `notes/math.md` and the Lean file `submit/oeis-a233592.R2.H2.R1.H1.lean`. For a candidate tail digit q, write q(q+4) = c^2 u with u squarefree, k = j^2 u, 0 < j < c, m = floor(sqrt k), w = j(q+2) - c m, S = sqrt(q(q+4)), alpha = (q+S)/2. The conjugate sequence is y_0 = sqrt k, y_{n+1} = b_n/(b_n + y_n). The continuants are U_0 = 1, U_1 = m + sqrt k, and U_{n+1} = b_n U_n + b_{n-1} U_{n-1}.

Indexing. Preperiod N means the first hit of x_N = alpha. Upstream `four_to_two` gives N ≤ 4 implies N ≤ 2. NB21 (referee-accepted paper) says a least onset N = 5 is impossible, so any counterexample has N ≥ 6 on paper. This is not fully Lean: R1.H1.R1 closes the distinguished words n = 5, 6, and R1.H2.R1 closes the non-distinguished word n = 4. Non-distinguished n = 5 is still the open hypothesis R1.H2.H1. Session 2 must not treat N ≥ 6 as a Lean fact.

Odd q forces the nonintegral branch: `square_ratio` proves that k q = M^2 (q+4) implies q even (upstream, the `odd_false` paragraph). So c does not divide j q.

## PROVED

### P1. Odd discriminant, inert 2, even norm valuation

Let q be odd and positive. Then q(q+4) ≡ 5 (mod 8). Indeed each odd residue mod 8 multiplies to 5 against q+4. In the squarefree decomposition both c and u are odd, and since c^2 ≡ 1 (mod 8) one has u ≡ 5 (mod 8). Thus 2 is inert in Q(sqrt u), and the ring of integers is Z[(1+sqrt u)/2].

For every A, C in Z and every u ≡ 5 (mod 8), if N = A^2 - u C^2 ≠ 0 then v_2(N) is even. Proof: if A = 0 then N = -u C^2 and u is odd, so the valuation is even. Likewise if C = 0. Otherwise write A = 2^α A_1 and C = 2^γ C_1 with A_1, C_1 odd. If α ≠ γ the smaller square dominates and the valuation is twice that exponent. If α = γ then N = 2^{2α}(A_1^2 - u C_1^2), and A_1^2 - u C_1^2 ≡ 1 - 5 ≡ 4 (mod 8), so the second factor has valuation exactly 2. The total is even.

Checked, not used as the proof: `verify_lemmas.py` tested every odd q ≤ 4000 (2000 values, all u ≡ 5 mod 8) and 15990 pairs (u, A, C) with u ≡ 5 (mod 8) and 0 ≤ A, C < 40.

### P2. Continuant norms stay even at 2; the hit forces an odd product valuation

The recurrence U_{n+1} = b_n U_n + b_{n-1} U_{n-1} holds for every orbit, because y_n = b_{n-1} U_{n-1}/U_n and U_{n+1} = U_n (b_n + y_n). Induction gives U_n in Z[sqrt k]. Writing U_n = A_n + B_n sqrt k,

N(U_n) = A_n^2 - k B_n^2 = A_n^2 - u (j B_n)^2,

so P1 gives that v_2(N(U_n)) is even for every n, whenever q is odd. In particular v_2(k - m^2) is even, since N(U_1) = m^2 - k.

At a first hit of index N one has theta_N = c/(2j), where x_i = phi_i + theta_i sqrt k and theta_0 = 1. The update theta_{i+1} = b_i theta_i / E_i with E_i = b_i^2 / nu_{i+1} gives

prod_{i<N} E_i = 2 P j / c,    P = prod_{i<N} b_i,

and N(U_N) = (-1)^N P^2 / prod_{i=1}^N nu_i = (-1)^N 2 P j / c. (The identity was checked on the good tails of sqrt 2 and sqrt 5, where the absolute norms are 1 and 4.) Since the left side is an integer and c is odd, c divides P j. Writing d = gcd(j, c), c' = c/d, j' = j/d, one gets c' divides P.

Comparing valuations, v_2(N(U_N)) = 1 + v_2(P) + v_2(j). P1 forces this to be even, so

v_2(P) + v_2(j) is odd.

Equivalently, a hypothetical odd hit must use an odd total power of 2 in j * b_0 * ... * b_{N-1}. This is necessary, not yet contradictory: both parities of v_2(j) + v_2(m) occur in the far box (computed C1).

The Lean lemmas `conjugate_root` and `predecessor` do not use `Even q`. So at a first hit of index n+1 one still has b_n = x_{n+1} y_n and y_{n+1} = x_{n+1} - q, for odd q as well.

### P3. Odd half-cap, for a least hit N ≥ 5

Let q be odd and let N ≥ 5 be the least hit index. Then b_i ≤ (q-3)/2 for every i ≤ N-2, while b_{N-1} ≥ (q+1)/2. The last pre-tail step is therefore a strict increase of at least 2.

Proof. Let epsilon = q+1 - alpha = 1/(alpha+1), so 0 < q epsilon < 1. Put t = b_{N-1}, U = b_{N-2}, V = b_{N-3}. Monotonicity and minimality give V ≤ U ≤ t ≤ q-1. The conjugate identities (Lean, parity-free) give y_{N-1} = t/alpha and y_{N-2} = U(alpha-t)/t. For i ≥ 2 one has y_i > 1/2: y_1 < 1/2, so y_2 > b_1/(b_1+1/2) > 1/2, and if y_i < 1 then y_{i+1} > b_i/(b_i+1) ≥ 1/2, strictly. Thus N-3 ≥ 2 and y_{N-2} = V/(V+y_{N-3}) < V/(V+1/2) ≤ U/(U+1/2), hence U + 1/2 < t/(alpha-t). The right side is at most (q-1)/(2-epsilon) < q/2, the last step because q epsilon < 2 and in fact < 1, so the inequality is strict. Therefore U < (q-1)/2. For odd q the bound (q-1)/2 is an integer, so U ≤ (q-3)/2. Monotonicity extends this to every i ≤ N-2.

For the lower bound on t: N ≥ 5 implies N-1 ≥ 2, so y_{N-1} > 1/2, and b_{N-1} = alpha y_{N-1} > q/2. An integer strictly above q/2 is at least (q+1)/2.

NB1 had b_i < (q-1)/2 for both parities. The new integer step is the odd rounding. It does not need N ≥ 6. With N ≥ 6 the same cap applies to b_{N-3} and b_{N-4}; it does not by itself beat the A-fargap bound V+1 < (2q-2)/5 (C8/C10), which remains stronger for the third-from-last digit.

### P4. The gap box does not need even q

For every candidate with 0 < j < c and u ≥ 2 (so c ≤ q+1 and j ≤ q), the excess w = j(q+2) - c m is an integer with 1 ≤ w ≤ c+1. Proof: S = q+2-e with 0 < e < 1 and j e < 2 (the `gap` estimate in upstream R2.H2.R1, which uses only j ≤ q). Then c(sqrt k - m) = w - j e, and 0 < sqrt k - m < 1, so 0 < w - j e < c, hence j e < w < c + j e < c+2.

The tail cap (every complete quotient < q+1, which follows from a constant q-tail by digit monotonicity) is used only for the two further conclusions of `sieve`: j < w, and 2j < w implies w does not divide c m. The Lean statement of `sieve` has no `Even q` hypothesis, and the proof that was read does not use parity. So an odd counterexample, if it exists, lies in the same box as R2.H2.R1.H2:

2j < w ≤ c+1,    w does not divide c m,    c odd,    u ≡ 5 (mod 8),

and, by NB9, w > 13j/4, and by P2, v_2(P)+v_2(j) is odd. NB2 already excludes w ≤ 3j. The near-gap Lean exclusion does not extend, for the reason in D1 below.

## COMPUTED

Script: `verify_lemmas.py`. Command: `py -X utf8 verify_lemmas.py`. All asserts passed.

- C1. For odd q ≤ 1500 with c ≥ 8 and c not dividing j q: 1466 candidates, every gap k-m^2 has even 2-valuation, and every w satisfies w ≤ c+1 (0 exceptions). The far box 2j < w ≤ c+1 with w not dividing c m contains 344 candidates. Among them v_2(j)+v_2(m) is even in 158 cases and odd in 186. So P2 is not implied by the first digit alone.
- C2. Shape scan in `probe_2adic.py` (42 orbits, q ≤ 800, a few j each, 8 steps): the reduced shape v_2(a)=v_2(b)=0, v_2(d)=1 of y = (a+b sqrt u)/d occurs once, at (q,c,u,j) = (671, 15, 2013, 2), on a non-hitting step. See D2.
- C3. Good-case norm check: sqrt 2 has |N(U_2)| = 1 = 2*2*1/4; sqrt 5 has |N(U_2)| = 4 = 2*16*1/8.

## DEAD_END

### D1. Removing `Even q` from the near-gap exclusion by flooring

Already recorded by r03 D-oddq. Restated so it is not retried. If w < 2j then x_1 > q/2. For odd q = 2r+1 this yields only b_1 ≥ r, not 2 b_1 ≥ q. The Lean `exclusion` uses 2 b_1 ≥ q to feed `later_bound`. P3 runs the other way: early digits are at most (q-3)/2, so the later-bound hypothesis 2 U ≥ q is false in every odd late tail. The two inequalities sit on opposite sides of q/2. There is no odd near-gap proof of that shape, and NB9 already forces w > 13j/4 anyway.

### D2. The hit shape of y is not forbidden

At a hit, y_N = (-q + c sqrt u)/2, so the reduced triple has v_2(d) = 1 and a, b odd. The valuation update was analysed exactly: if v_2(r d + a) = v_2(b), then v_2((r d+a)^2 - u b^2) = 2 v_2(b)+2, because the odd parts differ by 4 mod 8. That rule makes the shape reachable from (v_2(a), v_2(b), v_2(d)) = (0,0,0) by a digit of valuation 1, and from (0,0,1) by an odd digit. C2 found the shape on a real non-hitting orbit. Do not retry a pure shape obstruction.

### D3. Two other 2-adic candidates that fail on orbits

- v_2(tau_i + nu_i) even is not preserved. First failure: q = 45, j = 1, index 2, valuation 5 (`probe_2adic.py`).
- phi/theta is not always a 2-local integer. First failure: q = 77, j = 1, index 4, reduced denominator 24.

Denominator persistence of a single prime was already a dossier dead end. These are the same phenomenon at the prime 2.

## CONJECTURED

Nothing. The parity constraint in P2 is necessary and checked for internal consistency, but it has not been shown to fail for every odd candidate. No conjecture is promoted to fill that gap.

## Handoff for session 2

Do not rerun D1-D3. Do not push the constant 13/4 by another certificate depth: r03 already recorded that regress.

The open step is to prove that v_2(P)+v_2(j) is even, contradicting P2, or to prove a stronger congruence that P2's odd valuation cannot meet.

Suggested attack, in order:

1. Backward from the hit, not forward. The predecessor is rigid: phi_{N-1} = t/2 and theta_{N-1} = t c / (2 j q), with (q+1)/2 ≤ t ≤ q-1 and 2t - q a positive odd integer, while every earlier digit is ≤ (q-3)/2 (P3). The norm identity says the odd part c' of c divides P. Combine that divisibility with the valuation constraint, instead of treating them separately.
2. The even far-gap certificate tree (r03 A-fargap, `caps.py`) applies verbatim to odd q inside the box of P4, with L = 13/4 already cleared. Add one bit to each node: the parity of v_2 of the product of digits chosen so far, plus v_2(j). Digits on a fixed residue class of q are affine, a q + b - h, so for a modulus divisible by a high power of 2 their 2-valuation is eventually constant on each child. If every surviving child at the endpoint has even total valuation, P2 kills the tree. That would be a closure of R2.H1, not another ratio.
3. If the tree still has an odd-valuation survivor, the next test is the predecessor congruence t ≡ 0 (mod c'), coming from c' | P and from P3 bounding every factor except t and m. The case c' divides t is a single arithmetic progression and should be fed back into the same tree.
4. N ≥ 6 is paper (NB21), not Lean. A Lean transcription of P3 is short (it reuses `predecessor` and does not need `Even q`) and would make the odd half-cap available to a later formalisation. It does not close H1 by itself.
5. Data for the box: `verify_lemmas.py` writes nothing; rerun it. The 344 far-box rows at q ≤ 1500 are a sanity set, not a proof. Both parities of v_2(j)+v_2(m) occur, so the first digit cannot carry the argument alone.
