# T3-oddq session 2

Target: R2.H1 (an odd eventual digit never occurs). The even far-gap step R2.H2.R1.H2 was not advanced; NB9 still gives w > 169j/50 there. Exact integers only (`py -X utf8`). Nothing outside this folder was written.

Notation matches `notes/math.md` and `submit/oeis-a233592.R2.H2.R1.H1.lean`. For a candidate tail digit q write q(q+4) = c^2 u with u squarefree, k = j^2 u, 0 < j < c, m = floor(sqrt k), w = j(q+2) - c m, S = sqrt(q(q+4)), alpha = (q+S)/2. The conjugate sequence is y_0 = sqrt k, y_{n+1} = b_n/(b_n + y_n). Preperiod N means the tail starts at index N. Digits are positive and nondecreasing.

## Indexing correction

Session 1 said N ≥ 6 is not Lean because non-distinguished word length n = 5 is open. That is off by one. The dossier uses word length n and onset N = n+1. Filed R1.H2.R1 closes non-distinguished n = 4, which is onset 5. The open non-distinguished n = 5 is onset 6, so it blocks a claim of N ≥ 7, not of N ≥ 6. Upstream `four_to_two` gives N ≤ 4 implies N ≤ 2. Together with the filed onset-5 closures, **any counterexample has N ≥ 6, Lean-pending merge**. NB21 already gives the same bound on paper. No argument below uses N ≥ 7, and N ≥ 6 does not by itself delete any odd residue class found here.

Odd q is the nonintegral branch: `square_ratio` shows k q = M^2 (q+4) implies q even. So c does not divide j q.

## PROVED

### P1. Odd discriminant, inert 2, even norm valuation

(Carried from session 1, proof re-read.) Let q be odd and positive. Then q(q+4) ≡ 5 (mod 8), so in the squarefree decomposition both c and u are odd and u ≡ 5 (mod 8). Thus 2 is inert in Q(sqrt u).

For every A, C in Z and every u ≡ 5 (mod 8), if N = A^2 - u C^2 ≠ 0 then v_2(N) is even. If A = 0 or C = 0 the claim is immediate (u odd). Otherwise write A = 2^α A_1 and C = 2^γ C_1 with A_1, C_1 odd. If α ≠ γ the smaller square dominates. If α = γ then N = 2^{2α}(A_1^2 - u C_1^2) and A_1^2 - u C_1^2 ≡ 1 - 5 ≡ 4 (mod 8), so the second factor has valuation exactly 2.

Re-checked, not used as the proof: session 1 `verify_lemmas.py` was re-run and printed `ALL_ASSERTS_PASSED` (2000 odd q ≤ 4000, 15990 pairs).

### P2. Hit norm, and the odd product valuation

(Carried from session 1, algebra re-checked.) The continuant recurrence U_{n+1} = b_n U_n + b_{n-1} U_{n-1} holds for every orbit, with U_0 = 1 and U_1 = m + sqrt k. Writing U_n = A_n + B_n sqrt k,

N(U_n) = A_n^2 - u (j B_n)^2,

so P1 gives that v_2(N(U_n)) is even whenever q is odd.

At a first hit of index N, prod_{i<N} E_i = 2 P j / c with P = prod_{i<N} b_i, and

N(U_N) = (-1)^N 2 P j / c.

(The identity is the dossier continuant formula |N(U_N)| = 2 P j / c; the sign was checked on the good tails of sqrt 2 and sqrt 5, absolute norms 1 and 4, re-confirmed by the re-run.) Since the left side is an integer and c is odd, c divides P j. With d = gcd(j, c), c' = c/d and j' = j/d, one gets c' | P. Comparing valuations,

v_2(P) + v_2(j) is odd.

This is necessary, not contradictory: both parities of v_2(j) + v_2(m) occur in the far box (computed C1, re-run: 158 even, 186 odd among 344 rows).

`conjugate_root` and `predecessor` do not use `Even q`. At a first hit one still has b_n = x_{n+1} y_n and y_{n+1} = x_{n+1} - q.

### P3. Refiled: the odd half-cap is a corollary of NB1, plus one lower bound

NB1 (referee-accepted) gives b_i < (q-1)/2 for every i ≤ N-2, for a least hit N ≥ 5. For odd q, (q-1)/2 is an integer, so b_i ≤ (q-3)/2. Session 1 called this a new integer step. It is not: it is the odd rounding of NB1. The only extra line, still correct, is the lower bound on the last pre-tail digit. Since N ≥ 5 implies y_{N-1} > 1/2 and b_{N-1} = alpha y_{N-1} > q/2, an integer strictly above q/2 is at least (q+1)/2. So

(q+1)/2 ≤ b_{N-1} ≤ q-1, and b_i ≤ (q-3)/2 for every i ≤ N-2.

The jump is at least 2. This does not beat the A-fargap third-from-last cap (C10: V+1 < (2q-2)/5 for odd q).

### P4. The gap box does not need even q

(Carried; conference agreed after reading upstream `sieve`.) For 0 < j < c and u ≥ 2, w = j(q+2) - c m is an integer with 1 ≤ w ≤ c+1. The tail cap is used only for j < w and for "2j < w implies w does not divide c m". The Lean statement of `sieve` has no `Even q` hypothesis. An odd counterexample, if it exists, lies in

2j < w ≤ c+1, w does not divide c m, c odd, u ≡ 5 (mod 8),

and, by NB9, w > 13j/4, and by P2, v_2(P)+v_2(j) is odd. NB2 already excludes w ≤ 3j.

### P5. Fixed remainder for gcd(c, q+r)

Let q be odd, c^2 u = q(q+4), and let r be an integer. Then d = gcd(c, q+r) divides r(r-4).

Proof. (q+r)(q+4-r) = q(q+4) + r(4-r), so

q(q+4) = (q+r)(q+4-r) + r(r-4).

Hence c^2 u ≡ r(r-4) (mod q+r). If d divides c and d divides q+r, then d divides c^2 u and d divides (q+r)(q+4-r), so d divides the remainder r(r-4).

Checked, not used as the proof: `census.py` tested every odd q ≤ 3000 and every r with |r| ≤ 12 (37500 pairs, 0 failures).

### P6. The last pre-tail digit meets c in a fixed divisor

Let N ≥ 5 be a least odd hit, t = b_{N-1}, and h = q+1-t. Minimality and P3 give 2 ≤ h ≤ (q+1)/2, and t = q+(1-h). P5 with r = 1-h yields

gcd(c, t) divides (h-1)(h+3).

Since c is odd one may replace the bound by its odd part. In particular:

- if t = q-1 (so h = 2), then gcd(c, t) divides 5;
- if t = q-2 (so h = 3), then gcd(c, t) divides 12, hence divides 3.

If c' divides t, then c' divides that constant. But c' > 1: c' = 1 would mean c divides j, impossible for 0 < j < c, and c is odd so c' ≥ 3. Therefore:

- h = 2 and c' | t imply c' = 5, hence j/c ∈ {1/5, 2/5, 3/5, 4/5};
- h = 3 and c' | t imply c' = 3, hence j/c ∈ {1/3, 2/3}.

These are finite ratio lists, not a proof that either case occurs.

### P7. Two L = 4 classes never have c' dividing the last digit

The accepted certificate `rounds/r03/A-fargap/caps.py`, re-run here as

```
py -X utf8 caps.py 4 10000 4 1
```

returns exactly the six odd classes of A-fargap C4, and no endpoint:

| class | path of h |
|---|---|
| 5 mod 10 | 2, 5/4, 1, 169/125 |
| 23 mod 30 | 2, 5/4, 6/5, 97/90 |
| 51 mod 70 | 2, 5/4, 7/5, 254/245 |
| 485 mod 1110 | 3, 10/9, 111/100, 4127/4107 |
| 215 mod 1110 | 3, 10/9, 111/100, 4238/4107 |
| 1055 mod 1110 | 3, 10/9, 111/100, 4349/4107 |

On every class whose path starts with h = 2, the accepted node data give slope 1/a = 2 and offset -1/4 at that node (A-fargap C3 table, and the same values from `class_div.py`). The child h = 5/4 is the second step of all three such classes. The digit is therefore

a q + b - h = q/2 - 1/4 - 5/4 = (q-3)/2.

So, for any odd hit with q ≥ 10000 and w ≤ 4j whose class starts with h = 2, the last two determined digits are t = q-1 and U = (q-3)/2.

Now gcd(c, U) = gcd(c, q-3), because c is odd, and P5 gives gcd(c, q-3) | 21. Combined with P6:

- q ≡ 5 (mod 10): t = q-1 ≡ 4 (mod 5), so 5 does not divide t. Since gcd(c, t) | 5, one has gcd(c, t) = 1. Thus c' does not divide t.
- q ≡ 23 (mod 30): t = q-1 ≡ 2 (mod 5), so again gcd(c, t) = 1, and c' does not divide t. Furthermore U = (q-3)/2 = 5(3k+2) when q = 30k+23, so 5 divides U. But gcd(c, U) | 21, hence **5 does not divide c**.

The three h = 3 classes are all ≡ 5 (mod 30), so they do not meet q ≡ 23 (mod 30). The "5 does not divide c" sentence is therefore every hit in that congruence with w ≤ 4j and q ≥ 10000, not a property of one optional path.

### P8. The 2-adic parity bit does not close the odd L = 4 tree

On each of the six classes the determined digits are affine, M(q) = D_0 + t Δ on q = s + t n (`parity_tree.py`). A valuation is constant when Δ = 0 or v_2(Δ) > v_2(D_0), and otherwise takes both parities on the progression. Directly from the forms:

- 5 mod 10: t = q-1 = 10k+4. For k even, v_2(t) = 2; for k odd, v_2(t) = 1.
- 23 mod 30: t = 30k+22 = 2(15k+11). For k even, v_2(t) = 1; for k odd, v_2(t) ≥ 2.
- 51 mod 70: t = 70k+50 = 2(35k+25). Same split on the parity of k.
- 485, 215, 1055 mod 1110: t = q-2 is odd, so v_2(t) = 0, but the second digit (q-5)/3 has v_2 = 1 for one parity of the step and at least 2 for the other (explicitly: 370k+160, 370k+70, 370k+350).

In every class the parity of v_2 of the determined product takes both values for infinitely many q. P2 needs the full product, including undetermined early digits, to have odd valuation together with v_2(j). A free early digit can realise either parity. **No node of this tree is deleted by the parity bit.** This is the negative answer to the conference target at the first open slice 13j/4 < w ≤ 4j. The slice w ≤ 13j/4 is already empty (NB9; re-run `caps.py 13/4 10000 5 1` and `parity_tree.py` both give 0 nodes). The slice w > 4j is not constrained by this tree.

### P9. What N ≥ 6 does not do

The L = 4 depth-4 certificate has no endpoint, so it does not see a bounded onset. The one endpoint found at L = 5, depth 4, has N = 5 (class 657 mod 10080) and is already excluded by the onset-5 closures. Interior survivors at depth 4 are compatible with N ≥ 6. The extra half-cap on b_{N-4} does not shrink the h-range at the root below what C2 already uses. N ≥ 6 is recorded so it is not mis-applied; it is not a new exclusion.

## COMPUTED

Scripts in this folder. Commands:

```
py -X utf8 -B parity_tree.py
py -X utf8 -B class_div.py
py -X utf8 -B census.py
```

and, from session 1, `py -X utf8 -B verify_lemmas.py` (all asserts passed; far box 344 = 158 + 186, matching the conference spotcheck).

- C1. Fixed-divisor spot check: 37500 pairs, 0 failures (P5 is not this check).
- C2. `parity_tree.py` at L = 13/4, depth 5: 0 nodes. At L = 4, depth 4: 6 interior nodes, 0 endpoints, all 6 with both suffix parities. Density of the six classes: 584/3885.
- C3. Affine digits on those six classes, from `class_div.py` (same paths as the accepted script):

| class | digits, in backward order |
|---|---|
| 5 mod 10 | q-1, (q-3)/2, (2q-10)/5, (2q-15)/5 |
| 23 mod 30 | q-1, (q-3)/2, (2q-11)/5, (q-8)/3 |
| 51 mod 70 | q-1, (q-3)/2, (2q-12)/5, (2q-18)/7 |
| 485 mod 1110 | q-2, (q-5)/3, (3q-25)/10, (10q-114)/37 |
| 215 mod 1110 | q-2, (q-5)/3, (3q-25)/10, (10q-115)/37 |
| 1055 mod 1110 | q-2, (q-5)/3, (3q-25)/10, (10q-116)/37 |

The constant in P5 applied to each linear form is large (product of the crude bounds is 10^6 to 10^9). It does not pin c' to a fixed integer once the early digits are included.

- C4. Far-box census inside the six classes, odd q ≤ 20000, with w > 13j/4, 2j < w ≤ c+1, and w not dividing c m:

| class | far rows | rows with c' dividing t | rows with c' in {3, 5} | v_2(j)+v_2(m) even/odd |
|---|---:|---:|---:|---|
| 5 mod 10 | 2481 | 0 | 0 | 1234/1247 |
| 23 mod 30 | 214 | 0 | 0 | 69/145 |
| 51 mod 70 | 144 | 0 | 0 | 56/88 |
| 485 mod 1110 | 11 | 0 | 0 | 6/5 |
| 215 mod 1110 | 5 | 0 | 0 | 4/1 |
| 1055 mod 1110 | 0 | 0 | 0 | 0/0 |

The zeros in the first two rows are the theorem P7, not a search result. The zeros in the other rows are only up to 20000. Both parities of v_2(j)+v_2(m) occur in every class that has rows. So the first digit still cannot carry P2 alone.

- C5. At L = 5, depth 4, cutoff 10000, the same script finds 117 nodes: 116 with both suffix parities, 1 interior node with constant suffix valuation 0 (all four determined digits odd) at q ≡ 3603 (mod 15054), and 1 endpoint at N = 5, q ≡ 657 (mod 10080), which onset 5 already excludes. The constant-odd node forces the oddness in P2 to come from j or from a digit before the determined suffix. It does not contradict P2. The list of 117 residues is the output of `parity_tree.summarize(5, 10000, 4)`; it was not copied in full because it does not close anything. Pushing L further was not done: the handoff forbids another ratio chase, and L = 5 already has 117 classes.

## DEAD_END

### D1. Parity closure of the odd far-gap tree

This was the conference target. It fails for a structural reason, not a depth cutoff. The certificate with L = 13/4 has no survivor to which a parity bit could be applied; that region is already empty by NB9. On the first open slice, L = 4, every survivor has a determined digit of non-constant 2-valuation (P8), and undetermined early digits can realise either parity. Stopping "when every child has even total" never fires. The same holds at L = 5 except for one constant-odd suffix, which still leaves an odd full total available. Do not rerun this bit on a deeper copy of the same tree unless the early digits are proved odd, or the word is fully affine (an endpoint with N ≥ 6). No such endpoint exists at L = 4, depth 4, for q ≥ 10000.

### D2. Two further 2-adic shape probes, same phenomenon as session 1

Not used. Recorded so they are not retried.

- After the first digit, v_2(B) in the integer quadratic A x^2 = B x + C is odd, but it becomes even on real non-hitting orbits. First even value in `b_parity.py`: q = 21, j = 1, step 4. The hit state has v_2(B) = v_2(q) = 0, so parity of v_2(B) is not an obstruction.
- v_2 of the denominator of the rational part of x_i is not always even. First odd value in `phi_den.py`: q = 21, j = 1, index 7, denominator 346. An odd last digit, which would force denominator 2 at the predecessor, is not forbidden by this valuation.

Session 1 D1 (no odd near-gap proof by flooring), D2 (hit shape of y is reachable), and D3 (v_2(tau+nu) and phi/theta) stay dead. They were not rerun.

### D3. c' dividing t does not finish the six classes

On the two h = 2 classes of P7 the intersection is empty, which pushes c' onto the earlier product, not onto a single progression. On the other four classes, c' | t forces c' ∈ {3, 5} and a finite list of ratios j/c (P6). Those ratios are Pell data, not a contradiction, and the census found none of them in the far box by q = 20000. The complementary case, c' not dividing t, leaves c' free to divide the earlier product. Intersecting with c' | m t was checked as a special case of that complementary branch; it is not forced, because a middle digit may carry the prime. Do not treat "c' | m t" as the remaining case.

## CONJECTURED

Nothing. P2 is necessary and consistent with the far-box census. No parity or divisibility found here fails for every odd candidate.

## What remains open

R2.H1 is open. The odd far box is still

w > 13j/4, 2j < w ≤ c+1, w does not divide c m, c odd, u ≡ 5 (mod 8), v_2(P)+v_2(j) odd,

with N ≥ 6. Inside w ≤ 4j and q ≥ 10000 the digit q must lie in the six classes above, with the affine suffix in C3, and with the extra constraints of P6 and P7 (in particular 5 does not divide c when q ≡ 23 mod 30). The region w > 4j is untouched by that certificate.

R2.H2.R1.H2 is unchanged: even q still requires w > 169j/50.

## Handoff

Do not rerun D1–D3. Do not add another depth to the L = 13/4 tree, and do not expect the suffix parity bit to close a tree that still has undetermined early digits.

The constraint that is actually new is P5–P7: c meets the last digit in (h-1)(h+3), and on two positive-density classes c' does not divide that digit at all. A later session that wants a closure should start from a fully affine word (endpoint, N ≥ 6) or from the finite-ratio list j/c ∈ {1/3, 2/3} or {1/5, ..., 4/5}, and feed P5 into the chain norm N(2x_1+1) = 1. The six classes are the search space only for w ≤ 4j. The region w > 4j needs a different invariant; the 2-adic shape of y and of (A, B, C) has been tried enough times.
