# Next-block barrier for extend_both (oeis-a072753)

Target: strengthen `extend_both` (upstream R1) so that, in an H1 or H2
configuration, `a(m+1) >= a + Delta` contradicts `6 a(m+1) + 7 <= q^2`
for prime gaps `q - p >= 4`. Result: a sharp barrier. The shape cannot
force anything beyond `p/3` plus prime-gap terms, and that is short of
the gap-4 threshold by about `p/6`.

Status: does not close H1 or H2.

Notation matches `notes/upstream_R1.lean` and `notes/context.md`.
`p = primeAt m`, `q = primeAt (m+1)`, `g = q - p`, `a = sieveGap m`,
`x = 6(a+1) + 2b` with `b in {0,1}` (H1 is `b = 0`, H2 is `b = 1`).
Sieving primes are `primeAt j` for `j in [3, m]`, i.e. the primes in
`[5, p]`. An index is old-covered when one of its two partners is
divisible by such a prime. `a(m+1)` means `sieveGap (m+1)`.

## PROVED. Free tail out to q, not merely out to p

`extend_both` spends the two slots of `q` on the two junctions of the
optimal window and fills each outer tail with old slots, using that every
integer in `(1, p]` coprime to 6 has a prime factor `<= p`. The same
hitting lemma holds on the longer interval `(1, q)`.

Lemma (outer hit below q). Let `m >= 3` and let `n` be an integer with
`1 < n < q` and `gcd(n, 6) = 1`. Then some prime in `[5, p]` divides `n`.

Proof. `n >= 5`. Let `r = minFac(n)`. Then `r` is prime, `r >= 5`
(neither 2 nor 3 divides `n`), and `r <= n < q`. So `r` is a prime in
`[5, p]`.

The next integer of either partner form may be `q` itself, so the lemma
is sharp: the hypothesis `n < q` cannot be relaxed to `n <= q` for every
`x`.

Lemma (tail-to-q extension). In an H1 or H2 configuration, write

    s_R = floor((q - 1)/6)
    s_L = floor((q - 2)/6)    if b = 0
        = floor((q - 1)/6)    if b = 1

Then `a(m+1) >= a + Delta_0` with `Delta_0 = 2 + s_L + s_R`.

Proof. Same construction as `extend_both`, with unequal tails. Index the
abstract interval by `k = 1, ..., L` where `L = a + 2 + s_L + s_R`. Set

    c = 2b - 1 - 6(s_L + 1)
    d = -6(a + s_L + 2) - 1

Old prime `r` uses the two symmetric classes `r | (6k + c)` and
`r | (6k + d)`. The prime `q` uses the two singleton classes
`k = s_L + 1` and `k = s_L + a + 2` (the junctions). These are legitimate
residue classes mod `q`.

- Interior. For `k = i + s_L + 1` with `i in [1, a]`,
  `6k + c = 6i + 2b - 1` and `6k + d = -(6(a+1-i) + 1)`. The H1/H2
  interior cover supplies an old prime hitting one of them.
- Left tail. For `1 <= k <= s_L`, set `s = s_L + 1 - k`. Then
  `6k + c = -(6s + 1 - 2b)`, and the positive value `6s + 1 - 2b` lies
  in `(1, q)` and is coprime to 6. Outer hit below q supplies an old
  prime. For `b = 0` the value is `6s + 1 <= 6 s_L + 1 < q`; for `b = 1`
  it is `6s - 1 <= 6 s_R - 1 < q`.
- Right tail. For `s_L + a + 3 <= k <= L`, set
  `s = k - (s_L + a + 2)`. Then `6k + d = 6s - 1`, and
  `1 < 6s - 1 < q` for `1 <= s <= s_R`. Outer hit again.
- Junctions. `k = s_L + 1` and `k = s_L + a + 2` are distinct
  (`a >= sieveGap 3 = 2`) and are covered by the two slots of `q`.

Every `k in [1, L]` is covered, so `Coverable (m+1) L`, hence
`L <= sieveGap (m+1)`.

Compared with upstream `extend_both`, which uses
`t = floor((p - 1)/6)` on both sides, the gain is a prime-gap term:

    Delta_0 - (2 + 2t) = s_L + s_R - 2t = O(g),

since `s_R - t <= floor((q - p)/6) + O(1) = O(g)`. Numerically
`Delta_0 = q/3 + O(1) = p/3 + g/3 + O(1)`.

Exact size. `q > 3` is `1` or `5` mod 6.

- `b = 0`, `q = 6u + 1`: `s_R = u`, `s_L = u - 1`, `Delta_0 = 2u + 1`,
  `6 Delta_0 = 2q + 4`.
- `b = 0`, `q = 6u + 5`: `s_R = s_L = u`, `Delta_0 = 2u + 2`,
  `6 Delta_0 = 2q + 2`.
- `b = 1`, `q = 6u + 1`: `s_R = s_L = u`, `Delta_0 = 2u + 2`,
  `6 Delta_0 = 2q + 10`.
- `b = 1`, `q = 6u + 5`: `s_R = s_L = u`, `Delta_0 = 2u + 2`,
  `6 Delta_0 = 2q + 2`.

In every case `6 Delta_0 <= 2q + 10`.

## PROVED. Tail-to-q still kills only gap 2

The H1 product hypothesis is `x >= q(p + 1)`, i.e. `6a >= q(p + 1) - 6`.
Combined with the tail-to-q cover,

    6(a + Delta_0) + 7 >= q(p + 1) + 6 Delta_0 + 1.

The next-block hypothesis `6 a(m+1) + 7 <= q^2` is contradicted only if
this exceeds `q^2`, i.e. only if `6 Delta_0 + 1 > q(g - 1)`.

- `b = 0`, `q = 6u + 1`: need `2q + 5 > q(g - 1)`, i.e. `g < 3 + 5/q`.
- `b = 0`, `q = 6u + 5`: need `2q + 3 > q(g - 1)`, i.e. `g < 3 + 3/q`.

Since `g` is even and `q > 3`, both inequalities hold if and only if
`g = 2`. For `g >= 4` the shortfall (amount by which `q^2` still exceeds
the lower bound) is

    q(g - 1) - (6 Delta_0 + 1) = q(g - 3) - 5    if q = 1 mod 6, b = 0
                                = q(g - 3) - 3    if q = 5 mod 6, b = 0

For gap 4 this is `q - 5` or `q - 3`, about `p`. In index units the
missing length is about `p/6`. Gap 6 is short by about `3q`.

H2 with the product alternative `x >= q(p + 1)` is the same calculation
with `6a >= q(p + 1) - 8`, which replaces `6 Delta_0 + 1` by
`6 Delta_0 - 1`. For `b = 1` one still gets a contradiction only for
`g = 2` (`2q + 10 > q(g - 1) + 1` forces `g < 3 + 9/q`). The square-only
H2 lower bound `x >= p^2 + q` gives

    6(a + Delta_0) + 7 >= p^2 + q + 6 Delta_0 - 1,

so the margin against `q^2` is at most `p^2 + q + 6 Delta_0 - 1 - q^2`.
For `g = 2` and `b = 1` this equals `6 Delta_0 - 3p - 3`, which is `+6`
at `p = 5`, `0` at `p = 11`, and negative for every larger prime gap of
2 (`-6` at `p = 17`, then `<= -18`). A zero margin does not contradict
`6 a(m+1) + 7 <= q^2`. The `p = 5` positive margin is irrelevant: the
known value `sieveGap 3 = 2` gives `x = 20 < 25 + 7 = p^2 + q`, so the
square hypothesis does not hold. For every `g >= 4` the square margin is
negative by at least 38 (`p = 7`). Tail-to-q therefore does not remove
the H2 square case for any gap that actually occurs. (Upstream
`extend_both` already kills the product case of gap 2; the square case
was never in range of this shape.)

## PROVED. Slot exhaustion: the shape adds only prime-gap terms

This is the barrier. Fix the old classes to be the symmetric classes of
`x` (they are locked as soon as the interval contains the optimal window,
by `slot_essential`). The only free choices are the two classes of `q`.

Geometry, `b = 0` (H2 is the same with both small partners of the form
`6s - 1`). The optimal window is `i = 1, ..., a`, with old-survivors at
the junctions `i = 0` and `i = a + 1` (H1: `x + 1` and `x - 1` are prime
and larger than `p`; H2: `x - 1` is prime. The partner of each junction
is `+/- 1`, which no prime divides).

- Right of `i = a + 1 + s`, `s >= 1`: small partner `w = 6s - 1`, large
  partner `x + 6s - 1`. Old-covered if some `r <= p` divides `w`, or if
  `x = -w (mod r)`.
- Left of `i = -t`, `t >= 1`, `b = 0`: small partner `w = 6t + 1`, large
  partner `x + 6t + 1`. Same criterion.

Lemma (obstruction is a prime). If a right or left index outside the
window is an old-survivor and its small partner `w` satisfies `w < q^2`,
then `w` is prime and `w >= q`.

Proof. The junction has small partner 1. For a positive survivor, `w > 1`
and no prime `<= p` divides `w`. If `w` is composite then
`minFac(w)^2 <= w < q^2`, so `minFac(w) < q`. That factor is a prime
`>= 5` (coprime to 6) and `< q`, hence `<= p`, contradiction. So `w` is
prime. It is not `<= p`, so `w >= q`.

Consequently every old-survivor on the outer tails, until partner `q^2`,
sits at the index of a prime of the partner form (`5 mod 6` on the right
for `b = 0`; `1 mod 6` on the left). The distance from the end of the
free tail to that survivor is `(pi - q)/6 + O(1)`, a prime gap divided
by 6. There is no composite obstruction and no second free tail.

Lemma (junctions spend both slots, unless `q` divides `x`). The junction
indices are `0` and `a + 1`. For H1, `x = 6(a + 1)`, so
`a + 1 = 0 (mod q)` if and only if `q` divides `x` (`q > 3` does not
divide 6). For H2, `x = 6(a + 1) + 2`, so `q` divides `x` if and only if
`6(a + 1) = -2 (mod q)`, a different single class, still one condition.
If `q` does not divide `x` in the H1 case, the two junctions lie in
distinct classes mod `q`. Any interval that contains the window and both
free tails must include both junctions, hence must use both q-slots on
exactly those two classes.

Lemma (periodicity does not bridge the next survivor). With the two
classes fixed as the junction classes, a right offset `s` with
`0 < s < q` lies in a junction class only if

    s = -a - 1 (mod q),

a single magic residue. In particular the right-junction class itself
repeats only at offsets that are multiples of `q`. The first candidate
past the free tail has offset `s_R + 1 = floor((q - 1)/6) + 1 <= q/6 + 1 < q`
for `q >= 5`, so it is not on the right-junction class. The same holds
on the left. Therefore:

- if the first prime of the partner form that is `>= q` is unsieved
  (`x` not congruent to `-pi` mod any `r <= p`) and its offset is not
  the magic residue, the corresponding side stops exactly at the free
  tail;
- a longer run on that side is possible only by the first several such
  primes being sieved, or by one of them landing on the single magic
  residue. Either way the extra length is `(pi_stop - q)/6 + O(1)`,
  where `pi_stop` is a prime.

Theorem (shape barrier). Let `Delta_shape(x)` be the largest excess over
`a` of a consecutive index interval that contains the optimal window and
is covered by the locked symmetric classes plus two classes mod `q`.
Then

    Delta_shape(x) = Delta_0 + (rho_R(x) + rho_L(x))/6 + O(1),

where `rho_R(x)` (resp. `rho_L`) is the distance from `q` to a prime of
the right (resp. left) partner form that is the first old-survivor on
that side lying outside the at most two residue classes mod `q` available
once the junctions are covered. In particular:

1. `Delta_shape(x) >= Delta_0` always (tail-to-q).
2. The excess over `Delta_0` is a sum of two prime-gap terms, not a
   second copy of `p/3`. The old slots contribute nothing past partner
   `q` except by hitting those primes through the large partner
   (`x = -pi mod r`), which is again a condition on primes.
3. No uniform argument of this shape can claim
   `Delta >= Delta_0 + c p` for a fixed `c > 0`. The minimum of
   `Delta_shape` over arithmetically admissible `x` is `Delta_0` itself
   (explicit model below). Closing gap 4 requires an extra about `p/6`
   in the index, i.e. `rho_R + rho_L > q - O(1)`, which is a uniform
   large-gap statement about primes avoiding `x` mod every `r <= p`.
   Slot counting does not prove that statement, and it is false for
   many admissible `x`.

One-sided reallocation does not escape the barrier. Dropping the left
tail frees a slot but loses `s_L ~ q/6` indices. The freed slot can jump
one extra unsieved prime on the right (or, with the remaining slot, the
first two). The net change against both-tails is

    -s_L + O((pi' - q)/6),

a prime-gap term minus `q/6`. It beats both-tails only if some unsieved
prime of the partner form lies at distance `> q` past `q`, which is
again a prime-gap hypothesis, not a structural `p/6` from the old slots.
The spare-slot case `q | x` (junctions share a class) likewise spends the
spare class on one extra residue and stops at the next prime outside
those two classes. Still a prime-gap term.

What was not claimed. A cover that abandons the symmetric classes and
repositions old slots is a different argument (the listed CRT-rescaling
dead end is the natural way to change classes, and it only renames `x`).
A merge of many medium gaps of the symmetric sieve, not adjacent to the
optimal window, is also a different shape. HEURISTIC only: such a merge
deletes a run of survivors lying in two classes mod `q`, of expected
extreme length `O(p / log q)`, times a typical gap `O((log p)^2)`, which
is `o(a)` when `a` is of H1 size `~ p q / 6`. It does not produce a
second free tail of length `p/3`, because a partner `< q` occurs only
near the endpoints `0` and `x`. This heuristic is not used above.

## Explicit models (direct divisibility, not a heuristic)

Model 1: the free tail is achieved, and it is far short of gap 4.
`p = 113`, `q = 127`, `g = 14`, `x = 16062`.

- `q(p + 1) = 14478 <= 16062 <= 16129 = q^2`, so the H1 product range holds.
- `x = 6 * 2677`, so the H1 shape would have `a = 2676`.
- `x - 1 = 16061` and `x + 1 = 16063` are both prime (checked), so both
  junctions survive and are stronger than "no factor `<= p`".
- `q` does not divide `x`. Junction classes mod 127 are `0` and
  `a + 1 = 10`.
- `s_R = 21`, `s_L = 20`, `Delta_0 = 43`.
- The first right survivor is offset `s = 22`, small partner
  `w = 131`, which is prime, large partner `x + 131 = 16193` not
  divisible by any prime `<= 113`, index `32 mod 127`, not in `{0, 10}`.
- The first left survivor is offset `t = 21`, small partner `w = 127 = q`,
  prime, index `106 mod 127`, not in `{0, 10}`.

So both sides stop exactly one step past the free tail, and that step is
a prime. `Delta_shape(x) = 43 = Delta_0`. The gap-14 threshold is

    (g (p + g - 1) - p - 1) / 6 = 275.

Shortfall `275 - 43 = 232` indices. The same `x` is coprime to every
prime in `[5, 113]` (checked by division). The only H1 hypotheses not
verified for this `x` are "`a` equals `sieveGap`" and Goldbach failure;
neither can cover the outer survivor at partner 131 or 127, because that
survivor is old-uncovered by direct division and misses both junction
classes. Any extend_both-shaped cover containing the window stops at
`Delta_0` for this arithmetic.

Model 2: prime-gap terms can exceed the deficit when `p` is tiny, so the
barrier is not "the excess is always 0". `p = 19`, `q = 23`, `g = 4`,
`x = 522` (in the product range, both endpoints free of primes `<= 19`,
`q` does not divide `x`). Free tail `Delta_0 = 8`. The first right
survivor outside the junction classes is at offset 7 (partner 41, after
23 and 29 were sieved by the large partner), and the first left survivor
is at offset 13 (partner 79). `Delta_shape = 20`, while the gap-4
threshold is only `11.33`. So for this small pair the prime-gap terms do
close the deficit. This does not scale: the deficit grows like `q/6`,
and the models below keep `Delta_shape` under the threshold once `p >= 23`.

## COMPUTED. Every admissible x with p < 250 and g >= 4, p >= 23

For every prime `p < 250`, every `x` in `[q(p + 1), q^2]` with `x = 0
(mod 6)`, `gcd(x, P) = 1` for `P` the product of primes in `[5, p]`, and
both `x - 1` and `x + 1` free of those primes, the shape-optimal excess
`Delta_shape` was computed by listing outer survivors (division by each
prime `<= p`) and taking the longest interval whose survivors lie in two
classes mod `q`. Script: `rounds/r01/_extend_probe.py`.

Findings, all for `g >= 4`:

- `p >= 23`: `Delta_shape <` the H1 index threshold, for every such `x`.
  Closest calls: `p = 37`, `g = 4`, max 20 against threshold `20.33`;
  `p = 47`, `g = 6`, max 42 against 44; `p = 163`, `g = 4`, max 78
  against `83.33`. None cross.
- The free-tail bound is attained: `p = 113`, `g = 14`, an admissible
  `x` has `Delta_shape = Delta_0 = 43` (model 1, and `x +/- 1` are
  prime); `p = 173`, `g = 6`, minimum excess equals `Delta_0 = 60`.
- The excess over `Delta_0` in this range is at most 26 (`p = 181` and
  `p = 211`), consistent with a short unsieved-prime gap, not with `p/6`
  (which is already 30 at `p = 180` and is the gap-4 deficit).

This computation is finite and elementary; it is not a proof for all `p`.
It is evidence that the prime-gap term in the barrier theorem does not
uniformly make up the `p/6` deficit, and that the minimum of the shape is
exactly `Delta_0`.

## Conclusion

PROVED: `a(m+1) >= a + Delta_0` with `Delta_0 = 2 + s_L + s_R ~ q/3`,
by extending `extend_both` from partners `<= p` to partners `< q`. This
contradicts `6 a(m+1) + 7 <= q^2` under the product lower bound if and
only if `g = 2`. For `g >= 4` the shortfall is `q(g - 3) - O(1)`.

PROVED: every longer interval of the same shape is stopped by a prime of
the partner form lying outside the at most two residue classes mod `q`
fixed by the junctions. The extra length is a prime gap divided by 6.
One-sided and spare-slot variants add the same kind of term and lose a
free tail of length `~ q/6` if they move a slot. The shape therefore
cannot force `Delta` beyond `p/3` plus prime-gap terms, and gap `>= 4`
needs about `p/2`.

COMPUTED: for all admissible `x` with `p < 250` and `g >= 4`, `p >= 23`,
the shape stays strictly below the H1 threshold, and for some of those
`x` (including endpoint-prime examples) the excess over `Delta_0` is 0.

Not proved: H1, H2, or any bound `Delta >= Delta_0 + c p`. Not claimed:
that repositioning old slots, or a non-adjacent merge, is impossible;
both are outside this shape, and the second is only heuristically too
small to beat a window of length `~ p q / 6`.

## Referee report (gpt-6.3-astra)

**Major revision.** The claimed sharp barrier is not proved. There is a
new, strictly stronger necessary inequality for a counterexample (score
3 for that result, not for the barrier).

**What survives.** Explicitly assume failure of the Goldbach conclusion,
not merely the H1/H2 antecedents. Only then does R1 `interior` supply
the old cover here. The change of index, signs of both affine forms,
two fixed classes per old prime (6 is invertible), junctions, inclusive
tail lengths and all four values of `6 Delta_0` check out. The two
junction *indices* need not represent distinct residues. R1 `outer_hit`
uses `<= p`; replacing it by `< q` and taking unequal tails is new.
Thus failure requires

    x + 1 - 2b + 6 Delta_0 <= q^2.

This is stronger than `narrow` whenever the tail gain is positive.
For example, at `(p,q)=(113,127)` the H1 arithmetic candidate `x=15888`
passes the product, coprimality and twin-prime tests and gives
`16117 <= 16129` in R1, but `16147 > 16129` here. For H2, `x=15902`
passes the product and other local tests (`15901` prime, `15899=13*1223`)
and gives `16129` versus `16165`. These are strict improvements of the
arithmetic filters, not assertions about actual `sieveGap` values.

**Thresholds.** The gap-2 comparison is correct for the *product lower
bound alone*, not an iff for a given `x`. H2's square expression is a
**lower**, not upper, bound on the actual margin. The listed twin-gap
values check out; for gap at least 4 use `6 Delta_0 <= 2q+10` to bound
the square expression by `p^2+3q+9-q^2`, checking `(7,11)` separately.
Failure of this test does not establish feasibility. The H1 strict
threshold is `Delta > (q^2-x-1)/6`; `275` in Model 1 is the worst-case
product threshold (so one would need at least 276, not 275).

**Why the barrier fails.**

- `slot_essential` gives private points in the old cover, not uniqueness
  or rigidity after adding `q`. Keeping old classes fixed is a restriction
  of the construction. Junctions coincide iff `q | (x-2b)`, not generally
  `q | x`. Dropping a tail frees a slot only if its junction is dropped
  too and the junction classes were distinct.
- The prime obstruction lemma holds for positive offsets with `w < q^2`.
  For an actual counterexample the missing range argument can use the
  next-block bound: a fixed pair of classes covering the interior cannot
  cover more than `(q^2-7)/6-a` additional indices, so a blocker occurs
  before `w=q^2`. There is no such argument for the artificial models.
  Even a prime blocker need not be close to `q`: the distance to a
  filtered prime is not bounded by an ordinary consecutive-prime gap.
  The first prime need not immediately follow the free tail: for
  `(43,47,2082)` the left candidates start with `49,55,61`; `61` and
  `2143` are prime and offset 10 misses both classes, but the free
  tail ends at 7, not 9.
- For a genuinely covered interior and fixed `q` classes, count offsets
  **from zero** on each side up to, but not including, the first
  uncovered offset. The excess is the sum of the two first missed
  offsets. Maximize over class pairs. A junction itself can be the first
  miss, so the two-prime formula does not describe this maximum.
- Models 1 and 2 have the reported outer blockers, but violate R1's
  upper tests (`16291 > 16129`, `571 > 529`), and their actual H1
  thresholds are 11 and 1. The interior is not covered even with two
  new classes: in Model 1 indices `25,29,40` survive in three distinct
  residues mod 127; in Model 2 indices `4,10,14` do so mod 23. Thus
  `43` and `20` are gains **assuming the interior covered for free**,
  not `Delta_shape` as defined. Nor was the all-later-blocks hypothesis
  verified. Finite relaxed examples cannot refute a uniform improvement
  on actual counterexamples or an asymptotic bound.

**Recomputation.** I reran `scan_large(250)` and independently enumerated
the first three distinct survivor residues on each side (enough for
any two classes), allowing a missing junction. `max_delta` discards
cut `-1`, forcing both junctions. Of the 90 relaxed candidates for
`23 <= p < 250`, `g >= 4`, four improve one-sidedly:
`(p,x): both -> best` is `(31,1278): 14 -> 17`, `(53,3372): 25 -> 28`,
`(89,9342): 38 -> 45`, `(113,14562): 48 -> 51`. For the first,
left residues `0,30,20` first occur at offsets `0,7,17` and right
residues `28,35,5` at `0,7,14`; choose `0,30`. The quoted aggregate
product-threshold comparison, equality examples and maximum extra 26
survive this correction **only as relaxed outer-tail statistics**.
