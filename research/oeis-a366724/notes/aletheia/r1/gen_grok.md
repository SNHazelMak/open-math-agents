# R1.H3 — first repeated step count

**PROVED — target.** `OMA.R_oeis_a366724_R1.H3` holds for every natural number. The argument is elementary arithmetic on the gap sequence of one phase. It uses no congruence obstruction beyond the division algorithm, no search, and no finite residual check. Every lemma below was checked for all `k <= 40` by `gen_grok_check.py` (same directory) before being marked PROVED.

Notation: `d` is the common difference (Lean’s `m`). Indices and offsets are natural numbers. Subtraction `a - b` is used only after `b <= a` has been proved, so it is exact (Lean `Nat.sub` does not truncate in those lines).

## 1. Coordinates and the Lean statement

**PROVED — Lemma 1 (rows).** Fix `k >= 2`. Write `K = k + 1` and, for `r >= 1`,

```
G_r = K - r,    T(r) = r(r - 1)/2,    S_r = sum_{v=1}^{r-1} v * G_v.
```

`T(1) = 0`, `S_1 = 0`, `T(r + 1) = T(r) + r`, and `S_{r + 1} = S_r + r * G_r`. These are the usual triangular recurrences (induction on `r`, including the empty sums at `r = 1`). Algebraically extend the same formulae through `r = k + 1`, so `S_{k + 1} = S_k + k * 1`. That extension is a number, not a claim that `Q_k` has `k` final gaps.

For `1 <= b <= T(k) + 1` let `rho(b)` be the unique row of gap `b`:

- if `1 <= r < k` and `T(r) < b <= T(r + 1)`, then `rho(b) = r` (exactly `r` gaps);
- if `b = T(k) + 1`, then `rho(b) = k` (one gap).

These intervals partition `{1, ..., T(k) + 1}` because `T(1) = 0` and the lengths `1, 2, ..., k - 1, 1` sum to `T(k) + 1`. Define

```
p(0) = 0,    p(m) = sum_{b=1}^{m} G_{rho(b)}    (1 <= m <= N),    N = T(k) + 1.
```

**PROVED — Lemma 1a (closed form).** `G_r + r = K`, so `p(m) = K * m - Phi(m)` with `Phi(m) = sum_{b=1}^{m} rho(b)`. Gaps are positive. They are nonincreasing: `rho` is nondecreasing and `G_r = K - r` is strictly decreasing in `r`, so a later gap is at most as large as an earlier one. Hence `p` is strictly increasing on `0, ..., N`.

**PROVED — Lemma 1b (row formula).** For `1 <= r <= k` and `0 <= u <= length(r)`, where `length(r) = r` if `r < k` and `length(k) = 1`,

```
p(T(r) + u) = S_r + u * G_r.
```

Proof: `p(0) = S_1 = 0`. Inside row `r` one adds `u` copies of `G_r` to `p(T(r))`. The end of row `r < k` is `p(T(r + 1)) = S_r + r * G_r = S_{r + 1}`, the start of the next row. The last point is `p(N) = S_k + 1`.

**PROVED — Lemma 1c (the Lean point set).** A natural number `y` satisfies the disjunction in H3 if and only if `y = p(m)` for some `0 <= m <= N`. Call this set `Q_k`.

- `y = 0` is `p(0)`.
- For `1 <= j' < k` and `r < j'`, the witness offset `u = r + 1` runs through `1, ..., j'`, and the displayed sum is `S_{j'}` because `Finset.range j' = {0, ..., j' - 1}` and the `s = 0` term vanishes. Also `s <= j' - 1 <= k - 2`, so `K - s >= 2` and Lean subtraction in `k + 1 - s` is exact.
- `y = S_k + 1` is `p(N)`.

Conversely every `p(m)` arises this way: `m = 0`; or `m = T(j') + u` with `1 <= j' < k` and `1 <= u <= j'` (set `r = u - 1`); or `m = N`. Strict increase makes the index unique. The endpoint of row `j'` is the start of row `j' + 1`, so shared boundary points are not duplicated as positions.

**PROVED — Lemma 1d (prefix).** For `2 <= j <= k` set

```
M_j = T(j) + (j - 1) = T(j + 1) - 1,
B_j = S_j + (j - 1) * G_j,
U_j = min(B_j, S_k + 1).
```

Then `p(M_j) = B_j` whenever `M_j <= N`, by Lemma 1b. The points of `Q_k` with position `<= B_j` are exactly `{p(m) : 0 <= m <= min(N, M_j)}`, and their maximum position is `U_j`.

- If `j < k`, then `M_j = T(j + 1) - 1 < T(k) <= N`, and `B_j = S_{j + 1} - G_j < S_{j + 1} <= S_k < S_k + 1`, so `U_j = B_j` and the special point `S_k + 1` is not in the prefix.
- If `j = k`, then `M_k = T(k) + k - 1 >= T(k) + 1 = N` (because `k >= 2`), so the index cap is `N` and `U_k = S_k + 1`. The Lean bound `B_k = S_k + (k - 1)` is at least `S_k + 1`, so it does not add points: every point of `Q_k` is allowed, and positions `S_k + 2, ..., S_k + (k - 1)` are not in `Q_k`.

**PROVED — Lemma 2 (H3 in index form).** For `2 <= j <= k`, the Lean statement at that `j` (quantified over `t` and over Lean’s `m`) is equivalent to: there do not exist `d >= 1` and indices

```
0 <= b_0 < b_1 < ... < b_j <= min(N, M_j)
```

with `p(b_i) = p(b_0) + i * d` for every `i <= j`.

Proof of the equivalence, including the edge cases named in the task.

Assume a Lean counterexample `t, d` (`d` is Lean’s `m`). The conjunct `i * d <= t` for every `i <= j` makes `t - i * d` exact, including `i = j` (so `j * d <= t`) and `i = 0` (so `t` itself is in `Q_k`). Set `x_i = t - (j - i) * d`. Then `x_i = (t - j * d) + i * d`, the sequence is an arithmetic progression of `j` steps with difference `d >= 1`, `x_j = t <= B_j`, and each `x_i` is in `Q_k` by the disjunction at step `j - i`. In particular `x_0 = t - j * d` may be `0`, which is a genuine point of `Q_k`, not a truncated subtraction. Strict increase of `p` supplies a unique index `b_i <= min(N, M_j)`.

Conversely, given such indices, set `t = p(b_j)` and let Lean’s `m` be `d`. Then `t <= p(min(N, M_j)) = U_j <= B_j`. For `i <= j`, the point `p(b_{j - i})` equals `t - i * d`, so `i * d <= t` and the disjunction holds (Lemma 1c). This includes `t - j * d = 0` and `t = S_k + 1`.

Thus it is enough to derive a contradiction from any indexed progression as above. That is Theorem 8.

## 2. Local arithmetic

**PROVED — Lemma 3 (triangular sum).** `2 * T(n + 1) = n(n + 1)` for every `n`, i.e. `2 * sum_{t=1}^{n} t = n(n + 1)`. Induction: both sides are `0` at `n = 0`. The step adds `2(n + 1)` and replaces `n(n + 1)` by `(n + 1)(n + 2) = n(n + 1) + 2(n + 1)`.

**PROVED — Lemma 4 (two steps).** Let `0 <= b < c < e <= N` with `p(c) = p(b) + d` and `p(e) = p(c) + d`, and set `n = c - b`, `m = e - c` (both exact, both at least `1`). Then `n <= m`. If `n = m`, there is a row `1 <= r < k` with

```
T(r) <= b,    e <= T(r + 1),    2n <= r,    d = n * G_r.
```

Proof. Write `g(z) = G_{rho(z)}` for the gap entering index `z` (`1 <= z <= N`). Gaps are nonincreasing, so every gap from `b + 1` through `c` is at least `g(c)`, and every gap from `c + 1` through `e` is at most `g(c + 1) <= g(c)`. The two windows both sum to `d`, so

```
n * g(c) <= d <= m * g(c + 1) <= m * g(c).
```

`g(c) >= 1` cancels and gives `n <= m`.

If `n = m`, every inequality is an equality. A single gap in the first window strictly above `g(c)` would make the left sum strict, and a single gap in the second window strictly below `g(c + 1)` would make the right sum strict. Thus all `2n` gaps equal `g(c)`. Distinct rows have distinct gap sizes (`G_r = K - r`), so the `2n` consecutive gaps lie in one row `r`. They cannot lie in row `k`: through index `N` that row has only one gap, while `2n >= 2`. Hence `r < k`, the row has exactly `r` gaps, and `2n <= r`. The window occupies gaps `b + 1` through `e = b + 2n`, so `T(r) < b + 1` and `e <= T(r + 1)`, i.e. `T(r) <= b` and `e <= T(r + 1)`. Each of those gaps equals `G_r`, so `d = n * G_r`.

**PROVED — Lemma 5 (nondecreasing counts, first repetition).** In an indexed progression as in Lemma 2, set `c_i = b_{i + 1} - b_i` for `0 <= i < j`. Then `c_0 <= c_1 <= ... <= c_{j - 1}`, each `c_i >= 1`, and there exist `a, n, r` with

```
a + 2 <= j,    a + 1 <= n,    2n <= r < k,    r <= j,
T(r) <= b_a < b_{a + 2} <= T(r + 1),    d = n * G_r.
```

Proof. Apply Lemma 4 to each consecutive triple `b_i, b_{i + 1}, b_{i + 2}` to get `c_i <= c_{i + 1}`.

If every inequality is strict, then `c_i >= i + 1` by induction (`c_0 >= 1` and `c_{i + 1} >= c_i + 1`). Hence

```
b_j = b_0 + sum_{i < j} c_i >= sum_{t=1}^{j} t = T(j + 1) > T(j + 1) - 1 = M_j >= b_j,
```

a contradiction. So some adjacent counts are equal. Let `a` be least with `c_a = c_{a + 1}`, and set `n = c_a`. Then `a + 1 <= j - 1`, i.e. `a + 2 <= j`. For `i < a` the counts are strictly increasing, so the same induction yields `c_i >= i + 1` and therefore `n = c_a >= a + 1`. Lemma 4 at `b_a, b_{a + 1}, b_{a + 2}` supplies `r` and `d = n * G_r`. Finally `T(r) <= b_a <= M_j < T(j + 1)`, so `r <= j`.

**PROVED — Lemma 6 (a trapped row).** Suppose `1 <= n`, `2n <= r < k`, `G = G_r`, and `G >= n + 2`. If `x` is in `Q_k` and in the closed interval `[S_r, S_{r + 1}]`, and `y` is in `Q_k` with `|y - x| = d` where `d = n * G`, then `y` is in `[S_r, S_{r + 1}]` as well.

Consequently every arithmetic progression in `Q_k` of difference `d` that meets the closed row stays in the closed row.

Proof. The hypotheses force `r >= 2n >= 2` and `G >= 3`. Then `k - r = G - 1 >= 2`, so `r + 1 < k`: both neighbouring rows are full (length `r - 1` and `r + 1` respectively), and the final truncated gap is not involved.

The preceding row has position-length `(r - 1)(G + 1)`. Since `r - 1 >= 2n - 1 >= n`,

```
(r - 1)(G + 1) >= n(G + 1) = nG + n > nG = d.
```

The following row has position-length `(r + 1)(G - 1)`. Since `r + 1 > r >= 2n` and `2(G - 1) >= G` (because `G >= 2`),

```
(r + 1)(G - 1) > 2n(G - 1) >= nG = d.
```

Write `x = S_r + u * G` with `0 <= u <= r` (Lemma 1b).

*Backward.* Suppose `y = x - d < S_r`. Then `u < n` and `S_r - y = bG` with `b = n - u` in `{1, ..., n}`. The length bound gives `y > S_r - d >= S_r - nG > S_{r - 1}`, so `S_{r - 1} < y < S_r`. Row `r - 1` contributes no point of `Q_k` strictly between its endpoints when `r = 2` (row `1` is only `0` and `S_2`). For `r >= 3` the points of `Q_k` in that open interval are interior points of row `r - 1`, spaced by `G + 1`, so `G + 1` would divide `bG`. Both alternatives fail: the interval is empty of points of `Q_k`, or the following remainder is nonzero. Indeed `b <= n <= G - 2`, so

```
bG = (b - 1)(G + 1) + (G + 1 - b),    0 < G + 1 - b < G + 1
```

(`G + 1 - b >= 3` and `G + 1 - b <= G`). The remainder is nonzero, so `G + 1` does not divide `bG`. Contradiction.

*Forward.* Suppose `y = x + d > S_{r + 1}`. Then `b = u + n - r` is in `{1, ..., n}` and `y - S_{r + 1} = bG`. The length bound gives `y < S_{r + 1} + d <= S_{r + 1} + nG < S_{r + 2}`, so `y` is strictly inside row `r + 1`, spaced by `G - 1`. Hence `G - 1` divides `bG`. But

```
bG = b(G - 1) + b,    0 < b <= n <= G - 2 < G - 1,
```

so the remainder `b` is nonzero. Contradiction.

Therefore no point of `Q_k` at distance `d` leaves the closed row. Iterating along an arithmetic progression of difference `d` keeps every term in the closed row.

**PROVED — Lemma 7 (suffix budget).** Suppose `1 <= n`, `2n <= r < k`, `r <= j <= k`, `G = G_r <= n + 1`, and `d = n * G`. Then

```
U_j < S_r + (j + 1 - n) * d.
```

The subtraction `j + 1 - n` is exact: `n <= r / 2 <= r <= j`, so `j + 1 - n >= 1`.

Proof. Set `h = j - r`, so `j = r + h` and `0 <= h <= k - r = G - 1`. Thus `G_j = G - h` exactly, and `G_j >= 1`. Write `A = (j + 1 - n) * d = (j + 1 - n) * n * G`. It is enough to show `U_j < S_r + A`.

*Case `h = 0`.* Then `j = r` and `U_j <= B_j = S_r + (r - 1)G`. Expand

```
(r + 1 - n) * n = r + (n - 1)(r - n).
```

Both factors `n - 1` and `r - n` are nonnegative (`r >= 2n`), so `A >= rG > (r - 1)G`. Hence `B_j < S_r + A` and `U_j < S_r + A`.

*Case `h = 1` and `n = 1`.* Then `G <= n + 1 = 2`. Also `h = 1` forces `G_j = G - 1 >= 1`, so `G >= 2`. Thus `G = 2`, `r = k - 1`, and `j = r + 1 = k`. The actual endpoint matters here, not the looser bound `B_k`:

```
U_k = S_k + 1 = S_r + (k - 1) * G + 1 = S_r + 2(k - 1) + 1 = S_r + 2k - 1,
A = (k + 1 - 1) * 1 * 2 = 2k.
```

So `S_r + A = S_r + 2k > U_k`. The looser number `B_k = S_k + (k - 1)` equals `S_r + A` at `k = 3` and exceeds it for `k >= 4`, so it is not a strict upper bound for every `k`. The comparison with the actual endpoint `U_k` is strict for every `k >= 2`.

*Case `h = 1` and `n >= 2`.* Then `j = r + 1`, `G_j = G - 1`, and

```
B_j = S_{r + 1} + r * (G - 1) = S_r + rG + r(G - 1) = S_r + 2rG - r < S_r + 2rG.
```

Expand `(r + 2 - n) * n = 2r + (n - 2)(r - n)`. Both `n - 2` and `r - n` are nonnegative, so `A >= 2rG`. Thus `B_j < S_r + A`. Since `U_j <= B_j`, the claim follows. This includes `j = k` (then necessarily `G = 2` and `r = k - 1`).

*Case `h >= 2`.* Then `2 <= h <= G - 1`, so `h <= n` (because `h <= G - 1 <= n`) and therefore `n >= 2`. Define the algebraic sums, using the extended recurrence only as arithmetic,

```
W = sum_{q=0}^{h} (r + q)(G - q),    D = sum_{q=0}^{h} (G - q).
```

The row recurrence gives `S_{j + 1} = S_r + W` and `B_j + G_j = S_{j + 1}`, with `G_j >= 1` exact. (If `j = k` this uses the algebraic value `S_{k + 1} = S_k + k`, not an extra point of `Q_k`.)

The `q = 0` term of `W` is `rG = jG - hG`. For `1 <= q <= h` one has `r + q <= j` and `G - q >= 1`, so `(r + q)(G - q) <= j(G - q)`. Adding `hG` therefore yields `W + hG <= j * D`.

Since `h <= G - 1` and the summands `G - q` are positive,

```
D <= sum_{q=0}^{G - 1} (G - q) = sum_{t=1}^{G} t.
```

Lemma 3 gives `2 * sum_{t=1}^{G} t = G(G + 1)`, so `2 * j * D <= j * G * (G + 1)`. The case hypothesis `G <= n + 1` gives `G + 1 <= n + 2`, hence `j * G * (G + 1) <= j * G * (n + 2)`.

The polynomial identity

```
2 * ((j + 1 - n) * n + h) = j(n + 2) + (r - 2n)(n - 2) + n(h - 2)
```

holds for `j = r + h`. Both sides expand to `2rn + 2hn + 2n - 2n^2 + 2h` (direct expansion; no division). Multiply by `G`:

```
2(A + hG) = [j(n + 2) + (r - 2n)(n - 2) + n(h - 2)] * G.
```

Here `r - 2n >= 0`, `n - 2 >= 0`, and `h - 2 >= 0`, so the last two products are nonnegative and `2(A + hG) >= j(n + 2) * G`. Chaining,

```
2(W + hG) <= 2jD <= jG(G + 1) <= jG(n + 2) <= 2(A + hG).
```

Cancel the positive factor `2` to get `W <= A`. Then `B_j = S_r + W - G_j <= S_r + A - G_j < S_r + A`. Again `U_j <= B_j`, so `U_j < S_r + A`.

The three cases `h = 0`, `h = 1`, and `h >= 2` exhaust the natural numbers `h`. The split `n = 1` inside `h = 1` is likewise exhaustive. No parameter is left to a machine check.

## 3. Assembly

**PROVED — Theorem 8 (H3).** The following statement is exactly `OMA.R_oeis_a366724_R1.H3`:

```
∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
  t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) + (j - 1) * (k + 1 - j) →
  ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
    (∃ j' r : ℕ, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
      t - i * m = (∑ s ∈ Finset.range j', s * (k + 1 - s)) + (r + 1) * (k + 1 - j')) ∨
    t - i * m = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1)
```

Proof. Fix `k, j, t, d` satisfying the hypotheses (`d` is Lean’s `m`), and assume the universal conjunct for a contradiction. Lemma 2 produces indices `b_0 < ... < b_j <= min(N, M_j)` with `p(b_i) = p(b_0) + i * d` and `t = p(b_j) <= U_j`. This step uses `i * d <= t` to avoid truncated subtraction, allows `t - j * d = 0`, and for `j = k` uses `U_k = S_k + 1` rather than the larger number `B_k`.

Lemma 5 supplies `a, n, r` with `n >= a + 1`, `2n <= r < k`, `r <= j`, `d = n * G_r`, and `b_a` in the closed row of `r`. Set `G = G_r` and `x_a = p(b_a) >= S_r`.

*If `G >= n + 2`.* Lemma 6 keeps every `p(b_i)` in `[S_r, S_{r + 1}]`. Indices of that interval are exactly `T(r), ..., T(r + 1)`, so `b_0 >= T(r)` and `b_j <= T(r + 1) = T(r) + r`. Each of the `j` steps advances the index by at least `1`, so `b_j >= b_0 + j` and `j <= r`. Combined with `r <= j` one gets `r = j`, hence

```
b_j >= T(r) + j = T(j) + j = T(j + 1) > M_j >= b_j,
```

a contradiction. (Row `k` is never the trapped row: Lemma 5 has `r < k`. For `j = k` the same index comparison uses `M_k`, which is at least `N`, and still `T(k + 1) > M_k`.)

*If `G <= n + 1`.* Lemma 7 applies: its numerical hypotheses are exactly `1 <= n`, `2n <= r < k`, `r <= j <= k`, and `G <= n + 1`. From `a + 1 <= n` one has `a <= n - 1`, so `j - a >= j + 1 - n` (both sides positive). Therefore

```
t = x_a + (j - a) * d >= S_r + (j + 1 - n) * d > U_j >= t,
```

a contradiction. The strict step is Lemma 7. For `j = k` it is the comparison with `U_k = S_k + 1`, including the subcase `h = 1, n = 1` where `B_k` itself is too large to quote.

The two alternatives exhaust `G` against `n + 2`. No signed subtraction and no truncated `Nat.sub` is used: every difference above was shown nonnegative before it was formed.

**PROVED — Corollary 9 (refined invariant).** Let an arithmetic progression in `Q_k` have `L` steps and end at the point `(R, s)`, meaning index `T(R) + s` with `1 <= s <= R` if `R < k`, and `s = 1` if `R = k`. Then `L <= max(R - 1, s)`. An progression ending at `0` has `L = 0`.

Proof. The endpoint `0` admits no positive step. If `1 <= s <= R - 1`, the position is at most `B_R`. An `R`-step progression ending there would contradict Theorem 8 at `j = R` (here `2 <= R` because `s >= 1` and `s <= R - 1`). Thus `L <= R - 1 = max(R - 1, s)`. If `s = R`, then `R < k` (row `k` has only offset `1`), so `j = R + 1` satisfies `2 <= j <= k`, and the position `S_{R + 1}` is at most `B_{R + 1}`. An `(R + 1)`-step progression ending there would contradict Theorem 8 at `j = R + 1`. Thus `L <= R = max(R - 1, s)`. If `R = k` and `s = 1`, Theorem 8 at `j = k` forbids `k` steps ending at a point `<= B_k`, and `S_k + 1 <= B_k`, so `L <= k - 1 = max(k - 1, 1)`.

The invariant implies H3 as well: a `j`-step progression in the prefix of Lemma 1d ends at a point `(R, s)` with either `R <= j - 1`, or `R = j` and `s <= j - 1`, or `(R, s) = (k, 1)` when `j = k`. In every subcase Corollary 9 gives `L <= j - 1`. The two statements are therefore equivalent, but the proof above establishes H3 first and does not depend on the corollary.

## 4. Lean plan

No `native_decide`, no `interval_cases` on `k`, and no executable search. Case splits are on the shape of a natural parameter (`h = 0`, `h = 1` with `n = 1`, or `h >= 2`), each closed by `ring`/`omega` after the subtractions have been cancelled. Suggested private statements:

1. **`T`, `G`, `S`, `row`.** `T r = ∑ i ∈ range r, i`, with `T (r + 1) = T r + r` and `2 * T (r + 1) = r * (r + 1)` by induction. `row b` is the least `r` with `b < T (r + 1)` for `b < T k + 1`; prove `T r <= b ∧ b < T (r + 1)`. Define `g k b = k + 1 - row b` only after `row b <= k`, so the subtraction is exact. Prove `Antitone` of `g` on `0 ..< T k + 1` and `0 < g k b` there.
2. **`p` and `Q`.** `p k m = ∑ b ∈ range m, g k b`. Prove `p k (T r + u) = S k r + u * G k r` for `u <= length`. Define `Q k y` as the Lean disjunction and prove `Q k y ↔ ∃ m ≤ T k + 1, p k m = y`. Uniqueness is `StrictMono` of `p` on that interval.
3. **`prefix_equiv`.** From the H3 conjunct `∀ i ≤ j, i * d ≤ t ∧ Q k (t - i * d)`, build `b : ℕ → ℕ` by the unique index. Package `b j ≤ min (T k + 1) (T j + j - 1)` and `p (b i) = p (b 0) + i * d`. The reverse direction sets `t = p (b j)` and uses `Nat.sub_add_cancel`. Treat `j = k` by proving `T k + 1 ≤ T k + k - 1` and `U = S k k + 1`.
4. **`two_steps`.** Window sums via `sum_Ico`. `sum_le_sum` against the constant `g c` and `g (c + 1)`, then `Nat.le_of_mul_le_mul_right`. Equality rigidity: `sum_eq_sum_iff_of_le` forces every gap equal, then `row` is constant on that `Ico` because gap sizes determine the row.
5. **`first_repeat`.** `c i = b (i + 1) - b i` after strict increase. Induct to get `i + 1 ≤ c i` on a strict initial segment. If no equality, `T (j + 1) ≤ b j`. Otherwise `Nat.find` the least equality and apply `two_steps`.
6. **`trap`.** Hypotheses `2 * n ≤ r`, `n + 2 ≤ G k r`, `r + 1 < k`. Escape distances are `b * G` with `1 ≤ b ≤ n`. Express non-divisibility as a remainder strictly between `0` and the modulus (`G + 1` backward, `G - 1` forward), using `omega` on `b ≤ G - 2`. Close the progression by induction on the number of steps away from the anchor index.
7. **`suffix_budget`.** Split on `h = j - r`. The `h = 0` and `h = 1, n ≥ 2` cases are `nlinarith` after `zify` of already-cancelled subtractions, or a direct `ring` identity with slack variables `r - 2 * n` and `n - 2`. The `h = 1, n = 1` case rewrites `j = k`, `G = 2`, and compares `S k k + 1` with `S k r + 2 * k`. The `h ≥ 2` case introduces `W` and `D` as `Finset.sum`, proves `W + h * G ≤ j * D` by `sum_le_sum`, bounds `2 * D` by `G * (G + 1)` via Lemma 3, and discharges the polynomial identity by `ring`. Conclude with `Nat.le_of_mul_le_mul_left` on the factor `2`, then subtract the positive `G_j`.
8. **`OMA.solution`.** Unfold `H3`, apply `prefix_equiv` and `first_repeat`, then `by_cases h : n + 2 ≤ G k r`. Trapped branch: `b 0 + j ≤ b j` and `T (j + 1) ≤ b j`. Budget branch: `Nat.mul_le_mul_right d` on `j + 1 - n ≤ j - a`, then `suffix_budget`.

Helper lemmas stay in a private namespace. Comments must not contain a double-quote character if this text is later pasted into the submission file.

## 5. Numerical checks

**PROVED — diagnostic, not part of the argument.** `python research\oeis-a366724\notes\aletheia\r1\gen_grok_check.py 40` passed with `TOTAL FAILS 0`. For every `k <= 40` it checked: the row formula and the `K * m - Phi` form; every trapped-row parameter tuple (3289 rows of `(k, r, n)`, every point, both directions); every suffix-budget tuple (8995), including the polynomial identity; every 3-term configuration in `Q_k` (199339 triples, 53200 equal-count pairs) against Lemma 4; every progression of at least two steps inside every prefix (1417982) against the first-repetition conclusions; and H3 together with Corollary 9 directly (`viol h3 0`, `viol inv 0`). These runs do not fill any case of the proof.
