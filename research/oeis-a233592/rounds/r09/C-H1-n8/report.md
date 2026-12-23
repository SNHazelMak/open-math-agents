# r09 / C-H1-n8 — the distinguished branch at word length n = 8

**Summary (honest).** I did **not** close n = 8. What is achieved:
* C1 (PROVED) an exact normal form: the n = 8 distinguished word is determined by its 7-digit prefix, and
  the whole remaining condition is a single *least-residue* condition `R0 = (−N^2 mod h^2)`.
* C2 (PROVED) a complete ℓ-adic (prime-by-prime) solvability criterion for the free last digit.
* C3 (PROVED) every H2-word at n = 8 is the genuine Blazys prefix of √k; C4 (PROVED) a valid early exit.
* C5 (COMPUTED) n = 8 is impossible for every `a = m ≤ 20000` (≈ 4·10^8 non-good radicands; NB16 had
  2000), by an independent exact scan; in fact `z` is never integral on these orbits.
* C6 (COMPUTED) exhaustive Egyptian enumeration (a ≤ 8, all f; f ≥ 2 to a ≤ 22): C2 kills all but
  318 + 76 prefixes; every survivor dies only by the residue condition.
* C7 (DEAD END) no argument using only prime-by-prime information plus the crude size bound can close
  n = 8: an explicit prefix passes every ℓ-adic test and the size test.
* C8 (CONJECTURED, heuristic) `R0` behaves like a uniform residue; the obstruction looks non-structural.

Target: board step R1.H1 with n = 8, i.e. the case `n = 8` of `H2` in
`submit/oeis-a233592.R1.H1.R1.lean` (even word length, distinguished divisor `t = G/δ`).
Word: `w_0..w_7 = (a, B, d1, d2, d3, d4, d5, s)`, `a = m = b_0`, `k = a^2 + d`, `1 ≤ d ≤ 2a`.
Matrices exactly as in Lean: `(A_{i+1},B_{i+1}) = (A_i w_i + B_i, A_i w_i)`, same for `(C,D)`, i.e.
`[[A_i,B_i],[C_i,D_i]] = M(w_0)···M(w_{i-1})`, `M(w) = [[w,w],[1,0]]`, `det M(w) = -w`.
Prefix: `M' = M(w_0)···M(w_6) = [[A',B'],[C',D']]`, `π' = w_0···w_6`.
We may and do assume `a ≥ 2`: for `a = 1`, `d ∈ {1,2}` divides `2 = 2a^2`, so the H2 conclusion holds.

## C1 — PROVED. Exact normal form of every length-8 distinguished word

(The proof works verbatim for every even length L ≥ 4 with the obvious change of indices; it sharpens
r05/A-defect-even C2 and r06/test1 C5, which give the same identities as necessary conditions with a
window for R; here R is shown to be *unique*: the least positive residue.)

**Statement.** Assume the H2 hypotheses at n = 8 (positive nondecreasing digits, `δ | G`, `E+δ | H t`,
`w_7 ≤ t < q`, the radicand equation, `0 < d ≤ 2a`), and `a ≥ 2`. Then

1. `z := π'/C'` is an integer with `0 < z < a`.
2. Let `g := gcd(A',C')`, `N := A'/g`, `h := C'/g`. Then `h | D'`; with `e := D'/h ≥ 1`,
   `M' = [[gN, Ne+z],[gh, eh]]`.
3. With `σ := g s + e` (s = w_7): `t = 2gNs/z`, `q = 2Nσ/z`, and the radicand equation is equivalent to
   `k h^2 σ = N(Nσ + 2z)`.
4. `R := k h^2 − N^2` satisfies `R σ = 2 z N`, `h ≥ 2`, and `R` is the **least positive residue of
   `−N^2` modulo `h^2`**; in particular `k = ⌈N^2/h^2⌉` is determined by the 7-digit prefix alone.

Conversely, let a nondecreasing positive 7-prefix with `a ≥ 2` and integral `z` be given, let `R0` be the
least positive residue of `−N^2 mod h^2`, and suppose `R0 | 2zN`, `σ := 2zN/R0 ≡ e (mod g)`,
`s := (σ−e)/g ≥ w_6`, `z | 2gNs`, `R0 | 4N^2` and `k := (N^2+R0)/h^2 ≤ a^2+2a`. Then every H2
hypothesis at n = 8 except `¬Squarefree(...)` holds with `d := k − a^2`.

So **n = 8 is exactly the statement that no 7-prefix satisfies**
`(*)  z ∈ Z,  R0 | 2zN,  σ = 2zN/R0 ≡ e (mod g),  σ ≥ g·d5 + e,  z | 2N(σ−e),  R0 | 4N^2`
(with `k ≤ a^2+2a`, non-good).

**Proof.** (1) `det M_8 = Π(−w_i) = π' s =: δ > 0` (eight factors), so `|AD−BC| = δ`. The Lean lemma
`even_norm` (hypotheses `A ≠ 0`, `det = δ`, `δ t = 2BD`, radicand equation) gives
`D^2 (A^2 − k C^2) = δ^2`, where `A = A_8` etc. Since `D = D_8 = s C'` and `δ = s π'`,
`A^2 − kC^2 = (π'/C')^2 = z^2`. The left side is an integer, so the rational `z` has integral square,
hence `z ∈ Z`, `z > 0`. For `z < a`: `C_1 = 1, D_1 = 0, C_{i+1} = C_i w_i + D_i`, `D_{i+1} = C_i w_i > 0`
for `i ≥ 1`, so `C_2 = w_1` and `C_{i+1} > C_i w_i` for `i ≥ 2`; thus `C' = C_7 > w_1···w_6` and
`z = a (w_1···w_6)/C' < a`.

(2) `det M' = Π_{i<7}(−w_i) = −π'`, i.e. `B'C' − A'D' = π' = z C'`. Hence `A'D' = C'(B'−z)`, so
`gN D' = gh (B'−z)`, `N D' = h(B'−z)`; `gcd(N,h) = 1` gives `h | D'` and `B' = N e + z`. `e ≥ 1` since
`D' = C_6 w_6 > 0`.

(3) `M_8 = M' M(s) = [[A's+B', A's],[C's+D', C's]] = [[Nσ+z, gNs],[hσ, ghs]]`, `δ = s z g h`.
`G = 2B_8D_8 = 2 g^2 N h s^2`, so `t = G/δ = 2gNs/z` (the hypothesis says this is an integer).
`E = A_8D_8+B_8C_8 = ghs(2Nσ+z)`, `E+δ = 2ghs(Nσ+z)`, `H = 2A_8C_8 = 2(Nσ+z)hσ`, so
`q = Ht/(E+δ) = σt/(gs) = 2Nσ/z` (exact by hypothesis). In the radicand equation
`C_8 t + 2D_8 = (2ghs/z)(Nσ+z)` and `A_8 t + 2B_8 = (2gNs/z)(Nσ+2z)`; cancelling the positive factor
`2gs(Nσ+z)/z` turns `k C_8(C_8t+2D_8) = A_8(A_8t+2B_8)` into `k h^2 σ = N(Nσ+2z)`.

(4) From (3), `(k h^2 − N^2) σ = 2zN`, so `R > 0` and `R ≡ −N^2 (mod h^2)`. With `μ = N/h`,
`R/h^2 = k − μ^2 = 2zμ/(hσ) = 2zμ/C_8`. As `μ^2 < k ≤ a^2+2a`, `μ < a+1`; and
`C_8 > C' > w_1···w_6 ≥ a^6`. Hence `0 < R/h^2 < 2(a−1)(a+1)/a^6 < 1` (a ≥ 2). Therefore `R` is the
least positive residue of `−N^2` modulo `h^2`, `h ≥ 2` (else `0 < R < 1`), and `k = ⌈μ^2⌉`.

Converse: define `σ, s` as stated and `M_8` by (3). Then `t = 2gNs/z ∈ Z` gives `δ | G`;
`Ht/(E+δ) = 2Nσ/z = 4N^2/R0 ∈ Z` gives `E+δ | Ht`; `k h^2σ = N(Nσ+2z)` is `R0σ = 2zN`, i.e. the radicand
equation; `t ≥ s` because `2gN = 2A' > a > z`; `t < q` iff `gs < σ` iff `e > 0`; `w_6 ≤ s`. Finally `k > a^2`: `A' > a C'` because `A' = a·P(w_1,…,w_6)` and
`C' = w_1·P(w_2,…,w_6)` with the path continuant `P(w_1,…) = w_1 P(w_2,…) + w_2 P(w_3,…)`, so
`μ = A'/C' > a` and `k > μ^2 > a^2`. ∎

Checks: `verify.py` re-derives `t, q, k` from the raw Lean formulas (as exact rationals, `z` rational) and
compares with the normal form on 3000 random words — all identities hold.

**Remarks (PROVED, immediate from C1).** Let `P_i = P(d1..d_i)` (path continuants, `P_5 = P`), so that
`C' = B P_5`, `D' = B d5 P_4`, `A' = a P(B,d1..d5)` (identities checked in `verify.py`).
* (R1) `e/g = D'/C' = d5P_4/(d5P_4 + d4P_3) ∈ (1/2, 1)`; since `e` is an integer, `g ≥ 3`.
* (R2) `h | gcd(C', D') = B·Γ`, `Γ := gcd(P_5, d5 P_4)`; hence `g = C'/h ≥ P_5/Γ`.
* (R3) (size) `R0 ≥ 1` and `σ ≥ g d5 + e` give `g(g d5 + e) ≤ 2zA' < 2z(a+1)C'`, so
  `g^2 d5 < 2z(a+1) B P_5` and, with (R2), `Γ^2 > P_5 d5 / (2z(a+1)B) = a·d1···d5·d5/(2z^2(a+1)B)`:
  the bottom-row content of the inner matrix must be large, although the content of `M'` divides `z`.
  (By the vertex test `d5 | z P_3` this is usually satisfied, so (R3) is not an obstruction by itself.)

## C2 — PROVED. Complete ℓ-adic solvability criterion for the last digit

Fix the prefix data `(N, h, g, e, z)` (coprime `N, h`; all ≥ 1) and a prime ℓ. For `s ∈ Z_ℓ` put
`σ = gs+e`, `t = 2gNs/z`, `q = 2Nσ/z`, `K = N(Nσ+2z)/(σ h^2)`. Write `v = v_ℓ`, `w2 = v(2)`,
`y = v(2z)`, `lo = v(z) − w2 − v(N)`, `hi = v(N) + y`, `m1 = max(v(g), lo, 0)`.
**There is `s ∈ Z_ℓ` with `σ ≠ 0` and `t, q, K` all ℓ-integral iff**
* (ℓ | h): `N e + 2z ≡ 0 (mod ℓ^{min(y + 2v(h), m1)})`;
* (ℓ ∤ h): either `v(e) < m1` and `lo ≤ v(e) ≤ hi`, or `v(e) ≥ m1` and `m1 ≤ hi`.

Note `N e + 2z = B' + z`. Since every actual `s` is an ℓ-adic integer, **failure at one prime excludes the
prefix**. Two clean consequences:
* (C2a) for a prime `ℓ ∤ 2z` dividing `gcd(g,h)`: `ℓ^{min(v(g), 2v(h))} | B' + z`;
* (C2b) for a prime `ℓ ∤ 2zh`: `min(v(g), v(e)) ≤ v(N)` (the ℓ-part of `gcd(g,e)` divides `N`).

**Proof.** `s ∈ Z_ℓ` and `t ∈ Z_ℓ` ⟺ `v(σ−e) ≥ v(g)` and `v(σ−e) = v(g)+v(s) ≥ v(z)−w2−v(N)`
⟺ `σ ≡ e (mod ℓ^{m1})`. `q ∈ Z_ℓ` ⟺ `v(σ) ≥ lo`. Put `x = v(σ)`.
*Case ℓ | h* (so ℓ ∤ N, `lo = v(z)−w2`): `K ∈ Z_ℓ` ⟺ `v(Nσ+2z) ≥ x + 2v(h)`. If `x ≠ y` the left side is
`min(x,y) < x + 2v(h)`; so `x = y` and `σ ≡ −2z/N (mod ℓ^{y+2v(h)})`; conversely this congruence forces
`x = y` and `K ∈ Z_ℓ`, and then `q` holds since `y ≥ lo`. The two congruences on σ are compatible iff
`e ≡ −2z/N` modulo the smaller modulus, i.e. the stated condition (multiply by the unit N); the common
class contains nonzero σ.
*Case ℓ ∤ h*: `K ∈ Z_ℓ` ⟺ `v(N) + v(Nσ+2z) ≥ x`. If `v(N)+x < y` the valuation is `v(N)+x` and this holds;
if `v(N)+x > y` it is `y` and we need `x ≤ v(N)+y`; if equal it holds. So `K` ⟺ `x ≤ hi`. Thus we need σ in
`e + ℓ^{m1}Z_ℓ`, `σ ≠ 0`, with `lo ≤ v(σ) ≤ hi`. If `v(e) < m1` every such σ has `v(σ) = v(e)`. If
`v(e) ≥ m1` the coset is `ℓ^{m1} Z_ℓ`, whose nonzero elements realise every valuation `≥ m1`, and
`lo ≤ hi` always. ∎ (C2a: `y = 0`, `m1 = v(g)`. C2b: `lo = −v(N) ≤ 0`, `hi = v(N)`, `m1 = v(g)`.)

Check: `verify.py` compares the criterion with brute force over `s mod ℓ^N` on 636 random instances
(ℓ ∈ {2,3,5,7}): 0 mismatches.

## C3 — PROVED. An n = 8 H2-word is the genuine Blazys prefix of √k

(This is the hypothesis check of NB19 / r06-test1 C5, redone in the C1 normal form; it is what makes the
forward scan C5 exhaustive.) Under the H2 hypotheses at n = 8, put `α = (q + S)/2`, `S = √(q(q+4))`,
`x_8 = tα/q`, `x_7 = s(1 + 1/x_8)`, and `x_i = w_i(1 + 1/x_{i+1})` for `i = 6, …, 0`. Then `x_0 = √k`,
`⌊x_i⌋ = w_i` (`i ≤ 7`), `⌊x_8⌋ = t`, and `x_{i+1} = w_i/(x_i − w_i)`; so `w_0, …, w_7, t, q, q, …` is
the Blazys expansion of √k.

*Proof.* `α^2 = qα + q`, so `α/q = 1 + 1/α` and `x_8 = t + t/α ∈ (t, t+1)` as `t < q < α`. If
`x_{i+1} > w_i` then `x_i = w_i + w_i/x_{i+1} ∈ (w_i, w_i + 1)`; since `s ≤ t < x_8` and the digits are
nondecreasing, induction gives all floors. `x_i ↦ x_{i+1}` is the Blazys map by construction. Finally
`x_0 = M_8(x_8)` (Möbius action of `M_8 = [[Nσ+z, gNs],[hσ, ghs]]`). Write
`M_8(x) = N/h + zx/(h(σx + gs))`. With `t/q = gs/σ`, `σx_8 + gs = gs(α+1)` and `zx_8 = zgsα/σ`, so,
using `α^2 = q(α+1)` and `zq/σ = 2N`, `x_0 = N/h + zq/(hσα) = (N/h)(1 + 2/α) = (N/h)(α+2)/α = NS/(hq)`
(`(α+2)/α = S/q` by rationalising). Hence `x_0^2 = N^2(q+4)/(h^2 q) = N(Nσ+2z)/(σh^2) = k` and `x_0 > 0`. ∎

## C4 — PROVED. A valid early exit for forward scans at n = 8

Let `d1..d5 = b_2..b_6` be the inner digits of a real orbit, `R_0 = 1`, `R_i = P(d1..d_i)/(d1···d_i)`
(path continuants). Then `R_j = R_{j−1} + R_{j−2}/d_j` (`R_{−1} := 1`), so `R_{j−2} ≤ R_{j−1}` and
`R_j ≤ R_{j−1}(1 + 1/d_j)`. If `b` is the last digit computed (`b = b_{i+1}`, `i` inner digits known) and
`(a−1) R_i (b+1)^{5−i} < a b^{5−i}`, then (digits nondecreasing) `R_5 < a/(a−1)`, so
`z = a/R_5 ∈ (a−1, a)` (C1.1 and `R_5 > 1`) is not an integer, and C1.1 excludes the word. ∎

## C5 — COMPUTED. n = 8 is impossible for all a ≤ 20000

`scan8.py` (independent of r05 `forward.py`): for every `2 ≤ a ≤ 20000` and every gap `1 ≤ g ≤ 2a` with
`g ∤ 2a^2`, it computes the first 7 Blazys digits of √k exactly (state `(X + Y√k)/Z`, `Y, Z > 0`,
digit `(X + ⌊√(kY^2)⌋) div Z`; the next denominator `kY^2 − (X − bZ)^2` is positive because the conjugate
of `x_i − b_i` is negative), applies the C4 exit, and tests `z = a·p/P(d1..d5) ∈ Z`; integral cases would be
passed to the exact C1 completion test. Commands (from this folder):
`py -X utf8 run_scan.py 2 20000 12` (12 parallel chunks; outputs `scan8_*.txt`).
Result: **399,405,424** non-good radicands, 57,986,105 survive the exit to all 7 digits,
**0 with integral z**, hence 0 completions. By C1.1 and C3 this proves (computer-assisted)
**H2 at n = 8 for every m ≤ 20000**. Sanity: the count for `2 ≤ a ≤ 300` is 86,294, equal to r05's.

## C6 — COMPUTED. Exhaustive Egyptian prefixes and the power of C2

`egypt8.py` enumerates **all** inner words `a ≤ d1 ≤ … ≤ d5` with `a/z = P(d1..d5)/(d1···d5)`,
`z = a − f`, `1 ≤ f ≤ 4` (f < 5 by NB13), via the exact divisor parametrisation of the last two digits
`(r d4 − R_2)(r d5 − R_3) = R_2 R_3`, and for every `B ∈ [a, d1]` runs the exact C1 completion test.
* `py -X utf8 egypt8.py 8` : a ≤ 8, all f: 179,433 words, 433,126 prefixes, **0 completions**.
* `py -X utf8 egypt8.py 22 3 2 egypt8_f2.json` : f ≥ 2, a ≤ 22: 33,103 words, 103,369 prefixes, 0.
* `analyze.py` (C2 on the first set): 432,808 prefixes fail C2 at some prime; **318 survive every
  ℓ-adic test** (all with f = 1, strictly increasing digits); on the f ≥ 2 set, 76 survive (all f = 2).
  For f = 3 (637 prefixes, a ≤ 22) every prefix has two equal adjacent digits, hence fails the adjacent
  content test. For f = 4 (`py -X utf8 egypt8.py 110 5 4 egypt8_f4.json`, stopped after a = 96; 1104
  prefixes) exactly one prefix is strictly increasing: a = 92, `(B; d) = (93; 94,99,105,118,160)`, found
  also by `strictf.py` (strict words only); it fails the adjacent content test (`gcd(99,105) = 3 ∤ z = 88`).
* For every local survivor the least residue `R0` exceeds `2zN/(g d5 + e)`; `log R0 / log h^2` is
  0.7–1.0 (median ≈ 1.0), i.e. `R0` is of the size of a random residue. 160 of the 318 are already killed
  by `g d5 + e > 2zN` (no admissible σ at all); the other 158 satisfy that crude bound and die only
  because `R0 > 2zN/(g d5 + e)`.
* The adjacent-pair failures are exactly the known content tests; the non-adjacent pairs that always fail
  in the data, `(a, d4)`, `(a, d5)`, `(d1, d5)` (indices (0,5), (0,6), (2,6)), are again content
  consequences: mod ℓ, `M(b) ≡ [[0,0],[1,0]]` for ℓ | b, so `M'` is ℓ-congruent to a rank-one matrix whose
  entries all vanish once `ℓ | C'` (forced by `z C' = π'`, ℓ^2 | π', ℓ ∤ z), and the content of `M'`
  divides `z` (r08-test1 C2).

## C7 — DEAD END. Prime-by-prime information plus the crude size bound cannot close n = 8

Prefix `(a, B, d1..d5) = (7, 11, 12, 17, 52, 466, 949)`: strictly increasing, `z = 6` (f = 1),
`g = 1904 = 2^4·7·17`, `N = 239990236`, `h = 31619731 = 11·13^2·73·233`, `e = 1902`. For **every** prime
ℓ there is `s ∈ Z_ℓ` making `t, q, k` ℓ-integral (C2 checked at ℓ | 2zhg; trivial at the other primes,
where `m1 = 0`), and the crude bound holds with room: `2zN/(g d5 + e) = 1592.15…`. It is excluded only
because `R0 = 393515158381242 ≫ 1592`. Similarly `(4,5,6,15,24,37,71)` (`h = 37·71`) passes all ℓ-adic
tests and is excluded only by size (`2zN/(g d5+e) = 0.0713 < 1`).
Precise consequence: **no argument whose only inputs are (i) the 7-prefix with integral z, (ii) for each
prime ℓ separately the existence of an ℓ-adic last digit `s` with `t, q, k` ℓ-integral, and (iii) the
inequality `g d5 + e ≤ 2zN`, can exclude the first prefix.** In particular every test that is a consequence
of (ii) — e.g. the adjacent-content test and the vertex tests of r08-test1 C3, which follow from the
ℓ-integrality of `k` through `A_8^2 − kC_8^2 = z^2` (both are also checked directly in `deadend.py`) — cannot
close n = 8, in any combination; this extends the r05 C9 dead end (which concerned the C6 cuts only). The
first prefix also satisfies the archimedean inequality (4) of r08-test1 C12 (right side 6.94 > 1,
`deadend.py`); I have not checked r08-test1 C6/C13 on it. A proof must control the **actual least residue** of `−N^2 mod h^2`
(equivalently: show that `⌈μ^2⌉ − μ^2 ≤ 2zμ/(C'(d5 + e/g))` fails for the Blazys-rational `μ = N/h`).
(Exact data: `py -X utf8 analyze.py`, `py -X utf8 deadend.py`.)

## C8 — CONJECTURED (heuristic). The n = 8 obstruction is not visible as structure

Treating `R0` as uniform in `[1, h^2)`, the expected number of completions among the 433,126 prefixes with
a ≤ 8 is `Σ min(1, 2zN/((g d5+e) h^2)) ≈ 6.1·10^{-4}`; the observed `R0` sizes (C6) are consistent with this
model, and
the forward scan C5 finds not even an integral `z` on 4·10^8 orbits. I see no structural lower bound for
`R0`; the most plausible complete routes are (i) a new global identity for `N^2 mod h^2` in terms of the
digits, or (ii) an a-priori bound on `a` (none is known at L = 8: r08-test1 C7/C8 bounds need `n ≥ 9`).

## Files
`egypt8.py`, `local.py` (C2 criterion + brute force), `analyze.py`, `excess.py`, `failkinds.py`,
`strictf.py`, `scan8.py`, `run_scan.py`, `verify.py` (C1 identities, C2 vs brute force, continuant
identities), `deadend.py` (C7 data); outputs `scan8_*.txt`, `local_surv.json`, `local_surv_f2.json`,
`egypt8_f4.json`, `strict_f4.json`. The large enumeration outputs `egypt8_out.json` (51 MB) and
`egypt8_f2.json` (12 MB) were deleted; regenerate with `py -X utf8 egypt8.py 8` (≈12 min) and
`py -X utf8 egypt8.py 22 3 2 egypt8_f2.json` before running `analyze.py`, `excess.py`, `failkinds.py`.
