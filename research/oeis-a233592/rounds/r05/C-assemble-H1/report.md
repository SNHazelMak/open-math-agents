# C-assemble-H1 — assembly audit of `OMA.R_oeis_a233592_R1.H1`

Status: FINAL for this round. Folder: `rounds/r05/C-assemble-H1/`.

Target: Lean `def H1` in `upstream/oeis-a233592.R1.lean`. H1 is not proved. This is the case map, with every reduction checked in exact arithmetic, plus a complete exclusion of the smallest open length for every tail integer `j ≤ 100`.

Scripts, all run from this folder as `py -X utf8 <script>`:

- `verify_L5.py` — sympy identities for the length-5 continuants. Every printed check is `True`.
- `enum_j.py` — complete fibre enumeration. The recorded run is `J = 100`: 11244 defect-1 prefixes, 35 defect-2 prefixes, 0 radicand hits.
- `small_j.py` — the lists and denominators used in the written `j ≤ 3` proof.
- `search_L5.py`, `compare_A.py`, `cofactor.py`, `margin.py`, `gap.py`, `family_f2.py`, `positivity.py`, `ratio_Q.py` — diagnostics, not proofs.

## C1 — PROVED. What H1 says, and why the conclusion is the empty case

Indexing, read off the application in `theorem main` (the `spec` branch of the same file):

- `N` is the least index at which `(b k)` is periodic, hence constant.
- `four_to_two` already gives the claim if `N ≤ 4`.
- The remaining argument sets `n` so that `N = n+1`, builds the continuant matrix on the `n` digits `b_0,…,b_{n-1}`, and sets `t = b_n`, `q = b_{n+1}`.
- The distinguished branch is `δ·t = G`. For `n = 4` that branch is killed by `SykoraFour.regular_four_impossible`. H1 is the same branch for `n ≥ 5`, i.e. least tail index at least 6.

This `n` is the `L` of NB6, NB10 and NB13. Mapika's word is the `n` digits before `t`. The r01 summary line that calls `L = 4` "preperiod 5" is using `N = L+1`, so that `L = 4` is Lean `n = 4`, already excluded on this branch.

Logical form. Assume the H1 hypotheses, including `0 < d ≤ 2m` and `t < q`, and suppose `d ∣ 2m²`. Upstream `explicit_two` then forces `b_i = q` for every `i ≥ 2`. For `n ≥ 5` the digit `b_n` is one of those, so `t = q`, contradicting `t < q`. Thus no tuple satisfies the hypotheses and the conclusion together. H1 is exactly the statement that its hypotheses are unsatisfiable. The nonsquarefree hypothesis is inherited from `reduced_squarefree_terminal` and is not used below, so the exclusions are stronger than H1 asks.

The floor hypothesis omitted in r01 C-ecf C2 is not omitted here. Every appeal to `b_1 ≥ m+1` is C3, and it uses `d ≤ 2m-1`, not merely `d ≤ 2m`.

## C2 — PROVED. Case map of H1

Accepted input, not re-proved:

- NB6: the distinguished divisor is the unit branch `η = 1+ω`. Odd length: `al_{n-1} ∣ j·b_1⋯b_{n-2}`. Even length: the corresponding bottom divisibility. Condition (ii) is `m_0(den ρ) ≤ b_1`.
- NB10 and its referee correction R1: closed forms; under (ii), `U_n = z (√u)^e (1+ω)` with `z` a positive integer; `R ∣ j` (odd) or `R ∣ m` (even), and `R ≤ b_1` under (ii).
- NB13 (r04 A-global C4, referee accept): on a genuine distinguished tail, `1 ≤ f < n-3` if `n` is even (so `n = 4` is impossible), and `f < (n-2)/√u` if `n` is odd, and `B_u(H) ∣ f`. The odd bound uses `b_1 ≥ m+1` from C3.
- r04 C-pvaluation C1: even length, `R² ∣ den ρ`. **C7 of that report is false.** The referee's counterexample is the ordered distinguished word `(2,2,4,6,16)` at length 6: `R ≤ b_1`, and the part of `den ρ` coprime to `2p` does not force `m_0 > b_1`. That dichotomy is not used.

| case | status |
|---|---|
| `n ≤ 3`, any branch | closed upstream (`four_to_two`) |
| `n = 4`, distinguished | closed upstream (`regular_four_impossible`); not in H1 |
| `n = 4`, other divisors | H2, not this audit |
| even `n ≥ 6`, `R > b_1` | (ii) fails, by NB10 R1. Includes every even word with `b_1 = 1`, since `R ≥ 2` |
| even `n ≥ 6`, `R ≤ b_1` | **OPEN**. The false C7 dichotomy was exactly an attempt on this case |
| odd `n = 5`, `j ≤ 100` | **closed** (C6 written for `j ≤ 3`; C7 complete enumeration for `j ≤ 100`) |
| odd `n = 5`, `j ≥ 101` | **OPEN**. Every candidate lies on one of the two fibres in C5 |
| odd `n ≥ 7` | **OPEN**, except the NB13 exclusions `u ≥ (n-2)²` and `B_u(j) ≥ n-2` |
| any `n`, good case `d ∣ 2m²` | incompatible with `t < q`, by C1 |

`B_u(H)` is the product, over odd primes `ℓ ∣ H`, of `ℓ^{v_ℓ(H)}` for those `ℓ` which divide `u` or for which `-u` is not a square modulo `ℓ`. On odd length, `H = j`.

## C3 — PROVED. Floor lemma

Under the H1 hypotheses, `b_1 ≥ m+1`.

Proof. `k = m²+d` with `0 < d ≤ 2m`. If `d = 2m`, then `d ∣ 2m²`, so `explicit_two` gives a constant tail from index 2, hence `t = q`, contradiction. Thus `d ≤ 2m-1` and `k ≤ (m+1)²-2`. Then

`(m+1 - 1/(m+1))² = (m+1)² - 2 + 1/(m+1)² > k`,

so `√k < m+1 - 1/(m+1)` and `√k - m < m/(m+1)`. The first complete quotient is `x_1 = m/(√k - m) > m+1`, so its floor is at least `m+1`. Mapika's converse, as checked in the r03 B-distinguished referee (radicand equation, ordering, and `t < q` produce the forward digits), identifies that floor with `w(1)`. ∎

This is the step r01 C-ecf C2 dropped past distance 2. It is the source of `b_1 > j√u`.

## C4 — PROVED. Length 5 splits into two equations

Notation, matching NB10. `verify_L5.py` checks each identity symbolically (`True` on every line):

- Digits before `t`: `w(0) = m`, `w(1) = b_1 ≤ b_2 ≤ b_3 ≤ b_4`, then `t`, then tail `q`.
- Auxiliary continuants: `b_0 := 1`, `(al_0, ga_0) = (1,0)`, `(al_1, ga_1) = (1,1)`, and `al_{i+1} = b_i al_i + b_{i-1} al_{i-1}`, likewise for `ga`.
- `p = b_1 b_2 b_3`, `Nu = b_2(b_1+1) + b_3(b_1+b_2)`, `al_4 = p+Nu`, `ga_4 = b_1(b_2 b_3+b_2+b_3)`, and `al_4 - ga_4 = b_2(b_3+1)`.
- `r_4 = al_4/p = 1 + 1/b_1 + 1/b_2 + (1+1/b_1)/b_3`.

On the distinguished branch with (ii) and a genuine tail, NB10 C2 and NB13 give a positive integer `z` and an integer `j ≥ 1` with `k = j² u`, `u > 1` squarefree, `U_5 = z √u (1+ω)`, and `r_4 = j/z`. The defect `f = j-z` is a positive integer and `f < 3/√u`. Hence `u ∈ {2,3,5,6,7}` and `f ∈ {1,2}`, with `f = 2` only for `u = 2` (since `3/√3 < 2` and `3/√2 < 3`).

Write `g = gcd(p, Nu)`, `p = g p_1`, `Nu = g N_1`, with `gcd(p_1, N_1) = 1`. Then `r_4 = (p_1+N_1)/p_1` in lowest terms, so `j = t_0(p_1+N_1)`, `z = t_0 p_1`, `f = t_0 N_1` for a positive integer `t_0`. (`verify_L5.py` simplifies `f` to `N_1 t_0`.) Therefore:

- `f = 1` forces `t_0 = N_1 = 1`, hence `Nu(j-1) = p` and `z = j-1`.
- `f = 2` forces `Nu(j-2) = 2p` and `z = j-2`, `u = 2`. Both subcases `(t_0, N_1) = (1,2)` and `(2,1)` satisfy this single equation.

Also `z ≥ 1` and `f ≥ 1` force `j ≥ 2`, so `b_1 > j√u ≥ 2√2 > 2` and `b_1 ≥ 3`.

If a solution exists, the radicand equation forces the continuant `A = al_5` to be

`A = 2 u ga_4 p z² / (p² m² - u ga_4² z²)`,

with `m = ⌊j√u⌋`, the denominator positive, and `A = b_4 al_4 + b_3 al_3` for some integer `b_4 ≥ b_3`. This is the coordinate identity `m A = z c u / 2` from NB10 C2, rewritten through `q(q+4) = c² u` and `al_4 z = j p` (which is `r_4 = j/z`). `enum_j.py` tests exactly this, and it refuses to divide unless the denominator is positive.

## C5 — PROVED. Each equation has a finite fibre at fixed `j`

**Defect 1.** `1/(j-1) = 1/b_1 + 1/b_2 + (b_1+1)/(b_1 b_3)`, with `b_1 ≤ b_2 ≤ b_3` and `b_1 > j√u`.

Since `b_2, b_3 ≥ b_1`, the right-hand side is at most `(3b_1+1)/b_1²`. Hence `b_1² ≤ (j-1)(3b_1+1)`, so `b_1` is at most the positive root `(3s + √(9s²+4s))/2` with `s = j-1`. That root is strictly less than `3s + 1/2`, because `√(9s²+4s) < 3s+1` (`(3s+1)² = 9s²+6s+1 > 9s²+4s`). Hence `b_1 ≤ 3(j-1)`. Together with `b_1 > j√2`, only finitely many `b_1` occur for each `j`.

Solving for `b_3`: if `Δ = b_1 b_2 - s(b_1+b_2) ≤ 0`, the remainder after `1/b_1 + 1/b_2` is nonpositive, so no `b_3` exists. If `Δ > 0`, then `b_3 = s b_2 (b_1+1)/Δ`, and `b_3 ≥ b_2` rearranges exactly to `b_2 ≤ s(2b_1+1)/(b_1-s)`. Every ordered solution has `b_2` in that interval, and `b_3` is then determined.

**Defect 2, `u = 2` only.** The excess over 1 is `2/(j-2)`, not `2/j`. The same estimates bound `b_1` by the positive root of `2b_1² - 3(j-2)b_1 - (j-2) = 0`, and `b_2` by `(j-2)(2b_1+1)/(2b_1 - (j-2))`, with `b_3` determined. A first draft used the excess `2/j`; `enum_j.py` rejected it by an identity failure. The script now asserts `Nu(j-2) = 2p` on every emitted triple.

An ordered solution outside these ranges does not exist. For each `j` the enumerator walks the whole fibre.

## C6 — PROVED. No length-5 solution with `j ≤ 3`

`j = 2`. Then `f = 1`, `z = 1`, and `u = 2` only: `b_1 ≤ 3(j-1) = 3`, while `u ≥ 3` gives `2√3 > 3`. Also `b_1 > 2√2`, so `b_1 = 3`. The equation becomes `1/b_2 + 4/(3b_3) = 2/3`. If `b_2 ≥ 4`, then `1/b_2 ≤ 1/4`, so `4/(3b_3) ≥ 5/12` and `b_3 ≤ 3`, contradicting `b_3 ≥ b_2`. Thus `b_2 = 3` and `b_3 = 4`. Directly, `p = 36`, `Nu = 36`, `al_4 = 72`, `ga_4 = 57`, `m = ⌊√8⌋ = 2`, and

`p² m² - 2 ga_4² = 5184 - 6498 = -1314 < 0`.

The forced denominator is negative. This is the only candidate. `small_j.py` reproduces the same unique prefix.

`j = 3`. Then `s = 2` and `5 ≤ b_1 ≤ 6`. For `u ≥ 5`, `3√5 > 6`, so those `u` are impossible. The fraction equation produces exactly three prefixes. With `z = 2` and `N = 2 u ga_4 p z²`:

| prefix | `u` | `m` | `D` | `N` | `N mod D` |
|---|---:|---:|---:|---:|---:|
| `(5,5,12)` | 2 | 4 | 254200 | 1848000 | 68600 |
| `(5,6,9)` | 2 | 4 | 214200 | 1490400 | 205200 |
| `(6,6,7)` | 2 | 4 | 144864 | 1330560 | 26784 |
| `(6,6,7)` | 3 | 5 | 280800 | 1995840 | 30240 |

None divides. There is no defect-2 fibre at `j = 3`. Hence no length-5 solution with `j ≤ 3`.

## C7 — COMPUTED. No length-5 solution with `j ≤ 100`

Command: `py -X utf8 enum_j.py` with `J = 100`. Exact integer arithmetic. For each `j` the script walks only the fibre proved finite in C5, asserts the fraction identity on every emitted triple, and tests the radicand formula of C4, including positivity of the denominator, integrality of `A`, and `b_4 ≥ b_3`.

Result: 11244 defect-1 prefixes, 35 defect-2 prefixes, **0 hits**.

A separate cross-check, in an earlier run of the same enumerator against a direct loop over `b_i ≤ 20` and `j ≤ 40`, missed 0 prefixes. The `J = 100` run uses the same fibre code.

This excludes every length-5 distinguished tail with `j ≤ 100`. It does not exclude `j ≥ 101`.

## C8 — PROVED identity, not an exclusion. An infinite defect-2 family

For every integer `t ≥ 1`, the prefix `b_1 = b_2 = 3t`, `b_3 = 3t+1` satisfies `Nu(j-2) = 2p` with `j = 2t+2` and `z = 2t`. Indeed `p = 9t²(3t+1)` and `Nu = 9t(3t+1)`. The window `b_1 > j√2` starts at `t ≥ 17`, i.e. `j ≥ 36`, which is where the enumerator first sees the family.

`family_f2.py` finds no radicand hit for `17 ≤ t ≤ 200` (174 of these have positive denominator; none divides). **This is not a proof for all `t`.** Sample cofactors at `t = 17, 18, 23, 29, 46` share no fixed prime (`family_factor.py`). The family is inside the `j ≤ 100` exclusion only for `t ≤ 49`. For `t ≥ 50` it remains open, and it is the simplest explicit infinite set still inside H1 at length 5.

## C9 — DEAD END. "Forced `A` is always `< al_4`" is not a lemma

On every positive-denominator candidate with `b_i ≤ 80`, `compare_A.py` found the forced `A` strictly less than `al_4`. That would kill `b_4 ≥ 1` if it were uniform. It is not a proved estimate: `margin.py` finds pairs with `1 < (u j² Q)/(d al_4³) < 2`, where `Q = al_4(al_4² - ga_4²) - 2p ga_4` and `d = j² u - m²`. Replacing `m` by `j√u`, or `b_1-1` by `3(j-1)-1`, makes the leading terms comparable and the sufficient inequality point the wrong way (`ratio_Q.py`: `b_1 Q - 2 al_4³` is a sum of negative monomials). The observation agrees with C7 inside the box. It is not a lemma.

Second dead end, not reopened: r04 C-pvaluation C7, recorded in C2.

## What remains open inside H1

1. Length 5 with `j ≥ 101`, including the defect-2 family of C8 for `t ≥ 50`. Every such candidate lies on a fibre described in C5. The fibre at each `j` is finite.
2. Even length `n ≥ 6` with `R ≤ b_1`. The false dichotomy does not close this.
3. Odd length `n ≥ 7`, outside the NB13 exclusions `u ≥ (n-2)²` and `B_u(j) ≥ n-2`.
4. All of H2. Not this target.

No claim above is that H1 is proved.
