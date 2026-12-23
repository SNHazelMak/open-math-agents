# Referee report v1 — r04 C-pvaluation

**Overall verdict: accept** (driven by C1 alone; see the caveat on novelty). The report doesn't close H1, and says so. **C7 is false.** Several claims are restatements of results that are already known (the r03 B-distinguished referee correction R1, NB10, and upstream `regular_four_impossible`). D2 contains a false blanket inequality.

All checks use exact integer and Fraction arithmetic and are run from `rounds/r04/C-pvaluation/referee_v1/` with `py -X utf8 -B <script>`.

## Re-runs of the author's scripts (all reproduced)

- `verify_claims.py 4 8 20` gives 304 words, OK. `6 4 10` gives 219, OK. `5 5 16` gives 318, OK. `7 3 6` gives 81, OK.
- `dichotomy.py 4 10 15` gives 261 words and 0 failures. `6 4 20` gives 500 and 0. **However, `dichotomy.py 6 6 20` (the author's own script, with B raised from 4 to 6) reports 1 failure: (2,2,4,6,16).** See C7.
- `den_size.py 5 6 30` gives 996 words, min 27/4 at (2,2,3,8). `6 4 16` gives 388 words and 25. `7 3 10` gives 150 words and 449. `c6_surv.py 5 5 24` gives 2 survivors: (2,2,3,8;968) and (3,4,4,14;4092). All of these match the report.

## Independent audit

`audit.py L B Blast` builds the H1 matrix literally from the Lean recursion (`def H1`, with w = (1, b_1, …, b_{L-1})). It computes t = G/δ and q = Ht/(E+δ) with exact divisibility and requires b_{L-1} ≤ t < q. It takes ρ from the **radicand equation** k C(Ct+2D) = A(At+2B), not from the report's closed forms.

The script then asserts:
- the closed forms of ρ;
- the determinant signs;
- for even L: R ≥ 2, R² | den ρ, and the exact C1 valuation at every prime with v(γ) > v(p);
- for odd L: the C4 formula at every prime dividing den·q·(q+4)·γ·al′·p·2, and ρ = (al′/γ)²·q/(q+4).

Every assertion passes on these boxes:

| L | B | Blast | distinguished words |
|---|---|---|---|
| 4 | 12 | 40 | 1084 |
| 5 | 6 | 40 | 1367 |
| 6 | 5 | 40 | 1852 |
| 7 | 3 | 20 | 325 |
| 8 | 2 | 20 | 134 |

There are 0 (ii)-hits.

`examples.py` checks every quoted example and the D2 resultant (sympy). `c7_search.py` searches for counterexamples to C7. `d2check.py` checks D2.

## Claim-by-claim

### C1 — accept (modest novelty)

The proof is correct. With γ_v > π, the ultrametric inequality applied to Aγ − al′g = p gives v(al′g) = π. Then v(Ψ) = π follows from Ψ = Aγ + p, and this holds at **every** prime, including 2. The separate 2-adic argument via Ψ = al′g + 2p is valid but unnecessary.

The formula v(den) = g_v + 2γ_v − α − ψ = 2(γ_v − α) ≥ 2(γ_v − π) follows. Equivalently, in the known form ρ = (al′/γ)²(q+4)/q, the content is that v(q) = v(q+4) = v(2) whenever v(γ) > v(p). Hypotheses are complete: positive digits, even L, the distinguished closed form, and p ≥ 1. For L = 2, R = 1 and the claim is trivial.

**Novelty caveat.** The consequence used for (ii) is m_0(den ρ) ≥ R, and that is already known:
- r03 C2 (NB10) gives γ | mp for every m with m²ρ integral. Hence R | m for every admissible m, and in particular R | m_0.
- The r03 referee correction R1 states explicitly that R | m and R ≤ b_1 under (ii).

What is new is the stronger divisibility R² | den ρ and the exact valuation at primes ℓ | 2p with v_ℓ(γ) > v_ℓ(p), which extends r03 C6. The report should credit R1/NB10 for m_0 ≥ R.

### C2 — trivial_or_known (correct)

- The ratio recursion and r_{L−1} = R/T > 1 are verbatim from the r03 referee's correction R1.
- The length-4 closure R = b_2 + 1 > b_1 is upstream Lean `regular_four_impossible` (R1.lean), which derives (b_2+1) | m with m ≤ b_2.
- The sharpness example (2,2,2) checks: q = 64, den = 9, m_0 = 3.

### C3 — trivial_or_known (correct)

This is immediate from R ≥ 2 and R | m ≤ b_1 (r03 R1). NB12 (C-nonunit) also gives b_1 = 1 ⇒ k ∈ {2,3} in general.

### C4 — trivial_or_known (correct)

ρ = (al′/γ)²·q/(q+4) for odd L is r01 C4, restated in r03 C4 and its referee. Hence v(den ρ) = max(0, −v(ρ)) is exactly the displayed formula, in one line. The verification passes (audit.py also asserts the known form).

### C5 — trivial_or_known (correct as written in report.md)

- "R > b_1 ⇒ (ii) fails" is r03 R1.
- R = F/gcd(F, p′) is a direct identity.
- "Open ⇔ F ≤ b_1·gcd(F, p′)" is a tautological restatement of R ≤ b_1.
- The example (2,2,5,5,5) checks: q = 6318, den = 2⁴·5²·13, m_0 = 260, R = 2.

The JSON summary adds "and no other even words", which is false if read as a description of the closed set. For example, (2,2,2,2,2) has L = 6, b_1 = 2 and R = 11 > b_1, so it is closed but is neither length 4 nor b_1 = 1.

### C6 — trivial_or_known (reproduced)

All three boxes lie inside the r03 C9 exhaustive families, which were accepted and re-run by the r03 referee:
- L = 5 with b_1 ≤ b_2 ≤ 22 and b_3, b_4 free;
- L = 6 with b_1..b_3 ≤ 6;
- L = 7 with b_1..b_4 ≤ 5.

The two survivors are the r03 survivors. The min den/b_1² values are new but incidental.

### C7 — wrong

Counterexample: (b_1..b_5) = (2,2,4,6,16), L = 6. It is distinguished and ordered, with t = 16640 < q = 17550. The values are γ = 192 = 2⁶·3, p = 96 = 2⁵·3, R = 2 = b_1, den ρ = 62208 = 2⁸·3⁵, so the part coprime to 2p is 1. Both alternatives of C7 fail.

The author's own `dichotomy.py 6 6 20` finds it. Their test used B = 4 only, and at L = 4 the test is vacuous, since R = b_2 + 1 > b_1 always there.

`c7_search.py 6 10 2000` finds **84 failures** in 23 prefixes with R ≤ b_1 (output in `c7_L6_B10.txt`). Examples:
- (2,2,4,6,b_5) for b_5 ∈ {16, 43, 151, 394, 1366};
- (3,6,6,7,10);
- (4,9,9,10,12);
- (5,6,6,7,8).

The missing excess comes from powers of primes dividing p (here 3, and 2 at v(γ) ≤ v(p)). This is exactly the region C1 doesn't control. In every failure m_0(den ρ) is still far above b_1 (432, 1323, 2400, …), so C8 is not refuted.

### C8 — no_proof (honestly labelled conjecture)

This is H1 on the distinguished branch, which is open. It is consistent with all data, including my searches: 0 (ii)-hits in all boxes above and in the c7_search runs. The phrase "Proved when L even and R > b_1 (C5)" refers to r03 R1.

### D1 — accept

- (1,1,1,1): q = 48, γ = 3, al′ = 5, p = 1, den = 3·13, so v_3(den) = 1 < 2.
- (2,2,3,8): ρ = 50/27, R(al′) = 5 divides the numerator.

Both are correct counterexamples.

### D2 — minor

The resultant −2b_1²b_2b_3F_2·al′³ is confirmed (sympy, `examples.py`), and so is the linear common-divisor argument. But "Φ/(2p al′³) < 1" is **false in general**, because Φ grows linearly in b_4:
- (1,1,1,16): t = 480 < q = 498, and the bound is 251/250 > 1.
- (1,1,1,40): the bound is 611/250.

The dead-end conclusion is valid only in the (ii)-relevant regime, where r03 C8 bounds b_4. There Φ/(2p al′³) is below roughly b_1²·gcd(al′,p)²/al′³ ≤ b_1², so the bound indeed cannot exceed b_1². The report should state that restriction.

### D3 — trivial_or_known (correct)

(5,5,5) has den = 2²·3²·5 and R = 6. (3,4,4,14) has den = 2¹²·3³. That the surviving obstruction lies at primes of 2p, with no large new prime, is already recorded in r03 (D3, and the survivors table of its referee).

### D4 (not in JSON)

(2,2,2,2,2) has den = 11², F = 22. Correct.

## Bottom line

The genuinely new proved content is C1's R² | den ρ, with the exact valuation at primes of 2p where v(γ) > v(p). It is correct but small, and its (ii)-consequence was already known. The proposed route to close even lengths (C7) is refuted: there are 84 counterexamples at L = 6 with prefix digits ≤ 10 and b_5 ≤ 2000. A next attempt must control v_ℓ(den ρ) at primes ℓ | p with v_ℓ(γ) ≤ v_ℓ(p). In the counterexamples, the power of 3 (or of 2) at such primes is what keeps m_0 > b_1.
