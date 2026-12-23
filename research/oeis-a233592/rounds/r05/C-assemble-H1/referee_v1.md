# Referee report v1: r05 C-assemble-H1

**Overall verdict: accept.** This rests on C5, with C4 at minor. Neither closes anything new beyond what is already known. **H1 is not proved, and the report says so.**

What the report adds:
- **C4 (new).** Length 5 on the distinguished branch splits into two Egyptian-fraction equations, `Nu(j-1) = p` and `Nu(j-2) = 2p`, together with an explicit forced value of the continuant `al_5`.
- **C5 (new).** Each equation has a finite, explicitly bounded fibre at fixed `j`.

What is not new:
- C1 and C3 restate known material.
- C6, C7 and C8's "no hit for `t ≤ 200`" are correct, but they are subsumed by the accepted forward computation NB8 (r01 D-compute C7: every nonsquare `k ≤ 10^5`, exact, indices 0–59, first hit at 2 or none). Every length-5 candidate with `j ≤ 100` has `k = j²u ≤ 7·10^4`.

The case map (C2) is the main deliverable. It needs three corrections, listed below: it overstates what remains open and understates the NB13 exclusions.

All checks are exact, using integers, `Fraction` and sympy. Scripts are in `referee_v1/`, outputs in `referee_v1/out_*.txt`.

## Reproduction

Commands are run from `rounds/r05/C-assemble-H1`, with `py -X utf8 -B`.

- `enum_j.py` (2.3 s) gives `J 100 f1 prefixes 11244 f2 prefixes 35 hits 0`. Reproduced.
- `verify_L5.py`: every symbolic check prints `True`. Note that this script does **not** check the forced-`A` formula of C4. See C4 below.
- `small_j.py`: `j=2` gives the single prefix `(3,3,4)` with den −1314. `j=3` gives the three prefixes and four `(prefix,u)` pairs with the stated denominators. Reproduced.
- `family_f2.py`: 174 positive denominators for `17 ≤ t ≤ 200`, none dividing. Reproduced.
- `margin.py`: 98 positive-denominator candidates (B=40), several with integer ratio 1, i.e. in [1,2). `compare_A.py`: `A<al4 355, A>al4 0`. `ratio_Q.py`: `b1*Q - 2*al4^3` is a sum of negative monomials. Reproduced.
  - Nit: `compare_A.py` loops `range(1,80)`, so it covers `b_i ≤ 79`, not `≤ 80`.
- `referee_v1/stages.py 100` (own instrumentation of the C4 test, plus a rerun of the author's `crosscheck(20,40)`):
  - 17755 `(prefix,u)` candidates in the size window; 14858 with positive denominator; 7 with integral `A`; **0** with an integral `b_4 ≥ b_3`.
  - So the extra filters on `t,q` after `b_4` in `enum_j.test_prefix` never decide anything. This matters because those closed forms were not separately verified.
  - Crosscheck: `missed 0`.
- `referee_v1/indep.py` (own code, 20 s):
  - (a) **Forced-`A` identity on formal distinguished words.** Take 3000 random ordered words `(m,b_1..b_4)`. Use Lean's matrix, `t = G/δ`, `q = Ht/(E+δ)` and `k = A(At+2B)/(C(Ct+2D))` as rationals. Then `al_5 (m² al_4² − k ga_4²) = 2 k p ga_4` and `(2 m al_4 al_5/p)² = k q(q+4)` hold with **0 failures**.
    - With `k = j²u` and `z = jp/al_4` the first identity is exactly C4's `A = 2u ga_4 p z²/(p²m² − u ga_4² z²)`.
    - In sympy, `y = 2√k D/(B − √k D)` satisfies `y² = qy + q` on 30 formal words.
  - (b) **Direct exact forward orbits** of `√(j²u)` for `2 ≤ j ≤ 1000` and `u ∈ {2,3,5,6,7}`, with fixed-point test `x² = bx + b`. Results: 372 first hits at index 2, 4623 with no hit up to index 10, **0 late hits**.
  - (c) C3 floor lemma: for every `m ≤ 3000` and `1 ≤ d ≤ 2m−1`, `⌊x_1⌋ = (m² + isqrt(m²k))//d ≥ m+1`. No violations.
  - (d) The C6 table values `D, N, N mod D` are reproduced exactly. A brute force over `b_1 ≤ 6`, `b_2 < 200`, `b_3 < 2000` for `2Nu = p` lists 13 solutions. Only `(5,5,12)`, `(5,6,9)` and `(6,6,7)` satisfy `b_1 > 3√2`.
  - (e) C8: sympy confirms `Nu(j−2) − 2p ≡ 0`, and the window starts at `t = 17`.

## Claim-by-claim

**C1: trivial_or_known (correct).**
- The reading of Lean `H1` is right:
  - `main` applies it with `N = n+1` and `t = b_n`, `q = b_{n+1}`;
  - the distinguished branch is `δt = G`;
  - `n = 4` is killed by `regular_four_impossible`.
- The logical form "H1 ⇔ its hypotheses are unsatisfiable" is correct. It needs the converse that H1's word is the actual Blazys word of `√(m²+d)`.
  - C1 itself silently writes `b_i` for `w_i`. The converse appears only in C3 (and in the r03 B-distinguished referee, C1).
  - I re-derived it: `rad` and the `t,q` equations make `x_n = tα/q` a root of `(Ax+B)² = k(Cx+D)²`, and `k` is a nonsquare strictly between `m²` and `(m+1)²`.
  - Ordering, `t ≥ w(n−1)` and `q > t` then give `x_i ∈ (w_i, w_i+1)`.
  - So `explicit_two` does give `t = q`.
- This is how upstream `main` is built, and it is in the r03 referee. Nothing new.

**C2: minor (correct where it claims closure; the open region is misstated).**
- The cited inputs are faithfully quoted: NB6, NB10/R1, NB13 and the refutation of r04 C-pvaluation C7 by `(2,2,4,6,16)`.
- The index convention `L = n` is checked against r04 A-global ("`N = L+1`, `t = b_L`") and the r03 referee ("least tail index `L+1`").
- Corrections needed:
  1. **Known computations are missing from the map.**
     - NB8 is exact, inspects indices 0–59, and covers every nonsquare `k ≤ 10^5` with first hit at 2 or none. A genuine H1 instance is a genuine orbit with first hit at `n+1` (C1 converse), so **every H1 instance with `m²+d ≤ 10^5` is excluded, at every length `n ≤ 58`**.
     - NB14 (r04 B-construct C7, accepted) extends this to `k < 10^6` for tail digits `q ≤ 10^25`.
     - My `indep.py (b)` excludes length 5 (indeed any first hit at index 3..10) for `j ≤ 1000`.
     - Hence "odd `n = 5`, `j ≥ 101` OPEN" should read `j ≥ 1001`, and the C8 family is open only for `t ≥ 500`, not `t ≥ 50`.
  2. **Odd `n ≥ 7`.** NB13 (A-global C4) excludes `u·B_u(j)² ≥ (n−2)²`, because `B_u(j) | f < (n−2)/√u`. The map states only the weaker pair `u ≥ (n−2)²`, `B_u(j) ≥ n−2`.
  3. **Even `n ≥ 6`.**
     - NB10 gives `R | m`, and C3 gives `m < b_1`. So `R ≤ m < b_1` always under the H1 hypotheses. The row "`R > b_1`: (ii) fails" is **empty**, and "`R ≤ b_1`" is the whole even case.
     - The map omits NB13's even exclusions:
       - `1 ≤ f < n−3`;
       - `B_u(m) | f`, so `B_u(m) ≥ n−3` is excluded;
       - at `n = 6`, `f ∈ {1,2}`.
- These are corrections of a map, not false proofs. Hence minor.

**C3: trivial_or_known (correct).** This exact argument, including the `d = 2m` case via `explicit_two`, is in the proof of r04 A-global C4 (NB13) and in r03 B-distinguished referee D3. It is verified numerically by `indep.py (c)`.

**C4: minor (correct; first half known, derivation of the forced `A` under-written).**
- **Known part.** `u ∈ {2,3,5,6,7}`, `f ∈ {1,2}`, and `f = 2` only at `u = 2` are stated verbatim in NB13 (A-global C4, "In length five …").
- **New part, correct.** The lowest-terms split `j = t_0(p_1+N_1)`, `z = t_0 p_1`, `f = t_0 N_1` gives exactly `Nu(j−1) = p` (`f=1`) or `Nu(j−2) = 2p` (`f=2`, both subcases). Also `j ≥ 2` and `b_1 ≥ 3`.
- **Gap (fixable).** The report says the forced `A` is "`m A = zcu/2` rewritten through `q(q+4)=c²u` and `al_4 z = jp`". Those two relations alone do not determine `A`. One also needs:
  - the `√u`-coordinate `j ga_5 = zX/2` (NB13: `U_5 = z√u ε` with `ε = (X + c√u)/2`, `X = q+2`);
  - the determinant identity `al_4 ga_5 − al_5 ga_4 = p`, which `verify_L5.py` checks.
- **Corrected derivation.**
  - The two identities give `X = 2 + 2 al_5 ga_4/p`.
  - `c = 2 m al_5/(zu)` is from `m al_5 = zuc/2`.
  - Substituting both into `X² − uc² = 4` and dividing by `4 al_5 > 0` gives the stated formula.
  - Positivity of the denominator follows from `al_5 > 0`.
- I verified the resulting identity on 3000 formal words (`indep.py (a)`). `verify_L5.py` does not check it, contrary to the impression the C4 text gives.

**C5: accept.**
- **Defect 1.**
  - The right-hand side is `≤ (3b_1+1)/b_1²`, so `b_1² ≤ s(3b_1+1)` and `b_1 ≤ 3s` (the root is `< 3s + 1/2`).
  - Then `b_3 = s b_2(b_1+1)/Δ` with `Δ = b_1 b_2 − s(b_1+b_2) > 0`.
  - `b_3 ≥ b_2` is equivalent to `b_2 ≤ s(2b_1+1)/(b_1−s)`, using `b_1 > j√2 > s`.
- **Defect 2.** I re-derived `2b_1² ≤ s'(3b_1+1)` and `b_2(2b_1 − s') ≤ s'(2b_1+1)` with `s' = j−2`, valid since `2b_1 > s'`.
- The enumerator's loop bounds match, and the author's crosscheck reproduces with 0 missed.
- The lemma is elementary but correct, complete and new: the length-5 distinguished candidates at fixed `j` form an explicit finite set. Novelty is modest. NB10 R1 already bounds all digits given `b_1`, and the new ingredient is `b_1 ≤ 3(j−1)`, respectively the root bound.

**C6: trivial_or_known (correct).** All numbers check (`indep.py (d)`). But `j ≤ 3` means `k ≤ 63`, which NB8 already covers. There it is even settled for every branch and every length up to 58.

**C7: trivial_or_known (correct computation).**
- Reproduced exactly, and the stage counts above show that the decision is made by integrality of `A` and `b_4`.
- But `k = j²u ≤ 7·10^4 < 10^5`, so NB8 already excludes all of it.
- My direct orbit check `indep.py (b)` pushes the same conclusion to `j ≤ 1000` in 20 seconds.

**C8: trivial_or_known.**
- The identity is correct, and so is the window `t ≥ 17`.
- The "no hit for `t ≤ 200`" is subsumed by NB8 for `t ≤ 110`, since `2(2t+2)² ≤ 10^5`, and by `indep.py (b)` for `t ≤ 499`.
- The statement "for `t ≥ 50` it remains open" is too pessimistic; the correct statement is `t ≥ 500`.
- No uniform obstruction is claimed, and none is proved.

**C9: accept (DEAD END, accurately recorded).**
- Reproduced: 355 positive-denominator candidates (`b_i ≤ 79`), all with `A < al_4`; margins in [1,2) exist; `b_1 Q − 2al_4³` has only negative monomials.
- Via the identity in `indep.py (a)`, `A < al_4` is equivalent to `k·ga_4(2p + al_4 ga_4) < m² al_4³`.
  - Since `al_4 − ga_4 = b_2(b_3+1)` gives `ga_4/al_4 ≈ 1 − 1/b_1`, while `k/m² < (1+1/m)²` and `b_1 ≥ m+1`, the leading terms cancel exactly as the report says.
  - A proof would need second-order information linking `b_1` to `m` through the defect equation.
- The dead end is correctly not presented as a lemma.

## Summary of what remains (corrected map)

Under the H1 hypotheses:
- every instance with `m²+d ≤ 10^5` is excluded (NB8);
- at length 5, every instance with `j ≤ 1000` is excluded (this referee, exact).

Open:
- length 5 with `j ≥ 1001`, on the two finite-per-`j` fibres of C5;
- even `n ≥ 6`, entirely in the `R ≤ m` regime, minus NB13's `B_u(m) ≥ n−3`;
- odd `n ≥ 7`, minus `u B_u(j)² ≥ (n−2)²`.
