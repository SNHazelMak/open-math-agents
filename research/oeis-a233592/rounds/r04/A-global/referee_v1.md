# Referee report v1: A-global, round 4

**Overall verdict: accept.** C3, C4 and C5 are correct, rigorous and new partial results. C6 is a correct valuation identity, but it gives little leverage. C1 and C2 are correct, but each is a short consequence of results already in the dossier or notebook (trivial_or_known). The C7 dead end is accurate, and the C8 computations reproduce exactly. **The conjecture is not proved,** and the report says so honestly in its Scope paragraph. What it adds is a set of necessary conditions on unit branches, and two infinite exclusions on the distinguished branch that depend only on the length:
- odd length requires u < (L-2)^2;
- B_u(H) divides f, with f < L-3 in even length.

I checked every identity by hand. Checking the 515-word corpus exactly also requires an integral radicand. Since no genuine orbit has L ≥ 2, the tail claims (C3–C5) can only be tested on the scaled proxies, which force b_0 = a_min. The report states this limitation itself.

## Reproduction (COMPUTED)

The commands are run from `rounds/r04/A-global`. Outputs are in `referee_v1/out_*.txt`.

* The author's `check.py`, `split.py` and `near.py` (`py -X utf8 -B <script>`) all pass and reproduce the C8 figures:
  * 237,600 steps, 217,800 formal checks and 981 hits, all at index 2;
  * exponent counts 505/8/2 (word and scaled);
  * 33 nonintegral M;
  * split counts 19,009 / 673 / 176,490 (row only, denominator only, mixed).

  The `pair` key is absent from the output, so there are 0 consecutive integral-trace pairs outside the good case.
* My own script is `referee_v1/indep.py` (`py -X utf8 -B referee_v1/indep.py 10000`, about 10 minutes). It is independent code, with its own field arithmetic, floor and continuant recursion. It checks:
  * on all 9,900 nonsquare k ≤ 10^4 with formal L = 2..22 (207,900 cases):
    * the C1 telescoping product and η = β_{L-1}, β_L = εη;
    * the explicit η formula;
    * the three C2 identities;
    * both C5 factorizations;
    * the C6 identity gcd(d,J)·gcd(d,W) = d, with the valuation formula checked at all primes below 100. There are 187,253 cases with d > 1.
  * Fixed-point histogram: 981 at index 2, none elsewhere.
  * On the 515 scaled corpus words, with the tail appended and x_{L+1} = α verified:
    * C1 including β_{L+1} = ε²η; C2; C5 factorization; C6 with full factorization (33 cases with d > 1);
    * C3 on every i from L-1 to L+2 (33 cases with d > 1);
    * C5: D_h = |N(V_h)|, den(z)² | u^e D_h, the trace condition, and 1 ≤ f < J H Σ_I 1/b_i (431 cases with L ≥ 4);
    * C4 (421 cases with h = 1 and L ≥ 4): J = 1, 2H | zX, H | fX, and B_u(H) | f;
    * the h = 2, e = 0 specialisations (2 cases).

  Exponent counts are 505/8/2.
* Near miss (C7): k = 23540 has digits 153, 357, 401, 535, 805, …. Independently, β_2 = ε_{535}² and β_3 = ε_{535}³, while x_3 = (1604/1605)α with trace 1604/3, and M = 1070/7. This is confirmed.
* Relation of C1 to earlier work: on all 515 words, v_0/v_0' = −U_{L+1}/U'_{L+1}, where v_0 is from round-3 C-nonunit C1. This is an exact check.

## Claim-by-claim

**C1: trivial_or_known (correct).**
* I re-derived y_i = b_{i-1}U_{i-1}/U_i and x_i = −b_{i-1}U'_{i-1}/U'_i, which give the telescoping with the sign (−1)^i.
* The ratios x_L/y_L and x_N/y_N both equal α/(−α') = ε.
* The Möbius computation of (B+Dr)/(B−Dr) is correct, and so is 1/x_L = (α−q)/t.
* The scaling by a cancels against NB6's matrix.

The correction to the dossier is valid: section 2(d) writes ∏θ_i = U_N/U_N', which is missing a factor (−1)^N. However, β_{L+1} = ε²η is round-3 C-nonunit C1 (v_0/v_0' = (−1)^L(1+ω)²η) in another basis. I verified exactly that v_0/v_0' = −U_{L+1}/U'_{L+1} on all 515 words. Given this, η = β_{L-1} is a one-line division by ε². The test "U_{L-1}²/|N(U_{L-1})| ∈ ℤ[α]" restates C-nonunit's N(v_0) | v_0². The C1 step is nevertheless a useful bridge that C3–C6 build on.

**C2: trivial_or_known (correct).**
* Substituting x_L = (t/2)(1 + r/M) into r(Cx_L + D) = Ax_L + B and comparing coordinates gives the two linear equations. I checked both.
* The norm identity follows from A² − kC² = (2M/t)(AD − BC).
* The divisibilities follow from gcd(n,d) = 1.

Mapika's test (math.md §4) is exactly the product of the two equations. The norm identity is the index-L analogue of dossier 2(d).

**C3: accept.** Every step checks:
* β_i = ε^m with m = h+i−L+1 for i ≥ L−1, using C1 and NB6 (η = (1+ω)^h with h ≥ 1; B-chain C3(b) and its referee give η > 1).
* The two coordinate relations (R_m ± 2s)… follow by expanding U = sε^mU'.
* R_m and T_m are integers, and R_m ≡ 2(−1)^m (mod q+4): the characteristic polynomial mod q+4 is (x+1)², and the starting values are 2, −2.
* From n²(q+4) = d²kq with ℓ | d, one gets v_ℓ(q+4) > v_ℓ(q), hence v_ℓ(q) = v_ℓ(4), including ℓ = 2 with v_2(q) = 2.
* R_m ± 2s ≡ ±4s (mod q+4) is nonzero with valuation v_ℓ(4), because q+4 > 4.
* T_m ≠ 0 since m ≥ 1. The parity m+i ≡ h+L−1 is constant.
* a | A_i holds for i ≥ 1 because A_1 = a and A_2 = a(b_1+1).
* The passage from d k_d | A_i to F | G_A is the standard X | A, a | A ⇒ X/gcd(X,a) | A/a.

Hypotheses (integral k, rational M, unit branch) are stated. The lemma is a correct, clean necessary condition valid on all unit branches and all indices ≥ L−1. It excludes nothing by itself.

**C4: accept.** This is the strongest item.
* **Integrality of z.** From C5's factorization with η = ε, U_L = zε (even L, since s = −1) and U_L = z√u·ε (odd L). Hence z²·N(ε), respectively −u z², is an integer, so z is an integer (u is squarefree). This agrees with B-distinguished C2 (z = ap/γ and jp/α'). I checked that A_i = a·al_i and C_i = ga_i, so the notations match.
* **2H | zX.** This follows from the rational coordinate A_L = zX/2 together with a | A_L, respectively the √u coordinate C_L j = zX/2.
* **Normalized recursion.** I checked r_1, r_2 and r_{i+1} = r_i + r_{i−1}/b_i for both rows, and r_{L−1} = H/z. Then f = z(r_{L−1} − 1) is a positive integer for L ≥ 4, and f < HΣ_I 1/b_i holds strictly.
* **Even case.** b_i ≥ a by monotonicity gives f < L−3. At L = 4 this already contradicts f ≥ 1, consistent with the referee's earlier exclusion of all length-4 unit branches (Ref-L4).
* **Odd case.** b_1 ≥ a+1 holds:
  * for k ≤ (a+1)² − 2, since (a+1−1/(a+1))² > k gives x_1 > a+1;
  * for k = a² + 2a, the case g = 2a | 2a² is handled by upstream `explicit_two`, which gives least index ≤ 2.

  With j√u = √k < a+1 ≤ b_1, this gives f < (L−2)/√u, hence u < (L−2)². The case analysis for length 5 is correct.
* **Splitting.** H | fX. If an odd prime ℓ divides X, then X² − uc² = 4 shows that ℓ ∤ uc and −u ≡ (2/c)² is a square. Hence B_u(H) | f.
* **The u = 3 example.** v² ≡ −3 gives a primitive cube root of unity, so 3 | ℓ−1. The family k = 3(5m)² is excluded at L = 5 on the distinguished branch only, which is what the report states.

Novelty: the harmonic estimate is R1 of the round-3 B-distinguished referee (cited), multiplied by z. The integer-defect viewpoint is new, and so are both consequences: the length-only bound u < (L−2)² and the splitting obstruction B_u(H) | f. Small presentational points:
* "length five only permits u ∈ {2,3,5,6,7}" should be read as "distinguished, odd L = 5".
* The genuine-orbit bounds (b_i ≥ a, b_1 ≥ a+1) cannot be tested on the corpus proxies. The report says so.

**C5: accept.**
* **Factorization.** I re-derived it:
  * B + Dr = (t/α)U_L, since y_L = t/α;
  * (B+Dr)/(B−Dr) = sη;
  * the determinant expansion is 2r(−1)^L P_L = (A+Cr)(Dr−B) + (A−Cr)(B+Dr);
  * U_L' = −sU_L/(εη).

  Together these give 2rP_L = sU_L(B−Dr)(1+1/ε), and substituting 2Dr = (sη−1)(B−Dr) and 2B = (sη+1)(B−Dr) gives both forms.
* **V_h and D_h.** V_h ∈ ℤ[α] because (T^h − (−1)^h)/(T+1) ∈ ℤ[T]. With N(1+ε) = q+4 one gets N(ε^h − (−1)^h) = 2 − (−1)^h R_h, so D_h = |N(V_h)| > 0.
* **Denominator and trace conditions.** These follow as stated. The √u coordinate of √u·V_h is Tr(V_h)/2.
* **Bounds on f.** The f-bounds with J = den z reuse the C4 recursion, which never uses h = 1 or the integrality of z. Jz and JH are integers, so f ≥ 1.
* **Application (h = 2, odd L, q squarefree).**
  * e = 0, V_2 = εα, D_2 = q and Tr V_2 = q(q+3) all check.
  * den(z)² | q squarefree forces z ∈ ℤ, so a | f·q(q+3).
  * An odd prime of q divides u (v_ℓ(q(q+4)) = 1), and ℓ | q+3 gives −3u ≡ (uc)².
  * So B | f < L−3, and at L = 5, f = 1 and a | q(q+3).

  Wording: "B < L−3" means B ≤ f < L−3. The restriction ℓ ≥ 5 is conservative: ℓ = 3 ∤ u would also work.

This is a correct extension beyond length 4 for the second branch. It also gives a general nonintegral-z test on all unit branches.

**C6: accept (limited leverage).**
* I checked YS = 4BDr/|B² − kD²|, which gives e + v(Y) = v(B) + v(D) − v(B² − kD²).
* The three δ-regimes are correct, including the middle regime, where the value is ≤ 0. This gives v(gcd(d,J)) = e − min(e, max(0, δ, −l−δ)).
* For the next column, proportional to (B + kD/M, D + B/M), I checked:
  * v(G) ∈ [min(e,δ), δ] and v(H) = 0 when δ > 0;
  * v(H) − l ∈ [min(e,−l−δ), −δ−l] and v(G) = 0 when δ < −l;
  * v(W) = 0 in the middle regime.

  In each case min(e, v(W)) is the stated value.
* The identity holds on 207,900 formal cases and on the 515 corpus words in my independent code, as well as in the author's 217,800 + 515.

The identity is a correct prime-by-prime bookkeeping of where the denominator of M sits. Its "sufficient condition" gcd(d, JW) = 1 is tautological given the identity, and nothing is excluded by it.

**C7: accept (DEAD END).**
* Conductor membership is necessary but not sufficient. For k = 2, α_{32} = 16 + 12√2 ∈ ℤ[√2], M = 4/3, while the true tail is 4. This correctly flags the over-strong "equivalent" in dossier 2(d).
* The near miss at k = 23540 is confirmed independently.

The report correctly does not present this as a counterexample.

**C8: accept (COMPUTED).** All counts reproduce. Exact arithmetic is used throughout: floors come from integer square roots and integer factorization, with no floats. The fact that every hit with k ≤ 10^4 is at index 2 is already known (NB8, k ≤ 10^5). The new content is the identity checks.

## Summary of what survives

* New and correct:
  * C3, a row divisibility on all unit branches;
  * C4, distinguished branch:
    * u < (L−2)² in odd length;
    * f < L−3 in even length;
    * B_u(H) | f;
  * C5, the general factorization, plus an all-odd-length test for the second branch when q is squarefree;
  * C6, an exact local split.
* Correct but known: C1 (C-nonunit C1 combined with the telescoping product) and C2 (Mapika's test split into two equations).
* Still open: the nonunit branches, and unit branches outside these families. No claim closes the conjecture.
