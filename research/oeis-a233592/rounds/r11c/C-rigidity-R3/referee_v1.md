# Referee report v1 — rounds/r11c/C-rigidity-R3

Referee scripts: `rounds\r11c\C-rigidity-R3\referee_v1\` (`ref_check.py`, `lean_scan.py`, outputs `*.out`).

## Summary
The report closes both primary R3 leaves:
- `oeis-a233592.R3.H2.R1.H2.R1.H1` (one odd digit) is **vacuous**: on a genuine orbit both endpoint digits m = b_0
  and t = b_{n-1} occur exactly once and are distinct, so the odd set has at least 2 elements.
- `oeis-a233592.R3.H2.R1.H1.R1.H1` (two odd digits) is impossible by a unimodular-interior argument plus
  consecutive-square rigidity.

I checked every step line by line against the Lean definitions `def H1` in `R3.H2.R1.H2.R1.lean` (lines 1063–1083)
and `R3.H2.R1.H1.R1.lean` (lines 952–970), and against the cited upstream lemmas (`early_tail` in R3.H2.R1.lean:400,
`root_bounds` and `predecessor` in R3.lean:301/314, `SPPairs.compression` in R3.H2.R1.H2.R1.lean:574). I found no
gap affecting correctness. Both arguments are paper proofs and are not yet Lean-checked. **Overall: accept.**

## Re-runs
- `py -X utf8 check.py 30000` reproduces every reported count exactly: 42 identities plus 1 matrix identity, 2937
  splits, 29568 tuples, 240639 offset tests, 39251 C4 inputs, 11868 and 1681 endpoint values, 5942577 and 161047 free
  pairs, 28959 overshoots, 609 fixed below q. Output: `referee_v1\check_py_30000.out`.
- `ref_check.py 2000 8000` (independent):
  - Re-derived the identities with SymPy, including the discriminant of F∘U, z² = tz + t²/q, α' = −q/α, the R
    substitutions, P² − 4m²k = 4H(R+H), the e = +1 identity and qL = Hh².
  - Exact Blazys orbits for k < 3000: all 53 cases with b_1 = b_0 have g = 2m and b_2 = 2m (C2's first step).
  - Verified both C6 witnesses against **every** scalar hypothesis, including the Icc implication checked by brute
    force over i = 1..q.
  - C4 as a pure Diophantine statement (m ≤ 2000, every H | R+1):
    - 4m²(m²+g) = R²(R+1)² + 4HR² with 1 ≤ g ≤ 2m has 4 solutions with q ≥ 17: (m,g,H,h) = (25,12,1,36),
      (35,49,25,2), (1131,80,1,1600), (1189,1681,841,2).
    - Each fails gcd(g,m) = 1 or 2m² < gR. So these hypotheses of C3 are genuinely used and suffice, as C4 claims.
  - C5 brute force (q ≤ 8000, all c with c² | q(q+4), c ≤ q, all j with 3j < s < c, without the Icc filter):
    155862 offset tests, 0 violations of the three claims, and no e = +1 hit.
- `lean_scan.py`: a literal reimplementation of the Lean `Nat.rec` scan (Nat.findGreatest, Int.ediv, toggles), run on
  good-case radicands.
  - The terminal equations hold exactly at the true tail q and fail for q ± 1, q ± 2.
  - T.2 equals the odd-multiplicity pre-tail set in all 23 hits.
  - This confirms C1's reading of the scan.

## Claim verdicts

**C1 — accept.** Invariant: A > 0 > C, and the positive root is x_i. The new polynomial −X²P(b+b/X) has
coefficients (−P(b), −(2Ab²+Bb), −Ab²), which matches the Lean tuple since (mC)/m = C for m ≥ 1.
- A freeze is incompatible with the terminal equations, because these give P(q+1) = A > 0 and freezing preserves P.
- Since x_i < q+1, findGreatest returns floor(x_i) ≥ 1.
- The final polynomial is A(X² − qX − q), so x_N = α.
- Minimality of n gives b_i < q for i < n: if b_{n-1} = q then x_{n-1} = α.
- n ≤ 4 gives kq = M²(q+4) by `early_tail`, whose hypothesis is "tail from index 4". Then (jq)² = (cM)², so c | q by
  Coprime c j, a contradiction.

**C2 — accept.** If b_1 = m then k ≥ (m+1)² − 1, so g = 2m and x_2 = √k + m satisfies x_2² = 2m(x_2+1). This is a
hit at index 2 and contradicts n ≥ 5.

From z_n = q/α and z_n = t/(t + z_{n-1}) we get z_{n-1} = t/α, and then t·z_{n-2} = a(α − t) > a, so t > a.
- Since b_0 = m < b_1 and b_{n-2} < t < q, both m and t have multiplicity 1 and are distinct, so |T.2| ≥ 2.
- Hence the premise `T.2.card = 1` is impossible, and the Lean step H1 holds vacuously. The step is a universally
  quantified Prop, and C1 shows its premises force a genuine orbit.
- Ingredients t > a·h (dossier §2(b)) and b_1 > b_0 are elementary or known. The observation that they kill this
  leaf, together with C1's converse reading of the scan, is new.

**C3 — accept.** Each line checks out:
- Interior pairs have M_b² = b[[b+1,b],[1,1]], each of determinant 1. Since m and t occur only at the ends, every
  interior value has even multiplicity and is contiguous by monotonicity.
- H = C²F(A/C,1) > 0, using A/C − x_1 = 1/(C(Cz+E)) > 0 and F(X,1) > 0 beyond its unique positive root.
- Since z is irrational: K = Ht and qJ = Ht².
- The discriminant is invariant under a determinant-1 substitution.
- From Ht < 2m√k < 2m(m+1), t > ah and a ≥ b_1 ≥ m+1: 0 < Hh² < 2q.
- q | Hh² because t ≡ −h (mod q). Hence Hh² = q, t = hR, K = R(R+1) and J = R².
- gcd(g,m) = 1, since gcd(H,R) = 1 and J = R².
- 2m² < g·x_1 < gR, since x_1 < b_1 + 1 ≤ a + 1 ≤ R.

**C4 — accept.** All three case comparisons were re-verified:
- (W−1)² < 4m²k < W² ≤ P², so P ≥ W.
- h = 1: R = t > 3(m+1)/2 contradicts R² < 2m(m+1).
- h ≥ 3: 2P − 1 − 4H(R+H) ≥ 2H² + 2H − 1 > 0, so P = W.
- h = 2: R = 2H − 1 and P = 4H², so P ∈ {W, W+1}. If P = W+1 then g = R and 2m² = R(R+1) > gR.
- P = W: g² = 4H(R+H), H | P and H | W, so H | 4m⁴. Since gcd(H,m) = 1, H | 4.
- H = 2 gives a 2 mod 4 square; H = 4 forces m even; H = 1 gives (R+1)² ≤ 4(R+1), so q ≤ 16.

The brute force above confirms that no solution survives the constraints, while solutions do exist without them.
Together with C2 and C3, this closes `R3.H2.R1.H1.R1.H1` (premise `T.2.card = 2`) without using the residue test.

**C5 — accept (low added value).** All three scalar statements are correct:
- d = m: the bound yℓ < 4 and the identity 2j(q+2)(yℓ−1) + 2s = j(ℓ² + 4y²) give the contradiction.
- e = +1: u ∈ [1,c], u < 2y, and c·[bracket] = u(4y−u) < 2c/j force odd 2d.
- e = −1: the claim follows using x ≥ 0 and c ≤ q.

They are now superseded by C2. Brute force shows 0 violations.

**C6 — accept (dead end, correct).** Both witnesses satisfy every scalar hypothesis, including the Icc implication,
and the stated equations. The point is correct: orbit input (C2 and C3) is essential.

**C7 — accept.** With the compressed matrix of determinant ±V*:
- The disc is 4m²kV*² ≠ 0, so H ≠ 0 and the form can be normalised to H > 0.
- g_0 = gcd(g, m²) divides all of H, K and J.
- L = Hq − 2K + J satisfies qL = Hh² > 0.
- The chain q·a²·L = H(ah)² < Ht² = Kt < 2m(m+1)V*·q is valid, using J > 0, K > 0 and ah < t < q.

This is a correct generalisation of C3's L = 1 step. The Lean-implementation remarks are plausible but were not
checked.

**C8 — accept.** Reproduced exactly; see above. The script's scan with content removal is projectively equivalent to
the Lean scan. My literal scan agrees on test cases.

## Overall
**Accept.** C2 (with C1) and C3+C4 give complete elementary proofs closing the two targeted Lean leaves. No
overclaiming was found. The proofs are explicitly flagged as not Lean-checked. Suggested polish:
1. In C2, cite dossier §2(b) for t > a·h.
2. In C3, state explicitly that the interior has length n−2 ≥ 3, so C > 0 and U has positive entries.
