# Referee report v1 on r11/A-rigidity-long (adversarial, cross-family)

Referee files: `rounds\r11\A-rigidity-long\referee_v1\` (`sym_ref.py`, `second_branch.py`, `alltail.py`, `out_*.txt`).
All checks use exact integers, `Fraction` or SymPy.

## Reruns of the author's scripts

* `py -X utf8 symbolic.py` → `symbolic identities: 74` (passes).
* `py -X utf8 boxes.py` → reproduces the C9 table exactly
  (n=3: 266 first; n=4: 166 first, 2 second; n=5: 57/10/1; n=6: 13/7/0; n=7: 2/5/2; n=8: 0/10/1), no assertion failure,
  so no radicand hit in those boxes.

## Independent checks (COMPUTED)

1. `py -X utf8 sym_ref.py` (34 independent SymPy identities, own register code): C1 identities
   (AD+BC+2BD = e(Lt+N), L²−H² = 4XY(Xe+U)(Ye+V), the terminal equation equivalence, Pell form of r);
   C3 identities 1 = K(R−y)+Sy and (K−S)²−g² = x(KS−u) modulo the defining relation;
   the C6 distinguished ratio X(XV*+2b)/(a²(b+1)²V*) and its value 1 at b = −1; K = 2(a+1)(b+1)−1, K+T−1 = 2XV*/b;
   the sign σ = (YU−XV)/H = (−1)^n for prefixes of length 2, 3, 4; the C7 ratio formula for those prefixes;
   all C8 length-five quantities (K, K+1 = 2XV/H, V, F, E, P), the second-branch fraction x(x+4)/(x+2)²,
   the NB19 matrix identification [[1,0],[1,1]]∏[[z,z],[1,0]] = [[Y,V],[X,U]], WP−XS = p, and the distinguished
   length-5 ratio = (eX+U)X²/[Y(X(eY+V)+H)].
2. `py -X utf8 second_branch.py 250`: all a ≤ b ≤ e ≤ 250 with 2XV*/b = x(x+3), t = 2eX(b+1)/(b(x+2)) integral,
   e ≤ t < x: exactly (8,8,15,50;52) and (33,33,34,280;287). Ratio 225/182 (x even, strict gap 6400 > 2160) and
   50575/47724 with x = 287 odd. C2's normalized data (2700, 161, 2861, 1, 54, 52, 53) recomputed by hand: correct.
3. `py -X utf8 -u alltail.py n cap`: for every nondecreasing prefix (d_0..d_{n-2}) ≤ cap it enumerates **all** last digits
   t (no upper bound on t) using Lt+N | (L²−H²)N², which follows from the C1 equation (mod Lt+N one has L²t² ≡ N²).
   For every integral x > t it asserts R > 0, the Pell identity, t > ue (C3), the C5 alternative whenever C5's hypotheses
   hold, and tests every 1 ≤ m ≤ d_0 for the radicand divisibility. Results (filled in below).

| n | prefix cap | integral x > t (all t) | R = 1 | R = x+1 | other R > 1 | R < 1 | C5-hyp cases | radicand hits |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 36 | 2388 | 2386 | 2 | 0 | 0 | 2388 | 0 |
| 5 | 18 | 2237 | 2229 | 8 | 0 | 0 | 616 | 0 |
| 6 | 14 | 3339 | 3328 | 11 | 0 | 0 | 128 | 0 |
| 7 | 9 | 1613 | 1605 | 6 | 2 | 0 | 2 | 0 |
| 8 | 7 | 1093 | 1082 | 10 | 1 | 0 | 0 | 0 |

The n = 4 non-distinguished solutions are exactly (8,8,15,50;52) and (33,33,34,280;287), now with t unbounded. The
"other" words, e.g. (3,3,4,4,4,5,30;34) and (1,1,2,4,4,4,5,30;34) with R = 1259, lie outside C5's hypotheses.
No assertion (C1 Pell, C3 t > ue, C5 alternative) failed. Larger runs (n = 4 cap 60, n = 5 cap 26) were stopped
after 20 minutes by me (own PIDs) and are not claimed.
4. `interval.py`: 1 < A/C, (A+2B)/(C+2D) < 1 + 1/d₀ on all 13,629 words of lengths 3–6 in small boxes (supports the
   C8 step m² < k < (m+1)², which I also prove below).

## Claim-by-claim

### C1 — accept
Checked line by line. With (U,V₀,V,W₀) the registers after n−2 steps, the two last steps give
A = (Xe+U)t, B = Xe, C = (Ye+V)t, D = Ye; AD+BC+2BD = e(Lt+N); L²−H² = 4XY(Xe+U)(Ye+V); multiplying the H2
terminal equation x(AD+BC+2BD) = 2AC (x = 2h) by 2XY gives N(Lt+N)x = (L²−H²)t². With t = cp, N = cq coprime,
gcd(p, q(Lp+q)) = 1 so p² | x; r = L − pqz satisfies r² − H² = qz(q − pr), Lr = H² + q²z > 0 and r ≡ K₀ (mod q).
All verified symbolically. This is the correct analogue of the upstream terminal equation (task item 1): L ↦ N+K₀,
the "1" ↦ H², and the congruence target 2a+1 ↦ K₀. Elementary, but correct and new as a general-length statement.

### C2 — accept (as a DEAD END)
The witness (8,8,15,50; x = 52) is a genuine integer terminal solution, monotone, even x, strict gap A−C = 6400 > 2D = 2160,
and after dividing by H = 64 the data N' = 2700, K' = 161, p' = 1, q' = 54, z' = 52, r' = 53 satisfy the Pell identity,
the congruence r' ≡ K' (mod q'), q'+r' ≤ K' and N' < p'r'² (2700 < 2809). So the upstream squeeze (which ends in
N < pr² ≤ 2a² ) has no analogue: the size bound N ≤ (const)·K'² that powered the length-3 proof is false at length 4.
The report correctly notes this is not an H2 counterexample (ratio 225/182, 182 ∤ m² for m ≤ 8).

### C3 — accept
Verified every step: PM = K²−1; P = K+F+2V₀W₀/H; F = (I(I'+J')+I'(I+J))/H₀ > 1 (needs I,I' > 0, true when there is
at least one digit before b, i.e. n ≥ 4); I ≥ J, I' ≥ J' and P₀ ≤ 2F (difference II' − JJ' ≥ 0); R = K − gy (since
pqz = Nx/t); R² − 1 = xy(y−R); R/y > 1 − 1/x; t = eP(g+R/y)/K > e(1+F/K)(u−1/x) ≥ ue, the last step being
F(ux−1) ≥ K, which follows from K ≤ (2b+1)F and ux ≥ 2(e+1) ≥ 2b+2. The identities for S and the monic quadratics
(dS root of Z² − (x+2)dK Z + (dK)² + d²(x+gt), vR root of R² − (x+2)(K+T)R + (K+T)² + x) were checked.
`alltail.py` asserts t > ue on every solution found with unbounded t. Hypotheses (n ≥ 4, monotone, integer x > t)
are stated.

### C4 — accept
A long but complete argument; I checked each inequality.
* Setup: s = H₀, B* = 2(I+J)(I'+J'), f = sF integers; j = sS and w = bsR integral because d | s and v | bs;
  I, I' ≥ s by induction; F > 2s since J ≥ 1; B* ≥ 2s²; K > 2bs; KR > 2 since w ≥ 1.
* Polynomial test: correct (polynomial part lies in a fixed lattice on (1/s)ℤ, proper part → 0).
* Fixed (S,u): x = ((K−S)²−g²)/(KS−u); numerator·S² at K = u/S equals (S²−1)(S²−u²) (checked). Exceptions S = 1
  (x = K+u−2, e has a pole at K = 1/u with nonzero numerator (1/u−F)(1/u−1)) and S = u (pole at K = 1, numerator
  (1−F)(2/u−u−1) ≠ 0) are right.
* Fixed (S,W≠0): t ≡ K/S − 1 mod D = SK² − WK − S; the remainder of (K−F)(K−S)/S mod D is
  ((W−S(F+S))K + FS² + S)/S², whose constant term is positive, so e is not a polynomial. Correct.
* R > 1: S = K(1−R/y) + 1/y < K/x + u/K < P₀ + F + 1; the dichotomy u ≤ K/(2s) ⇒ u < 2s(P₀+F) (uses x ≥ u(e+1) and
  b ≤ e), else 0 < W < K²/x < 2s(P₀+F). Correct.
* R < 1: 1/R is a strict weighted average of K and S; y > R/2; T = (S−R)(KR−1)/(1−SR) < K/(1−SR); T > bK gives
  0 < c = bs² − jw < s². The congruence chain D | c(bκ−w) ⇒ D | c(b²s²−w²) ⇒ D | cw²Z ⇒ D | c³Z is correct
  (the last step multiplies by (κ−j)² and uses w(κ−j) ≡ c). Size bounds for Z ≠ 0, b ≥ 2 (|W| < 4S(P₀+F)) and b = 1
  are correct.
* Z = 0: w = sβ ≤ s (β ≤ 1 because F+1 = 2max((I+J)I',(I'+J')I)/s ≤ P₀); the e-formula cancels the factor (b+β),
  leaving a pole at b = −α unless c = 4swF/(F²−1); this is excluded since F = p/q with p > 2sq gives
  p²−q² > 4s² ≥ 4sw while p²−q² | 4sw. Correct.
The result (fixed nonempty prefix ⇒ finitely many nondecreasing (b,e,t) with integral x > t and R ≠ 1, no radicand
used) is new: NB11 is the distinguished (R = 1) branch with (ii), NB22 fixes different data. Effective but impractical.

### C5 — accept
Checked completely. R < 1 is impossible because 1 − SR ≥ 1/v (S ∈ ℤ, vR ∈ ℤ) gives T < Kv ≤ Ke < eP = T.
R = 1 ⇒ y = 1. For R > 1: S ≤ e+1 ≤ t; B' = (x+2)S − K is the Vieta partner (KB' = S² + ut + g, so B' ∈ ℤ_{>0}),
(S−B')² − g² = x(SB' − u). SB' > u ⇒ x ≤ l + g with l < t (both orientations checked, using K ≥ u+1 and t > g):
contradiction. SB' < u ⇒ g ≥ e+2, then S ≥ 2 contradicts K ≤ 2(e+1)²−1 and S = 1 forces t = B'−1 < g, contradicting
t > ue ≥ g+1. So SB' = u, {S,B'} = {1,u}. S = 1 gives K = t+1 and 0 < M − ue = Mg/(uK−1) < 1 (uses M ≤ t, M ∈ ℤ
since F ∈ ℤ): contradiction. S = u gives K+1 = u(x+2), y = x+2, R = x+1. `alltail.py` confirms the alternative on all
solutions satisfying the hypotheses (with unbounded t). Implicit hypotheses n ≥ 4 and monotone are inherited from C3
and are satisfied in H2.

### C6 — accept
At n = 4: K = 2(a+1)(b+1) − 1, F = 2a+1, P = 2X(b+1)/b, so v | b ≤ e and K ≤ 2(e+1)²−1: C5 applies.
Distinguished branch (t = T): ratio = X(XV*+2b)/(a²(b+1)²V*) (checked), numerator ≡ 1 (mod b+1), so
C(C+2D) | m²A(A+2B) forces (b+1)² | m², impossible for 0 < m ≤ a ≤ b. Second branch: K+T = x²+3x+1 gives
2XV*/b = x(x+3) and t = 2eX(b+1)/(b(x+2)), which are exactly the two equations used in the r01 B-chain referee's
"C6's second branch is exhausted" (with (s,m,r,t,q) = (a,b,e,t,x)). I re-derived that classification step by step
(zt = 2U − H, rz² = 2(s+1)m − H + d with d = sH/U a positive integer, l = dm/s, z² ≤ 2s, l < 3, (d,l) ∈ {(1,1),(2,2)},
z | 18 or z | 16; table recomputed): it uses only positivity, s ≤ m ≤ r and t < q, all available in H2 — no radicand or
orbit. Brute force (`second_branch.py 250`) agrees: only (8,8,15,50;52) and (33,33,34,280;287). The first fails the
radicand (182 ∤ m², m ≤ 8), the second has odd x so no h exists. Hence H2 holds at n = 4.
Novelty: for genuine orbits, onset N = 5 was already excluded (NB20 + NB6–8), but H2 is a purely arithmetic Lean
statement and the existing route would need an orbit-converse argument; C5 + C6 give a short, fully arithmetic proof of
the exact Lean H2 at n = 4, well suited to Lean (Nat/Int identities, one congruence modulo b+1, and the finite
second-branch classification). New and nontrivial.
Minor remark (no effect on correctness): C6 cites NB6–8 for the classification; the cited proof lives in the referee
file rounds/r01/B-chain/referee_v1.md, not in the original report, and a Lean port must re-prove it (about a page).

### C7 — accept
R < 1: e < dv (1 − SR ≥ 1/(dv), eK < T < K/(1−SR)). R > 1: S ≥ 1/d, W ≥ 1/d², (u − 1/d²)(W − 1/d²) ≥ 0 gives
uW ≥ (dK−1)/d⁴, and (e+1)uW ≤ xW < (K−S)² ≤ (K−1/d)², hence e+1 < d²(dK−1). R = 1: d = 1, the ratio collapses to
(X/Y)²((x+4)/x)^σ, and 1 ≤ |kY² − m²X²| ≤ 4m²X²/x with x > 2eXY/H gives e < 2a²XH/Y. The final corollary uses
v | H, H < K/2 (K₀ = XV + YU > 2H² since U, V ≥ H, X > U), Y ≥ H, X < K: all correct. Implicit hypotheses n ≥ 4,
monotone (needed for x ≥ u(e+1) and U, V ≥ H); the statement "any terminal word" should say so.

### C8 — minor (correct; one terse step filled in by the referee)
Checked: K = 2X₀+1+2X₀(l+1)b/l is integral iff l | 2ab; F = 2X₀+1, E = 2(a+1)l integral, so v | b. On R = x+1,
σ = −1, ratio = (X/Y)²x(x+4)/(x+2)², so (x+2)² | 4m²X², x+2 | 2mX, and x+2 = 2XV/(Hu) gives V | muH, i.e.
l+1 | mu; then (l+1)² ≤ a²u² < a²(K+1)/(e+1) (u²(e+1) ≤ ux < K+1), contradicting the hypothesis. On R = 1,
the reduction to NB19 (r06 test1 C1–C2) is valid: I verified the matrix identification, WP − XS = p, and that the
length-5 distinguished ratio is NB19's k/a² expression; NB19's C1 derivation of the norm form and of z ∈ ℤ, and C2
(middle digit l | z, but 0 < z < j ≤ m ≤ a ≤ l) are purely arithmetic and need only k = j²u with u > 1 squarefree and
j ≤ a. The report's justification of m² < k < (m+1)² is terse; a complete version: (A,B) and (C,D) obey the same linear
recurrence, (A−C, B−D) starts at (0,1) after the first digit while (C,D) = a·(the (1,0)-solution); the recurrence is
monotone componentwise and strictly so after two steps, so 1 < A/C, (A+2B)/(C+2D) < 1 + 1/a, and m ≤ a gives
m² < k < (m+1)². Families verified. Correct; the family is narrow (all three side conditions), but new.

### C9 — accept (COMPUTED)
Both scripts rerun with identical output. Coverage caveat (acknowledged by the author): t ≤ 500 boxes miss most
solutions; my unbounded-t enumeration finds many more R = 1 solutions (e.g. n = 7, cap 9: 1605 vs 2) and still no
radicand hit and no violation of C3/C5.

## Overall
No errors found. The main new results are C5 (two-step terminal alternative under integrality/size hypotheses) and its
application C6, which proves the Lean hypothesis H2 at n = 4 by a purely arithmetic route; C4 (effective finiteness of
non-distinguished extensions of a fixed prefix) and C7/C8 (infinite families) are correct and new. H2 for n ≥ 5 and
the conjecture remain open. **Overall verdict: accept.**
