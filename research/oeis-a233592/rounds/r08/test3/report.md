# r08 test3: H5, one inequality on the ρ=2 section (deep researcher report)

Scripts in this folder:
- `rho2enum.py`: exhaustive enumerator, complete in t via Mapika's divisor bound W | H·G0².
- `verify_identities.py`: exact checks of every closed form below, on all enumerated nodes.
- `factors.py`: factor-split diagnostics.
- `out_L*_*.txt`: raw outputs.
- `nodes_L*_*.json`: node lists.

All arithmetic is exact (integers or `Fraction`). For 400 nodes per run, nodes were cross-checked by direct computation
in Q(√(q²+4q)): Tr(1/x_1) = −2, floors equal the digits, and the chain returns to α_q.

## Notation
- Word: w = (b_1 ≤ … ≤ b_m, t), with L = m+1 ≥ 2, t = b_L and tail q > t.
- α = α_q, so α² = q(α+1). The last pre-tail value is x_L = t(1+1/α) = tα/q.
- Fold matrix: N = [[A,B],[C,D]] = [[1,0],[1,1]]·∏_{i≤m}[[b_i,b_i],[1,0]].
- F = tA+2B, G = tC+2D, W = t(AD+BC)+2BD, P_m = b_1⋯b_m.
- Continuants: A_0 = C_0 = 1, A_1 = b_1, C_1 = b_1+1, and v_k = b_k v_{k−1} + b_{k−1} v_{k−2}. Then A = A_m, C = C_m,
  B = b_m A_{m−1}, D = b_m C_{m−1}.
- z := 1 + 1/x_1 = x_0/b_0. Write R = −N(x_1) = Tr(x_1)/2 = n/d in lowest terms.
- δ := the least a ≥ 1 with n | a².

## PROVED

**P1 (the ρ=2 section is exactly the set of nondecreasing words).**
Take any nondecreasing word with b_L ≤ q and run the backward map x_i = b_i(1+1/x_{i+1}) from α. Every floor is
automatically correct. Proof: x_{i+1} > b_{i+1} ≥ b_i gives x_i ∈ (b_i, b_i+1), by induction from α > q ≥ b_L.
So the H5 "first lemma" is a statement about all such words.

**P2 (forced q and closed forms).** Tr(z) = 0 ⟺ qW = 2ACt². This was checked symbolically: Tr((Cx_L+D)(Ax_L'+B))·q
equals qW − 2ACt². Hence:
- (I1) qFG = (q+4)ACt², because FG = ACt² + 2W.
- (I2) AG − CF = 2·det N = 2(−1)^m P_m.
- (I3) z² = CG/(AF) = C²t²(q+4)/(qF²). Equivalently z = (Ct/F)·√((q+4)/q) and k = a²·(Ct/F)²·(q+4)/q.
  Symbolically, (C²t² − qCDt − qD²)·AF − CG·(qB² + qABt − A²t²) = −(ACt+AD+BC)(qW − 2ACt²).
- n = num R = AF/gcd(AF, CG), since z² = (n+d)/n.

**P3 (exact reduction; the strategy's elementary forms, corrected and sharpened).**
- A real start x_0 = √k, k = a²+g with 1 ≤ g ≤ 2a, has x_1 = a(a+√k)/g. So R = a²/g and x_1 = 1/(z−1) with z = √k/a.
- (ii) ⟺ n | a² and a < x_1. Equivalently δ(z−1) < 1, i.e. δ²(n+d) < (δ+1)²n. This is because if δ fails then every
  multiple of δ fails.
- Hence the conjecture is equivalent to: δ(z−1) ≥ 1 at every node of length L ≥ 2.
  - Sufficient: n > b_1² (strategy H5), since (ii) gives n ≤ a² ≤ b_1² (b_0 ≤ b_1).
  - Also sufficient: d ≥ 2b_1. Proof: d | g ≤ 2a ≤ 2b_1. If d = 2b_1, then g = 2a, a = b_1 and gcd(a², g) = 1, which forces
    b_1 = 1. So (ii) gives d ≤ 2b_1 − 1 when b_1 ≥ 2. The case b_1 = 1 is NB12.
  - This is shorter than the strategy's d ≤ 2·sq(n) argument.

**P4 (ρ_2 parametrisation).** Let ρ_2 = 1 + e/v in lowest terms (v > 0) and b = b_1. Then:
- Tr(z) = 0 ⟺ ν_2 = 2b/(1 − (2b+1)e/v).
- x_2 is a root of (v−(2b+1)e)X² − 2b(v+e)X − 2bv. Its discriminant is 4b(v−e)((b+2)v−be).
- R = b(v−e)/(2v), so k = a²((b+2)v−be)/(b(v−e)).
- Since gcd(2v, b(v−e)) ≤ 4·gcd(v,b), (ii) gives v = den ρ_2 < 4b·gcd(v,b) ≤ 4b².
- e = 0 is exactly the good case, with x_2 = α_{2b}.
- Verified on 3000 nodes.

**P5 (R1 → R2 link, every branch).** Let ψ = Ct/F = ψ_n/ψ_d and h = gcd(q, q+4). Then (ii) implies
(ψ_d/gcd(ψ_d, a))² | (q+4)/h and (q/h) | a²ψ_n². So q+4 carries a square divisor at least
(F/(b_1·gcd(F, Ct)))². Also j = acψ/q in R2's notation, where sq = aψ.

**P6 (distinguished branch closed forms).** Suppose tP_m = 2BD, i.e. t = 2b_m A_{m−1}C_{m−1}/P_{m−1}. Then:
- q = 2A_m C_{m−1}/P_{m−1} (m odd), or 2A_{m−1}C_m/P_{m−1} (m even).
- z² = (C_{m−1}/A_{m−1})²·((q+4)/q)^{±1}, with + for m odd and − for m even.
- So on this branch (ii) reads A_{m−1}²q | a²C_{m−1}²(q+4) (m odd), or A_{m−1}²(q+4) | a²C_{m−1}²q (m even).
- For m odd, kq = M²(q+4) with M = aC_{m−1}/A_{m−1} ∈ (a, a+1), a non-integer. That is exactly the R2/square_ratio
  situation.
- Proof: use A_m C_{m−1} − A_{m−1}C_m = (−1)^m P_{m−1}. Checked exactly on 20155 nodes.

**P7 (strong lemma at L = 3, distinguished family).** Take prefix (b, c) with b ≤ c, t = 2c(b+1), q = 2K and
K = bc+b+c. Then z² = (b+1)²K/(b²(K+2)), and n > b² (so (ii) fails).

Proof:
- K+2 = (b+1)(c+1)+1, so gcd(K+2, b+1) = 1. Also gcd(b, b+1) = 1.
- So gcd(b²(K+2), (b+1)²K) = gcd(b²(K+2), K) ≤ gcd(b², K)·gcd(K+2, 2).
- K ≥ b²+2b > b², so gcd(b², K) is a proper divisor of K, hence at most K/2.
- So the gcd is at most K < K+2, and n = b²(K+2)/gcd > b². ∎
- Tight instance: (2,2,12), q = 16, n = 5 > 4.

This is only a template, because L = 3 (N = 4) is already covered by upstream four_to_two. Completeness of the family
at L = 3 is only COMPUTED (C2 below).

## COMPUTED (exact)
- **C1.** Results by length:

  | L | digit range | nodes | min n/b_1² | min δ/b_1 |
  |---|---|---|---|---|
  | 2 | b ≤ 300 | 0 (cf. NB8) | – | – |
  | 3 | b_2 ≤ 150 | 11325 | 5/4 at (2,2,12;16) | 5/2 |
  | 4 | ≤ 40 | 2972 | 9/4 at (2,2,2,48;64) | 3/2 at the same node |
  | 5 | ≤ 18 | 2237 | 275/49 at (7,9,9,10,132;143) | 9/2 |
  | 6 | ≤ 11 | 1470 | 121/4 at (2,2,2,2,2,660;900) | 11/2 |
  | 7 | ≤ 8 | 1009 | 19 at (3,3,4,4,4,5,30;34) | 19 |

  Across all runs there were 0 violations of each of: n > b_1², d ≥ 2b_1, δ > b_1, and "(ii) fails". d = 2b_1 is
  attained at (2,2,12).
- **C2.** At L = 3 every prefix (b, c) with c ≤ 150 has exactly one node, the distinguished t = 2c(b+1).
- **C3.** 20155 of the 20180 nodes are distinguished. The 25 exceptions all satisfy n/b_1² ≥ 91/32 (listed in the
  session log). Examples: (8,8,15,50;52), (33,33,34,280;287), (7,9,9,10,132;143) and (2,2,6,15,50;52).
- **C4.** The margin grows with L: at L = 5, 6, 7 the minimum of n/b_1² is ≥ 5.6, ≥ 30 and ≥ 19 (in the ranges
  scanned).

## CONJECTURED
- **H5 strong lemma.** For L ≥ 3 and b_1 ≥ 2, num R > b_1². Equivalently (up to the d = 2b_1 edge),
  den R ≥ 2b_1. It is supported by C1. It is tight in the den form at (2,2,12).

## DEAD_END / failure analysis
- **D1.** "num R has a prime factor > 2R" (H10) is false. There are 1322 failures at L = 3 (≤150) and 336 at
  L = 4 (≤40), e.g. (2,4,24;28) with R = 32/31. So no single large prime drives the inequality.
- **D2.** Neither factor works by itself:
  - A/gcd(A, CG) ≤ b_1² holds at all b_1 ≥ 2 nodes for L = 3 and L = 5, and at 136/288, 107/994 and 533/550 of them
    for L = 4, 6 and 7.
  - F/gcd(F, CG) ≤ b_1² happens 23 times at L = 3 and once at L = 4, e.g. (8,8,15,50).

  So the inequality needs both factors together.
- **D3 (honest status).** The H5 inequality is a clean, exact sufficient condition (P3). But proving it means showing
  gcd(AF, CG) < AF/b_1², i.e. ruling out near-total cancellation.
  - gcd(A, C) | P_m and gcd(F, G) | gcd(t,2)·P_m are controlled.
  - The cross terms gcd(A, G) and gcd(F, C) are not controlled. They are exactly the digit-prime/high-prime-power
    obstruction met in rounds 3–7. P5 shows that this obstruction is the R2 square-factor obstruction in disguise.
  - No argument uniform in L was found.
  - An attempted "smoothness" corollary on the distinguished branch was wrong and is withdrawn: gcd(A_m, C_{m−1})
    need not divide P_{m−1}. Counterexample: (1,1,1,12;18), where 3 divides both A_3 and C_2.

  The strategy therefore yields a reformulation plus P6/P7, not a proof of any open board step.
