# B-chain report (round r01) — backward-chain integrality

Status: FINAL (round r01).

## 0. Conventions and indexing
Digits b_0 = a = floor(sqrt k), b_1 <= ... <= b_L < q, b_i = q for i >= N := L+1 (N = least tail index).
x_N = alpha = (q+S)/2, S^2 = D := q(q+4) = c^2 u (u squarefree). Word length L = N-1.
**Indexing remark.** Upstream R1 (`four_to_two`) excludes N <= 4, i.e. L <= 3. So L = 3 is *already* closed
upstream (R1 `trace_three` shows every L=3 solution of (i) is distinguished; `four_regular_impossible` kills (ii)).
The first new case is L = 4 (preperiod 5), then L = 5 (preperiod 6). (The target text's "L=3 gives preperiod 5" is off
by one.)

Matrices: J = [[1,1],[1,0]], M_x = [[x,x],[1,0]] (Moebius u -> x(1+1/u)).
T = T_L := J M_{b_1} ... M_{b_{L-1}} = [[al, be],[ga, de]] (T_1 = J). P' = b_1...b_{L-1}, P = P' b_L.
det T = (-1)^L P'. Write b := b_L, E := al de + be ga, K := ga b + 2 de, Lam := al b + 2 be.

Scripts (all in this folder, run as `py -X utf8 <script> ...`):
- `clean.py L BMAX [chk]`: enumerates all (i)-solutions with b_1..b_{L-1} <= BMAX (divisor sieve), optional direct
  check in Q(S) of N(2x_1+1)=1, and computes a0 (below).
- `branch.py L BMAX`, `other.py L BMAX`: split solutions into distinguished / other branch.
- `verify_sym.py`: sympy verification of every symbolic identity used below.


## 1. Summary of results

* **C1 (PROVED)** exact reformulation of (i) and (ii) in terms of the matrix T of the inner word, with a converse.
* **C2 (PROVED)** *Norm-one form of (i).* (i) holds iff a specific element
  eta = (E - q theta + theta omega)/P' of Q(omega) has norm 1, where omega = alpha_q = (q+S)/2 and theta = 2 be de / b_L.
* **C3 (PROVED)** *Unit branches.* eta = (1+omega)^n iff E = P'(A_n + q B_n) and theta = P' B_n, where
  (1+omega)^n = A_n + B_n omega. n = 1 is exactly the upstream "distinguished divisor" (H1). n = 2 is a second rigid
  branch: E/P' = q^2+3q+1 and b_L = 2 be de/((q+2)P'). If eta lies in Z[omega], then it is (1+omega)^n for some n >= 1.
* **C4 (PROVED)** closed forms of rho = k/a^2 for general theta and on the branches n = 1, 2 for both parities of L.
* **C5 (PROVED)** *H1 reduction (distinguished branch, every L).* Odd L: alpha_{L-1} divides j*b_1...b_{L-2}, where
  k = j^2 u. Even L (generalising upstream `bottom_dvd`): g_{L-1} divides a*b_2...b_{L-2}. So H1 holds whenever the
  part of the continuant coprime to the inner digits exceeds b_1 (even L) or (b_1+1)/sqrt2 (odd L). This closes infinite
  families for every L and reproves L = 3 and L = 4.
* **C6 (PROVED)** n = 2 branch for L = 4. The branch is equivalent to 2 A1 B1 = m q(q+3) with b_4 = 2 r A1(m+1)/(m(q+2)).
  (ii) forces gcd(m+1, q+1) | a, s(m+1) | a A1 (q+2), and q(q+4) | 4 a^2 r^2 A1^2.
* **C7 (PROVED, elementary)** u <= k < (b_1+1)^2, where u is the squarefree part of q(q+4). Also j < (b_1+1)/sqrt2.
* **C8 (COMPUTED)** Exhaustive sieve (no assumptions): every (i)-solution found is on a unit branch eta = (1+omega)^n
  with n <= 3, and none satisfies (ii). Coverage: L=3 with b<=30, L=4 with b<=40, L=5 with b<=14, L=6 with b<=8,
  L=7 with b<=6. Unit-branch search (n <= 8): L=4 with b<=150, L=5 <= 50, L=6 <= 22, L=7 <= 13, L=8 <= 9. Here
  "b <= B" bounds b_1..b_{L-1}. No (ii) hit. For L = 4 only n = 1 (52786) and n = 2 (exactly 2 words) occur.
* **C9 (CONJECTURED)** (A): every (i)-solution has eta in Z[omega], hence eta = (1+omega)^n. Without the ordering
  b_{L-1} <= b_L < q this is false (explicit counterexample), so a proof must use the ordering.
* **C10 (DEAD END)** "eta integral" cannot be proved by local (single-prime) valuation arguments on (i) alone. Pure size
  arguments do not exclude n >= 3 for L = 4. n = 3 does occur for L >= 5.

Indexing: L = N-1 is the length of the inner word b_1..b_L, where N is the least tail index. L <= 3 is upstream R1.
The new territory is L = 4 (preperiod 5) and beyond.

## 2. C1 — exact reformulation (PROVED)

Setting. k >= 2 nonsquare, a = floor(sqrt k), and digits b_i nondecreasing and positive (upstream `digit_pos`,
`digit_mono`). Suppose b_i = q for i >= N := L+1 and b_L < q, with L >= 1. Upstream (`periodic_fixed`, `fixed_quad`)
gives x_N = omega := (q+S)/2 with S^2 = D = q(q+4). Note omega^2 = q omega + q and omega' = q - omega = -q/omega, which
lies in (-1,0).

(a) Backward chain. From x_{i+1} = b_i/(x_i - b_i) we get x_i = b_i(1 + 1/x_{i+1}), which is the Moebius action of
M_{b_i}. Hence x_L = b(1+1/omega) = b omega/q, where b := b_L (using 1 + 1/omega = omega/q). Also
x_1 = M_{b_1}...M_{b_{L-1}}(x_L). Since sqrt k = a(1+1/x_1), we get z_1 := 1 + 1/x_1 = sqrt(k)/a = T(x_L), where
T = J M_{b_1}...M_{b_{L-1}} = [[al,be],[ga,de]] (T = J for L = 1). For L >= 2 all entries are positive. det T = (-1)^L P'.

(b) Trace condition. Q(omega) = Q(sqrt k), because x_N = omega is irrational and lies in Q(sqrt k). Let ' be the
nontrivial automorphism. Then (sqrt k)' = -sqrt k gives T(u1) + T(u2) = 0, where u1 = x_L and u2 = x_L' = b omega'/q.
Here u1 + u2 = b and u1 u2 = -b^2/q. Clearing denominators gives 2 al ga u1u2 + E(u1+u2) + 2 be de = 0, with
E := al de + be ga. That is
  (i)  q (E b + 2 be de) = 2 al ga b^2.
With K := ga b + 2 de and Lam := al b + 2 be we have the polynomial identity K Lam = al ga b^2 + 2(E b + 2 be de), so
(i) is equivalent to q K Lam = al ga b^2 (q+4).

(c) Radicand. z_1^2 = -T(u1)T(u2). Expanding and using (i) gives rho := k/a^2 = z_1^2 = al Lam/(ga K). Using (i) again,
  rho = al^2 b^2 (q+4)/(q K^2),   so   k = (a al b c/(q K))^2 u,   where D = c^2 u with u squarefree.
A rational r with r^2 u in Z is an integer: if a prime divides den(r), its square divides u. Hence
  (ii)  r = a al b c /(qK) is an integer, and 1 <= a <= b_1.
Here a <= b_1 because b_0 <= b_1. Moreover r = j, where k = j^2 u.

(d) Converse. Let a nondecreasing word with b_L < q satisfy (i), and let 1 <= a <= b_1 make a al b c/(qK) an integer.
Put k := a^2 rho. Then k is a positive integer. It is nonsquare because u >= 2, since D lies strictly between
(q+1)^2 and (q+2)^2. sqrt k = a z_1 > 0. The backward chain gives x_1 > b_1 >= a, so a < sqrt k < a+1. The forward
digits of sqrt k are then a, b_1, ..., b_L, q, q, ...: each x_{i+1} > b_{i+1} >= b_i makes x_i - b_i = b_i/x_{i+1}
lie in (0,1), and x_{L+1} = omega has constant digit q. So (i)+(ii) is necessary and sufficient. All identities are
checked symbolically in `verify_sym.py`.

## 3. C2 — norm-one form of (i) (PROVED)

Put p := P' = b_1...b_{L-1}, e := E and theta := 2 be de/b (a positive rational). Note
E^2 - p^2 = (al de + be ga)^2 - (al de - be ga)^2 = 4 al be ga de. Multiplying (i) by 2 be de/b^2 shows
  (i)  <=>  q theta (theta + e) = e^2 - p^2      (all steps reversible since b, be, de > 0).
Let xi := e - q theta + theta omega. Then N(xi) = (e - q theta)^2 + q(e - q theta)theta - q theta^2
= e^2 - q e theta - q theta^2, using N(A + B omega) = A^2 + qAB - qB^2. Hence
  (i)  <=>  N(xi) = p^2  <=>  eta := xi/p has norm 1.
Positivity: xi = e + theta(omega - q) > 0 because omega - q is in (0,1). xi' = e - theta omega satisfies
xi xi' = p^2 > 0, so xi' > 0, and xi - xi' = theta S > 0. Hence eta > 1 > eta' = 1/eta > 0.
Trace: Tr(eta) = (2e - q theta)/p = (E(q+2) - 2 al ga b)/P'. The second form uses (i). eta is an algebraic integer iff
this rational number is an integer.

## 4. C3 — unit branches (PROVED)

Write (1+omega)^n = A_n + B_n omega. The recursion is A_{n+1} = A_n + q B_n and B_{n+1} = A_n + (q+1) B_n, starting
from A_0 = 1, B_0 = 0. So n = 1 gives (1, 1), n = 2 gives (q+1, q+2), and n = 3 gives (q^2+3q+1, (q+1)(q+3)).

(a) Since eta = X + Y omega with Y = theta/P' and X = E/P' - qY, we have eta = (1+omega)^n iff
E = P'(A_n + q B_n) and theta = P' B_n. In that case b_L = 2 be de/(P' B_n). Conversely, if E/P' = A_n + q B_n for an
integer q and b_L := 2 be de/(P' B_n) is an integer with b_{L-1} <= b_L < q, then N(xi) = P'^2 N(1+omega)^n = P'^2.
So (i) holds.
* n = 1 is exactly the upstream "distinguished divisor" `δ t = G` of R1 (H1). There the matrix includes b_0 = m, so
  A = m al, B = m be, |AD-BC| = m P' and G = 2 m be de. The condition reads P' b_L = 2 be de, i.e. theta = P'. Then
  q = (E - P')/P', which is 2 be ga/P' for even L and 2 al de/P' for odd L.
* n = 2 (new, "second branch"): E/P' = q^2 + 3q + 1 and b_L = 2 be de/((q+2)P'). Equivalently
  be ga = P' q(q+3)/2 and al de = P'(q+1)(q+2)/2 for even L, with the two right sides swapped for odd L. For L = 4 the
  two known non-distinguished words of the dossier, (8,8,15,50) with q = 52 and (33,33,34,280) with q = 287, are
  exactly n = 2. So are all five non-distinguished L = 5 words with b <= 12.

(b) Units of Z[omega]. For q >= 3 the units greater than 1 of Z[omega] are exactly (1+omega)^n, n >= 1, and all have
norm +1. Proof: a unit epsilon = (x + yS)/2 > 1 has |epsilon'| < 1, so y = (epsilon - epsilon')/S > 0 and
x = epsilon + epsilon' > 0. Thus y >= 1 is an integer and x^2 = D y^2 +- 4, so epsilon grows strictly with y. For
y = 1: x^2 = D + 4 = (q+2)^2 gives 1+omega. x^2 = D - 4 is impossible since (q+1)^2 < D - 4 < (q+2)^2 for q >= 3.
Hence 1+omega is the fundamental unit. For q = 1 (D = 5) the fundamental unit is omega with N = -1, and the norm-1
units greater than 1 are omega^{2n} = (1+omega)^n. For q = 2, 1+omega = 2+sqrt3 is fundamental. So by C2:
**if eta is in Z[omega], then eta = (1+omega)^n for some n >= 1**. (eta > 1 by C2.)

## 5. C4 — the radicand on each branch (PROVED)

For general theta: (theta + al de)(theta + be ga) = theta(theta+e) + al be ga de = al be ga de (q+4)/q by (i). With
K = 2 de(be ga + theta)/theta and Lam = 2 be(al de + theta)/theta this gives
  rho = al be (al de + theta)/(ga de (be ga + theta)) = q(al de + theta)^2/(ga^2 de^2 (q+4))
      = (q+4) al^2 be^2/(q (be ga + theta)^2).
On the branches, with eps = (-1)^L = sign of det T:
| branch | rho = k/a^2 | (ii) <=> exists a <= b_1 with | integer identity |
|---|---|---|---|
| n=1, L even | (be/de)^2 (q+4)/q | q de \| a be c | q(k de^2 - a^2 be^2) = 4 a^2 be^2 |
| n=1, L odd | (be/de)^2 q/(q+4) | (q+4) de \| a be c | q(a^2 be^2 - k de^2) = 4 k de^2 |
| n=2, L even | (be/de)^2 (q+2)^2/(q(q+4)) | de c u \| a be (q+2) | q(q+4)(k de^2 - a^2 be^2) = 4 a^2 be^2 |
| n=2, L odd | (be/de)^2 q(q+4)/(q+2)^2 | (q+2) de \| a be c | (q+2)^2(a^2 be^2 - k de^2) = 4 a^2 be^2 |
(The divisibility column is "the integer j with k = j^2 u is a be Phi c/de"; the last column is rho multiplied out.)
In general, on branch n, sqrt(rho) = (be/de) S (A_n + qB_n + eps)/(q(A_n + (q+2)B_n - eps)).
Numerically verified on 4366 unit-branch solutions (`verify_branches.py`, L = 3..7).

## 6. C5 — H1 (distinguished branch) for every L: continuant divisibility (PROVED)

Notation: be = b_{L-1} al_{L-1} and de = b_{L-1} ga_{L-1}, where (al_j, ga_j) is the first column of T_j and T_L = T.
The recursion is v_j = b_{j-1} v_{j-1} + b_{j-2} v_{j-2}, with b_0 := 1, v_0 = (1,0) and v_1 = (1,1). Also
ga_j = b_1 g_j with g_2 = 1, g_3 = b_2 + 1, g_j = b_{j-1} g_{j-1} + b_{j-2} g_{j-2}. Put B'' = b_1...b_{L-2}.

*Odd L, n = 1.* From the table, k(q+4) de^2 = a^2 q be^2 with q = 2 al de/P'. Hence k de (al de + 2P') = a^2 al be^2.
Multiply by al and use al de + P' = be ga:
  k (be^2 ga^2 - P'^2) = a^2 al^2 be^2,   i.e.   k P'^2 = be^2 (k ga^2 - a^2 al^2).
So be^2 | k P'^2 = j^2 u P'^2 with u squarefree. Prime by prime, 2v(be) <= 2v(jP') + 1, so be | j P'. Hence
  **al_{L-1} | j * b_1...b_{L-2}**, with 1 <= j < (b_1+1)/sqrt2 (C7).
*Even L, n = 1* (the general form of upstream `bottom_dvd`). k q de^2 = a^2(q+4) be^2 with q = 2 be ga/P' gives
k ga de^2 = a^2 be (be ga + 2P'). Multiply by ga and use be ga + P' = al de: a^2 P'^2 = de^2 (a^2 al^2 - k ga^2). So
de | a P', i.e. **g_{L-1} | a * b_2...b_{L-2}** with a <= b_1.
*Consequences.* Let al° be the largest divisor of al_{L-1} coprime to B'', and g° the largest divisor of g_{L-1}
coprime to b_2...b_{L-2}. Then al° | j and g° | a. Hence H1 has no solution with (ii) whenever
al° >= (b_1+1)/sqrt2 (odd L) or g° > b_1 (even L). In particular this holds whenever
gcd(al_{L-1}, b_1...b_{L-2}) = 1 (odd L) or gcd(g_{L-1}, b_2...b_{L-2}) = 1 (even L), because al_{L-1} >= b_1 + 1 and
g_{L-1} >= b_2 + 1 > b_1. L = 3: al_2 = b_1+1 is coprime to B'' = b_1, which reproves Mapika/R1. L = 4: g_3 = b_2+1
is coprime to b_2, which reproves `regular_four_impossible`.
*Not sufficient alone*: for L = 5, 210 of the 2998 distinguished words with b <= 20 have al° small (e.g. prefix
(2,3,9): al_4 = 108 = 2^2 3^3). (ii) still fails there (a0 >= 4.5 b_1, `l5dist.py`), through the (q+4)-part of the
denominator. That is not proved here.

## 7. C6 — the n = 2 branch at L = 4 (PROVED)

Prefix (b_1,b_2,b_3) = (s,m,r) with s <= m <= r. Put A1 := sm+m+s = al_3 and B1 := r(m+1)+m = g_4. Then
al = rA1 + m(s+1), be = rA1, ga = sB1, de = sr(m+1), P' = smr, and the identity is al(m+1) - A1 B1 = m.
(a) Branch n = 2 at L = 4 holds iff, for some integer q,
    2 A1 B1 = m q (q+3)   and   b_4 = 2 r A1 (m+1)/(m(q+2)) is an integer with r <= b_4 < q.
(By the identity, the companion relation 2 al (m+1) = m(q+1)(q+2) is automatic, and E/P' = q^2+3q+1.)
(b) If moreover (ii) holds with a <= s, then
  * Z := a A1 (q+2)/(s(m+1)) satisfies Z^2 = k q(q+4), so Z is an integer: s(m+1) | a A1 (q+2).
  * (m+1) | (q+1)(q+2), and d1 := gcd(m+1, q+1) divides a. Proof: gcd(A1, m+1) = 1 since A1 = s(m+1)+m. A prime
    l | d1 does not divide q+2, so v_l(m+1) <= v_l(a).
  * q(q+4) | 4 a^2 r^2 A1^2, from the n=2 identity in C4. Odd primes dividing both q+4 and A1 divide both m and s
    (mod l: 2 A1 B1 = 4m).
  Hence for every odd prime l not dividing r*A1, l^{ceil(v_l(q(q+4))/2)} divides a. Since a <= s, the product of
  these prime powers must be <= s.
Both known L = 4 solutions on this branch fail (ii) already by C7: for (8,8,15,50), q = 52, u = 182 > 81; for
(33,33,34,280), q = 287, u = 83517 > 34^2. A complete proof that (ii) fails on the whole n = 2, L = 4 branch was
**not** obtained.

## 8. C7 — elementary bounds (PROVED)
k = j^2 u >= u and k < (a+1)^2 <= (b_1+1)^2, so u <= b_1^2 + 2b_1. Also u >= 2 because D is not a square, so
j < (b_1+1)/sqrt2. In data this bound alone kills 391 of the 395 L = 4 (i)-solutions with b <= 16 and every
non-distinguished L = 4 solution found (`ubound.py`).

## 9. C8 — computations (COMPUTED)
All arithmetic is exact (Python integers/Fraction; sympy only for factorisation and divisors).
* Full divisor sieve (`clean.py`/`other.py`/`units.py`, no assumption on eta). It finds all b_L for each prefix, since
  W = E b_L + 2 be de must divide 2 al ga (2 be de)^2. Each solution is checked directly in Q(S) (`chain_check`).
  - L=3, b<=30: 465 solutions, all n=1 (agrees with R1 `trace_three`). The earlier run `L3_60.txt` (b<=60, 1830
    solutions) also has no (ii).
  - L=4, b<=40: 2972 solutions = 2970 (n=1) + 2 (n=2). `py -X utf8 other.py 4 40` prints the 2 non-distinguished
    ones. Their count equals the unit-branch count of `branchsearch.py 4 40`, so all 2972 are unit branches.
  - L=5, b<=14: 1067 = {n=1: 1060, n=2: 7}. L=6, b<=8: 498 = {1: 495, 2: 3}. L=7, b<=6: 354 = {1: 348, 2: 4, 3: 2}.
    Command: `py -X utf8 units.py L B` (outputs `units_L*_*.txt`).
  - None satisfies (ii).
* Unit-branch search (`py -X utf8 branchsearch.py L B 8`, n <= 8; outputs `bs_L*_*.txt`):
  - L=4, b<=150: {n=1: 52786, n=2: 2}. The only n=2 words are (8,8,15,50) with q=52 and (33,33,34,280) with q=287.
  - L=5, b<=50: {1: 44423, 2: 24, 3: 1}. The n=3 word is (8,12,15,20,42) with q=43.
  - L=6, b<=22: {1: 15755, 2: 24, 3: 1}. L=7, b<=13: {1: 6651, 2: 17, 3: 2}. L=8, b<=9: {1: 3160, 2: 23, 3: 2}.
  - (ii)-hits: none. The minimal a satisfying the divisibility always exceeds b_1.
* Formula checks: `verify_sym.py` (symbolic) and `verify_branches.py` (4366 solutions).

## 10. C9 — conjecture (A) and the resulting classification (CONJECTURED)
(A) For every nondecreasing word b_1 <= ... <= b_L < q satisfying (i), eta lies in Z[omega]; equivalently
P' | E(q+2) - 2 al ga b_L together with integrality of theta/P'. By C3(b), eta = (1+omega)^n.
Evidence: every one of the >5,000 sieve solutions above. The ordering is essential. The unordered prefix (8,3,1) with
b_4 = 21 and q = 36 satisfies (i), but Tr(eta) = 506/3 (`Atest.py`).
Consequence if true: Sykora's conjecture reduces to showing that (ii) fails on each unit branch n >= 1 (C4 table and
its analogues for n >= 3). For L = 4 the data suggest only n in {1,2}. n = 1 is upstream, so L = 4 (preperiod 5) would
reduce to the n = 2 family C6(a).

## 11. C10 — dead ends (DEAD END)
* Local proof of (A). For L = 4 with E/P' = N0/m' and m' > 1, analysing (i) at a prime l | m' gives v_l(q) = 0,
  l does not divide b_4(b_4+1), v_l(den(theta/P')) = v_l(m'), and D is a square mod l. All of these hold in the
  unordered counterexample of C9. So (A) cannot follow from prime-by-prime valuations of (i). It needs the archimedean
  ordering b_{L-1} <= b_L < q.
* Size alone does not bound n. For L = 4 on branch n = 3, the inequalities r <= b_4 < q leave the region
  m <= q <= ~sqrt2 m open, so n = 3 must be excluded arithmetically (none occurs for b <= 150). For L >= 5, n = 3 does
  occur.
* Continuant coprimality alone does not settle H1 for odd L >= 5 (C5, last paragraph).

## 12. Scripts
`clean.py` (sieve + (ii) test), `other.py`, `branch.py`, `units.py`, `branchsearch.py` + `branchsearch_lib.py`,
`verify_sym.py`, `verify_branches.py`, `ubound.py`, `dist_test.py`, `l5dist.py`, `lam.py`, `Atest.py`, `ytest.py`,
`etatest.py`, and the older `bchain_enum.py`. Run them from this folder.

