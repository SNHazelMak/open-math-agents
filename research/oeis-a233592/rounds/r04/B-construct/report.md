# B-construct report (round r04) — counterexample construction, and the wall

Status: FINAL (round r04).

## Summary
No counterexample was constructed. All construction routes suggested (unit branches n = 2, 3, ...; the non-unit
branch; q with a large square factor; Pell-type q) were parametrised exactly and searched; every exact search is
negative, and the reasons are identified:
* C1: (i) and (ii) collapse to one rational lambda = (2 ga t - q de)/be: (ii) <=> num(lambda/c) <= b_1.
* C2: closed form lambda = (de/be)(tau_n - 2 eps)/B_n on every unit branch, via integers U_n, V_n.
* C3 (Theorem K): when n = L (mod 2), every odd prime p | q+4 not dividing b_1...b_{L-1} forces
  p^ceil(v_p(q+4)/2) | a. This alone kills 9965/9985 distinguished L = 5 words and all 1605 at L = 7 in the boxes.
* C4 (Theorem G): two exact norm identities on every unit branch, generalising r01 B-chain C5 to all n.
* C6, C7: b_1 <= 2 is the good case; forward exact scan of all k < 10^6 to digit 10^25 finds no late hit.
* C8, C9: a complete generator of the unit branches from the first L-2 digits; no (ii)-hit.
* C10: on the relaxed n = 2 problem the only failing condition is integrality of b_{L-1}; 337 relaxed hits are
  ghosts of good cases (provably never integral), 49 are genuine near misses (e.g. k = 21, orbit 4,6,6,6,12,13,...
  vs the relaxed word (6,6,6, 51/4, 102; q = 108)).
* C11: no ordered non-unit (i)-solution in extended boxes (L = 5..8).
* C12: the wall theorem (necessary conditions W1-W4); DE1-DE4: what does not work and why.
In lambda language the NB9 constraint w > 169j/50 reads lambda < q + 2 - 169/50 = q - 69/50 (w = j(q + 2 - lambda)),
and N >= 7 means L >= 6; L = 5 data are included only as diagnostics.

Indexing as in rounds/r01/B-chain/report.md: b_0 = a = floor(sqrt k), inner word b_1 <= ... <= b_L < q,
tail b_i = q for i >= N = L+1. omega = (q+S)/2, S^2 = q(q+4) = c^2 u (u squarefree), k = j^2 u, 0 < j < c.
Upstream R1 closes L <= 3.

Scripts live in this folder; run as `py -X utf8 <script>` from this folder.

## C1 (PROVED). The lambda-criterion: a one-line form of (i) and (ii)

Let b_1 <= ... <= b_L = t < q be positive integers (L >= 1), M_b = [[b,b],[1,0]],
W' = M_{b_1} ... M_{b_L} = [[w11,w12],[w21,w22]], and x_1 := W'(omega) (the backward chain value; for an actual
radicand this is the complete quotient x_1, since x_i = M_{b_i}(x_{i+1})). Put z_1 = 1 + 1/x_1 and

    lambda := S / z_1 = S x_1/(x_1+1)        (a positive element of Q(S)).

(a) (i) <=> lambda is rational. In that case
    lambda = (q w11 + 2 w12)/(w11 + w21) = q (2 w11 - w12)/(w12 + w22),
and (i) is equivalent to the equality of these two fractions. In B-chain notation (T = J M_{b_1}...M_{b_{L-1}} =
[[al,be],[ga,de]]) this reads
    lambda = q (ga t + 2 de)/(al t) = (q(ga t + de) + 2 ga t)/(al t + be) = (2 ga t - q de)/be.
(b) Under (i), (ii) <=> n0 <= b_1, where lambda/c = n0/d0 in lowest terms (c^2 u = q(q+4), u squarefree).
    Then a must be a multiple of n0, j = a d0/n0, and k = j^2 u = a^2 q(q+4)/lambda^2. In particular n0 is exactly
    the quantity a0 of r01 B-chain C1 / r03 C-nonunit C3, now with an explicit closed form.
(c) Bounds: S b_1/(b_1+1) < lambda < S, and lambda = a S/sqrt k = c a/j.

Proof. (a) (i) is, by r01 B-chain C1(b), the statement z_1 + z_1' = 0 for the conjugation of Q(S). Since
z_1 is irrational (x_1 is), z_1 + z_1' = 0 iff z_1 is in Q*S iff lambda = S/z_1 is in Q. Now
z_1 = ((w11+w21) omega + (w12+w22))/(w11 omega + w12), and with S = 2 omega - q, omega^2 = q omega + q,
    S (w11 omega + w12) = (q w11 + 2 w12) omega + q (2 w11 - w12).
If lambda is rational, comparing coefficients on the Q-basis {1, omega} in lambda((w11+w21) omega + (w12+w22)) =
S(w11 omega + w12) gives both displayed fractions. Conversely if the two fractions are equal to a common rational
lambda0 then lambda0 z_1 (w11 omega + w12) = S (w11 omega + w12), so lambda = lambda0 is rational. For the T-form: with
V = M_{b_1}...M_{b_{L-1}} = [[v11,v12],[v21,v22]], T = J V gives al = v11+v21, be = v12+v22, ga = v11, de = v12, and
W' = V M_t gives w11 = t ga + de, w12 = t ga, w21 = t(al - ga) + be - de, w22 = t(al - ga). Substituting gives
the first two T-forms, and subtracting lambda(al t) = q(ga t + 2de) from lambda(al t + be) = q(ga t + de) + 2 ga t gives
lambda be = 2 ga t - q de.
(b) By r01 B-chain C1(c)-(d), the word comes from an integer radicand with b_0 = a iff (i) holds and
k := a^2 z_1^2 is an integer for some integer 1 <= a <= b_1 (the floor condition a < sqrt k < a+1 is then automatic
because sqrt k = a(1 + 1/x_1) and x_1 > b_1 >= a). Here z_1^2 = q(q+4)/lambda^2 = c^2 u/lambda^2, so
k = (a d0/n0)^2 u. A rational r with r^2 u in Z, u squarefree, is an integer; hence k in Z iff n0 | a d0 iff n0 | a.
So such a exists iff n0 <= b_1. (c) lambda = S/z_1 = S x_1/(x_1+1) is increasing in x_1, and x_1 > b_1.
Sanity check (e1_check.py): the formulas reproduce a0 = 5, 182, 2, 6 for (1,1,4;6), (8,8,15,50;52), (1,1,1,12;18),
(1,1,1,5,5,28;32), and j = ca/lambda for every good-case k < 400.

## C2 (PROVED). Closed form of lambda on every unit branch

Let eta = (1+omega)^n (n >= 1) be the unit branch of r01 B-chain C3 (NB6): E = P'(A_n + q B_n) =: P' M_n and
theta = 2 be de/t = P' B_n, where P' = b_1...b_{L-1}, (1+omega)^n = A_n + B_n omega, L >= 2, eps = (-1)^L, and
al de - be ga = eps P'. Let tau_n = 2A_n + q B_n = Tr (1+omega)^n. Then

    lambda = de (tau_n - 2 eps) / (be B_n),        2 be ga = P'(M_n - eps),   2 al de = P'(M_n + eps).

Define integers U_n, V_n > 0 by: n odd: tau_n + 2 = (q+4) U_n^2, tau_n - 2 = q V_n^2; n even: tau_n + 2 = U_n^2,
tau_n - 2 = q(q+4) V_n^2. Then B_n = U_n V_n, and (q+4)U^2 - qV^2 = 4 (n odd), U^2 - q(q+4)V^2 = 4 (n even).
Consequently lambda = (de/be) R with

| L (eps) | n odd | n even |
|---|---|---|
| even (+1) | R = q V/U,  4 be ga = P' q V (U+V) | R = q(q+4) V/U,  4 be ga = P' q V((q+4)V+U) |
| odd (-1)  | R = (q+4) U/V,  4 be ga = P' U((q+4)U+qV) | R = U/V,  4 be ga = P' U (U+qV) |

(U_1=V_1=1; U_2=q+2, V_2=1; U_3=q+1, V_3=q+3; U_4=q^2+4q+2, V_4=q+2; U_5=q^2+3q+1, V_5=q^2+5q+5.)

Proof. From E = al de + be ga = P' M_n and al de - be ga = eps P' we get the two product relations. By C1(a),
lambda be = 2 ga t - q de, and t = 2 be de/(P' B_n), so lambda be = de(4 be ga/(P' B_n) - q) = de(2(M_n - eps)/B_n - q)
= de(tau_n - 2 eps)/B_n. For U, V: put t1 = 1 + omega (norm 1, trace q+2) and let s be a square root of t1 in an
extension field, so s + 1/s = sqrt(q+4), s - 1/s = sqrt(q) (squares: q+2 +- 2). Then tau_n + 2 = (s^n + s^-n)^2 and
tau_n - 2 = (s^n - s^-n)^2. For n odd, (s^n + s^-n)/(s + s^-1) and (s^n - s^-n)/(s - s^-1) are symmetric Laurent
polynomials in s of even degree, hence integer polynomials in (s - 1/s)^2 = q; call them U_n, V_n. For n even,
U_n := s^n + s^-n = t1^{n/2} + t1^{-n/2} is an integer polynomial in q, and V_n := (s^n - s^-n)/(s^2 - s^-2) =
(t1^{n/2} - t1^{-n/2})/(t1 - t1^{-1}) is an integer polynomial in t1 + 1/t1 = q+2, with (s^2 - s^-2)^2 = q(q+4).
Finally B_n = (t1^n - t1^-n)/(t1 - t1^-1) (coefficient of omega, since t1 - t1' = S) factors as U_n V_n in each
case, and the four rows of the table follow by substituting tau_n -+ 2 eps and M_n - eps = (tau_n - 2 eps + q B_n)/2.
The identities (q+4)U^2 - qV^2 = 4 and U^2 - q(q+4)V^2 = 4 are (tau+2) - (tau-2) = 4.
Checked symbolically for n <= 12 (e4_thmK.py) and on all 96 round-1 n >= 2 words (e6_thmG.py, exact).

## C3 (PROVED). Theorem K: the q+4 obstruction when n = L (mod 2)

On a unit branch with n = L (mod 2) (i.e. (L even, n even) or (L odd, n odd)), for every odd prime p dividing q+4,

    v_p(lambda/c) = ceil(v_p(q+4)/2) + v_p(ga de) - v_p(P').

Hence if p does not divide P' = b_1...b_{L-1}, then p^ceil(v_p(q+4)/2) divides n0 and so divides a (C1(b)). In
particular (ii) fails as soon as q+4 has an odd prime factor p > b_1 with p not dividing b_1 b_2 ... b_{L-1}; more
generally (ii) forces  prod_{p | q+4, p odd, p not | P'} p^ceil(v_p(q+4)/2)  <=  b_1.
This covers the distinguished branch (n = 1) for every odd L. The exact valuation formula was also verified on
5860 generated words (10801 word/prime pairs) by `py -X utf8 e11_Kexact.py`.

Remark (general local formula, all four parities; same proof). Put F_+ = tau_n + 2 eps + q B_n = 4 al de/P' and
F_- = tau_n - 2 eps + q B_n = 4 be ga/P' (C2), so gcd(F_+, F_-) | 4. For an odd prime p not dividing P', p cannot
divide two entries of T in a common row or column (their gcd divides det T = eps P'), hence p | F_+ forces p not | be,
and p | F_- forces p not | de; and v_p(lambda/c) = v_p(de) - v_p(be) + v_p(R_{n,eps}) - v_p(c). For n = L (mod 2)
and p | q+4 this is Theorem K. For n != L (mod 2) the only primes p not dividing 2P' that can enter n0 are those of
F_+ that land in de and those of F_- that land in ga (e.g. for (L odd, n even): p | U_n with p | ga, or
p | (q+4)V_n + U_n with p | de, contribute p^{v_p(ga)} resp. p^{v_p(de)} to n0). The data (C5, C10) show that on
this parity the primes of U_n go into be and those of (q+4)V+U into al, so the local test is passed and the
obstruction is global.

Proof. p odd, p | q+4, so p does not divide q (gcd(q, q+4) | 4) and v_p(c) = floor(v_p(q+4)/2).
(L even, n even): p does not divide U (U^2 - q(q+4)V^2 = 4), nor (q+4)V + U (= U mod p). From
4 be ga = P' q V((q+4)V + U): v_p(be) + v_p(ga) = v_p(P') + v_p(V). From lambda = q(q+4) V de/(U be):
v_p(lambda) = v_p(q+4) + v_p(V) + v_p(de) - v_p(be) = v_p(q+4) + v_p(ga de) - v_p(P').
(L odd, n odd): p does not divide V ((q+4)U^2 - qV^2 = 4) nor (q+4)U + qV (= qV mod p). From
4 be ga = P' U((q+4)U + qV): v_p(be) + v_p(ga) = v_p(P') + v_p(U), and lambda = (q+4) U de/(V be) gives the same
v_p(lambda). Subtract v_p(c). Since n0 = num(lambda/c), v_p(n0) = max(0, v_p(lambda/c)), and n0 | a by C1(b). QED.

## C4 (PROVED). Theorem G: norm identities on all unit branches (generalising r01 B-chain C5)

Let Y = ga x_L + de and X = al x_L + be (x_L = t omega/q), so that sqrt(k)/a = z_1 = X/Y. On a unit branch,
with k := a^2 z_1^2 (an integer under (ii)),

    a^2 P'^2 = N(Y)(a^2 al^2 - k ga^2),    k P'^2 = N(X)(k ga^2 - a^2 al^2),
    N(Y) = de^2 (eps tau_n - 2)/(q B_n^2),  N(X) = -be^2 (eps tau_n + 2)/(q B_n^2).

Explicitly:
(A) L even, n odd:  a^2 P'^2 U^2 = de^2 (a^2 al^2 - k ga^2);   q k P'^2 V^2 = (q+4) be^2 (a^2 al^2 - k ga^2).
(B) L odd, n even:  q a^2 P'^2 V^2 = de^2 (k ga^2 - a^2 al^2);   k P'^2 U^2 = (q+4) be^2 (k ga^2 - a^2 al^2).
(C) L even, n even: a^2 P'^2 U^2 = (q+4) de^2 (a^2 al^2 - k ga^2); q k P'^2 V^2 = be^2 (a^2 al^2 - k ga^2).
(D) L odd, n odd:   q a^2 P'^2 V^2 = (q+4) de^2 (k ga^2 - a^2 al^2); k P'^2 U^2 = be^2 (k ga^2 - a^2 al^2).
Divisibility corollaries under (ii) (the brackets are nonzero integers): (A) de | a P' U_n; (D) be | j P' U_n
(using k = j^2 u, u squarefree); (B) de^2 | q a^2 P'^2 V_n^2 and (q+4) be^2 | j^2 u P'^2 U_n^2; (C) (q+4) de^2 |
a^2 P'^2 U_n^2 and be^2 | q k P'^2 V_n^2. For n = 1 (U = V = 1), (A) and (D) are exactly r01 B-chain C5.

Proof. det T = al de - be ga = eps P', and X = z_1 Y. Then al Y - ga X = eps P' gives eps P' = Y(al - ga z_1); by (i)
z_1' = -z_1, so taking norms P'^2 = N(Y)(al^2 - ga^2 k/a^2). Similarly eps P' = X(al/z_1 - ga) gives
P'^2 = N(X)(ga^2 - al^2 a^2/k). For N(Y): t = 2 be de/(P' B_n) and 2 be ga = P'(M_n - eps) give
ga t = de(M_n - eps)/B_n, so Y = de (q B_n + (M_n - eps) omega)/(q B_n), and
q B_n + (A_n + q B_n - eps) omega = omega((1+omega)^n - eps) (because omega(A + B omega) = qB + (A + qB) omega).
N(omega) = -q and N((1+omega)^n - eps) = 2 - eps tau_n (N(1+omega) = 1). Likewise al t = be(M_n + eps)/B_n and
X = be omega((1+omega)^n + eps)/(q B_n), N = -q(2 + eps tau_n). The four cases substitute C2's U, V forms.
Checked exactly on all 96 round-1 words with n >= 2 (e6_thmG.py asserts both identities with a = n0).

## C5 (COMPUTED). How much C3/C4 kill

* Round-1 corpus with n >= 2 (96 words, r01 B-chain bs_L*.txt): K kills 44/49 of (L even, n = 2) and 3/3 of
  (L odd, n = 3); G-de (A)/(B) kills 1/3 of (L even, n = 3) and 14/41 of (L odd, n = 2). 34 words survive both;
  all have n0 > b_1 for other reasons. (`py -X utf8 e6_thmG.py`.)
* Distinguished branch n = 1, L odd (generated directly from q = 2 al de/P', t = 2 be de/P'): L = 5 with prefix
  digits <= 30: 9985 words, K alone kills 9965; L = 7 with prefix digits <= 9: 1605 words, K kills all.
  (`py -X utf8 e4_thmK.py 30`.)
So the q+4 obstruction is the dominant reason for failure of (ii) when n = L (mod 2). The residual words are those in
which every odd prime of q+4 divides the prefix product P' (e.g. q+4 = 64, 256, 324, 784, 972).

## C6 (PROVED). Small first digit: b_1 <= 2 forces the good case

If b_1 <= 2 then k is in {2, 3, 8}; each is a good case (g | 2a^2), so by upstream `explicit_two` the digits are
constant from index 2 and there is no counterexample. More generally every counterexample with first inner digit b_1
has k < (b_1+1)^2, so for each fixed b_1 there are at most (b_1+1)^2 candidate radicands, each with a single orbit.
Proof. a = b_0 <= b_1 (digits nondecreasing) and x_1 = a/(sqrt k - a) lies in [b_1, b_1+1) subset [1,3).
a = 1: x_1 >= 1 gives sqrt k <= 2 and x_1 < 3 gives sqrt k > 4/3, so k in {2,3}. a = 2: x_1 < 3 gives
sqrt k > 8/3, so k = 8 (k < 9). g = 1, 2, 4 divides 2a^2 = 2, 2, 8 respectively. (For b_1 = 3 the same computation
gives k in {7, 15}; 15 is good, but k = 7 is not, so b_1 = 3 is not closed by this argument.) This extends NB12
(b_1 = 1).

## C7 (COMPUTED). Forward exact scan of every nonsquare k < 10^6 up to digit 10^25

`fwd_scan.py` follows the orbit of sqrt k with primitive integer triples (A,B,C) (x root of A x^2 = Bx + C,
b = floor((B + isqrt(B^2+4AC))/(2A)), exact) and tests x_i = omega_{b_i} (i.e. (A,B,C) = (1,b,b)) at every step,
until the digit exceeds 10^25. Commands (7 processes): `py -X utf8 fwd_scan.py K0 K1 25 400` for
[2,10^5), [10^5,2.5*10^5), ..., [8.5*10^5,10^6); outputs fwd_*.txt. Result: the first-hit index is 2 for exactly
4268 + 3226 + 2564 + 2130 + 1912 + 1772 + 1652 = 17524 values of k (the good cases), and there is no hit at any other
index; no orbit hit the 400-step cap. (The k < 10^5 count 4268 agrees with r01 D-compute C7.)
Consequence (with C6's k < (b_1+1)^2): any counterexample has b_1 >= 999 or tail digit q > 10^25.
(The output header prints "10^26"; it is len(str(DMAX)); DMAX = 10^25.)

## C8 (PROVED). Complete parametrisation of the unit branches by the first L-2 digits

Let L >= 3, fix p = (b_1, ..., b_{L-2}), T_{L-1} = J M_{b_1} ... M_{b_{L-2}} = [[al',be'],[ga',de']],
P'' = b_1...b_{L-2}, E' = be'ga' + al'de'. Then the ordered words (p, r, t) with r = b_{L-1}, t = b_L and tail q on
the unit branch eta = (1+omega)^n are in bijection with the integers q >= 1 such that
    r := (P'' M_n(q) - E')/(2 al' ga')  and  t := (P'' M_n(q) - E')/(P'' B_n(q))  are integers with
    b_{L-2} <= r <= t < q;
and t < q  <=>  P'' A_n(q) < E',   r <= t  <=>  P'' B_n(q) <= 2 al' ga'.
For n = 2: t = q + 1 - (E' + P'')/(P''(q+2)), so t in Z iff q+2 divides N2 := (E'+P'')/P'' (which must be an
integer), and E' + P'' = 2 al'de' (L odd) or 2 be'ga' (L even): this is r03 C-nonunit C4 (the gap identity), now as
a generator. For n >= 3 the ordering forces A_n(q) < E'/P'', hence q < (E'/P'')^(1/(n-1)): finitely many q.
For n = 1 the branch is the one-parameter family q = (2 al'ga' r + E')/P'' - 1 in r.
Proof. T = T_{L-1} M_r = [[al' r + be', al' r],[ga' r + de', ga' r]], so P' = P'' r and
E = r(2 al'ga' r + E'). The branch conditions of r01 B-chain C3(a) are E/P' = M_n(q) and t = 2 be de/(P' B_n)
= 2 al'ga' r/(P'' B_n); solve the first for r and substitute. Conversely C3(a)'s converse gives (i) for every
such (p, r, t, q). The two order equivalences are direct (the common numerator P''M_n - E' is positive when
r >= 1), using M_n = A_n + q B_n. QED.
`gen_unit.py` implements this (n = 2 by divisors of N2, n = 3..10 by direct scan) and cross-checks (i) on output.

## C9 (COMPUTED). Exhaustive unit-branch (n = 2..10) searches: no (ii)-hit

`py -X utf8 gen_unit.py L B 10` (all words whose first L-2 digits are <= B; b_{L-1}, b_L, q unrestricted):

| L | B | n=2 | n>=3 | killed by C3/C4 | min n0/b_1 |
|---|---|---|---|---|---|
| 5 | 120 | 162 | 1 (n=3) | 13 | 9/2 at (2,3,6,10,45;48) |
| 6 | 30 | 104 | 2 | 100 | 6 at (1,1,1,5,5,28;32) |
| 7 | 14 | 172 | 3 | 78 | 13/2 at (2,2,2,2,4,10,130;140) |
| 8 | 9 | 55 | 3 | 54 | 19 at (1,1,1,1,1,4,4,60;72) |
| 9 | 7 | 36 | 1 | 17 | 15 at (1,1,1,1,1,1,4,12,180;192) |
| 10 | 6 | 6 | 1 | 6 | 205/4 |

No word satisfies (ii) (n0 <= b_1). Outputs gu_L*_*.txt. (The L = 5 box contains every round-1 n >= 2, L = 5 word.)

## C10 (COMPUTED). The relaxed n = 2 problem: integrality of b_{L-1} is the binding constraint

On the n = 2 branch (C8), drop the integrality and ordering of r = b_{L-1} and t and ask only that
n0 = min{a : a^2 rho in Z} <= b_1, where lambda = (q+2) ga'/al' (L odd) or q(q+4) ga'/((q+2) al') (L even) and
rho = q(q+4)/lambda^2 (cheap test: den(rho) <= b_1^2, no factorisation of q(q+4)). `e9_fast.py` scans every
divisor q+2 of N2 with (q+2)^2 > N2. Boxes (first L-2 digits <= B, b_{L-1}, t, q unrestricted):
L = 5, B = 600 (all six b_1-ranges, e9b_P3_600_*.txt); L = 7, B = 60 (e9b_P5_60_*.txt); L = 9, B = 14;
L = 6, B = 45; L = 8, B = 13. Result: **no full hit** (no genuine counterexample word on the n = 2 branch in these
boxes), but 723 distinct relaxed hits (`py -X utf8 e10_classify.py`), every one of which fails integrality of r:
* 337 are "ghosts" of good cases: rho = (m+2)/m-type, k = a^2 rho is a good radicand whose orbit is periodic from
  index 2 with tail 2 b_1, e.g. the symbolic families (e8_ghost.py)
    G5: (m, 2m, 2m; r = m(2m+3)/(m+1), t = 2m(2m+3); q = 4m(m+2)),
    G7: (m, 2m, 2m, 2m, 2m; r = 4m(m+1)/(2m+1), t = 4m(m+1)(2m+3); q = 2m(2m+3)^2),
  both with lambda = 4m(m+1) resp. 2m(2m+1)(2m+3), hence rho = q(q+4)/lambda^2 = (m+2)/m exactly, t integral and
  ordered, and r strictly between 2m and 2m+1. (Checked: for all 337 ghosts the orbit of sqrt k is
  (a, b_1, 2b_1, 2b_1, ...), fixed from index 2.)
  These are rational "connectors" omega_{2m} = M_r M_t(omega_q) between Pell partners (q(q+4) and 2m(2m+4) have the
  same squarefree part); they can never be integral since x = omega_{2m} has digit 2m forever.
* 337 also have r < b_{L-2} (ordering fails as well).
* 49 are genuine near misses: k is not good, and the actual orbit of sqrt k follows (a, b_1, ..., b_{L-2}) exactly
  and then takes the digit floor(r) instead of the non-integer r. Smallest: k = 21 (orbit 4, 6, 6, 6, 12, 13, ...;
  relaxed word (6,6,6, r = 51/4, t = 102; q = 108)), k = 656, 752, 1666, 2177, ...; at L = 6: k = 13
  ((4,4,20,24, r = 636/13, ...; q = 1296)) and k = 522. In 44 of the 49 the actual next digit is 2 b_1.
So, in every box searched, conditions (i) and (ii) together are compatible with all ordering constraints and with
integrality of t, and fail only through the integrality of the single digit b_{L-1}.

## C11 (COMPUTED). Ordered non-unit (i)-solutions: none in extended boxes

`nonunit_sieve.py` is the complete divisor sieve of r01 B-chain C8 for (i) (all t, all q, given b_1..b_{L-1}),
with the factorisation of H G0^2 = 8 al ga (be de)^2 assembled from factorint(al), factorint(be), ... It classifies
each solution by r03 C-nonunit C1 (eta in Z[omega] iff t P' | 2 be de and P' | E) and identifies n on unit branches.
It reproduces the unordered non-unit example (8,3,1;21,36) and the 1046 solutions of e2_stats.py at L = 4, B = 25.

| L | b_1..b_{L-1} <= | ordered (i)-solutions | unit branches (n: count) | non-unit |
|---|---|---|---|---|
| 5 | 24 | 5143 | 1: 5132, 2: 10, 3: 1 | 0 |
| 6 | 13 | 2569 | 1: 2559, 2: 10 | 0 |
| 7 | 9 | 1613 | 1: 1605, 2: 6, 3: 2 | 0 |
| 8 | 7 | 1093 | 1: 1082, 2: 10, 3: 1 | 0 |

(previous coverage: L = 4 <= 40, L = 5 <= 14, L = 6 <= 8, L = 7 <= 6, none at L = 8). A run at L = 4 with b <= 70 was stopped after 45 min (exceeds the time budget) and is not reported. So r01 B-chain conjecture (A)
("ordered (i) implies eta integral") survives; no non-unit family exists to be parametrised in these boxes, and the
only known non-unit solution remains the unordered (8,3,1;21,36) (n0 = 20 > 8).

## C12 (PROVED). The wall, as a theorem about unit branches

Combining C1-C4 (all PROVED, no computer input): let b_1 <= ... <= b_L < q (L >= 2) satisfy (i) on a unit branch
eta = (1+omega)^n (by r01 B-chain C3(b) this is every solution with eta in Z[omega]; by C11 and r01 C8 it is every
ordered solution found so far). If (ii) holds with b_0 = a <= b_1, then:
(W1) if n = L (mod 2): writing q + 4 = 2^e * m_1 * m_2 with m_1 composed of odd primes dividing P' = b_1...b_{L-1}
     and m_2 coprime to 2P', one has prod_{p | m_2} p^ceil(v_p(m_2)/2) | a; in particular m_2 <= b_1^2.
     So q + 4 is, up to a power of 2 and a factor <= b_1^2, composed of primes of the inner digits.
(W2) if L even, n odd: de | a P' U_n (n = 1: r01 C5); if L odd, n odd: be | j P' U_n (n = 1: r01 C5).
(W3) if L odd, n even: de^2 | q a^2 P'^2 V_n^2 and (q+4) be^2 | j^2 u P'^2 U_n^2; if L even, n even:
     (q+4) de^2 | a^2 P'^2 U_n^2 and be^2 | q k P'^2 V_n^2.
(W4) the exact local formula of the C3 Remark at every odd prime p not dividing P'.
These are necessary conditions only. Where they fail to decide (chiefly the parity L odd, n even, and words with
q+4 smooth over the inner digits), every exact search (C9, C10) shows the remaining obstruction is the integrality
of the single digit b_{L-1}; this is not proved.

## DEAD ENDS (construction side)

DE1. "Choose q with a large square factor c^2 | q(q+4)." Any (ii)-solution already has u = q(q+4)/c^2 <= k <
(b_1+1)^2 and j < (b_1+1)/sqrt(u) (r01 B-chain C7), so q always lies in the Pell sequence (q+2)^2 - u c^2 = 4 of a
small u; and once (u, j) is chosen the radicand k = j^2 u, hence the whole orbit, is fixed. A "Pell-family
construction" is therefore exactly a forward computation of single orbits, which C7 carries out for all k < 10^6
(no hit with q <= 10^25). Large c is necessary but gives no freedom: on every branch the numerator of lambda/c is
fixed by the inner digits (C3 Remark), not by c.
DE2. Polynomial families with bounded b_1. With b_1 fixed, all (ii)-solutions in any family are orbit prefixes of
the at most (b_1+1)^2 radicands k < (b_1+1)^2, each contributing at most one word (the first hit); so such a family
yields at most finitely many counterexamples and is decided by finitely many orbits (C6). The infinite families found
(r01 D-compute (1^r, m, F m), r03 C-nonunit C5) have b_1 = 1 and are closed by NB12/C6. The families with b_1 -> oo
that come closest are the constant prefixes (m^{2s-1}, t) on the distinguished branch: with G_1 = 1, G_2 = m,
G_{r+1} = m(G_r + G_{r-1}), G_{2s} = m^s H_s, G_{2s+1} = m^s K_s, one gets q = 2 m H_s^2, t = 2 m H_s K_{s-1},
lambda = t, and K_{s-1}^2 = m H_s H_{s-1} + 1, m H_s^2 + 2 = K_s K_{s-1} + 1, so K_{s-1} is coprime to
m(m H_s^2 + 2) = q(q+4)/(4 H_s^2) and K_{s-1} | n0, with K_{s-1} >= m+1 > b_1 (e.g. (2,2,2,48;64): n0 = 3). This is
the coprime case of r01 C5, not new.
DE3. Relaxed connectors (C10). The 337 ghost relaxed hits can never become integral: their k is good, the orbit is
omega_{2b_1} from index 2, and x = omega_{2b_1} has every digit equal to 2b_1, so b_{L-1} would have to be 2b_1,
while r lies strictly between 2b_1 and 2b_1 + 1. For the 49 genuine near misses no mechanism was found that keeps r
non-integral. The tempting rule "r always lies in (2b_1, 2b_1+1)" is FALSE: 5 near misses violate it
(e.g. (272,293,293; q = 241600), r = 144843/118; (4,4,20,24; q = 1296), r = 636/13).
DE4. A uniform proof that (ii) fails on all unit branches was not obtained: on the parity L odd, n even the local
conditions (W3), (W4) are satisfied by the data (primes of U_n go into be, those of (q+4)V+U into al), so no single
prime-by-prime argument can close it.

## Scripts (all exact; run from this folder with `py -X utf8`)
blib.py (lambda, a0, exact forward orbit), e1_check.py (C1 sanity), e2_stats.py (divisor sieve + n0/b_1 stats),
e3_unit.py, e4_thmK.py (C2 symbolic, C3 on data), e5_nu.py (N(Y)/de^2 table), e6_thmG.py (C4 exact identities),
e8_ghost.py (G5, G7 symbolic), e11_Kexact.py (C3 exact valuation), fwd_scan.py (C7), gen_unit.py (C8/C9),
e7_relaxed.py, e7b_relaxed.py, e9_fast.py, e10_classify.py (C10), nonunit_sieve.py (C11).
Raw outputs: fwd_*.txt, gu_L*_*.txt, e9_*.txt, e9b_*.txt, rx_*.txt, nu_L*_*.txt, e2_L*_*.txt.
