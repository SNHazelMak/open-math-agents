# B-distinguished report (round r03) — the distinguished branch R1.H1

Status: FINAL for this round (checkpointed). Folder: `rounds/r03/B-distinguished/`.

**Summary.** I did not close H1 for all lengths. What is proved:
1. Closed forms for the distinguished branch (C1). In particular sqrt k = delta S/(2CD) (L even) or
   2AB/(delta S) (L odd).
2. A unit structure (C2): U_L = A_L + C_L sqrt k equals lambda(1+omega) with lambda = mp/gam an integer (L even), or
   mu sqrt(u)(1+omega) with mu = pj/al' an integer (L odd). This gives a two-line proof of the r01 divisibility (NB6/C5).
3. (ii) is equivalent to m_0(den rho) <= b_1, with explicit rho (C3, C4).
4. The exact valuation of den(rho) at every prime not dividing 2p (C6). This single test kills all but 2 of the 2998
   L=5 distinguished words with prefix <= 20 (r01's test left 188).
5. Explicit bounds (C7) proving a **finiteness theorem** (C8): for every L >= 4 and every fixed (b_1, ..., b_{L-3}),
   only finitely many distinguished words satisfy (ii), with explicit bounds on b_{L-2} and b_{L-1}.
6. An exhaustive search over these infinite two-parameter families (C9). It finds no (ii)-solution.

The H1 hypothesis "(q+4)/gcd(q,4) not squarefree" is never used. Everything holds for all distinguished words.

## 0. Notation and setting
B-chain notation (rounds/r01/B-chain/report.md, NB6):
* Inner word b_1 <= ... <= b_{L-1} <= b_L = t < q, with tail q.
* L equals H1's n, because H1's word is w_0 = m = a followed by w_i = b_i. H1 is the case L >= 5.
* Continuants: v_{j+1} = b_j v_j + b_{j-1} v_{j-1}, with b_0 := 1, (al_0, ga_0) = (1, 0), (al_1, ga_1) = (1, 1).
* Abbreviations:

      A := al_L,  g := ga_L,  al' := al_{L-1},  gam := ga_{L-1},  p := P_{L-2} = b_1...b_{L-2},  P_j := b_1...b_j.
* The H1 matrix is [[A_H, B_H], [C_H, D_H]] = [[mA, m b_{L-1} al'], [g, b_{L-1} gam]], with
  delta = |A_H D_H - B_H C_H| = m b_{L-1} p. (Check: the H1 recursion gives A_H,j = m al_j and C_H,j = ga_j.)
* omega = alpha_q = (q+S)/2, S = sqrt(q(q+4)) = c sqrt u with u squarefree, k = m^2 + d = j^2 u.
* rho := k/m^2 = z_1^2 with z_1 = 1 + 1/x_1, which depends only on the word. U_j := A_H,j + C_H,j sqrt k.

**(D) Determinant identities (PROVED, standard).** det(J M_{b_1} ... M_{b_{j-1}}) = (-1)^j P_{j-1} gives

    al_j ga_{j-1} - al_{j-1} ga_j = (-1)^j P_{j-2},   in particular   A gam - al' g = (-1)^L p.        (D1)

Consequences (a common divisor of one factor from each product in (D1) divides p):
gcd(A, al'), gcd(A, g), gcd(gam, al') and gcd(gam, g) all divide p. Moreover gcd(gam, al') | P_{L-3}, by (D1) at index
L-1.
**Warning:** gcd(g, al') and gcd(A, gam) are *not* controlled, and they can be large. An early draft of this report
bounded gcd(g, al') by mistake; `crosscheck.py` caught it before any claim used it.

## 1. Claims

### C1 (PROVED) Closed forms on the distinguished branch
Assume the H1 equalities delta t = G = 2 B_H D_H and q(E+delta) = H t, where E = A_H D_H + B_H C_H and H = 2 A_H C_H,
with L >= 2 so that all entries are positive. Then:
* (a) t/q = D_H/C_H for even L, and t/q = B_H/A_H for odd L.
* (b) q = 2 min(A_H D_H, B_H C_H)/delta. In B-chain variables: q = 2 al' g/p (even L), q = 2 A gam/p (odd L), and
  t = 2 b_{L-1} al' gam/p. Moreover q + 4 = 2 Psi/p (even L) or 2 Phi/p (odd L), where

      Psi := al' g + 2p = A gam + p   (L even),       Phi := A gam + 2p = al' g + p   (L odd).
* (c) sqrt k = delta S/(2 C_H D_H) for even L, and sqrt k = 2 A_H B_H/(delta S) for odd L.

*Proof.*
(a), (b): A_H D_H - B_H C_H = (-1)^L delta, so E + delta = 2 max(A_H D_H, B_H C_H), and t/q = (E+delta)/H.
* Even L: max = A_H D_H, so t/q = D_H/C_H.
* Odd L: max = B_H C_H, so t/q = B_H/A_H.
Then q = H t/(E+delta) = 2 A_H C_H B_H D_H/(delta max) = 2 min/delta. Substituting the matrix gives the B-chain forms,
and (D1) gives the two expressions for Psi and Phi.

(c): sqrt k = M(x_L) with M = [[A_H, B_H], [C_H, D_H]], because x_i = b_i(1 + 1/x_{i+1}) is the Mobius action of
[[b_i, b_i], [1, 0]]. Also x_L = t(1 + 1/omega) = (t/q) omega, since omega^2 = q omega + q.
* Even L: x_L = D_H omega/C_H, so sqrt k = (A_H D_H omega + B_H C_H)/(C_H D_H (omega+1)). Substitute
  A_H D_H = (q+2) delta/2 and B_H C_H = q delta/2, and use (q+2) omega + q = (omega+1)^2 - 1 = omega(omega+2).
* Odd L: sqrt k = A_H B_H (omega+1)/(B_H C_H omega + A_H D_H), with B_H C_H = (q+2) delta/2 and A_H D_H = q delta/2.
Finally omega(omega+2)/(omega+1) = S. Indeed (omega+1)(omega'+1) = -q + q + 1 = 1, so
omega(omega+2)/(omega+1) = (omega omega' + omega)(omega+2) = (omega - q)(omega+2) = 2 omega - q = S. ∎

### C2 (PROVED) Unit structure of U_L on the distinguished branch
* Even L: U_L = lambda (1+omega), with lambda := m p/gam a **positive integer**.
* Odd L: U_L sqrt k = (p k/al')(1+omega), and U_L = mu sqrt(u) (1+omega), with mu := p j/al' a **positive integer**.

Hence gam | m p (even L) and al' | p j (odd L). These are r01's C5/NB6 divisibilities (generalised `bottom_dvd`),
now with a short proof. On this branch U_L is (up to sqrt u) an integer multiple of the fundamental unit 1+omega.

*Proof.*
* Even L: by C1(c), sqrt k = m b_{L-1} p S/(2 g b_{L-1} gam) = (m p/(2 g gam)) S. So
  U_L = m A + g sqrt k = m A + (lambda/2) S. By (D1), A gam = al' g + p, so m A = lambda(al' g/p + 1)
  = lambda (q+2)/2. Hence U_L = lambda((q+2)/2 + S/2) = lambda(1+omega). Then N(U_L) = lambda^2 N(1+omega) = lambda^2
  is an integer. A rational number with integral square is an integer, so lambda is a positive integer.
* Odd L: by C1(c), sqrt k = 2 m A al'/(p S), and squaring gives k = 4 m^2 A^2 al'^2/(p^2 S^2). Hence
  m A sqrt k = 2 m^2 A^2 al'/(p S) = (2 m^2 A^2 al'/(p S^2)) S = (p k/(2 al')) S. Also
  g k = (p k/al')(al' g/p) = (p k/al')(q+2)/2, because q + 2 = 2(A gam + p)/p = 2 al' g/p. So
  U_L sqrt k = m A sqrt k + g k = (p k/al')(1+omega). Its norm is (p k/al')^2, an integer, so p k/al' is an integer.
  Also N(U_L) = -k p^2/al'^2 is an integer, so al'^2 | p^2 j^2 u. Since u is squarefree, 2 v(al') <= 2 v(p j) + 1 at
  every prime, so al' | p j. Finally U_L = (p k/al')(1+omega)/sqrt k = (p j^2 u/(al' j sqrt u))(1+omega)
  = mu sqrt u (1+omega). ∎

Verified exactly, as coefficient identities in the basis {1, sqrt u}, on every distinguished word with L=4 (b<=30),
L=5 (b<=20), L=6 (b<=10), L=7 (b<=7): `py -X utf8 verify_unit.py L B`.

### C3 (PROVED) Exact form of condition (ii)
For a word satisfying (i), let rho = z_1^2 in Q. Define m_0(D) := prod ell^{ceil(v_ell(D)/2)}, the least m with D | m^2.
Then (ii) holds (some integer m makes m, b_1, ..., b_L, q, q, ... the expansion of sqrt(m^2 rho)) iff
m_0(den rho) <= b_1. The admissible m are exactly the multiples of m_0 up to b_1.

*Proof.* By B-chain C1(c)/(d) (referee-accepted, NB6), the admissible m are the integers 1 <= m <= b_1 for which
j = m sqrt(rho/u) is an integer (then k = j^2 u = m^2 rho). If j is an integer, then m^2 rho is an integer. Conversely,
if k = m^2 rho is an integer, then j^2 = k/u is rational with j^2 u integral and u squarefree, so j is an integer.
Hence (ii) holds iff den(rho) | m^2 for some m <= b_1. ∎

Remark: X := 1/(rho - 1) is the rational part of x_1, and x_1 = X + sqrt(X^2+X) (trace 2X, norm -X). So the whole
forward orbit is a function of X, and den(rho) is the numerator of X.

### C4 (PROVED) rho on the distinguished branch

    L even:  rho = al' Psi/(g gam^2)   = A^2 q(q+4)/(g^2 (q+2)^2),
    L odd:   rho = A al'^2/(gam Phi)    = A^2 (q+2)^2/(g^2 q(q+4)).

Equivalently, sqrt rho = (A/g) S/(q+2) for even L and (A/g)(q+2)/S for odd L.

*Proof.* Square C1(c) and divide by m^2.
* Even L: rho = p^2 q(q+4)/(4 g^2 gam^2). Insert q = 2 al' g/p and q + 4 = 2 Psi/p.
* Odd L: rho = 4 A^2 al'^2/(p^2 q(q+4)). Insert q = 2 A gam/p and q + 4 = 2 Phi/p.
For the second forms use q + 2 = 2 A gam/p (even) or 2 al' g/p (odd). ∎

These agree with r01's C4 table. They are checked exactly against the rational part of x_1, computed independently by
the backward chain in Q(S), for every word in all boxes (`explore.py`, `crosscheck.py`).

### C5 (PROVED) gcd facts
* L even: gcd(Psi, al') = gcd(al', 2p), gcd(Psi, g) = gcd(g, 2p), gcd(Psi, gam) = gcd(gam, p), and
  gcd(gam^2, Psi) | gcd(gam, p)^2.
* L odd: gcd(Phi, A) = gcd(A, 2p), gcd(Phi, gam) = gcd(gam, 2p), gcd(Phi, al') = gcd(al', p), and
  gcd(Phi, al'^2) | gcd(al', p)^2.

*Proof.* The first three in each line follow from Psi = al' g + 2p = A gam + p and Phi = A gam + 2p = al' g + p.

For gcd(Phi, al'^2) at a prime ell, write e = v(al') and P = v(p).
* If P < e, then v(Phi) = P, so min(2e, v(Phi)) = P <= 2 min(e, P).
* If P >= e, then min(2e, v(Phi)) <= 2e = 2 min(e, P).

gcd(gam^2, Psi) is the same argument with Psi = A gam + p. ∎

### C6 (PROVED) Exact valuation of den(rho) at primes not dividing 2p
For every prime ell not dividing 2p:

    L even:  v_ell(den rho) = 2 v_ell(gam) + max(0, v_ell(g) - v_ell(al')),
    L odd:   v_ell(den rho) = v_ell(Phi)  + max(0, v_ell(gam) - v_ell(A)).

Hence (ii) implies, writing x° for the part of x coprime to 2p:
* L even: gam° * m_0(prod_{ell ∤ 2p} ell^{max(0, v(g) - v(al'))}) <= b_1. In particular gam° <= b_1.
* L odd: m_0(Phi°) * prod_{ell ∤ 2p} ell^{ceil(max(0, v(gam) - v(A))/2)} <= b_1, where Phi = p(q+4)/2. In
  particular m_0((q+4)°) <= b_1.

*Proof.* Let ell not divide 2p.
* Even L. If ell | gam, then by (D) and C5 ell divides none of al', g, Psi, so v(rho) = -2 v(gam). If ell | Psi, it
  divides none of al', g, gam, so v(rho) = v(Psi) >= 0. Otherwise v(rho) = v(al') - v(g).
* Odd L. If ell | Phi, it divides none of A, gam, al', so v(rho) = -v(Phi). If ell | al', it divides none of A, gam,
  Phi, so v(rho) = 2 v(al') >= 0. Otherwise v(rho) = v(A) - v(gam).
Then apply C3, using m_0(den rho) >= the product of these prime-power factors. ∎

Verified prime by prime on all distinguished words with L=4 (b<=20), L=5 (b<=14), L=6 (b<=8), L=7 (b<=5)
(`py -X utf8 check_c6.py L B`).

Strength (COMPUTED, `py -X utf8 parts.py L B`):
* L=5, all digits b_1..b_4 <= 20: the C6 test alone leaves **2 of 2998** words. r01's test (NB6) left 188.
* L=6, b <= 10: 9 of 1087 remain. L=7, b <= 7: 0 of 616 remain. L=4, b <= 30: 86 of 1592 remain.
* Each survivor fails (ii) because of a high power of an odd prime dividing p. For example (2,2,3,8,880; q=968) has
  v_3(den rho) = 3, so m_0 >= 9 > b_1 = 2.

### C7 (PROVED) Explicit size bounds implied by (ii) (L >= 4)
By C3, den(rho) | m^2 <= b_1^2. Put K := b_{L-3} al_{L-3} P_{L-3}.
* **(O1) L odd.** Phi <= gcd(Phi, A al'^2) b_1^2 <= gcd(A, 2p) gcd(al', p)^2 b_1^2. Hence
  - b_{L-1} al' gam < 2 p gcd(al', p)^2 b_1^2, and
  - b_{L-2}^2 al_{L-2} ga_{L-2} < 2 P_{L-3} K^2 b_1^2.
* **(E2) L even.** gam <= b_1 gcd(gam, al') gcd(gam, p). Hence b_{L-2} ga_{L-2} < b_1 P_{L-3}^2 b_{L-3} ga_{L-3}.
* **(E1') L even.** g <= gcd(g, 2p al') b_1^2. Hence b_{L-1} gam < 2 p al' b_1^2.

*Proof.*
* (O1): den rho = gam Phi/gcd(gam Phi, A al'^2) >= Phi/gcd(Phi, A al'^2), and
  gcd(Phi, A al'^2) | gcd(Phi, A) gcd(Phi, al'^2) | gcd(A, 2p) gcd(al', p)^2 by C5. Next,
  Phi > A gam > b_{L-1} al' gam, since A = b_{L-1} al' + b_{L-2} al_{L-2}. For the second bound use
  b_{L-2} <= b_{L-1}, p = b_{L-2} P_{L-3}, and gcd(al', p) <= gcd(al', b_{L-2}) gcd(al', P_{L-3}) <= K. The last step
  uses gcd(al', b_{L-2}) = gcd(b_{L-3} al_{L-3}, b_{L-2}). Finally al' gam > b_{L-2}^2 al_{L-2} ga_{L-2}, which needs
  ga_{L-3} >= 1, i.e. L >= 4.
* (E2): den rho >= gam^2/gcd(gam^2, al' Psi), and gcd(gam^2, al' Psi) | gcd(gam, al')^2 gcd(gam, p)^2 by (D) and C5.
  Then gcd(gam, al') <= P_{L-3}, gcd(gam, p) <= gcd(b_{L-3} ga_{L-3}, b_{L-2}) P_{L-3} <= b_{L-3} ga_{L-3} P_{L-3}, and
  gam > b_{L-2} ga_{L-2}.
* (E1'): At every prime, v(den rho) >= v(g) - v(al') - v(2p).
  - If v(al' g) > v(2p), then v(Psi) = v(2p) and v(rho) <= v(al') + v(2p) - v(g).
  - Otherwise v(g) - v(al') - v(2p) <= -2 v(al') <= 0.
  Hence den rho >= g/gcd(g, 2p al'). Finally g > b_{L-1} gam. ∎

The divisibilities and inequalities are asserted for every distinguished word in the cross-check boxes
(`crosscheck.py`).

### C8 (PROVED) Finiteness theorem for the distinguished branch, all lengths
For every L >= 4 and every fixed prefix (b_1, ..., b_{L-3}), only finitely many distinguished words
b_1 <= ... <= b_L = t < q satisfy (ii). Explicitly:
* L odd: b_{L-2}^2 < 2 P_{L-3} K^2 b_1^2/(al_{L-2} ga_{L-2}) and b_{L-1} < 2 p gcd(al', p)^2 b_1^2/(al' gam).
* L even: b_{L-2} < b_1 P_{L-3}^2 b_{L-3} ga_{L-3}/ga_{L-2} and b_{L-1} < 2 p al' b_1^2/gam.
Here al_{L-2}, ga_{L-2}, al_{L-3}, ga_{L-3} depend only on the fixed prefix, and t and q are determined by C1(b). So for
each fixed (b_1, ..., b_{L-3}), H1 reduces to a finite, explicitly bounded check.

*Proof.* Immediate from C7, since b_{L-2} <= b_{L-1}. ∎

This turns an infinite two-parameter family (b_{L-2}, b_{L-1} free) into a finite one, uniformly in L.

### C9 (COMPUTED) Exhaustive closure of infinite families
`py -X utf8 family_search.py L B` enumerates every distinguished word with b_1 <= ... <= b_{L-3} <= B and
b_{L-2}, b_{L-1} unrestricted. It uses the rigorous C8 bounds, the (E2)/(O1) prefix tests, and the exact test C3.
Arithmetic is exact (Python integers and Fraction). Results:

| L | B (bound on b_1..b_{L-3}) | prefixes (b_1..b_{L-2}) examined | alive after (E2)/(O1) | distinguished words tested | (ii)-hits |
|---|---|---|---|---|---|
| 5 | 6  | 6,270 | 93 | 15,443 | 0 |
| 5 | 10 | 104,334 | 474 | 280,382 | 0 |
| 6 | 3  | 2,696 | 12 | 29,080 | 0 |
| 6 | 4  | 28,868 | 43 | 464,159 | 0 |
| 7 | 3  | 5,296 | 14 | 3,286 | 0 |
| 8 | 2  | 1,744 | 2 | 4,436 | 0 |

Larger runs are in section 3.

Consistency check (`py -X utf8 crosscheck.py L BOX B`):
* Every distinguished word of the brute-force box with prefix <= B either is produced by family_search or is pruned
  and verified to fail (ii). The two sets agree exactly.
* All C4/C5/C7 identities and inequalities are asserted on every box word.
* Runs (L,BOX,B) = (5,20,6), (6,10,3), (7,7,3), (8,6,2), (4,40,3) give 304=304, 55=55, 12=12, 0=0, 112=112. Every run
  reports "equal True" and 0 (ii)-hits.

Consequence: H1 holds (no admissible instance exists) for every word (m, b_1, ..., b_{L-1}) whose first L-3 inner
digits lie in the ranges above. For example, it holds for **all** L = 5 words with b_1 <= b_2 <= 10, whatever b_3, b_4
(and t, q) are.

## 2. Dead ends and caveats
* **D1 (DEAD END): real inequalities cannot add anything on their own.** Examples are y_i in (1/2,1), the half-cap
  b_i < (q-1)/2 (NB1), x_1 < q/3 (NB5), u <= k < (b_1+1)^2, and w = j(q+2) - cm > 3j. By the B-chain C1(d) converse,
  any ordered word with (i) and an integer m <= b_1 making j integral IS a genuine expansion. So every property of
  genuine expansions follows from (i) + ordering + (ii). They cannot exclude a word that satisfies (ii), and they say
  nothing about whether (ii) holds unless combined with arithmetic. On this branch q ~ 2 p b_{L-1} >> b_1, so NB1 and
  NB5 are automatically satisfied. The missing ingredient is purely arithmetic: den(rho) (C3, C6, C7).
* **D2: gcd(g, al') and gcd(A, gam) are unbounded.** Only the cross pairs in (D1) have gcds dividing p. Primes of g can
  cancel against al' (even L), and primes of gam against A (odd L). C6 accounts for this exactly.
* **D3 (DEAD END): size + valuation bounds alone do not close L = 5.**
  - From C2, al' <= j gcd(al', p) < b_1 gcd(al', p). So gcd(al_4, b_1 b_2 b_3) > b_2 b_3 roughly. This forces b_2 to
    nearly divide b_1 b_3 and b_3 to nearly divide b_2(b_1+1).
  - Combined with O1, infinite parametric families still pass all inequalities, e.g. b_3 = b_2(b_1+1).
  - In all data the surviving obstruction is a high power of a prime dividing p. No uniform bound on v_ell(den rho)
    for ell | p was found, so no uniform-in-b_1 bound on b_{L-3} was obtained.
* The nonsquarefree hypothesis of H1 was not needed and was not used.

## 3. Larger computations (COMPUTED)
Command per row: `py -X utf8 family_search.py L B > fs_L<L>_<B>.txt`.

| L | B (b_1..b_{L-3} <= B; b_{L-2}, b_{L-1} free) | prefixes examined | alive | distinguished words tested | (ii)-hits | output file |
|---|---|---|---|---|---|---|
| 5 | 22 | 9,400,720 | 5,149 | 19,946,217 | 0 | fs_L5_22.txt |
| 6 | 6  | 931,848 | 343 | 51,068,375 | 0 | fs_L6_6.txt |
| 7 | 5  | 445,532 | 209 | 908,087 | 0 | fs_L7_5.txt |
| 8 | 3  | 223,924 | 19 | 592,675 | 0 | fs_L8_3.txt |

Hence (COMPUTED, conditional only on the correctness of the C8 bounds proved above), H1 has no instance with:
* L = 5 and b_1 <= b_2 <= 22, or
* L = 6 and b_1 <= b_2 <= b_3 <= 6, or
* L = 7 and b_1..b_4 <= 5, or
* L = 8 and b_1..b_5 <= 3.
In each case b_{L-2}, b_{L-1}, t and q are arbitrary.

Scripts in this folder: `explore.py`, `gcdlook.py`, `verify_unit.py` (C1/C2/C4 identities), `parts.py` (C6 strength),
`check_c6.py`, `crosscheck.py`, `family_search.py`.
