# B-pell-odd (round r05): the odd-length distinguished branch of R1.H1 via Pell structure

Status: FINAL (round r05).

## 0. Scope and honest summary

Target: show that the odd-length distinguished branch of `OMA.R_oeis_a233592_R1.H1` is empty.
**I did not close any odd length completely.** What is proved:

* C1: an exact *Pell normal form* of the branch. Everything after the first L-1 digits is determined:
  q = 4uQ^2/D with D | 4u, and the a-free bound **q < 4(L-2)^2 C_{L-1}^2**. Here C_{L-1} is the continuant of
  b_1..b_{L-2} alone.
* C2: given the inner prefix (b_1..b_{L-2}), the pair (f,u) determines j, a, q, b_{L-1} and t uniquely. So there are
  at most (L-2)^3 completions per prefix, given by explicit formulas.
* C3: new divisibilities, for example 2a | zuc, and (q+4)/gcd(q+4,c) divides a·gcd(b_1⋯b_{L-2}, w_L).
* C4: L = 5 reduces to an Egyptian-fraction equation together with one Pell divisibility, both in the three digits
  b_1, b_2, b_3.

Exact computations (C5, C6) find that the defect-integrality condition (S1) never holds on any genuine orbit in large
ranges, although its inequality part holds for a positive proportion of j. The "unit growth" route as stated in the
target fails, for identified reasons (C7 DEAD END).

## 1. Conventions (checked against upstream/oeis-a233592.R1.lean)

Lean `H1` has a word w_0 = m = a, w_1, …, w_{n-1}, t = G/δ, q = Ht/(E+δ), with 5 ≤ n. Here n is the number of digits
b_0..b_{n-1} before t = b_n, and the least tail index is N = n+1. This is A-global's L: **L = n**, t = b_L, q = b_{L+1},
N = L+1. `main` sends N ≤ 4 (L ≤ 3) to `four_to_two`, and L = 4 is `regular_four_impossible`. So the odd lengths still
open on the distinguished branch are **L = 5, 7, 9, …** (Lean n = 5, 7, …).

The hypotheses of H1 encode a genuine orbit. If the word is positive and nondecreasing with b_{L-1} ≤ t < q, then
x_L := tα/q lies in (t, t+1), because α < q+1. The backward values x_i = b_i(1 + 1/x_{i+1}) then lie in (b_i, b_i+1),
since b_i ≤ b_{i+1} < x_{i+1}. The radicand equation says x_0 = √k. So the b_i are the actual digits of √k, and the
proofs below may use orbit facts.

Notation (as in rounds/r04/A-global, NB13):
* r = √k = j√u, with u > 1 squarefree.
* q(q+4) = c^2 u, X = q+2, α = (q+S)/2, S = c√u, ε = 1+α = (X + c√u)/2. Then N(ε) = 1 and ε' = 1/ε.
* M_b = [[b,b],[1,0]]. The matrix of b_0..b_{i-1} is [[A_i,B_i],[C_i,D_i]], so B_i = A_{i-1}b_{i-1},
  D_i = C_{i-1}b_{i-1}, and A_iD_i - B_iC_i = (-1)^i P_i with P_i = ∏_{h<i} b_h.
* U_i = A_i + C_i r.

Write P'' = b_1⋯b_{L-2}, so P_{L-1} = aP''. Then Ã := A_{L-1}/a and w_L := Ã - P'' are positive integers, and
C := C_{L-1}. All three depend only on b_1..b_{L-2}: A_1 = a, A_2 = a(b_1+1), and C_1 = 1, C_2 = b_1.
Distinguished branch means η = ε (h = 1 in NB6/NB13).

Facts used (all referee-accepted):
* (F1) A-global C1: β_{L-1} = (-1)^{L-1}U_{L-1}/U'_{L-1} = η = ε. For odd L: U_{L-1}/U'_{L-1} = ε.
* (F2) A-global C4/C5 (NB13): U_L = z√u·ε, where z = jP_L/B_L = jP_{L-1}/A_{L-1} is a positive integer. The defect
  f = j - z is an integer with 1 ≤ f < jΣ_{i=1}^{L-2} 1/b_i < (L-2)/√u, so u < (L-2)^2. Also b_1 ≥ a+1 > j√u.
* (F3) U'_{i+1} = -frac(x_i)·U'_i and U'_0 = 1. So U'_i = (-1)^i Θ_i with Θ_i := ∏_{h<i} frac(x_h) ∈ (0,1).
  This comes from x_i = -b_{i-1}U'_{i-1}/U'_i (A-global C1 proof) and the recursion
  U'_{i+1} = b_iU'_i + b_{i-1}U'_{i-1} = (b_i - x_i)U'_i.
* (F4) A-global C1: η = (A_LD_L + B_LC_L + 2B_LD_L(α-q)/t)/P_L.

## C1 — PROVED. Pell normal form of the odd distinguished branch

**Statement.** Let L ≥ 5 be odd, take a genuine least tail at N = L+1 on the distinguished branch, and use the notation
of §1. Put G := gcd(A_{L-1}, jC), P := A_{L-1}/G, Q := jC/G and g := gcd(q+4, c). Then:

(a) c·A_{L-1} = j(q+4)·C, equivalently q·A_{L-1}^2 = k(q+4)·C^2.

(b) P = (q+4)/g and Q = c/g. The number D := P^2 - uQ^2 = 4(q+4)/g^2 is a **positive divisor of 4u**, and

    q = 4uQ^2/D,   q+4 = 4P^2/D,   X = 2(P^2+uQ^2)/D,   c = 4PQ/D,   ε = (P + Q√u)^2/D.

(c) With z = fP''/w_L and j = fÃ/w_L (both from (F2)), P/Q = A_{L-1}/(jC) = aP''/(zC) = a·w_L/(f·C).
   So (q+4)/c = a·w_L/(fC). The only data entering here are a, f and the first L-2 inner digits.

(d) **q < 4(L-2)^2·C_{L-1}^2.** More precisely q ≤ 4u f^2 C^2/D. Note that C_{L-1} is the continuant of b_1..b_{L-2}
   (C_1 = 1, C_2 = b_1, C_{i+1} = C_ib_i + C_{i-1}b_{i-1}). It does not involve a, b_{L-1}, t or q.

(e) Exact product of fractional parts: Θ_{L-1} = ∏_{h=0}^{L-2} frac(x_h) = 2jC(1+ε^{-1})/c.

**Proof.**

(a) By (F1), U_{L-1}/U'_{L-1} = ε. The element 1+ε = (q+4+c√u)/2 satisfies (1+ε)' = 1+ε^{-1} = (1+ε)/ε. Hence
U_{L-1}/(1+ε) equals its own conjugate, so it is rational: U_{L-1} = μ(1+ε) with μ ∈ Q (μ > 0 since U_{L-1} > 0).
Compare coordinates on the basis 1, √u (recall r = j√u): A_{L-1} = μ(q+4)/2 and jC = μc/2. Eliminating μ gives
cA_{L-1} = j(q+4)C. Square this and use c^2 = q(q+4)/u and k = j^2u: q(q+4)A^2/u = j^2(q+4)^2C^2, so
qA^2 = k(q+4)C^2.

(b) By (a), A_{L-1}/(jC) = (q+4)/c. Both P/Q (dividing by G) and ((q+4)/g)/(c/g) are the lowest-terms form of the
same positive rational, so P = (q+4)/g and Q = c/g. Then

    D = ((q+4)^2 - uc^2)/g^2 = ((q+4)^2 - q(q+4))/g^2 = 4(q+4)/g^2 > 0,

so g = 4P/D. From uc^2 = q(q+4) we get q = uc^2/(q+4) = u g^2Q^2/(gP) = ugQ^2/P = 4uQ^2/D. Since
gcd(D,Q) = gcd(P^2,Q) = 1 and q = 4uQ^2/D is an integer, D | 4u. Then q+4 = 4(uQ^2+D)/D = 4P^2/D,
X = q+2 = 2(P^2+uQ^2)/D and c = gQ = 4PQ/D. Finally
(P+Q√u)^2/D = (P^2+uQ^2)/D + (2PQ/D)√u = X/2 + (c/2)√u = ε.

(c) A_{L-1} = aÃ and P_{L-1} = aP'', so z = jP''/Ã, hence j = zÃ/P'' and f = j - z = z·w_L/P''. Therefore
z = fP''/w_L, j = z + f = fÃ/w_L, and A_{L-1}/(jC) = aÃ/(jC) = a w_L/(fC) = aP''/(zC).

(d) Q is the reduced denominator of a w_L/(fC), so Q | fC and Q ≤ fC. By (b), q = 4uQ^2/D ≤ 4uf^2C^2. By (F2),
f√u < L-2, so uf^2 < (L-2)^2. The independence of C_{L-1} from a is the recursion for C (C_0 = 0, D_0 = 1, so the
first digit a never enters C_i).

(e) By (F3), A_{L-1} - Cr = U'_{L-1} = Θ_{L-1}, since L-1 is even. Divide by C and use (a):

    Θ_{L-1}/C = j(q+4)/c - j√u = (2j/c)·((q+4) - c√u)/2 = (2j/c)(1+ε)' = (2j/c)(1+ε^{-1}).  ∎

*Remark.* (b) says the odd distinguished branch occurs exactly when the "Hilbert-90 generator" U_{L-1} of ε, divided
by its content G, has norm D | 4u. (a) also shows that the squarefree part of q(q+4) equals that of k with no extra
input: q(q+4) = 16kA^2C^2/Δ^2, where Δ = N(U_{L-1}) = A^2 - kC^2 = G^2·D.

## C2 — PROVED. The prefix b_1..b_{L-2} and (f,u) determine everything

**Statement.** Same hypotheses. Let ρ := A_{L-1}/P_{L-1} = Ã/P'' = j/z. Then

    t = 2ρ·b_{L-1}·C_{L-1},    q = t + 2ρ·b_{L-2}·C_{L-2} - 2,

and hence

    b_{L-1} = (z(q+2)/(2j) - b_{L-2}C_{L-2}) / C_{L-1},    2C_{L-1}b_{L-1} < q < 4(L-2)^2 C_{L-1}^2,

so b_{L-1} < 2(L-2)^2·C_{L-1}. Consequently, for a fixed inner prefix (b_1,…,b_{L-2}) and a fixed pair (f,u) with
1 ≤ f < (L-2)/√u, u < (L-2)^2 squarefree, the following are uniquely determined, in this order:
* j = fÃ/w_L and a = ⌊j√u⌋;
* q, from C1(b),(c), that is q = 4u/(R^2-u) with R = a w_L/(fC);
* b_{L-1} and t, from the formulas above.

Each prefix therefore has at most (L-2)^3 completions on the odd distinguished branch, all given by explicit formulas.
The first-digit condition reads f√u·Ã < b_1·w_L, because b_1 > j√u.

**Proof.** By (F4) and η = ε = 1+α, compare the coefficients of α and of 1, using A_LD_L - B_LC_L = -P_L (L odd):

    2B_LD_L/(tP_L) = 1,   A_LD_L + B_LC_L - qP_L = P_L.

So t = 2B_LD_L/P_L and q = (A_LD_L + B_LC_L)/P_L - 1 = 2A_LD_L/P_L. These are Lean's t = G/δ and q = Ht/(E+δ).
Substitute B_L = A_{L-1}b_{L-1}, D_L = C_{L-1}b_{L-1}, P_L = P_{L-1}b_{L-1} and
A_L = A_{L-1}b_{L-1} + A_{L-2}b_{L-2}. This gives t = 2ρb_{L-1}C_{L-1} and
q = t + 2A_{L-2}b_{L-2}C_{L-1}/P_{L-1}.

The determinant at index L-1, which is even, gives A_{L-1}D_{L-1} - B_{L-1}C_{L-1} = P_{L-1}, that is,
b_{L-2}(A_{L-1}C_{L-2} - A_{L-2}C_{L-1}) = P_{L-1}. Hence A_{L-2}b_{L-2}C_{L-1} = A_{L-1}b_{L-2}C_{L-2} - P_{L-1}, which
gives the formula for q.

Solving for b_{L-1} gives the displayed formula (ρ = j/z). Then q > t, because q - t = 2ρb_{L-2}C_{L-2} - 2 > 0, and
t = 2ρb_{L-1}C_{L-1} > 2C_{L-1}b_{L-1}, because ρ > 1. C1(d) gives the upper bound.

Uniqueness: ρ, Ã, w_L and C_{L-1} depend only on the prefix. By (F2) and C1(c), j = fÃ/w_L, and the floor gives a.
By C1(c), R := (q+4)/c = a w_L/(fC) is then known. Since R^2 = u(q+4)/q, q = 4u/(R^2 - u) is determined, and b_{L-1}
and t follow. The counts come from f < L-2 and u < (L-2)^2. ∎

*Comparison with earlier results.* B-construct C8 parametrizes the condition (i) branch η = ε by one free parameter
r = b_{L-1} for each prefix. C2 shows that (ii) fixes that parameter. Round-3 B-distinguished C7–C9 (NB) bound
b_{L-2}, b_{L-1} given b_1..b_{L-3}; C2 is the complementary explicit formula.

## C3 — PROVED. Divisibility consequences

Same hypotheses.

(a) **2a | z·u·c**, i.e. a | A_L = zuc/2.

(b) **(q+4)/gcd(q+4,c) divides a·gcd(P'', w_L)**, and **c/gcd(q+4,c) divides C_{L-1}·gcd(z,f)**. In particular,
   for f = 1, c/gcd(q+4,c) divides C_{L-1}. For odd q, write q = c_1^2u_1 and q+4 = c_2^2u_2 with u_1, u_2 squarefree;
   then c = c_1c_2 and the statements read c_2u_2 | a·gcd(P'',w_L) and c_1 | C_{L-1}·gcd(z,f).

(c) For every odd prime ℓ with ℓ | j and ℓ ∤ f:
   * ℓ | X, and -u is a nonzero square mod ℓ (this is NB13's B_u(j) | f);
   * ε^2 ≡ -1 (mod ℓ) in Z[(1+√u)/2]/ℓ, so the order of ε modulo ℓ is exactly 4;
   * v_ℓ(A_{L-1}) = v_ℓ(jC_{L-1}), equivalently v_ℓ(aP'') = v_ℓ(C_{L-1}).

**Proof.**

(a) By (F2), U_L = z√u·ε = zuc/2 + (zX/2)√u. Comparing with U_L = A_L + C_L j√u gives A_L = zuc/2 (and
C_L = zX/(2j)). Since A_1 = a, A_2 = a(b_1+1) and A_{i+1} = A_ib_i + A_{i-1}b_{i-1}, a divides every A_i with i ≥ 1.

(b) P/Q is the reduced form of both aÃ/(jC) and aP''/(zC) (C1(c)). So P divides aÃ and aP'', hence divides
a·gcd(Ã,P'') = a·gcd(P''+w_L, P'') = a·gcd(w_L, P''). Likewise Q divides jC and zC, hence divides
C·gcd(j,z) = C·gcd(z,f). By C1(b), P = (q+4)/g and Q = c/g with g = gcd(q+4,c).

For odd q, gcd(q,q+4) = 1, so c = c_1c_2, u = u_1u_2 and gcd(c_1, c_2u_2) = 1. Then
g = gcd(c_2^2u_2, c_1c_2) = c_2, so P = c_2u_2 and Q = c_1.

(c) Since ℓ ∤ f, ℓ ∤ z = j - f. NB13 gives H | fX with H = j, so ℓ | X. Then X^2 - uc^2 = 4 gives -uc^2 ≡ 4 (mod ℓ),
so ℓ ∤ uc and -u ≡ (2/c)^2. Next, ε = X/2 + (c/2)√u ≡ (c/2)√u, so ε^2 ≡ c^2u/4 ≡ -1 (mod ℓ).

For the valuations: ℓ ∤ D because D | 4u. If ℓ | Q, then ℓ | X = 2(P^2+uQ^2)/D gives ℓ | P, which contradicts
gcd(P,Q) = 1. So v_ℓ(Q) = 0. Since ℓ ∤ X - 2 + 4 = q+4 (as ℓ | X), v_ℓ(P) = 0. Hence
v_ℓ(A_{L-1}) = v_ℓ(G) = v_ℓ(jC). Finally A_{L-1} = jaP''/z with ℓ ∤ z. ∎

## C4 — PROVED. The case L = 5 explicitly

Let L = 5 and let (b_1,b_2,b_3) be the inner prefix, with P'' = b_1b_2b_3, w := b_2b_3 + b_2 + b_3, and

    Ã = b_1b_2b_3 + b_1b_2 + b_1b_3 + b_2b_3 + b_2,   w_5 = Ã - P'' = b_1b_2 + b_1b_3 + b_2b_3 + b_2,
    C_4 = b_1·w,   C_3 = b_1(b_2+1).

Then a genuine odd distinguished tail with L = 5 requires all of the following.

(i) u ∈ {2,3,5,6,7}; f = 1, except that f ∈ {1,2} when u = 2 (NB13).

(ii) **Egyptian equation** f/z = 1/b_1 + 1/b_2 + 1/b_3 + 1/(b_1b_3) = w_5/P''. Equivalently w_5 | f·b_1b_2b_3, with
    z = f b_1b_2b_3/w_5 and j = fÃ/w_5.

(iii) a = ⌊j√u⌋ ≤ b_1 - 1, and b_1 > j√u.

(iv) **Pell divisibility**: N_5 := a^2w_5^2 - u f^2 b_1^2 w^2 > 0, and N_5 divides 4u f^2 b_1^2 w^2. Then
    q = 4u f^2 b_1^2 w^2 / N_5. Writing γ = gcd(a w_5, f b_1 w), N_5 = γ^2 D with D | 4u.

(v) b_4 = (z(q+2)/(2j) - b_1b_3(b_2+1))/(b_1w) is an integer ≥ b_3, and t = 2(j/z) b_4 b_1 w is an integer.
    Moreover 2b_1wb_4 < q < 36 b_1^2 w^2.

(vi) (q+4)/gcd(q+4,c) divides a·gcd(b_1b_2b_3, w_5) (= a·w_5 when f = 1), and 2a | zuc.

**Proof.** Specialise C1–C3, using the continuant values A_4/a = Ã, C_4 = b_1(b_2+1)b_3 + b_1b_2 = b_1w and
C_3 = b_1(b_2+1). For (iv), q = 4u/(R^2-u) with R = aw_5/(fb_1w) (C1(c), C2). Here N_5 > 0 because R = (q+4)/c > √u,
and N_5 = γ^2 D by C1(b) applied to the reduced form of R. ∎

So **L = 5 is a problem about three integers b_1 ≤ b_2 ≤ b_3** (with five choices of u). The Egyptian condition (ii)
and the Pell condition (iv) are both codimension-one integrality conditions. No inequality among (i)–(vi) is violated
at the real level: see C7 for the first-order consistency check.

*Remark (parity of q).* For u ∈ {2,3,6,7}, every solution of X^2 - uc^2 = 4 has X even, because X odd would give
uc^2 ≡ 5 (mod 8), and uc^2 mod 8 lies in {0,2}, {0,3,4}, {0,6} or {0,4,7} respectively. So for these u, q is even.
Odd q with u ≤ 7 occurs only for u = 5 (e.g. q = 5, 45 = 3^2·5).

## C5 — COMPUTED. The defect-integrality condition (S1) never holds on genuine orbits in large ranges

(S1) is the condition "z = jP_{L-1}/A_{L-1} ∈ Z". It is necessary by (F2), and it depends only on b_0..b_{L-2} and j.
By (F2), u < (L-2)^2 is also necessary. So for each odd L and squarefree u < (L-2)^2 one may scan k = j^2u.

`scan_s1.py` follows the exact orbit of √(j^2u) using integer triples (p,s,d) with x = (p+s√k)/d and floor
(p + isqrt(s^2k))//d, both exact. It tests A_{L-1} | jP_{L-1} at every odd L. It also counts the j for which the
inequality part f_real := j(A-P)/A ≥ 1 holds, to show that the integrality is what fails.

Commands (from this folder): `py -X utf8 run_scans.py 8`, which runs `py -X utf8 scan_s1.py U 1 J LMAX` for the jobs
below. Raw outputs are in `out_s1_*.txt`, collected in `out_s1_ALL.txt`.

| L | u (all squarefree in range) | j ≤ | (S1) hits | j with f_real ≥ 1 (examples) |
|---|---|---|---|---|
| 5 | 2,3,5,6,7 | 10^7 | **0** | u=2: 1,840,559; u=3: 881,394; u=5: 159,044; u=6: 54,882; u=7: 13,630 |
| 7 | 2,3,5,6,7,10,11,13,14,15,17,19,21,22,23 | 2·10^6 | **0** | u=2: 470,471; …; u=21: 4; u=22,23: 0 |
| 9 | all squarefree 2..47 | 10^6 | **0** | u=2: 245,729; …; u=33: 1; u ≥ 34: 0 |

**Consequence (COMPUTED + C1/F2).** An odd distinguished tail with L = 5 needs j > 10^7, hence
b_1 > a ≥ ⌊10^7√2⌋. With L = 7 it needs j > 2·10^6, and with L = 9, j > 10^6. Earlier coverage (forward scan
k < 10^6, NB13 B-construct C7) corresponds only to j < 10^3 for these u.

Also `py -X utf8 s1_all.py 200000 9` checks all nonsquare k ≤ 2·10^5 (all u) at L = 3..9. There is no (S1) event at
any odd L. As a positive control for the divisibility code, the same test does fire at the even index L = 6
(k = 3125, 142805), where the odd-L defect is irrelevant.

## C6 — COMPUTED. Identity checks, and the role of the orbit floors at L = 5

(a) `py -X utf8 verify_identities.py 5 12 400` and `py -X utf8 verify_identities.py 7 5 150` generate every ordered
distinguished word with first L-2 inner digits ≤ B and b_{L-1} ≤ R: 58,855 words at L = 5 and 12,754 at L = 7. For
each word they take t, q from Lean's formulas and the integral proxy radicand k = a_min^2·κ. As in A-global C8, a proxy
is not a genuine orbit. On all of them the script asserts exactly:
* (S1) and f ≥ 1;
* C1(a)–(c), with D | 4u, P = (q+4)/g, Q = c/g, q·D = 4uQ^2, (q+4)D = 4P^2, cD = 4PQ;
* C1(e) in algebraic form;
* the unconditional bound q·D ≤ 4uf^2C^2;
* C2's formulas for t, q, b_{L-1};
* C3(a), C3(b) (general and odd-q forms) and C3(c).

All pass. The f-bound and C1(d) are not asserted, since they need a genuine orbit (b_1 ≥ a+1).

(b) `py -X utf8 egypt5.py U F 300` drops the orbit and solves the L = 5 Egyptian equation C4(ii) with the window
b_1 > j√u. For u = 2, f = 1 there are 67,088 solutions with z ≤ 300. Of these, **11 also satisfy the Pell
divisibility C4(iv)**: z, j, a, (b_1,b_2,b_3) = (8, 9, 12, (16,33,33)), (10, 11, 15, (25,34,34)), …,
(288, 289, 408, (576,1153,1153)). None of them agrees with the actual orbit of √(j^2u). Several are "ghosts" of good
cases: k = 162 has orbit 12, 16, 32, 32, … against the Egyptian triple (16,33,33).

`py -X utf8 egypt5_full.py 2 1 300` shows that all 11 give **b_4 < 0** in C4(v): the Pell value of q is far below
2b_1wb_3. For u = 7 there are 829 Egyptian-window solutions with z ≤ 300 and none satisfies Pell.

So C4 (i)–(iv) alone are consistent; any proof for L = 5 must use the size or ordering in (v), or the orbit floors.

(c) `py -X utf8 egypt_orbit.py U 300000` asks only whether the orbit's digits satisfy w_5 | f·b_1b_2b_3 (f ≤ 2), for
any z. For u = 2,3,6,7 this never happens for j ≤ 3·10^5. For u = 5 it happens 372 times. All of these are orbits with
b_1 = b_2 far outside the window, for example j = 89: (199, 19800, 19800, 79204), where z' = 8800 ≠ j-1.

## C7 — DEAD END. "Pell growth of q versus polynomial digit constraints" does not close the branch as stated

The target suggested combining the boundedness of u (NB13), the exponential growth of q = X - 2 along the Pell
sequence of u, and the polynomial size of the digits and of f. Precise reasons this fails:

1. **No family to grow along.** By C2, once the inner prefix (b_1..b_{L-2}) and (f,u) are fixed, q, b_{L-1}, t are
   unique. B-construct C8's free parameter b_{L-1} is fixed by (ii). So no sequence of solutions with growing q exists
   for exponential growth to contradict.
2. **Sizes are consistent.** C1(d) and C2 give 2C_{L-1}b_{L-1} < q ≤ 4uf^2C_{L-1}^2, so Q = √(Dq/(4u)) lies in
   [√(D·C·b_{L-1}/(2u)), fC]. This window always contains Pell coordinates (of order log C of them), and the prefix,
   hence C, is unbounded: F2 only gives j < b_1/√u. To first order, every identity in C1–C4 is automatically consistent
   for a genuine orbit with large b_{L-1}: the Pell closeness R - √u = Θ_{L-1}/(jC) is C1(e). The obstruction is
   therefore purely integral (C5: f_real ≥ 1 for ~18% of j at u = 2, L = 5, yet (S1) never holds).
3. **The local unit argument fails.** One might hope that ε = U_{L-1}^2/Δ lies in Z[j√u] at each odd ℓ | j, so that
   ℓ | c, contradicting ℓ | X. C3(c) shows instead that every such ℓ (ℓ ∤ f) divides Δ = N(U_{L-1}), since
   v_ℓ(A_{L-1}) = v_ℓ(jC) ≥ 1. The surviving local condition is ε^2 ≡ -1 (mod ℓ), which is consistent: it only says
   the Pell index m is an odd multiple of ord_ℓ(η)/4.
4. **The pure algebra at L = 5 has solutions** (C6(b)). So no argument using only the Egyptian and Pell
   divisibilities can work; the ordering b_4 ≥ b_3 or the orbit floors must enter.

## C8 — CONJECTURED

(C8a) For every nonsquare k and every odd L ≥ 5, the orbit of √k satisfies A_{L-1} ∤ jP_{L-1}, i.e. (S1) fails. This
alone would close the odd distinguished branch of R1.H1. It is a statement about the first L-1 digits only. Evidence:
C5. Heuristically the probability is O(1/j^2) per j at L = 5 (one divisibility of size about j, and the Egyptian
coincidence), so the expected number of exceptions beyond j = 10^7 is tiny.

(C8b) (Weaker, L = 5.) For u ∈ {2,3,6,7} the orbit digits never satisfy w_5 | 2b_1b_2b_3. Evidence: C6(c).

## Reproduction

From `rounds/r05/B-pell-odd`:
* `py -X utf8 verify_identities.py 5 12 400`, `py -X utf8 verify_identities.py 7 5 150` (C6a, about 2 min)
* `py -X utf8 run_scans.py 8` (C5, about 15 min with 8 processes; outputs `out_s1_*.txt`)
* `py -X utf8 s1_all.py 200000 9` (C5 control)
* `py -X utf8 egypt5.py 2 1 300`, `py -X utf8 egypt5.py 7 1 300`, `py -X utf8 egypt5_full.py 2 1 300` (C6b)
* `py -X utf8 egypt_orbit.py U 300000` for U = 2,3,5,6,7 (C6c)
* exploratory: `scan_odd.py` (full tail test along j), `defect_dist.py`, `qint_nongood.py`.

All arithmetic is integer or `Fraction`. Floors use `math.isqrt`. There are no floating-point decisions; floats are used
only for printing.
