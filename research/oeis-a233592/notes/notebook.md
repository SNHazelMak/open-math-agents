# Verified notebook (verifier-accepted results only)
Numbered results accepted by a cross-family referee. Cite them as NB1, NB2 and so on. Upstream merged Lean results are
listed in notes/math.md section 1 and are not repeated here.

(empty: round 1 starts 2026-12-22)

## NB1 (round 1, A-escape C2, accepted by opus; Lean-verified 2026-12-22)
For a q-tail with least index N ≥ 5, b_i < (q-1)/2 for i ≤ N-2, hence w := j(q+2) - c b_0 > 2j. The Lean form is the
`exclusion` lemma in submit/oeis-a233592.R2.H2.R1.H1.lean (PR #334496). Stronger Lean form: if q is even,
b_0 = m and j q < c m, then no complete quotient satisfies x^2 = q (x+1).
Key tool: the conjugate sequence y_{n+1} = b_n/(b_n + y_n) with the invariant A x^2 = B x + C, A y^2 = -B y + C.

## NB2–NB5 (round 1, A-escape C6, C8, C9, C10; accepted by opus; paper proofs in rounds/r01/A-escape/report.md)
- C6: escape (no q-tail) for every nonintegral candidate with c ≤ 7, sharp. The target-tail exclusion also holds for
  reduced denominator ≤ 6, or 7 with q odd.
- C8: a nonintegral candidate ending at q needs w > 3j. If c | q+4 this forces 5j < c.
- C9: no lower constant tail when c is an odd prime power or c^2 | q+4.
- C10: nonintegral jq/c with w ≤ 3j forces a digit above q.
- C3/C7: a lower tail needs c ≥ 8; a late tail needs x_1 < floor(q/3) (q ≥ 10^4).

## NB6–NB8 (round 1, B-chain, C-ecf, D-compute; referee-accepted claims only)
- B-chain C4/C6 (referee astra): with word matrix [[A,B],[C,D]], E = AD+BC, P' = |det| and omega = alpha, condition (i)
  is equivalent to eta = (E - q theta + theta omega)/P' having norm 1, where theta = 2 B D / b_L. If eta is in Z[omega]
  then eta = (1+omega)^n.
  - n = 1 is the distinguished branch (R1.H1).
  - n = 2 is a rigid branch with E/P' = q^2+3q+1, and its two length-4 examples fail (ii).
  - The referee report (rounds/r01/B-chain/referee_v1.md) also proves that every length-4 unit branch fails (ii), leaving
    only the nonunit case.
  - Distinguished branch, every L: (ii) forces a continuant divisibility (generalising bottom_dvd). After the exact
    divisibility and j bound, 188 of 2998 L=5 words with prefix ≤ 20 remain.
- C-ecf C4 (referee opus): no rho=2 reduced quadratic is at Blazys distance 2 from any alpha_q. The proof is a gcd
  descent showing b(b-a)/(ab+a+b) is never a positive even integer for b > a ≥ 1.
- D-compute C2/C3/C7 (referee astra): (i)-families (1,m,4m), (1,1,m,12m), (1,1,1,m,30m), ... (q = 4m+2, 12m+6,
  30m+18, ...). 515 exact (i)-solutions, none satisfying (ii). Forward check: all non-squares k ≤ 10^5 for 60 steps
  have first hit at index 2 or none.

## NB9–NB12 (round 3, referee-accepted)
- A-fargap C10: under the R2.H2.R1.H2 hypotheses, w > 10j/3 (computer-free). C3: w > 169j/50 (even q) and
  w > 13j/4 (odd q), via exact certificates. C4: survivors at L = 4, 5 lie in listed residue classes, so N ≥ 7.
- B-distinguished C7–C9: on the distinguished branch, for each L ≥ 4 and fixed (b_1 .. b_{L-3}), only finitely many
  words satisfy (ii), with b_{L-2} and b_{L-1} explicitly bounded. Exhaustive searches found no (ii)-solution (L=5 with
  b_1 ≤ b_2 ≤ 22, L=6 with prefix ≤ 6, and so on). The referee showed every digit is bounded given L and b_1.
- C-nonunit C1/C2/C4/C5: v0^2 = eps N(v0) (1+omega)^2 eta, so eta is in Z[omega] iff N(v0) | v0^2. Exact (ii)
  denominators on unit branches. An infinite ordered length-6 n=2 family fails (ii). b_1 = 1 implies k in {2,3}.
- D-oddq: exact data to q = 2*10^5; the referee proved the parity-free first-digit inequality. Data in rounds/r03/D-oddq.

## NB13–NB15 (round 4, referee-accepted)
- A-global C4: on the distinguished branch the defect f = H - z is a positive integer with f < L-3 (even L, so L=4 is
  impossible) and f < (L-2)/sqrt u (odd L), and B_u(H) | f. C3: a row divisibility on all unit branches. C5: the
  factorisation extends to every unit branch, giving a second-branch test for odd L with q squarefree.
  (rounds/r04/A-global)
- B-construct C2/C4/C8: closed forms and norm identities on every unit branch n, and a complete generator from the
  first L-2 digits. Theorem K: when n ≡ L mod 2, each odd prime of q+4 not dividing the inner digits forces a high power
  of itself into a. C7/C9: no late hit for k < 10^6; unit branches n = 2..10 searched exhaustively at L = 5..10 with no
  (ii)-word.
- C-pvaluation C1: R^2 | den rho on the even-length distinguished branch.

## NB16–NB18 (round 5, referee-accepted)
- A-defect-even C5 (with C6 as a second proof): the distinguished branch of R1.H1 at even length L = n = 6 is
  impossible. C6/C7/C10: cut divisibilities at every even length (U | z, f ≡ a mod U), modular constraints.
  C3: L = 8 is excluded through a = 2000.
- B-pell-odd C1–C3, C5: odd-L Pell normal form q = 4uQ^2/D with D | 4u, and q < 4(L-2)^2 C_{L-1}^2. Prefix plus
  (f,u) determines everything. Exact scans: L = 5 (u in {2,3,5,6,7}, j ≤ 10^7), L = 7 (u < 25, j ≤ 2*10^6) and
  L = 9 (u < 49, j ≤ 10^6) all fail the integrality condition z = j P_{L-1}/A_{L-1}.
- C-assemble-H1 C4/C5: length 5 reduces to Nu(j-1) = p or Nu(j-2) = 2p, with finite fibres per j.

## NB19–NB21 (round 6 tournament, referee-accepted)
- r06 test1 C1/C2: odd-length norm expression lambda(lambda S + 2z)/S = a^2/u has squarefree reduced denominator. At a
  prime with ord(d) > ord(z) its valuation is ≤ -2, so the middle inner digit d divides z, contradicting 0 < z < H ≤ d.
  This closes the **distinguished branch at L = 5** and recovers L = 6. C3–C6: endpoint, splitting, reconstruction and
  separation lemmas (rounds/r06/test1).
- r06 test3 C9 (with C1–C8): every length-4 non-unit tail is excluded. Combined with NB6–8, a **least onset N = 5 is
  impossible: preperiod ≤ 5**. Also: the fundamental-unit ceiling holds through index 3; q ≤ h^4 for non-power
  comparisons (rounds/r06/test3).
- r06 test2 T2/T4/T6: for i ≥ 1, Tr x_i is in Z iff Tr x_i = b_i (the event lemma). U_{j-1} | den Q_j. U_1 V_1 ≥ 3 for
  non-good k. Gap-two denominator propagation, so the last integral trace before a tail is isolated (rounds/r06/test2).

## NB22–NB24 (round 7 tournament, referee-accepted)
- r07 test1 C1–C10: a unit-contact array for R1.H2. Non-singular backward transport. For non-unit tails of fixed
  length with bounded (P, b, s), finitely many fibres. At length 5, contact denominators are excluded through 1000.
- r07 test2 C1, C2, C4: Newton hits near rational affine gaps are excluded uniformly in length (polynomial Pell rigidity,
  Gaussian denominators). The exponent fix in C3 needs B ≤ W/100.
- r07 test3 C2, C4–C7: folded-word complementary factors; a height identity on every branch; a late tail forces
  H(rho) < (b_1-1)^2 b_1^2, a window for J, a polynomial ceiling on t, and some prime of b_1 dividing C G.

## NB25–NB27 (round 8 tournament, referee-accepted)
- r08 test1 C15/C16: on the distinguished branch (R1.H1) every length is excluded when the complementary target N
  (N = B0/gcd(B0,j) for even L, N = B0 t0 for odd L, with c = gcd(q,4) A0 B0 and u = s0 t0) is a prime power. In
  particular this holds for every q with (q+4)/gcd(q,4) a prime power. C14: large prime factors of N must divide L0, with
  a bound. C17: at long lengths N needs at least three prime factors. C1–C8: Engel-division cut rules. (rounds/r08/test1)
- r08 test2 C1, C2, C9–C11: two-ray height identities. Length-5 power branches with 2-and-one-odd-prime support are
  excluded. lcm inequality ⇔ tI > Q+4.
- r08 test3 P4, P7: the rho=2 node parametrisation, and a numerator bound with a unique equality case at (2,2,12;16).

## NB28–NB30 (round 9 rung ladder, referee-accepted)
- r09 A-H2-n5 C1–C8: at non-distinguished length 5, the whole zero-defect third-power branch is excluded. F=1 forces
  M=5, sf(k) ≤ 183, z ≡ 26 mod 54, h ≡ 13 mod 18, and is excluded for q ≤ 10^48. Second-power offsets have finite
  fibres; A ≤ 100 is excluded.
- r09 B-H1-n7 C1–C9: at distinguished length 7 (and every odd L ≥ 7), N0 does not divide b w, so the complementary
  target has at least 3 prime factors, with explicit sixth-root lower bound.
- r09 C-H1-n8 C2, C5: a prime-by-prime solvability criterion for the free last digit at n = 8, and n = 8 excluded for
  every m ≤ 20000. The referee showed all 394 local survivors fail the global test R | 2zN.

## NB31–NB33 (round 10 teams, referee-accepted)
- r10 T1 C3–C5, D2–D7: the non-distinguished length-5 third-power branch is closed (given NB26/NB28). The offset-two
  m=v second-power fibre is excluded by exact integer certificates on 19 conics (233 sub-intervals).
- r10 T2 P5: at every length, a distinguished word on a genuine orbit gives a q-tail iff beta and t are integers
  (beta = z q/(2A') - D'/C' for even L). n = 7 (H ≤ 24) and n = 8 survivors all fail R | 4 gcd(k, N^2).
- r10 T3 P2, P5: an odd-q hit forces v2(P) + v2(j) odd and c' | P. gcd(c, q+r) | r(r-4).

## NB34–NB37 (round 11, referee-accepted)
- r11 C C1–C4: R3.H2.R1.H2.R1.H1 holds vacuously because the endpoints m and t each occur once and are distinct.
  R3.H2.R1.H1.R1.H1 holds because the interior matrix is unimodular, giving H h^2 = q and
  4m^2 k = R^2((R+1)^2 + 4H), then H | 4 and every case fails. Lean PRs #379685 and #379688.
- r11 A C1, C3–C8: a general rigidity identity r^2 - H^2 = qz(q - pr), r ≡ K0 mod q. A two-step Vieta argument gives
  R2.H2.R1.H2.R1.H2 at n = 4 (paper proof). Finitely many three-digit extensions per prefix; cutoffs.
- r11 A C2 / B C4, C5 (dead ends): the one-step squeeze fails, with witnesses (8,8,15,50;52) and (5,7,9,9,10,132;143).
- r11 B C2/C3: infinite non-unit length-5 families excluded (H does not divide 2U or 2(U+1); monic radicand certificate).
