# Referee report — r08/test1 (H1: finite Engel division of a Pell ray)

Referee: adversarial, different model family from the author. Overall verdict: **accept**. No board step is closed.
The strongest new results are C15/C16: on the distinguished branch, every length is excluded when the complementary
target N is a prime power. In particular this holds when (q+4)/gcd(q,4) is a prime power. The finite certificates
C8/C17 and the inequality chain C5–C7, C12–C13 are correct as written. C11, the proposed general multiplier barrier,
remains unproved, and the report says so honestly.

## 1. Mechanical screen (all exact; outputs in `referee/`)

| check | command | result |
|---|---|---|
| C9 ray scan | `python -B scan.py 1000000` | reproduced: 20,111,319 eligible. Upper/lower: 312/10,889 hypotheses met, 0/0 violations, 0/104 pass all cuts. Minimum ratios are 605925892/261 and 54351/124, as reported (`out_scan1e6.txt`) |
| C9 unit powers | `python -B scan.py units 5000 45` | reproduced: 2,424,141 eligible, 4 lower, 0 violations. Minimum is 148918560/261287 at (914941500, 339) (`out_units.txt`) |
| C8 certificate | `python -B certificate.py` | reproduced: odd 7,356, even 1,359,831, no assertion failure (`out_cert.txt`) |
| C17 certificate | `python -B certificate.py semiprime` | reproduced: 18,304 / 277,530, no failure (`out_semi.txt`) |
| digit generator | `referee/digits_check.py 2000` | the exact (X+Y√k)/D generator matches 400-digit Decimal on 1,993 random k ≤ 3·10^5 (12 digits each) |
| certificate logic | `referee/cert_recheck.py 120` | this is an independent rewrite **without** the early stop. It covers the full odd range of C8 (7,356 radicands, the same count) and even a < 120 at n = 9..19 (13,047 radicands). 0 integral z |
| C1/C2 algebra | `referee/ref_check.py` | for random coprime p/h: A = mp, C = mh, \|det\| = mE, digits nondecreasing, and (m_d, E^d) divides the content of M at every cut |
| C3/C6/C7 identities | same | vertex expansion of P(I) at every v; the two-step determinant X_nP_{n-2} − X_{n-2}P_n = w·T_{n-2}; and P_t = d_tP_{t-1} + d_{t-1}P_{t-2} |
| C10 | same | both examples are exact: digits, m, E, p² − kh², content 3 = z, complementary divisibility, no crossing at any cut, non-good k, correct side of r. F does not divide 4k |
| C14/C15/C16 | `ref_check.py 200000` | the C16 formulas for N were confirmed on 6,297,806 rays: N = B0/gcd(B0,j) on the lower ray, and N = B0 t0 = (q+4)/gcd(c,q+4) on the upper ray. Of the 2,010 rays meeting the C14 hypotheses, all satisfy E = E'eL0H', E'H' < h, E'e < h, e < H', (e,H') = 1, E < (a+1)h, and z < a or z < j. All 391 large-prime cases satisfy m > 2(a+1)h. All 175 rays with L0 \| z satisfy the C15 split r1r2 = N/(N,E') with min(r1,r2) > N/h, and the exact identity for z/J |

## 2. Line-by-line checks

* **C1.** I solved β_{L−1} = ε for A/C using sgn(A − rC) = (−1)^i. This gives α/(α+2) = S/(q+4), hence jq/c (odd i) and j(q+4)/c (even i), and F = 4p²/q or 4p²/(q+4). The Engel step gives M(b)(P',H') = ℓ(P,H), since P' + H' = P/e. Canonicity was checked: equal last digits would put b ≤ content ≤ z < H ≤ d_1. The inequality mF < p + rh < 2(a+1)h is correct.
* **C2.** I checked V = s·m(p,h) + b·m_d(p,h) ± E^d M_d v*. The norm U_L = zε or z√u·ε (r04 A-global C4, NB13) gives content² dividing z² or uz², so content divides z because u is squarefree. e_d | zH_{d−1} holds by the valuation argument. The prefix relations follow from adj(M_d)(p,h) ≡ 0 mod E_d. The upper-ray wording is clumsy, but the direct argument (E_d | zp and E_d | zhA_d) works.
* **C3.** The three-matrix product mod d is [[lr, lr], [0, 0]]. The independent-set expansion is verified, and so is the valuation argument (D > Z ⇒ R ≤ Z ⇒ the remote product has valuation ≥ D − Z). The n = 5 split is correct.
* **C4.** E_rV = \|P_r x − X_r h_*\| follows from the inverse of the sheared prefix. With e_t | zV (cut rule) and E_n | zh_* (from HE_n = zh_*) we get E_{t−2}e_t | zP_{t−2}. e_1e_2 | z holds because (e_1, h_*) = 1.
* **C5.** A = aP, C = X (odd L) and A = a(B_*P + X), C = B_*P (even L) are correct. m²F = Uδ, with δ = z√u/(s+y) or z/(s+y). The 2-adic and odd-prime argument for (H/g)² | F is correct, including the case q ≡ 2 mod 4. In the even case, e_0 = (a,p) divides g. E_{l+1} divides J by C4.
* **C6/C12/C13.** The expansion I_* = vR²/F_0 + 2vzλF_0P_*²/S follows from K − vλ² = 2vzλ/S (NB19 C1). Integrality uses R ∈ ℤ (C3), σ | bD_* − 2vHGz, and q_tθ_t ∈ ℤ. The bounds use S > w²bP_* (or wP_n) and \|θ_t\| = HVT_t/(P_tU + Q_tV) < H/d_{t+1}. In (4), the constants 10x²n⁴W⁴ and 10x⁵n⁴W⁴ were checked term by term (uH² < x², ug² < n², rB < x², B + 1 ≤ x, g < n).
* **C7.** ℓ_{n−1} = γ and ℓ_n = 1 because the penultimate pair is b(w+1)/w reduced. The second-term comparison in (3) needs F_0/w < 2g²U_0ρW²/d, which follows from w ≥ b > T_*/(2g²U_0W²). The author leaves this step implicit, but it is correct. ρ ≤ ∏(1 + 1/d_t) ≤ 1 + n/x_0, and B + 1 ≤ x_0 and r < B hold, with B ≥ a + 1 by r06/test1 C5.
* **C8/C17.** All numeric comparisons were recomputed: 18!/24, 100·21⁸, 1000² vs 24·5⁶, 200⁴ vs 24·7⁶, x² < 25g⁶ at n = 9, 15!/9! vs 10·17⁴, 65610/u², and 285610. The certificate ranges cover the residual cases. The early stop is valid because the per-step increment of the defect is < H/b. For C17, E' ≤ z/J when (N,E') = 1. Inner E_{n−2} | E' because the coprime pairs are determined by the remaining digits. A semiprime N forces (N,E') = 1 by (5).
* **C14.** E = E'eL0H', and telescoping gives E'H' < h and E'e < h. Also E < (a+1)h. A prime π ≥ h dividing N must divide L0. Then m/h > 2a^{i−2}(L0/h)²/(a+1), and the case a = 2, i = 5 is handled separately. This is correct, and C14 uses **no** orbit data.
* **C15.** L0 | (m_{i−1}, E^{i−1}) because E^{i−1} = b_{i−1} = L0H', so L0 | z by C2. Then N | E'eH', which gives the coprime split. Both factors exceed N/h because (N,E')r2 ≤ E'H' < h and (N,E')r1 ≤ E'e < h. The refinement identity is correct. C15 subsumes C14 for genuine words.
* **C16.** q/δ and (q+4)/δ are coprime, so c = δA0B0 and u = s0t0. Items 1–3 follow from C15, using N > (N/h)² > J²u on the upper ray. For exponent 1, item 1 overlaps upstream `reduced_squarefree_terminal`. It is new for higher prime powers and powers of 2 (distinguished branch only).

## 3. Remarks

These are minor and need no change. There is notation reuse: P is both a determinant and an inner continuant, J has different meanings in C5 and C14, and B is both a matrix entry and the left digit. C6/C7 are superseded by C12 but remain correct. C10 shows that the descent and divisibility constraints alone cannot give the barrier. Any proof of C11 must use F | 4k.
