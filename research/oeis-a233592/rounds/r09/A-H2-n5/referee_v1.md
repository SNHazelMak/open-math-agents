# Referee report — r09/A-H2-n5 (length-five non-distinguished words)

Adversarial referee, different model family from the author. **Overall verdict: accept.**

The report doesn't close the length-five rung, and it says so in C9. The new results that I checked completely are:

- **C2:** the whole zero-defect exponent-three branch is impossible, uniformly in z.
- **C3:** at F = 1 the second defect is forced to be M = 5, which fixes the parities.
- **C4:** at F = 1, a 3-adic analysis bounds the field, giving sf(k) ≤ 183, z ≡ 26 (mod 54) and h ≡ 13 (mod 18).

Together with the exact Pell enumeration (C5), this excludes the exponent-three branch through q = 10^48.

C7 (an A-bound on the exponent-two branch) is correct, but it cites a divisibility, Z | nh, that the r08/test2 referee marked false as stated. The divisibility is true for genuine words, but it needs a one-line proof. So C7 is **minor**.

All scripts and logs are in `referee_v1/`.

## 1. Mechanical screen

| check | command | result |
|---|---|---|
| author algebra and boxes | `py -X utf8 -B check.py` | `Symbolic identities: OK`. Shape counts **[13476, 2205]**, with sole ordered word (0,2,2,8,12,15,20,42,43). Large-box parity **[311262, 155860, 155611]**. Mod 162: **27**. Second power A ≤ 100: n=1 **[22648, 2351, 0]**, n=2 **[328, 2, 0]**. Matches the report (54 s). |
| author Pell | `py -X utf8 -B fields.py` | counts **[111, 2391, 340, 65, 0, 0]**. Matches C5 (3 s). |
| independent algebra | `py -X utf8 -B referee_v1/ind_check.py` | My own sympy identities pass for: F=1 T, HK, HX, K+D, the M>4 polynomial, R, C*, U*, JN−TH, the residues of R mod 9 and 27, q+4 and T mod 9; F=0 WH=zD+1, K+D, HK, HX; the C7 expansion and the (j−A) factorisation. |
| independent check of (1) | same script | Rational shapes (F, z, h, m) were folded back from x_5 = tα/q through (d, v, m, p) in exact Q(S) arithmetic: **300 random shapes**. In every case Tr(x_0/a) = 0 holds identically. Also k/a² = −N(1+1/x_1) satisfies (1) and (pV√k/(aT))² = q(Q+1)²/((q+4)(Q−1)²), the E³ condition. This checks (1) without using the continuant formula U_4 = aT + pV√k. |
| independent bounds | same script | **C2:** X < hz³, J < 1.1hz², q+4 > hz⁴, h² < 3z³ and r/s < 2√z for z in 1001..4000. **C3:** M_lo > 4 at r/s = K/D, and M < 6 on all of r/s ≤ √(2X/J), checked exactly for every (z,h) with 1001 ≤ z ≤ 3000. **C4:** 0 < 500U* < JN on the same box. |
| C7 falsifier | same script | All second-power shapes satisfying the r08/test2 C4 relations plus integral v and d and the ordering, for A ≤ 8, e ≤ 150, n ∈ {1,2}: **47 shapes, 0 with e ≥ bound, 0 with Z ∤ nh**. |
| independent Pell and divisors | `py -X utf8 -B referee_v1/pell_check.py` | λ comes from sympy `diop_DN(u,4)` and `diop_DN(u,1)`, with a brute-force minimality check for c < 20000. Prime factors were confirmed with sympy `isprime`. Result: **111 fields, 2391 pairs**, of which 1835 have q > 10^12. With only the weak filters (z > 1000, z−1 ∣ q, z⁴ < q < 2z⁴, integral h, z ≤ h, h² < 2D+5/z), **0** F=1 shapes survive. This needs no residue condition from C4, so it is stronger than C5 and depends only on sf(k) ≤ 183 (338 s). |

## 2. Line by line

**Scope paragraph.** The transfer from the Lean statement and the NB6 criterion is standard. The trace and square identities are re-verified by `check.py`, and my folding agrees. a ≥ 2 and p ≥ 3 come from r04/B-construct C6, and "bad case" is a valid WLOG. β_4 ∈ {E, E², E³} at length five is r08/test2 C10's closing paragraph (accepted by the r08 referee). Fine.

**C1 (accept).**

- (r,s) lowest terms with r/s = X/l. Then rJ = 2s(p+1) gives s | J.
- vKs = mDr with gcd(s, m) = 1 (since s | m+1) and gcd(s, r) = 1 gives s | D.
- l | (D/b)X (r08/test2 C7 (1)) gives s | D/b, so s | c* = gcd(J, D/b), which is odd and coprime to b by r08/test2 C8.

Derivation of (1). Squaring pV√k/(aT) = (E³−1)/(E³+1) and substituting V = mW(Q+1)/K, 2lT = mHX(Q−1) and 2p = Ku/b gives 4kp²l²W²(q+4) = a²K²H²X²q. Hence k u² s² W²(q+4) = a² b² H² r² q. I re-derived this by hand and confirmed it independently on 300 folded shapes (above).

Coprimality.

- Since HK = JW+2 = q+3+D and s | J, D, we get q ≡ −1 (mod s) and HK ≡ 2 (mod s). With s odd, s is coprime to q and H.
- So s² | a², i.e. s | a.
- b | K, D gives q+4 ≡ 1 (mod b).

The step is correct and the identity is new.

**C2 (accept).** Hypotheses from r08/test2 C6 and C8 (z ≥ 4 for h ≥ z; F = 0 parity) hold for z > 1000.

Coprimality checks, all verified:
- q = hWH + z − 1 ≡ −2 (mod z+1), and z+1 is odd.
- HK ≡ 2 (mod z+1) and X ≡ −K (mod z+1), so z+1 is coprime to H, b and r.
- gcd(q+4, H) | gcd(z+3, H) | 2, and H is odd.
- gcd(q+4, X) | z+1, and gcd(X, z+1) = 1.
- gcd(q, q+4) = 1 since q is odd.

Hence s²(z+1)²(q+4) | a². (Mutual coprimality of the three factors is not needed, since each is coprime to r²b²H²q.)

Size estimates.
- a² < (p+1)² ≤ (p+1)l = XJ/2.
- X < hz³, J < 1.1hz², q+4 > hz⁴ (WH = zD+1 > z⁴).
- These give 20s²z < 11h. With h² < 3z³ this gives s < 2z^{1/4}.

Complementary cut.
- l ≡ 1 (mod B_0) and X ≡ −W (mod B_0) give B_0 | r + sW, and b | z+h+2 (r08/test2 C8). So P* is an integer.
- P* > s since (z+2)W > z.
- r/s ≤ √(2X/J) < √(2z) gives r/W < 1/10.
- (s+1)hW < P*K ≤ (r+sW)(z+h+2) gives 0.9h < (s+0.1)(z+2), hence h < 1.23sz.

Contradiction: 20s²z < 11h < 13.6sz. NB26 (r08/test2 C10, z ≤ 1000) covers the rest.

All steps hold. This is a genuine uniform closure of a branch on which r08/test2 had only finite or smooth exclusions.

**C3 (accept).** z ≤ h < 1.42z for z > 1000. K/D ≤ r/s (v ≥ m) and r/s ≤ √(2X/J) < √2.

Integrality chain.
- n = b(r+sW)/K is an integer and br = cW + n.
- bs | T: s | z+h by s | c* | z+h; b | z+h+2; bs | D.
- h | cL + z + 3, nL = h + 2z + M + 2, and R = brL = (r/s)T = MK + h − z² + 5. Each step re-derived.

Bounds on M.
- M > 4 follows from the displayed cubic in y = h − z, which has positive coefficients for z > 1000 (sympy-verified).
- M < 1.42·3.44 + 1/0.999 < 6.

Parity. X and D are odd, so r and s are odd. At odd z, R ≡ h+1 while T ≡ h, which contradicts sR = rT. At even z, J even forces h odd, and then q is even. Correct.

**C4 (accept).**

Identities.
- suW = brH − 2n is equivalent to JW = HK − 2.
- U*W = RH − 2N and JN − TH = U* (symbolic).
- L | d_0, so P* | brH and (1) becomes kY*²(q+4) = a²P*²q.

gcd(P*, q+4) | 27. b and H are coprime to q+4, and a common prime of r and q+4 divides z+1. There X ≡ 2h+1 and R ≡ −9(h−1), and 2·9(h−1) = 9(2h+1) − 27.

B* integrality. This needs v_3: v_3(P*²) ≤ v_3(k) + min(v_3(q+4), v_3(P*²)) ≤ v_3(k) + 6. The report's phrase "gcd(P*², q+4) | 27²" is exactly this.

Size bound.
- P*/Z* = RH/(2N) = (p+1)TH/(JN), using R/T = 2(p+1)/J.
- U*/(JN) < 5/(3z) + (z+3)/z³ < 1/500, so B*Z*² < 729(500/499)² < 733.

Parity and denominator.
- P* | brH is odd and Y* | suW is odd, so Z* is even. Nonsquareness gives B* ≥ 2, so B* ≤ 183 and Z* ≤ 18.
- k/P*² < 1/3, and the 3-power denominator divides Y*²(q+4) with 3 ∤ Y*, so it divides q+4. This gives 9 | q+4.

Residues, all re-verified symbolically (my `sym_checks`):
- R ≡ 3i (mod 9) at z = −1+3i, h = 1+3j.
- q+4 ≡ 4h+2 and T ≡ h²+2 (mod 9) at z ≡ −1 (mod 9).
- R ≡ 9i (mod 27) at z = −1+9i, h ≡ 4 (mod 9).

Conclusion z ≡ 26 (mod 54), h ≡ 13 (mod 18), sf(k) ≤ 183. Correct. The scope is "F = 1, z > 1000", which together with C2 and NB26 is all that remains on the third power, as stated.

**C5 (accept, COMPUTED).**
- Using sf(q(q+4)) = sf(k), from the terminal field lemma, is legitimate.
- The group and index argument for λ and ε is right: the integral subgroup is generated by λ^d with d | 3.
- The cube-root search is sound.
- Divisor enumeration is complete given a correct factorisation. FLINT factors were also checked prime with sympy `isprime`, which is BPSW (no known counterexample but not a certificate). This is acceptable for a COMPUTED claim.

My independent rerun reproduces 111 fields and 2391 pairs. It finds **zero** F=1 shapes even without the C4 residue filters. Note that this only covers q ≤ 10^48.

**C6 (accept, COMPUTED).** All counts were reproduced. The z ≤ 100 box re-proves NB26 in that range by a different enumeration (over m). The mod-162 check is a consistency check of C4, not a proof, and the report presents it that way.

**C7 (minor).** The re-derivation is correct:
- e | AZ − n.
- u = (AZ−n)/e ≥ j.
- The expansion 2neA²(p+1) = e²u²b + neu(2b+j) + n²(b+j+2A) (sympy).
- e | n(b+j+2A) for n ∈ {1,2}, with the parity argument correct at n = 2.
- j/A < Z/e < 2 (needs L ≥ 2, which holds since L > A ≥ 1).
- b < 2A²(A+j)/j².
- Both final bounds, including the factorisation (j−A)(4Aj+2A²−j²).

**Gap:** C7 defines b = nh/Z as an integer by citing "Z | nh" from r08/test2 C4. The r08 referee explicitly marked that sentence **false** as stated in r08, with a counterexample that satisfies the shape relations but has non-integral d. It is true for genuine words: d = h(AZ−n)/(jZ) ∈ ℤ and gcd(Z, AZ−n) = gcd(Z, n) | n give Z | nh. My falsifier confirms Z | nh on all 47 enumerated integral shapes. The report must add this line instead of citing the flagged sentence.

Novelty: the result is new (it complements the fixed-e and fixed-Z finiteness in r08/test2 C4–C5) but modest.

**C8 (accept, COMPUTED).**
- The loop bounds follow from C7: u ∈ [j, 2A) and the sharpened b < 2A²(A+j)/u² via e/Z < A/u.
- The e-progression A²R = jue + n(j+2A) is necessary, and the modular-inverse handling (including period 1) is correct.
- The b-progression mod e/gcd(e,n) is correct.
- The final test p²(z−1) | N0²(z−1) + 2N0jZ is the r08/test2 C4 radicand equation.

Counts reproduced. This is a finite check (A ≤ 100) only.

**C9 (accept as a DEAD END).** At (26, 13): X = 8451 = 27·313, R = 972 = 27·36, q+4 = 236304 = 27·8752. The scope statement is accurate: unbounded F=1 third-power cases, exponent-two cases with A > 100 and e > 70, and all nonunit branches remain open.

## 3. What this does and does not do

New and proved:
- The F = 0 exponent-three branch at length five is closed for every z.
- The F = 1 branch is reduced to z ≡ 26 (mod 54), h ≡ 13 (mod 18), sf(k) ≤ 183, with M = 5.
- The F = 1 branch is exhaustively excluded for q ≤ 10^48.
- The exponent-two branch has finite fibres in A.

Lean H2 at n = 5 (R1.H2 restricted to length five) remains **open**: the F = 1 third-power tail above 10^48, the second power beyond the finite boxes, and every nonunit length-five tail are untreated. No preperiod improvement beyond NB20's ≤ 5 follows.
