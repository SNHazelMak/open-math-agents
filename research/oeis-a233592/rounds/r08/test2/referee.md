# Referee report — r08/test2 (adjacent-ray lcm inequality)

Adversarial referee, different model family from the author. Overall verdict: **accept**.

The new theorems that are fully in hand are C1 (exact adjacent denominator formula), C2 (sharp index-four family), C9 (two odd primes on the length-five exponent-three branch for z≥100), and C11 (the scalar inequality is exactly tI>Q+4). C4's finiteness theorem is true, but it asserts a false unused divisibility. C6's conclusion F∈{0,1} is true, but the written reason for F≥0 is false; the fix is one line. Nothing here proves the global lcm inequality, and no board step is closed. H2 is correctly left open.

## 1. Mechanical screen

Exact integer arithmetic. Logs: `referee/rerun_log.txt`, `referee/check.py`.

| check | command | result |
|---|---|---|
| dense | `python -B scan.py dense 5000000 6` | starts **4951417**, pairs **14854251**, failures at 4: **373**, later: **0**. Minima 3/5, **13/11** at k=857, **17/7** at k=247. No units |
| fields | `python -B scan.py fields 25000 12` | starts **371242**, pairs **3341178**, failures at 4: **5**, later 0 |
| edges | `python -B scan.py edges 30000 12` | starts **369709**, pairs **3327381**, failures **0** |
| deep | `python -B scan.py dense 2500 24` | starts **2055**, pairs **43155**, failures at 4: **8**, later 0 |
| offset | `python -B offset.py 100` | n=1: **15282** shapes, max m **4018795130294**, 23 integral D, no survivor. n=2: **64** shapes, max m **264732**, 0 integral D |
| third | `python -B third.py 1000` | F=0: **4365758 / 1426 / 1 / 1**, only word (z,h,p,m,v,d)=(2,2,8,12,15,20). F=1: **208508 / 12369 / 3 / 0** |
| floor signs | nonsquares k≤5000, depth 8 | 39440 steps, sign(F)=(-1)^i and the cross-term sign match, so the isqrt formula is exact |
| C1/C11 | nongood k≤3000, i=2..7 | 15006 steps, 0 failures of den Q, of c^2\|num(Q+4), of the unit criterion, or of I=4kV^2/(G_1 G_2) |

The C2 failures printed by the dense scan are exactly the family k=(6n+2)^2+8n+3. Replacing lcm by max, or h by the uncancelled determinant, was not re-tested; the report does not use those failures as a theorem.

## 2. Line-by-line

**C1 (accept).** The continuant identities z/w=x_i/y_i, T=(zw+1)/(z+w), and Q+4=4kP^2/(|F||G|) check by direct expansion (FG<0 on genuine prefixes; 39440 sign checks). For any place with v(p)=1, the exponent of p in d, e, and den Q is |v(z)|, |v(w)|, and |v(z/w)|. Same-sign places give v_p(h)≥min(|u|,|v_*|), with equality if the valuations differ; opposite signs give v(T)≥0. Hence 2v_p(m)=|u|+|v_*|-|u-v_*|, so den Q=de/m^2. Only u=v_* can put p into c, and then v_p(Q+4)=2v_p(c)≥0, so c^2 divides the reduced numerator, including at p=2. The monic polynomial X^2-(Q+2)X+1 makes the unit criterion equivalent to den Q=1, hence to d=e|h, and an unequal pair cannot satisfy lcm(d,e)|h. Not in NB1–NB18.

**C2 (accept).** 8(2a^2)-1=(8n+3)(54n+27), so the radicand is nongood. The three signed floor witnesses match the printed polynomials identically, and all are positive, so the first three digits after a are 9n+3, 72n+30, 72n+34. At index 4, 4A_3^2/|F_3|=16(216n^2+189n+41)^2/(8n+3) with the quadratic coprime to the denominator, and the resulting lcm/h is (8n+3)/(12n+5). Reproduced for n≤39. This is the stated cutoff, not a counterexample at i≥5.

**C3 (accept).** Every integer in the table was reproduced, including the two minima and the zero unit counts. The floor formula is exact, as above. No violation at indices 5–24 in the deep scan, nor in the field or edge scans. This does not prove H2.

**C4 (minor).** The finiteness theorem is true and new. From r07/test1 C4, L|z, j=J/e=nL-A, and R=(jZ+2n)/A is an integer because gcd(A,L)=1 and f+2=L(jZ+2n)/A. The bounds Z^2<3e^2 and eR≤Z^2+2nZ are correct (the e=1 and e≥2 cases also give the sharper R≤Z^2+2n used by the code, though that line is not written). The divisor claim j|n^2(2e-R)(2Z-R) holds: AR≡2n mod j gives j|A^2(2e-R)(2Z-R), and gcd(j,A)|n with n∈{1,2} removes A^2 in exchange for n^2. The exceptional cases R=2e and R=2Z do force eR>Z^2, so A is bounded there too. Fixed Z therefore bounds e, R, j, A, L and every later digit.

The sentence "in particular Z|nh" is false and unused. Counterexample inside the shape bounds: n=1, Z=2, R=2, e=3, j=1, a=6, p=7, h=23. This does not affect finiteness.

**C5 (accept).** The author's enumerator is complete for the proved bounds, and the rerun matches every printed count. The final test p^2|N_*^2+D is necessary: r07/test1 C4 rearranges to kp^2=N_*^2+2N_* jZ/(z-1). No survivor. For e≤70, Z^2<2e^2+2e/L≤2e^2+2e<10000, so Z≤100 covers those gcd's. This is a finite check, not a uniform exclusion.

**C6 (minor).** The defect identity is an identity, and the later bounds h>z-z/l-2/z, h≥z for z≥4, and the F≥2 analysis are correct. I rechecked: F≥2 forces D<z^2/2+3z/4 and hence h=z; F≥3 contradicts z^2<2D+5/z for z≥5; F=2 forces 2z+1|21, hence only z=10, and 284402=2·43·3307 cannot split into factors ≤560. The five small tuples are exactly those printed, and each violates oddness of A_0 or A_0<2(d+1)^2. Trial division shows 3307 is prime.

The sentence "F≥0 since t>d and z≥2" is false as a deduction: t>d is just h>d(1-z). The repair is immediate from the displayed formula. If F≤-1 then 1+Fz≤1-z<0, so d/h=(poly-F)/(1+Fz)<0. Thus F∈{0,1} is true, but not for the reason written.

**C7 (accept).** Equation (1) and B|m, B|2p are correct. For F=0 the cubic modulus against an O(z) left side is a genuine contradiction for large z. For F=1, once h/z→γ the coefficient c=[2s+u-b(2h-(z+1)^2)]/B is an integer tending to b^2/γ. Since s=O_b(z), solving for h gives h=γz+O_b(1), so C=b_0 h-bz is a bounded integer and can be fixed. The resulting linear factor of s must divide the quadratic, and evaluation at its root is (12x^2+8x-3)/((2x+1)^2(2x+3))≠0 for x≥1/√2. Fixed b therefore gives finitely many ordered words. Not a uniform bound on b.

**C8 (accept).** K+D=(z+h+2)W and J+GD=(z+h)H, both verified identically, and gcd(H,D)=1 in each case, so b|z+h+2 and c_*|z+h. The parity argument is correct: at F=0, X odd forces J even, hence z and h even, D≡2 mod 4, so 2|b and D/b is odd; at F=1, D is odd. Thus c_* is odd and coprime to b. The fixed-c_* argument is the same compactness argument as C7, and both terminal evaluations are impossible (z+2 does not divide a fixed integer; W(W+3)=1 has discriminant 13).

**C9 (accept).** For z≥100, c_*=1 forces 1<P_*<3, hence P_*=2, and both parities then contradict the size of k_*. At F=0, C8 gives v_2(D)=1, so the only remaining pure power of 2 is b=2; the congruence representative lies in (B-3z^2, B) while the left side is <10z. At F=1, D is odd, so b=1 is the only case with no odd prime, and it forces the nonsquare z^2+8. Thus b and c_* contribute distinct odd primes, both dividing D. The one-line use of v_2(D)=1 is in C8, not restated; it is the reason "it remains to exclude b=2" is sufficient.

**C10 (accept).** Counts and the single ordered word were reproduced. The terminal matrix on (a,8,12,15,20) gives k=2107 a^2/1692, and a<p=8 cannot cancel 1692. Together with C9 this excludes every exponent-three length-five branch whose D is supported on 2 and at most one odd prime, for every z. It does not exclude D with two or more odd primes. The parenthetical bound β_4<E^4 is correct (NB1 gives 2d≤q-2, and each χ_i<E), so there is no exponent ≥4 at this length; that sentence is not part of the claim.

**C11 (accept).** Stripping column contents does not change d or e. With R=|AD-BC| and V=gcd(R,AD+BC), h=R/V, and Q+4=4kR^2/(|F||G|). Since den(Q+4)=den Q=to^2, the identity (Q+4)(lcm(d,e)/h)^2=tI holds with I=num(Q+4)/c^2=4kV^2/(G_1 G_2). The equality gcd(|F|,4A^2)=gcd(|F|,4k) for a primitive column holds at odd primes by the gcd identity, and at 2 because a cancellation v_2(F)>min(2a,f) forces 2a=f, which equalises the two upper bounds. Thus lcm(d,e)>h if and only if tI>Q+4. This is a rewriting of C1, not the strict inequality.

**C12 (accept, as a dead end).** For k=7, H=[[8,21],[3,8]] has determinant 1 and order 12 modulo P_4=6120. Multiplying M_4 on the left by H^{12} preserves the ratio 3/5, the column-norm denominators, and the determinant. These matrices are not later prefixes. The obstruction really does use prefix history. No false positive was turned into a theorem.

**H2 (accept, as a conjecture).** Unproved and not refuted. The scans are consistent with it and show that the cutoff i≥5 is essential. No board step follows.

## 3. What this does not do

R1.H1, R1.H2, R2.H1, and R2.H2.R1.H2 remain open. C4–C5 are a finite-shape reduction on one length-five power. C6–C10 exclude only the smooth part of the exponent-three branch. C1 and C11 are exact factorizations; the strict comparison tI>Q+4 is still open, and C12 shows why a purely local two-ray estimate cannot close it.
