# Referee report — r07/test1 (H3: two-dimensional unit-contact array, R1.H2)

Referee: adversarial, different model family. Overall verdict: **accept** for the new
nontrivial claims C4–C8 and C10. C10 gets a minor presentation note. No board step is
closed, and the author does not claim one.

## 1. Mechanical screen

| Check | Command | Result |
|---|---|---|
| Author array test | `python -B check.py` | Reproduced: `(2,1):65, (2,0):25, (3,0):4, (3,2):2`, nonunit row `829/3,10/3,1/3,73/3`. All asserts pass. |
| Author fibre search | `python -B fibres.py 1000` | Reproduced: 13,004 shapes, 4,799 contacts, no survivor (30 s). |
| Referee symbolic | `referee/sym_check.py` | 26 identities pass in sympy (see below). |
| Referee genuine orbits | `referee/orbit_check.py 300 3000` | Every nonsquare k ≤ 300 and q ≤ 3000 with kq(q+4) square: 430 genuine floor orbits, 7 rows, n∈[−4,6], 1,131 strict contacts. All checks pass. |
| Referee genuine tails | `referee/enum_tails.py 4 40 5 12 6 7 7 5` | 4,171 least q-tails, analysed with a=1 and a=b₁ (7,715 genuine rational-k orbits). Branches: e=1: 7,694; e=2: 19; e=3: 2. No violation. **No nonunit tail exists in this range.** |

The author's corpus (`bs_L*.txt`) uses a multiplier a > b₁, so those are not genuine floor
orbits, as the report says. I reran the unit-branch claims (C5) on genuine orbits instead.
Condition (i) does not depend on a, and a ≤ b₁ gives a genuine orbit of √k with k rational.
`orbit_check.py` independently checks the following exactly:
- the determinant A_iC_{i−1}−A_{i−1}C_i = (−1)^i P_{i−1};
- the ray formula, to 30 digits against β_i = (−1)^iU_i/U_i';
- the recurrence and Casoratian K_i = s_i(Q−s_i)−1;
- that the least row denominator equals H_i = lcm(den W_{i,0}, den s_i);
- the contact factorization;
- the transverse identity (W_{i,n}−W_{i−1,n})(W_{i+1,n}−W_{i,n}) = b_i(W_{i,n}²−1);
- the C2 transport λ_i(W_{i−1,n}−W_{i,n}) = W_{i,n+1}−s_iW_{i,n} and both backward coefficient recursions;
- W_{1,0} = 1 and W_{1,1} = (Q−a·S/r)/2.

`tail_check.py` tests each genuine tail for the following:
- C5: h>0 and (v+1)h<t, H_{L−2} = t/gcd(t,dg), h₀ = H/gcd(H,F_{e+1}(g)), the bound v+1 < g h₀F_{e+1}(g) and its e=2 sharpening;
- the nonunit-only consequences of C6, C7 and C10 Step 1 (none were exercised).

`sym_check.py` verifies the algebra in sympy:
- C6: H = Bμ+Jλ, Dμ = (J²−1)λ, qD = g²−(J−B)², K_{L−1} = q+tg, and the μ/H and λ/H ray formulas with R = (Eμ+λ)/H;
- C10: JB_{ℓ−1} = z+(z²−J²)u/l;
- C8: tλ = K, l(zB₀−J) = sH(z²−J²), csK, csw, and the elimination identity;
- C2 and C5: the power-branch values B_e, B_{e±1}, A_e, A_{e−1} and the e=2 formula A₀ = 1+hz+hg(g+3)/t;
- C4: lT = UV+m, h = t/R, f = g(z+2)/R, the kp²l² product, pM = a(p+1)−n and vJ = m(B−n).

## 2. Line-by-line review

**C1 — accept.**
- Ray formula: it follows from |U_iU'_{i−1}|+|U_{i−1}U_i'| = 2rP_{i−1}, which is the determinant identity.
- Casoratian: for αEⁿ+βE^{−n} it equals αβS², which matches s(Q−s)−1 because β_i/β_{i−1} = x_i/y_i.
- Row denominator: the numerator of K is ≡ −u² mod v, so den K = v² exactly. The converse uses a monic integer quadratic in Y = H W_{i,1}. Both are correct.
- Transverse identity: the Gram-determinant argument is correct, since det of (V,T) ↦ [εVT]_r is −N(ε) = −1.
- Contact factorization: d² = S²w²−4H²K. Both factors are positive because their product is positive and H(Q−2s)>0.

The content is elementary, but it is the first systematic all-row version: NB20 only treated the last two rows.

**C2 — accept.** Verified exactly on genuine orbits for 2 ≤ i ≤ 7 and n ∈ [−4,5]. Also verified:
- λ_{i−1} = K_i/(b_{i−1}λ_i) and s_{i−1} = Q−s_i−b_{i−1}λ_{i−1};
- the tail values s_L = 1, λ_L = q/t, s_{L−1} = z;
- the e=2 row values.

**C3 — accept.** Reproduced exactly. Strict-contact counts depend only on the β_i, which do not depend on a, so they carry over to genuine orbits.

**C4 — accept.** I checked each step.
- The C1 values give W_{4,0}+1 = 2Tl/m and W_{5,0}−W_{4,0} = 2dTV/(mv).
- U₄/E is rational, its square is N(U₄) ∈ ℤ, and U₄/E = amz/l = mB, so B ∈ ℤ.
- The J-integrality valuation argument is correct. If π | z+2, then π ∤ z+1, and v_π(g) ≥ 0 only makes the second factor's valuation more negative. This includes π = 3, where 3 | g.
- The congruence J ≡ −a mod l is correct.
- z² < 2l(m+2) and R ≥ m+2 give J < 2a, hence n < 3a/(m+1) < 3.

This result is specific to the exponent-two branch at length five. It is new but partial.

**C5 — accept.** Both inequalities hold, using y_{L−1} = d(z−E^{−1})/t = v/(v+y_{L−2}), y_{L−2} > ½, E > q+1 and z ≥ 2.
- The power-branch residues are correct, using q ≡ g mod t and (g+2)F_e−F_{e−1} = F_{e+1}.
- gcd(t,dg) ≤ g·gcd(t,d) ≤ gh holds because gcd(t,d) | h > 0.

Verified on all 21 genuine e ≥ 2 tails and on 7,694 genuine e=1 tails.

**C6 — accept.** All identities were verified symbolically.
- gcd(H,w) = 1: the Casoratian is H²q ≡ 0 mod π. One divisible neighbour plus the recurrence gives the other, so π divides the whole row, contradicting minimality of H. The parenthetical criticised in NB20 is fine here.
- gcd(u,l) = 1 follows.
- Case J>1: λ < HB/t < B/g ≤ 1/J uses Hg ≤ dg < t and JB ≤ z−1. Then s | g, s | t and s² | q follow, since gcd(ul,s) = 1.
- Case J=1: correct.

**C7 — accept.**
- The three row-zero formulas are correct, and T ≡ vp (mod m).
- m | 2pv gives H₄ = 1 and H | v. B₀ ≤ 2v(v+2)²+1 holds.
- p ≥ 3: if p ≤ 2, then k ∈ {2,3,8}, all good.
- ℓ = 0: J = B₀ > H forces B < H and X = (J−B)λ ∈ ℤ_{>0}. This gives V₀−B₀ < JH, but the transverse identity gives V₀−B₀ > dB₀ ≥ HJ. This is correct.
- J > 1 with ℓ ≥ 2 gives B₀ > Q² > the cap.
- J = 1 with ℓ = 1 forces t | dg, which is false. ℓ = 2 gives t ≥ d(z+1), so z > v, and B₀ exceeds the cap. ℓ ≥ 3 is similar.

All steps are correct.

**C8 — accept.**
- D = cl and J²−1 = cu, hence D ≤ J < s and s | B−J.
- The identity l(zB₀−J) = sH(z²−J²) holds, so K | d(z²−J²) because gcd(K,H) = gcd(w,H) = 1.
- Window (2), the elimination giving γ | C, C ≠ 0 and r < cγ/J are all checked.
- r = 0 removal: L' = K−Dd ∈ (0,J) and K | L'(D+2) force D = J−1 and d = v = J. Then q = (J−1)(J+2)² and B₀ = J(q+1) exceeds the C7 cap. Correct.

**C9 — accept.** Reproduced, and the enumeration is complete for s ≤ 1000.
- J < s, D ≤ J and Jl < s are enforced.
- The congruence γ | (J²−2)z+J²+D is linear in r, with a = (J²−2)Js and b = (J²−2)(J²+D)+J²+D.
- The bound is r ≤ ⌊(cγ−1)/J⌋, and r ≥ 1.
- The y-window, d ≥ H, H | v and (v+1)h < t are applied.
- The reconstructions of m and p are correct.

The internal assert (A₀ ∈ ℤ) exercises the C8 identity on all 4,799 contacts.

**C10 — minor.** I find the theorem correct. It is the most substantial new claim.
- Step 1: the V₀ formula comes from two transverse identities. H | Pv and B₀ > v hold. den B_n = b for all n follows by the Casoratian argument.
- Step 1 bounds:
  - J>1: λ < 2P/J.
  - J<1 with large g: λ < 4P/J.
  - J<1 with g bounded: l | b²z²−j², with j ≠ ±bz.
  - ℓ < 2(L−1), from χ_i < E².
- Step 2: H is affine with positive intercept, and t is quadratic with leading coefficient u/(J²l) > 0. On a subsequence, v/H is fixed and d is affine. The remainder argument shows t | d(zB₀−B₁).
- Step 3, J>1: t(1) < 0, so t has simple real roots z₋ < 1 < z₊. A common root at z₊ would give D < 0.
- Step 3, J<1: the mod-π resultant argument is valid. The first polynomial is ≡ −σjY^ℓ with a unit leading coefficient. The second has constant term −j², and ℓ ≥ 1 because ℓ = 0 is handled separately.
- Step 4: t = d(z+c) with c > 0. A₀ → ∞ forces b_{L−3} → ∞ and y_{L−2} → 1, so vh/t → 1 and v has slope 1/c. Its positive intercept contradicts v+1 < 1+z/c.
- Length-five corollary: correct. W_{2,0} = 2p+1, W_{3,0} = 2U+1, den B₀ = m/gcd(m,2pv), and C7 excludes J = 1.

Presentation points that need fixing, none fatal:
1. For J<1, Step 3 already gives the contradiction, because t | d is impossible when deg d = 1. Step 4 only treats J>1. The text should say this; "the remaining linear possibility" leaves it implicit.
2. The theorem implicitly uses genuine orbits: y_i > ½, h > 0 and a ≤ b₁. This should be stated.

The result is conditional: the four parameters are unbounded in general (C11), so it closes nothing by itself.

**C11 — accept (dead end, accurately stated).** The example m prime > 3, p = 3, v = m+1 gives den = m, which is correct. The limitations listed are honest.

## 3. Assessment

The array formalism (C1–C2) is a sound reorganisation, not a breakthrough. The arithmetic content is in:
- C7: nonunit length-five tails with m | 2pv require s ≥ 3, s | gcd(g,t) and s² | q;
- C8–C9: finite fibres in s, with nothing up to s = 1000;
- C10: a finiteness theorem at every fixed length, conditional on four bounded parameters.

None of these closes R1.H2, even at length five. The parameter m/gcd(m,2pv) is unbounded, and the J = 1 boundary and the C4 offsets n ∈ {1,2} remain open.

Empirically, no nonunit least tail with digits in the tested range exists even over rational k. So C6–C10 could only be validated symbolically, not on instances.

Recommended notebook entry:
- C7: m | 2pv nonunit length-five structure;
- C8/C9: s-fibres finite, none with s ≤ 1000;
- C10: fixed-length finiteness given (P, b, s);
- C4: exponent-two quantization pM = a(p+1)−n, n ∈ {1,2}.
