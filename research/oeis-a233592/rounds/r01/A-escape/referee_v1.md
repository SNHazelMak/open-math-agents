# Referee report v1 on rounds/r01/A-escape/report.md

Referee role: adversarial, different model family. Everything below was checked line by line. Scripts are in `referee_v1/`.

## Reproduction and independent computation

- `py -X utf8 .\verify.py` (author's script, run from `A-escape/`, 6 s) reproduces the report's output exactly:
  `{'escape': 87248, 'lower': 362}`, `c<=7: {3: 826, 5: 532, 6: 808, 7: 396}`, latest `(15, 2523, 551, 21, 1)`.
  I audited the code. The (A,B,C) update is the exact rationalisation of b/(x-b). The floor
  `(A+isqrt(B^2u))//C` is exact for C>0 and irrational B√u. The fixed-point test 2A=bC, B²u=A²+bC² is
  equivalent to x²=b(x+1). An unresolved orbit raises an error. A q-tail (b==q at a fixed point) would also fail the
  assert, so the script certifies that no nonintegral candidate has a q-tail for q ≤ 10000.
- `referee_v1/indep_c4.py 10000` is independent code. It finds the square part with sympy `factorint`, enumerates
  k=m²u<(q+1)² directly, and defines "integral" by the upstream `square_ratio` test (kq=M²(q+4)), not by c | jq.
  It iterates x=r+s√k with Fractions and an exact sign-based floor. Output (`referee_v1/indep_c4_out.txt`) is identical:
  87,248 escapes, 362 lower, no q-tails, and the same per-c counts for c≤7. The extra checks are consistent with
  C3, C9 and C10: every lower case has c≥8, none has c²|q+4, none has an odd prime-power c, none has w≤3j, all lower
  tails are reached by index 2, and all have p<2q/5.
- `referee_v1/identities.py` checks every algebraic identity in the report symbolically with sympy. All results are
  True: C5's D+Uε=R−η and the Z expansion, C6's x₁ decomposition, G−46/25, L₂, the 1/286 minimum gap, the B values
  (B=−1 at (2,2), B=−139/100 at (3,3)), the frac(L₂) window [1/242, 232/242], and the 13/8976 slope gap. It also
  checks C7's δ identity, with δ/ε≈0.88 inside (21/25, 22/24), C9's Lucas identities F_{2a+1}=F_{a+1}²−F_a²,
  F₄=P(P²−2), q+4=(P+2)(F_{a+1}−F_a)², and c=e(F_{a+1}−F_a)(F_{a+1}+F_a), C10's identity for q−Lp, and C1 for
  a=1..5 plus the q=12 example.

## Claim-by-claim

**C1 (accept).** For q=12, c=8, u=3, j=1, the orbit √3 has digits 1,1,2,2,… (exact). The family k=a²+1,
Q=4a², q=Q(Q+4) has (jq/c)²=kq/(q+4)=(2a(a²+1)/(2a²+1))². This is a nonintegral square, checked exactly for
a≤5 and correct in general. Its digits are a, 2a², Q, Q, … by `explicit_two`, all below q. So the target's literal
formulation ("nonintegral ⇒ digit > q") is false. This is not a counterexample to Sykora's conjecture, and the
report says so. It is correct and useful: it forces the corrected target "no q-tail". It is elementary.

**C2 (accept).** I checked each step. x_{N−1}=tα/q, y_{N−1}=t/α, y_{N−2}=U(α−t)/t=V/(V+y_{N−3}). The proof needs
N−3≥2 for y_{N−3}>½, and N≥5 gives this. The interval facts for y are re-proved inline, correctly. Then
t/(α−t)≤(q−1)/(2−ε)<q/2 uses qε<2. The w-part uses √k−a=(w−2jε)/c and x₁>j(q+2)/w−1. I checked the application to
`R2.H2.R1.H1` against the Lean file. A fixed point r_i²=q(r_i+1) gives r_i=α by positivity, hence a q-tail. Then
N≥5 contradicts w<2j. N≤4 goes through `four_to_two` (periodic from index 4), `two_iff` and `explicit_two`, giving
kq=m²(q+4), hence jq/c=m. This contradicts ¬c|jq. The H1 hypotheses (m²<k<(m+1)², u≥2 squarefree) are used
correctly. This is new: the dossier only had Uh<t. It closes a named open Lean hypothesis with a human proof.

**C3 (accept).** The unit-quotient argument is correct. The norm-1 algebraic integers (Q±c√u)/2 and (P±d√u)/2 are
right, ℓ is integral by squarefreeness, 2c=hd+ℓP holds, and the case analysis is correct: ℓ≥2; ℓ=1 with d≥3;
ℓ=1 with d=2, where 4h²−12 is not a square at h=3. Nit: P≥4 uses d≥2 and u≥2 (P²=4+ud²≥12). The proof has both
facts but does not say so. The bound is sharp, as C1 shows.

**C4 (accept, COMPUTED).** Reproduced exactly and confirmed by independent code (see above). Nit: the range is
q≤10000, and the text of C6 says "q<10000". This is harmless.

**C5 (accept).** I verified every identity symbolically and rechecked every numeric constant: K≤7/2,
|qη−K|<15/(2q), |tη−K|<18/q, the 5/q error with R≥5/2, |B|<5/2, the 60/q bound
(11.8·4.4/(q−22)<60/q), and Z−V=Vy_{N−4}/b_{N−4}. The range 2≤H≤D≤4 is correct, using U<q/2 from C2 and H≤4 for
the 25/q term. The lemma is technical, but rigorous.

**C6 (accept).** I checked the reduction to J/d. d∉{1,2,4} by 2-adic valuation. d|q+4 for d=3,5,6,7. w is the
representative of −2J in [1,d] because 2Jε<1. C2 forces J=1 and (d,w)∈{(5,3),(6,4),(7,5)}. The forward sieve is
exact (the identity is verified). b₁=(q+s)/w>q/6. v<2 contradicts C2's x₂<⌊q/2⌋. Otherwise
q/v−5<b₂<q/v, and the v list {8/3, 5/2, 12/5, 17/5, 22/5} is complete (r even when d=6). The slope matching uses the
minimum gap 1/286 (verified). N=5 forces R=v, possible only at (6, H=D=2), which fails on parity. The residue
arguments for (2,2), (2,3) (parity), (3,3) (91/100 and 71/100 versus 1.71) and the fourth-digit argument for
(3,4)/(4,4) are all correct. The final inequality holds for q≥10000. The scope extension to reduced denominator
d≤6, or d=7 with q odd, is right: c is used only to get q odd when d=7. The q=45 example is correct.

Novelty: c=3 (with q(q+4)/9 squarefree) and the even-q cases c<8 (`scale_bound` in R2.H2.R1) are upstream. Upstream
c=5 covers only q=300h+121. The lania notes report a computer-assisted, progression-based treatment of c=7. C6 gives
a uniform human proof for all of c=5 and c=7, plus literal escape. This part is new.

**C7 (accept).** H=D=2 is forced correctly: H<4, D<3, D>H−1. The δ identity is verified, with
4/(5q)<δ<1/q. In y₁>49/100, a>25 follows from x₁≤a(2a+1). The N=5 and N≥6 cases with d₀∈⅕ℤ are correct. The
backward γ-step: γ∈(3/10, 41/100), and V−W+γ∈(49/100, 6/5) excludes V−W∈{0,1}. Nit: the proof implicitly uses that
q is odd (U=(q−3)/2), which is automatic.

**C8 (accept).** j≤a≤b₁<q/3 holds by C7. w≤3j−1 gives x₁>q/3 by the identity
x₁>q/3+((q+3)/3−j)/(3j−1). For w=3j: d|q−1 and d²|q+4 give d=5. Then 3J≤d gives J=1, and C6's d=5 branch applies
because it is scale-free. The final c|q+4 ⇒ 5j<c step is correct. The claim depends on C4, C6 and C7, all accepted.

**C9 (accept).** The least norm-1 unit L exists and generates all of them. c=eF_n and d=eF_m. The divisibility
F_s|F_n holds. The F_{2a+1} and F₄ factorisations give two factors that are both >1 with gcd|2, which is impossible
inside an odd prime power. n=2 gives c=eP with gcd(e,P)=1, so e=1 and d=1<2, a contradiction. The c²|q+4 variant is
correct for both parities of n (identities verified). The escape corollary is correct via C8. Data: no lower case has
an odd prime-power c or c²|q+4 (q≤10000).

**C10 (accept).** q−Lp=(L−1)(2−(1+1/L)/T)>0 (verified) and L>5/2 give p<2q/5. b₁≤p/2 holds in both index regimes
(C2 for p, or `explicit_two`). Then x₁<q/5+1≤(q−1)/3<x₁ for q≥10. The last paragraph (c|q+4, w>3j ⇒ c>5j) is
correct. Nit: "By C3, p≥2" really comes from d≥2 in C3's proof (p=1 gives d=1).

## Circularity, overclaim, hypotheses

No step assumes the conjecture. The upstream theorems (`four_to_two`, `two_iff`, `explicit_two`, `terminal_field`,
`digit_mono`, `digit_pos`, `fixed_quad`) are used within their stated hypotheses (checked against the Lean
statements). The finite range always rests on exact integer computation, not on floats or mod-p screens. The report
does not claim to settle the conjecture. Its open region is stated honestly: w>3j, q>10⁴, c≥8 with reduced
denominator ≥7, and for d=7 only q even remains.

## Verdict

All ten claims are correct. The nits listed above are cosmetic. Overall: **accept**. The most valuable new results
are C2 (closes R2.H2.R1.H1), C6 (all c≤7), C8/C10 (the escape region w≤3j at every scale) and C9 (no lower tail at
odd prime-power scale or when c²|q+4).
