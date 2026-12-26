# Referee report v1: r11/B-rigidity-R1

Referee: adversarial cross-family check. Scripts are in `referee_v1/`. Run each from that folder with
`py -X utf8 -B <script>`. All checks use exact integers, `fractions.Fraction` or SymPy.

| script | result |
|---|---|
| `../check.py` (author's script, re-run) | passes; prints both examples and "C3 polynomial identities OK" |
| `sym.py` | C1 identities, C2 (2.2), (2.3), the identity for x−A₀ and (2.5) checked symbolically: OK |
| `c2_brute.py 60 60` | 213,434 NB22-C8 parameter tuples (J ≤ 60, r ≤ 60, t integral). ε=+1 hits: **0**. ε=−1 hits: 267, all with w=1, s ≤ 2Jl and (x+1)/H > H²+3H+1. There are **0** violations of the proof's case shape. |
| `orbit_check.py` | Exact Blazys expansion of √(351/11) is (5,7,9,9,10,132,143,143,…). The length-8 folded radicand expands to (7,11,12,17,52,466,949,960,t,Q,Q,…). So both C4 examples are **genuine** orbits of rational k. Row-4 entries W₄,₀, W₄,₁, W₄,₂ computed from the definition [E⁻ⁿU₄U₃]/P₃ equal x, J, B of C3. (3.2), (3.3) and (3.4) hold exactly. |
| `c3_search.py 13` | Genuine length-5 non-distinguished R1-shaped words with digits ≤ 13 (rational k allowed): 8 words, all b=1, and (3.3)/(3.4) hold on each. For (2,2,3,6,10,45;48), F=3∤a, so the condition does cut. |
| `c3_prem.py` | Independent elimination: the C3 certificate polynomial has pseudo-remainder 0 modulo the cleared Casoratian relation. |

## C1: the final-ratio identity. Verdict: **accept** (correct, modest)

I checked every line.
- E = H*s² + E*s, G = H*s² and δ = sδ* come from the last matrix step.
- E² − δ² = HG.
- On both Lean branches, Q(Et+G) = Ht². On R1.H2.R1, q·W = Ht² with W = Et+G. On the distinguished branch, δt = G and q(E+δ) = Ht.
- This is equivalent to X² − 1 = Qy(X+y).
- L = pX is a root of the monic polynomial L² − QbL − (p² + Qb²), so L is integral.
- px = L − bt.
- R² − p² = Qb(b−R), and (L+b)R = p² + bL, so R > 0.

The "between p and b" dichotomy is correct, with R = p forcing p = b = 1. With X integral, p² | Q follows from gcd(p, b(pX+b)) = 1. This recovers exactly the upstream equation X² = 1 + bz(pX+b) and r² − 1 = bz(b−pr). When x is integral, r ≡ x (mod b). On the distinguished branch y = 1 and X = Q+1, as confirmed on the C4 length-8 example. Nothing here is overclaimed. The result is a short algebraic reformulation of the NB6/Mapika trace equation, but it answers task items (1) and (2) precisely.

## C2: nonunit length-five modulus. Verdict: **accept**

Inputs are NB22 C7/C8, which are accepted, under exactly their hypotheses. These are: a bad ordered integer-radicand least onset 6 (via the NB28 transfer, accepted), nonunit, and m | 2Pv, which gives J > 1, ℓ = 1, r ≥ 1 and H = H₅ | v.

I checked the following.
- H₅ = den W₅,₀ because s₅ = 1.
- W₂,₀ = 2P+1, so (A₀ − C₀)/v = 2m(P+1)/v, which gives den X = v/gcd(v, 2dm(P+1)).
- x ∈ ℤ when m | 2Pv.
- m(x − A₀) = 2Uv(m+1), so H | x − A₀. This reduces the claim to x ≢ ±1 (mod H).
- (2.1): all three parts hold. The third uses B/z ≤ 1/J.
- (2.2) and (2.3) are symbolic identities (`sym.py`).
- k₀ > 0 because u > l, and 0 ≤ h < J.

**Case ε = +1.** In the subcase D = J, the integrality of t fails mod J. In the subcase D < J, wk₀ = Jl gives J(w − lr) = Dw. This forces Dw = J, c = 1, w | D−1 and D = 1, so s = J, which contradicts s > Jl. Every step is correct, and the brute force finds no ε=+1 tuple at all.

**Case ε = −1.** The w ≥ 2 subcase forces J = 2, D = 1, s = 2, which contradicts s > Jl. With w = 1, v/H < 2 gives v = H. This in turn gives gcd(v, 2dm(P+1)) = 1, v | 2(P+1)(m+1), v = m+1, m | 2P, and P = m/2. The value (x+1)/H = H²+3H+1 is a symbolic identity. On the other side, z = (J+1)H − J, s/l ≥ J+2 and k₀/l ≤ J−1 give a strict excess of at least 2JH − J² − 3J > 0. All of this is correct, and the brute force confirms the inequality on all 267 parametric ε=−1 tuples.

The claim is new: NB22 C9 only computed s ≤ 1000, and NB31 left nonunits open. It is rigorous and closes infinite families with no bound on q (for example v = m+1 with m | 2P, and v | 2U). It does **not** close the nonunit length-5 case, and the report does not claim that it does.

## C3: radicand cut F | a. Verdict: **minor**

**Known parts.** The one-unit cut E⁻¹U₄ = zU₄ − (vt/d)U₃ = aR + PY√k and the trace-zero relation kP²(V² − Y²) = a²(T² − R²), with V ≠ ±Y, are already in r10/T1-nonunit5/s2 C2. That claim was accepted (referee table "C1-C2 accept"). The report does cite it ("as in r10/T1-nonunit5/s2 C2"), so this is not presented as new.

**New parts.** The new content consists of the following.
- The expression of Z = kP²L² − a²U² through the row entries x, J, z, which is (3.3).
- The monic certificate (3.4), which needs no non-vanishing of the defect.
- The conclusion V/gcd(V, (m/b)C₀) | a.

I re-derived (3.3) by hand from 2LT/m = x+1, 2LR/m = J+z, 2UV/m = x−1 and 2UY/m = J−z. It also holds exactly on the genuine rational orbit √(351/11). I confirmed (3.4) by an independent pseudo-remainder computation and by the author's factor identity. The integrality step is valid. G₀² divides the right side. A rational number whose square is an integer is itself an integer. Since G₀ | h+b, it follows that γ/G₀ = a(m/b)C₀/V ∈ ℤ. The exact-denominator claim for j and h follows from Casoratian prime propagation, which I checked.

**Gaps (small, fixable):**
1. "F < P" needs a = b₀ < b₁ = P. The Lean hypotheses only give w₀ ≤ w₁, and the NB28 transfer gives a ≥ 2 and p ≥ 3 but not a < p. The statement is true and has a one-line proof: in the bad case g ≤ 2a−1, and then a(√k + a)/g ≥ a+1. Indeed b₁ = a would need √k + a < g + g/a, and for g = 2a−1 this reduces to 0 < −2/a + 1/a², which is false. The report asserts a < P as a consequence of the transfer without this argument.
2. "Thus the entire family V ≥ P·gcd(V, (m/b)C₀) is excluded" is a necessary condition, not a family that is identified explicitly. This is fine as long as it is read that way. When C₀ = 0 the conclusion is vacuous (F = 1).

## C4: computed examples. Verdict: **accept**

I re-ran the author's script. I also confirmed independently that both words are the actual Blazys digit sequences of √k for the stated rational k (exact floors in ℚ(√k)). The listed facts check out:
- Lean-shape divisibilities;
- δt ≠ G (example 1) and the distinguished identities (example 2);
- 147 = 3·7² and 9 | (Q+4)/gcd(Q,4);
- the radicands are nonintegral but lie in (a², a²+2a);
- r = 144 and b = 145.

## C5: dead end. Verdict: **accept**

The size chain Ns < pr² ≤ br ≤ x²/4 is correct when x and X are integral and r > 1. It uses x − r = (g/p)b > 0 with p | g, and r² − 1 ≥ bz. Example 1 shows that the C1 identity plus the congruence r ≡ x (mod b) allows r = 144 > 1: x = 1739 ≡ 144 (mod 145), so the congruence is self-consistent and pins nothing. The distinguished branch has a trivial modulus. So the direct analogue of the upstream rigidity squeeze fails without radicand integrality. This is an honest, precise dead end, and neither example is claimed as a counterexample to the conjecture.

## Overall

None of the claims is circular, and none relies on a float or mod-p screen. None of the four Lean steps is closed, and the report says so. The best new nontrivial claim is C2, which is accepted. **Overall verdict: accept.**
