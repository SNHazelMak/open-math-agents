# Referee report — r06/test1 (H1: parity-free endpoint norm, one-sided square spacing)

Referee: adversarial, different model family from the author. Overall verdict: **accept**. C2 closes the distinguished branch
of R1.H1 at word length **L = 5**, which was open after round 5 (r05 C-assemble-H1 listed "odd n = 5, j ≥ 101: OPEN"). It also
recovers L = 6 (NB16) through the same lemma. R1.H1 as a whole is **not** closed: odd L ≥ 7 and even L ≥ 8 remain. The
"one-sided spacing" idea in the strategy title is still only a conjecture (C9), backed by computation (C7).

## 1. Mechanical screen

All runs used exact integer or rational arithmetic. Logs are in `referee/`.

| check | command | result |
|---|---|---|
| author proxies + default boxes | `python -B checks.py` | passes; proxy counts 258463/313309/250658/155623/89486/68669 (L=5..10) as reported |
| author box n=5 | `python -B checks.py 5 140` | (I,H)=67906, local 600, even 966201, odd 127858, mod_h 5429, local∧mod_h 0, **violations 0** |
| author box n=7 | `python -B checks.py 7 32` | 2950 / 0 / 11488 / 5577 / 142 / 0, **violations 0** |
| author box n=9 | `python -B checks.py 9 21` | 491 / 0 / 1374 / 848 / 12 / 0, **violations 0** |
| C1 identity from the Lean H1 continuants directly | `referee/ref_checks.py` | 4000 random Lean words (L=5..11, both parities), with k solved from the H1 radicand equation and t = G/δ, q = Ht/(E+δ) taken from the Lean definitions: the norm identity, λS = H(BS+W) − z, q = 2λS/z and t = 2sA′C′/Δ all hold, 0 failures |
| n=3 matrix entries and the C2 identities | sympy, `ref_checks.py` | X = c(de+d+e), Y = ce(d+1), P = cde+cd+ce+de+d, Q = e(cd+c+d); zd(c+1)(e+1) = (Hd−z)ce, the λ formula and the S formula verified symbolically |
| C2 lemma, brute force | `ref_checks.py` | 48000 tuples with c,d,e ≤ 14, H ≤ 40, z = Hp/P integral, B ≤ 3, s ≤ 5. 14921 have a squarefree-denominator norm, and every one has d ∣ z. At all 19280 (tuple, prime) pairs with ord d > ord z: ord λ = Z−D−U, ord S = D+U, ord(λS+2z) = Z and ord(norm) = 2(Z−D−U), exactly as in the proof |
| C3, C4, C5 on proxies | `referee/ref_proxy.py` | 9000 random r05 records. Checked: C1 identity; h ∣ gcd(P,Q); N₀P/h = HX; N₀Q/h = HY−z; D·S = 2vzNh; D ∣ 2vzN; inequality (1) at every prime of h, with ord D = ord v and ord S = δ+Z+L′; condition (2); both C4 congruences mod M; the general C4 identities and bound (3) at 33,822 random coprime shifts (r,t), at 17,132 bad odd primes < 3000; **qD = 4vN² using the record's own q**; (q+4)D = 4Kh²; D ∣ 4vK; the residue classes mod H* and h. All pass |
| generator completeness for C7 | `referee/ref_spacing.py` | a direct enumeration over all weakly increasing I with d_n ≤ dmax and H ∈ H₀ℤ ∩ [2,d₁] gives exactly the author's generator output: n=5 (cap 20, d_n ≤ 300): 282 = 282; n=7 (cap 12, d_n ≤ 150): 39 = 39. My independently coded spacing test finds 0 violations on these |
| C8 numbers | `ref_spacing.py` | (9,9,10), H=B=8: z=6, N=1069, h=15, lift 14, 165060 < 192420. (6,15,28,37,51), H=4, B=5: matrix as stated, z=3, N₀=45683, h=13209, D ≡ 6257 mod h, size bound 619726/8317 ≈ 74.5. All confirmed |

## 2. Line-by-line review

**C1 (accept; partly known).** For the odd parity, (A′,C′) = (aP,X) and (A,C) = (aS,W), and Δ = ap. Substitution gives
k = a²SP²/(X(PW+p)), using SX + p = WP. For the even parity, (A′,C′) = (a(BP+X),BP) and Δ = aBp. I checked both by hand and
on Lean words. The derivation of k from δ ∣ G and the radicand equation is the standard one (C(Ct+2D_L) with D_L = sC′, and so
on). z integrality is correct: z² = H²(BS+W)² − KS²/v, K/v has a squarefree reduced denominator (u is squarefree), and a
rational square has a square denominator. Overlap: z ∈ ℤ and 0 < z < H are NB13, and the even-parity norm identity is NB16.
What is new is the unified form and the observation that a squarefree denominator suffices in the odd parity. One small gap:
H = j ≤ d₁ in the odd parity is used but not shown. It is immediate: u ≥ 2 and k ≤ m²+2m give j ≤ m ≤ b₁.

**C2 (accept; main result).** I verified every line:
- ord(ce) = D+U+V, because ord(Hd−z) = Z.
- ord λ = Z−D−U < 0, because H(B+1) is an integer.
- ord P ≥ 2D+U+V−Z > D+U, hence ord S = D+U.
- ord(λP) ≥ D+V.
- Modulo ℓ^D, λd(c+1) = H(B+1)d(c+1) − Hd + z ≡ z, so λS ≡ −z. (The report's display skips the H(B+1)d(c+1) term, but it
  is ≡ 0.)
- Then ord(λS+2z) = Z, also at ℓ = 2, since D > Z.
- The valuation of the norm is 2(Z−D−U) ≤ −2, which contradicts a squarefree denominator.

The argument needs only that z is a positive rational, and the conclusion d ∣ z with 0 < z < H ≤ d (the inner digits are
d₁ = b₁ ≥ m ≥ j in odd length, and b₃ ≥ a in even length) is the required contradiction. The second proof, through the content
test (2), is also valid: X, Y, Q expand into monomials divisible by d or by ce. The H1 hypotheses used are only δ ∣ G, the
radicand equation, positivity, ordering and 0 < d ≤ 2m, so the exclusion is stronger than H1 needs. That matches r05's
remark about the nonsquarefree hypothesis. **The distinguished branch at L = 5 is closed with no bound on j.** At L = 6 this
recovers NB16.

**C3 (accept).**
- h ∣ gcd(P,Q), because λP = H(BP+X) and λQ = H(BQ+Y) − z are integers.
- D = Kh² − vN² = 2vzNh/S > 0.
- D ∣ 2vzN: at ℓ ∣ h we have ord D = ord v ≤ 1 < 2 ≤ ord(Kh²); at ℓ ∤ h the factor h is a unit.
- Inequality (1): λ+2z/S = K/(vλ) has valuation ≥ L′−1, and multiplying by S gives HY+z+sHX+HBS. Here ord(HX) = T and
  ord(HBS) ≥ J+δ+Z+L′, which is where min(J, L′−1) comes from.
- Condition (2) follows: at a prime with ord HX, ord HY > Z, (1) rules out ℓ ∣ h, and then N₀Q/h = HY−z forces ord Q ≤ Z.
- The block-content corollary (products of gcd(d_i,d_{i+1}) over matchings divide z) is correct: [[a,a],[1,0]][[b,b],[1,0]]
  has content gcd(a,b).

This generalises NB16's even-length cut divisibilities (gcd(b_{L−3},b_{L−2}) ∣ z) to both parities and all matchings.

**C4 (accept).**
- The identities JP/h = R, JQ/h = T−tz, U = t²D + 2vtNJ and tD(sR+T) = zU hold (algebra checked, and numerically on proxies).
- The minimum formula for ν(Ch² + (vJ)²) at bad primes is correct, because equal valuations force ν(c) = 0 and −c to be a
  square mod ℓ.
- ℓ ∤ t holds, because ν(v) ≤ 1.
- Assume e > Z. Then A ≤ Z (using h ∣ Q), ν(D) = V+ν(N)+A, and e−Z ≤ A−ν(N). The case ℓ ∣ h is excluded through C3. Finally
  e−Z ≤ ⌊(ν(C)−2V)/2⌋ − ν(N) ≤ ν(b)−V−ν(N), using ν(c) ≤ 1.
- The specialisations (t,r) = (1,HB) are correct. In the even case, ν(N) = ν(HB) cancels the extra ν(B).

This strictly strengthens NB13's B_u(H) ∣ f, since B_u(G₀) ∣ z implies B_u(H) ∣ z and hence B_u(H) ∣ f.

**C5 (accept).**
- Strict increase follows from (2).
- f < n follows from the R_i recursion.
- D is determined modulo hH*, using H* ∣ M and gcd(h,M) = 1.
- The bound r₀ = P/h > w+1 is correct.
- Even case: D/h < 2H.
- Odd case: D/h < 2, using k < (a+1)² ≤ b₁². This needs d ≠ 2a, which is immediate from ¬(d ∣ 2m²); the detour through
  `explicit_two` is unnecessary but harmless.
- The B-step is h/gcd(2H,h) ≥ h/(2g), with h > 2g(c−H) from (4).
- At n ≥ 11: h > 4c²(c+1)² > 4vK ≥ D.
- The inequality checks are right. The stated (1+6/c)⁵(c+10) > c+40 is more than the > 32 that is needed.

This is a uniqueness or bounding result only.

**C6 (accept).**
- Same-B separation: |ξ₁−ξ₂| < 2(c+1)/(wP) < 1/c⁴.
- The resultant formula (ξ₁+ξ₂−Δ²)² − 4ξ₁ξ₂ equals the product of the four root differences (I checked the expansion), and it
  is nonzero.
- The bound (5) is correct.
- Case n ≥ 11 holds with l ≤ c⁴.
- Case n ≥ 7, fixed H: max x⁴(1−x) = 256/3125 < 1/12.
- Case n = 9: lcm(H₁,H₂) ≤ 8m, because H/gcd(H,z) = P/gcd(P,p) is common, and 4203 > 4096 at c = 2.

The y < 1 claim in even length uses that the word is the genuine expansion (B = ⌊x₁⌋), which the C5 backward-substitution
paragraph supplies. Again uniqueness only.

**C7 (accept, computation).** Reproduced exactly. The spacing test is a valid necessary condition: the least positive
residue r of −vN² mod h² satisfies r ≤ D, and DS = 2vzNh with S ≥ d_nP+Q. The parameter ranges are justified:
- H ≤ d₁;
- f < n (C5);
- v f² < n² (NB13);
- v H² < d₁² (C5);
- composite v is a superset;
- B ∈ [H, d₁] for even L.

The generator is complete for the stated boxes, with d_n unrestricted. I confirmed this against brute force on sub-boxes.
This excludes n = 5, 7, 9 (L = 7, 8, 9, 10, 11, 12) only for d_{n−1} ≤ 140, 32, 21 respectively. It is not a proof.

**C8 (accept as a dead-end record).** Both numerical examples were reproduced.

**C9 (no_proof).** This is honestly labelled a conjecture. Nothing in C3–C6 forces the least positive lift of D to be large
for arbitrary lists. The uniqueness results (C5/C6) leave a single candidate, which could in principle occur.

## 3. Assessment

- New, nontrivial and correct: C2, which closes distinguished L = 5. C3 (2) is a general, prefix-level content test. C4 is a
  splitting obstruction that strengthens NB13. C5/C6 are reconstruction and uniqueness results.
- Board status: R1.H1 remains open for odd L ≥ 7 and even L ≥ 8. The proposed global step, the spacing inequality for odd
  inner length n ≥ 5, is unproved.
- Recommendation: add C2 to the notebook (length 5 closed) and formalise it in Lean. It is a short valuation argument on
  explicit n = 3 continuants. For the open lengths, the data suggests "local test (2) + spacing mod h" kills everything in the
  boxes. A proof would need to control the least lift of D ≡ −vN₀² (mod h), which is the real content of C9.
