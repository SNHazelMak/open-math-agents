# Referee report v1 on rounds/r03/A-fargap/report.md

Role: adversarial referee from a different model family. I checked every claim line by line. All new scripts and outputs
are in `referee_v1/`.

## Reproduction and independent computation

1. **Author's script.** From `A-fargap/` I ran `py -X utf8 .\caps.py 169/50 10000 4 0 -v`,
   `13/4 10000 5 1 -v`, `4 10000 4 0`, `4 10000 4 1` and `5 10000 3 0`. The output is in `referee_v1/caps_runs.txt`
   and matches the report exactly:
   - Both C3 runs end with `survivors: 0 endpoints: 0`.
   - The node table of C3 matches: slopes, offsets and millionth errors −100, −63, −41, −73, −192 for even q, and
     −89, −203, −157, −343 for odd q.
   - The L = 4 runs give 20 even and 6 odd interior classes and no endpoints. The listed residues are
     88 mod 378 and 1088 + 1680v mod 3030 for v = 0..18 (even), and 5/10, 23/30, 51/70, 215/485/1055 mod 1110 (odd).
   - The L = 5, depth 3 run gives the 8 listed classes.
2. **Code audit of `caps.py`.**
   - `shape`: a = P₀/R₀ and b = 2a + (P₁ − aR₁)/R₀. The remainder is divisible by z². The enclosure is
     t‖D‖_t/(|R₀| − ‖R−R₀‖_t), and the one-sided zero test is correct.
   - `coset`: the progression lift k = j·num⁻¹ mod d is correct.
   - The bounds in (1) and the root bound h ≥ 2 are correct. The endpoint window
     [−E₊ − 1/(B+1), −E₋] for 2z = Aq + C − (2b₁+1) is correct. The refinement at the least q₀ ≥ Q in the class is
     valid.
   - Depth semantics: an interior node at depth p has index N − p. Endpoint steps are tried only at depth ≥ 2, which
     corresponds to N ≥ 5. A hit therefore always leaves an endpoint or a node at the cutoff depth.
3. **Independent re-implementation: `referee_v1/indep_sieve.py`.** I wrote it from scratch. It uses the same
   mathematical rule but a different enclosure: rigorous interval arithmetic on 16 subintervals of z ∈ [0, 1/Q], with
   positive and negative coefficients split. It enumerates the residues of q mod nd explicitly and uses the
   alternative upper bound h < (aq + b − fBρ)/(fB+1). Output is in `indep_sieve_out.txt`:
   - 0/0 for (169/50, even) at depths 4 and 6, and for (13/4, odd) at depths 5 and 7.
   - Exactly the same 20 even classes, 6 odd classes and 8 (L = 5) classes, with the same h-paths and no endpoints.
4. **Per-q exact check without polynomial enclosures: `referee_v1/perq.py`.** For each fixed q it runs a DFS on the
   exact C1 constraints in Q(√(q(q+4))) with exact sign tests and B = q/L − 2. It covers every q of the right parity
   in [10000, 210000), plus 5000 random q below 2·10¹³. Output is in `perq_out.txt`:
   - (169/50, even) and (13/4, odd) to depth 8: no interior survivor and no endpoint for any q.
   - L = 4, depth 4: 1864 even and 30968 odd q survive, **all** inside the claimed classes, with no endpoints.
     1864/105000 ≈ 1.78% agrees with the density 1702/95445.
   - L = 5, depth 3: 60084 survivors, all inside the 8 classes.
5. **C3 endpoint remark: `endpoint_probe.py`, output in `endpoint_probe_out.txt`.** On the path
   (2, 5/4, 6/5, 97/90) the two endpoint candidates with h = 4711/9409 have residues 856793 and 6694253 mod 13709010
   and differences −3708/22193521 and 5714/22193521. Both fail the refined window, exactly as stated.
6. **Finite range.** `rounds/r01/A-escape/verify.py` re-run (`verify_r01_rerun.txt`) gives exactly
   87248 escapes, 362 lower tails, and no q-tail for q ≤ 10000. This is the base used in C3, C4 and C9.
7. **Symbolic checks: `referee_v1/checks.py`, output in `checks_out.txt`.**
   - C9: P(k₀) and P(q/L−2) for all four rows. The cubic coefficients are exactly −41/85683, −70/28561, −6/4225 and
     −1/400. The quadratic coefficients are < 4, the linear coefficients ≤ 0 and the constants ≤ 14. The stated
     common bounds hold for q ≥ 10⁴, and P is convex in B. The integer-v subcase gives P ≤ −2q² + 60q + 210 for
     B = 3, 4, 5. The list of nonsquares j²u < 36 with j > 1 is right, and so is the good-gap status of each.
   - C8 and C10: all three denominator identities, the cross-multiplications, the D > H − 1 margins, the H ≥ 4 chain,
     and the small even q = 20..26 check.
   - C1: the recursion, Z₂ = 2b₁ + 1 − 1/(x₂+1) and y₁ = x₁/(2x₁+1) hold exactly on real orbits
     (k = 7, 13, 14, 19, 28, 32, 43, 45, 61, 72, 94, 115).

## Claim-by-claim

**C1: trivial_or_known (correct).**
- Z_{i−1} = M_i/(Z_i − M_i) is the conjugate recursion y_{i+1} = b_i/(b_i + y_i) rewritten.
- The interior bounds follow from the dossier's y-interval facts. Z = y/(1−y) was already used in r01 A-escape C5/C7.
- y₁ = x₁/(2x₁+1) is equivalent to dossier §2(c)(i), N(2x₁+1) = 1. The endpoint formula is one line of algebra.
- Every step is correct: Z_N = α, both interior bounds, the i = 3 bounds, and the endpoint relation.

**C2: accept.**
- The certificate rule is mathematically sound. I checked all of the following:
  - q = 1/z − 2 + z and F_{a,b} = z(aq + b);
  - the polynomial division by z²;
  - the enclosure, and constant sign of R from r > 0;
  - (1), including monotonicity of B/(fB+1) and of the fractional-linear upper bound on q ≥ Q;
  - the root bound h ≥ 2 (b_{N−1} = q would give x_{N−1} = α);
  - the progression lift;
  - the child pair, where R_* = zD + hR;
  - (2) and the refinement.
- There is no hidden bound on N.
- The code implements the rule faithfully. My independent implementation, using a different enclosure, reproduces
  every output.

**C3: accept.**
- b₁ > j(q+2)/w − 2 ≥ q/L − 2 when w ≤ Lj. The exact certificates give 0/0, and so do two independent checks.
  q < 10⁴ is covered by the exact r01 scan.
- The consequence for c | q + 4 is correct: w = c − 2j from w ≡ −2j mod c and 3j < w ≤ c, giving 269j < 50c and
  21j < 4c.
- This is a real but modest improvement over NB2–NB5: w > 3j becomes w > 3.38j for even q and w > 3.25j for odd q.

**C4: accept.**
- The 20 even classes and 6 odd classes are reproduced, as are the 8 classes for L = 5. The density arithmetic
  1/189 + 19/1515 = 1702/95445 is correct.
- N ≥ 7 is right: endpoints at depths 2 and 3 (N = 5, 6) are all eliminated, and a depth-4 interior survivor needs
  N − 3 ≥ 4.
- The per-q exact DFS confirms that every surviving q lies in the listed classes.

**C5: accept.**
- Slopes lie in [1/L, 1/2] and are nonincreasing.
- If eventually d = 1, then an is a nonincreasing positive integer, so h = 1 eventually.
- On such a tail all digits are X − k_ℓ with k_ℓ integers.
- U_ℓ = (1 − k_ℓt)(1 + t/U_{ℓ+1}), and U_ℓ(0) = 1 because T_ℓ = aq + b_ℓ + O(z). Simultaneous induction on degree
  over the infinite path gives integrality.
- α is a Möbius image over Q(X) ⊂ Frac(Z[[t]]), so H = at(2α − q) = atS satisfies
  H² = (1 − rt)(1 − (r−4a)t).
- The p-adic order-parity argument is valid: substitution t ↦ t + x is an automorphism of Z_p[[t]] for x ∈ pZ_p, and
  x is a simple root because a > 0. It gives r, 4a ∈ Z.
- The 2-adic argument for 4a ∈ {1, 2} is valid: after cancelling common factors of 2, both series are nonzero mod 2.
  For 4a = 1, (1+s) times a square is not a square. For 4a = 2, F₁ ≡ G₁ forces 4 | 2sG₁², which is impossible.
- The restriction a ≤ 1/2 is essential and correctly used: for a = 1, √(1+4t) has integral coefficients.
- This is a genuinely new structural lemma.

**C6: accept.**
- A child stays in its interval only if 1 ≤ h ≤ 5/4. There are at most 1 + ⌊d/4⌋ such grid points, with total weight
  ≤ 3/4 of the parent's when d ≥ 2.
- König's lemma on the finitely branching subtree of paths that stay in one interval, together with C5, gives at
  least K "d ≥ 2" steps on long paths. The (4/3)-reweighting then makes the one-interval weight tend to 0.
- Induction on the number of lower intervals is correct. Unions only shrink with depth, so a common depth exists.
- The finite-Q tree through a fixed depth lies inside the limiting tree for large Q: the grids are discrete and the
  interval ends tend to 1 and aL.
- N₀ = D + 3 is right. This is a density statement, not an exclusion, and the report says so.

**C7: accept (minor presentational nits).**
- Checked: the endpoint step forces Aq + C = 2b₁ + 1 for large q on each subclass.
- Checked: F ≡ 0, and G ~ 1/q, so deg B₀ = deg A₀ + 1.
- Checked: B₀(q)² | D²m²q(q+4), using the resultant-type integer D. Hence deg B₀ ≤ 2.
- Checked: when deg B₀ = 2, c ≫ q and u is bounded. On a subfamily with fixed (K, u), the irrationality of √u forces
  B₀ = a·q(q+4).
- Checked: when deg B₀ = 1, gcd(fq − e, q(q+4)) | e(e+4f), so the denominator of j/c is bounded.
- Checked: the Pell sparsity count, using T₂/T₁ > (3+√5)/2 > 2.
- Nits:
  - The containment of the endpoint (f = 2) step in the limiting tree, with limiting h-range [1/2, aL/2], is asserted
    only "as in C6".
  - The "fixed rational grid" for Aq + C − (2b₁+1) requires splitting the progression modulo n·den(An).
  - Both points are routine.

**C8: accept.**
- b₁ ≥ 3 and b₂ ≥ 4: the m = 2, 3 case check is right (k = 7, 13, 14), and so is y_i > 4/5 for i ≥ 2.
- Under V ≥ q/4, H < 4 and U < q/H. D > H − 1 for q ≥ 20.
- The parity and mod-3 exclusions are correct: D is odd for H = 2 with q even, and D = 3 at H = 3 forces q ≡ 2 mod 3.
- The three denominator lower bounds and cross-multiplications were verified symbolically, as was the small-q table.
- This is new: it is a parity-sensitive cap below the NB q/3 cap, valid from q ≥ 20 for all x_i with i ≤ N − 3.

**C9: accept.**
- The derivation of qv > B(Rλ − 2(q+R)ε) is correct, and the substitution into P(B) uses monotonicity in v correctly.
- Convexity holds, and the endpoint values are negative (checked exactly).
- The case 3 ≤ B < k₀ is correct: the eight k values, the six good gaps, and x₁ ≥ 6 for k = 28 and 32, hence j = 1.
  The integer-v bound is checked.
- Row 4 correctly uses the C4 certificate: the 3030-classes are ≡ 2 mod 6 and 88 mod 378 is excluded by hypothesis.
- The remainder identification is correct.
- The "w | cm − e" corollary is valid because w > 169j/50 > e.

**C10: accept.**
- This is a computer-free proof of w > 10j/3, and of w > 7j/2 when q ≢ 2 mod 6, under the exact H2 hypotheses.
- y₁ > 2/5 and Z_{N−2} − V > 2/5 hold.
- The H ≥ 4 chain, the H = 2, 3 cases and the cross-multiplication gap 3q + 132 were checked symbolically.
- q ≥ 12 under H2: q(q+4) ≥ 128 forces q ≥ 10, and q = 10 needs c² = 70, which is impossible.
- Taking L = 10/3 gives exactly (3q−4)/10, and L = 7/2 gives exactly (2q−3)/7.
- This strengthens the computer-assisted NB w > 3j without a finite scan, and is Lean-friendly.

**C11: accept.**
- Positive upper density beats η, so the bounded-N part has positive upper density. The bounded-u part has density 0.
  Hence some first-alternative affine word with fixed r and s₀ is realised infinitely often.
- On a residue class modulo a suitable M the following persist: integrality of the digits and of k (d² | M), s₀q ∉ Z,
  and the affine inequalities (positivity, monotonicity, b_{N−1} < q), which hold for all large q once they hold
  infinitely often.
- Backward substitution certifies the forward orbit, including m < √k < m+1 and the least hit. j = s₀c is integral
  by squarefreeness.
- This is a correct conditional dichotomy that asserts no existence.

## Circularity, hypotheses, overclaiming

- No step assumes the conjecture. Upstream results (`four_to_two`, `two_iff`, `explicit_two`, `digit_pos`,
  `digit_mono`, `orbit`) and NB results are used within their hypotheses.
- The finite ranges rest on exact integer or rational computation, never on floats or mod-p screens.
- The report correctly states that neither H2 (even q) nor the odd analogue is closed. C6 and C11 leave zero-density
  exceptions, and the affine alternative is not eliminated.

## Verdict

**accept.** All claims are correct.
- C1 is an elementary rewriting of known conjugate facts.
- The most valuable results are:
  - C10: a short, computer-free w > 10j/3 inside H2.
  - C2 and C3: a rigorous backward sieve, independently reproduced, giving w > 3.38j even and w > 3.25j odd.
  - C9: a remainder test that applies for unbounded w/j.
  - C5 and C6: the nonstationarity lemma and the density-zero statement for long preperiods.
- H2 itself remains open.
