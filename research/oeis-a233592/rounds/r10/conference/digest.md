# r10 conference digest (after session 1)

Moderator checks. I re-ran the three team scripts and wrote one independent script,
`conference/spotcheck.py`. Run it with `py -X utf8 -B spotcheck.py` (about 1 s). Nothing outside
`rounds/r10/conference/` was written. Nothing below is referee-accepted yet. Labels follow the
teams' own PROVED / COMPUTED / CONJECTURED / DEAD_END, plus my verdict on each.

## 0. Mechanical re-runs

| script | result |
|---|---|
| `T1-nonunit5/s1/check.py` | `Algebra and inequalities: OK`; small box `1991734 4344 0`. Matches C6. |
| `T2-distinguished/s1/identities.py` | `identity checks passed: 3600`. |
| `T2 zscan.py 2 300 12` | `radicands 86294`, no integral z at any L ≤ 12 (6 s). Matches K-scan for the a ≤ 300 part. The 301..1200 part was not re-run. |
| `T2 divtest.py`, `obstruct.py` | `records 394 with some divisor in class 0`. Matches Div-strong. |
| `T3-oddq/s1/verify_lemmas.py` | `ALL_ASSERTS_PASSED`: 1466 gap candidates, far box 344 = 158 + 186, 0 with w > c+1. Matches C1. |

What `conference/spotcheck.py` checks, using its own code (it does not import the team scripts):

1. **T1.** `J0 | H^5 P + H^2 W U^2 F0` at 20,000 random integer points (z,h), with |z|,|h| ≤ 10^6.
   Also, at z ∈ {96000, 96026, 10^6, 10^9, 10^15} with h/z running over [1, 1.42):
   P < 0, |P| < 131 (x²+4x+3)² z⁵ (the observed maximum ratio is **118.3**), and J0·N·T > (x²+4x+3)² z⁶.
2. **T2.** I wrote a second Blazys-digit routine (exact floor). K-scan with it: 3138 non-good radicands
   with a ≤ 60, L = 4..10, **0 integral z**. The prefix-matrix forms of z (π/C' and Hπ/A') agree with the
   inner-list forms (aT/P and HT/P) in 21966/21966 cases. The Lemma 4 residue claim
   (0 < R < h² and k = ⌊N²/h²⌋) holds on 2672 genuine odd prefixes (L = 7, 9, a ≤ 40).
3. **T3.** The hit-norm identity N(U_N) = (−1)^N·2Pj/c holds exactly on all 1675 good radicands with
   a ≤ 150. These are the only radicands that actually hit, at N = 1 or 2. P1 passed 20,000 random
   large tests.
4. **The NB17 transfer (§4).** Over 4390 cases with integral q (k < 1500, h < 120), R divides
   4u·gcd(N,j)² every time.

## 1. Verified (I agree with the label after checking)

### T1-nonunit5

- **C3–C5: the length-five third power is closed, conditionally on NB26/NB28. This is the main result
  of the session.** I traced every divisibility step by hand.
  - N | GIH comes from P* = GRH/N. The factor W is stripped because gcd(W, br) = 1.
  - 4N² | BZ²WU²: Z = 2G and U ≡ −IH (mod N), so N | GU. This gives J0N² | BZ²WU²; I re-derived it.
  - NT | GP. Then J0 | BZ²P, using the polynomial congruence and gcd(H, J0) = 1.
  - In C5, Q0 has the claimed constant and linear terms in N (checked symbolically by `check.py`).
    So NL | GQ0, then J0NL | BZ²P, then lcm with NT, using gcd(J0, bs) = 1. The mod-s and mod-b
    residues give this, together with D ≡ −1 (mod z+2) and 3 ∤ h+z+2. The last holds because
    z ≡ 2 and h ≡ 1 (mod 3).
  - Size: J0 > hz², T > h(h+2z), N > h+2z. The lower-degree terms are bounded by 229679 z⁴, and
    229679/96000 < 9 ≤ (x+1)²(x+3)².

  The inputs taken from r09 are all in the r09 report and covered by its referee. Specifically, from
  r09 C1/C3/C4 and r08/test2 C6/C8: T = bsL, R = brL, b | h+z+2, s | h+z, r | X, bs | D,
  B*Z*² ≤ 732, Z* ≤ 18 even, z ≡ 26 (mod 54), h ≡ 13 (mod 18), and z ≤ h < 1.42z.

  Scope: the r09 referee left exactly "F = 1, z > 1000" open on the third power. C5 together with the
  C6 small box (1000 < z < 96000) covers it, and it no longer needs the Pell enumeration up to 10^48.
  So the third-power length-five branch is closed **on paper** (PROVED, given NB26/NB28).
- **C6** is reproduced exactly.
- **C7** is algebraically checked (`check.py`, last block). It is only a reduction of the m = v,
  offset-2 second power to fw < 28. It relies on r09 C7 for b + j + 2A < 7A and for w being an integer,
  and I did not re-derive those.

### T2-distinguished

- **L1 and L4 (unit form, completion formulas): correct.** They are verified on random words, and I also
  checked the residue claim on genuine orbits. **However, they largely rediscover known results.** L1 is
  NB6's "η = (1+ω)^1" written at the last prefix; the team says so in its remark. L4's
  q = 4kh²/R, q+4 = 4N²/R and "unit = ω²/R" are exactly NB17 (B-pell-odd C1b:
  q = 4uQ²/D, ε = (P+Q√u)²/D), which the report does not cite. The genuinely new parts are the explicit
  forced last digit s and t, the floor/residue characterisation k = ⌊N²/h²⌋ for odd L ≥ 7, and the
  converse completion test.
- **L2 and Corollary 3** are correct and checked in `identities.py`. They are local; the team does not
  overclaim.
- **K-scan (COMPUTED)** reproduced for a ≤ 300 and L ≤ 12. My independent re-implementation, for a ≤ 60
  and L ≤ 10, also finds 0 integral z.
- **Div-strong (COMPUTED)** reproduced.

### T3-oddq

- **P1 is correct.** It is standard: 2 is inert when u ≡ 5 (mod 8).
- **P2 is correct and new.** The identity N(U_N) = (−1)^N·2Pj/c is exact on every good hit I could
  test. The 2-adic consequence then follows directly: v2(P) + v2(j) is odd when q is odd.
- **P4 is correct.** I checked upstream `sieve` (`upstream/oeis-a233592.R2.H2.R1.lean`, l. 111): it has
  no `Even q` hypothesis. The box statement is essentially already NB9's odd-q bound w > 13j/4.

## 2. Doubtful or overstated (with reasons)

1. **T3 P3 is mostly not new.** NB1 already gives b_i < (q−1)/2 for i ≤ N−2. For odd q, (q−1)/2 is an
   integer, so b_i ≤ (q−3)/2 follows immediately. Only the lower bound b_{N−1} ≥ (q+1)/2 (from
   y_{N−1} > 1/2) adds anything, and it is a two-line consequence of the conjugate identities. The proof
   is correct (I re-derived y_{N−1} = t/α, y_{N−2} = U(α−t)/t, the bound t ≤ q−1, and qε < 1), but the
   result should be filed as a corollary of NB1, not as a new NB.
2. **The T3 indexing caveat appears to be off by one.** T3 says "N ≥ 6 is not fully Lean because
   non-distinguished n = 5 is still open." But math.md and LEARNINGS (l. 199) use word length n with
   onset N = n+1. Non-distinguished n = 5 is onset 6, so it bears on N ≥ 7, not N ≥ 6. "Preperiod ≤ 5
   excluded", i.e. any counterexample has N ≥ 6, is Lean-verified pending merge. No T3 result depends on
   this, but the sentence should be corrected.
3. **T2 L4's "R | 4k" is weaker than what NB17 already gives.** See §4. The handoff should use the
   sharper bound.
4. **T2 L4's converse** ("all R1.H1 hypotheses hold except not-Squarefree") was only checked through
   the forward identities. No test builds a word from the completion data and then checks the Lean
   hypothesis list. Treat it as PROVED-sketch until a referee does that.
5. **T2 Div-random (DEAD_END)** rests on a heuristic: the expectation of 0.6 passes assumes
   independence. It is fine as a reason to stop pursuing that route, but it does not show that no
   structure exists. K1 is a pure conjecture, and the report correctly says K1 looks as hard as R1.H1.
6. **T1 C1 and C2 have no mechanical check.** `check.py` covers C3–C5 and C7 only. That covers the
   crossed formulas X = a(T∓R)/(V±D), XX' = kp², and c | 2aU, c | 2pjl. Since C4 and C5 do not use them
   this is harmless, but they must be checked numerically before anyone builds on them.
7. **T1's dependency chain is paper-only.** C4 and C5 are clean integer identities plus a size
   comparison, which suits Lean well. But a Lean closure of the third power also needs the r09 C1–C4
   structural facts (M = 5, B*Z*² ≤ 732, the residues) and NB26 in Lean. "Closed" means closed on
   paper.

## 3. Cross-team connections

- **One-step backward transport through the conjugate digit shows up three times.** T1 C2 cuts U_4 by
  one unit using y_4. T2 L2 is the ω-chain U_{L−2} = (eω+z)/w. T3's handoff item 1 is the predecessor
  rigidity φ_{N−1} = t/2. These are the same mechanism. T3's P2 norm identity at a hit,
  N(U_N) = ±2Pj/c, holds for every branch, not only R2.
  - It gives **T1** a free necessary condition on every length-five nonunit tail (onset 6):
    c/gcd(c,j) divides a·p·m·v·d·t. For odd q it also gives the parity constraint
    v2(apmvdt) + v2(j) odd. T1 has no tool at all yet on nonunit tails, so this is worth a cheap
    numerical test.
  - **T2** gets the same divisibility at length L, P = π_L·(last digit).
- **T1's auxiliary-polynomial method could serve T3.** T1 searches linearly for a polynomial of lower
  degree than the product of the forced divisors, then compares sizes. It needs families that are
  polynomial in one or two parameters. T3's far-gap tree has exactly such data: digits are affine in q
  on residue classes (T3 handoff item 2). At a node, the forced divisibilities (c′ | P, w ∤ cm, and the
  norm divisibilities) could be fed into the same linear search instead of being enumerated.
- **NB17 → T2: sharper R (§4).** This turns T2's "need a lower bound on R" into a near-convergent
  statement, and it is the most concrete lead of the conference.
- **T3 P1 → T2.** If q is odd on the distinguished branch, then u ≡ 5 (mod 8), and q = 4N²/R or
  4kh²/R fixes v2(R) exactly. This is a minor extra filter for T2's odd n = 7 enumeration.
- **A proof of R2.H1 helps T1.** If R2.H1 is proved, T1 may assume q even on the nonunit branches.
  r09 C3 already gives q even on the third-power branch at F = 1.

## 4. A moderator observation (for referee: PROVED-sketch, checked numerically)

**Claim.** In T2's setting, write k = j²u with u squarefree, gcd(N,h) = 1 and R = |N² − kh²| > 0.
Suppose q = 4N²/R (even L, R = kh² − N²) or q = 4kh²/R (odd L, R = N² − kh²) is an integer. Then
**R | 4u·gcd(N,j)²**.

*Proof sketch.* Apply NB17's argument to q(q+4) = c²u.
- Odd L: (q+4)/c = N/(jh). Reduce it to P/Q with d = gcd(N,j). Then D = P² − uQ² = R/d², and
  gcd(D,Q) = 1 together with q = 4uQ²/D gives D | 4u.
- Even L: use q/c = N/(jh) and D′ = uQ′² − P′² = R/d² in the same way, with q+4 = 4uQ′²/D′.

`spotcheck.py` (`nb17_transfer`) verified the claim in 4390 integral-q cases.

**Consequence.** Since |√k − N/h| = R/(h(h√k + N)), Legendre's criterion makes N/h an **ordinary
continued-fraction convergent of √k** whenever R < (√k + N/h)/2. This holds, for example, when
4√u·gcd(N,j)² < j, i.e. when k has a large square part relative to u. In that regime R is one of the
Pell residues (−1)^i Q_i of √k's RCF, and the Egyptian prefix would have to land exactly on an RCF
convergent. This is T2's handoff idea 2, but now as a theorem with an explicit regime instead of a
search for |l|.

## 5. Recommended session-2 targets

### T1-nonunit5 (R1.H2, n = 5)

1. **Main target: the second power at offset 2 with m = v**, using the C4 method. C7 gives fw < 28,
   i.e. finitely many (f, w). For each pair, express Z, e, b, p, k as rational functions in (A, j), as
   in the handoff. Collect the forced divisibilities and search for a low-degree combination that they
   all divide. Deliverable: an integral identity plus size bound per (f, w), as in C4, or a precise
   statement of which (f, w) resist.
2. Then try offset 1 with m = v, then the case m < v (u ≠ j).
3. **Cheap side test.** Apply T3's hit-norm divisibility c/gcd(c,j) | apmvdt, plus the odd-q 2-adic
   parity, to the r07/test1 length-5 nonunit contact data. Report whether it prunes anything.
4. **Hygiene.** Add numerical checks of C1/C2 to `check.py`. Write C3–C5 as a self-contained
   certificate, listing each r09/NB28 input with its exact source line, ready for the referee.

### T2-distinguished (R1.H1, n ≥ 7)

1. **Main target.** Replace R | 4k by R | 4u·gcd(N,j)² (§4). Then prove or refute: *on the
   distinguished branch, N/h is an RCF convergent of √k* (Legendre regime). If it is, show that a Blazys
   prefix rational with zP(I) = HT(I) cannot be an RCF convergent. A natural test is to compare the
   first two RCF partial quotients of √(a²+g) with w_1 = B.
   - First check numerically: for the 394 n = 8 survivors and for the n = 7 data, compute
     gcd(N,j), R/(4u·gcd²), and whether N/h is a convergent.
2. **Odd n = 7.** Run a fast integer Egyptian enumeration for the 20 (u,f) pairs, with the L4
   completion test and the sharpened R | 4u·d². Deliverable: the odd analogue of r09 C6, i.e. local
   survivors plus a global test.
3. Cite NB6 and NB17 for L1 and L4, and keep only the new parts (s, t, the floor characterisation, the
   converse) as claims. Back the converse with a constructive check.

### T3-oddq (R2.H1 / R2.H2.R1.H2)

1. **Main target, T3 handoff item 2.** Re-run the A-fargap certificate tree (r03 `caps.py`) inside the
   odd box: c odd, u ≡ 5 (mod 8), w > 13j/4. Carry the bit v2(j) + v2(∏ chosen digits) mod 2 at each
   node, and stop on any node whose surviving children all have even total. Deliverable: either a
   closed tree (closing R2.H1 on paper) or an explicit list of odd-parity survivors with their residue
   classes.
2. If survivors remain, add c′ | P (c′ = c/gcd(c,j)). Every factor except b_0 = m and t lies in
   [·, (q−3)/2] by NB1, so c′ must essentially divide m·t·(small product). For each survivor, intersect
   the progressions c′ | t and c′ | m·t.
3. Correct the N ≥ 6 Lean caveat (§2.2) and refile P3 as a corollary of NB1. A Lean port of P2 (the
   hit-norm identity, parity-free) is a good small formalisation target, because it serves T1 and T2 too.

## 6. Bottom line

- **New and solid:**
  - T1 C3–C5: the length-five third power is closed on paper, conditional on NB26/NB28. This is the
    only board progress this session.
  - T3 P2: the 2-adic parity at an odd hit.
  - T2 L2/Cor3 and the explicit odd completion test.
- **Rediscovered:** T2 L1/L4 (NB6, NB17) and T3 P3's upper half (NB1).
- **Still open:**
  - R1.H2 at n = 5: the second power and the nonunit tails.
  - R1.H1 at n ≥ 7.
  - R2.H1 and R2.H2.R1.H2.
- No preperiod improvement follows yet. Preperiod ≤ 6 would need all of R1.H2 at n = 5.
