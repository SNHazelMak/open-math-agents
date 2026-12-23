# r10 / T2-distinguished / session 2: the distinguished branch R1.H1 at n = 7, 8

**Status (honest).** I did **not** close n = 7 or n = 8, and I have no uniform argument. This session
does four things.

1. It follows the conference's main target (digest §4–§5): the sharper bound R | 4u·gcd(N,j)², and the
   RCF-convergent / Legendre route.
2. It proves an **exact all-length reformulation** of the distinguished condition on genuine orbits
   (P4, P5 below). After the "Pell side", the whole condition is **one rational integrality** β ∈ Z
   (plus t ∈ Z).
3. It shows by exact computation that the Pell side (the global divisibility part) **is** attained by
   genuine Blazys convergents at L = 5, 6, 7, 8, 9. Example: at L = 8, k = 13889389 has a strictly
   increasing prefix whose reduced 7-convergent satisfies N² − kh² = −1. So neither the Pell side nor
   the RCF-convergent property is the obstruction, and the RCF route proposed in the digest is a
   DEAD_END as stated.
4. It runs the odd n = 7 Egyptian enumeration with the exact completion test (digest target 2).

All arithmetic is exact (Python `int`/`Fraction`). Scripts are in this folder; run them with `py -X utf8 -B`.
Session-1 claims are re-checked in §1 and are cited, not re-proved, where they coincide with NB6/NB17
(as the digest requested).

---

## 0. Setting and notation (self-contained)

Blazys digits of √k: x_0 = √k, b_i = ⌊x_i⌋, x_{i+1} = b_i/(x_i − b_i). Here k = a² + d, 1 ≤ d ≤ 2a,
non-good (d ∤ 2a²), and k = j²u with u > 1 squarefree. Digit matrices are M(b) = [[b,b],[1,0]] and
[[A_i,B_i],[C_i,D_i]] = M(b_0)···M(b_{i−1}), with π_i = b_0···b_{i−1}.

The Lean target is `submit/oeis-a233592.R1.H1.R1.lean`, H1 (odd n ≥ 7) and H2 (even n ≥ 8). There the
word is w_0..w_{n−1} with w_0 = m = a, and t = G/δ, q = Ht/(E+δ). L denotes the Lean length n.

The **prefix** is w_0..w_{L−2}, written M' = [[A',B'],[C',D']] with π' = π_{L−1}. Further notation:
- g = gcd(A',C'), N = A'/g, h = C'/g, ω = N + h√k.
- R = kh² − N² (even L) or R = N² − kh² (odd L).
- z = π'/C' (even L) or z = jπ'/A' (odd L).
- s = w_{L−1}, α = (q + √(q(q+4)))/2, and q(q+4) = c²u.

Known inputs used below:
- **r08-test1 C1.** On the distinguished branch N/h = jq/c (even L) or j(q+4)/c (odd L), and
  R | 4k.
- **NB19 C5 / r09 C3.** An R1.H1 word is the genuine Blazys prefix of √k with tail q from index L+1,
  where b_L = t.
- **NB13.** z is an integer with 0 < z < H. Here H = a (even L) or H = j (odd L).

## 1. Session-1 results, re-checked (labels as in s1; reruns in this session)

| s1 item | label | re-check this session | remark |
|---|---|---|---|
| L1 unit form U_L = z(1+α) (even), z√u(1+α) (odd) | PROVED | `s1/identities.py`: 3600 checks pass | This is NB6 (η = (1+ω)¹) and NB17 (q = 4uQ²/D, ε = (P+Q√u)²/D) written at the last prefix. Only the explicit coordinates are new. |
| L2 ω-chain, norm chain (even L) | PROVED | same script | Local. |
| Cor 3 end-digit squeeze | PROVED | same | Local; cannot close n = 8 (r09 C7). |
| L4 odd completion: s = 2uHzh/(gR) − B'/A', t = 2Hghs/z, q = 4kh²/R; k = ⌊N²/h²⌋ for L ≥ 7; converse | PROVED (the converse was PROVED-sketch in the digest) | identities as above. **New constructive check of the converse:** `converse_check.py` (§3.6) | The q and unit statements are NB17. New: explicit s, t, the floor characterisation, the converse. |
| C1 K-scan: z never integral on genuine orbits (a ≤ 300, L ≤ 12; a ≤ 1200, L ≤ 10) | COMPUTED | `s1/zscan.py 2 120 12` rerun: 13,246 radicands, 0 integral z. The moderator reran a ≤ 300. | |
| C2 divisor-class failure of all 394 n = 8 survivors | COMPUTED | `s1/divtest.py` rerun: "records 394 with some divisor in class 0" | |
| C3 class-test statistics on all Egyptian prefixes a ≤ 6 | COMPUTED | not rerun this session (it imports r09 code) | Treat as unrefereed. |
| C4 odd (23,1), H ≤ 60: no Egyptian word | COMPUTED | superseded by §3.7 (exact integer enumeration) | |
| C5 conductor non-monotone | COMPUTED | not rerun | Treat as unrefereed. |
| §5 digit-product squeeze cannot generalise | DEAD_END | sharpened in §4 | |
| K1, K2 | CONJECTURED | see §5 | |


---

## 2. PROVED (new this session)

### P1. The sharpened residue bound (digest §4), with an elementary proof, both parities

Let N, h ≥ 1 be coprime, let k = j²u with u squarefree, and put R = |N² − kh²| > 0. Assume R | 4N² and
R | 4kh². Then:
- gcd(R, h) = 1;
- R | 4·gcd(k, N²);
- gcd(k, N²) divides u·gcd(N, j)².

In particular **R | 4u·gcd(N,j)²**.

Both divisibility hypotheses hold on the distinguished branch. For even L, q = 4N²/R and
q+4 = 4kh²/R (r09 C1; s1 L1). For odd L, q = 4kh²/R and q+4 = 4N²/R (NB17; s1 L4).

*Proof.* Any common divisor of R and h divides N², and gcd(N,h) = 1, so gcd(R, h) = 1. Then
R | 4kh² gives R | 4k. Together with R | 4N² this gives R | 4·gcd(k,N²). For the last claim, fix a
prime p and write ν = v_p. Then ν(gcd(k,N²)) = min(2ν(j) + ν(u), 2ν(N)). Since ν(u) ≤ 1, this is at
most ν(u) + 2·min(ν(j), ν(N)). ∎

This is the moderator's claim. **A small correction to its corollary.** For even L we have N/h < √k,
and Legendre's condition is R < (√k + N/h)/2. That is not implied by R < √k. A clean sufficient
condition for both parities is 4u·gcd(N,j)² ≤ a. It works because N/h > a, which holds since
A'/C' > a (r09 C1, converse part).

### P2. Pell-side normal form

Call a prefix (N, h; k) **Pell-side** if it satisfies the hypotheses of P1 with the parity sign:
R = kh² − N² > 0 (even L) or R = N² − kh² > 0 (odd L). Define q = 4N²/R (even) or q = 4kh²/R (odd).
Then:

1. q and q+4 are integers, and c := 4Nhj/R is an integer with q(q+4) = c²u.
2. N/h = jq/c (even) or N/h = j(q+4)/c (odd). This is r08-test1 C1's table, recovered here from the
   prefix alone.
3. Put G = gcd(jq, c) (even) or G = gcd(j(q+4), c) (odd). Then h = c/G and N = jq/G (resp.
   j(q+4)/G), and
   - R = 4j²q/G² (even) or R = 4j²(q+4)/G² (odd);
   - **h² | q+4** (even) or **h² | q** (odd);
   - q | 4N² (even) or (q+4) | 4N² (odd).
4. With α = (q + c√u)/2 we have α = 2Nω/R (even) and α + 2 = 2Nω/R (odd).
5. On the distinguished branch (even L), the forced σ = gs + e of r09 C1 equals **zG/(2j)**.

*Proof.*
- (1) In the even case, 4N²/R = q and (q+4)R = 4N² + 4R = 4kh². Then
  c²u = 16N²h²k/R² = q(q+4) is an integer. If c = r/s in lowest terms, then s² | u, so s = 1.
  The odd case is the same with N² and kh² exchanged.
- (2) (N/h)² = N²/h², and j²q²/c² = j²q²u/(q(q+4)) = kq/(q+4) = N²/h². In the odd case,
  j²(q+4)²u/(q(q+4)) = k(q+4)/q = N²/h².
- (3) Reduce the fractions in (2). Substitution gives R. Since (q+4)R = 4kh² (even) and
  gcd(R, h) = 1 (P1), we get h² | q+4. The odd case is analogous.
- (4) 2N(N + hj√u)/R = 2N²/R + (c/2)√u. Here 2N²/R = q/2 (even) or (q+4)/2 (odd).
- (5) Use σ = 2zN/R from r09 C1.4.

∎ (`pellforms.py`, §3.1.)

### P3. Legendre regime

If 2hR < h√k + N, then N/h is an ordinary continued-fraction (RCF) convergent of √k.

*Proof.* |√k − N/h| = R/(h(h√k+N)) < 1/(2h²), and Legendre's theorem applies. ∎

The exact test is: either 2hR − N < 0, or (2hR − N)² < h²k. The converse fails, and §3.1 counts
both regimes.

### P4. The next complete quotient on the Pell side (all L, any genuine orbit, no Egyptian assumption)

Let k be a non-square, and let w_0..w_{L−2} (L ≥ 3) be the genuine Blazys prefix of √k with
x := x_{L−1}. Then

  (G)  |A'² − kC'²| = π'(A' + C'√k)/(C'x + D')   (exact).

If the prefix is Pell-side, then, with α as in P2,

  even L:  **x_{L−1} = z α/(2A') − D'/C'**,  z := π'/C' (a rational number);
  odd  L:  **x_{L−1} = z (α+2)/(2jC') − D'/C'**,  z := jπ'/A'.

*Proof of (G).* The matrix M' has det M' = (−1)^{L−1}π' and √k = M'(x). Hence
A' − C'√k = (−1)^L π'/(C'x + D'). Multiply by A' + C'√k.

*Proof of the formulas.* By (G), C'x + D' = π' g ω/(g²R).
- Even L: ω/R = α/(2N) by P2(4), so C'x + D' = π'α/(2gN) = π'α/(2A').
- Odd L: ω/R = (α+2)/(2N), and π'/A' = z/j.

Divide by C'. ∎

Check: `p4check.py`. The formula holds exactly, in Q(√k), on every Pell-side event in the scanned
range (§3.4).

*Consequence (the size window is automatic).* Take even L, a genuine prefix in the Egyptian normal
form of r09 C1, and y := g x_{L−1} + e. Then C'x + D' = hy and A' + C'√k = g(2N + z/y), so (G) reads
exactly **R = 2zN/y + z²/y²**. Since y > g·w_{L−2} + e, the crude size tests (g d5 + e ≤ 2zN, and
R ≤ 2zN/(g d5 + e) up to the term z²/y²) hold automatically on every genuine prefix. They can only
reject non-genuine Egyptian prefixes, which is consistent with their random-looking behaviour
(r09 C8, s1 C3).

### P5. All-length reformulation: after the Pell side, the distinguished tail is one integrality

Define

  even L:  β := zq/(2A') − D'/C',  t := 2A'β/z;
  odd  L:  β := z(q+2)/(2jC') − D'/C',  t := 2jC'β/z.

**(a)** If the R1.H1 hypotheses hold at length L (either parity), then all of the following hold:
- the prefix is the genuine Blazys prefix of √k;
- the prefix is Pell-side with the same q;
- **β = s = w_{L−1}**;
- t is Lean's t = G/δ.

**(b)** Conversely, suppose a genuine Blazys prefix of a non-square √k is Pell-side, **β is a positive
integer and t is an integer**. Then b_{L−1} = β, b_L = t, and b_i = q for every i ≥ L+1. This is a
q-tail with least onset at most L+1.

Hence for every L,

  (main conjecture)  ⟹  (no genuine Pell-side prefix of depth L−1 has β, t ∈ Z)  ⟹  R1.H1 at length L.

*Proof.*

(a) NB19 C5 and r09 C3 give the genuine orbit and x_L = tα/q. P2 applies by P1's hypotheses (q is
integral). So x_{L−1} = s + s/x_L = s + sq/(tα) = s + (s/t)(α − q), using α(α − q) = q.

1 and α are linearly independent over Q, because q(q+4) = c²u with u > 1. Compare this with P4.
- Even: s/t = z/(2A') and s − sq/t = −D'/C', so s = zq/(2A') − D'/C' = β.
- Odd: s/t = z/(2jC') and s − sq/t = z/(jC') − D'/C', so s = z(q+2)/(2jC') − D'/C' = β.

In both cases t = (2A'/z)s or (2jC'/z)s, as defined.

(b) Use P4 and the definition of β.
- Even: x_{L−1} = β + (β/t)(α − q). Here β/t = z/(2A') = π'/(2A'C') < 1, since A' ≥ π' (continuant
  ≥ product).
- Odd: β/t = z/(2jC') = π'/(2A'C') < 1 as well.

Since 0 < α − q = q/α < 1, we get ⌊x_{L−1}⌋ = β, and x_L = β/(x_{L−1} − β) = t/(α − q) = tα/q.

Next, t < q:
- Even: q − t = 2A'D'/(zC') > 0.
- Odd: q − t = 2(jD' − z)/z, and jD' > z ⟺ A'D' > π'. This holds because A' > π' for L−1 ≥ 2 (as
  B_i > 0 for i ≥ 2) and D' ≥ 1.

Now tα/q = t + t/α ∈ (t, t+1). So b_L = t and x_{L+1} = t/(t/α) = α. Finally α = q + q/α, so every
later digit is q. ∎

(`p4check.py` evaluates β on every Pell-side event, §3.4.)

**What P5 says about the mission question.** At n = 5, 6 the Lean proof squeezes d² | Z against
0 < Z < d². That squeeze is a *local* (content, ℓ-adic) argument. r09 C7 exhibits an n = 8 prefix
that passes every ℓ-adic test. P5 shows that the information left after the global Pell-side
condition is a **single rational integrality β ∈ Z on a genuine orbit**. No digit product plays the
role of d at n ≥ 7. The analogue of "d² | Z" would have to be a lower bound for the denominator of β.

---

## 3. COMPUTED

### 3.1 Pell-side forms and the Legendre regime on all small Pell targets

`py -X utf8 -B pellforms.py 20000` runs over every q ≤ 20000, every 1 ≤ j < c with q(q+4) = c²u
(u > 1), and both parities: **588,344 targets**. Every target satisfies the identities of P1 and P2
(R | 4gcd(k,N²) | 4u·gcd(N,j)², R = 4j²q/G² resp. 4j²(q+4)/G², h² | q+4 resp. h² | q, and the q-forms).
The Legendre implication P3 holds in every case.

The Legendre regime 2hR < h√k + N holds for only **43,856 targets (7.5%)**. Outside it, N/h is still an
RCF convergent for 30,400 more targets. Any argument that requires N/h to be an RCF convergent
therefore addresses only a minority of the targets.

### 3.2 Reduced Blazys convergents are often RCF convergents

`py -X utf8 -B rcfprobe.py 150` covers all 20,975 non-good radicands with a ≤ 150. It counts how often
the reduced i-th Blazys convergent A_i/C_i is an RCF convergent of √k:

| i | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| count | 20975 | 1629 | 1462 | 229 | 59 | 1 | 1 | 1 |

Examples (exact):
- k = 857, prefix (29,105,168,264,861): g = 14616, h = 277325 and **N² − 857h² = −1**. This is the norm
  −1 Pell unit, and the next digit is 31867.
- k = 1138, prefix (33,44,46,72,216): also N² − kh² = −1.
- k = 11810, prefix (108,160,572,616,6792): also N² − kh² = −1.
- k = 15358: the 7-prefix is an RCF convergent with R = 47.

### 3.3 The Pell side is attained on genuine orbits

`py -X utf8 -B pellside.py 1500 10` covers all non-good k with a ≤ 1500 and prefixes of length ≤ 10
(L ≤ 11). For each prefix it tests the full Pell side: R > 0 with the parity sign and
R | 4gcd(k,N²). By P2 this means q, q+4 are integral, N/h = jq/c or j(q+4)/c, and h² | q+4 or h² | q.
In this range that is every global divisibility condition of the distinguished branch.

| L | 5 | 6 | 7 | 8 | 9 | 10, 11 |
|---|---|---|---|---|---|---|
| Pell-side events | 775 | 5524 | **4** | **0** | 1 | 0 |
| ... with inner digits strictly increasing from w_1 | 471 | 15 | 4 | 0 | 0 | 0 |
| ... with z integral | 0 | 0 | 0 | 0 | 0 | 0 |

The four L = 7 events are exact, genuine and strictly increasing. Here z = jπ'/A' and f = j − z:

| k | prefix w_0..w_5 | R | z |
|---|---|---|---|
| 164492 | 405, 702, 729, 1215, 2405, 7770 | 472 | ≈ 1.9917 |
| 331102 | 575, 1386, 1804, 5951, 34624, 547392 | 2 | ≈ 0.9985 |
| 577344 | 759, 912, 1229, 12328, 21168, 23114 | 1 | ≈ 7.9834 |
| 1324408 | 1150, 1386, 1804, 5951, 34624, 547392 | 8 | ≈ 1.9971 |

All four have defect 0 < f < 0.017. Note that 1324408 = 4·331102 shares five of its six digits with
331102.

Defect f = H − z (odd) or a − z (even) across the events:
- L = 5: f ∈ [0.0004, 1.58].
- L = 6: f ∈ [0.002, 2.43]; the strictly increasing maximum is 1.695 at k = 641474, prefix
  (800,868,980,1349,2769).
- L = 7: f ∈ [0.0015, 0.0166].

The extension to a ≤ 5000 is in §3.8.

### 3.4 P4 and β on every Pell-side event

`py -X utf8 -B p4check.py 400 11` covers a ≤ 400 and L ≤ 12, and finds **1296 events**. The P4
formula for x_{L−1} holds **exactly** in every case. **β is never an integer.** Its denominators
(min / median / max) are:
- L = 5: 55 / 1,059,967 / 1.6·10¹²;
- L = 6: 649 / 1.1·10¹⁰ / 2.0·10¹⁵;
- L = 9 (one event): 592,605.

`py -X utf8 -B p4check.py 1500 10` (output in `p4check_1500.txt`) covers a ≤ 1500 and L ≤ 11:
**6304 events, P4 exact in all 6304, β integral in none.** The β denominators (min / median / max)
are:
- L = 5: 55 / 1.5·10⁷ / 2.2·10¹³;
- L = 6: 649 / 1.9·10¹² / 5.7·10¹⁸;
- L = 7: 2.2·10¹⁰ / 1.1·10¹³ / 9.5·10¹⁶;
- L = 9: 592,605.

The L = 8 event of §3.8 (a = 3726) was checked separately: P4 is exact and the denominator of β is
6.3·10¹⁴.

### 3.5 A small Pell norm does not force defect < 1

`py -X utf8 -B rfprobe.py 200 10` takes genuine prefixes with only 0 < R ≤ 4k (weaker than the Pell
side). The maximal defect is 1.58 (L=5), 2.38 (L=6), 2.20 (L=7), 2.54 (L=8), 0.39 (L=9) and
2.54 (L=10).

### 3.6 Constructive check of the converse of s1 Lemma 4 (and of r09 C1's converse)

`converse_check.py L DMAX HMAX` searches all positive prefixes with digits ≤ DMAX in any order (no
ordering or range is imposed; those are premises of the converse) and k = uH² with u < 60 squarefree
and H ≤ HMAX. It keeps the cases where every forced datum is integral, then evaluates the **Lean
hypothesis list with Lean's integer division**: δ | G, E+δ | Ht, Lean t and q equal the formulas,
the radicand equation holds, and s ≤ t.

| L | DMAX | HMAX | instances | failures | example instance |
|---|---|---|---|---|---|
| 5 | 9 | 12 | 3 | 0 | (9,1,2,2,5), k = 245, t = 280, q = 320 |
| 6 | 9 | 12 | 1 | 0 | (9,1,1,2,1,1), k = 200, t = 126, q = 196 |
| 7 | 5 | 10 | 0 | — | |
| 8 | 4 | 10 | 0 | — | |

This backs the converse algebra with real integer instances (L = 5, 6). There are no instances at
L = 7, 8 in these boxes.

### 3.7 Odd n = 7: exhaustive Egyptian enumeration with exact completion (digest target 2)

`py -X utf8 -B odd7.py 24 2 15` (output in `odd7_H24.txt`, about 35 min on 15 processes) runs as
follows. For each of the 20 pairs (u,f) with u > 1 squarefree and uf² < 25 (NB13), each H ≤ 24 with
k = uH² non-good, and z = H − f, it enumerates **all** strictly increasing inner words
I = (c,d,e,b,w) with c ≥ a+1 and zP(I) = H·∏I. These are the odd analogue of r09's egypt8.

The last two digits use the exact integer parametrisation
(Ub − zeP₂)(Uw − zP₃) = z²eP₂P₃ with U = Hπ₃ − zP₃ > 0. For each word, the script records:
- the r08-test1 C3 local tests (adjacent and vertex);
- the sign R = N² − kh² > 0 (genuine side) and the window 0 < R < h² (s1 L4);
- the Pell-side test R | 4gcd(k,N²) (P1);
- the exact s1 L4 completion: s, t, q integral, s ≥ w, t < q.

Totals: **1,547,718 Egyptian words, 14,645 local survivors, 0 completions.**

| (local ok, R>0, 0<R<h², R ∣ 4gcd(k,N²), complete) | words |
|---|---|
| (no, no, –, –, –) | 323,126 |
| (no, yes, no, no, no) | 1,166,343 |
| (no, yes, no, **yes**, no) | 1 |
| (no, yes, yes, no, no) | 43,603 |
| (yes, no, –, –, –) | 3,943 |
| (yes, yes, no, no, no) | 10,150 |
| (yes, yes, yes, no, no) | **552** |

Per pair, (Egyptian words, local survivors):
- (2,1): 1,212,243 words, 9,820 survivors;
- (3,1): 287,195, 3,614;
- (5,1): 31,847, 709;
- (6,1): 12,033, 331;
- (7,1): 3,914, 148;
- (2,2): 140, 13;
- (10,1): 238, 9;
- (11,1): 88, 1;
- (3,2), (13,1), (14,1), (15,1): 6, 11, 2, 1 words, no survivors;
- all other pairs: no Egyptian word for H ≤ 24.

**Conclusion (the odd analogue of r09 C6 plus a global test).** Every local survivor, including the
552 that also pass the sign and window tests, fails the Pell-side divisibility R | 4·gcd(k, N²) of P1.
In the whole enumeration exactly one word passes P1, and it fails the local tests and the window.

Scope. This excludes nothing new for genuine orbits, because NB18 already scanned L = 7 to j ≤ 2·10⁶.
Its value is structural: the P1 test is a single global divisibility that kills every odd n = 7
Egyptian prefix in this box. This is the odd mirror of the referee's "R | 2zN" for the 394 n = 8
survivors.

### 3.8 Pell-side events for a ≤ 5000

`pellside.py AMAX 9 AMIN` was run in 12 parallel chunks covering 1501 ≤ a ≤ 5000 with L ≤ 10.
Outputs are in `ps_*.txt`. Summed over the chunks:

| L | 5 | 6 | 7 | 8 | 9, 10 |
|---|---|---|---|---|---|
| Pell-side events | 1,473 | 18,514 | 2 | **1** | 0 |
| ... strictly increasing from w_1 | 824 | 5 | 2 | 1 | 0 |
| ... with z integral | 0 | 0 | 0 | 0 | 0 |

**A genuine Pell-side event at L = 8** (`py -X utf8 -B l8event.py`, exact) is k = 13889389, which is
squarefree (j = 1), a = 3726, gap 6313, non-good. The Blazys digits are

  3726, 4398, 5864, 7776, 10125, 14080, 22018304, 51312120, 100869988, …

The reduced 7-prefix convergent satisfies **N² − kh² = −1** (R = 1), with g ≈ 1.8·10¹³ and
h ≈ 3.4·10¹³. So q = 4N² (35 digits) is integral, h² | q+4, and every global (Pell-side) condition of
the n = 8 distinguished branch holds on a genuine, strictly increasing orbit. What fails:
- **z = π'/C' ≈ 3724.2533** is not an integer, with defect a − z ≈ 1.747;
- **β ≈ 51312120.5087** is not an integer. Its denominator is 627,794,827,039,708 and ⌊β⌋ = 51312120
  is the actual next digit w_7, as P4 predicts.

P4 holds exactly. The other two L = 7 events are k = 6354455 (R = 5, f ≈ 0.0006) and k = 10140599
(R = 98, f ≈ 0.0017).

### 3.9 P1 alone kills the 394 archived n = 8 survivors

`py -X utf8 -B p1surv8.py` reads r09's `local_surv.json` and `local_surv_f2.json` without modifying
them. For each prefix it computes R₀ = (−N²) mod h² and k₀ = (N²+R₀)/h². By r09 C1.4 this k₀ is the
only possible k. It then tests R₀ | 4·gcd(k₀, N²). **0 of the 394 pass.**

This is a test on (N, h) alone; it does not use e, g or z. So the referee's global test "R | 2zN"
(r09 referee, NB30) can be replaced by the Pell-side test P1. In both parities, every archived or
newly enumerated local survivor (394 at n = 8, 14,645 at n = 7) fails P1.

---

## 4. DEAD_END

- **D1. The RCF-convergent route (digest §5, T2 main target) does not close anything as proposed.**
  - The intended lemma "a Blazys prefix rational cannot be an RCF convergent" is **false** for Blazys
    convergents in general (§3.2). Reduced Blazys convergents of index 5–8 are RCF convergents,
    including norm −1 Pell units (k = 857, 1138, 11810).
  - Restricting the lemma to Egyptian prefixes does not help. On genuine orbits Egyptian prefixes
    have never been observed (K1), so the lemma would be equivalent to K1 in that regime.
  - The Legendre regime covers only about 7.5% of the Pell targets (§3.1), so even a proof would not
    close a length.
- **D2. The Pell side (all global divisibilities: R | 4u·gcd(N,j)², q and q+4 integral,
  h² | q+4 resp. q) is not the obstruction on genuine orbits.** It is attained by genuine Blazys
  prefixes at L = 5, 6, 7, 8 and 9 (§3.3, §3.8). This includes six strictly increasing L = 7 prefixes
  and the strictly increasing **L = 8** prefix of k = 13889389, whose 7-convergent is the norm −1
  Pell unit (R = 1, §3.8). By P5, on a
  genuine orbit everything after the Pell side is the single integrality β ∈ Z (and t ∈ Z). So a proof
  must show that β is non-integral. Equivalently, for non-genuine Egyptian prefixes it must show that
  the Pell side fails, which is what P1 does empirically (§3.7, §3.9) but not by any proof.
- **D3. "Pell side ⇒ defect f < 1" is false.** At L = 6, k = 641474 with the strictly increasing
  prefix (800,868,980,1349,2769) is Pell-side with f ≈ 1.695 (§3.3). Small R alone (R ≤ 4k) allows
  f up to 2.54 at L = 8, 10 (§3.5). The L = 8 Pell-side event of §3.8 has f ≈ 1.747. All six L = 7
  events have f < 0.017, but that is too few data points for a conjecture.
- **D6. "No Pell-side event at L = 8" is false.** I had considered it as a closing route via P5(a).
  It is refuted by k = 13889389 (§3.8; a = 3726, R = 1). Pell-side events do become rare with depth:
  for a ≤ 5000 there are 2,248 at L = 5, 24,038 at L = 6, 6 at L = 7, 1 at L = 8 and 1 at L = 9.
  Their existence is nevertheless not excluded by anything structural.
- **D4. No digit product plays the role of d at n ≥ 7 (answer to the mission question; sharpens s1
  §5 and r09 C7).** At n = 5, 6 the squeeze d² | Z < d² is a local content argument. r09 C7's n = 8
  prefix passes every ℓ-adic test, so no local argument, and in particular no digit product, can work.
  P5 identifies what remains: on a genuine orbit it is one global integrality (β), and for non-genuine
  Egyptian prefixes it is the Pell side.
- **D5 (s1, unchanged).** The divisor-class test behaves like a random event (s1 C3). Conductor ratios
  are not monotone (s1 C5).

---

## 5. CONJECTURED

- **K1 (s1, restated).** On every genuine non-good orbit, z = π'/C' (even L) resp. jπ'/A' (odd L) is
  never an integer for L ≥ 5. By NB13 this implies R1.H1 at every length.
  Evidence: s1 C1 (a ≤ 1200, L ≤ 10; a ≤ 300, L ≤ 12), r09 C5 (L = 8, a ≤ 20000), NB18 (L = 7,
  j ≤ 2·10⁶), and §3.3 here (z is never integral even on Pell-side events).
- **K3 (new, sandwiched).** No genuine Pell-side prefix has β ∈ Z_{≥1} with t ∈ Z.
  - By P5: main conjecture ⟹ K3 ⟹ R1.H1 (every L).
  - Evidence: 1296 events (a ≤ 400, L ≤ 12) with β never integral and with large denominators of β
    (§3.4), plus the 26,294 events of §3.3/§3.8 (a ≤ 5000), none with z integral (β computed for a ≤ 1500 and for the L = 8 event: never integral, §3.4).
- **K2 (s1).** No n = 8 Egyptian prefix passing the local tests has a divisor of 2zN ≡ e (mod g).
  This is superseded in practice by the P1 test (§3.9).

---

## 6. Summary and handoff

**PROVED (new):**
- P1: R | 4gcd(k,N²) | 4u·gcd(N,j)², with a corrected sufficient condition for the Legendre regime.
- P2: the Pell-side normal form, including h² | q+4 resp. q and σ = zG/(2j).
- P3: the Legendre regime.
- P4: the exact next complete quotient on the Pell side, plus the automatic size window.
- **P5: an all-length reformulation.** On a genuine orbit, R1.H1 at L is implied by "no Pell-side
  depth-(L−1) prefix with β, t ∈ Z", and is sandwiched by the main conjecture.

**PROVED (carried from s1, re-checked):** L1 (= NB6/NB17 made explicit), L2, Cor3, L4 (new parts: s, t,
k = ⌊N²/h²⌋, converse; the converse is now backed by integer instances).

**COMPUTED:**
- Pell-target statistics (588,344 targets).
- Blazys-vs-RCF coincidences.
- Genuine Pell-side events (a ≤ 5000), including an L = 8 event with R = 1, with exact P4 and β checks.
- The odd n = 7 Egyptian enumeration (H ≤ 24): 1,547,718 words, 14,645 local survivors, 0
  completions, all survivors killed by P1.
- P1 kills all 394 archived n = 8 survivors.
- The converse instances.

**DEAD_END:** D1–D6. **Not achieved:** closure of n = 7 or n = 8, or a uniform argument.

**Handoff.**
1. The sharpest formal target is K3 at a single length: show that on a genuine orbit with a
   Pell-side depth-7 prefix, β = zq/(2A') − D'/C' is not an integer. P4 makes x_{L−1} explicit, so
   this is a statement about one rational number attached to the prefix.
2. Do **not** try to prove that a depth-7 Blazys convergent is never a Pell target. It can be one: see
   k = 13889389, §3.8 (D6). The obstruction must involve β (equivalently the last-digit congruence)
   or z. The near misses in §3.3/§3.8 are good test cases for any proposed mechanism:
   - k = 13889389, L = 8: R = 1, f ≈ 1.747, frac(β) ≈ 0.509;
   - k = 331102, L = 7: R = 2, f ≈ 0.0015.
3. P4/P5 are ring identities plus a floor argument, so they are suitable for Lean once the genuine
   orbit is available. In the R1.H1.R1 file it is not, since the hypotheses only give the word. In
   Lean it would be more practical to state P5(a) directly from the hypotheses via `even_norm` /
   `odd_norm`.

Files in this folder:
- `odd7.py`, `odd7_H24.txt` (§3.7);
- `pellforms.py` (§3.1);
- `rcfprobe.py` (§3.2);
- `pellside.py`, `pellside_1500.txt`, `ps_*.txt` (§3.3, §3.8);
- `p4check.py` (§3.4);
- `rfprobe.py` (§3.5);
- `converse_check.py`, `converse_L*.txt` (§3.6);
- `p1surv8.py` (§3.9).
