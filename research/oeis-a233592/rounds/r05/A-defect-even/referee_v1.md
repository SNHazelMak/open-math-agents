# Referee report v1: A-defect-even (round 5)

**Overall verdict: accept.**

* **C5 closes the even distinguished branch at length L = 6 completely** (Lean H1 with n = 6). It needs no digit bound and no square-factor hypothesis.
  * I re-derived every step by hand.
  * Independently, C6 at i = 3 gives a second proof.
* C6 (the cut divisibility), C7 and C10 are correct, rigorous and new necessary conditions at every even length.
* L = 8 is **not** closed, and the report says so honestly; C9 is an accurate dead end.
* C1 is a short corollary of the NB13/r03 norm identity.
* C2 is largely a rewriting of the known relation n²(q+4) = h²kq. It also adds two new tools: the congruence and the D-bound.
* For C3, the range a ≤ 999 was already known (NB8, NB14). L = 6 is superseded by C5. Only L = 8 with 1000 ≤ a ≤ 2000 is new.

**What survives in H1 after this round:** odd n ≥ 5 and even n ≥ 8.

## Reproduction (COMPUTED)

All commands below were run from `rounds/r05/A-defect-even`. Outputs are in `referee_v1/out_*.txt`.

**Author's scripts.** All reproduce the report exactly.
* `py -X utf8 -B forward.py 1 300 12`: 86,294 radicands, `hits []`.
* `py -X utf8 -B forward.py 301 2000 8`: 3,875,139 radicands, `hits []`.
* `py -X utf8 -B verify.py`: no assertion fails, and the word, cut and negative-case counts are identical to the C8 table:

  | L | words | cuts | negative |
  |---:|---:|---:|---:|
  | 4 | 1909 | 1909 | 0 |
  | 6 | 6933 | 20799 | 196 |
  | 8 | 6444 | 32220 | 276 |
  | 10 | 3676 | 25732 | 160 |
  | 12 | 2076 | 18684 | 135 |

* `py -X utf8 -B eight.py 20 80`: the first printed prefix is (a,z,B,c,d,e,m,j,h) = (3,2,4,4,6,32,34,559,76024), which is the C9 example.

**My own scripts (independent code).**

`referee_v1/indep.py`, run as `py -X utf8 -B referee_v1/indep.py 14 60 8 30 5 16`:
* **How the words are generated.** I do not use Mapika's matrix test. Words come from the r03 B-distinguished closed forms: q = 2·al_{L-1}·ga_L/p and t = 2s·al_{L-1}·ga_{L-1}/p, with s ≤ t < q.
* **How k is generated.** k = a²p²q(q+4)/(4G²Γ²), where a is 1, 2 or 3 times the least a that makes k integral.
* **Proxies.** These are integral proxies: the order a ≤ b_1 is not imposed, so only the algebra is tested.
* **What it checks.**
  * the norm identity;
  * all of C1, and all of C2 (including D/λ | 2z, D/λ | 4·gcd(k,n), the D-bound and the congruence);
  * all C4 auxiliary identities, including both expressions for T, and d | l·z²;
  * d | z at L = 6 (C5);
  * every C6 cut, with an independent matrix-product implementation;
  * U | z and the f lower bound (C7);
  * the C7 negative-case equalities and the explicit L = 8 conditions;
  * the general C10 valuation inequality at every cut, gcd(m,j) | z, coprimality of U_m and U_j, and the two residue congruences for s.
* **Counts.** Every assertion passes.

  | L | words | records (×3 multiples) | cuts | negative prime/cut pairs |
  |---:|---:|---:|---:|---:|
  | 6 (prefix ≤ 14, s ≤ 60) | 34,222 | 102,666 | 307,998 | 2,130 |
  | 8 (prefix ≤ 8, s ≤ 30) | 17,632 | 52,896 | 264,480 | 1,708 |
  | 10 (prefix ≤ 5, s ≤ 16) | 3,971 | 11,913 | 83,391 | 379 |

  The L = 8 per-prime valuation conditions in C7 were exercised 110 times.
* **C9 numbers, recomputed from continuants:** aA' = 316791936, Γ = 87579648, E = 87427600, z = 2, M = 274993/76024. For k = 14 and k = 15, D = 5293930015 and 11073578591. The C2 bound is 549986/322559 < 2, and the five K_i with b_i | 2K_i are as stated.

`referee_v1/fwd_indep.py` (independent forward orbit, **no early exit**), runs `301 1400` and `1401 2000`:
* 1,848,683 + 2,026,456 = 3,875,139 radicands, with zero hits of integral z at L = 6 or 8.
* It also asserts that the digits are nondecreasing with b_1 ≥ a. This confirms C3's second scan without relying on its pruning rule.

## Claim-by-claim

### C1: trivial_or_known (correct)

* gcd(a,G)² divides both kG² and (aA)², hence z², so gcd(a,G) | z and therefore gcd(a,G) | f.
* B | G holds since ga_2 = B and ga_3 = B(b_2+1).
* The valuation identity 2v(G) + v(k) = 2v(l) at ℓ | a/l holds because gcd(a/l, z/l) = 1, so a_*²A² − z_*² is an ℓ-unit.
* "a | Γ by zΓ = ap" needs gcd(a,z) = 1. This is available in the case being considered (gcd(a,f) = gcd(a,z)), but should be said.

All of this is correct, but each step is a one-line consequence of the known norm identity kG² = (aA)² − z² (r03 C2 / NB13).

### C2: accept (minor presentational points)

* **Checked.** I checked each of the following:
  * aA − z = MG (determinant with sign +, L even), hence h | G;
  * D(G/h) = 2zn, from (k − M²)G = 2zM;
  * qD = 4n² and (q+4)D = 4kh², hence D | 4k because gcd(D,h) = gcd(n²,h) = 1;
  * gcd(D,n) = gcd(k,n), and the standard fact gcd(D/λ, n/λ) = 1, which gives D/λ | 2z and D/λ | 4λ;
  * D(aA − z) = 2zn², hence a_* | D + 2n²;
  * D ≤ 2znh/(b_{L-2}Γ + E), from s ≥ b_{L-2};
  * the window on h², from M ∈ (a, a+1) and 1 ≤ D ≤ 4k. Here A' > Γ, since al_i − ga_i = 1, 0, 1, b_2, … stays positive.
* **Novelty caveat.** M is exactly r04 A-global's M = rq/S = n/d, with h = d. The relation qD = 4n² is the identity n²(q+4) = d²kq used in r04 C3. What is new is combining it with z: D(G/h) = 2zn, the congruence mod a_*, and the D-bound. These are genuinely used in C6, C10 and C9.
* **Wording.** "Prefix-only" is accurate for the D-bound only, which also involves k. The upper end of the h²-window involves G, which depends on s.

### C3: accept (COMPUTED; novelty partially overlapping)

* **Reproduced.** The scan reproduces exactly, and I confirmed it with my no-pruning scan.
* **Correctness.** The floor formula, the conjugate-sign argument and the pruning rule are all correct. The pruning rule follows from the r04 increments a·r_{j−1}/(b_j r_j r_{j+1}) < a/b_j for j ≥ 2, together with a zero increment at j = 1 and the monotone digits. Pruning only discards cases with 0 < f < 1, which forces z ∉ ℤ.
* **Overlap with known results, not acknowledged in the report.**
  * The range a ≤ 300 has k ≤ 90,600, already covered by NB8's forward check (k ≤ 10^5, 60 steps).
  * The range a ≤ 999 is covered by NB14's "no late hit for k < 10^6".
  * L = 6 is superseded by C5.
* **New content.** L = 8 with 1000 ≤ a ≤ 2000. The test used (integrality of z) is a weaker necessary condition than an actual tail. Its emptiness is nonetheless a meaningful structural observation.

### C4: accept (correct; superseded by C5)

* **Checked.** All substitution identities hold:
  * uH = d(e+1), vJ = d(c+1), uJ = ad − z;
  * avH = Γ/B, zvH = cde;
  * A' = Hn', Γ = BavH, G = BvW;
  * RW = 2zn', from (k − M²)G = 2zM.
* **Integrality.** lH ∈ ℤ follows from the Bezout combination of avH and zvH together with gcd(u,v) = 1. Then d | lHJ.
* **T identity.** I re-derived T = (2z(e+1) − Rr)J/(aH) = 2z − (2z² + RJ²)/(ad) by hand, using rv = (c+1)H, ru = (e+1)J and (e+1)J/H = a − z/d.
* **Conclusion.** RJ² ≡ −z² (mod d) then gives d | lz².

### C5: accept (main result; closes L = 6)

The Egyptian identity is zd(c+1)(e+1) = (ad − z)ce. I checked the proof line by line at a prime with D = v(d) > Z = v(z):
* v(ad − z) = Z, hence v(ce) = D + U + V and v(u/v) = Z − D − U < 0.
* So u is a unit, v(v) = D + U − Z, v(H) = D + V ≥ D and v(J) = Z.
* The congruences W ≡ −J (mod p^D), n' ≡ −u and R ≡ −u² (mod p^{D−Z}) are valid because k, B, a and s are integers. Every quantity involved is p-integral.
* Together they give RW ≡ u²J ≡ −zu (mod p^D) and 2zn' ≡ −2zu (mod p^D). Hence p^D | zu, which contradicts v(zu) = Z < D. Nothing divides by 2, so p = 2 is included.

Therefore d | z.

The hypotheses used are only these:
* a, z, k and the digits are integers;
* z = ap/Γ;
* kG² = (aA)² − z² (r03 C2 / NB13, valid under Lean H1 via the radicand equation).

The final contradiction 0 < z < a ≤ b_3 = d uses NB13 (z < a since r_5 > 1) and H1's ordering w_0 = m ≤ w_1 ≤ ….

C6 at (L, i) = (6, 3) gives the same conclusion independently, with S/gcd(S,δ) = 1 and Y/gcd(Y,Y') = e/gcd(e, e(s+1)) = 1. On 102,666 independent proxy records d | z always holds. There is no circularity: the conjecture is never assumed.

### C6: accept

* **Matrix identities.** I verified each of the following:
  * Γ = RX + SY;
  * zΓ = δN, with δ = ab_1⋯b_{i−1};
  * X'Y − XY' = ±N, as the second-column swap of the suffix determinant;
  * GY = ΓY' + σRN;
  * (MR − P)N = −σzY, using aAY − aA'Y' = σPN;
  * J = RN/h ∈ ℤ.
* **Case v(N) ≤ Z + v(Y).** b_i divides X and X' (first row of M_{b_i}), so the determinant gives b + min(v(Y), v(Y')) ≤ v(N).
* **Case v(N) > Z + v(Y).**
  * v(n) = 0 and v(J) = Z + v(Y).
  * The congruence 2znY ≡ znY (mod p^{Z+v(Y)+1}) is correct. It uses DW = 2zn, D ≡ −n² and nJ = PN − σzY.
  * v(g) = v(δ) + v(Y) − v(R) is correct, using v(h) = v(R) + v(N) − Z − v(Y).
  * The final inequality uses v(N) ≥ b + min(v(Y), v(Y')), which comes from the determinant. This was stated only in the first case; it is a harmless omission.
* **Special cases.** The specialisations at i = L−3 (S = b_{L−4}·ga_{L−4}, Y = j, Y' = j(s+1)) and at L = 6 are correct.

This is a new, general and genuinely useful lemma.

### C7: accept

* **U | z.** This follows from C6. The bound 1 + ((a−1) mod U) ≤ f holds since f ≡ a (mod U) and f ≥ 1. The quantity U depends only on the prefix, because gcd(Y,Y') = gcd(Y,Y_0).
* **Negative-case equality.** v(W) = v(2) + Z holds, so v(gY') ≥ Z + v(Y), and the reverse inequality comes from C6.
* **L = 8, at cut 3.** Y = eK and Y' = e(sK + (m+1)j), so gcd(K, (m+1)j) = gcd(m,j).
* **L = 8, at cut 5.** S/gcd(S,δ) = F/gcd(F, acd).
* **Per-prime argument at v(m) > Z.**
  * v(F) > v(acd) forces v(c) = v(d) and v(c+1) = 0.
  * R = B(eF + d(c+1)) has valuation v(B) + v(d).
  * The negative case applies and gives v(acej(s+1)) = Z, hence gcd(d,m) | z.

All of these steps are verified by hand and on the proxies (110 prime instances).

### C8: accept (COMPUTED)

The table reproduces exactly. The checks use exact integers and Fractions only. The caveat about the proxies (a ≤ B is not imposed) is stated correctly.

### C9: accept (DEAD END, accurate)

* The prefix is ordered.
* The five K_i and b_i | 2K_i are confirmed independently.
* The C2 contradiction is confirmed: k ∈ {14, 15} is forced by M² ≈ 13.08 and k < 16, which gives D ≥ 5.29·10^9 against D ≤ 549986/322559.

The report correctly presents this only as a limitation of C6/C7, not as an orbit.

### C10: accept

* **Valuation inequality.** v(k/M) = v(k) + v(h) ≥ 0 at p | h_i, so (k/M)R − P is p-integral. Also k/M = M + 2z/G. The identity ((k/M)R − P)/(MR − P) = 2ΓY'/(GY) − 1 is correct, so v(1 − 2ΓY'/(GY)) ≥ v(h_i).
* **Last two cuts.** h = U_m with Y'/Y = s+1, and h = U_j with Y'/Y = s.
* **Coprimality.** A common prime would make (s+1)/s ≡ 1, i.e. v(1/s) ≥ 1, which is impossible. So gcd(U_m, U_j) = 1, which is equivalent to gcd(m,j) | z.
* **Residue classes.** The two classes for s follow after multiplying by the p-integral G/Γ = s + E/Γ. The CRT step is valid.
* **Corollary.** m | j is impossible because m ≥ a > z.

## Minor issues (no effect on verdicts)

1. Several symbols are overloaded. R is used for a matrix entry (C6) and for kB²v² − n'² (C4). D is used for kh² − n², for v_p(d) (C5), and for Lean's D. The letter v is used for a valuation and for a denominator. C5 flags this, but a final write-up should rename.
2. C1's "a | Γ" should state that it uses gcd(a,z) = 1.
3. C3 should cite NB8 and NB14 and state that the new range is only L = 8 with a ≥ 1000.
4. C6's second case should restate the determinant bound v(N) ≥ b + min(v(Y), v(Y')).

## Summary

* **New and correct (accept):** C5, the L = 6 closure of H1, by two independent proofs (C5 and C6 at i = 3); C6, a cut divisibility at every even length; C7, the prefix-only lower bound f ≥ 1 + ((a−1) mod U) and gcd(b_3, b_5) | z at L = 8; C10, gcd(b_{L−3}, b_{L−2}) | z and a residue class for s; C2, the D-identities with congruence and bound; C4, superseded by C5.
* **Known or easy:** C1.
* **Computed and reproduced:** C3, C8.
* **Dead end, accurate:** C9.
* **Still open:** even lengths n ≥ 8 (the C9-type prefixes pass every cut test) and all odd lengths.
