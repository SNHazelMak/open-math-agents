# P7 verification report (verifier 1, independent re-check)

**Claim (P7).** In a nonconstant periodic Aut-sequence of finite 2-groups, the minimum order is not 2^10. Combined with P3–P6, every member has order at least 2^11.

**Verdict: correct.** There are no fatal or serious findings. Findings 13–16 are cosmetic or fixable presentation points.

An earlier verification pass left a report, now saved as `P7_ver1_earlierpass.md`, and the files `P7_ver1_{indep,mass,spot}*`. I re-read that pass critically. I reuse its outputs only where this report says so. All new files from this pass are named `P7_ver1r_*`.

The mechanical screen (`P7_s1_screen.g`) only tests the sharp example of order 2048 and some controls. It does not test the exclusion of order 2^10, so I gave it no weight.

## A. Proof steps checked by hand

1. **§1 set-up (correct).**
   - **Edge choice.** If orders vary, take an edge with |P| > |A| = 2^10. Otherwise take the source with the largest centre.
   - **E ≥ 4 at every member.** By P3, E is constant along the cycle. The elementary-centre case would force the minimum to be at least 2^11.
   - **Webb's theorem.** There is a noninner automorphism centralising Z, so o ≥ 1. With |A| ≤ |P| this gives o ≤ n, hence m ≤ 9.
   - **Davitt.** For m ≤ 4, |P| divides |A|, so n = o.
   - **(A1).** X ≅ Hom(I,Z) = Hom(W,Z) through shifts that kill Z. These shifts are automatically bijective, and composition corresponds to addition. T = C_A(I), and C = T ∩ Inn ≤ X.

2. **(B) and (D) (correct).**
   - **t0 ≥ n+1.** The top factor of W0 contributes |Z|, and since d ≥ 2 there is at least one more factor.
   - **t ≤ u+o and v+t0 ≤ 10.** Both follow from |IT| ≤ |A|.
   - **(D).** Shifts of a purely nonabelian H by maps into Z(H)×B are bijective, using Adney–Yen on the H-coordinate and a triangular argument. The three subgroups give distinct products. The case split is:
     - If exp S ≥ E, then S maps onto W, so Hom(S,Z) ≥ Hom(W0,Z).
     - Otherwise, P3 gives exp U ≥ E, so exp B = E. Then |Hom(B,Z(H))||Aut B| ≥ |Z|/2, which is at least the ratio |Hom(W0,Z)|/|Hom(W,Z)|.

3. **Webb, tie and Frattini bullets (correct).**
   - **Webb bullet.** The image of A on Z has order at most 2^{o-1}. This gives t−h ≤ o−1, and for o = 1 it gives exp W ≥ E.
   - **h = u+o.** Then A = IX, X is abelian and Z(A) = X. Also Z(A) ∩ Φ(A) = (C∩Φ(I))X², and P3 applied to A forces exp(C∩Φ(I)) ≥ E.
   - **Cyclic tie.** A = IT acts trivially on P/Φ(P), because Z ≤ Φ(P), and A fixes the central involution. So the 2^{d(P)} shifts into Ω1Z are central. This gives Z(A) of exponent |Z| containing a C2², so |Z(A)| > |Z|. That contradicts |Z(A)| ≤ |Z| when n = o, which is the constant-order case.
   - **Displacement argument.** f_σ mod Z² defines a homomorphism T → Hom(P, Z/Z²), since T acts trivially on Z/Z² for cyclic Z. If the image of f_α lay in Z², the binomial expansion would give α^{E/2} = 1, since v2(binom(E/2, j)) ≥ log E − j. So β ∈ C∩Φ(I) has order at least E.
   - **Scope.** The Frattini test is applied exactly when h = u+o, or when Z is cyclic, t0 = u+o and n > o. Both the scripts and my code do this.

4. **§2: m = 9 ⇒ d ≤ 3 (correct; every line re-derived).**
   - **Z is cyclic.** Noncyclic Z with E ≥ 4 has n ≥ 3, so h ≥ 9 > 8 ≥ u+1.
   - **D.** The square map Ω1C → Z/Z² is well defined and linear, because cross commutators lie in ⟨z⟩ ≤ Z². Hence l ≥ d(C) − 1 ≥ d − 2.
   - **τ_b.** The lift with y² = z exists because z ∈ Z², and then τ_b is an automorphism. I checked the XOR identity case by case. The condition y² = z, rather than 1, is genuinely needed.
   - **D ≤ Φ(I).** A acts on I/Φ(I) through A/I of order 2. Two distinct nonidentity transvections, with distinct kernels by injectivity, would contradict this.
   - **Symmetric span.** Because θ_b kills D, the displacements add. The span of the rank-one matrices ww^T is the full space of symmetric matrices over F2, of dimension l(l+1)/2.
   - **h = u.** This gives 2^6 > 2^{10−h}, a contradiction.
   - **h = u+1.** Then A = IT, so every τ_b is inner on I.
     - The y_b and C lie in ⋂ ker θ_b. Here [y_b, y_b'] ∈ ⟨b⟩∩⟨b'⟩, and θ_b(c) = 0 follows from c being central, not from commutators in P.
     - log|H:C| = l(l+1)/2.
     - The chain 5 ≥ 9−d ≥ v ≥ l + l(l+1)/2 ≥ 5 forces d = 4, l = 2 and h = 5. Then the Hom count gives E = 4 and W of type (2^s,2,2,2).
   - **Final steps.**
     - (S) is bilinear on H.
     - c ∈ C∩Φ(I) of order 4 exists by bullet 3, since h = u+o.
     - [c̃, x̃] has order 4 on the long generator.
     - c = x^{2j}d0 with d0 ∈ I', and [d0, x] = 1.
     - I' ≤ ⟨a, D⟩: a = [p,q] lies in H, which is central modulo D, so its normal closure modulo D is cyclic.
     - [p², q] = a²[a,p] gives a² ∈ D.
     - In both cases (x ∈ H, or x = p ∉ H), θ_{a²}(x) = 0, using (S) with k = x².
     - Hence [d̃0, x̃]² = 1, which is the contradiction.

5. **§3 counting (correct).**
   - **Lift changes.** They form a free action of Hom(F,Z)/Hom(W,Z), so there are 2^h·R marked classes.
   - **Stabiliser.** Aut P maps onto the stabiliser, with kernel X. This gives |Aut P| = 2^h·Q/b.
   - **Bounds.** b ≤ 2^h·R gives Q ≤ 1024R. The zero map is not good, so R < |Hom(M,Z)|.
   - **Exponent test and Möbius inversion.** The exponent test is valid. The Möbius weights sum to Π(1−2^i), which is 1 for k = 0 and 0 otherwise.

6. **§5 model (correct).**
   - **Coordinates.** The K-coordinates range over Hom(C_{ns}, Z). The W-coordinates are taken mod gcd(w_i, z_j), because a change of lift changes the i-th power relation by ζ^{w_i} and leaves N∩F' alone.
   - **Code.** `P5Cover` checks the cover, fibre product, relation basis and lifted automorphisms. `P5Orbits` checks that each action is a permutation.
   - **Deduction.** max orbit ≤ required/2 implies |Aut P| ≥ 2048.

7. **§4 is logically redundant.** §5 counts every extension with the given (I, Z), direct factors included. See finding 13.

## B. Independent computations (this pass)

8. **Own filter implementation and brute-force R (`P7_ver1r_scan.g`).** This is written from scratch. It uses:
   - its own partition enumeration and its own embedding test;
   - |Aut I| computed directly;
   - `AbelianInvariantsMultiplier`;
   - R counted by **brute force over Hom(M,Z)**, checking every nonzero involution of Z(I) on an `EpimorphismSchurCover`, with no Möbius inversion and no P4 `GoodCount`.

   Results:
   - **m = 3, 4, 5, 6** (`P7_ver1r_scan_small.out`). The statistic vectors equal the author's DONE lines exactly; for m = 6 both are [256,267,0,31,84,99,35,12,6]. The VKEEP rows, including R, equal the author's KEEP rows. For example, R = 9 for (16,3, C32×C2), R = 24 for (32,2, C16×C2), and R = 8 for (64,67, C16).
   - **m = 9.** My runs started at the author's chunk boundaries 22001 and 41401, so my cumulative vectors are directly comparable with the author's `AT` lines. Each one is identical:

     | Index (before) | Author and verifier vector |
     |---|---|
     | 23000 | [999,530,62,0,260,208,0,0,0] |
     | 24000 | [1999,1161,125,0,529,504,3,0,0] |
     | 42000 | [599,458,14,0,197,198,49,0,0] |
     | 43000 | [1599,934,34,0,412,367,121,0,0] |

     My code is about 10× slower than the author's on the shared machine, so only these windows finished within 900 s. No index ≤ 60903 that I processed had rank > 3 (no RANKFAIL).
   - **m = 8, 1000–1320** (partial, `P7_ver1r_scan_8.out`). The raw survivors (1179, 1188, 1202, 1316, 1318–1320) all have R ∈ {0, 8} with Q > 1024R, so they are excluded. This agrees with the author's log: there are no KEEP rows after 396.

9. **Per-orbit direct check of §5 (`P7_ver1r_orbdirect.g` / `.out`).** This covers 15 of the 27 rows, 176 orbits in all: every row with at most 23 orbits, plus (16,3, C32×C2). For **every** orbit I built a representative and computed |Aut P| with `AutomorphismGroup`. I compared it with 2^h·Q/b, and checked the centre type and IdGroup(P/Z(P)).
   - Mismatches: **0 of 176.**
   - Minimum |Aut P| per row is 2048, 2048, 4096, 4096, 2048, 8192, 8192, 8192, 4096, 2048, 4096, 2048, 8192, 4096 and 2048, all at least 2048.

   This check is independent of the orbit-length bookkeeping. If an orbit were split or merged wrongly, the per-orbit identity would fail.

10. **Earlier-pass evidence, re-read and accepted.**
    - The independent filters match on the full ranges for m ≤ 7 and on m = 8 indices 1–1000. For m = 8 the KEEPs found agree up to index 333; that run crashed on a coset enumeration before 396.
    - Mass identity against the catalogue: Σ |Aut I||Aut Z|/|Aut P| = R for all (I,Z) at orders 64 and 128, with 0 mismatches.
    - Census spot checks: 65 of 65 agree.
    - SmallGroups(512) rank-boundary samples: 0 bad.

11. **Library ordering.** The author's control output lists the (rank, class) intervals of SmallGroups(512). Indices 2–2044 have rank 2 and 2045–60903 have rank 3. Rank-4 groups start at 60904, which the earlier sample confirms. Together with the 12 abelian groups of rank ≤ 3, which is the number of partitions of 9 into at most 3 parts, this gives the nonabelian count 60891 that the author reports.

12. **No counterexample was found.** Every independent count agrees with the author's, and every built representative has |Aut| ≥ 2048.

## C. Findings

13. **(cosmetic)** §4 (abelian direct factors) is not needed for the logic, because §5 already counts all P with the given (I, Z). It could be reduced to a remark.

14. **(cosmetic / fixable)** The cut at m = 9 relies on SmallGroups(512) being ordered by rank, with the library's `SMALL_GROUPS_512_TYPES` intervals. A one-line citation of this ordering (Eick–O'Brien) would make the dependency explicit. The ordering is supported by the endpoint checks and by random samples.

15. **(cosmetic)** In §1 the sentence "In all cases exp(C∩Φ(I)) ≥ E is necessary" means *in the cyclic case with t0 = u+o, whether or not n = o*. The wording should say so. The code applies it exactly there.

16. **(cosmetic)** The census of |Aut I| for orders ≤ 256 is imported from earlier verified rounds. My scan (finding 8) recomputes |Aut I| directly on the ranges it covers and agrees.

**Verification coverage.** These parts were independently reproduced: the hand proof in full; the scan for m ≤ 7 in full; m = 8 partially; m = 9 on four comparison windows; and the orbit step on 15 of the 27 rows. The remaining parts of the m = 8 and m = 9 scans agree with the author's code but were not re-run independently. Every overlap agreed exactly, so I see no reason to doubt them.
