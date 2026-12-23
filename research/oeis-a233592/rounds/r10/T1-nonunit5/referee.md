# Referee report — r10 / T1-nonunit5 (final report `s2/report.md`)

Referee: adversarial, different model family. Date 2026-12-22.
All referee scripts and logs are in `referee/` (team files untouched).

## 1. Mechanical screen

| Run | Result |
|---|---|
| `s2/check.py` (re-run, 69 s) | Exactly as claimed: C1–C2 on 25 records (24 second, 1 third power); D1–D5 algebra OK; D6 `ordered 233`, no `cut` key (0 pass); contacts `13004 / 4291 even / 508 odd`, no `d` key (0 reach admissible d); s1 algebra OK; small box `1991734 4344 0`. Log: `referee/rerun_log.txt`. |
| `s2/discover.py` (re-run, python-flint 0.9.0, 217 s) | All 19 conics verified, interval counts and max-floor column identical to the report's D7 table (sum 233). |
| `referee/indep.py` (own code, flint `fmpz_mpoly`) | C4/C5: exact division `J0 | H^5P + H^2WU^2F0` in Z[z,h]; constant and linear coefficient of Q0 in N match C5 verbatim; total degree 5; degree-5 form at h=z(1+x) matches; weighted low-degree sum = 229679; integer identity `1331·J0(-2z-7) = I·q + 844`; the degree-5 form is negative and below 130(x^2+4x+3)^2 on a 501-point grid in [0,1/2]. Independent small box (tests N | G·IH for some G ≤ 9 directly, and T | DN): `1991734 4344 0`. |
| `referee/certs.py` (own verifier of D5/D7) | Uses the team code **only** to locate the integer vectors (364 coefficients per interval). Verification is independent: (i) the D5 ratio identities A'/e, B'/e, λ/e, g0/e², p are re-derived symbolically from the D1–D2 integer definitions with c, f, δ symbolic (SymPy `cancel`); (ii) the 364 polynomials 𝒟M/e^11 are rebuilt in pure-Python integer arithmetic from my own derivation f^{22-i-j-2l-g} δ^{11-i-j-l} D0^{11-l-g} P^{10-2g} A0^i B0^j λ0^l G^g T^h, and tested against M computed directly from the integer definitions at random rational points; (iii) for each certificate, the T^0..T^5 layers are checked to vanish, B is substituted exactly at x=(m0+w0u)/10^4, T=v/10^8 with `Fraction`, and both inequalities S0<2C0, S0<10^4 f^22 δ^11 (1+x_-)^11 (x_-^4+cx_-^2)^10 are checked; (iv) interval coverage of each D4 window is checked. **All 233 certificates pass; coverage complete; max S0/bound = 0.9908** (c=0, f=1). Log: `referee/out_certs.txt`; vectors `referee/certs.json`. |
| `referee/indep.py::offset_two` | Brute-force enumeration of partial offset-two data (r08 C4/r09 C7 relations, integral v,d,h,p, ordering, Z^2<2e^2+2e/L) for e ≤ 1200, asserting D1 (r, ρ, A | 2(3r+C^2) when the radicand divisibility holds), D2 (fw<28, 4 | fw, c ∈ Z), D3 (c ∈ {0,1,2}, J | 2e−R, J<U<e, e<8C^2, A<20C^2) and the parametrisation 2Fp = UR^2+cJZ^2−2F. See `referee/out_offset2.txt`. Only m=v records occur in this range (28 records, no assertion failures); the m<v branch is therefore not exercised numerically and D3 was checked by hand. |

## 2. Line-by-line review

**Transfer/notation.** Identical to r09/A-H2-n5 lines 5–27 and r08/test2 C4; correct.

**C1 (PROVED).** Folded matrix (aA, adT; pC, pdV) is right; comparing coefficients after x5=t(E−1)/q
gives X, X', and XX'=kp^2; the earlier-digit identity follows the same way. Checked on 25 records.

**C2 (PROVED).** P=zU4−(vt/d)U3 reduces to aR+pD√k using vt/d=vz+K and T−vU=m(p+1); with
y4=d(z−E^{-1})/t it equals E^{-1}U4. Expanding E^{-1}=(Q−f√u)/2 gives both displayed formulas, so
2aR and 2pjD are integers directly; hence den K | 2aU and den K | 2pjl. Crossed formulas, V−D≠0
(norm −q·N(U4)<0 since β4>1 forces N(U4)>0) and V+D≠0 (else β4=E) are correct. D=0 ⇔ β4=E^2 is
correct and confirmed on all 25 records.

**C3 (PROVED).** Every step re-derived: N | GRH from P_*=GRH/N; R=brL | brI; gcd(W,br)=1 by
D≡−1, X≡1 (mod W); T | DN; the J0N^2 | BZ^2WU^2 argument (N | GU since U≡−IH mod N; both
terms of 4·729a^2J0N^2 − BZ^2W^2U^2J0 are divisible by 4J0N^2). gcd(J0,bs)=1 via J0≡−z−2 (mod s),
≡−3(z+2) (mod b), D(−2)=−1 and h+z+2≡2 (mod 3). gcd(J0,N) | 844G via pseudo-division by 11z+38.
All dependencies (NB26, NB28 C1–C4) are correctly cited with their hypotheses.

**C4 (PROVED).** NT | GP and J0 | BZ^2P (via the verified identity and gcd(H,J0)=1) are correct;
lcm gives J0NT | gcd(J0,NT)·BZ^2P. P≠0 and the size bound |P|<131(x^2+4x+3)^2 z^5 for z ≥ 96000
are verified (229679/96000<9 ≤ (x^2+4x+3)^2). J0NT>(x^2+4x+3)^2 z^6 is correct. Combined with NB28
C5 (q ≤ 10^48 ⇒ z>8·10^11 via q<2z^4) the bound 614765913408 gives the contradiction.

**C5 (PROVED).** Q0 ∈ Z[z,h] verified; NL | GQ0 from the N-expansion (constant term uses N | GIH and
L | I; linear uses L | I; rest L | N). J0NL | BZ^2H^5P: BZ^2Q0J0 is divisible by NL·J0 because
BZ^2=4BG^2, and the other term by J0N^2. Dividing by NL before cancelling H^5 is legitimate since
NL | BZ^2P. With gcd(J0,bs)=1, J0NT | BZ^2P, forcing z<95892. With the independently reproduced box
1000<z<96000 (C6) and NB26 (z ≤ 1000), NB28 C2 (F=0), this closes the third power without the Pell
enumeration. **This is the main new result: the length-five third-power branch β4=E^3 is excluded
(paper proof, conditional only on accepted NB26/NB28).**

**C6 (COMPUTED).** Reproduced by re-run and by an independent implementation. The 25-record check
is an algebra test only (records have a>p), as the team states.

**D1 (PROVED).** u, b, J | m, gcd(J,e)=1, J | b, CV=n(z−1), 2N0=(Ah+j)Z, z−1 | j(Ah+j),
V | J^2(ABZ+nC) ⇒ V | ABZ+nC, ρZ=n(r+C^2), A | n(3r+C^2) (via jZ≡−2n mod A), 2nN0=JrVZ and
n^2q=rV^2 — all re-derived by hand; the q formula is consistent with kp^2=N0^2+2N0jZ/(z−1) and X=N0.

**D2 (PROVED).** f=eR−Z^2=n(2e−Z)/A>0; w integral (r09 C7); coordinates A, j, b, 2fp re-derived.
fw<28 at n=2 (j>A ⇒ Z>e ⇒ f<2e/A; w<14A/e). 4 | fw via 8(p−1)=2bR−fw and the parity case split
(checked). Consistent with the 28 m=v records found by the enumeration.

**D3 (PROVED, minor gap).** F, c, the parametrisation and n^2c ∈ Z are correct. The sharpening:
Z>e, R>Z, A(eR−Z^2)=2(2e−Z)−eZ(u−j)<0, R<2e (the R=2e case uses d ≥ v correctly),
A(2e−R)=4m−j(2e+Z) are correct. **Gap:** for even A and even C the text says "cancel A/2 after
halving", which needs gcd(A/2,J)=1. This fails a priori when 4 | A and J is even. Repair (one line):
J even ⇒ m even ⇒ L odd ⇒ j=2L−A≡2 (mod 4), contradicting 4 | j=CJ with C,J even. So the claim
stands. Integrality of c, the bound 0 ≤ c ≤ 2 (via 4(2κ−x)<κr^2+cx^2 ≤ 2(2κ+x−r)), J<U<e and the
C-fibre bounds (B<4C, V>3JZ/2, V ≥ 10, r<3C^2, e<8C^2, A<20C^2, J<40C) were checked step by step.

**D4 (PROVED).** −4<c ≤ 2; P−(x^4+cx^2)=2fT(x^2−1)+f^2T^2 ∈ (0,10^{-3}); c ≤ −1 excluded at
x<1.415; the three windows are verified exactly by `check.py`. λ integrality: D | e(Ab+j(A+j)),
gcd(e,D)=gcd(e,Z) | 2, and for odd f A,j even ⇒ e,Z not both even. Correct.

**D5 (PROVED).** Ratios A'/e, B'/e, λ/e, g0/e^2, p verified symbolically by the referee. The common
denominator 𝒟 bounds all exponents (f ≤ 22, δ ≤ 11, D0 ≤ 11, P^{2g} ≤ 10). Σv_M M = B/(e𝒟) is an
integer; S0<2C0 makes it nonzero and the second inequality (using e ≥ 10^4, P ≥ x^4+cx^2 increasing
for c ≥ 0, D0 ≥ 1+x_-) makes its absolute value <1. The method is sound and the LLL search is
immaterial to correctness, as stated.

**D6–D7 (COMPUTED).** D6 loop imposes only necessary conditions (checked against D1–D2); 233 ordered,
0 pass the cut. D7 independently re-verified (233 certificates, full coverage). Together the whole
offset-two m=v fibre of the second power at length five is excluded with no bound on q.

**D8 (COMPUTED).** Re-run matches (no contact reaches d ≥ H, so zero candidates). This is a replay of
the NB22 (r07/test1 C8–C9) exclusion through denominator 1000; the comparison is vacuous, as the
team itself says. The odd-q parity deduction is a correct two-line consequence of T3's hit-norm
formula, which is not yet referee-accepted (r10 T3); it is conditional on it.

**Remaining (DEAD_END).** Accurate and not overclaimed: offset one, m<v at offset two and general
nonunits stay open; R1.H2 at n=5 remains open; preperiod does not improve.

## 3. Verdicts

| Claim | Verdict | Note |
|---|---|---|
| C1-C2 | accept | Correct, mechanically checked; modest (no closure). |
| C3-C5 | accept | Main result: third power at length five closed (given NB26/NB28). |
| C6 | accept | Reproduced independently. |
| D1 | accept | New cut, correct. |
| C7/D2 | accept | Correct. |
| D3 | minor | Even-A, even-C cancellation needs gcd(A/2,J)=1; one-line repair given above. |
| D4-D5 | accept | Sound certificate scheme. |
| D6-D7 | accept | All 233 certificates independently verified; m=v offset-two fibre excluded. |
| D8 | trivial_or_known | Vacuous replay of NB22 data; parity lemma conditional on unrefereed T3 norm. |
| Remaining | accept | Honest DEAD_END. |

**Overall: accept.** New accepted results: the length-five third-power branch is impossible (C3–C5,
with C6 as an alternative to the NB28 Pell range), and the offset-two second-power fibre with m=v is
impossible (D2, D4–D7). These are informal/computer-certified, **not** Lean proofs. R1.H2 at n=5
remains open (offset one, offset two with m<v, nonunits).
