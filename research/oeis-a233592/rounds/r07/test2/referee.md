# Referee report — r07/test2 (Newton exclusion / reciprocal continuants)

Adversarial referee, different model family from the author. Overall verdict: **accept**.

The new nontrivial theorems that are fully in hand are C1 (denominator test iff Newton hit), C2 (no infinite affine-gap family at fixed length), and C4 (convergent-strip bound). C3 and C6 are true, including the stated exponents, but the size induction is not closed by the comparison written in the text; that is a minor gap, filled below. Nothing here closes `R1.H1`. C7 correctly kills the strip-and-cylinder attack. C8 is an honest conjecture. The index-3 gap is false, as computed.

## 1. Mechanical screen

Exact integer arithmetic. Logs: `referee/author_scan_20m.txt`, `referee/author_fields.txt`, `referee/ref_checks.py`.

| check | command | result |
|---|---|---|
| author scan | `python -B scan.py 20000000 4` | nongood **19889623**; i=3: 1 violation, min (0, 1476194), unit 22344, integral z 0; i=4: 0 violations, min **(31, 46)**, unit 2026, integral z 0. Matches C5 |
| nongood count, independent | loop to 20e6 | **19889623** |
| author fields | `python -B scan.py 100000 16 2 3 5 6 7 10 11 13` | nongood **795070**; no gap violation and no integral z at i=3..16; i=4 min **(203, 13)**. Matches C5 |
| strip witnesses | author `strip_witnesses()` and `ref_checks.py` | k=247 and k=7384: digits, R, d*, C_+, norm, \|l\| all match the report |
| k=1476194 | independent | (A_3,C_3,B_3,D_3,P_3) as stated; floor(10^4 C_3{x_3})=**8066**; \|N(U_4)\|=**2378258**; digits (1214,1229,1787,2357) |
| C1 identities | k<400 plus the three specials, 6 steps | 0 failures of d* formula, sign of N(U), A≥aC, P≤aC, γ<1/2 |
| divisibility iff hit | all nonsquares k<3000, i=1..5 (14730 steps) | 445 Newton hits, **0** disagreements |
| sum inequality | 2000 random nondecreasing words, both parities | 0 failures of (R-1)/R < sum 1/b_h |
| sqrt majorant | \|c_n\|≤(4B)^n for B=1,5,20; denominator 2^{2n-1}h^n on h≤11 | 0 failures (36784 coefficients) |
| independent min scan | nongood k≤10^6, i≤4 | i=3 min floor 1 at k=35179 (no violation yet); i=4 min 31 at k=46; integral z = 0 |

The floor identity `(isqrt(k P^2)+T)//F = floor(x_i)` is exact: the isqrt error is <1, and adding <1/F cannot cross an integer. The author's minimum-tracking shortcut is also exact.

## 2. Line-by-line

**C1 (accept).** Matrix update, det sign, x_i=(rD-B)/(A-rC), and x_i C+D=P/δ_i are correct. The odd formula d*=(2AP/F-D)/C has slope (A^2+kC^2)/(2AC); the even formula has slope 2kAC/(A^2+kC^2). Both corrections are positive and <1/C once A≥aC and P≤aC, which hold by induction from i=1 (second column is the previous first column times the digit). At that digit, V=(P/C)β_i or (rP/A)β_i and β_{i+1}=β_i^2.

Distinguished t=2dAC/P is exactly Lean's G/δ. Substituting it into the radicand equation is equivalent to the next slope being the Newton target, in both parities, because A_+C-AC_+=(-1)^{i+1}P. No q is used. So an H1 word is a Newton hit at i=L-1.

Denominator test: \|A_+-rC_+\|<1, and \|(R-r)C_+\|<δ P/(2AC)≤δ/(2C)<1, with the same strict sign (odd: both positive; even: both negative; even uses A^2+kC^2>2rAC). If the reduced denominator of R divides C_+, then A_+-RC_+ is a nonzero-only-if-nonzero integer in (-1,1), hence 0. Converse is immediate. One omitted line: the same-sign check is asserted, not written. It is two lines, as above. Not a hole.

**C2 (accept; new).** Not implied by NB9 (fixed prefix) or NB13 (f bounded, u<(L-2)^2). An affine family can have growing prefixes. Defect integrality z=P/C or jP/A is NB13, and the Newton-norm derivation here is correct (square of the reduced denominator divides 1 or squarefree u). The sum bound (R-1)/R < sum 1/b_h is only sketched ("positivity and strict growth"). It is true: with s_2=0, R_2=1 and R_{h+1}=R_h+R_{h-1}/b_h, one has (1-s_i)R_i < (1-s_{i-1})R_{i-1} whenever s_{i-1}<1, and if s≥1 the bound is trivial. For H1 words it is also NB13. Thus f is a positive integer bounded by i, so a fixed-f subsequence exists.

Polynomial floors on a residue class are correct (a rational polynomial has constant fractional part modulo a coefficient denominator; the Laurent tail has fixed sign). Even i: digit polynomials have degree ≥1, so A and P have the same degree and leading coefficient, A-P is lower degree, and K=u(f A/(A-P))^2 cannot have leading coefficient 1 (either the degree is not 2, or the leading coefficient is u times a rational square). Odd i: q+2=2A_+/(a-f) integral forces X-f to divide A_+ in Q[X] along the progression; K squarefree forces Z=C_+/(X-f) polynomial; T+Z√K=c W^m in Q[W,W^{-1}]; the ratio (t_0+id_0)/(t_0-id_0) is a root of unity in Q(i) of positive imaginary part, hence i, so t_0=d_0; integrality of 2t_0 a-t_0^2 forces t_0=1, e=-1. Then x_1-(a+1)=1/(ar+a^2+a-1)∈(0,1) and b_2>a^3, so f<(i-2)a/b_2→0. I checked the rationalization. This is a complete exclusion of infinite families. It does not bound a single word.

**C3 (minor).** The boxed bound is the right effective form of C2: B_*≤a always (take (h,p)=(a,g)), but B_* can be 1 (g=1), so a≤(100 B_*)^{E_L} is not vacuous. The one-point lift (a larger than the coefficient norm kills a nonzero integer polynomial) is the right idea, and the special case t_0=1, e=-1 again gives f<1.

The size induction is not proved as written. The text invokes 4H_*≤W^3. That gives
2W(4H_*)^{3D_*+6} ≤ 2 W^{1+9(3D_*+6)}. At j=1, D_*=5, the exponent is 190, while W_2=W^{180}. So the only comparison on the page does not close. The fix is immediate from W≥100B: 4H_*=24BW^2≤0.24 W^3, hence the numerator norm is ≤ 2(0.24)^{exp} W^{1+3 exp} with exp=3D_*+6 and D_*=5·3^{j-1}, so the exponent is 15·3^j+19 ≤ 60·3^j. Slack is large (j=1: 64 against 180). The tail bound 2(4H_*)^{D_*+2}/a < 1/Q_0 does close from 4H_*≤W^3 and a>W_{j+1}. Sample checks support the binomial majorant and the denominator 2^{2n-1}h^n. The stated E_L works; the writeup does not show it.

**C4 (accept).** h|p-rh|=C_+ δ_{i+1}/G^2 < aγ/G^2 is correct (C_+<P/δ). The convergent determinant gives |l|<1+aγ/G^2. A Newton hit has γ=P/U<a/(a+r)<1/2 in odd parity, and rPC/(AU)<1/2 in even parity (the writeup omits a<r, which is what makes 2raC^2<A(A+rC) strict). Thus |l|<1+a/(2G^2). Not in NB1–NB18. The emptiness of the strip is not claimed.

**C5 (accept).** Every reported integer was reproduced, including the unit counts 22344 and 2026 and the field count 795070. The trace test F|4A^2 is equivalent to Tr β ∈ Z, because A^2+kC^2=2A^2-(-1)^i F. The even integrality test A^2|kP^2 is equivalent to jP/A∈Z for squarefree u. The index-3 conjecture is false; the index-4 data are consistent with C8 and do not prove it.

**C6 (minor).** Given a Newton hit, C1 supplies the same integral defect as C2, with no tail. Even i dies by the leading-coefficient identity, lifted because a exceeds the coefficient norm. Odd i≥5: if X-f divides V, the unit argument of C2 gives t_0=1, e=-1 and f<1. Otherwise the only surviving Laurent shape is V=c W^n (W-t_0-b)^2 with s=√K(f)∈Q, n≥i-1, and ρ^n η^2=-1. The denominator arithmetic checks:

- den(ρ^n)=ν^n, ν odd, and ν=1 forces t_0=d_0, already impossible; otherwise ν≥5 because a primitive sum of two squares is not 3 or 7.
- J|H_0^2 χ ν, hence den(η)|2 F_0 χ ν, hence ν^n| (2 F_0 χ ν)^2.
- gcd(ν,2χ r_0)=1, so ν^{n-2}|f^2.
- n-2≥i-3 and f≤i-3, and 5^{i-3}>(i-3)^2.

I found no missing case in the multiplicity count (m_++m_-=2; equal irrational multiplicities, or a repeated root, put X-f back into V). The quantitative threshold is only minor-defective, for the same unwritten exponent comparison as C3. The pole exclusion itself is a proof. It does not exclude Newton hits with large B_*, and C7 shows why a strip argument cannot replace it.

**C7 (accept).** Both witnesses re-ran. For k=247, R is a convergent (l=0, norm 1) in the correct cylinder, d*∈(928,929), and C_+ mod h = 113309508 ≠ 0. For k=7384, norm 3721<85^2, |l|=17<1+85/2, d*∈(19752,19753), and h<C_+<2h so the reduced denominator does not divide C_+. The dead end is real: strip plus Engel cylinder is not the missing condition. C1's divisibility test is strictly stronger, and it is exactly the Newton hit.

**C8 (accept, as a conjecture).** Unproved. The i=3 extension is false. No board step follows. Correctly not claimed as a theorem.

## 3. What this does not do

R1.H1 remains open for odd n≥7 and even n≥8. C2–C3/C6 exclude only Newton hits whose radicand is unusually close to a rational affine gap (B_* small compared with a^{1/E_L}). For generic g, B_* can be as large as a and the bound does not fire. C7 shows the ordinary strip contains non-hits, so intersecting the strip with the Newton ray still needs an arithmetic condition, which C6 treats only at extreme height.
