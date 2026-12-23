# B-chain — adversarial review, round 1

**Overall verdict: accept** for C4, C6 and the bounded evidence of C8, not for the open conjecture. The reruns and independent enumerations agree on C8. The main corrections are the C5 counts and both errors in C10. As a separate referee result below, the reported equations suffice to eliminate every length-four unit branch, including the second branch.

Scope: `notes/math.md`, `notes/notebook.md` (NB1–NB5), Mapika's `mapika_terminal_words.md`, upstream R1, and `B-chain/report.md`. I use the report's notation and count the digits from $b_1$ through $b_L$. Only lengths $L\ge2$ are relevant to the proposed obstruction. R1 `four_to_two` already covers $L\le3$. No result below establishes the main conjecture.

## Proof audit: C1–C4

* **C1 — trivial_or_known.** Correct. With $A=a\,al,B=a\,be,C=ga,D=de$, these are Mapika's two equations and converse, also R1 `terminal_eqs` in the forward direction. The assumptions for `digit_pos`, `digit_mono`, `periodic_fixed`, `fixed_quad` hold: $k\ge2$ nonsquare and period one from $L+1$. The two transformed denominators are nonzero by irrationality. The norm condition in the original question is equivalent to zero trace of $1+1/x_1$ by multiplying by $N(x_1)\ne0$. The formula for $j$ follows by the displayed $K\Lambda$ identity and the elementary squarefree denominator argument. The inverse floor inequalities hold also at repeated digits. For $L=1$, $de=0$ and C1 correctly gives $q=2b$.
* **C2 — minor.** Require $L\ge2$. Then $be,de,b>0$, and multiplication by $2be\,de/b^2$ is reversible. Expansion of the norm gives the claimed expression; the signs, trace, and trace-integrality test under (i) are correct. As written the setup includes $L=1$, when $\theta=0$, $\eta=1$ for *every* $q$. For $b=1,q=3$ the norm test passes but (i) fails. Even at $q=2$ strict positivity of $\eta-1$ fails.
* **C3 — minor.** With the same length restriction the unit-branch parametrization and both parities check out. The self-summary's assertion about *all* units for $q=1$ is false: $\omega=(1+\sqrt5)/2$ has norm $-1$. Section 4(b) correctly qualifies it. It suffices for every $q\ge1$ to consider norm $+1$: for $\epsilon=(x+yS)/2>1$ in the order of norm one, $y\ge1$ is integral, $x>0$ and $x^2=Dy^2+4$. Thus $\epsilon\ge1+\omega$; divide by the largest power of $1+\omega$ not exceeding it to obtain a norm-one unit in $[1,1+\omega)$, necessarily $1$. The $q=1$ exception cannot be a tail with $1\le b<q$. Identifying $n=1$ with the distinguished *equation* is correct; R1.H1 itself also has length, integrality and nonsquarefree hypotheses.
* **C4 — accept** on the intended domain $L\ge2$, with $a$ a positive integer. Besides checking the product identity, put $M=A_n+qB_n$, $\epsilon=(-1)^L$. Then $2al\,de=p(M+\epsilon)$ and $2be\,ga=p(M-\epsilon)$. Taking the positive square root of the last general expression gives $(be/de)(S/q)(M+\epsilon)/(M-\epsilon+2B_n)$, as claimed. Substitution for $n=1,2$ gives the four rows; multiplying by $a/\sqrt u$ gives exactly the four divisibility tests, and clearing denominators gives the four integer identities. The formulas with $de$ in a denominator are not valid for $L=1$.

## Proof audit: C5–C7

* **C5 — minor.** The two necessary divisibilities are correct. The odd identity uses $be\,ga=al\,de+p$, hence $k p^2=be^2(k\,ga^2-a^2al^2)$, where squarefreeness of $u$ permits cancellation as stated. The even identity is precisely R1 `bottom_dvd` with $(A,B,C,D,g)=(a\,al,a\,be,ga,de,a p)$: here $A\ne0$, $AD=BC+g$, $gt=2BD$, and the radicand relation is C1. Cancelling the final prefix digit and then $b_1$ gives the claimed result for even $L\ge4$; the odd case requires $L\ge3$. For $L=2$, $g_1$ need not be integral and there is no distinguished ending ($b=q$). The coprime-part tests work, with the corresponding parity understood. The implicit infinite families can be made explicit: fix $L\ge3$, take $b_1=\cdots=b_{L-2}=1$ and vary $r=b_{L-1}\ge1$. Write $(A,C)$ and $(A',C')$ for the first columns at $L-1,L-2$. Then $b=2rAC$, and $q-b=2A'C$ for odd $L$, $2AC'$ for even $L$. Both are positive and the inner product of digits is one; thus the exclusion applies for all $r$. The claimed **210** exceptions to the coprime-part test are incorrect; see numerical audit.
* **C6 — accept.** To avoid confusing the prefix $B1$ with the unit coefficient $B_n$, write $U=sm+m+s$, $V=r(m+1)+m$. Direct expansion gives $al(m+1)-UV=m$. Combining $2UV=mq(q+3)$ and this identity gives the companion equation; the formula for $b_4$ then makes the characterization reversible. The rational $Z$ has integral square by C4 and is thus integral. As $\gcd(m,m+1)=\gcd(U,m+1)=1$, the companion implies $m+1\mid(q+1)(q+2)$, and every prime dividing $\gcd(m+1,q+1)$ misses $U(q+2)$, proving the claimed divisibility with multiplicities. For odd $\ell\mid\gcd(q+4,U)$, reducing the branch equation gives $4m=0\bmod\ell$, then $s=0\bmod\ell$. The last bound on prime powers is valid; indeed cancel $r^2$ from the whole C4 identity *first*, obtaining the stronger $q(q+4)\mid4a^2U^2$. Neither argument proves impossibility.
* **C7 — trivial_or_known.** Immediate from the squarefree decomposition of `terminal_field` and $a\le b_1$. The numerical count is correct.

## C9–C10 and a correction to the size argument

* **C9 — no_proof.** The conjecture is labeled as such. The integrality equivalence is correct: if $Y=\theta/p$ and the trace are integers, the rational $X=\eta-Y\omega$ satisfies $X^2+qYX-qY^2-1=0$, so $X\in\mathbb Z$. Conversely order membership implies both conditions. The example $(8,3,1,21;36)$ really gives $E/p=493/3$, $Y=40/9$, trace $506/3$, but it violates the ordering of the *prefix*, not $b_{L-1}\le b_L<q$ (indeed $1\le21<36$). It only refutes the unrestricted statement. For the power formulation require $L\ge2$.
* **C10 — wrong.** The same example directly contradicts the stated local analysis: at $\ell=3$, $v_3(q)=2$, $3\mid b_4$, and the valuations of the denominators of $Y$ and $E/p$ are respectively 2 and 1. The example does not rule out arguments combining local and prefix constraints. More importantly, the asserted failure of size bounds at $L=4$ overlooks $q-b_4\ge1$.

**Referee correction (PROVED): no unit branch $n\ge3$ can occur at $L=4$, even before (ii).** Use $U,V$ as above, $t=b_4$, and $M_n=A_n+qB_n$. By C3,

$$
 M_n-1=2UV/m,\qquad
 t=\frac{M_n-1}{B_n}\frac{r(m+1)}{V}.
$$

The coefficient recurrence gives $M_n\ge M_3=1+q(q+2)(q+3)$, since $q\ge1$ and $A_n,B_n$ increase for $n\ge1$. Also

$$
(q+1)(A_n-1)-qB_n=A_{n-1}-(q+1)\ge0
$$

for $n\ge3$ since $A_2=q+1$. Thus $(M_n-1)/B_n\ge q(q+2)/(q+1)$. Now $s\le m\le r\le t<q$ gives $U\le m(m+2)$ and $V\le q(m+1)-1$, so

$$
 q(q+2)(q+3)\le2UV/m<2(m+2)q(m+1).
$$

This forces $q<2m$, since $(2m+2)(2m+3)>2(m+2)(m+1)$. But $r\ge m$ yields

$$
 1\le q-t\le \frac{q((q+1)m-r(m+1))}{(q+1)V}
 \le\frac{q(q-m)}{(q+1)(m+2)}<1.
$$

This is a contradiction. Therefore C9, if proved for $L=4$, would reduce that case to C6 and the known distinguished exclusion, without any further conjecture about the exponent. This does not prove C9. The exhibited length-five exponent-three example and the failure of the coprimality test to suffice are genuine.

## Additional referee result (PROVED): C6's second branch is exhausted

In fact C6's two examples are the only ordered $L=4$, $n=2$ words satisfying (i). Here is a separate derivation, not a claim of the original report. Use $U=(s+1)m+s$, $V=r(m+1)+m$ as above. Put $h=q-t\ge1$, $z=h+1$, $H=h(h+3)$. C6 gives

$$
 t(q+2)=2U(V-m)/m=q(q+3)-2U,
 \quad 2U=q+h(q+2),
 \quad z(q+2)=2(s+1)(m+1).
$$

It follows that $zt=2U-H$. Substitution into $t=2rU(m+1)/(m(q+2))$ gives

$$
 rz^2=(s+1)m(2U-H)/U=2(s+1)m-H+d,\qquad d=sH/U.
$$

In particular $d$ is a **positive integer**. Since $H=d+d(s+1)m/s$ and $\gcd(s,s+1)=1$, $l=dm/s$ is also integral, $l\ge d$, and $H=d+l(s+1)$. The previous equation reads $rz^2=(2s-d)(s+1)m/s$. As $r\ge m$,

$$
 z^2\le 2s+2-d-d/s<2s+1,\quad\text{so}\quad z^2\le2s.
$$

Thus $h\le s$ by $(h+1)^2\ge2h$, and $H=z^2+h-1<3s$. Consequently $l<3$. If $l=2$ and $d=1$, $H=1+2(s+1)$ is odd, impossible since $h(h+3)$ is even. The only pairs $(d,l)$ are $(1,1),(2,2)$, so $m=s$ and

$$
 s=H/d-2,\qquad q+2=2(s+1)^2/z,\qquad r=(2s-d)(s+1)/z^2.
$$

Since $H\equiv-2\bmod z$, when $d=1$ we have $s+1\equiv-3\bmod z$ and $z\mid18$. When $d=2$ we have $2(s+1)\equiv-4\bmod z$ and $z\mid4(s+1)^2$, so $z\mid16$. The complete list for $z>1$ is shown below (checkable by substitution, also `py -X utf8 second.py` in `referee_v1`).

| $d$ | $h$ | $s$ | $r$ |
|---:|---:|---:|---:|
| 1 | 1 | 2 | 9/4 |
| 1 | 2 | 8 | 15 |
| 1 | 5 | 38 | 325/4 |
| 1 | 8 | 86 | 551/3 |
| 1 | 17 | 338 | 2825/4 |
| 2 | 1 | 0 | -1/2 |
| 2 | 3 | 7 | 6 |
| 2 | 7 | 33 | 34 |
| 2 | 15 | 133 | 2211/16 |

Only $(s,r)=(8,15),(33,34)$ have $r\ge s\ge1$ integral. They give $(t,q)=(50,52),(280,287)$ respectively, both satisfying the C6 equations. The squarefree parts $182=2\cdot7\cdot13$ and $83517=7\cdot41\cdot3\cdot97$ exclude both by C7. Combined with R1 `regular_four_impossible` (positive monotone word $(a,s,m,r)$ and C1 supply its hypotheses), and the preceding size argument, this eliminates **every unit branch at length four**. Only the nonunit possibility remains at this length; no part of this deduction assumes C9.

## Numerical audit (COMPUTED)

**C8 — accept** as bounded computations, not as a proof of (A). Independent commands from `B-chain\referee_v1`: `py -X utf8 audit.py full`, `py -X utf8 audit.py branch`, `py -X utf8 audit.py small`. The script does not import the supplied programs. It starts from $2xx'+x+x'=0$ and propagates the coefficients of $Hxx'+E(x+x')+G$ under $x=t(1+1/y)$, giving $(Ht^2+2Et+G,Ht^2+Et,Ht^2)$. After the prefix, $q(Eb+G)=Hb^2$. Normalize by the common gcd; then $W=Eb+G\mid HG^2$ since $E^2Hb^2\equiv HG^2\bmod W$. `full` splits prime powers into two groups and for each left divisor $d$ solves $dz\equiv G\bmod E$ for right divisors $z$, then checks the original equation and digit constraints. For `branch` a separate trace recurrence for $M_n,B_n$ with characteristic polynomial $x^2-(q+2)x+1$ gives all lookup keys ($M_n>q^n$ for $n\ge1$). Both searches recover $x_1$ directly as a quotient of linear expressions in $\omega$, check the norm equation, and test (ii) with the numerator of its rational part, looping over all $1\le a\le b_1$. All arithmetic in this script is exact.

Counts in columns are by exponent $(1,2,3)$. Bounds apply to every digit except the last. There were no (ii) hits and no other exponents or nonunits in any unrestricted box.

| Unrestricted $(L,B)$ | Counts | Unit only, $1\le n\le8$, $(L,B)$ | Counts |
|---|---:|---|---:|
| 3,30 | 465,0,0 | 4,150 | 52786,2,0 |
| 3,60 | 1830,0,0 | 5,50 | 44423,24,1 |
| 4,40 | 2970,2,0 | 6,22 | 15755,24,1 |
| 5,14 | 1060,7,0 | 7,13 | 6651,17,2 |
| 6,8 | 495,3,0 | 8,9 | 3160,23,2 |
| 7,6 | 348,4,2 | | |

**C5 correction.** For $L=5,B=20$ there are 2998 distinguished words. Set $A=al_4$, $P=b_1b_2b_3$, $C$ the largest divisor of $A$ coprime to $P$, and $R=A/\gcd(A,P)$. The number surviving the *stated* test $2C^2<(b_1+1)^2$ is **454**, while **188** survive the stronger exact divisibility and size test $2R^2<(b_1+1)^2$. `dist_test.py` instead tests $R\le b_1$, giving **210**. For example $(1,1,2,2,80;110)$ has $A=8,C=1,R=4$; $(12,15,15,15,112200;119238)$ has $A=3300,C=R=11$ and $2\cdot11^2>13^2$. The minimum $a_0/b_1$ from the reduced numerator of $X$ is exactly $9/2$. This validates the minimum despite the floating-point sort in `l5dist.py`. C7 excludes 391 of 395 as reported; the two C6 examples have $u=182,83517$.

**Supplied scripts.** From `B-chain`, with `PYTHONDONTWRITEBYTECODE=1`, run `py -X utf8` followed by each of `verify_sym.py`, `verify_branches.py`, `clean.py 3 30 chk`, `clean.py 3 60 chk`, `other.py 4 40`, `units.py L B` for the last three unrestricted boxes, `branchsearch.py L B 8` for all five branch boxes and $(4,40)$, `branch.py 5 12`, `l5dist.py 20`, `dist_test.py 5 20`, `ubound.py 4 16`, `Atest.py 8`, `lam.py`, `etatest.py`, `ytest.py 4 12`, `bchain_enum.py 3 30`. The symbolic checks pass and the branch checker reports 4366. Coverage caveat: `verify_sym.py` does not prove every identity, `verify_branches.py` does not test C5 or all of C6, and `units.py` and `other.py` do not invoke `chain_check` on every solution. The independent checks above cover that gap. The exploratory `etatest.py` uses floats; I rely on none of its approximations.
