# D-oddq — referee v1

**Overall verdict: accept** for new finite statistics (C3, C5), not a proof of either open step. C2 needs a restricted range of multiples. C4's first inequality admits a short proof, but its induction is missing.

I checked `notes/math.md`, NB1–NB8, the hypotheses of R1 `square_ratio`, the exact H2 predicate in `upstream/oeis-a233592.R2.H2.R1.lean`, and the submitted `exclusion` proof. My reruns and independent checks use the subdirectory `D-oddq\referee_v1`.

## PROVED — C1 and D1 (both trivial_or_known)

The displayed $q\sqrt{k}<mD<m(q+2)$ and flooring statements are correct. In the proof using `exclusion` take $k=j^2u\ge2$ nonsquare, $q\ge1$, $c>0$, $m=\lfloor\sqrt{k}\rfloor$, $c^2k=j^2q(q+4)$ and $jq<cm$, with even $q$ as stated. The first-hit cases match `predecessor`, `second_digit`, `later_bound`; the bound $0<y_n<1$ needs **$n\ge1$**, and the later estimate uses $y_{n-1}<1$ and $2b_{n-1}\ge q$. The even case is already submitted; NB1 also handles odd near gaps for a late tail. The floor of an arbitrary real above $q/2$ can indeed be $(q-1)/2$ for odd $q$, but this is **not** a genuine bottleneck on the candidate set.

**Referee lemma (also resolves I1 of C4).** Write $z=\sqrt{k}$, $s=jq/c$. Then $z=s\sqrt{1+4/q}>s>0$, $s/(z-s)=\alpha/2$ and $z/(z-s)=1+\alpha/2$. Therefore

$$
x_1-\alpha/2=\frac{(m-s)(1+\alpha/2)}{z-m}.
$$

Here $0<z-m<1$, $c\le q+1$ since $c^2\le q(q+4)<(q+2)^2$, and $\alpha>q$. If $w\ne2j$, then $|m-s|=|2j-w|/c\ge1/c$, so the absolute difference above exceeds $1/2$. Thus $w<2j$ gives $x_1>(q+1)/2$, hence $2b_1\ge q$ **for either parity**, whereas $w>2j$ gives $x_1<(\alpha-1)/2<q/2$, hence $2b_1<q$. The remainder of `exclusion` does not require parity: $q<2\alpha y_1$ follows directly from $qz<m(2\alpha-q)$, and $2y_1<1$ from $m<z$. This is a repair to the report's route, not credit for a new proof in the submission. No conclusion about all odd tails follows.

## Audit of supplied code

The positive-root floor via integer square root is exact: replacing the radical by its floor cannot cross a multiple of the positive integer $2A$. Substitution $x=b+b/x_{\rm next}$ gives the stated update, with positive first coefficient since $b$ lies strictly between the two roots; the last coefficient is positive since $b\ge1$. Gcd reduction preserves the root. Thus a repeated triple really certifies recurrence. The sieve counts prime exponents across both factors, including their shared 2-adic part. The even filters match **all** H2 hypotheses, not merely the displayed inequalities on $w$. For odd regular rows, $M=jq/c$ is integral and $kq=M^2(q+4)$; an actual $q$-tail supplies `square_ratio`'s digit and period-one witnesses, forcing even $q$.

`verify_scans.py` reuses the scanner's sieve and decomposition, checks only the first two digits against the radicand and tests later *reported* digit bounds, not their recurrence or equality of states. Thus it is not independently certifying full orbits as the report suggests. `analyze_scans.py` computes threshold indices, not the claimed maximum delays. These require independent checks.

## COMPUTED — independent validation

I ran the following from `D-oddq\referee_v1` (PowerShell):

```powershell
foreach ($m in @('odd','even')) {
  py -B -X utf8 ..\candidate_scan.py --mode $m --max-q 200000 --output "$m-200000.csv" --summary "$m-200000.json"
  py -B -X utf8 ..\analyze_scans.py "$m-200000.csv" "$m-200000-analysis.json"
}
py -B -X utf8 audit.py
```

Both CSVs matched the supplied files byte for byte. Both primary summaries matched apart from elapsed time. The odd secondary analysis matched; the supplied even secondary analysis omits `regular: "False"` on all 117 stored extremum rows; removing just these fields from the rerun gives equal JSON. This does not change any numerical result. Running `py -B -X utf8 verify_scans.py` from `D-oddq` also completed successfully on both original CSVs.

`audit.py` reads the original CSVs in lockstep with an independent enumeration: sieve the largest $r$ with $r^2\mid v$ for every $v\le200004$ by ascending $r$, writing $S[v]=r$. For $h=\gcd(q,4)$ the numbers $q/h,(q+4)/h$ are coprime, so $c=h S[q/h] S[(q+4)/h]$. For the orbit write $x=(A\sqrt k+B)/(C\sqrt k+D)$, initially $(1,0,0,1)$. With $E=A-bC,F=B-bD$ test both $0<E\sqrt k+F<C\sqrt k+D$ by sign and squaring, then replace the tuple by $(bC,bD,E,F)$. This preserves positive denominators and proves every recorded digit is the floor. For cycles compare both coefficients in $(x-b)x=b$ (valid since $\sqrt k$ irrational), confirming the first fixed state at index 2. I also checked every rational field and both `escape_index` and `cycle_index` conventions.

| Quantity | Odd | Even H2 |
|---|---:|---:|
| Represented $q$ | 18,946 | 22,045 |
| Rows | 667,358 | 601,601 |
| Escapes | 666,926 | 599,826 |
| Lower fixed tails, $r=2b_1<q$ | 432 | 1,775 |
| Minimum cyclic $w/j$ | 5 | 6 |
| Maximum cyclic $r/q$ | 5776/15125 | 18816/70225 |
| Maximum escape index (multiplicity) | 17 (2) | 19 (3) |
| Maximum for $w\le3j$ (multiplicity) | 8 (34) | 10 (2) |
| Maximum delay since first bounded $2b_i\ge q$ (multiplicity) | 7 (11) | 7 (8) |

**C2 — minor.** The self-reported enumeration, both extremizers $(q,j)=(55447,1),(104325,1)$, their digits and $x_1$ expressions all check. There are 30,318 regular rows, all escaping. The nonregular split is 483,849 below $2j$ and 153,191 above, with the reported strict inequalities on $2b_1$; 527,901 have $w\le3j$ and 109,139 have $w>3j$. The parenthetical on multiples maximizing $r/q$ needs a correction: the maximizers are **exactly** $q=15125,\ j=17t$ for $1\le t\le76$, not all multiples with $j<c$. At $t=77$, $j=1309<6765$, $k=8567405$, $m=2927$ and the first two digits are $2927,225456$, so the orbit escapes immediately. The scale works only while the floor scales too: $t(\sqrt{1445}-38)<1$ iff $t<\sqrt{1445}+38$.

**C3 — accept.** All three maxima are as stated, $(q,j)=(69628,4),(69628,8),(110446,2)$, including all reported $x_1$ coefficients and first-digit ratios. All 601,601 rows meet $2b_1<q$. No candidate satisfying the simple even far-gap inequalities was removed by the additional H2 filters in this range. The weaker supplied verifier is not needed for these findings.

**C5 — accept (finite statistics only).** The table confirms every finite claim. The general nonintegral implication is already NB5 (round 1 A-escape C10), **not NB2**; the target-tail version is NB3 (C8). For the odd integral rows the bounded-orbit conclusion here is computational. For general integral candidates without the odd restriction it would be false: $q=4,c=4,u=2,j=1,k=2$ has $w=2j$ and a $4$-tail by `explicit_two` with $m=1,g=1,b_1=2$. No uniform depth estimate is established.

## C4 — no_proof for the proposed induction

**PROVED scope checks.** I1 is established by the referee lemma above. At a first hit $x_{n+1}=\alpha$, `predecessor` applies by positive nonsquare $k$, minimality and $q<\alpha<q+1$. Then $b_n=\alpha y_n<q$. I2 follows for $n\ge2$ from $y_n>1/2$. Without this restriction or the hard-branch hypotheses I2 is false at $n=1$ (the $k=2$ example gives $2b_1=q$). In the hard branch $n=1$ cannot occur: the recurrence gives $x_1=b_1(1+1/\alpha)$ and `predecessor` gives $y_1=b_1/\alpha$, hence $x_1-y_1=b_1$. Rationalization gives $x_1-y_1=2m^2/(k-m^2)$. The hit then has $q=2b_1$ by `explicit_two` with positive gap $\le2m$, contrary to I1.

For $n\ge3$, $b_n y_{n-1}=(d_n+\alpha-q)b_{n-1}$ yields I3 exactly from $1/2<y_{n-1}<1$ and $0<\alpha-q<1$. For $n=2$ the inequality in the report instead follows from $0<y_1<1/2$. These are necessary conditions only; in particular the lower bound in I3 is in the dossier §2(b). The $n\ge3$ upper bound is weaker than the exact conjugate relation.

**COMPUTED / DEAD END.** The maximum delays are correct, but I1–I3 alone allow spurious bounded prefixes. `audit.py` tests each bounded prefix with $w>2j$ and I2, checking the special $n=2$ version by sign/squaring and I3 when $n\ge3$. No $n=2$ passes; **one odd and nine even rows** pass at some $n\ge3$. For instance $q=2112,c=368,u=33,j=5,k=825,w=266$ has digits $28,38,51,97,208,1929,2111,3819$. At $n=6$ the prefix stays below $q$ and $d_n=1$ gives $1929<2111<4\cdot1929$, yet the next digit escapes. Thus crossing the threshold before escape is possible even with these bounds; neither a contradiction at crossing nor a proof of eventual escape follows from this test. This does not refute the target conjecture.
