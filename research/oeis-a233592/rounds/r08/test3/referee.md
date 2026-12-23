# r08 test3 — adversarial referee

**Overall: accept** (best new result: P7; also P4). **H5 itself: no proof.** No open board step is closed. The useful distinction is between excluding a square multiple that fits the digit window and bounding the entire reduced numerator. P7 does the latter on one already-excluded family. The exact square-multiple test itself is not new.

## Mechanical screen

I ran `rho2enum.py` in an isolated output directory; all six main JSON files matched the originals byte for byte. I reran `verify_identities.py` and `factors.py` on both the main and supplied data. The former verifier globs overlapping files; the latter requires explicit filenames. Independently, run `python -B check.py --extend` in `referee/`. It imports no author code.

The independent enumeration builds the matrix in reverse order, folding at the end. Write $E=AD+BC$, $G_0=2BD$, $H=2AC$, $h=\gcd(E,G_0)$ and $(u,v)=(E,G_0)/h$. Then $h(ut+v)\mid Ht^2$ implies
$$
ut+v \mid \frac{H}{\gcd(H,h)}v^2,
$$
by cancelling the common content and using $\gcd(u,ut+v)=1$. I split the divisor factors into two groups, match products congruent to $v$ modulo $u$, and retest actual integrality/order. This includes every possible last digit, not just digits under the prefix cap. I compared the resulting sets with the JSON files and independently computed **every** complete quotient in the basis $1,\alpha_q$, checking floors by squared integer comparisons, trace, norm, P4, P6, and testing all $1\le a\le b_1$ directly. No violations of the three inequalities or hits of (ii).

| $L$ | prefix cap | unique nodes | $b_1\ge2$ | non-distinguished | min $n/b_1^2$ | min $\delta/b_1$ | D1 failures | A-small | F-small |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|2|300|0|0|0|–|–|0|0|0|
|3|150|11325|11175|0|5/4|5/2|1322|11175|104|
|4|40|2972|2762|2|9/4|3/2|336|1276|2|
|5|18|2237|1847|8|275/49|9/2|5|1847|0|
|6|11|1470|994|7|121/4|11/2|0|107|0|
|7|8|1009|550|7|19|19|0|533|0|

Minima and A/F-small counts restrict to $b_1\ge2$; D1 uses all nodes. The two additional files at $(3,40)$ and $(4,15)$ are strict subsets, with 820 and 347 rows. They duplicate one non-distinguished node, $(8,8,15,50;52)$. Thus **19,013 distinct nodes, 18,989 distinguished, 24 others**, not 20,180 distinct nodes. The latter is the number of raw rows across eight files. P2/P6 identities still hold on every row.

The independent extended screen found **80,200** nodes for $(L,\mathrm{cap})=(3,400)$, one distinguished node per prefix; **3,339** for $(6,14)$; and **8,957** for $(7,14)$. No violations of either size inequality; the respective filtered minima of $n/b_1^2$ stayed $5/4,121/4,19$. These larger boxes include the smaller ones.

## Proof audit (IDs as submitted)

* **P1 — trivial_or_known.** For positive digits, $0<b_i/x_{i+1}<1$ at each backward step, exactly Mapika's floor argument (`notes/mapika_terminal_words.md`). The report heading omits the trace restriction: the *tree*, not its entire $\rho=2$ section, consists of digit-consistent words. E.g. $(1,1;3)$ is consistent but $qW=15\ne4=2ACt^2$. The submitted claim correctly includes the restriction. Use $t<q$ when counting least onset.
* **P2 — trivial_or_known.** Put $y=x_L$, so $y+y'=t$, $yy'=-t^2/q$ and $z=(Cy+D)/(Ay+B)$. The trace numerator after multiplication by $q$ is indeed $qW-2ACt^2$; the denominator norm cannot vanish. Expanding $FG$ and using the determinant gives I1–I2. Since $z^2$ is rational on this section, comparing the coefficients of $y$ in $(Cy+D)^2=z^2(Ay+B)^2$ gives I3; the displayed longer polynomial identity also expands correctly. Finally $z^2=1+1/R$ gives $n=AF/\gcd(AF,CG)$. These are Mapika's tests and `rounds/r07/test3/report.md` C1–C3 (NB24), with $n=XU$.
* **P3 — trivial_or_known.** For a fixed positive $a$, $a^2z^2$ is integral iff $n\mid a^2$; $a<az<a+1$ iff $a<x_1$, equivalently $a\le b_1$. Such an integer is automatically nonsquare. Taking $\delta=\prod p^{\lceil v_p(n)/2\rceil}$ proves the existential test, including its strict endpoint. With $g=a^2d/n$, $d\mid g\le2a$; $d=2b_1$ forces $a=b_1$, $g=2a$, $\gcd(a^2,g)=1$, hence $a=1$. This exception is already good. See dossier §2(c), `rounds/r03/B-distinguished/report.md` C3 and `rounds/r07/test3/report.md` C3, which already gives the same test and even $a\le b_1-1$ in a late tail.
* **P4 — accept.** Dossier §2(a) gives $\tau_1=b(1-e/v)$ and $\nu_1=b^2(1/\nu_2+e/v)$. Setting $\tau_1=2\nu_1$ yields the stated $\nu_2$ and $R$, with $\nu_2>0$ since $x_1'<0$ implies $x_2'=b/(x_1'-b)<0$. Clearing $X^2-\rho_2\nu_2 X-\nu_2$ gives the polynomial and its discriminant as printed; $k=a^2(1+1/R)$ gives the stated radicand. In fact $\gcd(2v,b(v-e))\le2\gcd(v,b)$, so $v\le d\gcd(v,b)\le 2b\gcd(v,b)$ suffices. At $e=0$ the root is $\alpha_{2b}$, and for an admissible start this means $g\mid2a^2$; conversely that divisibility gives $2R=b$ and $e=0$. This is a valid small denominator bound, not a uniform exclusion.
* **P5 — trivial_or_known.** Write $Q=q/h$, $T=(q+4)/h$. Then $kQ\psi_d^2=a^2\psi_n^2 T$; the two coprime pairs immediately give $Q\mid a^2\psi_n^2$ and $(\psi_d/\gcd(\psi_d,a))^2\mid T$. The lower bound follows from $a\le b_1$, and $\sqrt{k}=a\psi\sqrt{q(q+4)}/q$ gives $j=ac\psi/q$. This is the reduced square-ratio obstruction of the dossier applied to I3, not a converse or a bound on cancellation.
* **P6 — trivial_or_known.** Substituting $t=2BD/P_m$ gives $q=2\min(AD,BC)/P_m$ since $AD+BC+P_m=2\max(AD,BC)$. The sign of $AD-BC$ selects the two displayed cases. Moreover $Ct/F=(D/B)\,BC/(AD+P_m)$, which equals $D/B$ for odd $m$ and $(D/B)q/(q+4)$ for even $m$. Squaring I3 proves the formulas. The divisibilities test integrality **with** $1\le a\le b_1$ understood. For odd $m$, $m=1$ would give $q=t$, so $D/B>1$ and $a<aD/B<az<a+1$. These forms are equivalent to `rounds/r03/B-distinguished/report.md` C1,C4 and earlier unit-branch work (NB6–8).
* **P7 — accept.** Mapika already excludes integral starts here, but the strict size bound on the reduced numerator is stronger. The coprimalities in the report hold and the proper-divisor argument is sound. In fact one can evaluate the gcd exactly:
  $$\frac n{b^2}=\frac{K+2}{\gcd(b^2(K+2),K)}=\frac{K+2}{\gcd(2b^2,K)}.$$
  **Referee sharpening:** unless $K\mid2b^2$, this ratio is strictly greater than $2$. Otherwise $K>b^2$ forces $K=2b^2$, whence $b+1\mid 2b^2+1$ implies $b+1\mid3$. Thus $b=c=2$, giving $5/4$. This proves the proposed sharp constant and unique equality **only on the distinguished three-digit family**. Computations cannot justify completeness of that family at all scales.

## Computations, conjecture and failed routes

* **C1 — minor.** Counts, zero hits and displayed minima reproduce with the stated filter above. Without it the $L=6$ numerator minimum is $18$ at $(1,1,1,5,5,28;32)$, $R=18/31$, not $121/4$; the unrestricted $\delta/b_1$ minima at lengths 6 and 7 are 5 and 13. The claim of growth (report C4) is not monotonic even in the filtered table, and the caps differ.
* **C2 — minor** (includes report C3). The length-three uniqueness within cap is correct. Replace the raw-row totals by the distinct counts above. The minimum on the 24 exceptions is indeed $91/32$ at $(8,8,15,50;52)$.
* **H5 — no_proof.** The digit window implies $b^2/(2b+1)<R<(b+1)^2/(2b+3)$ by $R=x_1^2/(2x_1+1)$. Thus $d\le2b-1$ gives $n<b^2$, while $d\ge2b+1$ gives $n>b^2$; $d=2b$ needs separate treatment. Each proposed inequality suffices, but neither has been proved uniformly. NB6–8 handles length two and NB12 handles first digit one.
* **D1 — minor** (includes report D2). The large-prime counterexample has $n=32$, largest prime 2, and $2R=64/31>2$. The prime counts reproduce. The factor counterexamples are real but the reported F-small counts 23 and 1, and A-small $136/288$, come from the **smaller** caps 40 and 15, not C1's full boxes. Use 104 and 2, and $1276/2762$, for the latter.
* **D2 — trivial_or_known** (report D3). The target gcd inequality is equivalent to H5. The two same-column divisibilities follow from $AD-BC=\pm P_m$, $AG-CF=\pm2P_m$ and $DF-BG=t(AD-BC)$. The withdrawn smoothness claim really fails: $A_3=3$, $C_2=3$, $P_2=1$ at $(1,1,1,12;18)$. “Uncontrolled” should mean no sufficient uniform bound was obtained, not that no constraints are known: NB24 already factors the crossed terms and gives partial support constraints.
