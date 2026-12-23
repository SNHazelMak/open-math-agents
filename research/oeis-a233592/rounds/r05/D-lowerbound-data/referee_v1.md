# D-lowerbound-data — adversarial referee v1

**Overall: accept (new exact finite data).** No universal lower bound or Sykora proof is established. The independent rerun's full results are in `referee_v1\independent.txt`.

## Verdicts

**C1 — accept (COMPUTED).** Matching all ordered branch candidates, before applying any radicand test, confirms there was no hidden pass of (ii). All named C1 witnesses, their reported fields, and the defect histograms check. All rows fail the relevant numerical upper bound; NB13 is not being applied to a proxy as a theorem. The novelty is the larger enumeration and defect statistics, not NB6, NB13 or the previously known individual words.

**C2 — accept (COMPUTED, conditional comparison).** Let $w=\lfloor L/2\rfloor-1$. All rows meet $f\ge w$. A conflict with the strict NB13 bound follows numerically from $w\ge L-3$ for even $L$ or $uw^2\ge(L-2)^2$ for odd $L$ (both sides before squaring positive). The column “not forced” below counts failures of this comparison, not failures of the actual defect check. Thus 258,442 and 250,653 rows respectively pass the comparison at lengths 5 and 7. Neither the weak bound nor the data alone exclude all genuine words.

**C3 — minor (DEAD END confirmed).** The counterexamples and counts check for both variants, including lexicographic and least-$q$ witnesses in the boxes. Correct “four distinct inner digits” to **three**. Both are counterexamples on proxies; neither disproves a hypothetical bound restricted to genuine tails. The previously known word $(1,1,1,12)$ has matrix $(A,B;C,D)=(5,3;3,2)$, $\delta=1$, $t=12,q=18,k/a^2=11/4$, hence $a=2,z=1,f=1$. In fact $q=18$ is minimal even globally among these lengths: varying one inner digit $b$, each entry of the matrix is $ub+v$ with $u\ge v\ge0$, since the left subproduct has first column at least the second entrywise and the right subproduct is nonnegative. Each term of $(AD+BC)/\delta$ therefore has form $(u b+v)(w b+s)/(b d)$, $d>0$, $uw\ge vs$, nondecreasing for $b\ge1$ by subtraction. At all ones $|\det|=1$ and the two products strictly increase from length 4 onwards by the Fibonacci recurrence.

**C4 — accept (COMPUTED, maximal-order convention).** All four pair tables, multiplicities, distinct-$u$ counts, histograms, gap minima and named witnesses match; all four least-gap rows are unique. “Through 15” means maximum 15, not every index. Specify the **maximal order** rather than “the order containing” the unit: the order is not unique. For example at $q=968$, $485+198\sqrt6=(5+2\sqrt6)^3$ has index 3 in the maximal order, but index 1 in the order it generates, where the least positive nonzero coefficient of $\sqrt6$ is 198. “Not close” refers to the stated absolute gap only.

**C5 — no_proof (CONJECTURED, accurately labelled).** The empirical part is C2. The sample minima do not prove any general statement, nor does the length-5 minimum rule out stronger length-dependent bounds elsewhere. The extra test below found no contradiction.

**C6 — minor (COMPUTED).** The stated assertion run passes; the wording about $c$ is wrong, as detailed below. This script checks internal consistency, not independently the branch generation or all record semantics. My independent audit supplies the latter.

| L | rows | min f | multiplicity | min gap | not forced | distinct failures | inner failures |
|---:|---:|---:|---:|---:|---:|---:|---:|
|4|105468|1|4|1|0|44|12|
|5|258463|3|872|7|21|1322|589|
|6|313309|4|1|4|313309|0|0|
|7|250658|5|1|103|5|1|0|
|8|155623|12|1|12|155623|0|0|
|9|89486|30|14|636|0|0|0|
|10|68669|33|1|33|68669|0|0|
|11|42503|85|17|11209|0|0|0|
|12|21406|88|1|88|21406|0|0|

## Scope and first-pass checks

The object here is the ordered **proxy**, not a genuine expansion. NB6 supplies the branch test; NB13 supplies the two strict bounds on genuine least tails and the splitting divisor. NB8 and the dossier (§2(c)) already include the word `(1,1,1,12)` at `q=18`. Its use against the proposed distinct-count bound is a different assertion.

* `scan.py` discards `a_min <= b1` before writing the rows. Thus its assertions alone cannot prove that **no** ordered solution passes (ii). An independent enumeration must count the branch before this filter.
* C3's inner example `(1,2,6,90)` has **three**, not four, distinct inner digits; the fourth is `t`. This typo does not salvage that inequality.
* C6's “squarefree c” is incorrect: the squarefree part is `u`, not `c`. At `q=18`, `u=11` gives `c=6`; at `q=968`, `u=6` gives `c=396`, divisible by 4. `verify_data.py` checks that the quotient is a perfect square, not that `u` or `c` is squarefree. It checks the stored divisor divides `f` but does not reconstruct that divisor or the Pell index.
* The auxiliary `minimum_f_over_upper` in `data-L.json` is misnamed at odd length: it minimizes $f/(L-2)$ rather than $f\sqrt u/(L-2)$. This field is unused in the claims. The actual violation tests use the correct squared comparison.

## Independent audit method — PROVED identities, COMPUTED finite checks

I reran the original programs using isolated copies for all writing operations: `py -X utf8 -B scan.py L` separately for each L from 4 through 12, `py -X utf8 -B aggregate.py`, and `py -X utf8 -B verify_data.py`. All nine regenerated JSON files matched their originals by SHA-256 (`referee_v1\hashes.txt`); `summary.json` and all four CSVs matched too. The verifier passed all 1,305,585 records. Duplicate scratch outputs were removed.

`referee_v1\independent.py` uses only the Python standard library; run `py -X utf8 -B -u independent.py` in that directory.

1. Multiply the digit matrices $\left(\begin{smallmatrix}b&b\\1&0\end{smallmatrix}\right)$ starting with digit **1** (suppress the common first-row factor $a$), then $b_1,\ldots,b_{L-1}$. Write $A,B,C,D$ for the entries and $\delta=|AD-BC|>0$. For these positive ordered words and $L\ge4$, NB6 gives $\eta=(AD+BC-q\theta+\theta\alpha)/\delta$, $\theta=2BD/t$. Since $q(q+4)$ is strictly between $(q+1)^2$ and $(q+2)^2$ for $q>0$, comparing coefficients with $1+\alpha$ gives exactly
   $t=2BD/\delta,\quad q=(AD+BC)/\delta-1$.
   I require integral values and $b_{L-1}\le t<q$, and check Mapika's second equation directly. There is **no** filter on $a$. A strict ordered zip against the rows detects omissions, insertions and duplicates. Starting from $\alpha>q$ and applying $x_i=b_i(1+1/x_{i+1})$ backwards gives $b_i<x_i<b_i+1$ for every $i\ge1$ by ordering; this says nothing about the forced digit at index zero.
2. The first Mapika equation with scaled first row reads $j^2u C(Ct+2D)=a^2 A(At+2B)$. Trial division of $q$ and $q+4$ separately determines the squarefree $u>1$ independently. Checking the equation, $a,j>0$ and $\gcd(a,j)=1$ proves minimality: another $a'$ works iff $(a'j/a)^2u$ is integral, iff $a'j/a$ is integral since $u$ is squarefree, iff $a\mid a'$. I check both $a>b_1$ and $j^2u>a^2+2a$. These are not orbits. For example the $q=638$ row has $a=1177$, $j=5$, $u=102399$, even violating the genuine `terminal_field` size bound. “Every branch equation” means the formal ordered word equations only.
3. NB13's definitions after scaling give $(H,z)=(a,a\delta/D)$ or $(j,j\delta/B)$ in even or odd length respectively. I check the divisions, $2H\mid z(q+2)$, recompute $B_u(H)$ by trial division and Euler's criterion (only odd primes; a zero residue is included separately by the `!=1` test), then check both strict upper-bound failures and the proposed weak lower bound. All numbers trial-factored are range-checked against $10^{10}$, with a full prime list through $10^5$.
4. For the odd indices use the **maximal** quadratic order. A positive norm-one unit $v>1$ has integer trace $V\ge3$ and power traces $T_0=2,T_1=V,T_{h+1}=VT_h-T_{h-1}$, strictly increasing. Conversely if $T_h(V)=q+2$ for an integer $V\ge3$, the larger root of $x^2-Vx+1$ is an algebraic-integer unit whose $h$-th power equals the specified unit. Its quadratic field contains that irrational power, hence is exactly $\mathbb Q(\sqrt u)$. The least positive norm-one unit greater than one exists by discreteness of integer traces and generates these units (divide by consecutive powers). Thus the maximum such $h$ is the desired index. Enumerating $V$ up to $\lfloor\sqrt{10^{10}+2}\rfloor$ suffices for $h\ge2$ since $T_2=V^2-2$; the trace of each row is checked below the bound. This avoids the author's continued-fraction and root-extraction routines entirely. I compare every sorted pair and multiplicity with its CSV by strict zip.

## Extra adversarial test of C5 — COMPUTED, not a general proof

`py -X utf8 -B challenge.py 150` in `referee_v1` finds **no** $L=6$ proxy with $f=1$, $b_2\le150$, without imposing any box on $b_3,b_4,b_5$. Output: `challenge.txt`. The following reduction explains the coverage.

Write $(b_1,\ldots,b_5)=(m,x,y,v,e)$, $p=mxyv$, $W=y(x+1)+x$, $V=vW+y(x+1)$, $\gamma=mV$, $P=\gamma+x(v(y+1)+y)$ and $g=e\gamma+vmW$. Matrix multiplication gives $B=eP,D=e\gamma,C=g$, $A\gamma-Pg=p$. Thus $q=2Pg/p$, $t=2eP\gamma/p$, $k=a^2P(Pg+2p)/(g\gamma^2)$ by the two Mapika equations above. Even for proxies, $z=ap/\gamma$ is integral because $z^2=a^2A^2-kg^2$ is integral. Also $\gamma>p$ gives $a>z$.

If $a-z=1$, then
$$
\frac1z=\frac1x+\frac1y+\frac1v+\frac1{xv},
\qquad v=\frac{zy(x+1)}{(x-z)y-zx}.
$$
Thus $1\le z<x$, $y\ge x$, $zx<(x-z)y\le z(2x+1)$ by $v\ge y$. The script found 69,393 ordered triples $(x,y,v)$ and 6,834,363 heads including $1\le m\le x$; 4,826,275 passed the necessary integrality of $q-t=2PvmW/p$. In lowest terms set $n/d=zP/p$. The formula for $k$ requires
$$
0<R=kd^2-n^2=\frac{2znd}{g}\le\frac{2znd}{v(\gamma+mW)},\qquad R\equiv-n^2\pmod{d^2}.
$$
No head permits even one such integer $R$. This extends the check beyond the author's $L=6$ box, but supplies no proof for general $b_2$ or $L$.
