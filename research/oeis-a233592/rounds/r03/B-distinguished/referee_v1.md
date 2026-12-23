# Adversarial review: B-distinguished, round 3

**Overall: accept** for C6's theorem, C7 and C8's explicit estimates. This is not a proof of H1. There is a counterexample to a secondary observation in C6, and the D3 claimed lack of a bound is false. Below I give a stronger uniform reduction using NB6.

## Proof audit (PROVED)

I use the report's notation ($a'=\mathrm{al}'$, $\gamma=\mathrm{gam}$), with inner digits $b_1,\ldots,b_L$, $t=b_L$ and least tail index $L+1$. The H1 matrix has the actual first digit $m$; the auxiliary recurrence sets $b_0=1$ only after extracting the first-row factor $m$. I checked `upstream\oeis-a233592.R1.lean` (`def H1`), the dossier, NB1–NB8, Mapika's test and round 1 B-chain and its referee.

* **C1 — trivial_or_known.** The determinant sign, max/min identities, two formulas for $q+4$ and both positive square roots are correct; these are round 1 C3(a), C4 after substitution. Distinguish the backward value from an arbitrary $k$: the two equations for $t,q$ alone cannot determine an independently chosen $k$. For H1 the radicand equation supplies precisely this link. Indeed $q(Et+G)=Ht^2$ follows on multiplying $q(E+\delta)=Ht$ by $t$; Mapika's test then applies because the digits including $m$ are positive ordered, $t<q$, the determinant is nonzero and $k=m^2+d$ lies strictly between consecutive squares. Equivalently the square of the backward value is $A_H(A_Ht+2B_H)/(C_H(C_Ht+2D_H))$ by round 1 C1(c). For a word before (ii), use $k$ for this rational value only. In the determinant formula with general index $j$, require $j\ge2$.
* **C2 — trivial_or_known for the divisibilities.** Under (ii), $k$ is integral and nonsquare, $u$ squarefree, $j$ integral; the two coefficient identities are correct. The norm of $U_L$ is $\lambda^2$ or $-k p^2/(a')^2$, respectively, so the integrality deductions work. This is a short alternative proof of NB6 (round 1 C5); the displayed unit factorizations follow immediately from C1 and the determinant. The “fundamental unit” is in the order $\mathbb Z[\omega]$ (here $q\ge2$), not necessarily in the maximal order. The script checks coefficient identities before imposing (ii), not the existence of integral scalars for every word.
* **C3 — trivial_or_known.** Round 1 C1(c,d) applies since (i), order and $t<q$ are assumed. The rationality of $j$ itself, not merely $j^2$, is required; it is provided by C1(c) of round 1, $j=m A t c/(q(gt+2D_H))$. Thus $u j^2\in\mathbb Z$ implies $j\in\mathbb Z$ by squarefreeness, and the minimal denominator test is exactly the round 1 test on the numerator of $X$. The remark follows from $x_1=1/(\sqrt\rho-1)$.
* **C4 — trivial_or_known.** Round 1 C4 gives $(a'/\gamma)^2(q+4)/q$ for even length and $(a'/\gamma)^2 q/(q+4)$ for odd length. C1(b) and the determinant yield both pairs of expressions here.
* **C5 — trivial_or_known** (present in report but omitted from summary). All six gcd equalities are reductions modulo the indicated factor. The bounds on squares also follow from $\gcd(x^2,y)\mid\gcd(x,y)^2$.
* **C6 — accept for the valuation theorem.** Off $2p$, the determinant and C5 prevent $\gamma$ (even) or $\Phi$ (odd) from sharing a prime with either numerator factor, and the indicated excess terms account for all remaining cancellation. In particular the two terms of the odd formula cannot be positive at the same prime; the ceilings in the product do not double count. This does not extrapolate to primes of $2p$.
* **C7 — accept.** Passing from the full denominator to one denominator factor gives a divisor, even when the factors have common primes. The products of gcds used to bound cancellation have sufficient valuations by $\min(e,f+h)\le\min(e,f)+\min(e,h)$. For (O1) the recurrence controls $\gcd(a',b_{L-2})$ by $b_{L-3}\mathrm{al}_{L-3}$; dividing the strict lower bound by $b_{L-2}$ is valid. For (E2) the determinant at $L-1$ gives the extra factor $P_{L-3}$ and the recurrence bounds $\gcd(\gamma,b_{L-2})$ as stated. (E1') uses the strict low-valuation term of $\Psi$ only in the unequal-valuation case; in the other case its requested lower bound is nonpositive. All discarded summands giving strict inequalities are positive at $L\ge4$.
* **C8 — accept.** Both continuants at $L-2$ are positive and depend only on the fixed prefix, so the first strict bound is effective, and the second is effective once the next digit is fixed. C1 determines $t,q$. No use of the conjecture or of the nonsquarefree hypothesis.

The novelty in C8 is **explicit arithmetic bounds**, not finiteness alone. With $b_1$ fixed, already $m\le b_1$, $1\le d\le2m$ give finitely many possible radicands, each with a unique forward word of a given length by Mapika's converse. This also explains why C9's search can be checked so cheaply.

## Scope of the dead ends

* **D1 — major.** The converse supplies necessary conditions, not a reason they cannot rule out candidate words before (ii). NB1 applies at $N=L+1\ge5$, to $i\le N-2$; NB5's quoted $x_1$ bound has a threshold and the $w$ result concerns the nonintegral case. For $L\ge4$ one can prove the two real size bounds directly: $a'>p$ and $\gamma\ge p$ by the recurrence imply $q>t>2p b_{L-1}\ge 2 b_{L-1}$, giving the strict half-cap by integrality. Also $t\ge 2 b_1^{L-1}$ suffices for $x_1<b_1+1\le q/3$ when $b_1\ge2$; for $b_1=1$, $a'\ge3,\ \gamma\ge p$ gives $t\ge6$. Do not use $q\sim2p b_{L-1}$ as an asymptotic equivalence: $(1,1,1,r)$ gives $q=30r+18$. The squarefree-part bound is an arithmetic test and does eliminate words satisfying (i): $(1,1,1,1,30;48)$ has $u=39>4$. The blanket impossibility assertion is unsupported.
* **D2 — trivial_or_known** (report only). To substantiate the warning explicitly, take $L=4$, prefix $(1,n,r)$, $n\ge1$, $r$ a positive multiple of $n$. Then $a'=2n+1,\ \gamma=n+1,\ p=n,\ A=r(2n+1)+2n,\ g=r(n+1)+n$. C1 gives integral $t=2r(2n+1)(n+1)/n$ and $q=t+2(2n+1)$ with the required order. Taking $r=n(2n-1)$ gives $g=n^2(2n+1)$; taking $r=2n$ gives $A=4n(n+1)$. Thus the two exceptional gcds can respectively be $2n+1,n+1$, greater than $p$.
* **D3 — wrong as summarized.** No proof is given that an infinite family passes C2, C6 and C7 together. Merely taking $b_3=b_2(b_1+1)$ does not suffice: $(2,2,6,6,1080;1240)$ has $a'=54,\ p=24$, so $a'/\gcd(a',p)=9$ violates NB6's size bound; its denominator $12440$ also contains $311\nmid2p$. The assertion that no bound in terms of $b_1$ exists is contradicted below. If the report means only that its author did not obtain one, this is not a mathematical obstruction. The strict $j<b_1$ quoted there follows from $j<(b_1+1)/\sqrt2$ for $b_1\ge3$. At $b_1=1$, $a'/\gcd(a',p)>1$ rules out $j=1$; at $b_1=2$, $j=2$ forces $k=8$, $m=2$, $d=4\mid 2m^2$, hence a constant tail from index two by upstream `explicit_two`, inconsistent with $t<q$ at $L=5$.

## Referee correction R1 (PROVED): all digits bounded for fixed $L,b_1$

Let $L\ge4$ and assume (ii) in the distinguished branch. For odd $L$ put $v_i=\mathrm{al}_i$, and for even $L$ put $v_i=\mathrm{ga}_i$. Write $r_i=v_i/P_{i-1}$ for $i\ge1$. Then

$$
r_{i+1}=r_i+r_{i-1}/b_i\quad(i\ge2),\qquad r_1=1,\quad r_2=1+1/b_1\ \text{or}\ 1
$$

respectively. Hence $r_{L-1}=R/T>1$ in lowest positive terms. NB6 (C2 above) says $R\mid j$ in odd length and $R\mid m$ in even length. Therefore $R\le b_1$: in the odd case $j^2u=k<(b_1+1)^2$ with $u\ge2$; in the even case $m\le b_1$.

For $2\le i\le L-2$ one has

$$
\frac1{T P_{i-1}}\ \le\ \frac RT-r_i
=\sum_{h=i}^{L-2}\frac{r_{h-1}}{b_h}
\ \le\ \frac{(L-1-i)R}{T b_i}.
$$

The first bound uses a strictly positive rational difference with denominator dividing $T P_{i-1}$; the last uses monotonicity of both sequences. Thus

$$
b_i\le (L-1-i)b_1P_{i-1}.
$$

This bounds all digits up to $b_{L-2}$ recursively, with only $b_1$ fixed. C7 bounds $b_{L-1}$ and C1 determines $t,q$. In particular this works with NB6 and C7 alone, without any new information on primes dividing $p$.

For $L=5$, put $a=b_1$. Then $R/T=1+1/a+1/b_2+(1+1/a)/b_3$, so $T< a/\sqrt2$ from $R\le j<(a+1)/\sqrt2$. Since $R-T\ge1$,

$$
\frac{\sqrt2-1}{a}<\frac1T-\frac1a
\le\frac1{b_2}+\frac{1+1/a}{b_3}\le\frac{2+1/a}{b_2}.
$$

In particular $b_2<(\sqrt2+1)(2b_1+1)$. This does not give a bound independent of $b_1$.

## Numerical audit (COMPUTED)

Commands below run from `research\oeis-a233592\rounds\r03\B-distinguished`, prefixed by `py -X utf8 -B`. No floating-point values enter any decision. I suppressed the supplied scripts' optional floating-point displays by giving a zero output length.

* `verify_unit.py L B 0`, `parts.py L B 0`, `explore.py L B 0`, `gcdlook.py L B 0` for $(4,30),(5,20),(6,10),(7,7)$. Unit and rational-part checks pass. `check_c6.py L B` on $(4,20),(5,14),(6,8),(7,5)$ checks 636, 1060, 495, 171 words respectively.
* `crosscheck.py L BOX B` for $(5,20,6),(6,10,3),(7,7,3),(8,6,2),(4,40,3)$ gives equal sets of sizes 304, 55, 12, 0, 112, all with zero hits. It prints rather than asserts equality and does **not** assert every C5 identity or every C7 estimate as described. The direct code check verifies the pruning logic: monotone starts and strict endpoints, the extra even-prefix gcd filter, the step $p/\gcd(p,2a'\gamma)$ exactly for integral $t$, followed by testing $q$ integrality and order. Skipping the root-divisibility calculation when the denominator exceeds $b_1^2$ is safe.
* `referee_v1\audit.py` independently takes combinations with repetition, computes H1's unscaled matrix ($m=1$), divides $G$ by $\delta$ and $Ht$ by $E+\delta$ with remainders, and evaluates $\rho$ from the **original radicand equation**, not C4. It checks both C4 forms, C5, the C7 cancellation bounds and C6 by stripping common factors with $2p$ from the denominator and the entire predicted product. It tests (ii) directly over $1\le m\le b_1$. All cross-check box counts agree.

| $L,B$ | distinguished | pass C6 | pass C6 plus 2 | pass (ii) |
|---|---:|---:|---:|---:|
|4,30|1592|86|11|0|
|5,20|2998|2|1|0|
|6,10|1087|9|7|0|
|7,7|616|0|0|0|

**C6 — minor overall** because of a false secondary sentence. The 188 from NB6 and both length-five C6 survivors check: $(2,2,3,8,880;968)$ has denominator $27$, and $(3,4,4,14,3864;4092)$ has denominator $110592=2^{12}3^3$. In the stated length-five through length-seven boxes all C6 survivors fail already on the odd part supported on $p$. But the statement **“each survivor”** after also listing length four is false: $(1,1,1,12;18)$ has $p=1,\rho=11/4$, passes C6 and fails only at 2. Five length-four survivors in the $B=30$ box have no odd denominator prime dividing $p$ at all. The supplied `parts.py` lists survivors only after also imposing the 2-test.

**C9 — accept as a bounded computation.** `referee_v1\rerun.py` calls the author's `family_search.search` unchanged, replacing only its write-only `WORDS` list with a zero-capacity deque to avoid storing tens of millions of tuples. All ten rows, including the intermediate counts, reproduced with zero hits. For $(5,6),(5,10),(6,3),(6,4),(7,3),(8,2)$ the tested word counts were 15,443; 280,382; 29,080; 464,159; 3,286; 4,436. For $(5,22),(6,6),(7,5),(8,3)$ they were 19,946,217; 51,068,375; 908,087; 592,675. These are **after pruning**, not counts of every distinguished word.

**Independent check.** The second half of `referee_v1\audit.py` takes all $1\le m\le B$ and $m^2<k<(m+1)^2$ and retains only $b_1\le B$ (even the other prefix digits are unrestricted). It generates the unique forward word directly: for $x=(a+b\sqrt{k})/c$, $b,c>0$, its floor is $(a+\operatorname{isqrt}(kb^2))\mathbin{//}c$. Writing $e=a-c\lfloor x\rfloor$ gives the next triple $\lfloor x\rfloor c(-e,b)$ for the numerator coefficients and $kb^2-e^2$ for the denominator; this denominator is positive because $x-\lfloor x\rfloor>0$ and its conjugate is negative, an invariant starting at $\sqrt{k}$ and preserved by the map. H1 forces exactly these initial digits by Mapika's test as checked above. Testing H1's equations on each generated prefix gives zero hits among 179, 17, 12, 5 radicands respectively for $(L,B)=(5,22),(6,6),(7,5),(8,3)$. Thus the claimed exclusions hold even if **only** $b_1$ is bounded as in those rows.
