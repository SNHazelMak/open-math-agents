# A-escape: uniform candidate escape

The verified notebook was empty at the start of round 1. I use the notation of `notes/math.md`; in particular, $q$ is a **candidate**, not necessarily the true eventual digit. Uniform escape is false (C1), but holds for every $c\le7$ (C6) and for $w\le3j$ at all scales (C10). C2 closes `R2.H2.R1.H1`. For odd prime-power $c$ the remaining nonintegral cases have $5j<c$ and admit no lower tail; in general neither the far-gap case nor Sykora's conjecture is settled here.

## C1 (DEAD END for literal uniform escape; PROVED counterexample)

The proposed implication "nonintegral $jq/c$ forces a digit above $q$" is false. Take $q=12$, $c=8$, $u=3$, $j=1$: $q(q+4)=192=8^2\cdot3$, $u$ is squarefree, $0<1<8$, $k=3<13^2$, and $jq/c=3/2$. Nevertheless the orbit from $\sqrt3$ has first digit $1$ and then constant digit $2$ from index $2$: $x_1=(1+\sqrt3)/2$ has digit $1$, $x_2=1+\sqrt3$ has digit $2$ and satisfies $2/(x_2-2)=x_2$. Thus it never escapes. This is **not** a counterexample to Sykora: there is no tail with digit $12$. The terminal-field test permits the very same field at multiple candidate digits.

More generally, for every integer $a\ge1$, set $k=a^2+1$, $Q=4a^2$ and $q=Q(Q+4)$. Then $a^2<k<(a+1)^2$, and the upstream `explicit_two` applies with gap $1$ dividing $2a^2$, giving digit $Q$ from index $2$. But $q+4=(Q+2)^2$, so $S_q=4a(Q+2)\sqrt{k}$. Writing $k=j^2u$ with $u$ squarefree gives $c=4a(Q+2)j>j$ and
$$
\frac{jq}{c}=\frac{2a(a^2+1)}{2a^2+1}=a+\frac{a}{2a^2+1}\notin\mathbb Z.
$$
The first two digits are $a$ and $2a^2$ by `explicit_two`, both below $Q<q$, hence escape fails on an infinite family. The appropriate corrected test must allow an earlier, smaller fixed point.

## C2 (PROVED) — a half-cap, closing the entire near-gap H1

Let $q\ge2$ and suppose the least index $N$ of a constant $q$-tail for a positive nonsquare integer $k$ satisfies $N\ge5$. Then
$$
b_i<\frac{q-1}{2},\qquad x_i<\lfloor q/2\rfloor \quad(0\le i\le N-2).
$$
Consequently for any representation $\sqrt{k}=(j/c)S_q$ with positive integers $j,c$, $S_q=\sqrt{q(q+4)}$, setting $a=b_0$ and $w=j(q+2)-ca$, one necessarily has **$w>2j$**, equivalently $a<jq/c$. This handles both parities, independent of $c$.

Proof. Let $\alpha=(q+S_q)/2$ and $\varepsilon=q+1-\alpha=1/(\alpha+1)$ (by $\alpha^2=q(\alpha+1)$), so $0<\varepsilon<1/q$ since $\alpha>q$. By `fixed_quad` at $N$ with period one, $x_N=\alpha$. Conjugation in $\mathbb Q(\sqrt{k})$ acts nontrivially on $\alpha$ since $(q+1)^2<q(q+4)<(q+2)^2$. Put $y_i=-x_i'$; $y_0=\sqrt k$ and $y_{i+1}=b_i/(b_i+y_i)$, whence $0<y_1<1/2$ and $1/2<y_i<1$ for $i\ge2$ by induction, using digit positivity. Let $t=b_{N-1}$, $U=b_{N-2}$, $V=b_{N-3}$. Upstream `digit_mono` and minimality give $V\le U\le t\le q-1$. Since $x_{N-1}=t(1+1/\alpha)=t\alpha/q$ and $\alpha'=-q/\alpha$, we get $y_{N-1}=t/\alpha$. Thus
$$
y_{N-2}=\frac{U(\alpha-t)}{t}=\frac{V}{V+y_{N-3}}<\frac{U}{U+1/2}.
$$
So $U+1/2<t/(\alpha-t)\le(q-1)/(2-\varepsilon)<q/2$, the last inequality using $q\varepsilon<2$. The integer cap and corresponding complete-quotient cap follow. Finally $\sqrt k-a=(w-2j\varepsilon)/c>0$, so
$$
x_1=\frac{j(q+2)-w}{w-2j\varepsilon}>\frac{j(q+2)}{w}-1.
$$
If $w\le2j$, this exceeds or equals $q/2$, a contradiction.

Application to `R2.H2.R1.H1`: under its hypotheses, a fixed quadratic at any iterate is positive by `orbit`, hence equals $\alpha$, and has floor $q$ and next quotient $\alpha$, giving a constant tail. If $N\le4$, `four_to_two` applies at $4$ with period $1$. The gap $g=k-a^2$ is a positive integer $\le2a$ since $a<\sqrt k<a+1$. Then `two_iff` and `explicit_two` with $g\mid2a^2$ give $q=4a^2/g$, i.e. $kq=a^2(q+4)$, hence $jq/c=a$ by positivity. This contradicts nonintegrality. For $N\ge5$ C2 contradicts $w<2j$. Here $k=j^2u$ is positive nonsquare because $u\ge2$ is squarefree and $j>0$; the given $m^2<k<(m+1)^2$ identifies $m=a$. Thus the entire near-gap hypothesis follows, not just a finite list of cases.

## C3 (PROVED) — lower tails require $c\ge8$

Suppose $q\ge2$, $q(q+4)=c^2u$ with $u$ squarefree and $k=j^2u$ with $0<j<c$. If the digits from $\sqrt k$ are eventually some $p<q$, then $c\ge8$.

Proof. As $q(q+4)$ is strictly between consecutive squares, $u\ge2$ and $k$ is a positive nonsquare. By `digit_pos` and `terminal_field` applied at a constant tail (period $1$), $p\ge1$, $k<(p+1)^2$ and $k p(p+4)$ is a square. By parity of prime valuations $p(p+4)=d^2u$ for a positive integer $d$; then $d>j$ since $p(p+4)>(p+1)^2$. In particular $d\ge2$.

Write $P=p+2$, $Q=q+2$, and set $L=(Q+c\sqrt u)/(P+d\sqrt u)>1$. The numbers in this quotient after both are divided by $2$ are roots of $X^2-QX+1$ and $X^2-PX+1$ respectively, hence algebraic-integer units of norm $1$. Thus $L$ has norm $1$ and is an algebraic integer, with $h=L+1/L$ an integer (rational algebraic integer) greater than $2$. Then $L=(h+\ell\sqrt u)/2$ where $\ell>0$ is rational, and $\ell^2u=h^2-4$ is integral. Squarefreeness makes $\ell$ integral (the square of its reduced denominator divides $u$). Comparing coefficients gives $2c=hd+\ell P$.

Here $P=\sqrt{4+ud^2}\ge4$. If $\ell\ge2$, then $h=\sqrt{4+u\ell^2}\ge4$, so $2c\ge16$. If $\ell=1$, then $u=h^2-4\ge5$. For $d\ge3$ this gives $P\ge7$ and $2c\ge9+7$. For $d=2$ one would have $P^2=4h^2-12$; $h=3$ gives the nonsquare $24$, while $h\ge4$ gives $P\ge8$ and $2c\ge8+8$. This proves C3, with equality attained by C1.

In particular for $c\le7$, to prove escape it suffices to exclude the target tail itself: a bounded nondecreasing sequence of positive integers stabilizes, and no lower tail is possible.

## C4 (COMPUTED) — small cases

`verify.py` in this directory, command `py -X utf8 .\verify.py`, exact Python integers only. For every $2\le q\le10000$ it removes successive square divisors from $q(q+4)$ until none remain, then tests all $0<j<c$ for which $c\nmid jq$. The loop over potential square divisors may stop at $p^2>u$ since stripping a square cannot introduce a new square divisor. The results:

```
q <= 10000, nonintegral jq/c: {'escape': 87248, 'lower': 362}
c <= 7 escapes: {3: 826, 5: 532, 6: 808, 7: 396}
Latest (step, q, c, u, j): {'all': (15, 2523, 551, 21, 1), 'small': (7, 21, 5, 21, 1)}
```

For reproducibility, $x_i=(A+B\sqrt u)/C$ starts at $(A,B,C)=(0,j,1)$. The digit $b=(A+\lfloor\sqrt{B^2u}\rfloor)\mathbin{\mathrm{div}} C$ is exact since $C$ is a positive integer. With $F=bC-A$ rationalizing the next step gives $(bCF,bCB,B^2u-F^2)$, then divide by the gcd. The script checks positivity of $B,C$. It stops at $b>q$ or the exact fixed-point identity $x_i^2=b(x_i+1)$, equivalent by irrationality to $2A=bC,\ B^2u=A^2+bC^2$. In that case it asserts $b<q$ and $i\le2$. The iteration cutoff raises an error rather than accepting any unresolved orbit. There were none.

## C5 (PROVED) — a two-sided slope sieve for large $q$

Let $q\ge10000$ and let $N\ge5$ be the least index of a $q$-tail as in C2. In addition suppose
$$
b_1>q/6,\qquad q/v-5<b_2<q/v,\qquad 2\le v\le22/5.
$$
Then for $H=q+1-t,\ D=t-HU$ one has $2\le H\le D\le4$. Put
$$
R=D+1/H,\qquad K=(H+D+1)/H,\qquad B=-1-(H-1)/R+K/R^2.
$$
The following are necessary:

1. $q/R-6<V<q/R+3$.
2. If $N\ge6$, the integer $V$ satisfies the thin residue constraint
$$
1-11/q<q/R+B-V<v/R+65/q.
$$

Proof. Here and below $t,U,V$ and $\varepsilon$ are as in C2. By monotonicity $V\ge b_2>5q/22-5>(q+1)/5$. Also $y_i>1-6/q$ for all $i\ge2$, since $y_{i-1}<1$ and $b_{i-1}\ge b_1>q/6$. From C2,
$$
U(H-\varepsilon)=t y_{N-2}<t,\qquad
D+U\varepsilon=t(1-y_{N-2})=\frac{t y_{N-3}}{V+y_{N-3}}<t/V.
$$
Hence $H<5(q-1)/(q+1)+1/q<5$ and $D<5$. Moreover $D+U\varepsilon=U(H-\varepsilon)y_{N-3}/V>(H-\varepsilon)(1-6/q)$, so $D>H-25/q-1/2>H-1$ using $U<q/2$. Since $H\ge2$ and $D$ is integral this proves the range.

Set $Z=y_{N-2}/(1-y_{N-2})=V/y_{N-3}$. Exactly,
$$
Z=\frac{t}{D+U\varepsilon}-1=\frac{q-(H-1)}{R-\eta}-1,
\qquad \eta=K\varepsilon-\varepsilon^2/H.
$$
Here $U=(q-H+1-D)/H$ and $q\varepsilon=1-2\varepsilon+\varepsilon^2$. Since $K\le7/2$, $0<\eta<7/(2q)$ and $|q\eta-K|<(2K+1/H)/q\le15/(2q)$. Thus $|t\eta-K|<18/q$ and
$$
\left|Z-q/R-B\right|
=\left|\frac{t\eta}{R(R-\eta)}-\frac{K}{R^2}\right|
<\frac{18+49/(4R)}{qR(R-\eta)}<5/q
$$
using $R\ge5/2$. As $|B|< 5/2$ and
$$
0< Z-V=\frac{V y_{N-4}}{b_{N-4}}<3
$$
by $V<q/2$, $N-4\ge1$ and $b_1>q/6$, part 1 follows. If $N\ge6$, $y_{N-4}>1-6/q$ and $b_2\le b_{N-4}\le V$, so
$$
1-6/q<Z-V<\frac{q/R+3}{q/v-5}
=v/R+\frac{3+5v/R}{q/v-5}<v/R+60/q.
$$
Combining with the $5/q$ error proves part 2.

## C6 (PROVED, with the finite range supplied by C4) — sharp uniform initial bound $c\le7$

For **all** $q\ge2$, if $q(q+4)=c^2u$, $u$ squarefree, $0<j<c\le7$ and $jq/c$ is nonintegral, some digit of $j\sqrt u$ exceeds $q$. This is the largest possible initial interval of $c$ for literal escape by C1. In particular this excludes all nonintegral target tails for $c=5$ and $7$, *without* the additional progression condition $q=300h+121$ in upstream `square_factor_twentyfive_excluded`.

Proof. C4 covers $q<10000$. Assume $q\ge10000$ and no escape. The digits are positive nondecreasing integers by `digit_pos`, `digit_mono` for the positive nonsquare $k=j^2u$, so have a constant tail, necessarily $q$ by C3. By the argument after C2, nonintegrality forces $N\ge5$. Reduce $j/c$ to $J/d$. Then $d^2\mid q(q+4)$, $d\nmid q$, $1\le J<d\le7$. Thus $d\notin\{1,2,4\}$: divisibility by $4$ of $q(q+4)$ forces $q$ even, and divisibility by $16$ forces $4\mid q$ as $q\equiv2\bmod4$ gives exactly two factors of $2$. For $d=3,5,7$ the prime $d$ divides $q+4$ since $d\nmid q$. For $d=6$ one has $q$ even and $3\nmid q$, so again $d\mid q+4$.

Write $w=J(q+2)-da$ for the reduced scale. Since $0<2J\varepsilon<1$, $w$ is the unique integer in $[1,d]$ congruent to $-2J\bmod d$. The inequality $w>2J$ of C2 first gives $2J<d$, whence $w=d-2J$ and $4J<d$. Thus $J=1$ and $(d,w)$ equals $(5,3),(6,4)$ or $(7,5)$. For $d=7$ also $c=7$ so $q$ is odd (otherwise $4\mid q(q+4)$ would force $2\mid c$ by squarefreeness).

**Forward sieve.** Put $r=(q+2)\bmod w$, $v=r+2/w$ and $s=2-w-r$. Then exactly
$$
x_1=\frac{q+2-w}{w-2\varepsilon}
=\frac{q+s}{w}+\frac{v-E}{w},\quad
E=\frac{2\varepsilon(w-2/w-\varepsilon)}{w-2\varepsilon}.
$$
Since $0<E<2/q$ (use $\varepsilon<2/w$), $0<v-E<w$, and $q+s$ is a multiple of $w$, we have
$$
b_1=(q+s)/w>q/6,\qquad x_2=(q+s)/(v-E).
$$
If $v<2$ then $v\le5/3$ and $x_2>(q-7)/v>q/2$, impossible by C2. Otherwise $qE<2\le -sv$ gives $x_2<q/v$ while $x_2>(q-7)/v$, hence $q/v-5<b_2<q/v$. The full list of $v$ still possible is
$$
\begin{array}{c|c}
d&v\\ \hline
5 &8/3\\
6 &5/2\\
7 &12/5,\ 17/5,\ 22/5
\end{array}
$$
where for $d=6$ the remainder $r$ is even. In particular C5 applies.

**Matching the slopes.** The possible $R$ in C5 are $5/2,7/2,9/2,10/3,13/3,17/4$. For the two lists the smallest nonzero $|1/v-1/R|$ is $1/286$ (direct comparison, attained at $22/5$ and $13/3$). Since $b_2\le V$, C5 part 1 implies $R\le v$: otherwise $q/286\le q/v-q/R<8$. If $N=5$ then $V=b_2$, hence $R=v$ by the same comparison in both directions. But equality is possible only for $d=6$, $H=D=2$, which requires simultaneously $q$ even and $q-1=t=2U+2$ even. Thus $N\ge6$ and $R<v$.

If $H=D=2$ then $R=5/2$ and $B=-1$. For $v=8/3$ or $17/5$, $q\equiv1\bmod5$ (respectively from $5\mid q+4$ or $r=3$). Hence $q/R+B-V$ is congruent to $2/5$ modulo $1$, so C5 part 2 forces it to be at least $7/5$, whereas $v/R+65/q\le34/25+65/10000<7/5$. For $v=22/5$, $r=4$ gives $q\equiv2\bmod5$ so the minimum is $9/5$, above $44/25+65/10000$. These exhaust $v>5/2$.

If $(H,D)=(2,3)$ only $v=22/5$ can exceed $R=7/2$. Then $q$ is odd but $q-1=2U+3$ is odd, impossible. $(2,4)$ is ruled out by $R>v$.

If $H=D=3$, $R=10/3$, $B=-139/100$, and $v=17/5$ or $22/5$. The two respective residues of $q$ modulo $10$ are $1,7$ by oddness and the remainders modulo $5$ just used. Hence $3q/10-139/100-V$ is congruent to $91/100$ or $71/100$ modulo $1$. By C5 part 2 it must be at least $171/100$, above $33/25+65/10000$.

Finally $(H,D)=(3,4),(4,4)$ require $v=22/5$ and give $R\ge17/4$. One more forward digit suffices. Here $w=5,\ s=-7$ and
$$
L_2=\frac{q-7}{v}+\frac{46/25}{v^2}
=\frac{5(q-7)}{22}+\frac{23}{242}.
$$
Writing $E=\varepsilon G$, we have $0<G<2$ and $|G-46/25|=(42/25)\varepsilon/(5-2\varepsilon)<1/q$. Since $(q-7)\varepsilon=1-9\varepsilon+\varepsilon^2$, $|(q-7)E-46/25|<19/q$. It follows that
$$
|x_2-L_2|=\left|\frac{(q-7)E}{v(v-E)}-\frac{46/25}{v^2}\right|
<\frac{19+2(46/25)/v}{qv(v-E)}<2/q.
$$
The fractional part of $L_2$ has numerator $1\bmod 11$ over $242$, hence is between $1/242$ and $232/242$. Thus $0<x_2-b_2<24/25$. As $N\ge6$,
$$
V\ge b_3>\frac{25}{24}\left(\frac{5q}{22}-5\right)-1>\frac{4q}{17}+3,
$$
where the last slope difference is $13/8976$ and $q\ge10000$. This contradicts C5 part 1. All cases have been eliminated.

**Scope of the target-tail exclusion.** The part of this proof starting with $N\ge5$ only requires the *reduced* denominator $d\le6$, or $d=7$ with $q$ odd, not $c\le7$. Together with C4 it excludes a nonintegral $q$-tail in those additional cases, but not necessarily a smaller tail. For example $q=45$, $c=21$, $u=5$, $j=3$ gives $d=7$ and $k=45=6^2+9$; `explicit_two` applies with $9\cdot8=2\cdot6^2$ and gives tail $16$.

## C7 (PROVED) — universal one-third cap for late tails

If $q\ge10000$ and the least index of a $q$-tail from a positive nonsquare $k$ is $N\ge5$, then
$$
b_1<\lfloor q/3\rfloor,\qquad x_1<\lfloor q/3\rfloor.
$$
Proof. Suppose $b_1\ge(q-2)/3$. Then $V\ge b_1$ and $y_i>1-4/q$ for $i\ge2$. In the notation of C5, the identities
$$
U(H-\varepsilon)=t y_{N-2},\qquad
D+U\varepsilon=\frac{t y_{N-3}}{V+y_{N-3}}=\frac{U(H-\varepsilon)y_{N-3}}{V}
$$
give $H<t/U+\varepsilon\le3(q-1)/(q-2)+1/q<4$ and $D<t/(V+y_{N-3})<3$ (use $y_{N-3}>1/2$). On the other hand $D>(H-\varepsilon)(1-4/q)-1/2>H-1$ since $U<q/2$. Thus $H=D=2$, $t=q-1$, $U=(q-3)/2$. The exact value of $Z$ now takes the form
$$
Z=\frac{q-1}{2+U\varepsilon}-1=\frac{2q}{5}-1-\delta,\qquad
\delta=\frac{2\varepsilon(\varepsilon^2-7\varepsilon+11)}
 {5(\varepsilon^2-5\varepsilon+5)}.
$$
This follows by substituting $q=1/\varepsilon+\varepsilon-2$. Since $1/(q+2)<\varepsilon<1/q$ and $q\ge10000$, bounding the factors gives $4/(5q)<\delta<1/q$ (for example the quotient $\delta/\varepsilon$ is between $21/25$ and $22/24$).

Set $d_0=2q/5-1-V\in\frac15\mathbb Z$. Then
$$
d_0-\delta=Z-V=\frac{V y_{N-4}}{b_{N-4}}>0.
$$
We have $49/100<y_1<1/2$: indeed $x_1=a(\sqrt k+a)/(k-a^2)<a(2a+1)$ and $x_1\ge(q-2)/3$ force $a>25$, so $y_1>a/(2a+1)>49/100$.

If $N=5$, $d_0>y_1>49/100$ implies $d_0\ge3/5$. Thus $V\le2q/5-8/5$, giving
$$
d_0<\frac{3(2q/5-8/5)}{2(q-2)}+\frac1q
=\frac35-\frac{6}{5(q-2)}+\frac1q<\frac35,
$$
a contradiction. If $N\ge6$, then $d_0>1-4/q$ forces $d_0\ge1$, so $V\le2q/5-2$. Hence
$$
d_0<\frac{3(2q/5-2)}{q-2}+\frac1q
=\frac65-\frac{18}{5(q-2)}+\frac1q<\frac65.
$$
It follows that $d_0=1$, $V=2q/5-2$. Put $W=b_{N-4}\le V$. Since $Z-V=V(1-y_{N-3})/y_{N-3}=1-\delta$, the next backward ratio satisfies
$$
\frac{W}{y_{N-4}}=\frac{y_{N-3}}{1-y_{N-3}}=\frac{V}{1-\delta}=V+\gamma,
\qquad \frac{3}{10}<\gamma=\frac{V\delta}{1-\delta}<\frac{41}{100}.
$$
The bounds use $4/(5q)<\delta<1/q$. But
$$
V-W+\gamma=\frac{W y_{N-5}}{b_{N-5}}
\in\left(\frac{49}{100},\frac65\right)
$$
since $N-5\ge1$, $y_{N-5}>49/100$, and $b_1\le b_{N-5}\le W\le V$. No nonnegative integer $V-W$ is compatible with this interval. This proves C7.

## C8 (PROVED, using C4 for small $q$) — the surviving gap is strictly larger than $3j$

In the candidate notation of C3, if $jq/c$ is nonintegral but the digits eventually equal $q$, then
$$
w=j(q+2)-ca>3j,\qquad a<\frac{j(q-1)}{c}.
$$
In particular when $c\mid q+4$ (including every odd prime-power $c$ with $c^2\mid q+4$), one needs $5j<c$.

Proof. C4 excludes $q\le10000$; the argument following C2 excludes $N\le4$. As $u\ge2$, $j\le a\le b_1<q/3$ by C7. If $w\le3j-1$, then by C2's formula
$$
x_1>\frac{j(q+2)}{3j-1}-1=\frac q3+\frac{(q+3)/3-j}{3j-1}>\frac q3,
$$
contrary to C7. If $w=3j$, then $ca=j(q-1)$. In lowest terms $j/c=J/d$ this forces $d\mid q-1$, and also $d^2\mid q(q+4)$. Hence $d\mid q+4$ by coprimality to $q$, so $d\mid5$ and $d>1$, i.e. $d=5$. Now $0<2J\varepsilon<1$ gives $3J\le d$ from $0<\sqrt k-a=(3J-2J\varepsilon)/d<1$. Thus $J=1$. The $d=5$ branch of C6 excludes this target tail: after entering the proof with $N\ge5$ and $d=5$, no bound on the original $c$ or parity of $q$ is used. This proves the strict inequality.

Finally if $c\mid q+4$, then $w\equiv-2j\bmod c$ and $w<c+2j\varepsilon<c+1$ since $j<q/3$. Thus $2j<3j<w\le c$, so $w=c-2j$, giving $5j<c$.

## C9 (PROVED) — lower tails impossible at an odd prime-power scale

In C3, if $c$ is a power of a single odd prime, there is no lower tail $p<q$, for any $j$. Consequently **literal escape** holds for every such $c$ and $5j\ge c$ with $c\nmid jq$. Indeed $c\nmid jq$ implies that the prime dividing $c$ does not divide $q$ (otherwise $c^2\mid q$ as $\gcd(q,q+4)\mid4$), hence $c^2\mid q+4$. C8 excludes a $q$-tail, and lower tails are excluded below. Positive nondecreasing integer digits must then exceed $q$.

Proof of the lower-tail obstruction. Suppose there is such a tail; by C3's initial argument the two real units
$$
A=(q+2+c\sqrt u)/2,\qquad A'=(p+2+d\sqrt u)/2
$$
are algebraic integers of norm $1$ with $1<A'<A$ and $d>j\ge1$. Among norm-$1$ algebraic integers $>1$ of $\mathbb Q(\sqrt u)$ there is a least one $L$: their traces are positive integers $\ge3$, and $z+1/z$ increases strictly for $z>1$. Any such number is a power of $L$, since dividing by the largest power not exceeding it gives another norm-$1$ algebraic integer in $[1,L)$, necessarily $1$ (the inverse of $L$ is its conjugate). Write $A=L^n,\ A'=L^m$ with $1\le m<n$, and $L=(P+e\sqrt u)/2$ with $P\ge3,\ e\ge1$ integers by the same squarefreeness argument as C3.

Define $F_i=(L^i-L^{-i})/(L-L^{-1})$. These are integers with $F_0=0,F_1=1,\ F_{i+1}=P F_i-F_{i-1}$, so adjacent terms are coprime by Euclid, and $F_{i+1}\ge2F_i$ for $i\ge1$ by induction. Also $c=eF_n$, $d=eF_m$, and $F_s\mid F_n$ whenever $s\mid n$: the quotient is the same sequence at index $n/s$ with $L$ replaced by $L^s$, having integer trace.

If $n$ has an odd divisor $s=2a+1\ge3$, then
$$
F_s=F_{a+1}^2-F_a^2=(F_{a+1}-F_a)(F_{a+1}+F_a)
$$
by expansion. Both factors exceed $1$ (for $a=1$, the difference is $P-1\ge2$), and their gcd divides $2$ by adjacent coprimality. This contradicts $F_s\mid c$ for an odd prime power. If $4\mid n$, then $F_4=P(P^2-2)$ gives the same contradiction. Thus $n=2$, $m=1$. But then $c=eP$ and $\gcd(e,P)$ divides $2$ by $P^2-e^2u=4$, so $e=1$ since $P>1$ and $c$ is an odd prime power. This contradicts $d=eF_1\ge2$.

The same lower-tail conclusion holds for **arbitrary $c$ satisfying $c^2\mid q+4$**. Use the same powers $L^n,L^m$ as above. If $n=2a$, then
$$
q+4=(L^a+L^{-a})^2,\qquad c=eF_a(L^a+L^{-a}),
$$
so $c^2\mid q+4$ forces $eF_a=1$, $a=1$, again giving $d=1$. If $n=2a+1\ge3$, then
$$
q+4=(P+2)(F_{a+1}-F_a)^2,\qquad c=e(F_{a+1}-F_a)(F_{a+1}+F_a).
$$
The first identity follows by expanding $F_{a+1}-F_a=(L^{a+1}+L^{-a})/(L+1)$ and $P+2=(L+1)^2/L$. Hence $e^2(F_{a+1}+F_a)^2\mid P+2$, impossible since $F_{a+1}+F_a\ge P+1$.

## C10 (PROVED, using C8) — literal escape throughout the region $w\le3j$

For arbitrary candidate scales $c$ as in C3, if $c\nmid jq$ and $w\le3j$, the orbit **must exceed $q$**. This includes every nonintegral case with $c\mid q+4$ and $5j\ge c$, without requiring $c^2\mid q+4$ or a prime power.

Proof. By C8 and digit monotonicity it remains only to rule out a lower tail $p<q$. Use the quotient $L$ of C3, so $L+L^{-1}\ge3$ and $L\ge(3+\sqrt5)/2>5/2$. Put $T=(p+2+d\sqrt u)/2>1$. Then $q+2=LT+(LT)^{-1}$ and $p+2=T+T^{-1}$, giving
$$
q-Lp=(L-1)\left(2-\frac{1+1/L}{T}\right)>0.
$$
Thus $p<2q/5$. By C3, $p\ge2$ and $q+2>c\sqrt u\ge8\sqrt2>11$, so $q\ge10$. For a lower tail of least index $\ge5$, C2 applied to $p$ gives $b_1<p/2$. For index $\le4$, `four_to_two`, `two_iff` and `explicit_two` as after C2 give $b_1=p/2$. Thus $x_1<q/5+1$. But $w\le3j$ and the exact formula from C2 (which uses only $a=b_0$) give
$$
x_1>j(q+2)/w-1\ge(q-1)/3\ge q/5+1
$$
for $q\ge10$, a contradiction.

Finally if $c\mid q+4$ and $w>3j$, then $w<c+2j\varepsilon<c+j$ forces $2j<c$. Now $2j\varepsilon<c/(q+1)\le1$ since $c\sqrt u<q+2$ and $c$ is integral. Hence $w\le c$; its residue $-2j\bmod c$ forces $w=c-2j$ and $c>5j$.
