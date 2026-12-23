# Round 7, test 2 — Newton rays and reciprocal continuants

**Result.** C6 strengthens C2–C3 to exact Newton hits without
assuming either terminal-digit integrality condition. It gives
an explicit exclusion for radicands near rational affine gaps,
uniform in the length, by a polynomial Pell argument and a
denominator estimate in $\mathbb Q(\mathrm i)$. C1 and C4
settle the reduction to a continued-fraction strip, **not** its
emptiness. I do not prove the unrestricted reciprocal gap or
close `R1.H1`.

Notation: $k=a^2+g$, $1\le g\le2a$, $r=\sqrt k$, $a=b_0$.
Write $M_i=\left(\begin{smallmatrix}A_i&B_i\\ C_i&D_i\end{smallmatrix}\right)$
for the product of the matrices
$\left(\begin{smallmatrix}b_h&b_h\\1&0\end{smallmatrix}\right)$ for $0\le h<i$,
$P_i=|\det M_i|$, $U_i=A_i+rC_i$, $\delta_i=|A_i-rC_i|$.
Subscripts suppressed refer to $i$, and $V=A_++rC_+$ to the next
column. The slope of the next column is $(dA+B)/(dC+D)$ for $d=b_i$.
We have $r=(x_i A+B)/(x_i C+D)$, $A-rC=(-1)^i\delta_i$,
$B-rD=-x_i(A-rC)$ and $\delta_{i+1}=\{x_i\}\delta_i$,
by induction from $M_0=1$. Thus $\delta_i<1$ for $i\ge1$.
Set $F=|A^2-kC^2|=U\delta_i$ and $y=(B+rD)/U$.

## C1 — PROVED: exact Newton intersection and its denominator test

For $i\ge1$ let $\beta_i=U^2/F$. There is a unique rational digit
$d^*$ giving the slope in the last column of the following table:

| $i$ | $d^*$ | $x_i-d^*$ | target slope |
|---|---|---|---|
| odd | $(2AP/F-D)/C$ | $P/(CU)$ | $(A^2+kC^2)/(2AC)$ |
| even | $(2kCP/F-B)/A$ | $rP/(AU)$ | $2kAC/(A^2+kC^2)$ |

Indeed in odd parity $(dA+B)C-A(dC+D)=P$; in even parity
$A(dC+D)-(dA+B)C=P$. Solving at the specified slope gives $d^*$
and substituting $r$ gives
$x_i C+D=P/\delta_i$, $x_i A+B=rP/\delta_i$. Subtraction gives
the table. Since $A\ge a C$, $P\le a C$ (induct on $i$, starting
at $i=1$), both corrections are positive and strictly less than
$1/C$. The unique rational value therefore equals $b_i$ iff integral.
At this digit
$$
V=\begin{cases}(P/C)\beta_i&i\text{ odd},\\
(rP/A)\beta_i&i\text{ even}.\end{cases}
$$
These are exactly the two signs of the equation
$\beta_{i+1}=\beta_i^2$: the ratio of $V$ to its conjugate fixes
its slope, since $r>0$ and the denominator of that ratio is nonzero.

For `R1.H1` take $i=L-1$ and $d=b_i$. The proposed $t$ is
$2dAC/P$. Putting this into
$k C_+(C_+t+2dC)=A_+(A_+t+2dA)$ and using the determinant gives
exactly the target slope, without any assumptions on $q$.
The ordered digits do come from the orbit: $w=t(1+\sqrt{1+4/q})/2$
is in $(t,t+1)$ since $0<t<q$, so the inverse digit substitutions
respect floors. With $\widetilde B=dA,\widetilde D=dC$ the equation
$q((A_+\widetilde D+\widetilde B C_+)t+2\widetilde B\widetilde D)
=2 A_+ C_+ t^2$ implies that the two conjugate values of
$(A_+w+\widetilde B)/(C_+w+\widetilde D)$ sum to zero. The denominators
are nonzero since $(q+1)^2<q(q+4)<(q+2)^2$. Its square is rational;
comparing coefficients of $w$ using $w^2=tw+t^2/q$ gives $k$ by
the radicand equation. The positive value is therefore $r$.

In fact the proposed weaker denominator test is **equivalent** to
$d=d^*$, not merely necessary. Let $R$ be the target slope.
Both $A_+-r C_+$ and $(R-r) C_+$ have the same strict sign. The
former has magnitude $<1$. For the latter, using $C_+<P/\delta_i$
and $A^2+kC^2\ge2rAC$ gives
$$
|R-r|C_+\le\frac{\delta_i^2 C_+}{2AC}
<\frac{\delta_i P}{2AC}\le\frac{\delta_i}{2C}<1.
$$
Thus for $i\ge1$ the two numbers differ by less than $1$.
If the reduced denominator of $R$ divides $C_+$, the difference
is integral, hence zero. The converse is immediate.

## C2 — PROVED: no infinite affine-gap family at any fixed length

Fix **any** $L\ge5$ and **any** two rationals $t_0,e$. Among
$$
k=a^2+2t_0a+e,\qquad a\in\mathbb Z_{>0},\quad
1\le k-a^2\le2a,\quad k\in\mathbb Z,
$$
there are at most finitely many distinguished words of length $L$
as in `R1.H1`. No inequalities on the growth of the later digits
and no assumptions on the squarefree parts are required. Here $t_0$
is a slope parameter, not the terminal digit $t$. In particular, for
fixed $L$ along any infinite sequence of such words,
$|k-a^2-2t_0a|\to\infty$ for each fixed rational $t_0$, since
bounded distance would give only finitely many rational offsets.

**Polynomialization.** Suppose there are infinitely many examples.
Then $0\le t_0\le1$. Use $X$ for the indeterminate $a$ and put
$K=X^2+2t_0 X+e$. It cannot be a polynomial square: otherwise
the rational square root at each admissible $a$ would be an integer.
Consequently $\Delta=t_0^2-e\ne0$. At infinity the positive branch
of $\sqrt K$ has a convergent Laurent expansion with rational
coefficients, by the binomial series. Passing to an infinite
subsequence, all digits through $b_i$, $i=L-1$, are polynomials
in $X$ over the rationals. Indeed, if the preceding digits are
polynomials, $x_j$ is obtained by a nonsingular linear fractional
map from $\sqrt K$ and is not rational over $\mathbb Q(X)$. Its
Laurent polynomial part has rational coefficients. On each residue
class modulo a common coefficient denominator its fractional part
is fixed, and the strictly negative powers have a fixed eventual
sign and tend to zero. Thus the floor is a polynomial on each
class for all sufficiently large arguments, including when the
polynomial part is integral. Select an infinite class and iterate
only finitely many times. In particular, the continuants are now
polynomials. Every identity in rational functions verified on this
subsequence holds identically by the polynomial root bound.

For clarity, C1 gives the two bounded *integer* defects used here.
In odd $i$ let $H=a$, $z=P/C$; in even $i$ write
$k=u j^2$ with $u>1$ squarefree, $H=j$, $z=jP/A$. Then
$N(V)=z^2$ or $-u z^2$, respectively, so $z$ is integral:
the square of its reduced denominator must divide $1$ or $u$.
The normalized continuant $R_i=H/z$ equals $aC_i/P_i$ or
$A_i/P_i$, respectively. In the first case $R_1=R_2=1$;
in the second $R_0=R_1=1$. In either case
$R_{h+1}=R_h+R_{h-1}/b_h$ for $h\ge2$ (also $h=1$ in
the second case). Hence $R_i>1$ and
$$
0<f=H-z=z(R_i-1)<H\sum_{h=h_0}^{i-1}1/b_h,
\qquad h_0=2\ \text{or}\ 1
$$
by positivity and strict growth past the initial terms. In particular
$f$ is bounded since $b_h\ge a$ and $H\le a$ for $a\ge3$.
Pass to a subsequence with fixed positive integer $f$.

**Even $i$ (odd $L$).** The bound $1\le f< (i-1)j/a$
implies $u=k/j^2< (i-1)^2 (a+1)^2/a^2$, so take $u$ fixed
along an infinite subsequence. But $j=f A/(A-P)$ is now a
rational function in $X$ and $K=u(f A/(A-P))^2$ identically.
Its leading coefficient $1$ cannot be $u$ times a rational square.

**Odd $i$ (even $L$).** C1 gives
$$
V=(a-f)\beta_i,\qquad T=\frac{A_+}{X-f},\qquad
Z=\frac{C_+}{X-f},\qquad T^2-KZ^2=1.
$$
The exact `H1` quotient gives $q=2AC_+/P$: indeed
$A_+C-AC_+=P$ and
$q=2A_+ C_+ t/[d(A_+ C+AC_++P)]$, $t=2dAC/P$.
Thus $q+2=2A_+/(a-f)$ is integral. Polynomial division proves
$T\in\mathbb Q[X]$: a nonzero remainder divided by $X-f$ tends
to zero and cannot cancel the bounded-denominator fractional part
of a rational polynomial evaluated at integers. Then $Z$ is also
polynomial since the square of its reduced denominator divides $K$,
which has distinct roots. Furthermore $T$ is nonconstant since
$Z\ne0$ and $\deg K=2$. We have $T(0)=0$ because $X$ divides
$A_+$ and $f>0$; hence $e=-d_0^2$ for some positive rational
$d_0=1/|Z(0)|$. In particular $t_0>0$ and $\Delta=t_0^2+d_0^2$.

Here is the rigidity of the polynomial norm-one ray. Put
$W=X+t_0+\sqrt K$. Then $X+t_0-\sqrt K=\Delta/W$, so the
ring $\mathbb Q[X,\sqrt K]$ identifies with
$\mathbb Q[W,W^{-1}]$: both generators are recovered by taking
half the sum and difference, and $W$ is transcendental since
$X$ is. Its units are monomials (compare greatest and least
exponents in a product equal to $1$). Thus
$T+Z\sqrt K=cW^m$ for a nonzero rational $c$ and a nonzero integer
$m$. At $X=0$, the two specializations $\sqrt K=\pm\mathrm i d_0$
give opposite nonzero values, so
$$
\left(\frac{t_0+\mathrm i d_0}{t_0-\mathrm i d_0}\right)^m=-1.
$$
The ratio is a root of unity in $\mathbb Q(\mathrm i)$ with
positive imaginary part, hence equals $\mathrm i$. Indeed its
trace is a rational algebraic integer in $[-2,2]$; trace $\pm1$
would give irrational imaginary part and trace $\pm2$ would make
it real. Therefore $t_0=d_0$. Write $t_0=p/h$ reduced. Integrality
of $2t_0 a-t_0^2$ implies $h\mid p^2$, so $h=1$ and $t_0=1$.

This last case also fails. For $k=(a+1)^2-2$ one has exactly
$$x_1-(a+1)=\frac{1}{a\sqrt k+a^2+a-1}>0,$$
by rationalizing $x_1=a(a+\sqrt k)/(2a-1)$. For $a\ge2$
this is less than $1$, and $b_2/a\to\infty$. But then
$1\le f<(i-2)a/b_2\to0$, a contradiction.

## C3 — PROVED: a quantitative obstruction for every length

The preceding argument can be run at a **single** radicand and
gives a uniform statement even when $L$ varies. With $g=k-a^2$,
put
$$
 B_*=\min_{h\ge1,\ 0\le p\le 2h}
       \max\{h,|hg-pa|\}\quad(h,p\text{ integers}),\qquad
 E_L=100\cdot 3^L\cdot60^{L-1}\cdot3^{L(L-1)/2}.
$$
Every `R1.H1` word with $L\ge5$ must satisfy
$$
 \boxed{\quad a\le(100 B_*)^{E_L}.\quad}
$$
The exponent is very large. The point is that it is explicit,
uniform in $k$, and covers simultaneous variation of the slope,
the offset and the length. For example, no fixed length admits
an unbounded family with $B_*=a^{o(1)}$. Even if $L$ varies,
$\log\log a\le \log\log(100B_*)+O(L^2)$, so fixed affine gaps
would require length at least of order $\sqrt{\log\log a}$.

**Proof.** Choose minimizing integers and set
$B=B_*$, $e_* = hg-pa$, $K=X^2+(pX+e_*)/h$,
$t_0=p/(2h)$, $e=e_*/h$. A minimizer exists by well-ordering.
Define
$$
W_1=100 B,\qquad W_{j+1}=W_j^{60\cdot3^j}.
$$
Suppose $a>W_L^{100\cdot3^L}$. Set $d_1=1$, $d_{j+1}=3d_j+3$,
so $d_j=(5\cdot3^{j-1}-3)/2<3^j$. We show that for $1\le j\le L$
the matrix $M_j$ at $a$ is represented by four rational
polynomials of degree at most $d_j$ with a common positive
denominator $Q\le W_j$ and integer numerators of coefficient
$\ell^1$-norm at most $W_j$. At $j=1$ use
$\left(\begin{smallmatrix}X&X\\1&0\end{smallmatrix}\right)$.

For the induction write $W=W_j$, use the current degree bound
$d=d_j$, and set $D_*=2d+3$, $H_*=6BW^2$. Rationalizing
$x_j=(r D_j-B_j)/(A_j-r C_j)$ and clearing $hQ^2$ expresses it
at $a$ as
$$
 \frac{u(X)+v(X)\sqrt K}{l(X)}
$$
for integer polynomials of degree at most $D_*-1$ and
$\ell^1$-norm at most $H_*$, with $l(a)\ne0$. Indeed
$\|hK\|_1\le4B$, the determinant has numerator norm at most
$2W^2$, and polynomial norm is submultiplicative.
Write $y=1/X$, $c$ for the nonzero leading coefficient of $l$,
$m=D_*-\deg l\ge1$. The quotient equals
$$
y^{-m}\frac{y^{D_*}u(1/y)+y^{D_*-1}v(1/y)\,
  \sqrt{1+(p/h)y+(e_*/h)y^2}}
 {y^{\deg l}l(1/y)}.
$$
Its Laurent expansion is $y^{-m}\sum_{n\ge0} c_n y^n$, where
$$
 |c_n|\le(4H_*)^{n+1},\qquad
 (4h|c|)^{n+1}c_n\in\mathbb Z.
$$
For details, the $n$th square-root coefficient has magnitude
at most $(4B)^n$ by the binomial series: the absolute binomial
coefficients are at most one, and
$\sum_{k=0}^n(3B)^k\le(4B)^n$ by the binomial theorem.
For $n\ge1$ its denominator divides $2^{2n-1} h^n$ by equating
coefficients in the square and inducting. The reciprocal of the
reversed $l$ has coefficients of magnitude at most $(2H_*)^n$
and denominators dividing $|c|^{n+1}$ by multiplication with
that reversed polynomial. Convolving gives the claimed bound
since $2H_*(n+1)(2H_*)^n\le(4H_*)^{n+1}$. These majorants
give absolute convergence at $y=1/a$; the expansion uses the
positive square root, as its constant term is $1$ and the
remaining terms sum to less than $1$ there.

The polynomial part $R(X)$ has denominator dividing
$Q_0=(4h|c|)^{D_*+1}\le(4H_*)^{2D_*+2}$, and
$\|R\|_1\le(4H_*)^{D_*+2}$. At $a$ the omitted tail has
absolute value at most $2(4H_*)^{D_*+2}/a<1/Q_0$ since
$4H_*\le W^3$ and $a>W_{j+1}$. Consequently the integer
$b_j=\lfloor x_j\rfloor$ is represented at $a$ by $R$ minus
a constant in $[0,1]$ of denominator dividing $Q_0$: this
constant is the fractional part of $R(a)$ if nonzero, otherwise
it is $0$ or $1$ according to the sign of the omitted tail.
The numerator norm and denominator are both bounded by
$(4H_*)^{3D_*+6}$. The updated matrix has degree at most
$d+D_*=3d+3=d_{j+1}$ and size at most
$2W(4H_*)^{3D_*+6}\le W_{j+1}$, proving the size estimate.

It remains to justify passing from this *one-point* representation
to polynomial identities. Use the same $i=L-1,H,f,u$ as in C2:
at this one point $0<f<i$ and, when needed, $u<4i^2$.
Write $W=W_L$ and give each matrix its own denominator $Q\le W$.
For even $i$ the identity to lift is
$$ K(A-P)^2=u f^2 A^2,$$
where $P=(-1)^i\det M_i$. For odd $i$ it is
$$ A_+^2-K C_+^2=(X-f)^2.$$
After clearing $hQ^4$ in the former and $hQ^2$ in the latter,
the differences have integer coefficients and norm below $W^{10}$:
for the former, a bound is
$4B(3W^2)^2+4Bi^4W^4$; for the latter,
$5BW^2+B W^2(1+i)^2$. Here $W>100 i$ for $L\ge5$ by the
recursion. Both differences vanish at $a>W^{10}$, so each
applicable identity holds as a polynomial: a nonzero integer
polynomial cannot have a root larger than its coefficient norm,
by comparing its leading term with all the others.
For even $i$ this contradicts the leading coefficient exactly
as in C2. For odd $i$ write $\widetilde A_+=Q A_+$.
By the integer $q+2$ in C2, $a-f\mid2\widetilde A_+(a)$ and
therefore $a-f\mid2\widetilde A_+(f)$. But
$2|\widetilde A_+(f)|\le2W i^{3^L}<a-f$, hence $X-f\mid A_+$.
The constructed top row is still divisible by $X$ because the
initial one was. The Laurent-unit argument in C2 now applies
without any limiting argument, forcing $t_0=1$, $e=-1$.
In that case $b_2=(\lfloor(a+1)(a\sqrt k+a^2+a-1)\rfloor)
>a^3$, giving $1\le f<(i-2)/a^2<1$. This proves the bound.

## C4 — PROVED: an ordinary continued-fraction strip, with an exact converse test

Let $G=\gcd(A_+,C_+)$, $(p,h)=(A_+,C_+)/G$, and
$\gamma=C\{x_i\}$. Then
$$
h|p-rh|=\frac{C_+\delta_{i+1}}{G^2}
 =\frac{\gamma}{G^2}\frac{P}{C}\frac{C_+}{x_i C+D}
 <\frac{a\gamma}{G^2}.
$$
Also $U_i\delta_i(x_i+y)=2rP$ by the determinant, and
$V=(b_i+y)U_i$. Hence
$|N(V)|=2r(P/C)\gamma (b_i+y)/(x_i+y)<2ra\gamma$.
In particular the proposed $\gamma<1$ strip is valid.
The stronger bound $\gamma<1/2$ holds for an exact Newton
intersection: C1 gives $\gamma=P/U$ in odd parity, strictly
less than $1/2$ since $U\ge(a+r)C$; in even parity it gives
$rPC/(AU)<1/2$ since $A>rC$ and $P\le a C$.

Let $p_n/q_n$ be the ordinary simple continued-fraction convergents
of $r$, including $p_{-1}=1,q_{-1}=0$, taking $n$ maximal
with $q_n\le h$. This exists since $r$ is irrational and the
usual positive-denominator recurrence grows at least as fast as
Fibonacci after the first partial quotient. Consecutive columns
have determinant $\pm1$ by the recurrence, so write
$(p,h)=m(p_n,q_n)+l(p_{n-1},q_{n-1})$ uniquely with integral
coefficients. The irrational next complete quotient is strictly
larger than its integer part, so the fractional-linear expression
for $r$ with this complete quotient gives
$|q_nr-p_n|<1/q_{n+1}$. Consequently
$$
 |l|=|p q_n-h p_n|<1+\frac{a\gamma}{G^2}.
$$
Thus a Newton intersection needs $|l|<1+a/(2G^2)$.
At any candidate pair $(p,h)$ the exact test of C1 needs only
the divisibility of $G h$ by the reduced target denominator.
It is important that the denominator being tested is the
**actual** $C_+$, not an arbitrary multiple of the target
denominator.

## C5 — COMPUTED: exact stress tests and a sharp warning at index 3

Run `python -B scan.py 20000000 4` in this directory. Of the
19,889,623 nongood radicands in this range, **one** has
$C_3\{x_3\}<1$: $k=1476194$. Here
$(a,b_1,b_2,b_3)=(1214,1229,1787,2357)$ and
$$
 (A_3,C_3,B_3,D_3,P_3)
 =(2669876146,2197452,2668384140,2196223,2666214722).
$$
The floor of $10^4 C_3\{x_3\}$ is $8066$; $|N(U_4)|=2378258$.
This is **not** a Newton hit and does not violate the proposed
bound starting at index 4. The minimum of $\lfloor C_4\{x_4\}\rfloor$
was $31$, at $k=46$. The numbers with integral $\operatorname{Tr}\beta_i$
were 22,344 and 2,026 at indices 3 and 4, respectively. None had
the corresponding integral $z$ of C2 even ignoring all tail
conditions.

Run `python -B scan.py 100000 16 2 3 5 6 7 10 11 13` for
$k=u j^2$ in the listed squarefree fields, $1\le j\le100000$.
There were 795,070 nongood inputs, no gap violation at indices
3–16, and no integral $z$ at any of those indices. The minimum
floor at index 4 was 203, at $k=13$.

The code uses
$x_i=(T+P\sqrt k)/F$, $T=|AB-kCD|$, by rationalization and
$x_i>1>y$ for $i\ge1$. The integer square root when flooring
is exact because the other term and the divisor are integral.
The squared comparison for improving the minimum uses
$b_i F-T=rP-\{x_i\}F>0$ for nongood $a\ge2$:
$F=2rP/(x_i+y)<rP$ as $x_i> b_i\ge2$.
Integrality of the trace is $F\mid4A^2$ and integrality of $z$
is $C\mid P$ or $A^2\mid kP^2$ by squarefreeness.

## C6 — PROVED: no low-height Newton intersection, without a tail

For **every** nonsquare integer $k>1$ and $i\ge4$ on its actual
orbit, let $L=i+1$ and use $B_*,E_L$ of C3. Then
$$
 a>(100B_*)^{E_L}\quad\Longrightarrow\quad
 \operatorname{den} R\nmid C_{i+1}\quad\text{and}\quad
 d^*\notin\mathbb Z,
$$
where $R,d^*$ are from C1. In particular there are only finitely
many exact Newton hits at fixed $i$ on each rational affine-gap
family. **Neither $q$ nor $t$ is assumed integral or even specified.**

Suppose instead that the size hypothesis and a Newton hit both
hold. C1 supplies the same norm and integer defect as C2. The
one-point construction and polynomial root bound in C3 use no
tail hypothesis up through the two polynomial identities. Even
$i$ already gives the contradiction there. For odd $i\ge5$ we
have
$$
 V=A_++C_+\sqrt K,\qquad V V'=(X-f)^2,\qquad X\mid A_+,
 \qquad 1\le f<i-2.
$$
Each digit polynomial constructed in C3 has positive leading
coefficient and degree at least one: its value at $a$ is at
least $a$, its integer numerator has norm bounded by $W_L<a$,
and comparison with the leading term at $a$ fixes the sign.
The product recurrence gives $\deg A_+\ge i+1$ since the
product of all $i+1$ digits occurs and the other terms have
positive leading coefficients. The same positivity for $C_+$
shows $V$ grows at least as $X^{i+1}$ on the positive branch
at infinity.

At $X=0$ one has $-e C_+(0)^2=f^2$. Thus $e=-d_0^2$ with
$d_0>0$ rational and $t_0>0$ since $2t_0 a+e>0$. As in C2
put $\Delta=t_0^2+d_0^2$, $W=X+t_0+\sqrt K$, so conjugation
is $W\mapsto\Delta/W$. In $\mathbb Q[W,W^{-1}]$,
$$
 V(W)V(\Delta/W)
 =\frac{(W-W_+)^2(W-W_-)^2}{4W^2},\qquad
 W_\pm=f+t_0\pm\sqrt{K(f)} .
$$
If $V$ is divisible by $X-f$ in this ring, C2's polynomial-unit
argument applies unchanged to $V/(X-f)$ and gives the contradiction
in C3. Otherwise $W_+,W_-$ must be distinct rational roots:
if they coincide the sole nonzero root has multiplicity two in
$V$, and if they are nonrational they have equal multiplicities
by rationality. Either situation makes $X-f$ divide $V$. For
distinct roots the sum of their multiplicities in $V$ is two
because conjugation interchanges them. Hence the only remaining
possibility is
$$
 V=c W^n(W-t_0-b)^2,\quad c\in\mathbb Q^\times,\quad
 b=f\pm s,\quad s=\sqrt{K(f)}\in\mathbb Q_{>0},\quad n\ge i-1.
$$
Here the exponent bound is by growth at infinity. As $A_+(0)=0$,
specializing the two branches above $0$ again yields opposite
nonzero values, i.e.
$$
 \rho^n\eta^2=-1,\qquad
 \rho=\frac{t_0+\mathrm i d_0}{t_0-\mathrm i d_0},\qquad
 \eta=\frac{b-\mathrm i d_0}{b+\mathrm i d_0}.
$$

We prove this is impossible by an exact denominator comparison.
For a Gaussian rational $z$ write $\operatorname{den}z$ for the
least positive integer clearing both coordinates. Write
$t_0=p_0/r_0$ reduced with $r_0>0$. Since
$d_0^2=2t_0a-g$ and $s^2=f^2+2t_0 f-d_0^2$, their reduced
denominators **before squaring** have squares dividing $r_0$.
Thus $Y=r_0 d_0$ and $R_0=r_0 b$ are integers and every prime
dividing $r_0$ divides $Y$. Set
$$
 G_0=\gcd(p_0,Y),\quad
 m=(p_0^2+Y^2)/G_0^2,\quad \chi=\gcd(m,2),\quad \nu=m/\chi .
$$
Then $\nu$ is odd, coprime to $r_0$, and
$\operatorname{den}(\rho^n)=\nu^n$. Indeed after removing $G_0$,
the numerator of $\rho$ is the square of a primitive Gaussian
integer and the denominator is $m$. No odd prime dividing $m$
divides either coordinate of that square, and the only cancellation
at $2$ is precisely $\chi$ since a sum of two coprime odd squares
is $2\bmod4$. Write $u=\nu\rho\in\mathbb Z[\mathrm i]$. At any
prime dividing $\nu$, $u^2=2\Re(u)u-\nu^2$ gives
$u^n\equiv(2\Re(u))^{n-1}u$ modulo that prime, with nonzero
real part. This proves the power statement. If $\nu=1$, the
positive primitive coordinates must both be $1$, giving
$t_0=d_0$, already impossible by the last paragraph of C2 and
the explicit $b_2$ bound in C3. Otherwise $\nu\ge5$ by the
same primitive sum-of-squares description.

Now put $F_0=r_0 f$, $J=R_0+p_0$, $H_0=\gcd(R_0,Y)>0$.
The identity $s^2=f^2+2t_0 f-d_0^2$ gives both
$$
 R_0^2+Y^2=2 F_0 J,\qquad
 J(2 F_0+2p_0-J)=p_0^2+Y^2=G_0^2\chi\nu .
$$
Thus $J\mid H_0^2\chi\nu$: indeed
$\gcd(J,G_0^2)\mid\gcd(J,G_0)^2$ and
$\gcd(J,G_0)\mid H_0$. On reducing the coordinates of $\eta$,
$$
 H_0^2\operatorname{den}\eta\ \mid\ R_0^2+Y^2
 =2 F_0 J\ \mid\ 2 F_0 H_0^2\chi\nu .
$$
Consequently $\nu^n=\operatorname{den}(\eta^{-2})$ divides
$(2F_0\chi\nu)^2$; inversion is conjugation since $\eta$ has
norm one. Coprimality gives $\nu^{n-2}\mid f^2$. But
$5^{i-3}>(i-3)^2\ge f^2$ for $i\ge5$ (induct from $i=5$),
whereas $\nu^{n-2}\ge5^{i-3}$. This finishes the proof.

In fact, for odd $i$ the proof excludes the **norm alone**
$N(U_{i+1})=(a-f)^2$ for every integer $1\le f<i-2$ under
the same size hypothesis: that identity suffices for the lift
and the pole argument. For even $i$ it excludes just
$jP_i/A_i\in\mathbb Z$, $k=u j^2$ with $u>1$ squarefree:
the defect bound and the first identity in C3 then follow
without even specifying a next digit.

## C7 — DEAD_END: the ordinary strip and real cylinder can overlap

It does not suffice to require the *primitive* target to be
inside the C4 strip with $G=1$, have denominator at most $C_+$,
and have the correct full digit prefix through $i$. Two strict
prefix examples, checked by `strip_witnesses()` in `scan.py`:

* $k=247$, $i=5$, digits $(15,20,21,99,319,928)$.
  Here $R=14549450527/925759368$ has norm numerator
  $p^2-kh^2=1$ and is itself an ordinary convergent ($l=0$).
  But $d^*=19809001/21323\in(928,929)$,
  $C_+=13073940660=14h+113309508$.
* $k=7384$, $i=7$ (the length-eight geometry), digits
  $(85,91,240,272,316,962,2053,19752)$. Here
  $R=4630289828665974736111/53884310759486031405$ has
  $p^2-kh^2=3721<85^2$, $|l|=17<1+85/2$. But
  $d^*=776634576979165130/39318985548807\in(19752,19753)$,
  $C_+=74152686290329375456$ lies strictly between $h$ and $2h$.

For both examples the rational $R$ is obtained by substituting
$d^*$ for $x_i$ in the same inverse digit word. Since that
value has floor $b_i$ and all earlier digits are strictly smaller,
the target belongs to the correct cylinder, not just a neighboring
one. The primitive comparisons here are not assertions about
the gcd of the actual next column. The divisibility in C1 is the
missing arithmetic condition. Requiring it is exactly requiring
the Newton hit, and C6 treats only a restricted range of heights.

## C8 — CONJECTURED: what remains

For every nongood nonsquare integer $k$ and every $i\ge4$,
$C_i\{x_i\}\ge1$ remains unproved. Even just exclusion of exact
Newton hits for arbitrary $B_*$ would suffice for `R1.H1`.
The degree and denominator growth in C3 is the obstacle: the
polynomial lift needs $a$ to dominate a high power of $B_*$,
whereas for general $g$ there is no such bound. The index-three
extension is false by C5. No unrestricted board step follows.
