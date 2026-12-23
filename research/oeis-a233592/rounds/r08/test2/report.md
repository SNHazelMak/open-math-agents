# H2 — adjacent-ray heights

**Outcome.** C1 and C11 give an exact local factorization but not
the conjectured inequality. At the first open length, C4–C5 give a
finite-shape reduction on the second power branch. C6–C10 give a
two-divisor reduction on the third power branch, including an
unbounded prime-power exclusion. No full board step is closed.

Notation: $r=\sqrt k$, $a=\lfloor r\rfloor$, $b_i=\lfloor x_i\rfloor$,
$x_0=r$, $x_{i+1}=b_i/(x_i-b_i)$, $y_i=-x_i'$. The target is a bad
integer radicand ($k-a^2\nmid 2a^2$); the algebra below does not require
badness. $M_i=\prod_{j<i}\left(\begin{smallmatrix}b_j&b_j\\1&0\end{smallmatrix}\right)
=\left(\begin{smallmatrix}A&B\\C&D\end{smallmatrix}\right)$, $P=|\det M_i|$,
$U_i=A+Cr$, $\beta_i=(-1)^i U_i/U_i'$. The adjacent rays are
$z=\beta_i,w=\beta_{i-1}$, $i\ge1$. Write
$$
d=\operatorname{den}(z+1/z),\quad e=\operatorname{den}(w+1/w),\quad
h=\operatorname{den}T,\qquad T=(AD+BC)/P,\qquad
Q=z/w+w/z-2.
$$
Here $\operatorname{den}$ is positive and reduced. From the continuant
identities in r06/test3 C2 and r07/test1 C1 (valid here since $x_0=r$
and the prefix consists of its true digits),
$$
z/w=x_i/y_i,\qquad T=\frac{zw+1}{z+w},\qquad
Q+4=\frac{4kP^2}{|A^2-kC^2|\,|B^2-kD^2|}.
$$
These also follow by using $B+Dr=b_{i-1}U_{i-1}$ and
$x_i=-(B-Dr)/(A-Cr)$, $y_i=(B+Dr)/(A+Cr)$.
In particular $z,w$ are positive conjugate-reciprocal elements of the
quadratic field and $Q>0$. At a true least constant tail starting at
$N=L+1$, $x_L=b_L\alpha/q$ and $x_{L+1}=\alpha$, where
$\alpha^2=q(\alpha+1)$ and $\alpha>0$. Thus $Q=q$ at both $i=L,L+1$.

## C1 — PROVED. Exact replacement for the two divisibilities

Set $m=\gcd(d,e,h)$, $o=\gcd(d,e)/m$, $c=h/m$,
$t=de/\gcd(d,e)^2$. Then
$$
\boxed{\quad \operatorname{den} Q=de/m^2=t o^2,\qquad
c^2\mid\operatorname{num}(Q+4),\qquad
\frac{\operatorname{lcm}(d,e)}h=\frac{to}c.\quad}
$$
In particular $z/w$ is an algebraic-integer unit **iff** $d=e\mid h$.
In fact even the necessary condition $\operatorname{lcm}(d,e)\mid h$
is sufficient: if $d\ne e$ the denominators cannot both divide $h$.

Proof. For a prime $p$ extend its valuation to the quadratic field,
normalized by $v(p)=1$. (Equivalently embed the field in an algebraic
closure of the $p$-adic rationals.) Put $u=v(z), v_*=v(w)$.
The exponents of $p$ in $d,e,\operatorname{den}Q$ are
$|u|,|v_*|,|u-v_*|$, respectively, by unequal valuations when
the difference from zero is nonzero, and by integrality otherwise.
If $u,v_*$ have the same nonzero sign then $v(zw+1)=\min(0,u+v_*)$,
so $v_p(h)\ge \min(|u|,|v_*|)$, with equality if $u\ne v_*$.
If they have opposite signs, or just one is zero, $v(T)\ge0$.
When both vanish there is nothing to check for $m$. Thus
$2v_p(m)=|u|+|v_*|-|u-v_*|$.

Only $u=v_*$ can give a positive exponent in $c$. In this case
$v(zw+1)\ge\min(0,2u)$, and $v(z+w)\ge u$, so
$v_p(c)\le v(z+w)-u=\tfrac12 v_p(Q+4)$.
This proves the divisibility, including at $p=2$. The ratio is algebra.
The unit criterion uses the monic polynomial of $z/w$ with constant
term one and rational trace $Q+2$ (a rational algebraic integer is
integral). If both $d,e\mid h$, an unequal pair of exponents would
contradict the exact values of $v_p(h)$ above.

## C2 — PROVED. An infinite sharp-cutoff family

For $n\ge0$ integral take $a=6n+2$, $k=a^2+8n+3$. Then
$a=\lfloor r\rfloor$, and $8n+3$ does not divide $2a^2$ since
$8(2a^2)\equiv1\bmod(8n+3)$. The first three digits after $a$ are
$9n+3,72n+30,72n+34$. To verify floors, write
$F_i=A_i^2-kC_i^2$ for the matrix prefix, and
$F_{i+1}(b)=(b A_i+B_i)^2-k(b C_i+D_i)^2$.
This last expression equals $F_i(b-x_i)(b+y_i)$.
For $i=1,2,3$ respectively, the two quantities
$(-1)^{i+1}F_{i+1}(b_i)$ and $(-1)^i F_{i+1}(b_i+1)$, by
multiplying the digit matrices, are:

| $i$ | first | second |
|---|---|---|
|1|$(3n+1)^2$|$63n^2+56n+12$|
|2|$9(3n+1)^2(8n+3)$|$4(3n+1)^2$|
|3|$288(2n+1)(3n+1)^2$|$9(3n+1)^2(576n^2+440n+75)$|

All are positive. At $i=4$, multiplication gives
$$
4A_3^2/|F_3|=\frac{16(216n^2+189n+41)^2}{8n+3},\qquad
4A_4^2/|F_4|=18(2n+1)(1296n^2+1116n+239)^2,
$$
$$
T=93312n^3+128304n^2+58608n+8890-\frac1{12n+5}.
$$
The numerator at index three is coprime to the denominator since
$2(216n^2+189n+41)\equiv1\bmod(8n+3)$. Thus
$\operatorname{lcm}(d,e)/h=(8n+3)/(12n+5)<1$ but $d\ne e$.
This is not a counterexample at $i\ge5$.

## C3 — COMPUTED. Exact stress tests

`scan.py` uses integer prefix matrices, `isqrt(k*P*P)` in the floor
formula, and cross-multiplication of the lcm ratios. It skips squares
and the good case. In each row $4\le i\le$ depth, endpoints included.

| `python -B scan.py` arguments | starts | pairs | failures at 4 | failures at 5 or later |
|---|---:|---:|---:|---:|
| `dense 5000000 6` | 4951417 | 14854251 | 373 | 0 |
| `fields 25000 12` | 371242 | 3341178 | 5 | 0 |
| `edges 30000 12` | 369709 | 3327381 | 0 | 0 |
| `dense 2500 24` | 2055 | 43155 | 8 | 0 |

Fields are $uj^2$ with $1\le j\le25000$ and
$u\in\{2,3,5,6,7,10,11,13,15,17,21,29,33,247,857\}$.
Edges use $17\le a\le30000$ and gaps
$3,4,5,6,7,8,9,13,16,2a-1,2a-2,2a-3,2a-4,a+1,a-1$.
The minimum at 5 was $13/11$ ($k=857$), at 6 $17/7$ ($k=247$)
in both dense checks. There were no units anywhere in these tests.

## C4 — PROVED. A finite-shape theorem on the exponent-two branch at length five

For this and the next sections use **local notation**. Take an actual
least onset $N=6$ in the bad integer case, digits $(a,p,m,v,d,t)$
followed by $q>t$, $g=q-t$, $z=g+1$, $E=1+\alpha$.
Thus $2\le a<p\le m\le v\le d\le t$: $a=1$ is good, and the
bad case has $k-a^2\le2a-1$. The decreasing function
$a/(\sqrt{k}-a)$ at $k=a^2+2a-1$ exceeds $a+1$, as follows
by rationalizing and using $(a+1-1/a)^2<a^2+2a-1$. Take the power branch
$\beta_4=E^2$. Its two endpoint heights are both one; C1 gives
no contradiction. Instead the *earlier* denominators can be
normalized as follows. Put
$$
l=m+1,\quad e=\gcd(a,l),\quad A=a/e,\quad L=l/e,\qquad Z=z/L.
$$
Then $Z$ is a positive integer, and **for each fixed $Z$ there
are only finitely many possible radicands and words**, with the
explicit generator below. This is not a fixed-digit assumption:
the ratio $z/(m+1)$ bounds $Z$ only when $e$ is also bounded.
In particular this proves finite fibres for each $\gcd(a,m+1)$.

The input is r07/test1 C4, with precisely its length, exponent,
ordering, integer-radicand and least-tail hypotheses. In its notation
$U=(p+1)l-1$, $V=vl+m$, $R_0=V/m$, $h=t-dz>0$. It gives
$$
B=az/l,\quad J=ag/R_0,\quad n=(a+J)/l\in\{1,2\},\quad
vJ=m(B-n),\quad f=2U-hz=J(z+2)/a,
$$
where $B,J,f$ are positive integers, $h=dzm/(vl)$,
$z^2<2l(l+1)$ and
$kp^2 l^2=(aU-J)(aU+J(z+1)/g)$.
Since $\gcd(A,L)=1$, $B\in\mathbb Z$ gives $L\mid z$. Write
$$
j=J/e=nL-A>0,\qquad R=(jZ+2n)/A.
$$
Then $R$ is an integer by $f=L R-2$ (substitute $j=nL-A$).
The remaining exact relations become
$$
v=\frac{m(AZ-n)}{ej},\qquad
h Z=2e(p+1)-R,\qquad d=\frac{h v e}{Z m}
=\frac{h(AZ-n)}{j Z},\qquad
kp^2=N_*^2+\frac{2N_* j Z}{z-1},\quad N_*=a(p+1)-n .
$$
In particular $Z\mid nh$. Note that $N_*$ is **not** the onset.

Here is the finite part. Since $ej\le AZ-n$, $AR=jZ+2n$ and
$L\ge1$, one has
$$
Z^2<3e^2,\qquad
eR\le Z^2+\frac{n(2e-Z)}{A},\qquad
eR\le Z^2+2n Z,\qquad R\le Z^2+2n .
$$
The first bound uses $l\ge4$, the third uses
$ejR\le(AZ-n)R\le jZ^2+2nZ$.
Also $j\mid m(AZ-n)$ and $nm=e(A+j)-n$, so
$$
j\mid n^2(2e-R)(2Z-R).
$$
Indeed multiply $nm(AZ-n)$ by $R^2$ and use $AR\equiv2n\bmod j$.
For a nonzero right side this bounds $j$. In the two exceptional
cases $R=2Z$ or $R=2e$ we have $eR>Z^2$: this is immediate from
$Z<2e$ in the first case. In the second,
$h Z=2ep$ implies $d/v=2e^2p/(mZ^2)$, so $Z^2\le2e^2$ by
$d\ge v$ and $p\le m$, with equality impossible by irrationality
of $\sqrt2$. Hence $A\le n(2e-Z)/(eR-Z^2)$, bounding $j$ here too.
This proves the claim, since $A,L,a,m,v,z$ are reconstructed and
$p\le m$ then determines $h,d,t,q,k$.

The use of the *integer* $k$ in the r07/test1 C4 offset and the
*integer* $v,d$ here is essential. The tempting stronger claim
$Z\mid2n$ does **not** follow from r07/test1 C5: the denominator
$t/\gcd(t,dg)$ divides $z(z+2)$, not $(z-1)(z+2)$.

## C5 — COMPUTED. Both offsets

`python -B offset.py 100` implements C4. It loops over the bounds on
$Z,R,e$ and divisors $j$ (or the separate exceptional bound). Given
the reconstructed shape, it solves the two linear congruences for
$p+1$ from integrality of $d$ and $D=2N_* jZ/(z-1)$, checks
integrality of $h$ and ordering, then tests $p^2\mid N_*^2+D$.
At $n=1$ there were 15,282 shapes (largest $m=4018795130294$),
23 survivors before the final test, none after it. At $n=2$ there
were 64 shapes (largest $m=264732$) and no survivors before the
final test. In particular this excludes every exponent-two case
with $e\le70$ since $Z^2<2e^2+2e/L\le2e^2+2e$.

## C6 — PROVED. Only defects zero and one at exponent three

Take the same actual least onset and local digit notation as in C4,
but now $\beta_4=E^3$. Write $Q=q+2=t+z+1$, $h=t-dz$.
By r07/test1 C5, $0<h$ and $(v+1)h<t$ (its $L=5$,
exponent three, $y_3>1/2$, $t>0$ hypotheses hold). Put
$$
U=(p+1)(m+1)-1,\quad V=v(m+1)+m,\quad
T=vU+m(p+1),\quad l=m+1.
$$
Let $A_0=W_{3,0}=2U+1$, $B_i=W_{4,i}$ in the array notation of
r07/test1 C1–C2. The required field is the terminal field;
$E=1+\alpha$, $\beta_5=E^4$, so that $W_{5,3}=W_{5,4}=1$,
$B_3=1$, $B_2=z$, $B_1=Qz-1$, $B_0=(Q^2-1)z-Q$ by the recurrence.
In particular, as in the proof of r07/test1 C4 but with exponent three,
$$
B_0+1=2Tl/m,\qquad W_{5,0}-B_0=2dTV/(mv)=t(Q^2-1),
\qquad A_0=(hB_0+dB_1)/t .
$$
The middle equality follows also from
$W_{5,0}-B_0=t(W_{5,0}-W_{5,1})/q$ and the recurrence.
Thus
$$
t=\frac{dV}{v l}\left(z-\frac1{Q+1}\right),\qquad
h=\frac{d z m}{v l}-\frac{d V}{v l(Q+1)}.
$$
Expanding $A_0$ gives the **integer defect**
$$
F=A_0-[d z+h t z+2h z^2+2h z-h+z+1]
=\frac{h(z^3+2z^2-2z-2)-d}{t}.
$$
Consequently $F\ge0$ since $t>d$ and $z\ge2$. Set
$$
D=d/h=\frac{z^3+2z^2-2z-2-F}{1+Fz}.
$$
Then
$$
3\le v<Dz,\quad h^2 D z^2<A_0<2l^2\le 2(v+1)^2,\quad
h^2<2D+5/z .
$$
Indeed $v<Dz$ is $(v+1)h<t$; the last estimate follows by
expansion and $D>3/z$.

For $z\ge4$, $h>z-z/l-2/z$ by the displayed formula for $h$,
since $d\ge v$, $V/(vl)<2$ and $Q+1>dz$. Hence $h\ge3$.
Also $2l^2>h d z^2\ge h(l-1)z^2$ and $l\ge4$, so
$l>3h z^2/8$. Now $z/l+2/z<1$, proving $h\ge z$.
If $F\ge2$ then $D<z^2/2+3z/4$, hence $h<z+1$ and $h=z$.
For $F\ge3$, $D<(z^2+2z)/3$ contradicts
$z^2<2D+5/z$ for $z\ge5$. For $F=2$, $h=z$ forces
$2z+1\mid21$: use integrality of $d=zD$ and reduce
$8(z^3+2z^2-2z-4)$ modulo $2z+1$. For $z\ge5$ only $z=10$
remains. Then $h=10,d=560,A_0=568803$, so
$(p+1)l=284402=2\cdot43\cdot3307$, impossible since both factors
are at most 561 and 3307 is prime (trial division through 57).

Here is the entire small check at $z=2,3,4$, using $D>3/z$ and
$h^2<2D+5/z$ only, besides $d\ge3$ and integrality.
The resulting $(z,F,h,d,A_0)$ are
$(3,2,1,5,92),(3,2,2,10,274),(3,2,3,15,552),(3,5,2,4,151),
(4,2,3,28,1616)$. Each violates oddness of $A_0$ or $A_0<2(d+1)^2$.

```python
from math import isqrt
for z in (2,3,4):
    P = z**3+2*z**2-2*z-2
    for F in range(2,P):
        for h in range(1,isqrt(2*P+3)+1):
            d, rem = divmod(h*(P-F),1+F*z)
            if rem or d<3 or h**3*z>=2*d*z+5*h or 3*h>=d*z: continue
            t = d*z+h
            A0 = d*z+h*t*z+2*h*z*z+2*h*z-h+z+1+F
            print(z,F,h,d,A0)
```

This proves $F\in\{0,1\}$ in the exponent-three case.

## C7 — PROVED. Two simultaneous divisors, and finite fibres at exponent three

For $F=0,1$ define integers
$$
G=1+Fz,\quad H=z^2+2z-1,\quad W=(z^2-1)/G,\quad
K=hW+(z+F)/G,\quad X=zK-W,
$$
$$
J=hH+z+2+F,\qquad Y=h z H+G .
$$
Here $D=d/h$ from C6 is also an integer: at $F=0$ it is
$z^3+2z^2-2z-2$, at $F=1$ it is $z^2+z-3$.
Substitution into C6 gives
$$
2(p+1)l=XJ=KY+2,\qquad v l K=m D X .
$$
Indeed $t=h W H$, $z(Q+1)-1=H X$,
$Q+1+D=H K$; hence $v l/m=D X/K$.
The first formulas follow on expanding $A_0+1$.
Since $\gcd(K,X)=\gcd(K,W)=1$, writing
$$
b=\gcd(K,D),\qquad B=K/b,
$$
gives $B\mid m$ and then $B\mid 2p$ since $K\mid2((p+1)l-1)$.
Consequently $m=B s$, $2p=B u$ with positive integers $u\le 2s$,
and
$$
us B+2s+u=b Y,\qquad l\mid (D/b) X.
\tag{1}
$$
The latter follows from $vl=s(D/b)X$ and $\gcd(s,l)=1$.

**For fixed $b$ there are only finitely many such ordered words.**
The proof below does not require the final test of the radicand.
Suppose otherwise and take a sequence $z\to\infty$: for bounded
$z$ all digits are bounded by C6. Fix $F$ by a subsequence.

If $F=0$, $h\ge z$, $h=O(z^{3/2})$ by C6 and
$$
Y=(z+2)K+2h-z^2-2z+1.
$$
Since $0<2s+u\le4s<4b D z/K=O_b(z)$ while $K\ge z(z^2-1)$,
the congruence $2s+u\equiv b(2h-z^2-2z+1)\bmod B$ is impossible:
the residue on the right is negative of order $z^2$, while the
modulus grows at least cubically.

Now let $F=1$. We have
$$
K=h(z-1)+1,\quad X=h z(z-1)+1,\quad
Y=(z^2+3z+2)K+2h-(z+1)^2 .
$$
Take a subsequence with $h/z\to\gamma\in[1,\sqrt2]$ and
$s/(b z)\to x$. Indeed $s=m b/K$ and
$h^2Dz^2<2(m+1)^2$, $m<Dz$ give
$1/\sqrt2\le x\le1/\gamma$. The congruence in (1) now says
$$
2s+u=c B+b(2h-(z+1)^2)
$$
with $c$ an integer. Dividing by $z^2$ shows $c\to b^2/\gamma$,
so $c$ is eventually constant, and $h=\gamma z+O_b(1)$.

A second integer is obtained from $l\mid X\gcd(J,D/b)$, using (1)
and $2(p+1)l=XJ$. In fact $\gcd(J,D)\mid z+h$: reduce
$J=hH+z+3$ modulo $D=z^2+z-3$ to get $(h+z)(z+2)$ and note that
$\gcd(z+2,D)=1$. Since $sX=bz(l-1)-s(z-1)$, we have
$$
w=\frac{(z+h)(b z+s(z-1))}{sB+1}\in\mathbb Z.
$$
It tends to $b(1+1/\gamma)$ and is eventually constant.
Thus $b_0=w-b=b/\gamma$ is a positive integer and $c=b b_0$.
The bounded integer $C=b_0h-bz$ can also be fixed on a subsequence.
Rearranging the identity for $w$ gives
$$
s[C(z-1)+w]=b[bz(z+h)-w].
\tag{2}
$$
Divide by $z^2$ to find $C/b=(1+\gamma)/x>0$.
Also (1) gives $u/(bz)\to1/x$, so dividing the equation with
$c$ by $b z$ gives
$$
2x+1/x=C/b+2\gamma-3,\qquad
\gamma=x(2x+3)/(2x+1).
$$

Finally in (2), $h=(bz+C)/b_0$ is affine, and $s$ is an integer
for infinitely many integral $z$. The linear polynomial on the left
must divide the quadratic on the right over $\mathbb Q$: divide
polynomials and clear the fixed denominators of the quotient, leaving
a possible constant remainder divided by a growing linear function,
which can only be integral infinitely often if it is zero.
Evaluation at $z_0=1-w/C$ therefore gives
$$
0=\gamma z_0(z_0+C/w)-1
=\frac{12x^2+8x-3}{(2x+1)^2(2x+3)},
$$
using $C/w=\gamma/x$. This contradicts $x\ge1/\sqrt2$, as required.

## C8 — PROVED. The complementary divisor must also grow

Put $c_*=\gcd(J,D/b)$. In both cases
$$
b\mid z+h+2,\qquad c_*\mid z+h,\qquad
c_*\text{ is odd},\qquad \gcd(b,c_*)=1 .
$$
For the first assertion, $K+D=(z+h+2)W$ and $\gcd(K,W)=1$.
For the second, use $J+GD=(z+h)H$ and $\gcd(H,D)=1$:
at $F=0$ this is $\gcd(H,z+2)=1$ and at $F=1$ it is
$\gcd(z+2,D)=1$. Also $D$ is odd at $F=1$. At $F=0$,
$X=h z(z^2-1)+1$ is odd, hence $J$ even by $XJ=2(p+1)l$.
This forces $z,h$ both even (first reduce $J$ at odd $z$, then
at even $z$). Now $D\equiv2\bmod4$ and $K$ is even, giving
$2\mid b$ and $D/b$ odd. This proves the coprimality too.

**There are finitely many ordered words for fixed $c_*$**, without
bounding $b$. Indeed $l\mid c_* X$ by (1), so $k_*=c_* X/l$ is
a positive integer. Since $B\mid m$ and $X=zK-W$, we get
$B\mid k_*+c_* W$. Consequently
$$
P_*=\frac{(k_*+c_* W)(z+h+2)}{K}\in\mathbb Z.
$$
Put $\delta=K-hW$ ($z$ for $F=0$, 1 for $F=1$).
For $z\to\infty$, $h\ge z$ and $h=O(z^{3/2})$ or $O(z)$,
respectively. From C6, $X/l<\sqrt2 X/(h z\sqrt D)$, hence
$X/l=O(\sqrt z)$ or $O(1)$, respectively. Thus $P_*$ is bounded,
and $P_*>c_*$ since $(z+2)W>\delta$. Fix $P_*$ on a subsequence.
Then
$$
[(P_*-c_*)h-c_*(z+2)]W=k_*(z+h+2)-P_* \delta .
\tag{3}
$$
For $F=0$ this gives $h=O(z)$ by moving the $k_* h$ term
to the left and using $k_*=O(\sqrt z)$, $W=z^2-1$. Then the
right side is $O(z^{3/2})=o(W)$, so it is zero for large $z$.
But substituting $h=c_*(z+2)/(P_*-c_*)$ yields
$k_*=(P_*-c_*)z/(z+2)$, not an integer for large $z$.

For $F=1$ fix also $k_*$ on a subsequence. Now $W=z-1$, and
$$
h=\frac{(c_* W+k_*)(W+3)-P_*}{(P_*-c_*)W-k_*}.
$$
As in C7, infinite integrality forces polynomial divisibility.
At $W_0=k_* /(P_*-c_*)$ this would require
$W_0(W_0+3)=1$, impossible over the rationals by discriminant 13.

## C9 — PROVED. A prime-power exclusion on this entire branch

For $z\ge 100$, $D$ has **at least two distinct odd prime factors**.
First we show $c_*>1$. If $c_*=1$, then $k_*=X/l$.
At $F=0$, $k_*<2\sqrt z$ by the C8 bound using
$X=h z(z^2-1)+1$ and $D\ge z^3$; at $F=1$, $k_*<2$
by the same bound with $X=h z(z-1)+1$ and $D\ge z^2$.
Thus $1<P_*<3$, since
$P_*\le(1+k_*/W)(1+(z+2)/h)$ and $h\ge z$. So $P_*=2$.
For $F=0$, (3) now gives
$$
(h-z-2)W=k_*(z+h+2)-2z>0.
$$
Hence $h\ge z+3$, forcing
$k_*\ge(W+2z)/(2z+5)>2\sqrt z$ (the quotient for $k_*$
is increasing in $h$), impossible. For $F=1$, $k_*=1$, so
$(h-z-2)(z-2)=2z+2$, requiring $z-2\mid6$, impossible.

At $F=0$ it remains to exclude $b=2$. But $B=K/2>z(z^2-1)/3$,
$2s+u<8Dz/K<10z$ while $2s+u\equiv2(2h-z^2-2z+1)\bmod B$.
For $z\ge100$ the latter representative lies between $-3z^2$
and 0 by $h^2<2D+5/z$; no such congruence holds.

At $F=1$ suppose $b=1$. Now $s<Dz/K<z+3$ and
$2s+u=cK+2h-(z+1)^2$. Here $c=1$: the last two terms give a
negative number by C6, and $c\ge2$ gives at least $(z-1)^2>4s$.
Thus $us=z^2+3z+1$, and writing $\Delta=h-z$ gives
$2s+u=(\Delta-1)z+\Delta$. If $\Delta\le3$ this is at most
$2z+3<\sqrt{8us}$; if $\Delta\ge5$, $K>D$ gives $s<z$ and
$2s+u>4z$. Thus $\Delta=4$, yielding the impossible square
$(2s-u)^2=z^2+8$. This proves that $b$ and $c_*$ each contribute
an odd prime, necessarily distinct by C8.

## C10 — COMPUTED. Exponent-three enumeration

`python -B third.py 1000` uses $2\le z\le1000$, the bounds on
$h$ in C6 and the parity condition in C8. It enumerates all positive
values of $2s+u$ congruent to $b Y\bmod B$ and at most
$4\lfloor (zD-1)/B\rfloor$, then recovers $us$ from (1) and
$s$ from the quadratic formula using integer square roots.
This yields the following counts:

| $F$ | $(z,h)$ | residue in range | ordered first two digits | also ordered integral $v$ |
|---|---:|---:|---:|---:|
| 0 | 4365758 | 1426 | 1 | 1 |
| 1 | 208508 | 12369 | 3 | 0 |

The only last-column word has $z=2,h=2,(p,m,v,d)=(8,12,15,20)$,
so $t=42,q=43$. It cannot be an integer-radicand orbit:
the terminal equation gives $k/a^2=2107/1692$ in lowest terms,
requiring $1692\mid a^2$ while $a<8$. To check that equation,
$x_5=t\alpha/q$ has trace $t$; applying the digit matrices to it
and setting $\operatorname{Tr}x_0=0$ gives
$k=A(At+2B)/(C(Ct+2D))$ with the original matrix $M_5$.

Together with C9 this excludes every exponent-three branch with
$D$ supported on 2 and at most one odd prime, **uniformly in $z$**.
This does not exclude all exponent-three branches. There are no
larger powers to consider at length five: NB1 applies since $N=6$
and gives $2d\le q-2$, hence
$\chi_1=2x_1+1<2d+3\le q+1$ and
$\chi_i<2(d+1)\le q$ for $i=2,3,4$ using $y_i>1/2$.
Thus $\beta_4=\prod_{i=1}^4\chi_i<E^4$. The first power is the
distinguished case already excluded at length five by NB19.

## C11 — PROVED. Exact primitive-channel formula

Return to C1 and strip the two column contents independently,
reusing $A,B,C,D$ for the primitive columns. Write
$$
R=|AD-BC|,\quad V=\gcd(R,AD+BC),\quad
G_1=\gcd(|A^2-kC^2|,4k),\quad G_2=\gcd(|B^2-kD^2|,4k).
$$
Then the scalar H2 inequality is exactly
$$
t\,I>Q+4,\qquad
I=\frac{4k V^2}{G_1G_2}
=\frac{\operatorname{num}(Q+4)}{c^2}\in\mathbb Z_{>0}.
$$
Indeed $h=R/V$, $d=|A^2-kC^2|/G_1$, and similarly for $e$;
for the latter use primitivity to remove $C^2$ from
$\gcd(|A^2-kC^2|,4kC^2)$. Substitute in $Q+4$ and use C1 to get
$(Q+4)(\operatorname{lcm}(d,e)/h)^2=t I$.

For every odd prime $p$, put $a_0=v_p(A),b_0=v_p(B)$,
$c_0=v_p(C),d_0=v_p(D)$ and $f=v_p(k)$ (take $i\ge2$ so the
entries are positive). Then
$$
v_p(I)=2\min(c_0,d_0)
+\operatorname{dist}\bigl(f,[2\min(a_0,b_0),2\max(a_0,b_0)]\bigr).
$$
Here distance is zero inside the interval. Indeed for odd $p$,
$v_p(V)=\min(a_0+d_0,b_0+c_0)=\min(a_0,b_0)+\min(c_0,d_0)$
by primitivity; also $v_p(G_1)=\min(2a_0,f)$ by the gcd identity,
and similarly for $G_2$. The formula for $I$ itself covers 2.
Thus a scalar violation needs both the imbalance $t$ and this
uncancelled row factor $I$ at most $Q+4$, not just small primitive
norms. At a genuine unit $t=1$ and $Q+4=Ic^2$.

## C12 — DEAD_END. Local two-ray splitting cannot suffice by itself

The sign of the strict inequality is not forced by the adjacent
primitive columns being arbitrarily good approximants, positive,
bracketing an integer square root, and carrying a true reduced
complete quotient. For example take the actual prefix $M_4$ for
$k=7$ in C2, and let $H=\left(\begin{smallmatrix}8&21\\3&8\end{smallmatrix}\right)$.
It has determinant one and fixes both $\pm\sqrt7$ projectively.
There is a positive $d_0$ with $H^{d_0}\equiv 1\bmod P_4$ since
its powers are invertible in a finite matrix ring. Replace the
matrix by $H^{d_0 n}M_4$ for arbitrarily large positive $n$.
Every column element is multiplied by $(8+3\sqrt7)^{d_0n}$,
preserving the norms, contents, orientation and determinant, and
making the conjugates arbitrarily small. The associated $x_4,y_4$
do not change. The height $h$ is unchanged by the congruence;
$d,e$ are unchanged since multiplication by an algebraic-integer
unit leaves the valuations in C1 unchanged. Hence the scalar ratio
is still $3/5$. These matrices are **not** later prefixes, since
their determinant is still $P_4$ whereas the true products increase.
This isolates the missing ingredient: the size of $I t$ must be
compared with the complete quotient using genuine prefix history,
not only the two channels and real approximation quality.

## Verdict — CONJECTURED

The proposed inequality at every $i\ge5$ remains open. C1 and C11
give exact identities rather than the desired strict bound. C4–C10
restrict the first remaining power branches of R1.H2, but do not
settle even all length-five tails, let alone a full board step.
All proofs are informal and the finite checks use integers only.
