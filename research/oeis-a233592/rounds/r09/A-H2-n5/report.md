# A-H2-n5 — length five, non-distinguished terminal words

## Scope and transfer from Lean

Use $a,p,m,v,d,t$ for the Lean digits $w(0),\ldots,w(4),t$ and
$k=a^2+\text{Lean gap}$. Write $A,B,C,D_0$ for the matrix entries at 5,
$P=|AD_0-BC|$. Divisibility and the definitions in the statement give
$q((AD_0+BC)t+2BD_0)=2ACt^2$. Thus the NB6 word criterion applies:
all digits are positive, ordered, $t<q$, and its norm equality follows
by multiplying this identity by $2BD_0$ and using
$(AD_0+BC)^2-P^2=4ABCD_0$. Equivalently one can check directly:
if $\alpha=(q+\sqrt{q(q+4)})/2$ and $x=t\alpha/q$, then
$\operatorname{Tr}x=t$ and $N(x)=-t^2/q$. So
$(Ax+B)/(Cx+D_0)$ has trace zero by the identity, and square
$A(At+2B)/(C(Ct+2D_0))=k$ by the radicand equation. The denominators
do not vanish since $q(q+4)$ lies strictly between $(q+1)^2$ and
$(q+2)^2$. The value is positive, hence $\sqrt k$. Reading the
matrix product backwards gives the actual digits: every next
complete quotient strictly exceeds the preceding digit by ordering,
so each fraction added to that digit lies strictly between 0 and 1.
In particular the least tail index is 6, since $t<q$. We may assume
the bad case (otherwise the implication holds); $a\ge2$ and $p\ge3$
as in r04/B-construct C6: $a=1$ is good, and at $a=2$ the only bad
gap is 3, where $2/(\sqrt7-2)>3$. Use $E=1+\alpha$ and the rays $\beta_i$
of NB22 (r07/test1); the distinguished case $\beta_4=E$ is not at
issue. C1–C6 concern $\beta_4=E^3$, C7–C8 concern $\beta_4=E^2$;
the full rung is not solved. All proofs here are informal.

## C1 — PROVED. A denominator cut on the third power

Use r08/test2 C6–C8, with exactly their hypotheses of an ordered,
bad integer-radicand least onset at 6 and third power. Their algebraic
notation, repeated to fix conventions, is

$$
z=q-t+1,\quad h=t-dz,\quad l=m+1,\quad F\in\{0,1\},
\quad D=d/h,\quad H=z^2+2z-1,\quad G=1+Fz,
$$
$$
W=(z^2-1)/G,\quad K=hW+(z+F)/G,\quad X=zK-W,
\quad J=hH+z+2+F,\quad Y=hzH+G.
$$

Here $D=z^3+2z^2-2z-2$ at 0 and $D=z^2+z-3$ at 1.
They give $t=hWH$, $XJ=2(p+1)l=KY+2$,
$vlK=mDX$. Put $b=\gcd(K,D)$, $B_0=K/b$;
then $B_0\mid m,2p$, so $u=2p/B_0$ is integral.
Write **$r/s=X/l$ in lowest terms**; this is not necessarily the
pair with denominator $c_*$ in r08/test2. Since $rJ=2s(p+1)$,
$s\mid J$; also $v K s=m D r$ and $\gcd(s,m)=1$ give $s\mid D$.
As $\gcd(K,X)=1$, $B_0\mid m$ and $v K l=m D X$ imply
$l\mid(D/b)X$ by cancellation and $\gcd(l,m/B_0)=1$.
Thus $s\mid\gcd(J,D/b)$, which is odd and coprime to $b$ by
r08/test2 C8.

The cut is

$$
\boxed{\quad k s^2 u^2 W^2(q+4)=a^2 r^2 b^2 H^2 q.\quad} \tag{1}
$$

Indeed set $U=(p+1)l-1$, $V=vl+m$, $T=vU+m(p+1)$.
The continuant $U_4=aT+pV\sqrt k$ satisfies $U_4/U_4'=E^3$.
Thus $pV\sqrt k/(aT)=(E^3-1)/(E^3+1)$, whose square is
$q(Q+1)^2/((q+4)(Q-1)^2)$ for $Q=q+2$, since $E+1/E=Q$.
Now substitution of $vlK=mDX$, $2U=KY$, $XJ=KY+2$ gives
$V=mW(Q+1)/K$ and $2lT=mHX(Q-1)$. Squaring and substituting
$2p=Ku/b$ gives (1).

Useful exact remainders are
$$
HK=JW+2=q+3+D,\qquad HX=z(q+4)-(z+1).
$$
In particular $s$ is coprime to $q,H,b,r$ (reduce $q$ modulo $s$
to get $-1$, and use oddness for $H$), so $s\mid a$ by (1).
Moreover $\gcd(q+4,b)=1$ since $b\mid K,D$.

## C2 — PROVED. The entire zero-defect third-power branch is impossible

For $z\le1000$ this is covered by NB26 (r08/test2 C10), obtained
for this same ordered third-power case with integer radicand.
Suppose $z>1000$ and $F=0$. By r08/test2 C6 and C8, $h\ge z$,
$h^2<2D+5/z$, and $z,h$ are even. In particular $q$ is odd,
and $z+1$ is odd. Since $q=hWH+z-1$, it is coprime to $z+1$.
Since $HK=JW+2$ and $X=zK-W$, $z+1$ is coprime to $Hb r$.
Also $\gcd(q+4,H)=1$ since $H(-3)=2$ and $q+4\equiv z+3\bmod H$;
$\gcd(q+4,X)=1$ since by the remainder in C1 any common factor
divides $z+1$ and $X$ is coprime to $z+1$. Using all these facts
in (1), including $\gcd(q+4,q)=1$, gives

$$
s^2(z+1)^2(q+4)\mid a^2.
$$

But $a^2<(p+1)^2\le XJ/2$. Here
$X=hz(z^2-1)+1<hz^3$, $J=hH+z+2<11hz^2/10$,
and $q+4>hz^4$ since $WH=zD+1>z^4$. Thus
$20s^2 z<11h$. Also $h^2<3z^3$, so $s<2z^{1/4}$.

The complementary cut is a slight strengthening of r08/test2 C8:
since $l\equiv1\bmod B_0$, $rl=sX$ gives $B_0\mid r+sW$;
and $b\mid z+h+2$ by their C8. Therefore
$$
P_*=(r+sW)(z+h+2)/K
$$
is an integer strictly larger than $s$, since $(z+2)W>z$.
Since $l^2\ge XJ/2$, we have $r/s=X/l\le\sqrt{2X/J}<2\sqrt z$,
so $r/W<1/10$ by $s<2z^{1/4}$ and $z>1000$.
Now $(s+1)hW<(r+sW)(z+h+2)$ implies
$(9/10)h<(s+1/10)(z+2)$, whence $h<3sz/2$.
This contradicts $20s^2 z<11h$ for every $s\ge1$.

## C3 — PROVED. A second integer defect at $F=1$ must equal five

Continue in C1's notation at $F=1$. Here $D=z^2+z-3$,
$W=z-1$, $K=hW+1$, $X=hzW+1$. By NB26 (r08/test2 C10),
we may take $z>1000$; r08/test2 C6 gives $z\le h<1.42z$ since
$h^2<2D+5/z$. From $m\le v=m D r/(sK)$ and $p\le m$,
$$
 K/D\le r/s\le\sqrt{2X/J}<\sqrt2.
$$
As in C2, $B_0\mid r+sW$. Put
$$
 n=\frac{b(r+sW)}K,\qquad c=nh-bs,\qquad
 T=(z+h)(z+h+2)-D=h^2+2hz+2h+z+3 .
$$
Here $n$ is a new auxiliary integer, **not** the word length.
Then $br=cW+n$. Since $b\mid z+h+2$ and $s\mid z+h$
(r08/test2 C8), and $bs\mid D$ by C1, $L=T/(bs)$ is integral.
Reducing $(nh-c)L=T$ modulo $h$ shows that
$$
 M=\frac{cL+z+3}{h}\quad\text{is integral}.
$$
Now $nL=h+2z+M+2$, and
$$
 R:=brL=h(MW+1)-z^2+M+5,\qquad
 M=\frac{(r/s)T+z^2-h-5}{K}.
$$
The last formula gives $M>4$: use $r/s\ge K/D$, and with
$y=h-z\ge0$ expand
$$
(T-4D)K+(z^2-h-5)D
=(z-1)y^3+(5z^2-3z-1)y^2+
(3z^3-3z^2+17z-10)y+6z^2-18z+30>0.
$$
Also $T/K<3.44$ since
$T/(hz)=h/z+2+2/z+1/h+3/(hz)<3.424$ and $K/(hz)>0.999$.
Thus $M<1.42\cdot3.44+1/0.999<6$. This proves $M=5$.

In particular **$z$ is even, $h$ odd and $q$ even**.
In fact $X$ is odd, hence both $r$ and $s$ are odd since $r\mid X$
and $s\mid D$. But at odd $z$, $R=h(5z-4)-z^2+10$ and $T$
have opposite parities, contradicting $R/T=r/s$. At even $z$,
$XJ=2(p+1)l$ requires $J=hH+z+3$ even and therefore $h$ odd.
Now $q=hWH+z-1$ is **even** when $h$ is odd and $z$ even:
both terms are odd.

## C4 — PROVED. Only a bounded field and one possible denominator prime

Still on the third power, we now have $F=1$ and $M=5$. Define
$$
 N=h+2z+7,\quad C_*=5h-z-3,\qquad
 U_*=C_* H+N(z+3).
$$
Thus $N=nL$, $C_*=cL$. Since $r J=2s(p+1)$, $2p=Ku/b$ and
$JW=HK-2$, we obtain
$$
 suW=brH-2n,\quad U_*W=RH-2N,\quad U_*=suL,\quad
 JN-TH=U_*.
$$
The first follows by expanding $b(rJ-2s)W=K(brH-2n)$;
the second uses $R=C_*W+N$, $H-2=W(z+3)$, and the last is expansion.
Set $d_0=\gcd(RH,U_*W)$, $P_*=RH/d_0$, $Y_*=U_*W/d_0$,
$Z_*=2N/d_0=P_*-Y_*$. These are positive integers; $P_*,Y_*$
are coprime. Since $L\mid d_0$, $P_*\mid brH$. In these terms (1)
becomes
$$
 kY_*^2(q+4)=a^2P_*^2 q .
$$
We have $\gcd(P_*,q+4)\mid27$. Indeed $b$ is coprime to $q+4$,
and $H$ is odd and coprime to $q+4$ as $H(-3)=2$.
Any common divisor of $r,q+4$ divides $X,q+4$, hence $z+1$ by
C1; modulo that divisor $X=2h+1$ and $R=-9(h-1)$.
Both vanish since $r\mid R,X$, so the divisor divides $27$.

Consequently
$$
\boxed{\,B_*:=729k/P_*^2\in\mathbb Z,\qquad
 B_* Z_*^2<733,\qquad \operatorname{sf}(k)=\operatorname{sf}(B_*).\,}
$$
Here $\operatorname{sf}$ means squarefree part. To see the
integrality, $P_*^2\mid k(q+4)$ by coprimality and
$\gcd(P_*^2,q+4)\mid27^2$ by the preceding bound.
For the inequality, $R/T=r/s$ gives
$$
\frac{P_*}{Z_*}=(p+1)\frac{TH}{JN}=(p+1)\left(1-\frac{U_*}{JN}\right).
$$
Now $U_*<5hH+N(z+3)$ and $J>hH$, $N>3z$ imply
$U_* /(JN)<5/(3z)+(z+3)/z^3<1/500$.
Thus $\sqrt k<a+1\le p+1$ gives
$B_* Z_*^2<729(500/499)^2<733$.
The squarefree parts agree because their ratio is a rational square.
No primality or factorization assumption on $q$ entered this bound.

Moreover $k/P_*^2$ cannot be an integer: if it were, it would lie
strictly between zero and two by the bound and thus equal one,
contrary to nonsquareness. Its reduced denominator must therefore
be a positive power of 3, at most $3^6$. In particular
$3\mid r,q+4$, so $z\equiv-1,\ h\equiv1\bmod3$ as above.
Then $3\mid T$ and $3\nmid s$, so $9\mid R$ from $R/T=r/s$.
Writing $z=-1+3i,h=1+3j$ gives $R\equiv3i\bmod9$, hence
$z\equiv-1\bmod9$.

In fact $P_*,Y_*$ are odd: $brH$ is odd, and $suW=brH-2n$,
so division by their gcd preserves both parities. Thus $Z_*\ge2$
is even, $B_*\le183$, $Z_*\le18$ since $B_*\ge2$ by nonsquareness,
and $k/P_*^2<1/3$. Hence its reduced denominator is at least 9;
this denominator divides $q+4$ by the displayed equation and
coprimality. Substituting $z\equiv-1\bmod9$ in $q+4=hWH+z+3$
gives $4h+2\equiv0\bmod9$, or $h\equiv4\bmod9$. Now
$T\equiv h^2+2\equiv0\bmod9$, so $27\mid R$.
Writing $z=-1+9i$ gives $R\equiv9i\bmod27$ since
$-9(h-1)\equiv0\bmod27$ and $5h+2\equiv1\bmod3$.
Together with C3 we get
$$
 z\equiv26\bmod54,\qquad h\equiv13\bmod18,\qquad
 \operatorname{sf}(k)\le183.
$$

## C5 — COMPUTED. Third power excluded through $q=10^{48}$

Run `py -X utf8 -B fields.py` in this directory (Python integers
and FLINT integer arithmetic). C4 bounds the squarefree field and
(1) shows $q(q+4)$ has the same squarefree part. For
$2\le u_0\le183$ squarefree, the script enumerates
$$
 Q^2-u_0 c^2=4,\quad Q=q+2>2,\quad c>0,\quad q\le10^{48}.
$$
The exact counts are 111 fields, 2,391 pairs, 340 remaining after
$q>1000^4$ and $q\equiv14\bmod18$, 65 divisor choices after the
size and residue cuts on $z$, and **none** through the test on $h$.
This is an exclusion only for the third power.

Completeness of the enumeration: positive real norm-one elements
$(Q+c\sqrt{u_0})/2$ with these integer coefficients, allowing
either sign of $c$, form a multiplicative group. Indeed if $u_0$
is not 1 modulo 4, both coefficients are even by the norm equation;
otherwise their parities agree, and multiplication preserves
half-integrality, while conjugation gives the inverse. The elements
above 1 have positive $c$ and discrete increasing traces. Thus if
$\lambda$ is the least one above 1, all are its powers by division
into the interval $[1,\lambda)$. Likewise for the subgroup with
integer (not half-integral) coefficients. Its minimum $\epsilon$
is found by the usual simple continued fraction of $\sqrt{u_0}$:
the positive Pell theorem applies since $u_0>1$ is a nonsquare;
and every positive solution $x^2-u_0 y^2=1$ is a convergent by
Legendre's criterion, as $\gcd(x,y)=1$ and
$|x/y-\sqrt{u_0}|=1/((x/y+\sqrt{u_0})y^2)<1/(2y^2)$.
Taking the first such convergent therefore gives the minimum
(the denominators increase, apart from a possible initial tie at 1,
where the numerator increases). In the half-integral case
$\lambda^3$ lies in the integer subgroup: the trace and doubled
irrational coefficient become $Q^3-3Q,c(Q^2-1)$, both even for odd
$Q$. Thus $\epsilon=\lambda$ or $\lambda^3$. The script tests the
cube by exact binary search on the strictly increasing trace
polynomial for $Q\ge2$, including the norm check. It then iterates
the trace recurrence $Q_{i+1}=Q_1 Q_i-Q_{i-1}$ from $Q_0=2$.

For $z>1000$, $q=(z-1)(hH+1)$, $z\le h<1.42z$, and
$WH=z^3+z^2-3z+1$ imply $z^4<q<2z^4$. C4 gives $q\equiv14\bmod18$.
Enumerate **all** positive divisors $w$ of $q$ by their prime
exponents, checking the factor product and primality, put $z=w+1$,
then test $z\equiv26\bmod54$ and the size bounds. For each candidate
$h=(q/w-1)/H$ must be integral, $z\le h<1.42z$ and
$h\equiv13\bmod18$. The range $z\le1000$ was already excluded
by NB26.

## C6 — COMPUTED. Independent algebra and box checks

`py -X utf8 -B check.py` in this directory runs SymPy cancellations
for the word-to-norm transfer, C1–C4 identities and the Pell
cube, and checks the following exact boxes:

* $2\le z\le100$, both $F$, every $h$ subject to the C6/C8
  bounds of r08/test2, and every $m$ divisible by $B_0$ with
  $0<m<Dz$ (necessary since $m\le v<Dz$). For each such shape
  it recovers $p,v$ by division. Of 13,476 and 2,205 shapes
  $(z,h)$ respectively, the sole ordered integral word has
  $(F,z,h,p,m,v,d,t,q)=(0,2,2,8,12,15,20,42,43)$.
  Its folded matrix and (1) agree, and every $1\le a\le p$
  fails integrality.
* $1001\le z\le2000$, $F=1$, every integer $z\le h$
  with $h^2<2D+5/z$: the bounds for $M$, $U_* /(JN)$,
  and $q$ all pass; 311,262 pairs have odd $z$, 155,860
  even $z$ and even $h$, 155,611 even $z$ and odd $h$.
* All $(z,h)$ modulo 162, imposing even $z$, odd $h$,
  $3\mid X$, $9\mid q+4$ and $3\gcd(9,T)\mid R$;
  the 27 survivors satisfy all three progression conclusions.

## C7 — PROVED. A complementary finite-fibre bound on the second power

Switch now to $\beta_4=E^2$. In this paragraph **reset the letters**
as in r08/test2 C4. That argument applies to exactly the same
integer-radicand ordered least tail at 6 in the bad case, but
with exponent two. In detail,
$$
e=\gcd(a,m+1),\quad A=a/e,\quad L=(m+1)/e,\quad
z=q-t+1=LZ,\quad h=t-dz,\quad n\in\{1,2\},\quad j=nL-A.
$$
It supplies positive integers $Z,h,j,R$ with
$$
v=m(AZ-n)/(ej),\quad AR=jZ+2n,\quad
hZ=2e(p+1)-R,\quad Z\mid nh,\quad Z^2<2e^2+2e/L.
$$
Here $A<L$ by $a\le p\le m$. We give a bound **in the opposite
factor** from the previous finite-fibre result for fixed $e$:
$$
\boxed{\quad n=1:\ e<2A^3+2A^2+4A;\qquad n=2:\ e<14A.\quad}
$$
In particular, each fixed $a/\gcd(a,m+1)$ admits only finitely
many possible words; neither of the first two digits is fixed
in this condition.

To prove this, $e\mid AZ-n$ by integrality of $v$ and
$\gcd(e,m)=1$, and $ej\le AZ-n$ by $v\ge m$. Put
$u=(AZ-n)/e$, $b=nh/Z$, positive integers. We have
$bZ^2+nR=2ne(p+1)$, so (multiply by $A^2$ and use $AR=jZ+2n$)
$$
 2ne A^2(p+1)= e^2 u^2 b+ne u(2b+j)+n^2(b+j+2A).
$$
Hence $e\mid n^2(b+j+2A)$; when $n=2$ we even have
$e\mid2(b+j+2A)$ since for even $e$ the first two terms and
the left side are divisible by $2e$, and for odd $e$ one cancels 2.
At $n=1$ we have $e\mid b+j+2A$.
Now $j/A<Z/e<2$, the upper bound using $L\ge2$.
Consequently
$$
b<2ne^2 L/Z^2<2nA^2 L/j^2=2A^2(A+j)/j^2.
$$
For $n=1$ use $j\ge1$ and $j<2A$ to get the first bound.
For $n=2$ we have $j>A$ and
$2A^2(A+j)/j^2+j+2A<7A$:
the positive difference times $j^2$ is
$(j-A)(4Aj+2A^2-j^2)>0$. This proves the second bound.
Finiteness follows directly: $a=eA$, $L=(A+j)/n$, $m=eL-1$,
$Z<2e$ and $p\le m$ leave finitely many choices.
Then $v,R,h$ are determined and $d=hve/(Zm)$ by r08/test2 C4,
so $t,q,k$ are determined as well.

## C8 — COMPUTED. Both second-power offsets through $A=100$

`py -X utf8 -B check.py` also verifies C7 symbolically and enumerates
every $A\le100$ in C7, independently of $e$. The loops take
$1\le j<2A$, $L=(A+j)/n>A$ integral and coprime to $A$, and
$j\le u<2A$ since $Z/e>u/A$. Use the sharpened version of C7's
bound $b<2A^2(A+j)/u^2$ and $e\le n(b_{\rm max}+j+2A)$.
For speed, enumerate only the progression of $e$ satisfying
$jue\equiv-n(j+2A)\bmod A^2$, necessary because
$A^2R=jue+n(j+2A)$. The usual division by the gcd of coefficient
and modulus gives either no solution or one progression modulo
the reduced modulus, as implemented using the modular inverse.
Reconstruct $a,m,Z,v,R$ by C7, enforcing $Z^2<2e^2+2e/L$.
Then take all $b$ in the above range with $e\mid n(b+j+2A)$;
recover $h,p,d$ by C7 and impose integrality and ordering.
Finally apply the r08/test2 C4 equation
$$
 kp^2=N_0^2+\frac{2N_0 j Z}{LZ-1},\qquad N_0=a(p+1)-n,
$$
with the same integer-radicand, least-onset, and second-power
hypotheses. Counts before the $b$ loop, through the ordered digits,
and through integrality of $k$ respectively were
$(22648,2351,0)$ at $n=1$ and $(328,2,0)$ at $n=2$.

## C9 — DEAD_END. Scope of the descent

The third-power calculation does not exclude the progression of C4
at unbounded $q$. In particular the estimate $\gcd(P_*,q+4)\mid27$
cannot just be replaced by coprimality using $X,R$:
at $(z,h)=(26,13)$ one has $27\mid X,R,q+4$ (this is a
congruence illustration, not an ordered shape). The second-power
bound C7 does not bound $A$, and the nonunit cases are not
treated by C1: the very first step uses $U_4/U_4'=E^3$.
Thus **the full length-five rung remains open**.
