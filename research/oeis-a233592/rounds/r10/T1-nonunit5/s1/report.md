# T1-nonunit5 — first session

## Scope

Take the $n=5$ hypotheses of `submit/oeis-a233592.R1.H2.R1.lean`
(odd subgoal). I use the r09/A-H2-n5 notation
$(a,p,m,v,d,t;q)$ for the digits, $k$ for the integer radicand, and
$$
g=q-t,\quad z=g+1,\quad l=m+1,\quad U=(p+1)l-1,\quad
V=vl+m,\quad T=vU+m(p+1)=(p+1)V-v .
$$
By the transfer in the preamble of r09/A-H2-n5, these give the actual
orbit of $\sqrt k$ with least onset 6. We may assume the bad case,
so $a<p\le m\le v\le d\le t<q$, $a\ge2$, $p\ge3$.
Write $S=\sqrt{q(q+4)}$, $E=(q+2+S)/2$, $M=q\sqrt k/S$.
All arguments here are informal.

**Result:** C4 below finishes the entire third-power branch using
a degree-five auxiliary polynomial. This is not a proof of the
whole length-five subgoal.

## C1 — PROVED — initial identities, independent of powers

Write $A=dT+vU$, $C=dV+vl$ (the two first-column entries
of the matrix after 5 digits are $aA,pC$). Since
$x_5=t(E-1)/q$, the equality
$$
\sqrt k\ p(Cx_5+dV)=a(Ax_5+dT)
$$
and the coefficients of $S,1$ give
$$
X:=pM=\frac{aAt}{Ct+2dV},\qquad
X':=X(1+4/q)=\frac{a(At+2dT)}{Ct},\qquad XX'=kp^2.
$$
Here the prime in $X'$ is a label, **not** conjugation.
In particular
$$
a(p+1)-X=a\frac{(d+1)vt+2d(p+1)V}{Ct+2dV}.
$$
Also $x_4=d(E-z)/t$, so comparing the coefficients of $E$ one
digit earlier gives
$$
aqdT=X[(t-g)dV+2tvl].
$$

## C2 — PROVED — cutting the ray by one unit before any power split

Put $Q=q+2$, write $k=j^2u$, $q(q+4)=f^2u$ with $u$ squarefree,
and put $h=t-dz$, $K=vh/d$, $D=mz-lK$, $R=(p+1)D+K$.
Here $j,f$ are integers by the terminal field lemma. In r07/test1
notation $U_3=aU+pl\sqrt k$, $U_4=aT+pV\sqrt k$.
Using the conjugate digit $y_4=v U_3/U_4=d(z-E^{-1})/t$ yields
$$
P=E^{-1} U_4=z U_4-(vt/d)U_3=aR+pD\sqrt k .
$$
This algebraic integer has integral trace and norm. In particular, for
$c=\operatorname{den} K$ one has
$$
c\mid 2aU,\qquad c\mid 2pj l.
$$
Indeed $2aR$ is integral, $R=(p+1)mz-UK$, and
$2pjD=QpjV-faT$ from the coefficient of $\sqrt u$.
Also $2aR=QaT-pVfju$. The exact crossed formula is
$$
X=a\frac{T-R}{V+D},\qquad X'=a\frac{T+R}{V-D}.
$$
For example $2a(T-R)=-qaT+pVfju$ and
$2pj(V+D)=(q+4)pjV-faT$; multiplying the latter by $X/(pj)=q/f$
gives the former. The other sign is
identical with $X'=p(q+4)j/f$. The denominators do not vanish:
$U_4-P$ has negative norm $-qN(U_4)$, so $V-D\ne0$;
if $V+D=0$ this is the special case $\beta_4=E$:
$U_4+P$ is rational so $U_4/U_4'=E$. It is excluded here
by the non-distinguished hypothesis (NB6).

## C3 — PROVED — three simultaneous divisibilities on the residual $F=1$ shape

Reset notation as in r09/A-H2-n5 C3–C4, with $z>1000$,
$z\le h<1.42z$. In particular
$$
W=z-1,\quad H=z^2+2z-1,\quad D=z^2+z-3,\quad I=11z+38,\quad
N=h+2z+7,\quad R=(5z-4)N-WI ,
$$
$$
T=(h-5)N+I,\qquad J_0=hH+1,\qquad
U=(5N-I)H+N(z+3).
$$
Here $U$ is their $U_*$, **not** the prefix continuant.
Hereafter $Z=Z_*$, $B=B_*$ of that report. By NB28 under the
ordered bad integer-radicand, third-power and $F=1$ hypotheses,
$Z$ is even, $G=Z/2\le9$, $BZ^2\le732$, $z\equiv26\bmod54$,
$h\equiv13\bmod18$. I use explicitly the following facts from
r09 C1, C3 and C4 (the letters $r,s$ there are a reduced ratio):
$$
T=bsL,\quad R=brL,\quad L\mid N,\quad L\mid 5h-z-3=5N-I,\quad
bs\mid D,\quad b\mid h+z+2,\quad s\mid h+z,\quad r\mid hzW+1.
$$
Then
$$
\boxed{N\mid G I H,\qquad
T\mid D N,\qquad
J_0 N^2\mid B Z^2 W U^2.}
$$
Indeed $N\mid GRH$ since $P_*=GRH/N$ is integral, and thus
$N\mid GWIH$. Also $L\mid I$, so $R\mid brI$ and
$N\mid GbrIH$. As $\gcd(W,br)=1$ (use $D\equiv-1\bmod W$
and $r\mid hzW+1$), this strips the factor $W$. The second
divisibility is immediate from the displayed list. For the third,
$729a^2q=B Y_*^2(q+4)$ with $Y_*=Z W U/(2N)$ and
$q=WJ_0$. The last gives $4\cdot729a^2 J_0 N^2=B Z^2 W U^2(q+4)$;
to justify the full $N^2$ factor note that
$4N^2\mid B Z^2 W U^2$ since $G=Z/2$, $N\mid GIH$ and
$U=(5H+z+3)N-IH$. Subtract the term with $q=WJ_0$
and cancel $4$.

We also have
$$
\gcd(J_0,NT)\le G\cdot844^2 .
$$
Indeed $\gcd(J_0,H)=1$, and $\gcd(J_0,N,I)$ divides $844$:
put $h=-2z-7$ in $J_0$ and then $11z=-38$, multiplying by
$11^3$ to get $844$. Thus $\gcd(J_0,N)\mid844G$ by $N\mid GIH$
(cancel the common factor with $G$ first). For $T$, modulo $s$
we have $J_0\equiv -z-2$ and modulo $b$ we have
$J_0\equiv-3(z+2)$, by reducing $H$ modulo $D$ and using
the residues of $h$. Since $D\equiv-1\bmod (z+2)$ and
$3\nmid h+z+2$, we have $\gcd(J_0,bs)=1$. Hence
$\gcd(J_0,T)=\gcd(J_0,L)\mid844$ since $L\mid N,I$.

## C4 — PROVED — the third power is impossible at every height

Use NB28 C2 for $F=0$ and C5 for $q\le10^{48}$, with the
small $z$ cases and the dichotomy $F\in\{0,1\}$ as in NB26.
Thus suppose $F=1$, $q>10^{48}$. By r09 C5, $q<2z^4$, so
$z>8\cdot10^{11}$. Use all of C3. The key is an integer
polynomial $P$ of degree five which is **simultaneously** divisible,
up to small factors, by $J_0$ and by $NT$. Their product has degree
six. Here is a certificate without any search in $z,h$:
$$
\begin{aligned}
A_1={}&16h^2+216hz+388h-32z^4-244z^3-1796z^2-2262z+2696,\\
A_2={}&32hz^2+212hz+230h+16z^2+127z+256,\\
P={}&(237-16z)TIH+N(A_1T+A_2DN),\\
F_0={}&60z^4+249z^3+197z^2-127z-3 .
\end{aligned}
$$
The $NT$ division is now immediate: $NT\mid GP$ since
$N\mid GIH$ and $T\mid DN$. For the $J_0$ division the
polynomial identity is
$$
H^5 P\equiv - H^2 W U^2 F_0\pmod{hH+1}.
$$
It is checked by expansion with $hH=-1$ (all $h$ powers in $P$
are at most five and those in $U^2$ at most two).
As $\gcd(H,J_0)=1$ this proves $J_0\mid BZ^2 P$ from C3.
Since $G\mid BZ^2$, combining by lcm gives
$$
J_0NT\mid\gcd(J_0,NT)\,BZ^2 P .
$$

For clarity the size check is as follows. Set $x=h/z-1$ so
$0\le x<1/2$. The entire degree-five part of $P$, divided by $z^5$,
is
$$
16x^5+360x^4+758x^3-1652x^2-3060x-1054 .
$$
It is negative (the sum of positive terms is $<120$), and
its absolute value is at most
$130(x^2+4x+3)^2$ by comparing coefficients with
$1652x^2+3060x+1054$. The lower-degree terms have total
absolute value at most $229679 z^4$ by $h<2z$ and expansion.
In particular $P<0$ and $|P|<131(x^2+4x+3)^2z^5$.
Also $J_0>hz^2$, $T>h(h+2z)$, $N>h+2z$, so
$J_0NT>(x^2+4x+3)^2z^6$. The divisibility forces
$$
z<131\cdot732\cdot9\cdot844^2=614765913408,
$$
contradiction. Thus **no third-power tail at length five** remains.
The only reliance on finite enumeration is the earlier NB26/NB28
range; the argument above does not extend a sieve.

## C5 — PROVED — stronger bound without the Pell enumeration

In fact even without using the NB28 finite check at $q\le10^{48}$
the same polynomial forces $z<96000$ on the $F=1$ shape. Keep
the NB28 structural facts through r09 C4, but not their C5.
For $z\ge96000$ all of the size estimates of C4 still hold:
$229679/96000<9$ and $(x^2+4x+3)^2\ge9$.

Define the integer polynomial
$$
Q_0=(H^5 P+H^2 W U^2 F_0)/J_0 .
$$
Expand in $N$ by taking $h=N-2z-7$. Its constant and linear
terms are
$$
-2I^2H^4(11z^2+30z-15)
+2NIH^3(205z^4+922z^3+656z^2-830z+155).
$$
Consequently $NL\mid G Q_0$: in the constant term use
$N\mid GIH$ and $L\mid I$; in the linear term use $L\mid I$;
in higher terms use $L\mid N$.
Thus $J_0NL\mid BZ^2 H^5 P$ by C3's $J_0N^2$ division and
$G\mid BZ^2$. Since $NL\mid NT\mid BZ^2P$, we can divide by
$NL$ first, **then** cancel $H^5$ against $J_0$. This gives
$J_0NL\mid BZ^2P$. Combining with $NT=NLbs\mid BZ^2P$ and
$\gcd(J_0,bs)=1$ yields
$$
\boxed{J_0NT\mid BZ^2P.}
$$
The same size comparison now gives $z<131\cdot732=95892$,
contradicting $z\ge96000$.

## C6 — COMPUTED — certificate and alternate small range

Run `py -X utf8 -B check.py` in this directory. Exact polynomial
expansion verifies the identities of C3–C5 including the integral
quotient $Q_0$, the leading part and the sum of absolute coefficients
weighted by $2^{\deg_h}$ at lower degrees. Independently of NB28 C5,
loop over **all** $1000<z<96000$ with $z\equiv26\bmod54$, and
$z\le h<142z/100$ with $h\equiv13\bmod18$. Of 1,991,734 pairs,
4,344 have $N/\gcd(N,IH)\le9$ (necessary by $N\mid GIH$).
None have $T\mid DN$ as well. This is an alternative to the prior
Pell range, not needed for C4. The cases $z\le1000$ and $F=0$
still use NB26/NB28.

## C7 — PROVED — a reduced second-power fibre when $m=v$

Reset to the second-power notation in r09 C7 (there $n$ is the
offset, not the word length). Keep all the original digit and
integer-radicand hypotheses. Here
$$
a=eA,\quad m=eL-1,\quad j=nL-A,\quad z=LZ,\quad
u=(AZ-n)/e,\quad R=(jZ+2n)/A,\quad b=nh/Z,
$$
and the earlier work gives $v=mu/j$ and $n\in\{1,2\}$.
If $m=v$ then $u=j$ and the following integer $f$ is positive:
$$
f=eR-Z^2=\frac{n(2e-Z)}A,\qquad
2ne=A f+n Z,\qquad (2A-j)n Z=fAj+2n^2 .
$$
Indeed multiply the first expression by $A$ and substitute
$ej=AZ-n$; positivity follows from $Z<2e$. The last identity
is then substitution. In particular $2A-j\mid f j^2+4n^2$.
Moreover $n(z-1)=j(e+Z)$, so the radicand division forces
$$
e+Z\ \mid\ A b Z+n j .
$$
In fact $2N_0=2a(p+1)-2n=(Ah+j)Z$ by r09 C7's
$hZ=2e(p+1)-R$, and $kp^2=N_0^2+2N_0jZ/(z-1)$ forces
$z-1\mid j(Ah+j)$ since $\gcd(z-1,Z)=1$. This proves the claim.

At offset two with $m=v$, $f$ and $w=2(b+j+2A)/e$ are
both bounded positive integers, with $fw<28$. Indeed $j>A$ and
$ej=AZ-2$ force $Z>e$ so $f<2e/A$. Integrality of $w$ and
$b+j+2A<7A$ follow from r09 C7, giving $w<14A/e$.
These are necessary conditions, not an exclusion.

## DEAD_END and precise session-2 handoff

No claim here excludes all nonunits or either whole second-power
offset. C1–C2 are valid without a power assumption but their
denominator bound alone gives no contradiction. In particular
$D$ of C2 is **rational**, not known integral, and setting it to zero
selects exactly the second power, not general nonunits.

The effective new idea in C4 is to search linearly for an auxiliary
polynomial of *smaller degree than a product of forced divisors*.
For reproducibility, for $P=\sum_{i+j\le5}c_{ij}z^ih^j$ the
following homogeneous linear conditions gave the certificate:

* $H^5P(z,-1/H)$ vanishes modulo
  $(z-1)(z+2)^2(z^4+3z^3-9z^2-20z+11)^2$, from $W U^2$;
* $P(z,-2z-7)$ vanishes modulo $HI^2$, and
  $\partial_hP(z,-2z-7)$ modulo $I$;
* $P(z,-z)$ and $P(z,-z-2)$ vanish modulo $D$.

This uses $11+4+1+2+2=20$ constraints on 21 coefficients.
Check an explicit integral identity after solving: vanishing at
rational roots alone does not justify division at common primes.
The integral identities in C4–C5, not the search, prove the result.

For session 2, try the same method first on C7's $n=2,m=v$ case.
Fix $f,w$ as there, solve $Z,e,b$ rationally in $A,j$ by the
three displayed equations and $2b=we-2j-4A$. Then
$p=(bZ^2+nR)/(2ne)-1$ and $k=(N_0^2+2N_0 jZ/(LZ-1))/p^2$
are rational functions of just $A,j$. For each rational expression
$F/G$ forced integral, use $(G,F)$ as a polynomial ideal and impose
vanishing on the common zeros (with multiplicities); seek a
negative-degree quotient by the product of these $G$'s. Whether
it is possible in this case, or for $u\ne j$, is **CONJECTURED**,
not proved. For a branch-independent attempt, C2 can be used as
two extra divisibilities in the same search.
