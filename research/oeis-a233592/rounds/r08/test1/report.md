# Round 8 test 1 — finite Engel division on the two Pell rays

**Result.** C14 proves the proposed strong rational multiplier barrier
when the complementary target has a prime factor at least $h$, and
C15 rules out **all prime powers** of that target for either
distinguished parity. C17 also rules out semiprimes at sufficiently
long lengths. C16 gives terminal-digit families covered in
both parities. The general barrier remains open. Other
results are C12–C13 (primitive integer
gaps, including a fourth-power lower bound on cancellation), C4–C5
(prefix and half-list divisibilities), and the length-uniform
exclusion C8. C9 tests the proposal; C10 explains why the Pell
condition cannot simply be dropped. No entire board step is closed.

## C1 — PROVED. Exact rational reformulation and the multiplier

Use $L$ as in `R1.H1`, $i=L-1$, $r=\sqrt k$, $k=u j^2$ with $u>1$
squarefree. Let $M$ be the product of the first $i$ digit matrices
$\left(\begin{smallmatrix}b&b\\1&0\end{smallmatrix}\right)$,
with rows $(A,B),(C,D)$ and determinant $(-1)^i P$. Put $a=\lfloor r\rfloor$.
NB19 excludes $L=5,6$, so the remaining lengths have $i\ge6$.
The ordered `H1` word is indeed an orbit with least tail at $L+1$:
the two exact divisions and radicand equation give this by the
calculation in `r07/test2` C1 (positive ordered digits, $t<q$ and the
nonsquare radicand are all required). Hence `r04/A-global` C1 applies
with $\beta_i=(A+rC)/|A-rC|=1+\alpha$, where
$\alpha=(q+\sqrt{q(q+4)})/2$. Solving for $A/C$ using
$\operatorname{sgn}(A-rC)=(-1)^i$ and $\sqrt{q(q+4)}=c\sqrt u$ gives
the following two rational targets $p/h$ in lowest terms:

| $i$ | $p/h$ | $F=|p^2-kh^2|$ | integral $z$ |
|---|---|---|---|
| odd | $jq/c$ | $4p^2/q$ | $P/C$ |
| even | $j(q+4)/c$ | $4p^2/(q+4)$ | $jP/A$ |

Here $F\mid4k$ since $F\mid4p^2$ and $(F,h)=1$. Integrality of $z$
is NB13 on the distinguished branch. Conversely the table by itself
does **not** impose the remaining digit equations.

Finite Engel division starts with coprime positive $(P_0,H_0)=(p,h)$;
at step $d$ take $b_d=\lfloor P_d/H_d\rfloor$, $e_d=(P_d,b_d)$
(parentheses here denote gcd), $\ell_d=b_d/e_d$, and put
$$P_{d+1}=\ell_d H_d,\qquad H_{d+1}=(P_d-b_dH_d)/e_d.$$
If the remainder vanishes, $H_d=1$, $P_d=b_d$, and the output pair
is $(1,0)$. Otherwise the new pair is coprime since
$(P_d-b_dH_d,H_d)=1$ and $(P_d-b_dH_d,b_d)=e_d$; denominators
strictly decrease. Conversely the matrix at step $d$ sends the new
column to $\ell_d(P_d,H_d)^t$. Thus including the terminal step,
$$A=mp,\quad C=mh,\quad P=mE,\qquad
m=\prod_d\ell_d,\quad E=\prod_d e_d.$$
The prescribed divisibilities are exactly $h\mid E$ or $p\mid jE$.
For the orbit word the rational expansion is canonical: the last two
digits in the truncation belong to the inner list of NB19 C1, and
cannot coincide by its C3 matching test ($z<H\le d_1$). So at the
penultimate step the inverse substitution gives a nonintegral value
strictly between its digit and its successor integer; the same holds
at earlier steps by the ordered digits. This checks the only endpoint
ambiguity.

As $|A-rC|$ is a product of proper positive fractional parts, any
actual hit requires
$$mF < p+rh < 2(a+1)h.$$
The proposed stronger barrier $m>2(a+1)h$ would suffice, but the
two inequalities are not converses.

## C2 — PROVED. The no-crossing rule for every cut

Write $m_d=\prod_{a'<d}\ell_{a'}$, $E_d=\prod_{a'<d}e_{a'}$,
$E^d=E/E_d$. For either parity of a genuine `H1` word,
$$
\boxed{\qquad (m_d,E^d)\mid z \quad(0\le d\le i).\qquad}
$$
This says that apart from the budget in $z$, a prime cannot occur in
the multiplier **before** being consumed in the complementary product.
It is not an assertion that $(m,E)\mid z$.

Indeed write $M=M_d N$ at the cut, and $V=(A_+,C_+)^t$ for the
column after appending $s=b_i$. The first column of $N$ is
$(m/m_d)v$, $v=(P_d,H_d)^t$ primitive. Its second column $w$
satisfies $\det(v,w)=\pm E^d$, since $|\det N|=(m/m_d) E^d$.
Complete $v$ to an integral basis $v,v^*$ by Bézout, so
$w=b v\pm E^d v^*$ for some integer $b$. As
$M_d v=m_d(p,h)^t$,
$$
V=s m(p,h)^t+b m_d(p,h)^t\pm E^d M_d v^* .
$$
Both entries are multiples of $(m_d,E^d)$. On the other hand the
distinguished norm is $A_+^2-k C_+^2=z^2$ for odd $i$ and
$-u z^2$ for even $i$ (`r04/A-global` C4 with the orbit and integral
radicand checked in C1). Since $u$ is squarefree, the content of $V$
divides $z$. In fact the same proof uses just the content of the
two-column matrix $M$, as $(m_d,E^d)$ divides all its entries.

In particular $e_d\mid z H_{d-1}$ for $d\ge1$:
$e_d\mid P_d=\ell_{d-1}H_{d-1}$ and $(e_d,\ell_{d-1})\mid z$.
For lower rays there is also prefix integrality
$E_d\mid z C_d,z D_d$, where $C_d,D_d$ are the bottom entries of
$M_d$. Indeed the inverse matrix gives
$E_d\mid pC_d-h A_d,pD_d-h B_d$, and $E_d\mid zh$, $(p,h)=1$.
For upper rays the corresponding relations are
$E_d\mid z A_d,z B_d$ by $z p=j E$ and $(p,h)=1$
(multiply the inverse relations by $z$ and cancel $h$ prime by
prime where it is a unit; where $h$ is not a unit, $p$ is a unit
and $E_d\mid z$). These prefix facts require only complementary
divisibility, unlike the no-crossing rule.

## C3 — PROVED. Two-neighbour and vertex tests in both parities

Use the inner list $I=(d_1,\dots,d_n)$ of NB19 C1:
$b_1,\dots,b_{L-2}$, $H=j$ for odd $L$, or $b_2,\dots,b_{L-2}$,
$H=a$ for even $L$. In both cases $n$ is odd,
$0<z<H\le d_1$ and $zP(I)=H\prod d_i$, where
$$
P(J)=(1,1)\left(\prod_{x\in J}
\begin{pmatrix}x&x\\1&0\end{pmatrix}\right)(1,0)^t .
$$
The empty list has $P=1$. Set $d_0=d_{n+1}=1$. Then for every $v$
$$
\boxed{\quad(d_v,d_{v-1}d_{v+1})\mid z,\qquad
d_v\mid z\,P(d_1,\ldots,d_{v-2})P(d_{v+2},\ldots,d_n).\quad}
$$
The first test is stronger than taking the two adjacent gcds separately.
The matrix product for the three consecutive digits $l,d,r$ has all
entries in the ideal $(d,lr)$: modulo $d$ only the product through
the lower-left matrix unit remains. By C2's norm argument its
content divides $z$; at the endpoints the first test is the two-digit
version. For the second test, expanding $P$ gives
$$
P(I)=d_v P(d_1,\dots,d_{v-1})P(d_{v+1},\dots,d_n)
+d_{v-1}d_{v+1}P(d_1,\dots,d_{v-2})P(d_{v+2},\dots,d_n).
$$
Indeed $P(J)/\prod_{x\in J}x$ is the sum, over independent subsets
of the path on $J$, of the products of the reciprocals at selected
positions (immediate by the two-term continuant recurrence). Separate
the choices at $v$. For a prime valuation write $D=\nu(d_v)$,
$R=\nu(d_{v-1}d_{v+1})$, $Z=\nu(z)$. We need consider only $D>Z$,
when the first test gives $R\le Z$. Since $zP(I)=H\prod d_i$,
$\nu(P(I))\ge D+R-Z$ and the first summand has valuation at least
$D\ge D+R-Z$. Thus the product of the two remote continuants has
valuation at least $D-Z$, as claimed.

In particular at $n=5$ (both $L=7,8$), write
$I=(c,d,e,b,w)$ with local digit letters unrelated to the field
parameters, $F_0=cd+c+d$, $K_0=bw+b+w$. Then the following split is
integral **term by term**:
$$
Hcw=\frac{zF_0 K_0}{db}+\frac{z(c+1)(w+1)}{e}.
$$
The second term is integral by the middle-vertex test, the first
by subtraction. Also $d\mid zK_0$, $b\mid z F_0$.

## C4 — PROVED. Cumulative left payments, with no future digits

Run finite division on the **inner** rational lift as follows. Write
$\left(\begin{smallmatrix}X&Y\\P&Q\end{smallmatrix}\right)
=\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)\prod_I M(d)$,
$\mu=(X,P)$, $x=X/\mu$, $h_*=P/\mu$. Use the input
$(x,h_*-x)$, so the canonical digits are $I$ (last two unequal as
in C1). In C4–C5 only, index these factors from $1$ and put
$E_t=e_1\cdots e_t$, $m_t=\ell_1\cdots\ell_t$, $P_t=P(d_1,\ldots,d_t)$.
Thus $m_n=\mu$, $H E_n=z h_*$ by C3 and $E_0=m_0=P_0=1$.
Then
$$
\boxed{\quad e_1 e_2\mid z,\qquad
E_{t-2}e_t\mid zP_{t-2}\quad(2\le t\le n).\quad}
$$
In particular $e_t$ is controlled solely from the left:
$e_t\mid z P_{t-2}$, $e_t< H m_{t-2}$. The latter follows from
$P_{t-2}/\prod_{j\le t-2}d_j < H/z$ by strict growth of the
independent-set sum.

Proof: the content of the inner matrix divides $z$ by C2 since
it divides every entry of the full matrix (the extra left shear
is unimodular). Thus $(m_{t-1},E_n/E_{t-1})\mid z$ by the same
primitive basis proof. For $r=t-2$, let $(U,V)$ be the coprime pair
*after* $r$ digits; $V$ here is a scalar. The inverse matrix with
the initial shear included gives
$$
E_r V=|P_r x-X_r h_*|,\qquad e_t\mid\ell_{t-1}V .
$$
Hence $e_t\mid z V$ by the cut. Therefore $E_r e_t$ divides both
$z(P_r x-X_r h_*)$ and $z h_*=H E_n$, so divides $zP_r$ by
$(x,h_*)=1$. Also $e_1\mid x$ implies $(e_1,h_*)=1$; any prime
of $e_1$ occurs in $e_1e_2$ to at most its valuation in $z h_*$,
hence in $z$. The remaining primes are covered by $e_2\mid z$.

## C5 — PROVED. A half-list multiplier obstruction, uniform in length

Use the inner notation of C4. Write $n=2l+1$, $w=d_n$,
$g=(H,z)$, $T=\prod_{j=1}^n d_j$ and define the explicit prefix
quantity
$$
J=\gcd(z,d_1d_2)\prod_{t=3}^{l+1}(d_t,zP_{t-2}).
$$
Here $J$ uses $z$ but no digits past the first $l+1$. If desired one
can test all $z=H-f$ with $0<f<n$ by NB13. Every distinguished word
must satisfy
$$
\boxed{\quad
\frac{d_1\cdots d_{l+1}}{d_{l+2}\cdots d_{2l}}
< 2g^2 J^2
\begin{cases}u & L\text{ odd},\\
(r/a)b_1 & L\text{ even}.
\end{cases}\quad} \tag{1}
$$
In particular, if $d_{2l}\le R d_1$ and $J=1$, a necessary condition
is $d_1^2<2g^2 u R^{l-1}$ in odd length, or
$d_1<2g^2(1+1/a) R^{l-1}$ in even length. This gives uniform
exclusions when the early digits avoid the indicated divisors and
the later ones, **excluding the very last inner digit**, have
moderate spread. No estimate of this type here is unconditional in
$J$ or the spread.

Proof. Return to full $A,B,C,D,m,p,h,F$ as in C1. Write
$U=A+r C$, $\delta=|A-r C|$, $y=(B+r D)/U>0$,
$s=b_i\ge w$. By `r04/A-global` C4,
$$
U(s+y)=\begin{cases}z\sqrt u\, U/\delta&L\text{ odd},\\
z\,U/\delta&L\text{ even}.\end{cases}
$$
The assumptions are those of C1. In odd length $A=aP$, $C=X$,
$A>rC$, so $\mu\mid m$ and
$$m^2 F=U\delta<2a Pz\sqrt u/w<2u H^2 T/w.$$
Also $(H/g)^2\mid F$. Indeed $H=j$, $2H\mid z(q+2)$ by NB13,
and $p/h=H(q+4)/c$ with $c^2 u=(q+2)^2-4$. At every odd prime
dividing $H/g$, $c$ is a unit. If $H/g$ is even, then $z/g$ is
odd, $4\mid q+2$, so $\nu_2(c)\le1=\nu_2(q+4)$. Thus
$H/g\mid p$ and the square divides both terms defining $F$.
Consequently $\mu^2<2u g^2 T/w$.

In even length let $B_*=b_1$, so $A=a(B_*P+X)$, $C=B_*P$,
$A<rC$, $H=a$. Then $\mu\mid m$, $a\mid(m/\mu)p$ and
$m^2 F<2r B_* Pz/w=2r B_* a T/w$.
Since $(a,p)=e_0$ in *full* division divides $zh=E$ and is
coprime to $h$, it divides $g$. Thus $m\ge\mu a/g$, giving
$\mu^2<2(r/a)B_* g^2 T/w$.
Finally $\mu\ge m_{l+1}\ge(d_1\cdots d_{l+1})/J$ by C4.
Squaring and cancelling proves (1).

## C6 — PROVED. A second integer gap, two digits before the endpoint

This gives a much stronger bound on the cumulative multipliers than
using only the size of the full Pell denominator. Use the NB19 C1
inner notation, in particular
$$
(B,v,K)=(0,u,a^2)\quad(L\text{ odd}),\qquad
(B,v,K)=(b_1,1,k b_1^2)\quad(L\text{ even}).
$$
Put $d=d_{n-2}, b=d_{n-1},w=d_n$, $F_0=P_{n-3}$,
$P_*=P_{n-2}$, $G=B P_*+X_{n-2}$, $R=z F_0/b$.
Here $R$ is a positive **integer** by C3. Define
$$
D_*=K P_*^2-vH^2G^2,\qquad
I_*=F_0 D_*-2v H G R .
$$
Then
$$
\boxed{\quad 1\le I_*<
\frac{v R^2}{F_0}+\frac{2vH(B+1)R P_*}{w^2} .\quad} \tag{2}
$$
In particular, the last two digits cannot both be too large compared
to the preceding continuants.

Proof. Since $n-2$ is odd, the determinant at this prefix gives
$X_n P_*-X_{n-2}P_n=w\prod_{t\le n-2}d_t$
by multiplying the last two matrices. Thus the inner parameter
$\lambda=H(B+X_n/P_n)$ in NB19 C1 satisfies
$$
\lambda=\frac{H G}{P_*}+\frac{z}{bP_*}
       =\frac{H G}{P_*}+\frac{R}{F_0 P_*}.
$$
For $S=sP_n+Q_n$, $s=b_i\ge w$, that result gives
$K-v\lambda^2=2vz\lambda/S$. Its hypotheses (an ordered `H1`
word with integral nonsquare $k$) were checked in C1. Consequently
$$
I_*=\frac{vR^2}{F_0}+\frac{2vz\lambda F_0 P_*^2}{S}.
$$
Both terms are positive and $I_*$ is integral. Use
$\lambda<H(B+1)$, $S>w^2 b P_*$ and $z F_0=b R$ for (2).

In particular
$$
b<\max\left\{\sqrt{2v}\,z\sqrt{F_0},
\left(4vH(B+1)z F_0 P_*\right)^{1/3}\right\}.
$$
Otherwise each summand is at most $1/2$, using $w\ge b$.
This bound needs **no** coprimality or spread assumption.

## C7 — PROVED. The necessary sixth-power payment

Let $x_0=d_1$ (a digit here, not a complete quotient),
$\gamma=(b,w)$, $W=\max(1,E_{n-2}/\gamma)$, $\rho=H/z$.
Then every remaining genuine `H1` word satisfies
$$
\boxed{
\begin{aligned}
F_0 &< 4n^4 W^6\big[1+4n^2\rho^2(1+1/d)\big] &&(L\ {\rm odd}),\\
F_0 &< 4g^4 x_0^4 W^6\big[1+4g^2(1+1/a)\rho^2(1+1/d)\big]
&& (L\ {\rm even}).
\end{aligned}} \tag{3}
$$
Here $F_0\ge\prod_{t=1}^{n-3}d_t$, $g=(H,z)<n$, and
$\rho\le 1+n/x_0$. In particular a small complementary product is
excluded regardless of how fast the remaining digits grow.

Proof. Put $U_0=u$ in odd length and $U_0=(r/a)B$ in even length.
The penultimate rational pair is the reduction of $b(w+1)/w$,
so $\ell_{n-1}=\gamma$ and $\ell_n=1$. Thus $\mu=T_*\gamma/E_{n-2}$
where $T_*=\prod_{j\le n-2}d_j$. From C5,
$\mu^2<2g^2 U_0 T_* b$. This gives
$$
R=\frac{z F_0}{b} <
\frac{2g^2 U_0 z F_0 W^2}{T_*}
<\frac{2g^2 U_0 H W^2}{d},
$$
since $dF_0/T_*<H/z$. Substitution in (2) with
$P_*<(d+1)F_0$ gives
$$
F_0 <4v g^4 U_0^2 (H/d)^2 W^4
\big[1+4g^2 U_0(B+1)\rho^2(1+1/d)W^2\big].
$$
In odd length, $d>H\sqrt u$, $B=0$, $u g^2<n^2$ by NB13
($g\mid H-z$). In even length, $U_0 H/d=rB/d<x_0$,
$U_0(B+1)\le(1+1/a)x_0^2$ by $B+1\le x_0$.
Indeed equal adjacent full digits at $B,d_1$ would make their
content at least $B\ge H>z$. Also $r<B$ since the good case is
excluded, as checked in `r06/test1` C5. Finally, the inner digits
strictly increase by C1's content test, giving
$$\rho\le\prod_{t=1}^n(1+1/d_t)
\le\prod_{t=0}^{n-1}(1+1/(x_0+t))=1+n/x_0.$$
These estimates prove (3).

## C8 — COMPUTED with proof of finite coverage. A length-uniform exclusion

Combining C7 with the finite certificate below, on the distinguished
branch one necessarily has
$$
\boxed{\qquad E_{n-2}>\gcd(d_{n-1},d_n)\qquad}
$$
for **every odd $L\ge7$ and every even $L\ge12$**. Thus C4 gives the
purely divisibility-based exclusion if
$$
\gcd(z,d_1 d_2)\prod_{t=3}^{n-2}\gcd(d_t,z P_{t-2})\le
\gcd(d_{n-1},d_n).
$$
In particular a completely uncancelled inner rational division up
to the last pair ($e_1=\cdots=e_{n-2}=1$) is impossible in these
lengths. This is an exclusion of a family, **not** a closure of
either parity. Even $L=8,10$ are not asserted in this corollary.

Suppose $W=1$. Write $x=x_0$. The following elementary comparisons
leave only a bounded set of initial data:

* $n\ge21$: in either parity (3) gives $F_0/x^4<100 n^8$ since
  $a,x\ge2$, $\rho\le1+n/x\le n$, $1+1/d\le 3/2$. But the first
  four factors are at least $x$ each and $d_j\ge j$ thereafter, so
  $F_0/x^4\ge(n-3)!/24>100 n^8$. At $21$ this reads
  $266765571072000>3782285936100$, and induction uses
  $n-2>((n+1)/n)^8$ for $n\ge21$.
* $5\le n\le19$, odd $L$: $x\ge1000$ for $n=5$, or $x\ge200$
  for $n\ge7$, is impossible. Indeed $\rho\le 11/10$,
  $1+1/d\le 101/100$, so $x^{n-3}\le F_0<24n^6$.
  Compare $1000^2>24\cdot5^6$ and $200^4>24\cdot7^6$;
  each increment of $n$ multiplies the left by at least $200$
  and the right by less than $4$.
* $11\le n\le19$, even $L$: $x\ge200$ would similarly imply
  $x^{n-7}<36n^6$ using $1+1/a\le3/2$, impossible already at $11$.
* $n=9$, even $L$: if $a\ge200$, then $x\ge a$, $\rho\le209/200$,
  $1+1/a,1+1/d\le201/200$. Thus $x^2<25g^6$ by (3), so
  $a<5g^3$ for some divisor $g\le8$ of $a$.

`python -B certificate.py` from this folder checked **7,356 odd-length**
and **1,359,831 even-length** non-good starting radicands (counted
separately by parity). No tested $H T/P_n$ was integral. Odd length
uses $k=u j^2$, $1<u<n^2$ squarefree by NB13, $k<x^2$.
The bounds are $k<1000^2$ at $n=5$ and $k<200^2$ thereafter.
Even length uses every $2\le a<200$ for $n=9,11,\ldots,19$ and also
every additional $a$ allowed by the divisor test for $n=9$.
There is no non-good case at $a=1$. The exact update for
$(X+Y\sqrt k)/D$ uses $b=(X+\lfloor\sqrt{kY^2}\rfloor)\mathbin{\rm div}D$,
and rationalization (the conjugate is negative, so the displayed
denominator in the code stays positive). The sole early stop uses
that the partial defect $H-H T/P$ gains **strictly less** than
$H/b$ per remaining step: normalized continuants $P/T$ increase
from $1$ by their value two indices earlier divided by the next
digit, and digits are nondecreasing. Thus if the final defect is
strictly less than $1$ it cannot be a positive integer. No bound
on the size of $q$, on future digits or on the field conductor
is used.

## C9 — COMPUTED. Direct tests of the proposed rational lemma

`python -B scan.py 1000000` tests every $q\le10^6$, $1\le j<c$,
excluding $c\mid jq$ and the good radicands. It counts the indicated
parity only when the ray starts with $a$, has length at least five,
and satisfies complementary divisibility. The counts, in the order
**upper, lower**, are

| ray | hypotheses met | $m\le 2(a+1)h$ | passed all C2 cuts | smallest $m/(2(a+1)h)$ |
|---|---:|---:|---:|---:|
| upper | 312 | 0 | 0 | $605925892/261$ at $(q,j)=(841,24)$ |
| lower | 10889 | 0 | 104 | $54351/124$ at $(177500,3)$ |

The sieve computes the square root of the largest square part for
each $N\le10^6+4$: for $d^2\mid N$ update with
$d\,\mathrm{root}(N/d^2)$ in increasing order of $N$ at fixed $d$.
Every prime divisor of the square part is processed, and skipped
$d$ are nonsquarefree composites. More explicitly, once the largest
prime present in the root has been processed, every smaller needed
prime is already accounted for, and repeated factors of the largest
prime have been accounted for at smaller $N$. A later update cannot
lose this property. The squarefree parts of $q,q+4$ can only share
the prime $2$, handled separately. It is safe to skip $c<5$ or
$h<5$: $h\le c$ and the positive denominators strictly decrease.

`python -B scan.py units 5000 45` also tested powers $1,\ldots,45$
of the listed positive norm-one units for
$u=2,3,5,6,7,10,11,13,15,17,19,21$, $j\le5000$, $j<c$.
The recurrence multiplies $(X+c\sqrt u)/2$ by the specified unit
and checks $X^2-u c^2=4$; $q=X-2$. No claim of primitivity is
needed. Among 2,424,141 eligible $(q,j)$, **zero** violations:
the multiplier product was stopped early only once already above
$10000\cdot 2(a+1)h$. Four lower and no upper examples met the
hypotheses within this larger cutoff. The smallest ratio was
$148918560/261287$ at $(914941500,339)$, and all four failed C2.

## C10 — DEAD_END. Cancellation alone cannot prove the barrier

These two explicit rational inputs satisfy complementary divisibility,
all no-crossing cuts and even the content obstruction, while failing
the proposed multiplier bound by a large factor. They have the right
sign relative to $r$, but **not** the Pell divisibility $F\mid4k$:

| parity | $k$ | $p,h$ | digits | $m,E$ | $p^2-kh^2$ |
|---|---:|---|---|---|---:|
| upper | 32 | $264180,45683$ | $5,6,15,28,37,51$ | $120,198135$ | $3009104752$ |
| lower | 23 | $309863,66045$ | $4,5,6,15,28,37,51$ | $480,198135$ | $-4309587806$ |

Direct matrix multiplication gives content $3=z$ in both cases,
where $j=4$ in the upper case. Both are non-good radicands. Thus
these are **not counterexamples** to the proposed lemma; rather they
rule out deriving it from the denominator descent, divisibility,
content, and first-digit and sign constraints alone.

## C11 — CONJECTURED. What remains

The original rational assertion $m>2(a+1)h$ under all the proposed
hypotheses, including the Pell constraint, remains open here. C5–C8
instead use the weaker necessary approximation and, essentially, the
integer next-column equation. I have no contradiction when the early
complementary product is large: (3) imposes a lower bound on it, but
the prefix divisibilities of C4 do not give a comparably small upper
bound. Neither `R1.H1` nor the full conjecture is resolved.

## C12 — PROVED. Sharper fourth-power bound by a primitive gap

The last-pair method of C6–C7 improves by reducing the rational
correction **before** clearing the linear term. With
$\sigma=(b,z)$, $T_*=\prod_{j\le n-2} d_j$, $x=d_1$, and other
notation as in C6–C7,
$$
\boxed{\quad
1<\frac{v z^2}{b\sigma}
+\frac{2vH(B+1) z P_*}{\sigma w^2},\qquad
\sigma T_*<
\begin{cases}
10 x^2 n^4 W^4& L\text{ odd},\\
10 x^5 n^4 W^4& L\text{ even}.
\end{cases}\quad} \tag{4}
$$
Indeed $I'=(bD_*-2vH G z)/\sigma$ is a positive integer by C6's
identity for $\lambda$:
$$
I'=\frac{v z^2}{b\sigma}+
\frac{2vz\lambda b P_*^2}{\sigma S}.
$$
This uses neither the vertex test nor $R$ integrality. As before,
$S>w^2 bP_*$ gives the strict upper bound. Then
$b>T_*/(2g^2 U_0 W^2)$ and $P_*<(H/z)T_*$ yield
$$
\sigma T_*<
2v z^2 g^2 U_0 W^2 +8v H^2(B+1)g^4 U_0^2 W^4 .
$$
For odd length use $u H^2<x^2$, $u g^2<n^2$; for even length
use $H U_0=r B<x^2$, $B+1\le x$, $H\le x$, $g<n$.
This proves (4). In particular $b$ itself satisfies the
unconditional bound
$$b<\max\left\{2v z^2/\sigma,\sqrt{4v H(B+1) z P_*/\sigma}\right\}.$$
Both (2) and (3) were given first to display the remote-continuant
argument, but (4) has a smaller exponent and a shorter proof.

## C13 — PROVED. The primitive integer gap at every inner cut

In C12 the lower bound $1$ may in fact be replaced by
$(P_*,HG)$. Here is an all-cut version. Write $h_\lambda$ for the
reduced denominator of $\lambda$. For $1\le t<n$ set
$$
G_t=B P_t+X_t,\qquad
\theta_t=\lambda P_t-HG_t,\qquad
q_t=h_\lambda/(h_\lambda,P_t).
$$
Then
$$
\boxed{\quad
(P_t,H G_t)\le q_t\left(v\theta_t^2+
\frac{2vz\lambda P_t^2}{S}\right)
< q_t\left(\frac{vH^2}{d_{t+1}^2}
+\frac{2vH(B+1)zP_t^2}{wP_n}\right).
\quad}
$$
The middle term is a positive integral multiple of the leftmost
gcd: expand it using the norm equation as
$$
q_t(K P_t^2-vH^2G_t^2)-2vH G_t(q_t\theta_t).
$$
Here $q_t$ is exactly the reduced denominator of $\theta_t$.
For the upper bound let $(U,V)^t$ be the first column of the
remaining digit product (the superscript denotes transpose). By
the determinant of the prefix,
$$
|\theta_t|=\frac{H V\prod_{j\le t} d_j}{P_t U+Q_t V}
<\frac{H}{d_{t+1}},
$$
since $U\ge d_{t+1}V$, $V>0$, $P_t>\prod_{j\le t}d_j$.
Use $\lambda<H(B+1)$ and $S>wP_n$ for the second term.
At $t=n-2$ one has $\theta_t=z/b$, $q_t=b/\sigma$, recovering
the claimed strengthening. In particular one can multiply the
left side $\sigma T_*$ of (4) by $(P_*,HG)$.

## C14 — PROVED. The proposed rational barrier with a large prime factor

Return to **full** division as in C1, using precisely the hypotheses
of the proposed first lemma, in particular $i\ge5$ of the indicated
parity, $b_0=a$, non-good $k$, and complementary divisibility. Define
$$
(N,J)=
\begin{cases}
(h,1)&i\text{ odd (lower)},\\
(p/(p,j),j/(p,j))&i\text{ even (upper)}.
\end{cases}
$$
Here the outer parentheses denote a pair, the inner ones gcds.
Then $\gcd(N,J)=1$, $z=J E/N$ is integral, and $N\ge h$:
indeed in the upper case $N\ge p/j>h\sqrt u$.
If $N$ has a prime divisor at least $h$, then
$$
\boxed{\qquad m>2(a+1)h.\qquad}
$$
This part requires **no** actual irrational orbit, next digit, or
content constraint. In particular it proves the proposed lemma on
every lower ray of prime reduced denominator and every upper ray
with $p/(p,j)$ prime.

Write $L_0=\ell_{i-2}$, $e=e_{i-2}$, $H'=H_{i-2}$,
$E'=E_{i-2}=\prod_{t<i-2} e_t$ in the zero-based notation of C2.
The penultimate and terminal steps give the exact identities
$$
H_{i-1}=1,\quad b_{i-1}=L_0 H',\quad
E=E' e L_0 H',\quad m=L_0\prod_{t<i-2}\ell_t .
$$
Since $e_t H_{t+1}<H_t$ at every nonterminal step,
$E'H'<h$, $E'e<h$, $1\le e<H'$ and $(e,H')=1$.
Also $z<a$ in the lower case and $z<j$ in the upper case:
$z=P/C$ or $jP/A$, and respectively $aC>P$ or $A>P$
by the positive continuant recurrence for $i\ge5$ (these use
only the digits). Thus $E<(a+1)h$ in either case.

If $\pi\ge h$ is prime and divides $N$, then $\pi\mid E$ by
coprimality, so $\pi\mid L_0$ by the strict inequalities above.
The nondecreasing rational digits yield
$$
\frac{m}{h}\ \ge\ \frac{a^{i-2}L_0}{h E'}
=\frac{a^{i-2}L_0^2 e H'}{h E}
>\frac{2a^{i-2}}{a+1}\left(\frac{L_0}{h}\right)^2 .
$$
For $a\ge3$, $a^3>(a+1)^2$, so $L_0\ge h$ suffices.
At $a=2$ the same comparison holds for $i\ge6$, while for
$i=5$ the lower case has the stronger $E<a h$, giving $m/h>2a^2$.
There is no non-good $a=1$.

## C15 — PROVED. A prime-power exclusion on both distinguished rays

For a genuine distinguished word the complementary target $N$ in
C14 must have **at least two distinct prime factors**. More precisely,
$$
\boxed{\quad N/(N,E')=r_1r_2,\qquad
(r_1,r_2)=1,\qquad r_1\mid e,\quad r_2\mid H',\qquad
\min(r_1,r_2)>N/h .\quad} \tag{5}
$$
In particular each of these coprime factors is at least two.

Indeed $L_0\mid(m_{i-1},E^{i-1})$ because $E^{i-1}=b_{i-1}=L_0 H'$.
The no-crossing rule C2 implies $L_0\mid z$. Cancelling $L_0$ from
$Nz=J E'e L_0 H'$ and using $(N,J)=1$ gives $N\mid E'eH'$.
As $(e,H')=1$ this gives the coprime split in (5). Now
$$
N/r_1=(N,E')r_2\le E'H'<h,\qquad
N/r_2=(N,E')r_1\le E'e<h.
$$
This proves both strict bounds. Equivalently, if $N$ were a prime
power, it would divide either $E'e$ or $E'H'$, both smaller than
$h\le N$.

There is a further exact refinement. Writing $e=\alpha r_1$ and
$H'=\beta r_2$ for the two factors in (5) yields
$$
\frac zJ=\frac{E'}{(N,E')} L_0\alpha\beta,\qquad
r_1\ge\frac{J b_{i-2}}{z},\qquad
r_2\ge\frac{J b_{i-1}}{z}.
$$
The identity follows by cancelling $(N,E')r_1r_2=N$; the inequalities
use $b_{i-2}=L_0 e$, $b_{i-1}=L_0 H'$. In particular the gcd of
these two digits divides $z/J$.

In field notation this excludes distinguished even $L$ when
$c/\gcd(c,jq)$ is a prime power, and distinguished odd $L$ when
$(q+4)/\gcd(c,q+4)$ is a prime power. The first expression is
the reduced denominator of $jq/c$. The second is the reduced
numerator of $(p/h)/j=(q+4)/c$, since $p,h$ are coprime. Neither
criterion requires $c$ itself to be a prime power. The upper split
in (5) even requires both factors to exceed $\sqrt u$ by
$N/h\ge p/(jh)>\sqrt u$.

## C16 — PROVED. A unified terminal-digit exclusion

Write $\delta=\gcd(q,4)$ and factor the coprime integers
$$
q/\delta=A_0^2 s_0,\qquad (q+4)/\delta=B_0^2 t_0,
$$
with $s_0,t_0$ squarefree. Then $c=\delta A_0 B_0$ and
$u=s_0 t_0$. The complementary target of C14–C15 is exactly
$$
N=\begin{cases}
B_0/\gcd(j,B_0)& L\text{ even},\\
B_0 t_0 & L\text{ odd}.
\end{cases}
$$
This follows by cancelling the reduced fractions at the end of C15
using $\gcd(A_0 s_0,B_0 t_0)=1$. Consequently:

1. **All distinguished lengths in R1.H1** are excluded when
   $(q+4)/\gcd(q,4)$ is a prime power, including powers of $2$.
   No assumption on square factors in $q/\delta$ is necessary.
2. More generally even $L$ is excluded if $B_0$ has at most one
   prime divisor. Odd $L$ requires $B_0>J^2 s_0$, since (5) gives
   $N>(N/h)^2>J^2 u$. It also requires two coprime divisors of
   $B_0t_0$ each exceeding $J\sqrt{s_0 t_0}$ (where $J=j/(p,j)$).
3. Thus **both parities** are excluded when $B_0$ has at most one
   prime divisor and either $B_0\le s_0$ or $t_0\le s_0$. In the
   second case one of any two coprime divisors of $B_0t_0$ is at
   most $t_0\le\sqrt{s_0t_0}$.

For the odd case $N/h=Jp/(jh)>J\sqrt u$, as used here.
These conclusions concern only the distinguished branch; the
non-distinguished divisors have not been excluded.

## C17 — COMPUTED with proof of finite coverage. Beyond prime powers

For **odd $L\ge11$ and even $L\ge16$**, the complementary target $N$
of C14 must have at least three prime factors counted with
multiplicity, and at least two distinct ones. In fact
$$
\boxed{\qquad (N,E')>1\qquad}
$$
in the full notation of C14. This matters even for non-semiprimes:
an earlier complementary factor must consume some part of $N$
*before* the final two coprime factors in C15.

Suppose $(N,E')=1$. The exact refinement in C15 gives $E'\le z/J$.
The inner $E_{n-2}$ divides the full $E'$: the inner list is a
suffix of the full rational word, and the coprime pair at each
position is uniquely determined by the remaining digits, read
backwards from the terminal integer. Thus $W\le H$. For a
semiprime $N$ the assumption $(N,E')=1$ is automatic by (5):
both complementary factors there exceed $1$.

With $x=d_1$, (4) and $W\le H$ give
$$
\prod_{j=1}^{n-2}d_j <
\begin{cases}
10 x^6 n^4/u^2& (L\text{ odd},\ n\ge9),\\
10 x^9 n^4& (L\text{ even},\ n\ge13).
\end{cases}
$$
For $n\ge17$ the product divided by $x^9$ is at least
$(n-2)!/9!>10 n^4$ (at $17$, $3603600>835210$; induction uses
$n-1>((n+1)/n)^4$). For odd $L$ and $n=11,13,15$,
$x^{n-8}<10n^4$ gives $x<200$; for even $L$ and $n=15$,
$x^4<10\cdot15^4$ also gives $x<200$. These cases were checked
in C8: its finite checks do not test or assume $W=1$.

The two extra ranges are odd $L$, $n=9$, $x<65610/u^2$, and
even $L$, $n=13$, $x^2<285610$, hence $a<535$. The command
`python -B certificate.py semiprime` checked the exact necessary
condition $P_n\mid H T$ in these ranges with no hits: **18,304**
odd-length non-good cases ($u<81$, $k u^4<65610^2$) and **277,530**
even-length non-good cases ($a<535$). The proof of the common
test and early stop is in C8.
