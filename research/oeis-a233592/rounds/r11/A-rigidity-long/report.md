# A-rigidity-long — terminal remainders

I use `oeis-a233592.R2.H2.R1.H2.R1.lean` for the register convention
and `oeis-a233592.R2.H2.R1.H2.R1.H1.lean` for the comparison.
NB6–8 and NB20 already treat genuine length-four tails. My question
here is about the integer terminal test **before** assuming an integral
radicand. In particular a word passing that test need not be a genuine
orbit of an integer radicand.

## C1 — PROVED: integral remainder at every length

For any positive word of length $n\ge3$ write $e,t$ for its last
two digits and $(U,V_0,V,W_0)$ for $(A,B,C,D)$ after $n-2$ steps.
Put

$$
 X=U+V_0,\quad Y=V+W_0,\quad
 H=|XV-YU|,\quad K_0=XV+YU,\quad N=2XYe,\quad L=N+K_0 .
$$

$U,V,X,Y$ are positive after at least one step by the recurrence;
$H$ is the product of the first $n-2$ digits since a step multiplies
the signed determinant by minus its digit. In particular $H>0$.
The terminal registers are

$$
 A=(Xe+U)t,\quad B=Xe,\quad C=(Ye+V)t,\quad D=Ye .
$$

Thus $AD+BC+2BD=e(Lt+N)$ and
$L^2-H^2=4XY(Xe+U)(Ye+V)$. Hence for $x=2h$ the terminal
equation, even allowing any integer $x>t$, is exactly

$$
 N(Lt+N)x=(L^2-H^2)t^2.
$$

Write $t=cp,\ N=cq,\ c=\gcd(t,N)$. Then $p,q$ are coprime
positive integers; $q(Lp+q)$ is coprime to $p$, so the equation
forces $p^2\mid x$. Writing $z=x/p^2$ gives

$$
 L^2=H^2+qz(Lp+q),\quad r=L-pqz,\qquad
 r^2-H^2=qz(q-pr),\qquad r\equiv K_0\pmod q.
$$

Indeed $Lr=H^2+q^2z>0$ gives positivity and the remainder equation
by substitution. Thus $r=H$ iff $t=N/H$; $r>H$ implies $q>pr$;
$r<H$ implies $q<pr$. In the three-digit case $H=a$,
$N/H=2(a+1)e,\ K_0/H=2a+1$; dividing $L,N,H$ first by $H$
recovers the exact upstream normalization (and uses a different
coprime pair). In general any common factor of $N,K_0,H$ can
likewise be removed *before* taking the coprime pair.

## C2 — DEAD END: the upstream squeeze does not force the same endpoint

For four digits $(a,b,e,t)$ one has $H=ab$, $X=(a+1)b+a$,
$Y=a(b+1)$, $K_0/H=2X+1$, $N/H=2X(b+1)e/b$. The last ratio
can be nonintegral. Even when integral, the lower scale is now
of order $Xb$ rather than $X^2$ for small $e$ and large $a$.
For $(8,8,15,50)$ we have $H=64,\ X=80$, and after dividing
first by $H$ the data are

$$
 N'=2700,\quad K'=161,\quad L'=2861,\quad p'=1,\quad
 q'=54,\quad x=z'=52,\quad r'=53 .
$$

Consequently $r'^2-1=54\cdot52(54-53)$,
$r'\equiv161\bmod54$, $q'+r'\le161$, and
$N'<p'r'^2$. These are compatible, not contradictory as at
length three. The word is monotone, $x>t$ is even, and the
terminal gap is strict: $A-C=(Xe+U-Ye-V)t=6400>2D=2160$.
This is not a counterexample to H2: the radicand divisibility
is separate (the fraction $A(A+2B)/(C(C+2D))=225/182$ has
denominator $182>8^2$). Exact arithmetic verification appears below.

## C3 — PROVED: a second remainder and a uniform last-digit gap

Assume $n\ge4$ and monotonicity; put $b=d_{n-3}$, so $b\le e\le t$.
Use the normalized rationals

$$
 K=K_0/H,\quad P=2XY/H,\quad M=2UV/H,\quad F=K-M,\quad
 T=eP,\quad y=T/t,\quad R=r/H,\quad
 g=x-t\ge1,\quad u=g+1 .
$$

They satisfy $PM=K^2-1$, $P=K+F+2V_0W_0/H$.
In particular $K>1$. Write $(I,J,I',J')$ for the four registers
before $b$, and $H_0=H/b$; put

$$
 P_0=2(I+J)(I'+J')/H_0,\quad E=2II'/H_0.
$$

Then $F=((I+J)I'+(I'+J')I)/H_0$,
$M=bP_0,\ K=bP_0+F,\ P=K+F+E/b$.
Here $F>1$ by comparing the positive summands in its numerator
with their absolute difference $H_0$. Also $I\ge J,\ I'\ge J'$
by the last register step (there is at least one); thus
$P_0\le 2F$ and $K\le(2b+1)F$.

The two remainders are

$$
 R=K-gy,\qquad S=R+t(R-y).
$$

Indeed $pqz=Nx/t$ in C1, so $r/H=K+T-xy=K-gy$.
By C1, $R^2-1=xy(y-R)$, or equivalently
$(K+T-R)^2=x((K+T)R-1)$. In particular
$R/y=1-(R/y)^2/x+1/(xy^2)>1-1/x$ if $R\le y$,
and the same inequality is immediate otherwise. Therefore

$$
 t=eP(g+R/y)/K> e(1+F/K)(u-1/x)\ \ge\ ue ,
$$

since $ux-1\ge2b+1$ by $x\ge e+1$. In particular
$x\ge u(e+1)$. This does not use a radicand, parity or the gap
$A>C+2D$.

Expanding using the equation for $R$ gives

$$
 1=K(R-y)+Sy,\qquad S=uK-Mt/e,\qquad
 (K-S)^2-g^2=x(KS-u).
$$

For the first identity subtract $1$ on the right to get
$R^2-1+xy(R-y)$. It gives $S=uK-(K^2-1)/y$ and hence
the second. In the third identity the left minus the right equals
$-(x+gt)(R^2-1+xy(R-y))$. Both remainders are positive:
$R>0$ by C1; if $R\ge y$ use the definition of $S$, otherwise
use $Sy=1+K(y-R)$. The third identity is a monic quadratic
after clearing $K$'s denominator: for $d=\operatorname{den}K$,
$dS$ is a rational root of

$$
 Z^2-(x+2)dK Z+(dK)^2+d^2(x+gt)=0 .
$$

It is integral, since a reduced denominator must divide the squared
numerator. Similarly $vR$ is integral for $v=\operatorname{den}(K+T)$
using the equation with $K+T$. This echoes the integral-ray
device of NB20 (r06 test3 C2, C9), but applies directly to the
abstract word. One also has $d\mid H_0,\ v\mid bH_0$ by the
prefix formulas.

## C4 — PROVED: effective finite fibres with **three free digits**

Fix any nonempty positive nondecreasing prefix and append $b,e,t$
in nondecreasing order. Among words satisfying the integer terminal
equation with $x>t$, **only finitely many have $R\ne1$**. This is
before any radicand condition, and includes both unit and nonunit
possibilities. It is a different parameterization from NB22's
bounded contact data. Here only the actual prefix is fixed; no
denominator associated to the free digits is assumed bounded.

For the proof, put $s=H_0,\ B_*=sP_0,\ f=sF$ (fixed positive
integers), $\kappa=sK=bB_*+f$, $j=sS$, and $w=bsR$.
By C3 these last three are integers. Also the first-column registers
$I,I'$ before $b$ are at least $s$: this follows by induction
starting after the first digit, since a step multiplies each by
at least its digit. Thus $F>2s$ (at least one of $J,J'$ is
positive), $B_*\ge 2s^2$, and $K>2bs$. In particular $KR>2$.

We use an elementary polynomial test repeatedly: a rational
function $N(z)/D(z)$ over the rationals which is not a polynomial
takes integer values on only finitely many $z\in(1/s)\mathbb Z$.
Indeed divide it into a polynomial plus a proper fraction. The
polynomial values lie in a lattice $(1/h)\mathbb Z$ for a fixed
positive integer $h$ by clearing denominators including powers of
$s$. For sufficiently large $|z|$ the proper fraction is nonzero
of absolute value $<1/h$, impossible. The bounds are effective:
for a polynomial of degree $m$ with leading coefficient $a$ and
sum $B$ of absolute lower coefficients, $|z|>1+2B/|a|$ gives
absolute value between $|az^m|/2$ and $2|az^m|$ by the triangle
inequality. Use this for numerator and denominator and then their
degree gap. This test is needed only for polynomials of bounded
small degree.

### Two finite cases

Put $W=KS-u$. Then

$$
 W=(K^2-1)(1-R/y),\qquad
 xW=(K-S)^2-g^2,\qquad e=\frac{(K-F)t}{uK-S}.
$$

The first identity follows from C3 and $K=R+gy$; the third
denominator is $Mt/e>0$. Therefore $W\ne0$ whenever $R\ne1$.
Both $S$ and $W$ lie in fixed lattices $(1/s)\mathbb Z$ and
$(1/s^2)\mathbb Z$.

* **Fixed $S,u$.** By the second identity, $x$ is a rational
  function of $K$ with denominator $KS-u$. At $K=u/S$ the
  numerator times $S^2$ is $(S^2-1)(S^2-u^2)$, nonzero unless
  $S=1$ or $S=u$ since both are positive. In the first exception
  $x=K+u-2,\ t=K-1$; then $e=(K-F)(K-1)/(uK-1)$ is not a
  polynomial since $F>1$ and $u\ge2$. In the second exception
  $x=(K+1)/u-2,\ t=(K+1)/u-u-1$; then the denominator of $e$
  is $u(K-1)$, with numerator nonzero at $1$ since $F>1$ and
  $2/u-u-1\ne0$. The polynomial test bounds $K$ in every case.
* **Fixed $S,W\ne0$.** Here $u=KS-W$ and
  $t=(K^2-1)(1-S^2)/W+KS-1$. The denominator of $e$ is
  $D=SK^2-WK-S$. Modulo $D$ over the rational polynomial ring,
  $K^2-1\equiv WK/S$, so $t\equiv K/S-1$.
  The numerator is therefore congruent to $(K-F)(K-S)/S$.
  This quadratic cannot be a multiple of $D$ since the two
  leading coefficients are positive but the constant terms have
  opposite signs. Again the polynomial test applies.

In either case $K$ determines $b$, then $u,x,t,e$ follow by
the displayed formulas. We now reduce to these cases.

### Large remainder $R>1$

Here $1<R<y$ and $K>u$. From C3,

$$
 0<S=K(1-R/y)+1/y<K/x+u/K ,
$$

because $1-R/y=(R^2-1)/(xy^2)<1/x$ and $K<uy$.
In particular $S<P_0+F+1$ since $K=bP_0+F$, $x>b$.
If $u\le K/(2s)$ then $S\ge1/s$ implies
$u<2s(P_0+F)$ by $x\ge u(e+1)$. Otherwise
$0<W<K^2/x<2s(P_0+F)$. This gives finitely many options by
the fixed lattices, so one of the two finite cases applies.

### Small remainder $R<1$

Now $y<R<1$. Divide $1=K(R-y)+Sy$ by $R$ to express $1/R$
as a strict weighted average of $K,S$. Since $KR>2$, this gives
$S<1/R<K$. Hence

$$
 y=\frac{KR-1}{K-S}>\frac R2,\quad
 R-y=\frac{1-SR}{K-S},\quad
 T=\frac{(S-R)(KR-1)}{1-SR}<\frac K{1-SR}.
$$

The strict upper bound follows from $S>R$, $SR<1$.
Since $T=eP>bK$ we obtain a bounded positive integer

$$
 c=s^2 b-jw=bs^2(1-SR),\qquad 0<c<s^2.
$$

Set $D=\kappa w-bs^2=b(B_*w-s^2)+fw>0$. The key extra
congruence comes from integrality of $g$, not just of $R$ scaled:

$$
 g=\frac{(K-R)(K-S)}{KR-1}
   =\frac{(b\kappa-w)(\kappa-j)}{D}.
$$

Since $w(\kappa-j)=D+c$, we get $D\mid c(b\kappa-w)$.
Multiplying by $w$ and subtracting $cbD$ gives
$D\mid c(b^2s^2-w^2)$. Multiply by $(B_*w-s^2)^2$ and
reduce $b(B_*w-s^2)\equiv-fw\bmod D$ to conclude

$$
 D\mid c w^2 Z,\qquad Z=s^2 f^2-(B_*w-s^2)^2.
$$

Now $\gcd(D,w)\mid c$, so $D\mid c^3 Z$: one can simply
square $w(\kappa-j)\equiv c\bmod D$ in the previous divisibility.

If $Z\ne0$ then $bB_*w/2\le D\le c^3(s^2 f^2+B_*^2 w^2)$
since $B_*\ge2s^2$. Thus
$j<s^2 b/w\le2s^2 c^3(s^2 f^2+B_*^2)/B_*$, bounding $S$.
For $b\ge2$ we have $SR=1-c/(bs^2)>1/2$, so $y>1/(4S)$.
Consequently

$$
 |W|=(K^2-1)\frac{1-R^2}{xy^2}
   <\frac{K^2}{ePy}<4S(P_0+F).
$$

This is the second finite case. For $b=1$ the bounded integer
$c$ determines $jw=s^2-c$, hence leaves only finitely many
$j,w$, and $y,g,t$ are determined by the formulas above and
$t=(S-R)/(R-y)$.

### Exceptional equality $Z=0$

Since $B_*w-s^2>0$, this forces

$$
 \alpha=(F-1)/P_0,\quad \beta=(F+1)/P_0,\quad w=s\beta .
$$

Here $\beta\le1$, since $F+1=2\max((I+J)I',(I'+J')I)/s\le P_0$.
Thus $w\le s$. Using $j=(s^2 b-c)/w$ in
the formula for $T$ and $P=(K^2-1)/(bP_0)$ gives

$$
 e=\frac{B_*(s^2 b^2-bc-w^2)(\kappa w-bs^2)}
          {w c(\kappa^2-s^2)} .
$$

For fixed $c,w$ this rational function of $b$ is not a polynomial
unless the numerator vanishes at $b=-\alpha$, where $\kappa=s$
and $\kappa w-bs^2>0$. Thus by the polynomial test only the case

$$
 c=s^2(\beta^2-\alpha^2)/\alpha
   =4swF/(F^2-1)
$$

could be unbounded. In fact that case is impossible. Write
$F=p/q$ in lowest terms. Then $c=4swpq/(p^2-q^2)$ is integral,
so $p^2-q^2\mid4sw$ by coprimality with $pq$. But
$p>2sq$ gives $p^2-q^2\ge(2sq+1)^2-q^2>4s^2$
for all $s,q\ge1$ (the lower bound increases with $q$),
contradicting $w\le s$.
This completes the effective finiteness proof. No compactness,
field arithmetic, or results about genuine orbits were used.

## C5 — PROVED: the two possible powers under a local size test

Suppose $K,F$ are integers,
$v=\operatorname{den}(K+T)\le e$, and
$K\le2(e+1)^2-1$. Then the integer terminal equation forces

$$
 (R,y)=(1,1)\qquad\text{or}\qquad (R,y)=(x+1,x+2).
$$

In the latter case $K+1=u(x+2)$, hence $K+1>4(e+1)$.
This statement concerns **all lengths** $n\ge4$. The proof
uses just two successive remainder equations; in particular
there is no search over powers. In the notation of NB20 these
are normalized adjacent comparisons, but no orbit is assumed.

If $R<1$, the estimate $T<K/(1-SR)$ from C4 applies. Since
$S$ and $vR$ are integral, $1-SR\ge1/v$, impossible as
$T=eP>eK$. If $R=1$, the equation in C3 forces $y=1$.
So let $R>1$. Then $1<R<y$, $K>u$, and $0<S<R<K$.
By C4 and $x\ge2(e+1)$,

$$
 S<K/x+1<e+2,
$$

so $S\le e+1\le t$. Put $B'=(x+2)S-K$.
By C3, $KB'=S^2+ut+g$, so $B'$ is a positive integer.
Expanding or applying
the same quadratic to the pair $(S,B')$ gives

$$
 (S-B')^2-g^2=x(SB'-u).
$$

If $SB'>u$ then $l=|S-B'|>g$.
Since $SB'\ge l+1$ we have $SB'-u\ge l-g$, whence
$x\le l+g$. But $l<t$:
for $S\ge B'$ this follows from $S\le t$; for $B'>S$,
$B'-S=(ut+g-S(K-S))/K<t$ since $K\ge u+1$ and $t>g$.
Contradiction.

If $SB'<u$, then $B'\le g$ and $g^2\ge x\ge(g+1)(e+1)$,
so $g\ge e+2$. When $S\ge2$,
$K=(x+2)S-B'\ge2(g+1)(e+1)+4-g>2(e+1)^2-1$.
When $S=1$, cancelling $B'-u\ne0$ gives $x=B'+g-1$,
contrary to $t>g$. Thus $SB'=u$ and $|S-B'|=g=u-1$,
which forces $\{S,B'\}=\{1,u\}$ by positivity.

If $S=1$, then $K=t+1$. But $M=K-F$ is integral, and
$e=Mt/(uK-1)$ gives
$0<M-ue=Mg/(uK-1)<1$, impossible.
Hence $S=u,\ B'=1$, so $K+1=u(x+2)$.
Using $y=(K^2-1)/(uK-S)$ gives $y=x+2$ and $R=x+1$.
The lower bound on $K+1$ follows from $u\ge2,\ x\ge u(e+1)$.

## C6 — PROVED: exactly the length-four terminal options, and H2 at length four

For $(a,b,e,t)$, $K=2(a+1)(b+1)-1$, $F=2a+1$,
$P=2X(b+1)/b$ with $X=(a+1)b+a$. Thus $v\mid b$ and
$K\le2(e+1)^2-1$. C5 gives either $t=T$ or the second
branch. For the latter put $V_*=(b+1)e+b$. Then

$$
 2X V_*/b=K+T-1=x(x+3),\qquad
 t=\frac{2eX(b+1)}{b(x+2)} .
$$

These are precisely the two integer second-branch conditions
of NB6–8 (r01 B-chain, `referee_v1.md`, “C6's second branch
is exhausted”), with its $(s,m,r,t,q)=(a,b,e,t,x)$.
Its hypotheses are positive integers, $a\le b\le e\le t<x$,
and those equations, all available here; it does not require
the radicand. Thus the only words on this branch are
$(8,8,15,50;52)$ and $(33,33,34,280;287)$.
The latter has odd terminal integer, excluded by H2; for
the former C2 already rules out the radicand for $m\le8$.

For completeness the distinguished obstruction here is just
one congruence in these registers. With $t=T$, substitution
and cancellation give

$$
 \frac{A(A+2B)}{C(C+2D)}
 =\frac{X(X V_*+2b)}{a^2(b+1)^2 V_*}.
$$

Modulo $b+1$ both $X,V_*$ are $-1$, so $X(X V_*+2b)$
is $1$ modulo $b+1$. The required divisibility would force
$(b+1)^2\mid m^2$, contrary to $0<m\le a\le b$.
This proves the length-four H2 test without an orbit-converse
argument. The genuine-orbit exclusion is already NB6–8/NB20;
the contribution here is the two-step terminal-only reduction
C5 and its use in the precise upstream register formulation.

## C7 — PROVED: explicit penultimate cutoffs at arbitrary length

Use $d=\operatorname{den}K,\ v=\operatorname{den}(K+T)$ and
$a=d_0$. Any word with an integer terminal $x>t$ satisfies:

* If $R<1$ then $e<dv$.
* If $R>1$ then $e+1<d^2(dK-1)$.
* If $R=1$ then $d=1$, and the radicand condition for some
  $1\le m\le a$ requires $e<2a^2 XH/Y$.

Indeed the first follows from $1-SR\ge1/(dv)$ and
$eK<T<K/(1-SR)$ in C4. In the second case $S\ge1/d$,
$S<R<K$ and $W=KS-u\ge1/d^2$. Thus

$$
 uW\ge (u+W)/d^2-1/d^4\ge(dK-1)/d^4,
$$

by $(u-1/d^2)(W-1/d^2)\ge0$, while
$(e+1)uW\le xW<(K-S)^2\le(K-1/d)^2$. This gives the
stated bound since $dK>1$.

For the third case, $T=t$ and $K=1+g$ by C3. Put
$\sigma=(YU-XV)/H=(-1)^n$ by the determinant recurrence.
For use also in C8 note the general identity with $Z=K+T$:

$$
 \frac{A(A+2B)}{C(C+2D)}
 =\frac{X^2}{Y^2}
 \frac{(Z+\sigma)(Z+\sigma+2y)}
      {(Z-\sigma)(Z-\sigma+2y)} .
$$

This follows by multiplying $Xe+U$ by $2Y/H$ and $Ye+V$
by $2X/H$, respectively giving $Z+\sigma,Z-\sigma$; replacing
$A,C$ by $A+2B,C+2D$ adds $2y$ in each scaled factor.
If $R=1$, $Z=x+1$ and $y=1$, the last fraction becomes
$(x+4)/x$ or $x/(x+4)$. Thus for integral $k$ equal to
$m^2$ times the register ratio,

$$
 1\le |kY^2-m^2X^2|\le 4m^2X^2/x .
$$

Since $x>eP=2eXY/H$, this gives the last bound.
These three tests alone prove H2 whenever
$e\ge\max(d^3,2a^2)K$, since $v\le H<K/2$, $Y\ge H$
and $X<K$ (use $U,V\ge H$). When $d>1$ even
$e\ge d^3K$ suffices without the radicand equation.

## C8 — PROVED: a length-five H2 family

Write the five digits as $(a,l,b,e,t)$. Suppose

$$
 l\mid2ab,\qquad
 K+1\le 2(e+1)^2,\qquad
 a^2(K+1)<(l+1)^2(e+1).
$$

Then H2 holds. Here $X_0=(a+1)l+a$ and
$K=2X_0+1+2X_0(l+1)b/l$. Indeed $K$ is integral by the
first assumption, $F=2X_0+1$, $E=2(a+1)l$ are integral,
and $P=K+F+E/b$ gives $v\mid b$. Thus C5 applies.
For $R=x+1$, we have $K+1=u(x+2)$,
$Z=x^2+3x+1,\ y=x+2$ and $\sigma=-1$.
The last fraction in C7 reduces to $x(x+4)/(x+2)^2$.
Consequently $(x+2)^2\mid4m^2X^2$ since
$x(x+4)=(x+2)^2-4$. Hence $x+2\mid2mX$ by prime
factorization. But $K+1=2XV/H$, so $V\mid muH$.
Here $V=a(l+1)b,\ H=alb$, giving $l+1\mid mu$.
This contradicts $(l+1)^2\le a^2u^2<a^2(K+1)/(e+1)$,
where the last inequality uses $x\ge u(e+1)$.

If $R=1$ invoke **NB19** (r06 test1 C1–C2, odd case).
To check the translation, the matrix on its three inner digits
$(a,l,b)$ equals $\left(\begin{smallmatrix}Y&V\\X&U\end{smallmatrix}\right)$:
this starts with $\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)$
and right multiplication by $\left(\begin{smallmatrix}z&z\\1&0\end{smallmatrix}\right)$
implements the register step. Thus its $p=H$, $s=e$,
$(P,X,W,S)=(X,Y,eY+V,eX+U)$ in our notation. Its distinguished
digit $2eXY/H$ is $t=T$, and its radicand equation is exactly
the required one: the C7 ratio at $\sigma=-1$ equals
$(eX+U)X^2/[Y(X(eY+V)+H)]$ since $XV-YU=H$.
For any proposed $m$, $m^2<k<(m+1)^2$: the two ratios
$A/C,(A+2B)/(C+2D)$ are in $(1,1+1/a)$ since the suffix
matrix maps $(1,0)^t$ and $(1,2)^t$ to positive vectors of
coordinate ratio $z>1$ (at least two suffix steps), and the
first step on such vectors gives $1+1/(az)$. Thus $k$ is
positive nonsquare and has the required squarefree factorization
$k=j_0^2 u_0$ with $u_0\ge2,\ j_0\le m\le a$. All ordering
conditions hold, and NB19 excludes the radicand.

This includes, for example, $(a,l,b,e)=(1,l,l,3l)$ for
every $l\ge2$: $K+1=2(2l+1)(l+2)+2$, and both displayed
size bounds follow by expansion. A family with **unbounded first
digit** is $a\ge2,\ l\ge2a^2,\ b=l,\ e=(a+1)(l+2)$:
then $K+1=2((a+1)l+a)(l+2)+2<2(l+1)e$,
so $K+1<2(e+1)^2$ and $a^2(K+1)<l(l+1)e$.
There is no restriction on $t$ other than the original hypotheses.

## C9 — COMPUTED: reproducible checks

In `research\oeis-a233592\rounds\r11\A-rigidity-long`:

* `py -X utf8 symbolic.py` checks 74 exact SymPy identities
  (including a redundant expansion in the C4 exceptional case).
  It uses differences of rational functions, or exact multiples
  of the defining Pell equation, not numerical substitutions.
* `py -X utf8 boxes.py` tests all nondecreasing positive words
  whose first $n-1$ digits are at most the indicated cap and whose
  last digit is at most 500. It computes $x$ by `divmod` directly
  from the terminal registers, without using the rigidity bounds
  as search filters. It verifies the applicable identities,
  bounds, and case implications on every integral $x>t$ and checks
  every $m=1,\ldots,d_0$ for $n\ge4$. The tests use Python
  integers and rational `Fraction`s only.

| $n$ | cap | words | $R=1$ | $R=x+1$ | other | even $x$, strict gap |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 30 | 223510 | 266 | 0 | 0 | 266 |
| 4 | 36 | 3996555 | 166 | 2 | 0 | 135 |
| 5 | 22 | 6112480 | 57 | 10 | 1 | 61 |
| 6 | 12 | 2143960 | 13 | 7 | 0 | 17 |
| 7 | 8 | 847704 | 2 | 5 | 2 | 7 |
| 8 | 6 | 392535 | 0 | 10 | 1 | 11 |

The three middle result columns count terminal integers $x>t$
regardless of parity/gap. The final column is a subset of their
union. There were no radicand hits at $n\ge4$. The boxes test
the consequences on actual words only, not logical exhaustiveness
of the proofs: in particular the $R<1$ case has no examples in
these boxes. The script also verifies the normalized C2 witness
and the C8 examples for $2\le l\le10000$ in the first family,
and $2\le a\le1000$, $l=2a^2,2a^2+1,3a^2$ in the second.

**Scope.** C4 is a finiteness result, not an efficient bound for
large prefixes. C5 reduces the two-step squeeze to an exact
alternative on a subfamily, C6 settles the length-four register
test using NB6–8, and C7–8 give further families. Neither H2 at
all lengths nor the conjecture is proved here.
