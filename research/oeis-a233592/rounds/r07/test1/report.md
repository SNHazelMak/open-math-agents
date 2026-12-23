# H3: the array of contacts with unit powers

**Result.** C1–C2 establish the proposed array and nonsingular
transport. C10 proves finite fibres for nonunit tails of arbitrary
fixed length away from an exact boundary, with three unshifted
denominators and one contact denominator bounded. C6–C9 make the
descent explicit at length five with integral penultimate row;
C4–C5 give separate power-branch obstructions. **No board step
or complete new preperiod length is claimed.**

These are informal arguments. Write $r=\sqrt k$, $x_0=r$, $a=b_0$,
$x_{i+1}=b_i/(x_i-b_i)$, $y_i=-x_i'$. Here $k>1$ may even be
nonsquare rational until integrality is explicitly required. Fix a positive
integer $q$ with $S=\sqrt{q(q+4)}$ a rational multiple of $r$; put
$Q=q+2$, $E=(Q+S)/2$. For a true constant tail at least index $L+1$,
these hypotheses hold by the terminal field lemma, $x_L=b_L(E-1)/q$,
and $x_{L+1}=E-1$. Set
$$
P_i=\prod_{h<i} b_h,\quad U_0=1,\quad U_1=a+r,\qquad
U_{i+1}=b_iU_i+b_{i-1}U_{i-1}\quad(i\ge1).
$$
The identities $x_i=-b_{i-1}U_{i-1}'/U_i'$ and
$y_i=b_{i-1}U_{i-1}/U_i$ follow inductively, starting at $i=1$.
Thus $\beta_i=(-1)^i U_i/U_i'$ increases strictly from $\beta_0=1$:
$\beta_i/\beta_{i-1}=x_i/y_i>1$ since $x_i>1>y_i>0$ for $i\ge1$.
In particular $U_i'$ has sign $(-1)^i$.

## C1 — PROVED. The row lattice, hyperbola and contact factorization

Write $[A+Cr]_r=C$. For $i\ge1,n\in\mathbb Z$, set
$$
 W_{i,n}=\frac{[E^{-n} U_iU_{i-1}]_r}{P_{i-1}},\qquad
 M_i=r\frac{x_i-y_i}{x_i+y_i},\qquad s_i=\frac{Q-SM_i/r}{2}.
$$
All are rational by conjugation. For $U_i=A_i+C_i r$, the determinant
$A_i C_{i-1}-A_{i-1}C_i=(-1)^i P_{i-1}$ follows by induction.
Substitution gives
$$
 W_{i,n}=\frac{E^n+E^{-n}\beta_i\beta_{i-1}}{\beta_i+\beta_{i-1}}.
$$
In particular $W_{i,n}>0$. Subtracting 1 factors the numerator as
$E^{-n}(E^n-\beta_i)(E^n-\beta_{i-1})$. A column therefore has at
most one strict contact $W_{i,n}<1$, with equality to 1 precisely at a
boundary ray. At a least tail, $\beta_L=E\beta_{L-1}$, so row $L$
has one strict contact unless $\beta_{L-1}$ is an integral power of
$E$ (the NB6 unit branches).

The recurrence $W_{i,n+2}=QW_{i,n+1}-W_{i,n}$ has Casoratian
$$
 K_i=W_{i,n}W_{i,n+2}-W_{i,n+1}^2
 =S^2\frac{\beta_i\beta_{i-1}}{(\beta_i+\beta_{i-1})^2}
 =s_i(Q-s_i)-1.
$$
Here $S^2=Q^2-4$, and one uses $\beta_i/\beta_{i-1}=x_i/y_i$.
If $s_i=u/v$ reduced, $K_i$ has denominator $v^2$, since its numerator
is $-u^2$ modulo $v$. Consequently the least positive integer clearing
every entry of row $i$ is exactly
$$
 H_i=\operatorname{lcm}(\operatorname{den} W_{i,0},\operatorname{den}s_i).
$$
Indeed any common denominator $D$ has $D^2 K_i$ integral, so $v\mid D$.
Conversely, with $X=H_i W_{i,0}$ integral, $Y=H_i W_{i,1}$ solves
$Y^2-QXY+X^2+H_i^2 K_i=0$ and is rational, hence integral by the
monic rational root test. Iterate the recurrence both ways.

For $D_{i+1,n}=W_{i+1,n}-W_{i,n}$, the continuant recursion gives
$D_{i+1,n}=b_i[E^{-n}U_i^2]_r/P_i$. The form $(V,T)\mapsto
[E^{-n}VT]_r$ in the basis $1,r$ has determinant $-N(E^{-n})=-1$.
Taking the determinant on $U_i,U_{i-1}$ now yields
$$
 D_{i,n}D_{i+1,n}=b_i(W_{i,n}^2-1)\quad(i\ge2).
$$
At a strict contact put $w=H_iW_{i,n}$,
$d=H_i(W_{i,n+1}-W_{i,n-1})$. Then $0<w<H_i$ and
$$
 [H_i(Q-2s_i)-d][H_i(Q-2s_i)+d]=q(q+4)(H_i^2-w^2)
$$
in integers, by $d^2=S^2 w^2-4H_i^2 K_i$. Both factors are positive
as $Q-2s_i=SM_i/r>0$.

For integral $k=j^2u$, $S=c\sqrt u$ with $u$ squarefree, the first
row has $W_{1,0}=1$ and $W_{1,1}=s_1=(Q-ac/j)/2$. Thus the reduced
numerator of $(Q-2W_{1,1})/c=a/j$ is at most $a\le b_1$.

## C2 — PROVED. Linear transport without a singularity at contacts

Set $\lambda_i=S/(x_i+y_i)>0$. Then
$$
 \lambda_i(W_{i-1,n}-W_{i,n})=W_{i,n+1}-s_i W_{i,n}
 \qquad(i\ge2).
$$
Indeed $\lambda_i=b_{i-1}^{-1}S|N(U_i)|/(2rP_{i-1})$ by
the determinant and $x_i+y_i=2rP_i/|N(U_i)|$. Also
$s_i=(E\beta_{i-1}+E^{-1}\beta_i)/(\beta_i+\beta_{i-1})$.
Substituting this in the ray formula gives
$$
W_{i,n+1}-s_iW_{i,n}
=\frac{S\beta_i}{(\beta_i+\beta_{i-1})^2}
(E^n-E^{-n}\beta_{i-1}^2).
$$
The formula for $D_{i,n}$ in C1 gives the same expression for
$-\lambda_iD_{i,n}$, since
$(\beta_i+\beta_{i-1})|U_i'U_{i-1}'|=2rP_{i-1}$.
No division by $W-1$ is needed. The coefficients obey
$$
 \lambda_{i-1}=\frac{K_i}{b_{i-1}\lambda_i},\qquad
 s_{i-1}=Q-s_i-b_{i-1}\lambda_{i-1},
$$
since $K_i=\lambda_i^2x_i y_i$ and
$x_{i-1}=b_{i-1}(1+1/x_i),\ y_{i-1}=b_{i-1}(1/y_i-1)$.

At a true tail put $t=b_L$, $g=q-t$, $z=g+1$, $d=b_{L-1}$.
Then $s_L=1,\lambda_L=q/t$, $s_{L-1}=z,\lambda_{L-1}=t/d$;
in particular $s_{L-2}=t+1-d(z+g/t)$.
The first two backward steps are
$$
 W_{L-1,n}=(gW_{L,n}+t W_{L,n+1})/q,\quad
 W_{L-2,n}=W_{L-1,n}+(d/t)(W_{L-1,n+1}-z W_{L-1,n}).
$$
If the branch is $\beta_{L-1}=E^2$, the last row has
$W_{L,2}=W_{L,3}=1$. Thus
$$
 W_{L,0}=Q^2-Q-1,\quad W_{L,1}=Q-1,\quad
 W_{L-1,0}=Qz-1,\quad W_{L-1,1}=z,\quad W_{L-1,2}=1.
$$

## C3 — COMPUTED. Verification of the contact array

`python -B check.py` checks all 96 records in the round-one B-chain
`bs_L*.txt` files, with the listed multiplier $a$ and folded value
$k=A(At+2B)/(C(Ct+2D))$ from the continuant matrix
$\left(\begin{smallmatrix} A&B\\ C&D\end{smallmatrix}\right)$
through $b_{L-1}$ (NB6). The multiplier makes $k$ integral but
**exceeds** $b_1$; the calculations use the prescribed first digit,
not its floor. The file also checks the rational example
$k=845/272,\ q=81$ from NB20, an integral comparison $Q_4$ in NB20
notation, **not** a tail. The row there begins $829/3,10/3,1/3,73/3$.
All checks of C1 and C2 passed. The script also verifies the C5
identities, the C10 transverse identity and, where applicable,
the integral identities in C4 (not its bound $n<3$, which needs
$a\le p$). Among the 90 exponent-two records, 65
have a strict interior contact; among the six exponent-three records,
two have two strict interior contacts, the other four have none.

## C4 — PROVED. At exponent two and length five the first offset is quantized

Suppose $L=5,\ \beta_4=E^2$, and $k$ is integral. Write
$(b_1,b_2,b_3,b_4,b_5)=(p,m,v,d,t)$, $a\le p\le m\le v\le d\le t$.
Define
$$
 l=m+1,\quad U=(p+1)l-1,\quad V=vl+m,\quad T=vU+m(p+1),
 \qquad R=V/m\ge m+2.
$$
Then $U_3=aU+plr,\ U_4=aT+pVr,\ lT=UV+m$.
I claim that with $M=rq/S$ we have
$$
 \boxed{pM=a(p+1)-n,\quad n\in\{1,2\},\qquad
 B=\frac{az}{l},\quad J=\frac{ag}{R},\quad n=\frac{a+J}{l},
 \quad B,J\in\mathbb Z_{>0}.} \tag{1}
$$
In particular $vJ=m(B-n)$, so $B\ge J+n$.

Indeed C2 gives $W_{4,0}+1=Qz$ and $W_{5,0}-W_{4,0}=Qt$.
By C1 these are $2Tl/m$ and $2dTV/(mv)$, respectively, giving
$$
 Qz=2(UR+1),\qquad t=dzV/(vl),\qquad
 h=t-dz=t/R,\qquad f=2U-hz=g(z+2)/R.
$$
Here $h,f$ are positive integers. Since $U_4/U_4'=E^2$,
$U_4/E$ is rational and its square is integral ($N(U_4)$). Thus
$U_4/E=2aT/Q=amz/l=mB$ is integral and $B$ is integral by
$\gcd(m,l)=1$. Comparing the irrational parts gives
$p r= a z S/(2lR)$. Consequently
$$
 k p^2 l^2=a^2(U-g/R)(U+(z+1)/R),\qquad
 pM=a(U-g/R)/l .
$$
To see $J=af/(z+2)$ integral, take a prime at which $J$ has
negative valuation. Then $a(U-g/R)=aU-J$ has that same negative
valuation, and $a(U+(z+1)/R)=aU+J(z+1)/g$ has negative valuation
as well: the prime divides $z+2$ and hence not $z+1$.
This contradicts integrality of the product. This argument includes
the primes 2 and 3. Now $JV=agm$ and $V\equiv m\bmod l$ imply
$J\equiv ag\equiv-a\bmod l$, proving the integrality of $n$.
The formulas for $pM,vJ$ follow by substitution.

Finally $h=dzm/(vl)\ge zm/l$, hence $z^2<2Ul/m$.
Since $U\le m(m+2)$, $z^2<2l(m+2)<4(m+2)^2$.
Thus $J=ag/R<2a$ and $0<n<3$ since $a\le m$.

## C5 — PROVED. A uniform obstruction three rows back on all power branches

Take **any** $L\ge4$, $v=b_{L-2}$, $d=b_{L-1}$, $t=b_L$,
$g=q-t$, $z=g+1$. Put $A_n=W_{L-2,n}$, $B_n=W_{L-1,n}$,
$h_0=\operatorname{den} A_0$ (computed from the digits through
$b_{L-3}$ alone), and $h=t-dz$. First, even off power branches,
$$
 0<h,\qquad (v+1)h<t.
$$
Indeed $y_{L-1}=d(z-E^{-1})/t=v/(v+y_{L-2})$, so
$h/d=(z-E^{-1})y_{L-2}/v-E^{-1}$. This is positive:
$y_{L-2}>1/2$ from the conjugate recursion, $z\ge2$, and
$zE-1>2v$ as $E>q+1>v+1$. Also
$h/t=y_{L-2}/(v+y_{L-2})-d/(tE)<1/(v+1)$.

Define polynomials $F_0(X)=0,F_1(X)=1$,
$F_{i+1}(X)=(X+2)F_i(X)-F_{i-1}(X)$. If
$\beta_{L-1}=E^e,\ e\ge1$, then
$$
 H=H_{L-2}=\frac{t}{\gcd(t,dg)},\qquad
 h_0=\frac{H}{\gcd(H,F_{e+1}(g))},\qquad
 \boxed{v+1<g h_0 F_{e+1}(g).}
$$
To prove this, $W_{L,e}=W_{L,e+1}=1$ and C2 give
$B_e=1,B_{e-1}=z,B_{e+1}=t+1$. Thus
$$
 A_e=1+d-dg/t,\qquad A_{e-1}=z-(z+1)dg/t.
$$
The adjacent pair clears the whole row, proving the first identity.
Now $A_0=F_e(q) A_{e-1}-F_{e-1}(q) A_e$; its fractional part
modulo integers is
$-(dg/t)[(z+1)F_e(q)-F_{e-1}(q)]\equiv -(dg/t)F_{e+1}(g)$
since $q\equiv g\bmod t$. This proves the second identity.
Finally $\gcd(t,dg)\le g\gcd(t,d)\le gh$, giving
$v+1<t/h\le gH\le g h_0 F_{e+1}(g)$ (the $F_i(g)$ are positive
for $i\ge1$ by induction). At exponent two this sharpens to
$$
 v+1<h_0 g(g+3)
$$
since $A_0=1+hz+hg(g+3)/t$ by the same formulas, so the last
positive term is at least $1/h_0$. At length five $h_0=1$.

## C6 — PROVED. Nonunit descent with an integral penultimate row

Here and below a nonunit means $\beta_{L-1}$ is not a power of $E$.
Suppose $H_{L-1}=1$ and $H_L=H\le d=b_{L-1}$. These hypotheses
are on the prefix (both $s_{L-1},s_L$ are integral). Define
$V_n=W_{L,n}$, $B_n=W_{L-1,n}$, $A_n=W_{L-2,n}$ as above, and
take the integer $\ell\ge0$ with $E^\ell<\beta_{L-1}<E^{\ell+1}$.
Put $w=HV_{\ell+1}$, $\mu=H(V_\ell-V_{\ell+1})/q$,
$\lambda=w-\mu$, $J=B_\ell$, $B=B_{\ell+1}$. Then
$1\le w<H$ and $\mu,\lambda>0$: for $R=\beta_{L-1}/E^\ell\in(1,E)$
one has $\mu/H=(R-R^{-1})/S$,
$\lambda/H=(E/R-R/E)/S$ by the ray formula. Also
$$
 H^2=w^2+q\mu\lambda,\qquad
 JH=w+g\mu,\qquad BH=w+t\lambda,\qquad H=B\mu+J\lambda.
$$
The first identity follows by substituting
$R=(E\mu+\lambda)/H$ in $RR'=1$; the next two are C2 and the last
is substitution. In particular $J,B$ are positive integers. Writing
$D=z-JB$,
$$
 D\mu=(J^2-1)\lambda,\qquad qD=g^2-(J-B)^2.
$$
The first follows by eliminating $H$, the second from
$K_{L-1}=QJB-J^2-B^2=q+tg$.

One arithmetic point used later holds without the assumptions
$H_{L-1}=1,H\le d$. We have $\gcd(H,w)=1$ by the Casoratian
argument detailed in C8. If $\lambda=l/s$ is reduced and
$\mu=u/s$ ($u=sw-l$), then $\gcd(u,l)=1$: any common prime
would be prime to $s$ and divide $w$, hence divide $H$ by
$s^2 H^2=s^2 w^2+q u l$, a contradiction.

* If $J=1$, $B=z$. By C1, $\beta_{L-2}=E^\ell$ (the other
  boundary is excluded by the nonunit hypothesis). C2 gives
  $A_\ell=1$, $A_{\ell-1}=s_{L-2}=h+1-dg/t$. In fact
  $B_{\ell-1}=Q-z=t+1$. Thus, with $H'=t/\gcd(t,dg)$,
  $$h_0=H'/\gcd(H',F_\ell(g))$$
  by the recurrence and $q\equiv g\bmod t$.
* If $J>1$, $D\ge1$, so $g^2\ge q>g(d+1)$ (use $t>dg$).
  In particular $g\ge d+2$. Moreover
  $$
  0<\lambda=(HB-w)/t<HB/t<B/g\le1/J.
  $$
  The **reduced denominator** $s$ of $\lambda$ therefore exceeds
  $J$. It divides $g$ and $t$ by the identities for $JH,BH$
  since $\mu=w-\lambda$. Also $s^2\mid q$, as
  $q\mu\lambda=H^2-w^2$ and the numerator of $\mu\lambda$
  is coprime to $s$. This rules out this case at **every length**
  if $q$ has no square divisor greater than 4, or if $\gcd(g,t)\le2$.

## C7 — PROVED. Length five, nonunit: an infinite-family exclusion

Use the length-five notation of C4 (but no assumption on the power).
Suppose $m\mid 2pv$. Then on a true nonunit tail necessarily
$$
 E<\beta_4<E^2,\qquad g\ge d+2,\qquad
 \exists s\ge3:\quad s\mid\gcd(g,t),\quad s^2\mid q .
$$
In particular no such tail with $m\mid2pv$ has squarefree $q$.
There is no bound on the initial integer, digits or tail digit.

Indeed the first three unshifted rows in question are
$$
 A_0=2U+1,\quad B_0=2UR+1,\quad V_0-B_0=2dTV/(mv).
$$
These follow from C1 and do not require a unit. As $T\equiv vp\bmod m$,
$m\mid 2pv$ implies $H_{4}=1$ and $H=H_5\mid v\le d$, as needed
for C6. Also $B_0\le2v(v+2)^2+1$ by $U\le m(m+2)$ and
$V\le v(v+2)$. Here $v\ge p\ge3$ since $p\le2$ and integral $k$
would give $k\in\{2,3,8\}$, all good (use $x_1<3$, $a\le2$).

First $\ell=0$ is impossible by the following version of NB20 C9.
Then $J=B_0>H$, so $H=B\mu+J\lambda$ with $\mu+\lambda=w\ge1$
implies $B<H$. Thus $X=H-Bw=(J-B)\lambda$ is a positive integer,
and $B w<H$. Consequently
$$
 V_0-B_0=t\mu/H=(Jw-H)(HB-w)/(HX)<Jw B<JH.
$$
But C1 yields $V_0-B_0=d(B_0^2-1)/(B_0-A_0)>dB_0$, a contradiction.

If $J>1$, $B\le g$ by C6, and
$B_{\ell-1}=QJ-B>Q$ increases further when going back, by the
recurrence. For $\ell\ge2$,
$B_0\ge(Q^2-1)J-QB>Q^2$, using $Q>g+2$.
But $Q>(v+2)(v+1)+2$ by C6, so this exceeds the upper bound.
Thus only $\ell=1$ survives, as claimed.

Finally take $J=1$. Then $\ell=1$ is impossible since $h_0=1$
and $F_1(g)=1$ in C6, whereas $t>dg$. If $\ell=2$, C6 forces
$t\mid dg(g+2)$. The positive quotient
$d(z^2-1)/t$ is strictly less than $z$, as $h>0$, hence at most
$z-1$. Thus $t\ge d(z+1)$ and $h/t\ge1/(z+1)$, so $z>v$ by C5.
Now $g\ge v$, $t\ge v(v+2)$, giving
$B_0=Q(t+1)-1>2v(v+2)^2+1$ for $v\ge3$.
For $\ell\ge3$, the pair $B_\ell=1,B_{\ell-1}=t+1$ yields
$B_0\ge (Q^2-1)(t+1)-Q>2v(v+2)^2+1$ since $Q>2v+3$
(by $t>dz$) and $t\ge v$. This finishes the exclusion.

## C8 — PROVED. Finite fibres in the remaining case of C7

The denominator $s=\operatorname{den}\lambda$ in C6 actually
bounds **all digits** in C7, not just $J$. This does not require
an a priori bound on any prefix. Write $\lambda=l/s,\ \mu=u/s$,
so $\gcd(l,u)=1$ and $u+l=sw$. As $D u=(J^2-1)l$, write
$D=cl,\ J^2-1=cu$ with positive integral $c$. We proved $s>Jl$;
thus
$$
 D J<c s\le c s w=J^2-1+D,\qquad 1\le D\le J<s .
$$
Also $s\mid B-J$ from $sH=Bu+Jl$ and $\gcd(u,s)=1$.
The alternative $B\le J$ would give $B=J$ (as $s>J$), then
$H=Jw$, so $\gcd(H,w)=1$ gives $w=1$. Here and below
$\gcd(H,w)=1$ follows as in NB20 C6: $V_0$ has denominator $H$,
and if a prime of $H$ divides $HV_i$ then the Casoratian modulo
that prime forces divisibility of both neighbors.

For $B=J+s r$, $r\ge0$ an integer, we have
$$
 H=Jw+ru,\quad z=JB+D,\quad K=BH-w,\quad t=sK/l,\quad
 B_0=QJ-B .
$$
Indeed these follow from C6 and the recurrence. The following
two identities follow by expanding, with $csw=J^2-1+D$:
$$
 csK=(J^2-1)B^2+JD B-(J^2-1+D),\qquad
 l(zB_0-J)=sH(z^2-J^2).
$$
For the second one, use $B_0=(t+g+2)J-B$ and the first
identity, or $sH=Bu+Jl$. Since $A_0=B_0-d(zB_0-J)/t$ is an
integer and $\gcd(K,H)=1$, it follows that
$K\mid d(z^2-J^2)$. Write $G=\gcd(K,z^2-J^2)$; then
$d=y K/G$ for a positive integer $y$, and
$0<h/t=1-dz/t<1/(v+1)\le1/(H+1)$ gives
$$
 \frac{s G H}{l z(H+1)}< y< \frac{s G}{l z}.
 \tag{2}
$$
In particular $G>l z/s>l J r$.

Elimination bounds $G$: subtract $J^2 csK$ from
$(J^2-1)(z^2-J^2)$ to get $D((J^2-2)z+J^2+D)$.
Therefore $\gamma=G/\gcd(G,D)$ divides both $(J^2-2)z+J^2+D$
and $z^2-J^2$. Consequently
$$
 \gamma\mid C=\left|J^2(J^2-2)^2-(J^2+D)^2\right|,
 \qquad r<\frac{c\gamma}{J}.
$$
Here $C>0$ since equality would require $D=J(J-2)(J+1)$,
zero at $J=2$ and greater than $J$ thereafter. This proves finiteness:
given $s$ there are finitely many $J,D,c,r$ and therefore $q$, and
all digits are bounded by $q$. The same argument applies at any
length for which the hypotheses $H_{L-1}=1,\ H_L\le v,\ h_0=1$,
$\ell=1,\ J>1$ hold (the length-five argument was to force these).

**Removing $r=0$ at length five.** In this case $B=H=J,w=1$,
$K=J^2-1$, $z=J^2+D$, $g=K+D$, $t=Kg/D$.
As $v\ge H=J$, the integer $L'=K-Dd$ satisfies
$$
 0<L'<K\left(\frac1{J+1}+\frac{J}{z(J+1)}\right)<J
$$
by $tJ/(J+1)<dz<t$. But $K\mid d(z^2-J^2)$ gives
$K\mid dD(D+2)$, hence $K\mid L'(D+2)$. This positive product
is at most $(J-1)(J+2)<2K$, so equals $K$ and $D\ge J-1$.
The option $D=J$ would give $J+2\mid J^2-1$, impossible since
$J+2>3$. Thus $D=L'=J-1$ and $d=J$, forcing $v=J\ge3$.
But then $q=(J-1)(J+2)^2$ gives $B_0=J(q+1)>2v(v+2)^2+1$,
contrary to C7.

## C9 — COMPUTED. C8 through $s=1000$

`python -B fibres.py 1000` (Python integers and FLINT integer
factorization) gave 13,004 shapes $(J,D,c,s)$, 4,799 contacts after
the $sG>lz$ filter and **no ordered word**. To see completeness:
use $c\mid\gcd(J^2-1,D)$ and $s\mid u+l$, enumerate the divisors
$\gamma$ of $C$, and solve the linear congruence for $r$ in C8,
retaining $0<r<c\gamma/J$ (zero was excluded separately).
Then enforce (2), $H\mid v$ and $v\le d$, $(v+1)h<t$.
The digit reconstruction uses
$B_0-A_0=v(A_0-1)(m+1)/m$ and $A_0+1=2(p+1)(m+1)$.
In particular this is a bounded check on $s$, **not** on $q$.

## C10 — PROVED. A global finiteness theorem off the equality boundary

For **every fixed length $L\ge4$**, there are only finitely many
nonunit tails with $J\ne1$ once the following four integers are
bounded:
$$
 \operatorname{den} W_{L-3,0},\quad
 \operatorname{den} W_{L-2,0},\quad
 \operatorname{den} W_{L-1,0},\quad
 s=\operatorname{den}\lambda .
$$
Here $J=B_\ell$ and $\lambda$ use the same definitions as in C6,
but **no** hypothesis $H_{L-1}=1$ or $H\le d$ is required.
The excluded equality boundary $J=1$ means exactly
$\beta_{L-2}=E^\ell$. In particular $s$ can be replaced in this
theorem by the square part parameter $f$ of $q=u_0 f^2$,
$u_0$ squarefree, because $s^2\mid q$ still follows from
$q\mu\lambda=H^2-w^2$. The proof uses both directions of the
array. It gives finiteness without specifying any actual digit.

**Step 1: control of the denominators and the contact shape.**
Write $C_0=W_{L-3,0}$, $b=\operatorname{den}B_0$, and $P$ for
the lcm of the three displayed row-zero denominators.
By C1 twice,
$$
 V_0=B_0+d\left(B_0+A_0+\frac{A_0-C_0}{v}\right).
$$
In fact $V_0-B_0=d(B_0^2-1)/(B_0-A_0)$, and polynomial division
leaves $(A_0^2-1)/(B_0-A_0)=(A_0-C_0)/v$.
These denominators are nonzero: the column starts at $1$ and is
strictly increasing by the formula for $D_{i,0}$ in C1.
In particular $H\mid Pv$ and $H\le Pd$. Also $B_0>v$ by
$B_0-A_0=v(A_0^2-1)/(A_0-C_0)>v$. Since $K_{L-1}$ is integral,
every $B_n$ has reduced denominator $b$ by the prime propagation
argument of C8. Pass to fixed $P,b,s$.

The rational identities of C6 still hold. Write
$J=j/b,\ \mu=u/s,\ \lambda=l/s$ with $\gcd(l,u)=1$, and
$D=z-JB=(J^2-1)l/u\ne0$. As $b^2D$ is integral, $u\mid j^2-b^2$.
We have $\lambda< P B/g$ from $t>gd$ and $t\lambda=HB-w$.
If $J>1$, then $B<z/J$, so $1/s\le\lambda<2P/J$. This bounds
$J,u,l$. If $J<1$, $J,u$ are already bounded. When $g>2sP/J$,
$$
 JB=z+(1-J^2)\lambda/\mu<z+sPB/g<z+JB/2
$$
so $\lambda<4P/J$. For the remaining bounded $g$, substitute
$B=(z-D)/J$ and $qD=g^2-(J-B)^2$ in $B_{\ell-1}=QJ-B$ to obtain
$$
 J B_{\ell-1}=z+(z^2-J^2)u/l .
$$
Thus $l\mid b^2z^2-j^2\ne0$, bounding $l$ in this case too.
There are only finitely many $\ell$: for instance
$\chi_1=(a+r)/(r-a)=2x_1+1<2q+3<E^2$, and
$\chi_i=x_i/y_i<2(q+1)<E^2$ for $2\le i<L$ by $y_i>1/2$.
Hence $\beta_{L-1}<E^{2(L-1)}$.

**Step 2: polynomial dependence on $z$.** Fix $\ell,J,u,l,s$.
Then
$$
 B=(z-D)/J,\qquad H=(u z+l)/(Js),\qquad
 t=\frac{(z-1)^2-(J-B)^2}{D}-(z-1).
$$
In particular $H$ is affine with positive slope and **strictly
positive intercept**. The polynomial $t$ is quadratic with leading
coefficient $u/(J^2 l)>0$. If $\ell=0$, then $v<B_0=J$ and
$H\le Pv$ bounds $z$. Otherwise $B_0,B_1$ are polynomials in $z$
over the rationals by backward recurrence. Suppose there is a sequence
with $z$ unbounded (pass to $z\to\infty$). Then
$v\ge H/P$ grows at least linearly and $v\le d<t/z$ at most
linearly. Since $H\mid Pv$, we can fix $v/H$ on a subsequence.
Likewise $0<t/z-d<t/[z(v+1)]$ is bounded, so $d$ equals an affine
polynomial in $z$ on a subsequence: subtract the rational leading
coefficient of $t$ times $z$ from $d$ and use its fixed denominator.
Now
$$
 t\ \text{divides}\ d(z B_0-B_1)\quad\text{in }\mathbb Q[z].
$$
Indeed C2 makes the quotient $B_0-A_0$, of bounded denominator.
After polynomial division the remainder divided by $t$ tends to
zero, but its values have bounded denominator since the polynomial
quotient has fixed rational coefficients. Thus the remainder vanishes
at infinitely many arguments.

**Step 3: $t$ cannot divide $z B_0-B_1$ by itself.** At a common
complex root, $Q=z+1$ and $B_1=z B_0$. The row invariant gives
$(z-1)B_0^2=z-1$ as $t=0$. The value $z=1$ is impossible:
$t(1)=-(J^2-1+D)^2/(J^2 D)\ne0$ since $D$ has the sign of
$J^2-1$. Hence $B_0=\sigma=\pm1$. Define monic integer polynomials
$G_0=1,G_1=z,G_{i+2}=(z+1)G_{i+1}-G_i$. At the common root
$$
 J=\sigma G_\ell(z),\qquad D=z-G_\ell(z)G_{\ell+1}(z).
$$
If $J>1$, $t(1)<0$ and $t$ has a real root $z>1$.
This root cannot be common: $G_i(z)$ increases strictly from
$1,z$, so $D<0$, impossible.

If $J<1$, then $b>1$; in fact for **any** $b>1$ there is no common
root. The root cannot be zero since $J$ is not integral. Write
$Y=1/z$ and $G_i^*(Y)=Y^i G_i(1/Y)$ (constant term 1).
The root would satisfy both integral polynomials
$$
 bG_\ell^*(Y)-\sigma jY^\ell=0,\qquad
 j^2(Y^{2\ell}-G_\ell^*G_{\ell+1}^*)-b^2D Y(G_\ell^*)^2=0.
$$
The second follows by substituting $D/J^2$ in the preceding identity.
Take any prime of $b$. The first polynomial reduces to a nonzero
multiple of $Y^\ell$, preserving degree; the second has nonzero
constant term $-j^2$ since $\ell\ge1$. To justify reduction even
for complex roots, divide the first polynomial by its leading
coefficient (a unit at this prime) and form the matrix of
multiplication by the second modulo the first in the power basis.
All denominators are prime to the chosen prime. Modulo that prime
the matrix is invertible since a polynomial with nonzero constant
term is invertible modulo $Y^\ell$. Its determinant is therefore
nonzero in characteristic zero, contrary to a common root.

**Step 4: the remaining linear possibility contradicts the real
orbit.** From Steps 2–3 the linear polynomial $d$ shares a root
with $t$, hence divides $t$. As $d$ has the leading coefficient of
$t$, $t=d(z+c)$ for a fixed rational $c>0$ (use $h>0$).
Consequently $t/h=1+z/c$. On the other hand $A_0$ tends to
infinity: $B_{\ell-1}=(z+(z^2-J^2)u/l)/J$ grows quadratically,
and $B_0\ge B_{\ell-1}$ for large $z$ by backward recurrence
starting at $B_\ell=J$. Thus $A_0=(h B_0+d B_1)/t\ge cB_0/(z+c)$.
Since $A_0$ depends only on the digits through $b_{L-3}$, the
fixed length and monotonicity force $b_{L-3}\to\infty$. It follows
that $y_{L-2}\to1$. For $L=4$ the same argument uses $b_1\to\infty$.
Now
$$
 \frac{v h}{t}=\frac{v y_{L-2}}{v+y_{L-2}}-\frac{v d}{t E}
 \ \longrightarrow\ 1
$$
by C5, since $v=O(z),\ d/t<1/z,\ E\to\infty$. Therefore
the affine polynomial $v=(v/H)H$ has slope $1/c$. Its intercept
is strictly positive, but C5 says $v+1<t/h=1+z/c$.
This contradiction proves the finiteness theorem.

**Length-five corollary.** For nonunit $L=5$, fixing just
$m/\gcd(m,2pv)$ and $s$ gives finitely many words. Indeed the
other two denominators in C10 are 1, and this displayed one
equals $\operatorname{den} B_0$ by C7. If it exceeds 1 then
$J$ is nonintegral; if it is 1, C7 excludes $J=1$.

## C11 — DEAD_END. Why these results do not close R1.H2

The terminal contact and the two transports do not supply a
length-independent bound on the four parameters of C10. Even at
length five the prefix denominator $m/\gcd(m,2pv)$ can be arbitrarily
large on ordered formal prefixes (take $p=3$, $m$ prime greater than
3, $v=m+1$); this is not a construction of tails. In the equality
case $J=1$ the equation $D\mu=(J^2-1)\lambda$ loses its content:
$D=0$ and the divisor bound on $u$ in C10 vanishes. On higher powers
there really are both strict contacts and equality boundaries (C3),
despite the scaled examples failing the floor test. Thus the mere
existence or exclusion of strict contacts cannot replace the initial
arithmetic test. C4 uses that test but does not exclude either remaining
offset. No argument here excludes general nonunit tails with growing
parameters, all higher powers or the distinguished branch.
