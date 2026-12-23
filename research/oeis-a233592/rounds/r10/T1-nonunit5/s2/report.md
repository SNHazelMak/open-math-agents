# T1-nonunit5, session 2: length five

These are informal arguments. The digit list is $(a,p,m,v,d,t;q)$,
with $q$ the constant tail, $k$ the integral nonsquare radicand,
$z=q-t+1$ and $h=t-dz$. I assume an ordered bad orbit with least
onset 6. The result is partial: the third power is closed and the
offset-two second power with $m=v$ is treated by an integer
certificate. This does not close the full length-five question.
All numbered source lines below are 1-based within the indicated
round's `report.md`. The entries labelled PROVED are mathematical
deductions; explicit finite checks retain the label COMPUTED.

## Transfer and notation

Start with the odd $n=5$ hypotheses of
`submit/oeis-a233592.R1.H2.R1.lean`. For the five-digit matrix
$(A_5,B_5;C_5,D_5)$, put $E_5=A_5D_5+B_5C_5$ and
$G_5=2B_5D_5$. The divisions give $q(E_5 t+G_5)=2 A_5 C_5 t^2$.
Set $S=\sqrt{q(q+4)}$, $E=(q+2+S)/2$, $M=q\sqrt k/S$,
$x_6=E-1$ and $x_5=t(E-1)/q$. In particular
$\operatorname{Tr}x_5=t$, $N(x_5)=-t^2/q$. The last matrix
identity gives trace zero for $(A_5x_5+B_5)/(C_5 x_5+D_5)$;
its square is $A_5(A_5 t+2B_5)/(C_5(C_5t+2D_5))=k$. The
denominators are nonzero by irrationality, and the positive value
is $\sqrt k$. Reading the five maps $x_i=b_i+b_i/x_{i+1}$
backwards gives the prescribed floors by ordering, and $t<q$
gives least onset 6. In the bad case we may assume
$2\le a<p\le m\le v\le d\le t<q$: $a=1$ is good and
$k\le a^2+2a-1$ implies $a/(\sqrt k-a)>a+1$ for $a\ge2$
by squaring $a+1-1/(a+1)$. This is the transfer of r09/A-H2-n5
lines 5–27 with the ordering from r08/test2 lines 124–130.

Use the continuants $U_0=1,U_1=a+\sqrt k$,
$U_{i+1}=b_i U_i+b_{i-1} U_{i-1}$ for $i\ge1$, and
$\beta_i=(-1)^i U_i/U_i'$ with prime denoting conjugation.
By NB22 (r07/test1 C1–C2) and NB26 (r08/test2 lines 485–491),
$1<\beta_4<E^4$. The first power is distinguished by NB6:
it also gives $2B_5D_5=|A_5D_5-B_5C_5|\,t$. Thus only powers
two and three and the nonunit case need attention. In D1–D7
$n$ is the **offset**, not length. All letters except the digits
and $k,z,h,E,S,M$ are local to their sections.

## D1 — PROVED — a square-factor cut on either second-power offset

Use the second-power hypotheses $\beta_4=E^2$ and notation of
r08/test2/report.md lines 142–164 and r09/A-H2-n5/report.md lines
300–344. In particular
$$
e=\gcd(a,m+1),\quad A=a/e,\quad L=(m+1)/e,\quad
n\in\{1,2\},\quad j=nL-A,\quad z=LZ,\quad
u=(AZ-n)/e,\quad R=(jZ+2n)/A.
$$
These are positive integers, $A<L$, $\gcd(A,L)=1$, $u\ge j$,
$Z^2<2e^2+2e/L$. Indeed $u$ is integral by
$v=m(AZ-n)/(ej)$ and $\gcd(e,m)=1$. Also $b=nh/Z$ is integral:
$d=h(AZ-n)/(jZ)$ is an integer and hence $Z\mid nh$.
The other equations used are
$$
v=mu/j,\quad d=beu/(nj),\quad 2ne(p+1)=bZ^2+nR,
\qquad kp^2=N_0^2+2N_0 jZ/(z-1),\quad N_0=a(p+1)-n.
$$

Write $u=C U$, $j=C J$ with $C=\gcd(u,j)$, and $V=eU+JZ$.
Then $J\mid m$ by integrality of $v$, so $\gcd(J,e)=1$;
therefore $J\mid b$ by integrality of $d$. Put $B=b/J$.
We have $\gcd(V,J)=\gcd(eU,J)=1$, and $CV=n(z-1)$.
In fact $2N_0=(Ah+j)Z$ and $z-1\mid j(Ah+j)$ since
$\gcd(Z,z-1)=1$. Multiplying the latter by $n$ and cancelling $C$
gives $V\mid J^2(ABZ+nC)$. Thus
$$
r=\frac{ABZ+nC}{V}\in\mathbb Z_{>0},\qquad
\rho=(A+j)r-CAB,\qquad
\rho Z=n(r+C^2),\qquad A\mid n(3r+C^2).
$$
Indeed $rn(LZ-1)=C(ABZ+nC)$ gives the third formula; reducing it
modulo $A$ uses $jZ\equiv-2n$, giving the fourth. Finally
$2nN_0=JrVZ$ and $q=2N_0(z-1)/(jZ)$ (from $pM=N_0$,
$M^2=kq/(q+4)$), so $n^2q=rV^2$.

## D2 — PROVED — the equal-middle-digit conic

If $m=v$ then $u=j$ and $V=e+Z$ in D1. This gives
$e+Z\mid A bZ+n j$. Define
$$
f=eR-Z^2=n(2e-Z)/A,\qquad w=n(b+j+2A)/e .
$$
Indeed the identity follows on substituting $ej=AZ-n$ and
$AR=jZ+2n$. Thus $f$ is a positive integer ($Z<2e$), and so is
$w$: expanding the equation for $p+1$ gives
$$
2ne A^2(p+1)=e^2 u^2 b+ne u(2b+j)+n^2(b+j+2A).
$$
For $n=2,e$ even, each term except the last is a multiple of
$2e$; for odd $e$ cancel 2 modulo $e$. This proves the claim for
both offsets. Also $(2A-j)nZ=fAj+2n^2$, so $2A-j\mid f j^2+4n^2$.
At $n=2$, $j>A$ gives $Z>e$, hence $f<2e/A$; $b+j+2A<7A$
by r09 C7, so $fw<28$. This recovers session 1 C7.

Put $c=fw/n^2-4$. The following coordinates are useful:
$$
 eR=Z^2+f,\quad A=n(2e-Z)/f,\quad j=n(2Z-R)/f,\quad
 b=n(R+c e)/f,\quad 2fp=R^2+cZ^2-2f .
$$
All follow by substitution. At $n=2$, $c$ is integral.
Indeed $8(p-1)=2bR-fw$. If $b$ is even then $4\mid fw$;
otherwise integrality of $d=be/2$ and $h=bZ/2$ forces $e,Z$
even, and $R=(jZ+4)/A$ is even for odd $A$. For even $A$
also $j$ is even and $AZ-ej=2$ precludes even $e,Z$.

## D3 — PROVED — a bounded coefficient even when $m<v$

Keep $w$ as before but return to arbitrary $U,J$ from D1. Then
$$
F=UeR-JZ^2=\frac{n(2eU-JZ)}A>0,\qquad
c=\frac{wF-4n^2 U}{n^2 J},\qquad n^2 c\in\mathbb Z .
$$
Indeed the identity for $F$ follows by substituting $eCU=AZ-n$,
$AR=CJZ+2n$. Modulo $J$ we have $Ae\equiv n$ since $J\mid m$,
and $we\equiv2nA$ since $J\mid b$. Thus
$wF\equiv wUeR\equiv 2nAUR\equiv4n^2 U\bmod J$.
The parametrization is
$$
A=n(2eU-JZ)/F,\quad C=n(2Z-R)/F,\quad
b=nJ(R+c e)/F,\quad 2F p=U R^2+c J Z^2-2F .
$$
The last follows from $2ne(p+1)=bZ^2+nR$. At $n=2$, $w<14A/e$
as before and $U/J=u/j<Z/e<2$. Thus $-8<c<28$ by
$F<4eU/A$. This does **not** bound $F$ uniformly if $J$ varies.

**Sharpening for $n=2,m<v$.** In fact
$$
\boxed{\qquad c\in\{0,1,2\},\qquad J\mid 2e-R,\quad J<U<e.\qquad}
$$
Here $Z>e$ since $u>j>A$, and $Z<2e$, hence $e\ge2$.
We have $R>Z$ and
$$
A(eR-Z^2)=2(2e-Z)-eZ(u-j)<0.
$$
Thus $R<2e+2/L\le 2e+1$. Equality $R=2e$ would give
$bZ^2=4ep$ and $d/v=be/(2m)=2e^2p/(mZ^2)\ge1$,
contradicting $Z^2>eR$. Hence $R<2e$.
Also $A(2e-R)=4m-j(2e+Z)$ is divisible by $J$.
Since $\gcd(A,j)=\gcd(A,2)$, cancellation is immediate for
odd $A$. For even $A$ we can cancel $A/2$ after halving
the identity if $C$ is even. If $C$ is odd and $A$ even,
$J$ is even; then $J\mid m$ gives odd $e$, and $U$ odd follows
from $\gcd(U,J)=1$. This contradicts $AZ-eCU=2$. Thus
$J\mid2e-R$ and $U<JZ/e\le(2e-R)Z/e<e$.

To see integrality of $c$, first $4c$ is integral and so
are $cJZ^2$ and $2ce=BF-2R$ by D3. If $JZ$ is odd we are
done. For odd $e$ and even $JZ$, either $U$ is odd, so $B$
is even from $d=BeU/2$, or $U$ is even, so $F=UeR-JZ^2$
is even. Thus $2ce$ is even, which suffices. For even $e$,
$J$ is odd since $J\mid m$. Only even $Z$ remains. Here $A$
is odd: otherwise $j=CJ$ and $C$ would be even, forcing
$4\mid AZ-eCU$. Thus $R$ is even by $AR=jZ+4$, giving $4\mid F$
and $4\mid 4cJ=wF-16U$.

Finally write $x=Z/e,\ r=R/e,\ \kappa=U/J$, so
$1<\kappa<x<r<2$. Multiplying $a<p\le m$ by $2F/(Je^2)$
and substituting the conic identities gives
$$
4(2\kappa-x)<\kappa r^2+c x^2-2F/(Je^2)
\le 2(2\kappa+x-r)-2F/(Je^2).
$$
Hence $cx^2>4-4x\ge-x^2$ and
$cx^2\le(4-r^2)\kappa+2(x-r)<3x$. This proves the sharpening.

There is also a **finite-fibre conclusion in $C=\gcd(u,j)$**.
For $m<v,n=2$, revert to the $r,\rho$ of D1. Here
$b<2A^2(A+j)/j^2<4A$ by r09 C7 lines 335–344, and
$A<j=CJ$ yields $B<4C$. Moreover $V=eU+JZ>3JZ/2$
since $Z<2e$, and $V\ge10$ since $J<U<e$ and $e<Z$.
Therefore
$$
0<r<8C^2/3+C/5<3C^2,\qquad
e<Z\le \rho Z=2(r+C^2)<8C^2,\quad
A\le 2(3r+C^2)<20C^2.
$$
In particular $J<40C$ by $j<2A$. All digits are then bounded
for fixed $C$ by the D1 equations and $p\le m$.

## D4 — PROVED — real window and extra integral generator for $m=v,n=2$

By D2, $-4<c\le2$ is now an integer. Put
$x=Z/e$, $T=1/e^2$, $r_0=x^2+fT=R/e$. For $e\ge10000$,
$1<x<1.415$ by D1. Since $a<p\le m$ and $L=(A+j)/2$,
$$
4(2-x)<P:=r_0^2+c x^2-2fT
\le 2(2+x-x^2)-4fT.
$$
Here $0<P-(x^4+c x^2)<1/1000$ since $0<f<28$. The lower
bound excludes $c\le-1$ even at $x=1.415$. At the remaining
values, $x^4+cx^2$ increases and both bounds decrease, so direct
endpoint substitution gives these containing intervals:

| $c$ | $fw$ | $10000x$ |
|---:|---:|---:|
| 0 | 16 | 12910 to 13350 |
| 1 | 20 | 11720 to 12040 |
| 2 | 24 | 10760 to 10940 |

Let $D=e+Z$ and $\delta=2$ for odd $f$, $1$ otherwise.
The additional positive integer used in the certificate is
$$
\lambda=\frac{2(Ab+j(A+j))}{\delta D}.
$$
Indeed $D\mid AbZ+2j$ and $e(A+j)=AD-2$, so $D$ divides
$e(Ab+j(A+j))$. Since $AZ-ej=2$, $\gcd(e,D)$ divides 2.
For odd $f$, $A,j$ are both even by D2 and hence $e,Z$ cannot
both be even. This proves integrality including the factor $\delta$.

## D5 — PROVED — the weighted certificate test

Still $m=v,n=2$. This is an integer auxiliary polynomial method:
make a **nonzero integer of absolute value less than one** by
cancelling all nonnegative powers of $e$. The search is not a
search through possible orbits.

Set $D_0=1+x$, $s=fT$, $\alpha_0=2-x$, and put
$$
A_0=2\alpha_0,\quad L_0=2+x-r_0,\quad j_0=2(2x-r_0),\quad
b_0=2(r_0+c),\quad \lambda_0=2(A_0 b_0+2 j_0 L_0),
$$
$$
N=\alpha_0 P+2s(\alpha_0-s),\qquad
G=4\big(N(N D_0+4s^2 x)-(\alpha_0 P)^2D_0\big)/s .
$$
$G$ is an integer polynomial: the constant in $s$ cancels.
Since $p=e^2 P/(2f)$, $N_0=e^4 N/f^2$, and
$kp^2=N_0^2+4N_0 x/(1+x)$ by D1–D2, the integer gap
$g_0=k-a^2$ satisfies $g_0/e^2=G/(fD_0P^2)$. Our three other
integer generators besides $e$ are
$$
A'=A/\delta,\qquad B'=(3A-2L)/\delta,\qquad\lambda,
$$
where $A'/e=A_0/(\delta f)$, $B'/e=(3A_0-2L_0)/(\delta f)$
and $\lambda/e=\lambda_0/(\delta f^2D_0)$.

For nonnegative indices $y,i,j,l,g,h$ with
$$
y+i+j+l+2g+2h=11,\qquad i\le1,\qquad yl=0,
$$
form the 364 integer monomials
$M=e^y(A')^i(B')^j\lambda^l g_0^g$.
For each, $M/e^{11}$ is an explicit rational function of $x,T$
given by substituting the displayed ratios, with a factor $T^h$.
The common denominator used is
$$
\mathcal D=f^{22}\delta^{11} D_0^{11} P^{10}.
$$
Thus $\mathcal D M/e^{11}$ is an integer polynomial; in the code
$A_0/\delta$ and $(3A_0-2L_0)/\delta$ are divided out before
forming powers. For any integer linear combination annihilating
the coefficients of $T^0,\dots,T^5$, write its numerator as
$T^6 B(x,T)$. The corresponding integer is
$$
\boxed{\ \sum_M v_M M=\frac{B(x,T)}{e\,\mathcal D}.\ }
$$

To certify a closed subinterval $|10000x-m_0|\le w_0$, let
$x_-=(m_0-w_0)/10000$ and substitute
$x=(m_0+w_0 u)/10000$, $T=v/10000^2$ into $B$.
Write $C_0$ for the absolute constant coefficient and $S_0$ for
the sum of **all** absolute coefficients after substitution. The
two checks are
$$
S_0<2 C_0,\qquad
S_0<10000 f^{22}\delta^{11}(1+x_-)^{11}
(x_-^4+c x_-^2)^{10}.
$$
Since $|u|,|v|\le1$, the first certifies nonvanishing. The
second uses $e\ge10000$ and $P\ge x^4+c x^2$, and gives the
strict upper bound one. This proves exclusion on that subinterval.
Orthogonality or accuracy of any lattice routine is immaterial.

## D6 — COMPUTED — finite part of $m=v,n=2$

`py -X utf8 -B check.py` loops over $1\le e<10000$ and
$e<Z\le\sqrt{2e^2+e}$ (since $L\ge2$), then $1\le f<28$
with $e\mid Z^2+f$. Recover $R,A,j,L$ by D2, imposing
integrality, $\gcd(A,L)=1$, $j>A$, $a\ge2$ and the sharper
$Z$ bound from D1. For **each** multiple $fw$ of four from
4 to 24 divisible by $f$, compute $b,p$ by D2 and require
integer $d=be/2\ge m$, $h=bZ/2$ integral, and integral $a<p\le m$.
There were **233** such records. None passed $e+Z\mid AbZ+2j$.

## D7 — COMPUTED — every large $e$ at $m=v,n=2$

`py -X utf8 -B discover.py` uses python-flint to generate and
verify D5 certificates. For each pair, build the 364 polynomials
as explained above. Compute the integer nullspace for the low
powers of $T$, saturate it by Hermite normal form, and apply LLL
to the residual coefficient vectors. The ten nonzero rows used
are checked by **integer matrix products**, on both the low and
the high powers of $T$. Inside each interval use a second LLL on
a small subset of shifted coefficients to choose an integer
combination of those rows; then verify both D5 inequalities using
the **entire exact expansion**. The search may choose different
integer combinations without affecting the proof. The scaling of
the shifted coefficient array is $10000^{d_x+2(d_T-6)}$, with
$d_x,d_T$ the maximum exponents of $x,T$ before stripping $T^6$.
Every interval starts at the previous right endpoint; overshooting
the final endpoint is harmless.

| $fw$ | $f$ in order | certified subinterval counts | largest floor of $S_0$ divided by the lower bound for $\mathcal D$ |
|---:|---|---|---:|
| 16 | 1, 2, 4, 8, 16 | 32, 39, 10, 6, 6 | 9908 |
| 20 | 1, 2, 4, 5, 10, 20 | 16, 16, 4, 32, 32, 8 | 9680 |
| 24 | 1, 2, 3, 4, 6, 8, 12, 24 | 5, 5, 5, 3, 5, 3, 3, 3 | 8132 |

Thus all 19 conics are covered (233 subintervals). D6 and D7
together exclude this entire fibre with no bound on $q$, subject
to the specified exact computations. This is **not** a Lean proof.

## C1 — PROVED — prefix identities, no power assumption

Reset notation. Write $g=q-t$, $l=m+1$,
$$
U=(p+1)l-1,\quad V=vl+m,\quad T=vU+m(p+1)=(p+1)V-v,
\quad A=dT+vU,\quad C=dV+vl.
$$
Then $U_3=aU+pl\sqrt k$ and $U_4=aT+pV\sqrt k$.
In $\sqrt k\,p(Cx_5+dV)=a(Ax_5+dT)$, compare the coefficients
of $S,1$ to get
$$
X=pM=\frac{aAt}{Ct+2dV},\qquad
X'=pM(1+4/q)=\frac{a(At+2dT)}{Ct},\qquad XX'=kp^2 .
$$
Here $X'$ is a label, not conjugation. In particular
$$
a(p+1)-X=a\frac{(d+1)vt+2d(p+1)V}{Ct+2dV}.
$$
One step earlier, $x_4=d(E-z)/t$ gives by the same comparison
$aqdT=X[(t-g)dV+2tvl]$.

## C2 — PROVED — one-unit cut, no power assumption

Write $Q=q+2$, $k=j^2u$ and $q(q+4)=f^2u$ with $u$ squarefree;
the terminal field identity gives such integers. Set
$$
K=vh/d,\quad D=mz-lK,\qquad R=(p+1)D+K.
$$
The conjugate digit $y_4=vU_3/U_4=d(z-E^{-1})/t$ yields
$$
P=E^{-1}U_4=zU_4-(vt/d)U_3=aR+pD\sqrt k.
$$
This is an algebraic integer. More explicitly
$2aR=QaT-pVfju$ and $2pjD=QpjV-faT$. Since
$R=(p+1)mz-UK$, this gives
$$
\operatorname{den}(K)\mid 2aU,\qquad
\operatorname{den}(K)\mid 2pjl .
$$
The crossed formula is
$$
X=a(T-R)/(V+D),\qquad X'=a(T+R)/(V-D).
$$
Indeed multiply $2pj(V+D)=(q+4)pjV-faT$ by $q/f$ to get
$2a(T-R)=-qaT+pVfju$, and analogously for the other sign.
The norm of $U_4-P$ equals $-qN(U_4)<0$ so $V-D\ne0$.
If $V+D=0$, $U_4+P$ is rational and conjugating gives
$U_4/U_4'=E$, excluded by the non-distinguished hypothesis.
Here $D$ is in general only rational. Its vanishing would mean
$E^{-1}U_4$ rational, equivalently $\beta_4=E^2$.

## C3 — PROVED — divisibilities for the third power

Reset notation for $\beta_4=E^3$. The following is the full
dependency list for the remaining $F=1,z>1000$ certificate.
The r08/test2 C6 sign argument at lines 237–241 uses the referee's
repair: $F\le-1$ makes the numerator of $d/h$ positive and its
denominator $1+Fz$ negative. No use is made of any flagged
divisibility without integral $d$.

| Input | Exact source lines |
|---|---|
| $F\in\{0,1\}$, $z\ge4\Rightarrow h\ge z$, $h^2<2D+5/z$ | r08/test2 207–282 |
| $z\le1000$ excluded, including exceptional word | r08/test2 461–481 (NB26) |
| $F=0$ excluded entirely | r09/A-H2-n5 78–111 (NB28) |
| $W,H,D,K,X$, $t=hWH$, $q=(z-1)(hH+1)$ at $F=1$ | r08/test2 286–302 and r09/A-H2-n5 35–46, 269 |
| $b\mid h+z+2$, $s\mid h+z$, $bs\mid D$, $r\mid X$ | r08/test2 381–395, r09/A-H2-n5 46–54 and 128–129 |
| $z\le h<1.42z$, $T=bsL$, $R=brL$, $M=5$ in their notation | r09/A-H2-n5 115–148 |
| $L\mid N,5h-z-3$, $U_*$, $P_*,Y_*,Z_*$, radicand equation | r09/A-H2-n5 160–179 |
| $B_*\in\mathbb Z_{>0}$, $B_*Z_*^2\le732$, $Z_*\le18$ even, $z\equiv26\bmod54$, $h\equiv13\bmod18$ | r09/A-H2-n5 186–228 |

All these inputs use exactly the bad ordered integer-radicand
least-onset-six third power. In the following $B=B_*,Z=Z_*$,
$G=Z/2$, $U=U_*$ and
$$
W=z-1,\quad H=z^2+2z-1,\quad D=z^2+z-3,\quad X=hzW+1,
\quad I=11z+38,\quad N=h+2z+7,
$$
$$
R=(5z-4)N-WI,\quad T=(h-5)N+I,\quad J_0=hH+1,\quad
U=(5N-I)H+N(z+3).
$$
Thus $T=bsL$, $R=brL$, $L\mid N,I$, $bs\mid D$, $r\mid X$,
$b\mid h+z+2$, $s\mid h+z$. We claim
$$
\boxed{N\mid GIH,\qquad T\mid DN,\qquad J_0N^2\mid BZ^2 WU^2.}
$$
First $P_*=GRH/N$ is integral, giving $N\mid GWIH$.
Also $R\mid br I$, so $N\mid Gbr IH$. Since $\gcd(W,br)=1$
by $D\equiv-1\bmod W$ and $X\equiv1\bmod W$, the first
divisibility follows. The second is immediate. For the third,
$729a^2 q=B Y_*^2(q+4)$ with $Y_*=ZWU/(2N)$ and $q=WJ_0$,
so $4\cdot729a^2 J_0N^2=BZ^2 W U^2(q+4)$.
Now $N\mid GU$ by the first divisibility, hence
$4N^2\mid BZ^2 WU^2$. Subtract the term involving $q=WJ_0$
and cancel 4 to obtain the claim.

In addition $\gcd(J_0,bs)=1$. Modulo $s$ we have
$J_0\equiv-z-2$, and modulo $b$, $J_0\equiv-3(z+2)$,
by the indicated residues of $h$ modulo $s,b$ and $bs\mid D$.
Use $D\equiv-1\bmod(z+2)$ and $3\nmid h+z+2$.
For the weaker version used in C4, $\gcd(J_0,NT)\le844^2 G$:
indeed $\gcd(J_0,H)=1$ and $\gcd(J_0,N,I)\mid844$ by
substituting $h=-2z-7$, $11z=-38$ into $11^3 J_0$. Thus
$\gcd(J_0,N)\mid844G$ by $N\mid GIH$, and
$\gcd(J_0,T)=\gcd(J_0,L)\mid844$.

## C4 — PROVED — the length-five third power is impossible, using NB26/NB28

Define the integer polynomials
$$
\begin{aligned}
A_1&=16h^2+216hz+388h-32z^4-244z^3-1796z^2-2262z+2696,\\
A_2&=32hz^2+212hz+230h+16z^2+127z+256,\\
P&=(237-16z)TIH+N(A_1T+A_2DN),\\
F_0&=60z^4+249z^3+197z^2-127z-3 .
\end{aligned}
$$
The first two divisibilities in C3 imply $NT\mid GP$. The
following polynomial identity is verified by expansion at $hH=-1$:
$$
H^5 P\equiv-H^2 WU^2 F_0\pmod {J_0}.
$$
Indeed the degree in $h$ is at most five and $\gcd(H,J_0)=1$;
thus the third divisibility in C3 gives $J_0\mid BZ^2P$.
Since $G\mid BZ^2$, combining by lcm gives
$$
J_0 NT\mid\gcd(J_0,NT)\, BZ^2P .
$$
Set $x=h/z-1$, so $0\le x<1/2$. The total degree of $P$ is
five; its degree-five part divided by $z^5$ is
$$
16x^5+360x^4+758x^3-1652x^2-3060x-1054 .
$$
The positive terms sum to less than 120. Also
$1652x^2+3060x+1054<130(x^2+4x+3)^2$ by coefficient comparison.
All lower-degree terms together have absolute value at most
$229679 z^4$ by expanding and using $h<2z$. Hence for $z\ge96000$,
$P<0$ and $|P|<131(x^2+4x+3)^2 z^5$ (since $229679/96000<9$).
But $J_0>hz^2$, $T>h(h+2z)$, $N>h+2z$, so
$J_0NT>(x^2+4x+3)^2 z^6$.

For one version of the conclusion use the accepted computation
r09/A-H2-n5 lines 230–276 (NB28), so only $q>10^{48}$ remains.
As $q<2z^4$ by lines 269–270, this requires $z>8\cdot10^{11}$.
The divisibility and size estimates instead give
$z<131\cdot732\cdot9\cdot844^2=614765913408$.
This closes all cases left by NB26 and NB28.

## C5 — PROVED — stronger divisibility without the NB28 Pell computation

The same polynomial gives an alternative, smaller finite check.
In $\mathbb Z[z,h]$ put
$$
Q_0=(H^5 P+H^2 WU^2 F_0)/J_0.
$$
Integrality follows by the polynomial identity in C4 (the divisor
is primitive). Its constant and linear terms in $N$, obtained by
putting $h=N-2z-7$, are
$$
-2I^2 H^4(11z^2+30z-15)
+2NIH^3(205z^4+922z^3+656z^2-830z+155).
$$
Consequently $NL\mid GQ_0$: use $N\mid GIH$, $L\mid I$ in the
constant term, $L\mid I$ in the linear term, $L\mid N$ in all
higher terms. By $J_0N^2\mid BZ^2 WU^2$ and $G\mid BZ^2$,
this gives $J_0NL\mid BZ^2H^5 P$. Since $NL\mid NT\mid BZ^2P$
we can first divide by $NL$ and **then** cancel $H^5$ modulo
$J_0$. Thus $J_0NL\mid BZ^2P$. Combine with $NT=NLbs\mid BZ^2P$
and $\gcd(J_0,bs)=1$ to obtain
$$
\boxed{J_0NT\mid BZ^2P.}
$$
For $z\ge96000$ this forces $z<131\cdot732=95892$, impossible.

## C6 — COMPUTED — rechecks and alternate small range

Run `py -X utf8 -B check.py`. The C1–C2 identities were checked
on all 25 rows of r01/B-chain/bs_L5_50.txt (24 second powers,
one third power), folding the five-digit matrices and using the
given multiplier $a$ to make $k$ integral. These are algebra tests
only: $a>p$ in those examples. Reducing the ratio $j/f$ suffices
for the coefficient tests even without extracting a squarefree part.

The same script reruns the exact SymPy expansion and box functions
of `s1/check.py` (read-only) for C3–C5 and the former C7. In
particular it checks the integral polynomial $Q_0$, the two terms
displayed in C5, the leading form and weighted lower-degree sum
of C4. At $1000<z<96000$, impose $z\equiv26\bmod54$,
$z\le h<142z/100$, $h\equiv13\bmod18$. Of **1,991,734** pairs,
**4,344** have $N/\gcd(N,IH)\le9$, necessary by C3. **None**
also have $T\mid DN$. This completes C5 independently of the Pell
enumeration; it still uses the small-$z$ and $F=0$ results listed
in C3.

## D8 — COMPUTED — nonunit parity check

T3's hit norm is $|N(U_6)|=2Pj/c$ where $P=apmvdt$ and here
$q(q+4)=c^2u,\ k=j^2u$, $u$ squarefree. For odd $q$ this gives
$c/\gcd(c,j)\mid P$ and $\nu_2(P)+\nu_2(j)$ odd: $u\equiv5\bmod8$
and the 2-adic valuation of $A^2-uB^2$ is even for every nonzero
such norm (strip common twos, then use squares modulo 8).
For even $q$ the displayed norm alone gives only
$c/\gcd(c,j)\mid 2P$. For example the good hit of $\sqrt2$
has $q=4,P=2,j=1,c=4$, so the stronger parity-free inference would
be invalid.

`check.py` replays the r07/test1 C8–C9 integral-penultimate-row
contact generator through contact denominator 1000 using its
`divisors` and `candidates`. There are **13,004** shapes and
**4,799** contacts (508 odd $q$, 4,291 even). **None** reach
an admissible integer $d\ge H$ in the C8 interval, before even
forming $p,m,v$ or choosing $a,j$. Hence the hit-norm test has
**zero additional complete candidates to prune**. This is a
vacuous comparison, not evidence that parity cannot help at
higher denominators. The r07 data are not a scan of all nonunits.

## Scope and remaining obstacles — DEAD_END

**DEAD_END.** Neither the C2 denominator bound nor the nonunit
contact check gives a contradiction for general nonunits. D3
gives a uniformly bounded coefficient at offset two, but the
coprime ratio $U/J$ remains unbounded in height. For offset one
even $m=v$ does not give a fixed upper bound on $fw$ by the D2
argument: the inequality $j>A$ used there is specific to offset
two. No exclusion of either of those remaining families is
asserted. **R1.H2 at length five is open; no preperiod improvement
follows yet.**
