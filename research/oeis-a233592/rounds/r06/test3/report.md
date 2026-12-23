# H3 — adjacent rays and a fundamental-unit ceiling

**Main result: C9 below excludes the entire nonunit case at
length four.** Combined with the NB6–8 referee's unit-branch
exclusion this raises the unconditional preperiod exclusion from
$N\le4$ to $N\le5$. The required chain is C2, C5, C6, the first
two paragraphs of C8, then C9. The squarefree-only proof in C8 is
not needed. I do not prove the all-index ceiling or a full board
step. All new proofs are informal, not Lean-checked.

Notation: $k=a^2+g$ with $a=\lfloor\sqrt{k}\rfloor$, $1\le g\le 2a$,
$r=\sqrt k$, $y_i=-x_i'$, $\tau_i=x_i-y_i$, $\nu_i=x_i y_i$.
I restrict to the bad case $g\nmid2a^2$ except where specified.
Write $\chi_i=x_i/y_i$, $Q_i=\tau_i^2/\nu_i$, and
$M_i=r(x_i-y_i)/(x_i+y_i)$. For $i\ge1$, $x_i>1>y_i>0$,
so $0<M_i<r$. By conjugation $M_i$ is rational, $\chi_i$ has
norm one and trace $Q_i+2$. Thus $\chi_i$ is an algebraic-integer
unit iff $Q_i$ is integral. If $M_i=n/h$ in lowest terms then

$$
Q_i=\frac{4n^2}{kh^2-n^2},\qquad
\operatorname{den}Q_i=\frac{kh^2-n^2}{\gcd(kh^2-n^2,4k)}.
$$

Indeed $h$ is coprime to $kh^2-n^2$. In particular $M_i>a$
iff $Q_i>Q_1=4a^2/g$. At a hypothetical least tail $N\ge5$,
$x_{N-1}=b_{N-1}\alpha/q$ and $x_N=\alpha$ give $Q_{N-1}=Q_N=q$.
NB1 gives $jq/c>a$, i.e. $M_N>a$. Thus even the weak integral
ceiling would suffice if proved at all $i\ge4$.

## C1 — PROVED: strong ceiling at index 2

Write $2a^2/g=v/s$ in lowest terms, $b=b_1$, $e=bs-v$. We have
$s>1$. Since $x_1=v/s+y_1$ with $y_1=a/(a+r)<1/2$, we have
$e<s/2$. The change of variable $x_{i+1}=b_i/(x_i-b_i)$ gives

$$
 Q_{i+1}=\frac{(2b_i-\tau_i)^2}{\nu_i+b_i\tau_i-b_i^2},
\qquad Q_2=\frac{2(sb+e)^2}{s[(s-2e)b-e]}.
$$

Also $M_2=a+ge/(sa)$ (substitute $x_1=a(a+r)/g$).
If $M_2>a$, then $0<e<s/2$, and $\gcd(e,s)=1$ shows that
$s/\gcd(s,2)$ divides the denominator of $Q_2$. For that
denominator to be at most two, $s=4,e=1$ is necessary. Then
$Q_2=(4b+1)^2/[2(2b-1)]$ and $2b-1\mid(4b+1)^2$ would imply
$2b-1\mid9$ by reduction. This gives $b=1,2,5$, respectively
$v=3,7,19$, all prime. But $v\mid a^2$ implies $v\le a$ while
$v=8a^2/g\ge4a$, impossible.

## C2 — PROVED: the global integral recurrence for adjacent units

Write $U_i=A_i+C_i r$, $U_0=1,U_1=a+r$,
$U_{i+1}=b_i U_i+b_{i-1}U_{i-1}$ for $i\ge1$ and
$\beta_i=(-1)^i U_i/U_i'$. Use the continuant product for digits
$b_0,\ldots,b_{i-1}$, i.e. the matrix with columns
$(A_i,C_i)^t$ and $b_{i-1}(A_{i-1},C_{i-1})^t$, denoted by
$\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)$,
$P=|AD-BC|=\prod_{j<i}b_j$. Assume $i\ge2$ and $Q_i=q$ integral.
Set $Z=\beta_{i-1}>1$, $E=\chi_i>1$. The recurrences (round 4
A-global C1) give $\beta_i=EZ$ and $Z=\prod_{j=1}^{i-1}\chi_j$.
Define

$$
 T_j=\frac{E^{1-j} Z+E^j/Z}{E+1},\qquad j\in\mathbb Z.
$$

These are positive rationals by conjugation and satisfy

$$
 T_0=\frac{AD+BC}{P},\quad
 T_{j+2}=(q+2)T_{j+1}-T_j,\quad
 T_j+T_{j+1}=E^{-j}Z+E^j/Z,\quad
 T_j T_{j+2}-T_{j+1}^2=q.
$$

Indeed $A+Cr$ and $B+Dr$ have ratios to their conjugates
$(-1)^i EZ$ and $(-1)^{i-1} Z$. Substituting these two into
$(AD+BC)/P$ gives $T_0$; the rest is multiplication using
$E+E^{-1}=q+2$. Let $h=\operatorname{den}T_0$. The invariant
gives $T_1^2-(q+2)T_0 T_1+T_0^2+q=0$. Consequently $hT_1$
is a rational root of a **monic integral** quadratic and
is an integer. The recursion then gives $h T_j\in\mathbb Z$ for
every $j$. This explicitly bounds the lattice containing *all*
the power comparisons, not only $Z+1/Z$.

If $h=1$, this forces **$Z=E^m$ for some integer $m\ge1$**:
otherwise $E^\ell< Z<E^{\ell+1}$ for some $\ell\ge0$, and
$1<W=Z/E^\ell<E$ gives
$0<T_{\ell+1}=(W+E/W)/(E+1)<1$, impossible.
This works in the full quadratic field without an order assumption,
an integer trace assumption on $x_i$, or a tail.

## C3 — PROVED: weak ceiling at index 3

Assume $i=3$, $Q_3=q$ integral and $q>Q_1$. Set $b=b_1,c=b_2$,
$B_*=2(b+1)$, $n_*=c+1$. Then $q\ge2b$ since
$Q_1=2(x_1-y_1)>2b-1$. We have

$$
 U_2=a(b+1)+br,\quad U_3=n_* U_2-a,\quad
 W=N(U_2)=(2b+1)a^2-b^2g>0,\qquad
 T_0=B_* n_*-1.
$$

The last identity is by the continuant matrix and gives $h=1$.
Thus C2 yields $Z=E^m$, $m\ge1$.
Now $Z+Z^{-1}+2=B_*^2a^2/W$. Since $x_2=a/U_2'-1$ and
$y_2=1-a/U_2$, we obtain

$$
 T_1+1=B_*^2a^2/W-B_* n_*
   =B_* (1-y_2+\{x_2\}) < B_*\left(1+\frac1{2b+1}\right).
$$

Here $y_2=b/(b+y_1)>2b/(2b+1)$ and $\{x\}$ is the fractional
part. Hence $T_1\le B_*$. For $m=3$, $T_1=(q+2)(q+1)-1>B_*$
since $q\ge2b\ge2$; for larger $m$ it only increases by the formula
in C2. This leaves two cases.

* $m=1$: $T_1=1$, so
  $W=2(b+1)^2 a^2/[(b+1)(c+1)+1]$. The denominator is coprime
  to $b+1$ and divides $2a^2$. As $c\ge b\ge a$, it exceeds
  $a^2$ and must equal $2a^2$. Thus $W=(b+1)^2$, implying
  $(2b+1)(a^2-1)\equiv0\bmod b^2$. This is impossible for
  $2\le a\le b$; $a=1$ is always good.
* $m=2$: $T_1=q+1$, whence $q\in\{2b,2b+1\}$. Also
  $\sqrt W=B_*a/(q+2)$ is an integer because its square is integral.
  For $q=2b+1$ this requires $2b+3\mid a$, impossible.
  For $q=2b$, $W=a^2$ entails $bg=2a^2$, the good case.

This explains why the near miss at $k=23540$ cannot move above the
threshold while retaining its adjacent unit at index 3.

## C4 — PROVED: denominator two is impossible above the threshold at index 3

Suppose instead $q=Q_3>Q_1$ is a nonintegral half-integer. Then
$q\ge2b-1/2$. We have $b\ge3$: $b\ge a$ and the only bad case
with $a\le2$ is $k=7$, $b=3$. Use C2's rational identities (which
do not require integrality), and C3's notation. Set $p=2q$ odd and
$n=T_0=2(b+1)(c+1)-1$. The same monic argument as C2 now gives
$l=2T_1\in\mathbb Z$, then $m=4T_2\in\mathbb Z$. By C3's strict
upper bound, $T_1<B_*+1/(2b+1)$, so $T_1\le B_*$.

If $Z\ge E^2$, then $T_2\ge1$, $T_1\ge q+1$. Moreover
$T_1-E T_2=-E(E-1)/Z$ increases with $Z$, so comparing with
$Z=E^2$ gives $E(T_2-1)\le T_1-(q+1)\le3/2$.
As $E>q+1\ge13/2$, this gives $T_2<5/4$, hence $T_2=1$.
This forces $Z=E^2$ and $n=(q+2)(q+1)-1$, not integral.
If $1<Z\le E$, then $0<T_1\le1$. Equality would imply
$n=q+1$, so $T_1=1/2$. Then $p=(2n-1)^2/(n-2)$ forces
$n-2\mid9$, impossible since $n\ge31$.

It remains that $E<Z<E^2$. Thus $m\in\{1,2,3\}$ and the invariant
and recurrence imply

$$
 p=\frac{(2l-m)^2}{lm-8},\quad
 lm-8\mid(16-m^2)^2,\quad
 n=\frac{(p+4)l-m}{4}.
$$

The divisor is positive, giving $l\le233$. The following finite
integer check completes the proof. It uses $z=2n+l+4=2B_*^2a^2/W$
to compute $G=g/a^2$ from C3. Among all possibilities with
$\operatorname{den}G\le b^2$ there is only $b=12,G=13/80$, and
$80\mid a^2$ would require $20\mid a$, impossible.

```python
from fractions import Fraction
from math import isqrt
out = []
for m in (1, 2, 3):
    for l in range(1, 234):
        if l*m <= 8: continue
        p, rem = divmod((2*l-m)**2, l*m-8)
        if rem or p % 2 == 0: continue
        n, rem = divmod((p+4)*l-m, 4)
        if rem or n % 2 == 0: continue
        top = min((p+1)//4, isqrt((n+1)//2)-1)
        for b in range(3, top+1):
            if (n+1) % (2*b+2) or l > 4*b+4: continue
            z = 2*n+l+4
            G = Fraction((2*b+1)*z-2*(2*b+2)**2, b*b*z)
            if G.denominator <= b*b: out.append((m,l,p,n,b,G))
assert out == [(1,11,147,415,12,Fraction(13,80))]
```

## C5 — PROVED: a fourth-power obstruction for every nonunit branch

Use C2, including $q\in\mathbb Z$. Unless $Z=E^m$, there is a
unique $\ell\ge0$ with $E^\ell<Z<E^{\ell+1}$. Write
$v=h T_\ell$, $w=h T_{\ell+1}$. Then $1\le w<h$ and

$$
 d=vw-h^2>0,\qquad d\mid(h^2-w^2)^2,\qquad
 q=\frac{(v-w)^2}{vw-h^2}=\frac{(d+h^2-w^2)^2}{dw^2}
 \ \le\ \frac{(h^2-w^2+1)^2}{w^2}\ \le\ h^4.
$$

Indeed the identity for $q$ follows by the invariant at $\ell$
and the recurrence, and $v\ne w$ since $Z/E^\ell>1$. The divisor
condition follows by multiplying by $dw^2$; for the bound put
$c=h^2-w^2$ and use $(d-1)(c^2-d)\ge0$. This replaces an unbounded
search over powers by a **finite list of possible $q$ per denominator
$h$ alone**, uniform in the length, digits and field. In an actual
tail use $i=L=N-1$ so $Z=\eta$ by round 4 A-global C1. In this
application $h=\operatorname{den}((AD+BC)/P)$ is computed from the
prefix through $b_{L-1}$, not from the last digit or radicand.
If $q>h^4$, membership in $\mathbb Z[\alpha]$ follows. In fact then
$h=1$, since powers make $T_0$ integral by C2's recurrence starting
at $T_m=T_{m+1}=1$. At length four, $h\mid b_2$, so this test
and NB6–8's length-four unit exclusion imply $q\le b_2^4$.

## C6 — PROVED: sharper field restriction; length four with $q=p$ or $2p$

In C5, $\gcd(h,hT_j)=1$ for all $j$. Indeed it holds for $j=0$,
and $hT_j\cdot hT_{j+2}\equiv(hT_{j+1})^2\bmod h$ propagates
divisibility by any prime of $h$ in either direction (if a term is
divisible, both its neighbors are divisible). In particular
$\gcd(w,h)=1$.

Write $q=u_0 f^2$ with $u_0$ squarefree (not necessarily the field
radicand). Since $qd=(v-w)^2$, $d=u_0 e^2$ with $e$ positive
integral. The complementary divisor $(h^2-w^2)^2/d=u_0 e'^2$
is also integral with the same squarefree part. Consequently

$$
 h^2=w^2+u_0 e e',\qquad f w=e+e',\qquad
 \gcd(h,u_0 e e')=\gcd(w,u_0 e e')=1.
$$

The middle equality follows from C5's formula for $q$. In particular
**every prime $p\mid u_0$ satisfies $p<2h$**, as it divides one
of $h-w,h+w$. If $u_0$ is even then $h,w$ are odd, and every odd
prime $p\mid u_0$ satisfies the stronger $p<h$, since one of the same
two factors is divisible by $2p$.

**Application.** No genuine late tail of length $L=4$ can have
$q=p$ or $q=2p$ for an odd prime $p$. The unit branches are excluded
by the NB6–8 referee result (the ordered digits, trace condition
and integer radicand are all required and hold here). Otherwise use
C5–6 at $i=L=4$. Indeed for the prefix $s=b_1,m=b_2,r_*=b_3$ set
$U=s(m+1)+m$. The continuant product gives

$$
 T_0=2U+1+\frac{2r_*U(m+1)}m,\qquad
 h=\frac{m}{\gcd(m,2r_*s)} .
$$

Thus $h\le m<(q-1)/2$ by NB1. For $q=p$ this contradicts
$p<2h$; for $q=2p$ it contradicts $p<h$. This is an infinite-family
exclusion at the first open nonunit length, **not** an exclusion of
arbitrary lengths for those terminal digits.

## C7 — COMPUTED: exact forward scans

Run `python -B scan.py dense 5000000 4`, `python -B scan.py dense 2000 55`
and `python -B scan.py fields 15000 16` here. The script takes integer
square roots and uses $Q_{i+1}$ from C1, reducing the triple after
each step. It omits squares and the good case. Field mode uses
$k=j^2u$ for $1\le j\le15000$ and
$u=2,3,5,6,7,10,11,13,15,17,21,29$.

| input | starts | indices checked | $Q_i>Q_1$ | denominator $\le2$ |
|---|---:|---:|---:|---:|
| dense to 5,000,000 | 4,951,417 | 14,854,251 | 11,406,285 | 33 |
| dense to 2,000 | 1,614 | 87,156 | 85,941 | 0 |
| fields | 177,252 | 2,658,780 | 2,534,903 | 0 |

All 33 small denominators were $1$, at index three **below** the
threshold. The minimum denominator above the threshold in each run
was $3$.

## C8 — PROVED: no length-four tail with squarefree $q$

This strengthens C6 to all squarefree $q$ (not the squarefreeness
of $q+4$ used upstream). Suppose a least tail begins at $N=5$.
Use $s,m,r_*$ as in C6 and put $t=b_4$, $g_*=q-t\ge1$,
$z=g_*+1$. The preceding conjugate gives $r_* g_*<t$:
$y_4=t/\alpha$, so $y_3=r_*(\alpha-t)/t>r_*g_*/t$, while
$y_3<1$. Assume we are off the unit branches, as justified in C6.
Write $A_*=2U+1=2(s+1)(m+1)-1$. For $i=4$ we have the extra identity

$$
 A_*=T_1+g_* (T_0-T_1)/q .
$$

Indeed $T_0$ is given in C6, and $(T_0-T_1)/q=2BD/(tP)$
by round 1 B-chain C2 (the positive ordered tail gives its trace
condition; $i=4\ge2$). Equivalently this follows from
$T_0-T_1=(E-1)(Z-Z^{-1})/(E+1)$ and
$Z-Z^{-1}=Y\sqrt{q(q+4)}$ with $Y=2BD/(tP)$.
For this prefix $2BD/P=2r_*U(m+1)/m=T_0-A_*$.

Take $\ell,w,v,e,e'$ of C5–6, now with $f=1$ and $u_0=q$, so
$w=e+e'$, $v=w+qe$, $h^2=w^2+qee'$. For $j\ge0$ put

$$
 V_j=hT_{\ell+1-j},\qquad
 R_j=(V_{j+1}-V_j)/q,\qquad F_j=V_j+g_* R_j.
$$

Then $V_0=w,V_1=v$, $R_0=e,R_1=(q+1)e+w$, and all three
sequences satisfy C2's recursion with coefficient $q+2$.
By the preceding identity, $F_\ell=h A_*$. Moreover
$e V_j-w R_j\equiv0\bmod h$ for all $j$ by the recurrence:
the first two values are $0,-h^2$. Since $V_\ell$ and $w$ are
coprime to $h$, so is $R_\ell$ by C6. Reducing
$e F_\ell\equiv (w+g_* e)R_\ell\bmod h$ gives

$$
 h\mid w+g_* e,\qquad
 1\le\frac{w+g_* e}{h}
 <\frac wh+\frac{q e}{h^2}
 =x+\frac{1-x^2}{e'},\quad x=w/h\in(0,1).
$$

Here $g_* r_*<q$ and $r_*\ge m\ge h$. For $e'\ge2$ the upper
bound is at most $1$; for $e'=1$ it is at most $5/4$.
Thus $e'=1$, $w+g_* e=h$, that is **$h=ze+1$**. Also
$q=g_*(h+w)$ follows from $qe=(h-w)(h+w)$. Therefore
$r_*<t/g_*=h+w-1=h+e<2h$. Since $h\mid m$ and
$h\le m\le r_*$, we have $m=h$.

Finally $F_0=h$, and $F_1=zR_1-e=zh^2-eh$ since
$R_1=h^2-e^2$ and $ze+1=h$. Thus $F_j/h$ starts at
$1,zh-e$, and is strictly increasing by the recurrence.
The index $\ell=0$ would give $A_*=1$. At $\ell=1$ we would
need $h+1\mid A_*+1=zh-e+1$, i.e. $h+1\mid z+e-1$,
impossible since $0<z+e-1<ze+2=h+1$. For $\ell\ge2$ we have

$$
 A_*\ge(q+2)(zh-e)-1>
 (2h+3)(3h+1)/2-1>2(h+1)^2-1
$$

using $q>2h+1$ from NB1, $z\ge2$, $e\le(h-1)/2$ and $h\ge2$.
But $s\le m=h$ gives the opposite bound. This finishes the exclusion.

## C9 — PROVED: no length-four nonunit tail, for arbitrary $q$

**This supersedes C8.** Together with the NB6–8 referee's unit
exclusion it rules out least onset $N=5$ altogether. No computation
enters the nonunit proof.

Keep C8's notation $s,m,r_*,t,g_*=q-t,z=g_*+1$,
$U=s(m+1)+m$, $A_*=2U+1=2(s+1)(m+1)-1$. In particular

$$
 1\le s\le m\le r_*,\quad g_*(r_*+1)<q,\quad
 T_0=A_*+\frac{2r_*U(m+1)}m,\qquad
 A_*=T_1+g_*(T_0-T_1)/q .
$$

These facts were derived before the squarefree specialization in
C8. Suppose $Z=\beta_3$ is not a power of $E=\chi_4$. Take
$h,\ell,v,w$ as in C5, so $1\le w<h\le m$. Put

$$
 \mu=(v-w)/q,\qquad \lambda=w-\mu .
$$

Thus $\mu=e/f>0$, $\lambda=e'/f>0$ by C6 and
$h^2=w^2+q\mu\lambda$. For *all integer* $j$ put

$$
 V_j=hT_{\ell+1-j},\qquad
 R_j=(V_{j+1}-V_j)/q,\qquad F_j=V_j+g_* R_j .
$$

They satisfy the same recurrence with coefficient $q+2$.
Here $V_0=w$, $V_1=v=w+q\mu$, $R_0=\mu$,
$R_{-1}=-\lambda$, $F_\ell=hA_*$.

**Descent to two positive integers.** Every $F_j$ is integral:
$V_j$ is integral by C2, and $R_j-R_{j-1}=V_j$ shows that all
$g_*R_j$ differ from the integral $g_*R_\ell$ by integers.
Moreover

$$
 V_j F_{j+1}-V_{j+1} F_j=g_* h^2
$$

by C2's invariant, dividing by $q$ in the definition of $R_j$.
Every $V_j$ is coprime to $h$ by C6, so $h\mid F_\ell$ propagates
to **every** $F_j$. Put

$$
 J=F_0/h=(w+g_*\mu)/h,\qquad
 B_*=F_{-1}/h=(w+t\lambda)/h.
$$

Both are positive integers. Direct substitution of
$h^2=w^2+q\mu\lambda$ gives

$$
 z\mu+\lambda=Jh,\quad B_*\mu+J\lambda=h,\qquad
 (z-JB_*)\mu=(J^2-1)\lambda.                 \tag{1}
$$

The invariant for $F_j/h$ gives

$$
 q(JB_*-z)=(J-B_*)^2-g_*^2 .                \tag{2}
$$

Indeed $F_j=(tV_j+g_*V_{j+1})/q$ scales the determinant
$V_j V_{j+2}-V_{j+1}^2=q h^2$ by
$(t^2+(q+2)tg_*+g_*^2)/q^2$, giving
$(q+2)JB_*-J^2-B_*^2=q+t g_*$.

**Case $\ell=0$.** Then $J=A_*>h$. By (1),
$B_*<h$: otherwise $h=B_*\mu+J\lambda>h(\mu+\lambda)\ge h$.
Hence $X=h-B_*w=(J-B_*)\lambda$ is a positive integer. Now
$\mu=(Jw-h)/(J-B_*)$ and $t=(h B_*-w)/\lambda$, so

$$
 T_0-A_*=\frac{t\mu}{h}
   =\frac{(Jw-h)(h B_*-w)}{h X}<Jw B_*<Jh .
$$

But $T_0-A_*=2r_*U(m+1)/m\ge(J-1)(m+1)>Jh$ since
$m\ge h$ and $J>m+1$. Contradiction.

**Case $\ell\ge1$, $J>1$.** Then $z-JB_*\ge1$ by (1).
By (2), $g_*^2\ge q$ and $B_*<g_*+1$. Together with
$q>g_*(m+1)$ this implies $g_*\ge m+2$. The term
$F_1/h=(q+2)J-B_*\ge 2(q+2)-g_*$ exceeds $J$ (use $q>g_*$),
so $F_j/h$ increases thereafter. But

$$
 A_*=F_\ell/h\ge 2(q+2)-g_*
 > (2m+1)g_*+4
 \ge (2m+1)(m+2)+4>2(m+1)^2-1,
$$

again impossible.

**Case $\ell\ge1$, $J=1$.** Then $B_*=z$ by (1), so $F_j/h$
starts at $j=0,1$ with $1,t+1$ and increases. If $\ell\ge2$ then
$A_*\ge(q+2)(t+1)-1>2(m+1)^2-1$ by $q>2m+1$ (NB1),
$t\ge m$. Thus $\ell=1$, $A_*=t+1$ and $t=2U$.
Put $Y=(T_0-T_1)/q$, so $T_0=A_*+tY$, $T_1=A_*-g_*Y$.
From $J=1$ and the recurrence,

$$
 1=T_2+g_*(T_1-T_2)/q
  =(t+1)A_*-(q+tg_*)Y .
$$

Consequently $Y=t(t+2)/(zt+g_*)$. But also
$Y=(T_0-A_*)/t=r_*(m+1)/m$. Using $t+2=2(s+1)(m+1)$ gives

$$
 z r_*=2m(s+1)-\frac{2m(s+1)g_*}{zt+g_*}.
$$

The fraction lies strictly between zero and one since
$t=2U>2m(s+1)$ and $z>g_*>0$. This contradicts integrality of
$z r_*$. All cases are excluded.

**Shorter integrality argument / generalization.** For any length
$L$ with a genuine least tail $L+1$, use $i=L$, $t=b_L$ and
$g_*=q-t$. Set $D_j=(tT_j+g_*T_{j-1})/q$. These rationals have
the same recurrence and invariant $D_j D_{j+2}-D_{j+1}^2=q+tg_*$
by the determinant calculation in C9. Thus if
$H=\operatorname{den}(D_1)$, then $H D_j$ are all integral by
the same monic argument as C2. In fact $D_1$ is the $T_0$-type
continuant ratio at the *previous* prefix:
subtract $2BD/P$ from $(AD+BC)/P$ and use the continuant recursion,
or use $D_1=T_0-t(T_0-T_1)/q$ and the identity for $Y$.
For length four this gives $D_1=A_*\in\mathbb Z$ immediately,
so all the $F_j/h=D_{\ell+1-j}$ in C9 are integers. The obstruction
to iterating the proof is that at length five the preceding
ratio can have denominator $b_2/\gcd(b_2,2b_1 b_3)$ greater than
one. In particular the positivity of $X$ in the $\ell=0$ case
would no longer give $X\ge1$.

## C10 — COMPUTED: inverse nonunit tests

`python -B compare.py 200` enumerated the pairs of C5 for
$2\le h\le200$, $q>2h+1$ (necessary at length four). For each
of the 59,583 triples $(q,v,w)$ it tries shifts $\ell=0,1,2$:
NB1 gives $\chi_1<E$ and, for $j=2,3$,
$\chi_j<2(b_j+1)<q+1<E$, so $Z<E^3$.
For $n=hT_0$, the expression in C6 implies $T_0>4m^2$,
$h\mid m$, $m+1\mid n+h$ and $U\mid (m/h)(n-h)$.
These last two divisibilities follow by clearing $m$, using
$\gcd(m,m+1)=1$. The script reconstructs $r_*$ and $t$ from
the C8 identities: 503 ordered prefixes survived through $r_*$,
none through integral $r_*\le t<q$. This is redundant after C9.

`python -B all_lengths.py 150` used the same C5 enumeration without
a lower bound on $q$. There were 8,934 distinct values up to
506,250,000, of which 3,506 had some $j$ with $c\nmid jq$ in
$q(q+4)=c^2u$. The script tested 46,597,232 pairs
$1\le j<c$, $c\nmid jq$. This suffices by the upstream field
and square-ratio results and excludes no valid bad-case candidate.
For $k=j^2u$ the script excludes the good case and uses NB1 at
indices 1–3 (least $N\ge5$ by upstream); later a digit $\ge q$
would have to start an immediate $q$-tail by monotonicity, tested
by $B=C=qA$ in the quadratic triple. No hit; all resolved within
26 steps. The computations use Python integers and FLINT integer
factorization, not numerical approximations.

## C11 — DEAD_END / CONJECTURED: what the ray method still lacks

Greedy real inequalities and the unit separation alone cannot prove
the ceiling without exploiting integrality of the initial radicand.
For the nonsquare *rational* $k=845/272$, the digits through index
four are $(1,1,3,14,78)$, obtained by the triple recurrence of
`scan.py` starting from $(272,0,845)$. At index four
$\tau_4=1008/13$, $\nu_4=12544/169$ and $Q_4=81>1088/573=Q_1$.
In fact this has $h=3$, attaining $q=h^4$. It is not a counterexample
over integral $k$ or to the original conjecture. The strong ceiling
over integral radicands for $i\ge4$ without a tail assumption remains
conjectural, as does the exclusion of arbitrary longer preperiods.
