# B-rigidity-R1 — reducing the final ratio

I write $Q$ for the **tail digit** (Lean `q`), $s=w_{n-1}$, $t=b_n$,
$g=Q-t>0$. Use $E=AD+BC$, $G=2BD$, $H=2AC$, $\delta=|AD-BC|$
at length $n$, and lower-case $E_*,H_*,\delta_*$ with star for length
$n-1$. The word is positive and nondecreasing as in the two R1
files in `submit`, with $s\le t<Q$. All entries at these lengths are
positive by the recursion; $\delta$ is the product of the digits.

## C1 — PROVED. The exact final-ratio identity, all four steps

Define
$$
x=E_*/\delta_*,\qquad N=H_*/\delta_*,\qquad
X=E/\delta=x+Ns,\qquad y=G/(\delta t)=Ns/t.
$$
The two expressions for $X,y$ follow from the last matrix multiplication:
$E=H_*s^2+E_*s,\ G=H_*s^2,\ \delta=s\delta_*$. On either R1
branch $Q(Et+G)=Ht^2$: on the distinguished branch substitute
$G=\delta t$, and otherwise use $W=Et+G$. As $E^2-\delta^2=HG$,
this is equivalent to
$$
 X^2-1=Qy(X+y).
$$
This is the NB6 norm condition in the coordinates needed for the
rigidity argument. Reduce $t/(Ns)=p/b$ in lowest positive terms,
so $y=b/p$. Set $L=pX$; it is rational and satisfies the **monic**
equation $L^2=p^2+Qb(L+b)$, hence is integral (a reduced denominator
must divide the square of its coprime numerator). In particular
$px=L-tb$ is integral. With $R=L-Qb$ one gets
$$
 R^2-p^2=Q b(b-R),\qquad
 R=px-gb\equiv px\pmod b,\qquad
 R=\frac{p^2+bL}{L+b}>0 .
$$
Consequently $R$ is strictly between $p$ and $b$ unless $p=b=1$;
this follows directly from the sign in the first identity. Conversely
if $X$ is integral then $p^2\mid Q$, by coprimality with $b(pX+b)$,
and with $z=Q/p^2$ we obtain exactly
$$
 X^2=1+bz(pX+b),\qquad
 r=X-pbz,\qquad r^2-1=bz(b-pr).
$$
In that case $r=R/p$ is integral; for $y>1$ we have $1<r<b/p$,
and $y<1$ is impossible. If also $x$ is integral then
$r\equiv x\bmod b$ by cancelling $p$. For general $x$ the correct
congruence is the one for $R$ above.

On the distinguished branch this method is degenerate: already
$y=1$, so $p=b=R=1$ and $X=Q+1$. The modulus is 1 **before** using
the radicand condition, including at lengths 7 and 8. The new
arithmetic needed there would have to use another ratio or go
beyond the trace equation (compare NB32 P5).

## C2 — PROVED. A second modulus at nonunit length five

Use digits $(a,P,m,v,d,t;Q)$ as in NB22 (capital $P$ is its first
inner digit $p$, not the $p$ of C1). Suppose the R1.H2.R1.H1
hypotheses hold at length five, the outcome is bad, $m\mid 2Pv$,
and the branch is **nonunit**, i.e. $\beta_4$ is not a power of
$1+\alpha$. Define
$$
 U=(P+1)(m+1)-1,\qquad H_0=\frac{v}{\gcd(v,2dm(P+1))}.
$$
Then
$$
 H_0\nmid 2U,\qquad H_0\nmid 2(U+1).
$$
In particular this excludes the entire nonunit family
$m\mid 2Pv,\ v\mid 2U$ and the one with $m\mid 2Pv,\ v\mid 2(U+1)$
(for instance $v=m+1,\ m\mid 2P$). The stronger version using
$H_0$ rather than $v$ is useful when $v$ shares factors with the
other digits.

**Inputs and transfer.** By the R1-to-orbit transfer of NB28
(`r09/A-H2-n5`, opening paragraph), these hypotheses give a genuine
bad integer-radicand least onset six: the digit inequalities hold,
$Q>t$, the two exact divisions give the trace equation of C1 and
Lean supplies the radicand equation. In particular
$2\le a<P\le m\le v\le d\le t$. Invoke NB22 (`r07/test1`, C6–C8)
with precisely this least onset, nonunit condition and $m\mid 2Pv$.
In the remainder of C2 set $H=H_0$ (not the matrix quantity),
and use $s$ for the NB22 contact denominator, not the digit $d$.
In NB22 language $H$ is $\operatorname{den}W_{5,0}
=\operatorname{den}X$. Indeed its formulas (C7, C10 step 1) are
$$
 x=W_{4,0}=1+2U\frac{v(m+1)+m}{m},\quad A_0=W_{3,0}=2U+1,\quad
 X=x+d\left(x+A_0+\frac{2m(P+1)}v\right).
$$
Here $x$ is integral since $U\equiv P\bmod m$ and $m\mid2Pv$.
Thus the denominator is as stated. Furthermore
$H\mid x-A_0$: indeed $m(x-A_0)=2Uv(m+1)$, so
$v/\gcd(v,m)\mid x-A_0$, and $H$ divides that quotient.
Hence it suffices to rule out $x\equiv \pm1\bmod H$.

Here is the precise part of NB22 used below. Its C7 forces contact
index one and $J>1$, and C8 (including the exclusion of its $r=0$)
gives positive integers $J,D,c,u,l,w,s,r,B$ satisfying
$$
 1\le D\le J,\quad cu=J^2-1,\quad cl=D,\quad sw=u+l,\quad s>Jl,
 \qquad B=J+sr,\qquad H=Jw+ru .
$$
Also, writing $z=Q-t+1$,
$$
 z=JB+D,\quad tl=s(BH-w),\quad x=(Q+2)J-B,\quad
 H\mid v,\qquad v\le d<t/z .
$$
The strict last bound is NB22 C5, valid since the least onset is
six. In particular
$$
 Dw<J+(D-1)/J,\quad Dw\le J,\quad
 \frac{v}{H}<\frac{s}{Jl}=\frac{J^2-1+D}{wJD}.
 \tag{2.1}
$$
Indeed $s>Jl$ and $sw=u+l$ give the first two assertions, and
$t/z=s(BH-w)/(lz)<sH/(Jl)$ gives the third.

**Congruence.** The contact identities imply
$$
 sH=Bu+Jl,\qquad lx=zsH-Ju.
 \tag{2.2}
$$
For the first use $sw=u+l$; for the second substitute
$Q+2=t+z+1$ and $lt=s(BH-w)$ into $lx$ and use
$D=cl,\ J^2-1=cu$. Thus if $x\equiv\epsilon\bmod H$,
$\epsilon\in\{1,-1\}$, we have a positive integer
$k_0=(Ju+\epsilon l)/H$. Positivity uses $u>l$ from
$J^2-1>D$. Put $h=J-rk_0$. Then
$$
 h(J^2-1)=cJwk_0-\epsilon D,\qquad h\equiv\epsilon D\pmod J.
 \tag{2.3}
$$
We have $0\le h<J$ since $l\le J\le Jwk_0$ and
$hu=Jwk_0-\epsilon l$. This is the short-interval residue squeeze.

**Case $\epsilon=1$.** If $D=J$ then $h=0$, $c=1$ (it divides both
$J^2-1$ and $J$), $l=J$, $w=k_0=1$, $r=J$. Now
$s=J^2+J-1$, $B\equiv0\bmod J$, so $s(BH-w)\equiv1\bmod J$,
contradicting $tl=s(BH-w)$. Otherwise $h=D$ and (2.3) gives
$wk_0=Jl$. Thus $J(w-lr)=Dw$ by $rk_0=J-D$.
By (2.1) $Dw=J$, forcing $c=1$, $l=D$, $w=1+Dr$.
But $sw=J^2-1+D$ now implies $w\mid D-1$; as $w>D$ this forces
$D=1$. Then $w=J$, $s=J$, contrary to $s>Jl$.

**Case $\epsilon=-1$.** Here $h>0$, hence $D<J$, $h=J-D$ and
$$
 rk_0=D,\qquad cwk_0=J(J-D)-1,\qquad w(s-k_0)=l(J+1).
 \tag{2.4}
$$
If $w\ge2$, then $k_0>l(J-1)/2$ from $s>Jl$.
But $k_0\le D\le J/2$ by (2.1), forcing even $J$, $D=k_0=J/2$
and $l=1$ (for $J=2$ too, by the strict inequality).
Then $c=D$ divides $J^2-1$ and $J$, so $D=1$, $J=2$, $w=2$,
$s=2$, violating $s>Jl$. Hence $w=1$. Now
$J(J-D)-1=ck_0\le D^2$ implies $J\le 2D-1$:
at $J\ge 2D$ the only possibility is $J=2,D=1$, which we treat
separately. In that exception $u=3,l=1,s=4,r=1,H=5$ and
$v/H<2$ by (2.1). Otherwise $J\le 2D-1$ also gives $v/H<2$ by
(2.1), since $J(2D-J)>D-1$. Thus **$v=H$**.

The exact denominator gives $\gcd(v,2dm(P+1))=1$. Since
$v\mid A_0+1=2(P+1)(m+1)$, we obtain $v\mid m+1$ and
$m=v-1$ (as $m\le v$, $v>1$). Now $m\mid2Pv$ implies $m\mid2P$.
We cannot have $P=m$, since then $P+1=v$ is not coprime to $v$.
So $P=m/2$. Substituting into $x=1+2U(v(m+1)+m)/m$ gives
$$
 \frac{x+1}H=H^2+3H+1=\frac{zs-k_0}{l},
 \tag{2.5}
$$
where the second equality uses (2.2).

But $H=J+D(J^2-1)/(J(J-D)-1)\le J^2+J-1$, from (2.4) and
$D\le J-1$. Also $z=(J+1)H-J$: substitution of
$s=u+l$, $H=J+ru$ gives $z+J-(J+1)H=D+r(Jl-u)$, zero
by (2.4). We have $s/l=(J^2-1+D)/D\ge J+2$ and $k_0/l\le J-1$.
Therefore
$$
 \frac{zs-k_0}{l}-(H^2+3H+1)
 \ \ge\ 2JH-J^2-3J>0
$$
using $H\ge J+1$ and $J\ge2$. This contradicts (2.5), completing
the proof.

## C3 — PROVED. A radicand cut for length five, including fractional rows

Assume a bad ordered R1.H2.R1.H1 word at length five as in C2, but
**drop** both the nonunit condition and $m\mid2Pv$. Here $J=W_{4,1}$,
$B=W_{4,2}$ refer to these exact row indices whether or not the
strict contact is at index one. Write
$$
 V=v(m+1)+m,\quad x=1+2UV/m,\quad z=Q-t+1,\quad
 b=\operatorname{den}x,\quad j=bJ,\quad h=bB.
$$
Then $b\mid m$, $j,h$ are integers coprime to $b$, and
$$
 G_0=\gcd(bz+j,h+b),\qquad
 C_0=\frac{j(bz+j)-b(h+b)}{G_0},\qquad
 \boxed{\quad F=\frac{V}{\gcd(V,(m/b)C_0)}\mid a,\qquad F<P .\quad}
 \tag{3.1}
$$
Here $F$ depends only on the inner digits and tail; e.g. $J$ can
be computed by the rational formula below. Thus the entire family
$V\ge P\gcd(V,(m/b)C_0)$ is excluded.

**Proof.** The transfer in C2 still applies: its only assumptions
are the bad ordered R1 word, both exact divisions, the trace and
radicand identities and $t<Q$. Use NB22 C1–C2 with this genuine
orbit and least tail at six. The tail field hypothesis there holds
by the upstream `terminal_field`. Since $s_4=z$ is integral, the
Casoratian and recurrence give
$$
 x=(Q+2)J-B,\quad (Q+2)JB-J^2-B^2=Qz-(z-1)^2 .
 \tag{3.2}
$$
Also $b$ clears the row by NB22 C1, and each entry has this exact
denominator by the prime propagation in NB22 C8/C10 step 1, valid
since the Casoratian is integral. The formula for $x$ gives $b\mid m$.

Set $T=vU+m(P+1)$, $L=m+1$, $\mathcal E=1+\alpha$. The two
continuants are $U_3=aU+PL\sqrt k$, $U_4=aT+PV\sqrt k$.
The one-unit cut (as in `r10/T1-nonunit5/s2` C2) is
$$
 \mathcal E^{-1}U_4=zU_4-(vt/d)U_3=aR+PY\sqrt k .
$$
Indeed $x_4=d(\mathcal E-z)/t$ from the last digits, and its
negative conjugate is $vU_3/U_4$ by NB22. Thus
$Y=zV-(vt/d)L$, $LR=UY+mz$ by $LT=UV+m$, and NB22's coefficient
formula for $W_{4,1}$ gives
$$
 J=(LR+UY)/m=z+2UY/m .
$$
The quotient $(U_4-\mathcal E^{-1}U_4)/(U_4+\mathcal E^{-1}U_4)$
equals $(\mathcal E-1)/(\mathcal E+1)$, whose conjugate is its
negative. Cross-multiplying the trace-zero condition therefore gives
$kP^2(V^2-Y^2)=a^2(T^2-R^2)$. We have $V\ne Y$: otherwise the
difference is rational but has norm $-Q N(U_4)<0$, using positive
even-index norm from NB22. Also $V\ne -Y$, as otherwise the sum
is rational and conjugating it gives $\beta_4=\mathcal E$, excluded
by the non-distinguished condition and NB6. Consequently
$$
 Z:=kP^2L^2-a^2U^2
 =\frac{(2aU)^2(x-Jz)}{(x-1)^2-(J-z)^2}\in\mathbb Z .
 \tag{3.3}
$$
Indeed $2LT/m=x+1$, $2LR/m=J+z$, $2UV/m=x-1$ and
$2UY/m=J-z$.

Here is a **monic** integer certificate, which needs no nonvanishing
condition on the contact defect. Put
$$
 C=Jz+J^2-B-1,\qquad W=(z+J)^2-(B+1)^2,\quad
 \gamma=\frac{2aU b C}{x-1}=\frac{a(m/b)(jbz+j^2-bh-b^2)}{V}.
$$
Then
$$
 \boxed{\quad (\gamma-aU(h+b))^2
 =a^2U^2(h+b)^2-Z\big((bz+j)^2-(h+b)^2\big).\quad}
 \tag{3.4}
$$
For a direct polynomial proof set $K=(x-1)(z-JB)-(z-J)C$.
Substituting $x=(Q+2)J-B$ shows that $K$ is $-J$ times the
second equality of (3.2) moved to the left, hence zero. Expansion gives
$$
\begin{aligned}
 &(x-Jz)W(x-1)^2-C((B+1)(x-1)-C)((x-1)^2-(J-z)^2)\\
 &\quad= K\left(BJ-Bxz-J^3+Jx^2-Jx+Jz^2+J+x^2z-2xz\right).
\end{aligned}
$$
As $x>1$, multiplying this zero identity by
$(2aUb)^2/((x-1)^2((x-1)^2-(J-z)^2))$ and applying (3.3) gives
$Z b^2 W=\gamma(2aU(h+b)-\gamma)$, proving (3.4).
The right side of (3.4) divided by $G_0^2$ is integral. A rational
number with integral square is integral by coprime numerator and
denominator. Since $G_0\mid h+b$, this gives
$\gamma/G_0=a(m/b)C_0/V\in\mathbb Z$, exactly $F\mid a$.
Finally $a<P$ gives $F<P$.

On the integral-row nonunit family of C2, $b=1$,
$G_0=\gcd(D,B+1)$, and $C=c(sH+u)$ by the contact identities.
Thus (3.1) says simply
$V/\gcd(V,m c(sH+u)/G_0)\mid a$; in particular the gcd must exceed $v$
since $P\le m$ and $V>m v$.

## C4 — COMPUTED. Ordered counterexamples to the trace-only squeeze

Script: `research\oeis-a233592\rounds\r11\B-rigidity-R1\check.py`.
Run from the repository root with
`py -X utf8 -B research\oeis-a233592\rounds\r11\B-rigidity-R1\check.py`.
All example assertions passed, using integers and `fractions.Fraction`.
The same script also checks both polynomial expansions in the proof
of (3.4) using SymPy over the integers.

* Non-distinguished offset one: $(a,P,m,v,d,t;Q)=(5,7,9,9,10,132;143)$.
  Here $x=1739$, $N=1914$, $X=20879$, $p=1$, $b=145$,
  $r=144$. We have $r>1$, $pr<b$, $b+r\le x$, $Ns<pr^2$,
  $r\equiv x\bmod b$ and every equation of C1. This has the
  second-power shape $y=Q+2$, $X=Q^2+3Q+1$, with offset one
  $P\sqrt{kQ/(Q+4)}=39=a(P+1)-1$. The radicand is
  $k=351/11$, strictly between $25$ and $35$ but not integral.
  The nonsquarefree requirement holds: $147=3\cdot7^2$.
* Distinguished length eight: use the local survivor of
  `r09/C-H1-n8` C7, followed by $s=960$:
  $(7,11,12,17,52,466,949,960)$.
  Then $t=146221250990080$, $Q=146373404799704$,
  $x=152153809625$, $N=456941409344/3$, $X=Q+1$,
  $p=b=r=1$. Both distinguished exact divisions hold,
  $9\mid (Q+4)/\gcd(Q,4)$, and the folded radicand is
  $17564093981002727825544/304898261778564073477$, strictly
  between $49$ and $63$ but not integral.

## C5 — DEAD_END. Limits of the direct generalization

In C1, when $x,X$ are integral and $r>1$, the usual comparison gives
$Ns<pr^2\le br\le x^2/4$: indeed $x-r$ is a positive multiple of
$b$; also $Ns=X-x<pbz$ and $r^2-1=bz(b-pr)\ge bz$.
The upstream triple has a quadratic lower bound on the principal
term in terms of the short residue; R1 has no such bound in general,
as witnessed by the first C4 example. The other branch fixes $r=1$
without using $k$, as seen in C1 and the second example. Neither
example contradicts Sykora, because neither has integral $k$.
C2 and C3 use the additional length-five structure; they do not
exclude all nonunit words or either open second-power offset. I have
no full proof of any of the four Lean steps.
