# B-H1-n7 — distinguished length seven

**Result.** C6–C9 exclude the distinguished branch when its NB25 target
is a semiprime (or prime power), including at $L=7,9$. C8 gives an
unbounded quantitative strengthening; **C11 is the short integer proof
suited to the existing Lean file**. C1–C5 and C10 give additional
restrictions at seven. I have not closed all of $L=7$.

## Setup and prior inputs

I use exactly the ordered positive Lean word at `submit/oeis-a233592.R1.H1.R1.lean`, H1,
at $n=L=7$. Write it $(a,c,d,e,b,w,s)$, with $a=m$ and $d$ **not** the radicand
gap. The given gap places $k$ strictly between $a^2$ and $(a+1)^2$; write
$k=uH^2$, $u>1$ squarefree. The two exact divisions, positive ordered digits,
$s\le t<q$ and radicand equation are precisely the hypotheses checked in
NB19 (`r06/test1` C5) for a genuine least tail. In particular $c>\sqrt k$
(the alternative $k=(a+1)^2-1$ would give an earlier tail by `explicit_two`).
No use is made of the extra nonsquarefreeness hypothesis.

Use NB19 C1 with $I=(c,d,e,b,w)$, $B=0,v=u,K=a^2$. Write
$M(x)=\left(\begin{smallmatrix}x&x\\1&0\end{smallmatrix}\right)$ and
$$
\begin{pmatrix}X&Y\\P&Q\end{pmatrix}=
\begin{pmatrix}1&0\\1&1\end{pmatrix}\prod_{x\in I} M(x),\quad
T=cde b w,\quad S=sP+Q,\quad W=sX+Y.
$$
The following are inputs, not new claims:
$$
z=HT/P\in\mathbb Z,\qquad 0<z<H,\qquad
\lambda=HX/P,\quad \lambda S=HW-z,\quad
a^2-u\lambda^2=2uz\lambda/S.
$$
By NB13, $f=H-z$ satisfies $uf^2<25$; NB25 C3 gives, with
$F=cd+c+d$, $K'=bw+b+w$,
$d\mid zK'$, $b\mid zF$, $e\mid z(c+1)(w+1)$.
These inputs apply to this inner list of length five.

## C1 — PROVED. A compressed Pell equation at the central digit

Let $g=(c+1,e)$ denote the gcd. There is a positive integer $N$ such that
$$
N=\lambda b w g,\qquad
0<D_*:=a^2(bwg)^2-uN^2<
\frac{2u z^2 g^2 b}{c d e}<\frac{2g^2 b}e.
$$
Moreover if $A=a/(a,N_0)$ with $N_0$ the numerator of $a/\lambda$
in lowest terms, then $A^2\mid D_*$. Thus
$$
b> \frac{A^2 c d e}{2u z^2 g^2}.
$$

Indeed, let $(X_i,P_i)^t$ be the first column after the first $i$ inner
digits and initial shear. The determinant identities at $i=1,3$ give
$$
\lambda(c+1)-Hc=\frac{z K'}{dbw},\qquad
\lambda P_3-HX_3=\frac zb,\qquad P_3=eF+d(c+1).
$$
For example, $X P_i-X_i P$ is respectively $ceK'$ and $cdew$ by
multiplication, and $H/P=z/T$. By NB25 C3, $zK'/d$ is integral.
Thus both $\lambda b w(c+1)$ and $\lambda b w P_3$ are integral.
Since $F=d(c+1)+c\equiv-1\bmod (c+1)$, Bezout gives the asserted
integrality with $\gcd(c+1,P_3)=g$. This avoids using the whole
continuant as the denominator of $\lambda$.

Apply NB19 C1 with $S>wP$, $P=HT/z$, $0<\lambda<H$:
$$
D_* = \frac{2uz\lambda (bwg)^2}S
<\frac{2u z^2 g^2 b}{cde}.
$$
The final strict inequality follows from $u z^2<k<c^2\le cd$.
If $a/\lambda=N_0/Q_0$ in positive lowest terms then
$\lambda=aQ_0/N_0$ has reduced numerator $A Q_0$, so $A\mid N,a$.
This proves the last assertion without additional Pell assumptions.

## C2 — PROVED. Primitive compression and a defect exclusion

Take $N_0/Q_0=a/\lambda$ as in C1. Put
$$
g_a=(a,N_0),\quad D_0=N_0^2-uQ_0^2,\quad
r=\frac e{(e,z(w+1))},\quad
\ell=(b,F),\quad B=b/\ell .
$$
Then $r\mid (c+1,e)$ by NB25 C3, and **the reduced denominator of**
$\lambda$ **divides $w r\ell$**. In fact the second cut has
$X F-X_2 P=-cdb(w+1)$, so
$$
\lambda F-HX_2=-\frac{z(w+1)}{e w}.
$$
Consequently $\lambda w r F$ and, by C1, $\lambda w b g$ are integral,
where $g=(c+1,e)$. The gcd of their two multipliers is
$wr\gcd(F,bg/r)=wr\ell$ because $\gcd(F,g)=1$.

Let $L_0=wr\ell/(N_0/g_a)$, now a positive integer. Because
$a^2-u\lambda^2>0$, $D_0$ is a positive integer. Its small-divisor
property $D_0\mid4u$ is also NB17 (`r05/B-pell-odd` C1, since the
distinguished ray there is $aP/(HX)=a/\lambda$); only positivity
is needed here. Substituting $wr\ell$ for $bwg$ in C1's bound gives
$$
D_0 (a/g_a)^2 L_0^2 B^2
< \frac{2u z^2 r^2 b}{c d e}.
\tag{1}
$$
In particular, writing $t_0=(c+1)/r$ (not the terminal digit),
$$
f\sqrt u<
2+\frac{t_0}{t_0+1}+
\min\left\{\frac{2t_0}{t_0+1},
\frac{4g_a^2}{D_0 L_0^2 B^2 t_0(t_0+1)}\right\}.
\tag{2}
$$

To prove this, note $d\ge c+1$, $e\ge d+1$ by NB19 C3: the
content of an equal adjacent pair is at least $c>z$. Thus $e>c+1$,
so $e\ge (t_0+1)r$. From NB13,
$f\sqrt u<\sqrt k(1/c+1/d+1/e+1/b+1/w)$.
Here $\sqrt k<c$, giving $2+t_0/(t_0+1)$ for the first three terms
and $2t_0/(t_0+1)$ for the last two. Alternatively (1) gives
$$
\frac{2\sqrt k}{b}<
\frac{4 g_a^2}{D_0 L_0^2 B^2}
\frac{u z^2}{a^2}\frac{\sqrt k}{c}
\frac{r^2}{de}
<
\frac{4g_a^2}{D_0 L_0^2 B^2 t_0(t_0+1)},
$$
since $z\le H-1$ implies $z\sqrt u<\sqrt k-1<a$.

**Consequences.** If $g_a\le L_0 B\sqrt{D_0}$ then $f\sqrt u<7/2$.
Indeed, at $t_0=1$ use the first term of the minimum; for $t_0\ge2$
the second gives at most $2+(t_0^2+4)/(t_0(t_0+1))\le10/3$,
by $(t_0-2)(t_0+6)\ge0$. In particular, **if $4uf^2\ge49$ then
$\gcd(a,N_0)>1$**, excluding every coprime target in this range.
If $2g_a\le L_0 B\sqrt{D_0}$ then (2) gives $f\sqrt u<3$,
since $t_0^2+1\le t_0(t_0+1)$. No upper bounds on digits are imposed.

## C3 — PROVED. A terminal restriction without assumptions on the target

The second cut gives another useful exclusion independent of the
prime support of $a$. If $e\mid z(w+1)$ and $b\le 2e$, then
$$
N_0=a b w,\qquad b\mid F,\qquad w\mid P_3,\qquad
D_0\le3,\qquad b>\frac{D_0 c d e}{2u z^2}.
$$
In particular such a word is excluded if $a\nmid N_0$, or if
$b\nmid F$ or $w\nmid P_3$. Indeed here $r=1$ and (1) gives
$D_0 (A L_0 B)^2<2 b/e\le4$. Positivity and integrality give
$A=L_0=B=1$. Thus $\ell=b$, $N_0=g_a b w=a b w$, and the reduced
denominator of $\lambda$ is exactly $b w$. But $\lambda bP_3$
is integral by C1; this proves $w\mid P_3$. The remaining assertions
follow from (1).

## C4 — PROVED. Two simultaneous splitting tests with the same small norm

For any candidate primitive norm $D_0$ above, the following tests
can be applied together, with no dependence on the unknown final digits.

* Every odd prime $p$ with $v_p(Hc)>v_p(z)$ must have
  $-u$ and **$2D_0$** both nonzero squares modulo $p$.
* For an odd prime $p\mid g_a$, either $p\mid D_0$ or
  **$-uD_0$** is a nonzero square modulo $p$. If $2\mid g_a$ then
  $D_0+u\equiv0\bmod4$.
* If $D_0$ is odd then $v_2(Hc)\le v_2(z)$.

In particular the second test yields an upper bound for $g_a$ from
$a,u,D_0$ alone: drop every inadmissible prime power from $a$.
It can be inserted in (2) in place of $g_a$, taking $L_0=B=1$
for a necessary test that needs no inner digits.

Proof: NB17 C1 gives $q+4=4N_0^2/D_0$; C2 of the same accepted result
gives $q+2=2H W/z$ (here $W=C_L$). These apply by the genuine
odd distinguished tail and integral nonsquare $k$ in the setup.
Thus
$$
D_0 H W=z(2N_0^2-D_0),\qquad c\mid W.
$$
An odd prime of the first test must have
$v_p(2N_0^2-D_0)>v_p(D_0)$. If $p\mid D_0$, then
$v_p(D_0)=1$ since $D_0\mid 4u$ and $u$ is squarefree.
Also $p\mid N_0$ would then follow, leaving valuation exactly one,
impossible. Therefore $2N_0^2\equiv D_0\not\equiv0\bmod p$
and $N_0^2+uQ_0^2\equiv0\bmod p$, proving both assertions since
$Q_0$ cannot vanish modulo $p$. The third test follows directly from
the same identity. For the second test, reduce
$N_0^2-uQ_0^2=D_0$ at a prime of $g_a$, which divides $N_0$
but not $Q_0$. For odd $p\nmid D_0$ this gives
$-uD_0\equiv (u Q_0)^2\not\equiv0\bmod p$. At 2 use $Q_0^2\equiv1\bmod4$.

## C5 — COMPUTED. Exact case division and symbolic check

Run `py -X utf8 -B verify.py` in this folder. The script checks the
polynomial identities using SymPy's exact expansion or cancellation.
It enumerates the **20** pairs $u>1$ squarefree, $f\ge1$, $uf^2<25$,
and gives these primitive norm candidates for each $u$:

| $u$ | positive unit $(R,S')$ | $D_0$ |
|---:|:---|:---|
|2|3,2|1,2|
|3|2,1|1,6|
|5|9,4|1,4,5,20|
|6|5,2|1,3|
|7|8,3|1,2|
|10|19,6|1,10|
|11|10,3|1,22|
|13|649,180|1,4,13,52|
|14|15,4|1,2|
|15|4,1|1,10|
|17|33,8|1,17|
|19|170,39|1,38|
|21|55,12|1,4,7,28|
|22|197,42|1,11|
|23|24,5|1,2|

Coverage: each displayed $\epsilon=R+S'\sqrt u>1$ has
$R^2-u(S')^2=1$ by integer arithmetic; it need not be fundamental.
For each divisor $D$ of $4u$, any primitive solution $x^2-u y^2=D$
with $x>0$ has $x+y\sqrt u>0$ and positive conjugate. Multiplying
by an integer power of $\epsilon$ puts it in
$[\sqrt{D/\epsilon},\sqrt{D\epsilon}]$ because successive powers
have ratio $\epsilon$. The operation preserves both coprimality and
integrality (its integral matrix has determinant one). Both conjugates
then lie in this interval. Their difference gives
$y^2\le D(R-1)/(2u)$. Changing the sign of $y$ is harmless, so the
script's nonnegative finite search covers all possibilities.

Two further exhaustive applications of the inequalities:

1. If $g_a=1$ and $uf^2>9$, (2) forces $D_0=1$ and leaves only
   $(u,f,t_0)=(3,2,1),(10,1,1),(10,1,2),(11,1,1),(11,1,2)$.
   Take $L_0=B=1$ to relax (2); for $t_0\ge4$ its bound is at
   most $2+(t_0^2+4)/(t_0(t_0+1))\le3$, so only $1,2,3$ are tested.
2. If $r=1$ and $uf^2\ge16$ then NB13 gives
   $4\le f\sqrt u<3+2e/b$, so $b<2e$. By C3, $A=L_0=B=1$
   and $D_0<2b/e$, hence $f\sqrt u<3+4/D_0$.
   The table and the latter test leave only $D_0=1$, except for
   $(u,f)=(2,3),(23,1)$ where $D_0=2$ also remains.

All bounds compared by squaring have positive sides. These lists
make **no assertion of existence** of words in the remaining cases.

One application that does not require knowing any digit: **$u=13$,
$29\mid H$ is excluded at length seven**. Here $f=1$ by NB13, so
$29\nmid z$. Each listed $D_0=1,4,13,52$ is a square mod 29
($10^2\equiv13$), whereas $2$ is not ($2^{14}\equiv-1$; squares
of units have 14th power 1 by Fermat at the prime 29).
This violates C4 even though $-13\equiv4^2\bmod29$ passes NB13's
original odd-prime test. Also for $u=13$, any odd $a$ supported
only on primes $p\equiv3\bmod4$ with $13$ a nonzero square mod $p$
forces $g_a=1$ by C4 and the table, and is excluded by C2.

## C6 — PROVED. The primitive target cannot divide the final pair

**This is the key obstruction, sharpened below.** With $N_0/Q_0=a/\lambda$
in lowest terms, one necessarily has
$$
\boxed{\qquad N_0\nmid b w.\qquad}
$$
This is an elementary result independent of $f,u$ case tables.

Suppose $N_0\mid b w$, and write $j_0=b w/N_0$. By the positive
primitive Pell norm and the bound of C1 applied directly to $bw$,
$$
a^2 D_0 j_0^2=(a^2-u\lambda^2)(bw)^2
<\frac{2u z^2 b}{cde}<\frac{2a^2 b}{cde}.
$$
Here $z\sqrt u<a$ as in C2. NB25 C3 gives $b\mid z F$. Since
$z<c\le d$ and $e\ge c+2$, we have
$zF/(cd)=z(1+1/c+1/d)<c+2\le e$. Hence
$$
1\le D_0 j_0^2<2b/(cde)\le 2zF/(cde)<2.
$$
This forces $j_0=D_0=1$ and $b>cde/2>zF/2$. Thus **$b=zF$**
and $N_0=bw$. Also
$$
e<2z\left(1+\frac1c+\frac1d\right).
\tag{3}
$$
We now rule this out without assuming $\gcd(a,N_0)=1$.

As $c(1+1/c+1/d)< c+2\le e$, (3) gives $c<2z$.
It follows that $z\ge3$: otherwise $c^2<4z^2\le 2(z+1)^2$
for $z=1,2$, contrary to $c^2>uH^2\ge2(z+1)^2$.

The third cut now reads $\lambda P_3=HX_3+1/F$. Form the integer
$$
I=F(a^2P_3^2-uH^2 X_3^2)-2uH X_3
=\frac uF+\frac{2u z\lambda F P_3^2}{S}.
$$
This is the primitive-gap argument of `r08/test1` C12 in the
particularly simple case $b=zF$; the identity follows by squaring
the cut and using NB19 C1. Now $S>w^2 bP_3$ since $s\ge w$ and
$P=w(bP_3+eF)+bP_3$. Further
$P_3<H c d e/z<2H F$ by $P/T=H/z$ and (3). Using $w\ge b=zF$
and $F>c^2>uH^2$ gives
$$
0<I<
\frac uF+\frac{2u H P_3}{w^2}
<\frac uF\left(1+\frac{4H^2}{z^2}\right)
<\frac{1}{H^2}+\frac4{z^2}<1 .
$$
The last inequality uses $H>z\ge3$. This contradicts integrality.

## C7 — PROVED. The NB25 three-prime threshold holds at length seven

**$N_0$ has at least three prime factors counted with multiplicity,
at least two distinct.** In the notation of NB25 C15–C17, even
the stronger $(N_0,E')>1$ is necessary. This extends the odd-length
conclusion of C17 to $L=7$ without a search.

Indeed NB25 C16 identifies the odd target as the reduced numerator
of $(q+4)/\sqrt{q(q+4)/u}$, equal to $N_0$ by NB17 C1.
The full division in NB25 C15 is applicable: this is a genuine
distinguished least tail with $i=L-1=6$, ordered positive digits,
and the final two digits $b,w$ of the truncated rational word
are unequal by NB19 C3. That result gives
$$
N_0/(N_0,E')=r_1r_2,\qquad (r_1,r_2)=1,\quad
r_1>1,\quad r_2>1,\quad r_1\mid b,\quad r_2\mid w.
$$
Here the last divisibilities follow from its $r_1\mid e_{i-2}$,
$r_2\mid H_{i-2}$ and $b=L_0' e_{i-2}, w=L_0' H_{i-2}$ with
$L_0'$ the penultimate multiplier. Thus $(N_0,E')=1$ would give
$N_0\mid bw$, contrary to C6. The claimed factor counts now follow.

## C8 — PROVED. Quantitative strengthening: an unbounded early payment

In fact put $T_0=N_0^2/(D_0 b^2w^2)$. Then
$$
\boxed{\quad F<4T_0^2\big((z/H)^2+4T_0\big),\qquad
\frac{N_0}{bw}>\sqrt{D_0}\max\{1,(F/20)^{1/6}\}.\quad}
$$
This implies C6 and C7, and also
$$
(N_0,E')\ \ge\ N_0/(N_0,bw)\ \ge\ N_0/(bw),
\qquad
\frac{g_a r}{L_0 B}=\frac{N_0}{bw}.
$$
In particular C2's first- and middle-digit cancellations must together
grow at least as a constant times $c^{1/3}$, **regardless of the sizes
of the later digits**. The first inequality follows from the divisibility
$N_0/(N_0,E')\mid bw$ in C7.

Proof. Set $J=zF/b$, a positive integer by NB25 C3,
and $\alpha_0=F/(cd)$. As in C6, without the assumption $N_0\mid bw$,
$$
a^2/T_0=(a^2-u\lambda^2)(bw)^2<
\frac{2u z^2 b}{cde}<\frac{2a^2 b}{cde},\qquad
J<\frac{2T_0 z\alpha_0}{e}.
\tag{4}
$$
This time $\lambda P_3=HX_3+J/F$. As in C6,
$$
1\le F(a^2P_3^2-uH^2X_3^2)-2uH X_3J
=\frac{uJ^2}{F}+\frac{2uz\lambda F P_3^2}{S}
< \frac{u J^2}{F}\left(1+\frac{2H J P_3}{F z^2}\right).
\tag{5}
$$
Here $S>w^2 bP_3$, $\lambda<H$, $w\ge b=zF/J$. The lower bound
again uses the positivity of both summands and integrality.
Now $\alpha_0 c= c+1+c/d<c+2\le e$, and
$P_3/(cde)<P/T=H/z$ by the positive recurrence (already
$P>w bP_3$). Therefore (4) implies
$$
u J^2 <4T_0^2(z/H)^2,\qquad
\frac{2H J P_3}{F z^2}<
\frac{4T_0 H P_3}{z c d e}<4T_0(H/z)^2 .
$$
The first inequality also uses $uH^2<c^2$. Inserting both in (5)
proves the boxed bound for $F$.

If $T_0\le1$ this gives $F<20$. Since $H\ge2$ and $c>H\sqrt u$,
we have $c\ge3$, $d\ge c+1$. Thus $F<20$ forces $(c,d)=(3,4)$,
$F=19$, $H=2$ and $z=1$. But then the same bound gives $F<17$.
So $T_0>1$, and $F<20T_0^3$ gives the other asserted bound.

## C9 — PROVED. The same obstruction holds at every odd $L\ge7$

This strengthening costs only a change of prefix. For any such
distinguished `H1` word with the same hypotheses, write $n=L-2$
for the (odd) inner length and let the inner digits be
$(d_1,\ldots,d_{n-3},e,b,w)$. Set
$c=d_1$, $d=d_2$, $U=\prod_{j=1}^{n-3}d_j$, $F=P_{n-3}$ and
$P_*=P_{n-2},X_*=X_{n-2}$ for the shear and prefix convention
in C1. Retain $N_0,D_0,T_0$ as above, and $T=U e b w$.
Then **both boxed estimates of C8 hold**, as does C7. This
includes $L=9$ and recovers the odd part of NB25 C17 at longer
lengths without numerical searches.

Indeed, the ordered word, exact divisions, nonsquare integral radicand
and $s\le t<q$ again meet NB19 C1, C3, C5 and NB25 C3, C6:
$c>\sqrt k$, inner digits strictly increase, $J=zF/b$ is integral,
and $\lambda P_* = HX_* + z/b$. Here C6 of `r08/test1` uses
the odd parity, hence $B=0$ in its notation and its $G=X_*$.
The last two matrix factors give
$P=w(bP_*+eF)+bP_*$ and $P_* /(Ue)<P/T=H/z$.
Moreover the normalized two-term recurrence from NB19 C5 gives
$$
\alpha_0=F/U\le\prod_{j=1}^{n-3}(1+1/d_j)
\le\prod_{j=1}^{n-3}\frac{c+j}{c+j-1}
=\frac{c+n-3}{c}\le e/c .
$$
For the first inequality the normalized values are increasing and each
increment is the normalized value two steps earlier divided by the new
digit, with first value $1+1/c$. Thus $uH^2\alpha_0^2<e^2$.
Now (4)–(5) and the two estimates following them apply verbatim with
$cd$ replaced by $U$ and $(P_3,X_3)$ by $(P_*,X_*)$. Finally
$F\ge P_2=cd+c+d$ by the positive recurrence, strictly if $n>5$.
The $T_0\le1$ contradiction therefore still applies. C7 uses exactly
the same final two digits of the full rational word, and NB25 C15
holds here because $i=L-1\ge6$ and $b<w$.

## C10 — PROVED. Three factors at length seven force a prime dichotomy

Return to $L=7$ and the notation of C2. Then
$$
g_a r\mid (N_0,E').
$$
If $N_0$ has exactly three prime factors counted with multiplicity,
**exactly one of $g_a,r$ is prime and the other is 1**. If moreover
$uf^2\ge16$, then **$a,b,w$ are three distinct primes,
$N_0=abw$, $D_0\in\{1,2\}$**, and $D_0=2$ is possible only for
$u=23$.

Proof: put $h=N_0/g_a=\operatorname{den}(\lambda)$. At each prime $p\mid r$,
the correction $z(w+1)/(ew)$ in C2 has denominator valuation
$v_p(r)+v_p(w)$, directly by $v_p(e)>v_p(z(w+1))$.
Since $p\nmid F$, $\lambda$ has the same denominator valuation.
Thus $r\mid h$ and $(r,L_0)=1$ since $\ell\mid F$ and $L_0=wr\ell/h$.
Also $B\mid z$ by $b\mid zF$.

In the full rational division of NB25 C1, C14–C15, applicable as in C7,
the initial reduced fraction is $H N_0/Q_0$. Write
$J_*=(H,Q_0)$, so its numerator is $p_*=(H/J_*)N_0$,
and $(J_*,N_0)=1$. The first complementary factor is
$$
e_0=(a,p_*)=g_a\,D',\qquad D'=(a/g_a,H/J_*),
$$
since $(a/g_a,h)=1$. In particular $(D',r)=1$. Write
$E'=e_0 E_3$ for the product through the three inner digits $c,d,e$,
and $\gamma=(b,w)$. The final two complementary factors multiply to
$bw/\gamma$: in NB25 C14 their values are $e_{i-2}=b/\gamma$
and $w$, since the reduced penultimate rational is $b(w+1)/w$.
Hence NB25 C15's exact equality $N_0 z=J_* E$ reads
$$
N_0 z=J_* E' b w/\gamma,\qquad
J_* D' L_0 E_3=\gamma (z/B)r,
$$
using $N_0/(bw)=g_a r/(L_0 B)$. All factors in the second equality
are integers and $(r,J_* D' L_0)=1$. Consequently $r\mid E_3$,
proving the claim since $r\mid h$.

Now $g_a r>1$ by C8, and C7 supplies at least two further factors
counted with multiplicity outside $(N_0,E')$. If the total is three
then $g_a r$ is prime, giving the dichotomy. If $uf^2\ge16$,
C2 forces $g_a>1$ and so $r=1$. As in C5, $b<2e$, hence by C3
$N_0=abw$. Since $a\ge2$ and $a<c\le b<w$, all three factors are
distinct primes. For the norm possibilities use the exhaustive C5 list;
$u=2,D_0=2$ would force $N_0$ even, whereas $uf^2\ge16$ and
$H>f$ give $a\ge4$, so all three primes are odd.

## C11 — PROVED. Integer version of the obstruction, via `middle_dvd`

At $L=7$ (and by the same prefix change as C9) one has the entirely
polynomial necessary conditions
$$
\boxed{\quad q+4>4(bw)^2,\qquad
4F(bw)^6<(q+4)^2((bw)^2+q+4).\quad}
$$
Here is a direct proof in the style of the submitted Lean reduction.
After the digit inequalities it uses **no field factorization, valuation
or Pell theory**. Write $U=cd$ (or C9's prefix product), $V=Ue$,
$T=Vbw$, $P_*=P_3$, $X_*=X_3$ (or the starred prefix in C9).
The needed size assumptions are $c^2>k$ and $c F\le V$ as already
checked for our words; also $F\ge19$. The following argument
recovers them from the integer hypotheses directly.

The last matrix has first column $(aS,W)^t$ and second column
$(a s P,s X)^t$, determinant $-a s T$. Thus `odd_norm` (positive
$W$, determinant as stated, exact $t$ division, radicand relation)
after cancelling $(as)^2$ gives
$$
R=kW^2-a^2 S^2,\qquad P^2 R=k T^2 .
$$
Since $P>T>0$ by the positive continuant recurrence, $0<R<k$.
Also $R<a^2$: the rational $kT/P$ has
integer square $kR$ and so is integral (reduce to lowest terms).
Hence $(\sqrt k-\sqrt R)^2=k+R-2kT/P$ is a positive integer, at
least 1. Equivalently the entirely integral proof supposes
$a^2\le R<k<(a+1)^2$; then $k-R\le2a$ and
$(k-R)^2=(k+R-2kT/P)(k+R+2kT/P)>4a^2$, a contradiction.

This also gives $a\ge2$ and rules out any adjacent equality in the
word: $M(x)^2$ has content divisible by $x$, so equal neighbors
$x,x$ would give $x\mid W,aS$ and $x^2\mid R$, impossible as
$x\ge a$. Hence $c\ge a+1$ implies $c^2>k$, $c\ge3$, $d\ge4$
give $F\ge19$, and $cF=cd(c+1+c/d)<cd(c+2)\le V$
(for longer prefixes use the elementary product bound in C9).

**Single use of `middle_dvd`.** Take its parameters
$$
d_{\rm Lean}=b,\quad u_{\rm Lean}=ewF,\quad
v_{\rm Lean}=P_*(w+1),\quad
Z_{\rm Lean}=R F^2,\quad L_{\rm Lean}=k U^2.
$$
Indeed $P=ewF+bP_*(w+1)$ gives exactly the required norm equality.
For any $g\mid b,ewF$, let $g_0=(g,ew)>0$.
Then $g/g_0\mid F$ by Euclid and $g_0\mid b,ew$. Apply `row_dvd`
to the final four digits $e,b,w,s$ and each of the two earlier rows
(arbitrary initial values are allowed). It gives $g_0\mid W,aS$,
so $g_0^2\mid R$ and $g^2\mid R F^2$. The `middle_dvd` conclusion is
therefore $b^2\mid R F^2$. In particular
$$
M=\frac{k T F}{P b}\in\mathbb Z,
\qquad M^2=k R F^2/b^2 .
$$

**Integer gap.** The determinant gives $PW-XS=T$ and the exact
$q$ division gives $q=2SX/T$ by cancelling
$E+\delta=2(asP)W$ in the original hypotheses. Substituting in the
norm equation yields
$$
\Delta=a^2-kX^2/P^2=\frac{2k T X}{P^2 S},\qquad
\frac{a^2}{\Delta}=\frac{q+4}{4}.
$$
Use the two-digit cut $XP_*-X_*P=T/b$ to form the positive integer
$$
I=F(a^2P_*^2-k X_*^2)-2 X_* M
= R F/b^2 + \Delta F P_*^2 .
$$
Since $X<P$, $S>w^2 b P_*$, $T P_*<PV$, $w\ge b$,
$$
1\le I< RF/b^2+2kFV/b^3.
$$
Put $T_0=(q+4)/(4b^2 w^2)$. Since $S>wP$,
$$
a^2/T_0=\Delta b^2w^2< 2R b/V<2a^2 b/V.
$$
Thus $V/b<2T_0$. Multiply the gap bound by $F$ and use
$k F^2<V^2$ to get
$$
F<\frac{k F^2}{V^2}\left(\frac Rk (V/b)^2+2(V/b)^3\right)
<4T_0^2(R/k+4T_0).
$$
This proves the second boxed condition immediately by clearing
denominators. For $T_0\le1$, the C8 exceptional pair $(c,d)=(3,4)$
would give $F=19$ and $k<9$. Then $R/k<3/4$ since
$R<a^2$, $a\le2$ and $k\ge a^2+1$; the last bound yields $F<19$.
This proves the first condition too. To recover C6 simply use NB17
$q+4=4N_0^2/D_0$ with $D_0$ a positive integer.

The same `py -X utf8 -B verify.py` run documented in C5 also checks
the C6–C11 identities, including the symbolic general-prefix determinant,
the normalized gap, the full-division cancellation, the $q$ formula and
both integer norm substitutions. The $F<20$ check enumerates all
$3\le c<d<20$ (larger digits already force $F\ge20$).

**Remaining gap.** The integer gap is too small when the target is
supported by the final pair, but can grow when $g_a r$ grows. Neither
the gcd argument nor the primitive norm and splitting tests above rule
out that possibility. In particular three or more prime factors of the
target have not been excluded in general.
