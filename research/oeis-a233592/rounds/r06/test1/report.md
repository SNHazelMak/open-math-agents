# Round 6, test 1 — parity-free distinguished endpoints

**Result.** C1–C2 close the distinguished branch at length five
and recover length six without a parity split in the obstruction.
C3–C6 hold at all indicated lengths. C7 is exact computation only;
C8–C9 explain the remaining gap. **R1.H1 is not closed**: odd
$L\ge7$ and even $L\ge8$ remain; this is not a result about R1.H2.

## C1 — PROVED. The two parities have the same norm equation

Use exactly `upstream/oeis-a233592.R1.lean`, `H1`: $L$ is its $n$,
$a=m=b_0$, $k=a^2+d$ with $1\le d\le2a$, $s=b_{L-1}$.
Write $k=u j^2$, $u>1$ squarefree; this exists by prime factorization
and $a^2<k<(a+1)^2$. In this report $n$ counts the following **inner**
digits, not the full word:

| $L$ | $I=(d_1,\ldots,d_n)$ | $H$ | $B$ | $v$ | $K$ |
|---|---|---:|---:|---:|---:|
| odd | $b_1,\ldots,b_{L-2}$ | $j$ | $0$ | $u$ | $a^2$ |
| even | $b_2,\ldots,b_{L-2}$ | $a$ | $b_1$ | $1$ | $k B^2$ |

Thus $n$ is odd, $H\le d_1\le\cdots\le d_n\le s$. Define
$$
\begin{pmatrix}X&Y\\P&Q\end{pmatrix}
=\begin{pmatrix}1&0\\1&1\end{pmatrix}
\prod_{i=1}^n\begin{pmatrix}d_i&d_i\\1&0\end{pmatrix},
\quad p=\prod d_i,\quad W=sX+Y,\quad S=sP+Q .
$$
The determinant gives $YP-XQ=p$, $WP-XS=p$.
Put $z=Hp/P$, $\lambda=H(B+X/P)$. Then
$$
\boxed{K/v=\lambda(\lambda S+2z)/S,\quad
\lambda S=H(BS+W)-z,\quad 0<z<H,\quad z\in\mathbb Z.}
$$

Here is a direct proof avoiding any orbit or unit-branch assumptions.
Denote the top and bottom first-column entries at indices $L-1,L$
by $(A',C')$ and $(A,C)$. The second column at $L$ is $(sA',sC')$,
and $\Delta=|AC'-CA'|$ is the product through digit $b_{L-2}$.
The exact `H1` division defining $t$ gives $t=2sA'C'/\Delta$.
Substitution in the radicand equation gives
$$
k=\frac{AA'(AC'+\Delta)}{CC'(CA'+\Delta)}.
$$
For odd $L$ we have $(A',C')=(aP,X)$, $(A,C)=(aS,W)$,
$\Delta=ap$, so $AC'+\Delta=CA'$ and
$k=a^2 SP^2/[X(PW+p)]$. Hence
$a^2/u=j^2X(PW+p)/(P^2 S)$, as claimed. For even $L$ the corresponding
pairs are $(a(BP+X),BP)$, $(a(BS+W),BS)$ and $\Delta=aBp$.
Since $AC'=CA'+\Delta$, we obtain
$kB^2=a^2(BP+X)((BS+W)P+p)/(P^2 S)$, again the claimed formula.
In both cases $z^2=H^2(BS+W)^2-KS^2/v$ has squarefree reduced
denominator. A rational square has square denominator, so $z$ is
integral. Positivity and $P>p$ follow immediately by multiplying the
bottom row through the digits.

## C2 — PROVED. The three-digit obstruction closes $L=5,6$

Retain the matrix definitions for $n=3$, write $I=(c,d,e)$, and
allow arbitrary positive integers $H,z,s$, nonnegative integral $B$,
with $zP=Hp$. If $\lambda(\lambda S+2z)/S$ has squarefree reduced
denominator, **$d\mid z$**.

Indeed, expansion gives
$$
zd(c+1)(e+1)=(Hd-z)ce,\quad
\lambda=H(B+1)-\frac{z(e+1)}{ce},\quad S=(s+1)P-d(c+1).
$$
Fix a prime with $D=\operatorname{ord}(d)>Z=\operatorname{ord}(z)$,
and put $U=\operatorname{ord}(c+1)$, $V=\operatorname{ord}(e+1)$.
Then $\operatorname{ord}(ce)=D+U+V$, because $Hd-z$ has valuation
$Z$. Thus $\operatorname{ord}(\lambda)=Z-D-U<0$ and
$\operatorname{ord}(P)\ge 2D+U+V-Z>D+U$ from $zP=Hcde$.
It follows that $\operatorname{ord}(S)=D+U$. Also $\lambda P=H(BP+X)$
is divisible by the prime to power $D$ by the two valuation formulas.
Therefore, modulo that power,
$$
\lambda S\equiv-\lambda d(c+1)\equiv Hd-z\equiv-z .
$$
Consequently $\operatorname{ord}(\lambda S+2z)=Z$ even at 2, and
the norm expression has valuation $2(Z-D-U)\le-2$, impossible.
This proves the divisibility. In C1, $d\ge H>z$, a contradiction.
In particular the distinguished length **five**, previously open, is
excluded with no bound on $j$; the even result recovers NB16.

There is also a shortcut using (2) below. With $D>Z$, the displayed
Egyptian identity gives $\operatorname{ord}(ce)\ge D$. Every entry
of the matrix is a sum of terms divisible by either $d$ or $ce$,
so its content has valuation at least $D$, contradicting (2).

## C3 — PROVED. Two endpoint tests at all odd inner lengths

Reduce $\lambda=N/h$ with positive denominator, and let $N_0=N-HBh$.
Then $\gcd(N_0,h)=1$. Since $\lambda P,\lambda Q$ are integral,
$h\mid\gcd(P,Q)$, and
$$
N_0 P/h=HX,\qquad N_0 Q/h=HY-z.
$$
Writing $D=K h^2-v N^2$, C1 implies
$$
0<D=\frac{2vzNh}{S}\le\frac{2vzNh}{d_nP+Q},\qquad
D\equiv-vN^2\pmod{h^2},\qquad D\mid 2vzN .
$$
In particular the spacing test is valid in both parities (the
*least strictly positive* lift, not the residue zero, is required).

Squarefree denominator gives additional conditions depending on
**neither** $B$ **nor** $s$ nor $v$. At each prime $\ell\mid h$ write
$L'=\operatorname{ord}_\ell h>0$, $Z=\operatorname{ord}_\ell z$,
$T=\operatorname{ord}_\ell(P/h)$, $J=\operatorname{ord}_\ell H$ and
$\delta=\operatorname{ord}_\ell 2$. Then
$$
\boxed{\operatorname{ord}_\ell(HY+z)
\ \ge\ \min(T,\,\delta+Z+L'+\min(J,L'-1)) .} \tag{1}
$$
In particular $\gcd(h,P/h)\mid HY+z$.
Indeed, $\operatorname{ord}_\ell D=\operatorname{ord}_\ell v\le1$
since $h^2$ is divisible by $\ell^2$. Thus $\operatorname{ord}_\ell S
=\delta+Z+L'$. Also
$\lambda+2z/S=K/(v\lambda)$ has valuation at least $L'-1$.
Multiply by $S$ and use
$$
(\lambda+2z/S)S=HY+z+sHX+HBS,\qquad
\operatorname{ord}_\ell(HX)=T,
$$
to prove (1).

A consequence stronger than bare matrix-content divisibility is
$$
\boxed{\gcd(HX,HY,Q)\mid z,\qquad
\gcd\!\left(h,\frac{H\gcd(X,Y)}{\gcd(H\gcd(X,Y),z)}\right)=1.} \tag{2}
$$
Indeed, whenever $HX,HY$ have valuations both strictly larger than
$Z$, a prime of $h$ is impossible by (1), since $HY+z$ has valuation
exactly $Z$. At such a prime $N_0 Q/h=HY-z$ now gives
$\operatorname{ord}_\ell Q\le Z$. This proves both assertions.
As $d_1$ divides $X,Y$ while $d_n\mid Q$, this includes
$\gcd(Hd_1,d_n)\mid z$. Any product of contents of disjoint consecutive
digit blocks divides $z$ as well, since it divides every entry of
the full matrix. For example the product of $\gcd(d_i,d_{i+1})$
over any matching of adjacent pairs divides $z$.

The round-five `A-defect-even` C9 counterexample to the single-cut
test, $I=(4,6,32,34,559),H=3,z=2$, is killed by (2):
$\gcd(HX,HY,Q)=4$. The new tests are necessary, not sufficient.

## C4 — PROVED. A simultaneous splitting obstruction at every rational shift

For any nonzero signed integer $C$, write $C=b^2 c$ with $b>0$ and
$|c|$ squarefree. Call an odd prime *bad for $C$* if it divides $c$
or if $-c$ is not a square modulo that prime. Write $B_c(m)$ for the
part of $m$ supported on those primes, as in NB13. For **every** pair
of coprime integers $r,t$ with $t>0$ (unrelated to the `H1` terminal
digit), put
$$
R=tH(BP+X)-rP,\quad T=tH(BQ+Y)-rQ,\quad G=\gcd(R,T),
\qquad C=v(t^2 K-vr^2).
$$
Here $C\ne0$ because $K/v$ is not a rational square, and $G>0$
by the nonzero determinant. Then
$$
\boxed{B_c(G)\mid z\gcd(z,b).} \tag{3}
$$
In particular, with $G_0=H\gcd(X,Y)$, the following **prefix-only**
obstructions hold:

* Odd length: $B_u(G_0)\mid z$. This replaces $j$ by
  $j\gcd(X,Y)$ in the underlying NB13 splitting obstruction.
* Even length: write the initial radicand gap $k-a^2=b_*^2 d_*$
  with $d_*$ squarefree. Then $B_{d_*}(G_0)\mid z\gcd(z,b_*)$.
  Here it is the **gap**, not the radicand, that governs splitting.

Since $H d_1\mid G_0$, these conditions already test the first
inner digit. For instance in odd length if every odd prime of the
odd integer $b_1$ is bad for $u$, the length is impossible because
$b_1\mid z$ but $b_1\ge H>z$. In even length the analogous exclusion
holds for odd $b_2$ and squarefree gap with every prime of $b_2$ bad
for the gap. These are unbounded-length exclusions.

**Proof.** Set $J=tN-rh$. The second-column determinant and C3 give
$$
JQ/h=T-tz,\quad JP/h=R,\qquad
tD(sR+T)=zU,\quad U=(t^2K-vr^2)h^2+vJ^2=t^2D+2vtNJ.
$$
For the third identity use $JS/h=sR+T-tz$ and $DS/h=2vzN$.
At a bad prime $\ell$, write $\nu=\operatorname{ord}_\ell$.
The crucial equality is
$$
\nu(vU)=\nu(Ch^2+(vJ)^2)=
\min(\nu(C)+2\nu(h),\,2\nu(vJ)).
$$
Unequal valuations give this directly. Equal valuations force
$\nu(C)$ even, and cancellation of the two residual units would
make $-c$ a square modulo $\ell$, impossible. In particular $U\ne0$.
Also $\ell\nmid t$: otherwise $C=vt^2 K-v^2 r^2$ has second term
of valuation $2\nu(v)$ strictly less than the first because
$\nu(v)\le1$ and $\ell\nmid r$. Its negative then has square unit
part and even valuation, contrary to badness.

Let $e=\nu(G), Z=\nu(z), V=\nu(v)$, and suppose $e>Z$.
Then $JQ/h=T-tz$ has valuation $Z$; in particular $J\ne0$ and
$A=\nu(J)\le Z$. (The case $J=0$ therefore needs no further argument.)
Since $\nu(U)\ge\nu(D)+e-Z>\nu(D)$, the last formula for $U$
implies $\nu(D)=V+\nu(N)+A$. The minimum identity gives
$e-Z\le A-\nu(N)\le Z$. In particular $\ell\nmid h$:
otherwise $\nu(D)=V$ by C3, forcing $A=0$, impossible.
Using both terms of the minimum now gives
$$
e-Z\le\min(A,\nu(C)-2V-A)-\nu(N)
\le \nu(b)-V-\nu(N).
$$
This proves (3). For the two specializations take $t=1,r=HB$,
so $J=N_0$ and $G=G_0$. In odd length $C=u a^2$ and $J=N$,
so $e-Z\le A-\nu(N)=0$. In even length $C=B^2 b_*^2 d_*$.
If $e>Z$, then $\nu(N)<A$ and $N=J+HBh$ imply
$\nu(N)=\nu(HB)\ge\nu(B)$. This cancels the extra $\nu(B)$
from $\nu(b)$ as claimed.

For clarity, the congruence underlying both specializations is,
for $M=G_0/\gcd(G_0,z)$,
$$
D\equiv-2vNN_0\pmod M,\qquad
(K-vH^2B^2)h^2\equiv-vN_0^2\pmod M,\qquad \gcd(h,M)=1.
$$
The last assertion is (2); the first two are equivalent by expansion.
They complement $D\equiv-vN_0^2\bmod h$, which is independent of $B$.

## C5 — PROVED. Bounded reconstruction of the missing left digit

Fix the entire inner list $I$ with $n\ge5$ and $H$, but **neither**
the left digit $B$ nor the final digits. Put $c=d_1$, $w=d_n$,
$g=\gcd(H,z)$ and $H_*=H/g$. The following are necessary for `H1`.

1. For even length the lift $D$ belongs to one residue class
   modulo $hH_*$ determined independently of $B$, and
   $0<D<2g h H_*$. Each of these at most $2g\le 2(n-1)$
   possibilities determines **at most one $B$** in $[H,c]$.
2. For odd length and fixed $v$ the lift $D$ is unique.
3. At $n\ge11$ in either parity even the residue modulo $h$
   determines $D$ uniquely: $0<D<h$.

Once $D,B$ are fixed, $K=(D+vN^2)/h^2$ and $s=(2vzNh/D-Q)/P$
are determined. The `H1` divisions then determine the two terminal
digits. These are upper bounds on completions, not existence results.

**Proof.** The matching test (2) gives strictly increasing $I$: an
equal adjacent pair contributes a common factor $d_i\ge H>z$.
The defect $H-z<n$ follows also without NB13: the normalized bottom
entry $R_i=P_i/\prod_{j\le i}d_j$ after $i$ inner digits satisfies
$R_0=1$, $R_1=1+1/d_1$, $R_i=R_{i-1}+R_{i-2}/d_i$ for $i\ge2$.
Hence $H-z=z(R_n-1)< H\sum 1/d_i\le n$, so $g\le n-1$.

The integer $h$ is the reduced denominator of $HX/P$, hence known.
As $H_*\mid M$, C4 gives $D\equiv-2vN_0^2\bmod H_*$, which
combines with $D\equiv-vN_0^2\bmod h$ by coprimality.
Write $r_0=P/h$. Since $P-Q=d_{n-1}P_{n-2}$ and
$Q=wP_{n-1}>w(P-Q)$, we have $r_0>w+1$ by $h\mid P-Q$.
Consequently
$$
\frac D h=\frac{2vzN}{S}<
\frac{2vzH(B+1)}{w r_0}.
$$
In even length $B\le c\le w$ and $z<w$, giving $D/h<2H$.
In odd length $vH^2=k<(a+1)^2$ and $c\ge a+1$ by NB13 for
a genuine late tail. Here are the hypothesis checks. The `H1`
ordered word and $t<q$ give $x_L=t\alpha/q\in(t,t+1)$ for
$\alpha=(q+\sqrt{q(q+4)})/2$. Backward substitution gives intervals
$(b_i,b_i+1)$ since $b_i\le b_{i+1}$. Write $B_L=sA',D_L=sC'$.
For $x_0=(Ax_L+B_L)/(Cx_L+D_L)$ the two formal conjugate values
have sum zero: the numerator of their sum is
$-2ACt^2/q+(AD_L+B_L C)t+2B_LD_L=0$ by the exact division for $q$.
The denominators are nonzero since $q(q+4)$ lies strictly between
$(q+1)^2$ and $(q+2)^2$. Hence $x_0^2$ is rational, and comparing
the coefficients of $x_L$ using $x_L^2=tx_L+t^2/q$ gives $x_0^2=k$
by the radicand equation. This is a genuine least tail, so
$k=(a+1)^2-1$ is excluded by `explicit_two` since $2a\mid2a^2$.
For the remaining $k\le(a+1)^2-2$, squaring gives
$\sqrt k<a+1-1/(a+1)$, so $x_1>a+1$.
Thus $vH^2<c^2$ and $D/h<2$. As $H_*\ge2$,
the odd assertion follows.

For even length the congruence modulo $h^2$ gives
$$
2H N_0 B\equiv-(D+N_0^2)/h\pmod h.
$$
Its step is $h/\gcd(2H,h)\ge h/(2g)$ since $\gcd(N_0,h)=1$
and $\gcd(h,H_*)=1$. For a valid completion, C3 and $D\ge1$ give
$$
h^2>\frac{p w}{2v z^2(B+1)}. \tag{4}
$$
In even length this implies $h>2g(c-H)$. Indeed $z(c-H)\le c^2/4$,
and
$$
\frac{p w}{c+1}\ge
c(c+2)(c+3)(c+4)^2(c+5)^{n-5}
>8c^4(c+5)^{n-5}\ge g^2 c^4/2.
$$
The strict inequality follows by expansion (already
$(c+2)(c+3)(c+4)^2>c^4+13c^3$), and
$(n-1)^2\le16(c+5)^{n-5}$ follows by induction from $n=5$,
since $c\ge2$. This proves uniqueness of $B$ for each $D$.

Finally, in both parities the `H1` division gives
$q=2\lambda S/z$ by substituting the C1 matrices into
$2ACt/(AD_L+B_L C+\Delta s)$, where $B_L=sA',D_L=sC'$.
Thus $qD=4vN^2$ and $(q+4)D=4Kh^2$. At primes of $h$ the
valuation of $D$ equals that of $v$, so $D\mid4vK$. In even length
$4vK<4(c+1)^2 c^2$; in odd length the same bound follows from
$a<c$ and $vH^2<c^2$. In either case $v z^2(B+1)<c^2(c+1)$.
For $n\ge11$ the increasing integers satisfy
$$
p w\ \ge\ c(c+1)^5(c+6)^5(c+10)>32c^6(c+1)^5,
$$
since $(1+6/c)^5(c+10)>c+40$. Now (4) gives
$h>4(c+1)^2 c^2>D$.

## C6 — PROVED. Separation of all normalized completions of one list

There is a different, archimedean uniqueness result using the same
endpoints. A **normalized completion** records the parity, $B$,
$k/a^2$, $s$ and the two terminal digits; it does **not** distinguish
rescalings of $a,\sqrt k$ together. With just $I$ fixed:

* At $n\ge5$ there is at most one normalized completion with any fixed
  $B$ (in particular at most one odd-length completion).
* At $n\ge7$ there is at most one even-length normalized completion
  for fixed $H$; at $n\ge9$ one need not fix $H$.
* At $n\ge11$ there is at most one normalized completion **even
  allowing both parities**.

These results do not imply that a list has no completion.

**Proof.** Put $\beta=X/P$, $c=d_1$, $w=d_n$. For each candidate put
$$
\xi=K/(vH^2),\qquad y=\sqrt{\xi}-B.
$$
In odd length $\xi=a^2/k$, in even length $\xi=B^2 k/a^2$.
By C5, $a<c$ and $k<c^2$ in odd length; in even length
$H\le B\le c$. Thus every $\xi$ has reduced denominator at most
$c^2$. C1 gives
$$
\xi=(B+\beta)(B+\beta+2p/(PS)),\qquad
\beta<y<\beta+\frac{1}{wP},\qquad 0<y<1.
$$
The last bound in even length is $B(\sqrt k-a)/a=B/x_1<1$;
the middle bound uses $\sqrt{r(r+2s)}<r+s$ for positive $r,s$.
If two candidates have the same $B$, then
$|\xi_1-\xi_2|<2(c+1)/(wP)<1/c^4$, since
$wP>c(c+1)(c+2)(c+3)(c+4)^2>2c^4(c+1)$.
They therefore have the same $\xi$ and $k/a^2$, and the displayed
formula determines $S$ and $s$. The `H1` formulas for $t,q$ cancel
the factor $a$ in the matrix top row, so both are determined too.

Suppose $\Delta=|B_1-B_2|>0$ and let $l$ be the lcm of the reduced
denominators of $\xi_1,\xi_2$. The product of the four differences
between $-B_1\pm\sqrt{\xi_1}$ and $-B_2\pm\sqrt{\xi_2}$ is
$(\xi_1+\xi_2-\Delta^2)^2-4\xi_1\xi_2$. It is nonzero: a common root
would be rational by subtracting the monic quadratics, but $\xi_i$
are not rational squares. Its absolute value is at least $1/l^2$.
The positive roots differ by less than $1/(wP)$, the two mixed
differences are smaller than $2(B_i+1)$ for their respective negative
root index, and the two negative roots differ by less than $3\Delta$.
Thus
$$
wP<12\Delta(B_1+1)(B_2+1)l^2. \tag{5}
$$
For $n\ge11$ use $l\le c^4$: the right side is at most
$12c^9(c+1)^2$, whereas $wP>c^9(c+1)^2(c+10)$ by strict increase.

For two even completions let $m=\min(H_1,H_2)$. Then
$\Delta\le c-m$ and $l\mid\operatorname{lcm}(H_1,H_2)^2$. For
identical $H$ this gives $l\le m^2$. Since
$(c-m)m^4\le(4^4/5^5)c^5<c^5/12$ (maximize $x^4(1-x)$ on the
unit interval), (5) contradicts $wP>c^5(c+1)^2$ for $n\ge7$.
For $n=9$ and varying $H$, $H_i/\gcd(H_i,z_i)$ is the common
numerator of $P/p$ in lowest terms and $\gcd(H_i,z_i)\le8$.
Hence $l\le(8m)^2$. The right side of (5) is now less than
$4096c^5(c+1)^2$, but
$$
\frac{wP}{c^5(c+1)^2}>
(c+7)^3\prod_{i=3}^6(1+i/c)
>(c+7)^3(1+18/c)>4096.
$$
The first inequality follows by using $d_i\ge c+i-1$, and the
last follows by expanding and dropping $6174/c$:
$c^3+39c^2+525c+2989\ge4203$ at $c\ge2$.

## C7 — COMPUTED. Exact endpoint and square-gap checks

`python -B checks.py` uses the saved `r05/D-lowerbound-data` JSON
records, not a forward search. It passed the two direct parity
substitutions, C1, C3's elementary local tests, C4's two special
congruences and (at $n=3$) C2 on 1,136,208 records:

| $L$ | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|
| records | 258463 | 313309 | 250658 | 155623 | 89486 | 68669 |

These are **scaled proxies**, not examples with $H\le d_1$. On
the first 500 records per length the code additionally tested
the general C4 identities and bound at shifts
$0,1/2,HB,H(B+1),N/h$ and odd primes through 19.

The scan uses all weakly increasing $I$, bounding **only $d_{n-1}$**
and leaving $d_n$ entirely unrestricted. Given $H\le d_1$, $z$ a
positive integer, $f=H-z$, the normalized recurrence in C5 gives
$1\le f<n$ even before applying the local tests. For prefix matrix
entries $P',Q'$ and product $p'$ through $m=d_{n-1}$ one has
$$
z=\frac{fp'd_n}{(P'-p')d_n+Q'},\quad
\frac{fp'm}{(P'-p')m+Q'}\le z<\frac{fp'}{P'-p'},\quad z\le d_1-f .
$$
The script enumerates precisely this integer interval for each $f$
and solves for $d_n=zQ'/(fp'-z(P'-p'))$, requiring exact division.
For even length it tests every $H\le B\le d_1$, $v=1$. For odd length
it tests $B=0$ and all integers $v\ge2$ with $vH^2<d_1^2$ and
$v f^2<n^2$, including nonsquarefree $v$ as a superset. The latter
bound follows from $f<Hn/d_1$ and $vH^2<d_1^2$.

Run `python -B checks.py 5 140`, `python -B checks.py 7 32`,
`python -B checks.py 9 21`. All comparisons use integer arithmetic.
Here “local” counts $(I,H)$ passing (2) and $\gcd(h,P/h)\mid HY+z$,
not all the prime powers in (1). “Mod $h$” counts parameter tuples
passing the relaxed spacing test using $h$ rather than $h^2$ for
the residue, with the same upper bound $2vzNh/(d_nP+Q)$.

| $n$ | cap | $(I,H)$ | local | even tuples | odd tuples | mod $h$ | mod $h$ and local | mod $h^2$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 140 | 67906 | 600 | 966201 | 127858 | 5429 | 0 | 0 |
| 7 | 32 | 2950 | 0 | 11488 | 5577 | 142 | 0 | 0 |
| 9 | 21 | 491 | 0 | 1374 | 848 | 12 | 0 | 0 |

Thus these boxes are excluded without a bound on the final inner
digit, $s,t,q$, or a prime-factorization sieve for $q+4$.

## C8 — DEAD_END. What the endpoint bounds alone cannot show

At $n=3$ the proposed unconditional spacing fails: for
$I=(9,9,10)$, $H=B=8$, $v=1$, $z=6$, one gets $N=1069,h=15$.
The least positive lift $14$ gives
$14(d_nP+Q)=165060<192420=2zNh$. This is not a counterexample
to `H1`: C2 rules it out.

At $n=5$ even (2) and the first congruence of C3 do not force
the window for $D$ to be empty on size grounds alone. Take
$I=(6,15,28,37,51)$, $H=4,z=3$, $B=5,v=1$. Here
$(X,Y,P,Q)=(5481960,5379174,6340320,6221439)$, $N_0=45683$,
$h=13209$. The local tests in C7 pass and $D$ could be as large
as 74 by size, but $D\equiv6257\bmod h$. Thus both the local
and modular-square information are genuinely useful for the scan.

## C9 — CONJECTURED. Remaining step

For the parameter ranges of C7 and odd $n\ge5$, the least positive
residue of $-vN^2$ modulo $h^2$ should always exceed
$2vzNh/(d_nP+Q)$. A different sufficient conjecture is that
**after the two local filters of C7** even
the least positive residue of $-vN_0^2$ modulo $h$ exceeds that
bound. Neither follows from the separation results: uniqueness
of a normalized candidate leaves the possibility that the candidate
actually occurs. In particular the congruences give a residue class
for $D$ but I cannot force its smallest positive element to be large
for arbitrary ordered lists.
