# A-defect-even — round 5

**Result.** C5 closes $L=6$ completely. The shortest route is
C1–C2 and the general cut lemma C6 at $i=3$, which gives
$b_3\mid z$ whereas $0<z<a\le b_3$. C6–C7 and C10 give a
digit-dependent lower bound for the defect at *all* even lengths.
It is not a uniform contradiction; I do not close $L=8$ or all of H1.

I use the even distinguished branch of NB6, NB10 and NB13. Let $a=b_0$,
$B=b_1$, $s=b_{L-1}$, $p=\prod_{i=1}^{L-2}b_i$, and use the
continuants of round 3 B-distinguished, with the factor $a$ stripped
from the top row. Write $(A',\Gamma)=(\mathrm{al}_{L-1},\mathrm{ga}_{L-1})$,
$(A,G)=(\mathrm{al}_L,\mathrm{ga}_L)$, so $A\Gamma-A'G=p$. The
capital $G$ here is **not** Lean's $2BD$. Put $E=G-s\Gamma=
b_{L-2}\mathrm{ga}_{L-2}$. H1's positive ordered digits, exact
divisibilities defining $t,q$, order $s\le t<q$, and radicand
equation with $a^2<k<(a+1)^2$ are precisely the hypotheses needed
to apply NB6's word criterion (as checked in the NB10 referee).
Thus a genuine late least tail would result. We do not assume
anything about square factors of $q+4$.

## C1 — PROVED: coprimality obstruction for the defect

For every even distinguished length $L\ge4$ with integral radicand,
write $z=ap/\Gamma$ and $f=a-z$. NB13 gives $1\le f<L-3$ and $z$
a positive integer, and the even norm factorisation of NB10 gives
$$kG^2=(aA)^2-z^2.$$
Therefore
$$\gcd(a,G)\mid f,\qquad \gcd(a,B)\mid f.$$
Indeed the square of the first gcd divides $z^2$, and $B\mid G$
by the continuant recursion (both $\mathrm{ga}_2=B$ and
$\mathrm{ga}_3=B(b_2+1)$ are multiples). More generally set
$a_*=a/\gcd(a,f)$ and $z_*=z/\gcd(a,f)$. Cancelling that square
from the norm identity in the form
$kG^2=\gcd(a,f)^2(a_*^2 A^2-z_*^2)$, we see that at every prime
$\ell\mid a_*$,
$$2v_\ell(G)+v_\ell(k)=2v_\ell(\gcd(a,f)).$$
In particular when $\gcd(a,f)=1$ we have $\gcd(a,k G E)=1$:
indeed $a\mid\Gamma$ by $z\Gamma=ap$, whence $G\equiv E\bmod a$.
Thus the defect-one candidate needs $a$ coprime simultaneously
to $k,B,b_{L-2}$ and $\mathrm{ga}_{L-2}$.

## C2 — PROVED: a two-sided denominator window, independent of the last digits

Write $M=aA'/\Gamma=n/h$ in lowest terms. The following test uses
only $a,k,b_1,\ldots,b_{L-2}$:
$$D=k h^2-n^2\in\mathbb Z_{>0},\qquad
D\mid4k,\qquad D\mid 2zn,\qquad
D\le\frac{2znh}{b_{L-2}\Gamma+E},\qquad
D\equiv-2n^2\pmod {a_*}.$$
Here $D$ is a new scalar, not the lower-right matrix entry. The
first two divisibilities sharpen to $D/\gcd(D,n)\mid2z$ and
$D/\gcd(D,n)\mid4\gcd(k,n)$.

Indeed the determinant gives $aA-z=MG$, hence $h\mid G$.
The norm in C1 yields
$$D(G/h)=2zn.$$
This gives the sign and bound by $s\ge b_{L-2}$, and the second
divisibility. NB10's $q=2A'G/p=2MG/z$ gives $qD=4n^2$ and
$(q+4)D=4kh^2$. As $\gcd(D,h)=1$, this proves $D\mid4k$.
Also $\gcd(D,n)=\gcd(k,n)$; on putting $\lambda=\gcd(D,n)$
and dividing $D\mid4n^2$ by $\lambda$, cancel the square of
$n/\lambda$ coprime to $D/\lambda$. For the congruence write
$V=G/h$. Then $nV=aA-z$ and $DV=2zn$, so
$D(aA-z)=2zn^2$. Consequently $a\mid z(D+2n^2)$, giving
$a_*\mid D+2n^2$ as claimed.

In particular
$$
\frac{b_{L-2}\Gamma+E}{2 z (a+1)} < h^2\le \frac{2kG}{az}.
$$
Here $a<M<\sqrt{k}<a+1$: $A'>\Gamma$ follows from the positive
continuant recurrence for $\mathrm{al}_i-\mathrm{ga}_i$ at $i\ge2$,
and $D>0$ gives the strict upper bound. The window follows from
$D G=2 z M h^2$ and $1\le D\le4k$. These necessary conditions do
not assume any bounds on $s,t,q$ beyond the H1 hypotheses.

## C3 — COMPUTED: forward test of integral defect

`py -X utf8 -B forward.py 1 300 12` and
`py -X utf8 -B forward.py 301 2000 8` (from this directory) found
**no integral defect**, even without checking any tail condition.
The first scan covers $a=1,\ldots,300$, $L=6,8,10,12$ and the
second $a=301,\ldots,2000$, $L=6,8$. Each covers every
$1\le k-a^2\le2a$ except divisors of $2a^2$, which are already the
conclusion of H1. The run counts are respectively 86,294 and
3,875,139 radicands. This excludes these intervals of $a$ for
the specified lengths with no restrictions at all on the inner digits.

The exact floor of $(x+y\sqrt{k})/d$, $d,y>0$, is
$(x+\lfloor\sqrt{k y^2}\rfloor)\mathbin{\mathrm{div}}d$.
The script uses the rationalised Blazys step, whose denominator
is positive since the positive fractional part has negative conjugate
(the conjugate starts negative at $x_1$ and remains so). It tracks
$P=b_1\cdots b_{i-1}$ and $C_i=\mathrm{ga}_i$. Its only early
exit is justified by NB10's $r_i=C_i/P$ recursion:
the partial defect $a(1-1/r_i)$ gains at most $a/b_j$ in a step
$j\ge i$, strictly less since $r_{j-1}\le r_j<r_{j+1}$ when $j\ge2$
and the first step gains zero. Monotonicity of digits therefore
permits stopping if
$(aP-(a-1)C_i)b_i\ge a(L_{\max}-1-i)C_i$,
since the final defect would then be strictly below 1.

## C4 — PROVED: a middle-digit square divisibility at length six

Take $L=6$ and write $(B,c,d,e,s)=(b_1,b_2,b_3,b_4,b_5)$;
here $d$ is a digit and not the Lean radicand gap. Put
$l=\gcd(a,z)$. Then
$$\boxed{d\mid l z^2.}$$
In particular, if $f=1$ or $a$ is odd, $d\mid z^2$. Since
$z<a<d$, a primitive defect requires $d$ to draw excess powers
from primes dividing $z$.

Proof. The normalized continuant recursion of NB10 gives
$$\frac az=(1+1/c)(1+1/e)+1/d.$$
Write $u/v=z(e+1)/(ce)$ in lowest terms, both positive. Put
$H=cde/(zv)$ and $J=d(c+1)/v$. The following identities follow by
substitution:
$$uH=d(e+1),\quad vJ=d(c+1),\quad uJ=ad-z.$$
The third uses the equation for $a/z$. Thus $J$ is integral by
coprimality. Also $a vH=\Gamma/B$ is an integer, as is $zvH=cde$;
as $uH$ is integral, $lH$ is integral. Since $d$ divides both
$u(lH)J$ and $v(lH)J$, it divides $lHJ$. Thus $r=HJ/d$ satisfies
$lr\in\mathbb Z$.

By the ordinary continuant recursion,
$$A'=H n',\quad \Gamma=B a vH,\quad G=B v W,\quad
n'=a(B+1)v-u,\quad W=a(s+1)H-J.$$
Indeed $\Gamma/B=cde+de+ce+cd+d$, $A'-\Gamma=cde+ce+cd$,
and $(s+1)\Gamma-G=B d(c+1)$. Hence $M=n'/(Bv)$, and as
in C2, $R=kB^2v^2-n'^2$ satisfies $R W=2z n'$.
Eliminating $W,n'$ and using $r v=(c+1)H$, $r u=(e+1)J$
gives
$$T:=2z(B+1)(c+1)-Rr(s+1)
=\frac{(2z(e+1)-Rr)J}{a H}
=2z-\frac{2z^2+RJ^2}{a d}.$$
For the last equality use $(e+1)J/H=uJ/d=a-z/d$. Hence
$l(2z^2+RJ^2)$ is divisible by $ad$. But $vJ=d(c+1)$ and
$n'J=ad((B+1)(c+1)-1)+z$ give $RJ^2\equiv-z^2\bmod d$.
Reduction modulo $d$ proves the result.

## C5 — PROVED: length six is impossible (stronger than C4)

In fact $d\mid z$. As $d\ge a>z$, this closes **all** even
distinguished words of length six, without a bound on the digits.

Fix a prime with $D=v_p(d)>Z=v_p(z)$, using the notation of C4
but writing $v_p$ exclusively for the valuation. The Egyptian
identity gives
$$z d(c+1)(e+1)=(ad-z)ce.$$
The valuation of $ad-z$ is $Z$, regardless of whether $p\mid a$.
Consequently, writing $U=v_p(c+1)$ and $V=v_p(e+1)$,
$$v_p(ce)=D+U+V,\qquad v_p(u/v)=Z-D-U<0.$$
Thus $u$ is a unit at this prime, $v_p(v)=D+U-Z$, and
$$v_p(H)=D+V,\qquad v_p(J)=Z$$
by $uH=d(e+1)$ and $uJ=ad-z$. In particular all quantities
used next are $p$-integral, even if $H$ is not an ordinary integer.
The C4 identity $RW=2zn'$ reduces modulo $p^D$ as follows:
$$W\equiv-J,\qquad n'\equiv-u\bmod p^{D-Z},\qquad
R\equiv-u^2\bmod p^{D-Z}.$$
The first congruence is modulo $p^D$. As $v_p(J)=Z$, these give
$$-zu\equiv u^2J\equiv RW=2zn'\equiv-2zu\pmod{p^D},$$
contradicting $v_p(zu)=Z<D$. This argument also covers $p=2$.

## C6 — PROVED: the cut obstruction, every even length

Fix any $2\le i\le L-2$. Use the actual H1 matrix product
through $b_{i-1}$, with entries $\left(\begin{smallmatrix}P&Q\\
R&S\end{smallmatrix}\right)$ and absolute determinant $\delta$.
Let $(X,Y)^t$ be the first column of the product from $b_i$ through
$b_{L-2}$, and $(X',Y')^t$ that after appending $s$.
Let $N=\prod_{j=i}^{L-2}b_j$. Then
$$
\boxed{\quad b_i\mid z\frac{S}{\gcd(S,\delta)}
                        \frac{Y}{\gcd(Y,Y')}.\quad}
$$
This includes C5 directly at $L=6,i=3$ since $S=Bc$, $\delta=aBc$,
$Y=e$, $Y'=e(s+1)$. At $i=L-3$ for $L\ge6$ it always gives
$$b_{L-3}\mid z\,
\frac{\mathrm{ga}_{L-4}}{\gcd(\mathrm{ga}_{L-4},
                a\prod_{j=1}^{L-5}b_j)}.$$

Proof. Use the reduced $M=n/h$ of C2 and put $g=\Gamma/h$,
$W=G/h$; both are integers since $M\Gamma=aA'$ and $MG=aA-z$.
We have $z\Gamma=\delta N$, $\Gamma=RX+SY$ and
$X'Y-XY'=\sigma N$ for a sign $\sigma=\pm1$. Consequently
$$G Y=\Gamma Y'+\sigma R N,\qquad
(MR-P)N=-\sigma zY.$$
The second follows by multiplying the first by $M$ and using
$aA\,Y=aA'Y'+\sigma P N$. In particular $J=RN/h$ is integral
by coprimality, and
$$W Y=gY'+\sigma J,\qquad nJ=PN-\sigma zY.$$

Write $v$ for a prime valuation, $b=v(b_i)$, $Z=v(z)$, and
$s_0=\max(0,v(S)-v(\delta))$. If $v(N)\le Z+v(Y)$, the determinant
and $b_i\mid X,X'$ give $b+\min(v(Y),v(Y'))\le Z+v(Y)$, as needed.
Otherwise $v(MR)=Z+v(Y)-v(N)<0$, so $v(n)=0$, $v(h)>0$ and
$v(J)=Z+v(Y)$. In particular $D=k h^2-n^2\equiv-n^2\bmod p$.
If $v(gY')>Z+v(Y)$, then, modulo $p^{Z+v(Y)+1}$,
$$2znY=DWY\equiv-\sigma n^2 J\equiv znY,$$
impossible. Here the first equality is C2 and $v(N)>Z+v(Y)$
justifies the last congruence. Thus $v(gY')\le Z+v(Y)$.
Substituting $v(g)=v(\delta)+v(Y)-v(R)$ yields
$v(R)\ge v(\delta)+v(Y')-Z$.
Now $\Gamma=RX+SY$ implies
$$v(S)+v(Y)\ge\min(v(R)+b,v(\delta)+v(N)-Z)
\ge v(\delta)+b+\min(v(Y),v(Y'))-Z.$$
This gives $b\le Z+s_0+v(Y)-\min(v(Y),v(Y'))$ as required.

## C7 — PROVED: a prefix-only lower bound for $f$; extra length-eight constraints

Let $K_i$ be the product of the two fractions on the right of C6,
and set
$$U=\operatorname{lcm}_{2\le i\le L-2}\frac{b_i}{\gcd(b_i,K_i)}.$$
This depends only on $a,b_1,\ldots,b_{L-2}$ because $Y'=sY+Y_0$
where $Y_0$ is the lower-right entry before appending $s$.
Then $U\mid z$ by C6, so
$$1+((a-1)\bmod U)\le f<L-3,\qquad U<a.$$
In particular any single digit $b_i$ coprime to $K_i$ suffices
to close the branch, by $b_i\ge a$. For example all even lengths
$L\ge6$ with $b_{L-3}$ coprime to $\mathrm{ga}_{L-4}$ are excluded.

There is also a valuation equality in C6. In the negative case
$v(N)>Z+v(Y)$,
$$v(gY')=Z+v(Y),\qquad v(R)=v(\delta)+v(Y')-Z.$$
Indeed $v(W)=v(2)+Z$ by C2 since $D,n$ are units at this prime,
so $v(gY')=v(WY-\sigma J)\ge Z+v(Y)$ and C6 gives the reverse.

For $L=8$ put $(b_2,\ldots,b_6)=(c,d,e,m,j)$ and
$F=cd+c+d,\ K=mj+m+j$. Applying C6 at 3 and 5 gives
$$d\mid z K/\gcd(m,j),\qquad m\mid z F/\gcd(F,a c d).$$
Here the first suffix has $Y=eK$, $Y'=e(sK+(m+1)j)$,
so $\gcd(K,(m+1)j)=\gcd(K,m)=\gcd(m,j)$, and the
second prefix has $S=eBF$. In addition for **every prime**
with $v(m)>Z$,
$$v(c)=v(d),\qquad v(a c e j(s+1))=Z.$$
Indeed the second divisibility gives $v(F)>v(a c d)$.
If the valuations of $c,d$ differed, the unique lower term of
$cd+c+d$ would give their minimum, impossible. Also $v(c+1)=0$:
if $p\mid c+1$, then $F=d(c+1)+c$ is a unit. Thus
$R=B(eF+d(c+1))$ at this cut has valuation $v(B)+v(d)$.
Here $N=mj$, $Y=j$, $Y'=j(s+1)$, $\delta=a B c d e$,
so the negative case applies and the equality follows. It implies
$$\gcd(d,m)\mid z,$$
since $v(m)>Z$ forces $v(d)=v(c)\le Z$.

## C8 — COMPUTED: exact identity checks

From this folder, run `py -X utf8 -B verify.py`. It implements the
Lean matrix product for $a=1$, uses the original two quotients
for $t,q$ (requiring exact division and $s\le t<q$), and evaluates
the rational $\rho=k/a^2$ from H1's radicand equation. For each
word it then uses NB10's integral proxy
$a=\prod_{\ell^v\parallel\operatorname{den}(\rho)}
\ell^{\lceil v/2\rceil}$, over primes $\ell$. Such a proxy
does **not** satisfy $a\le B$; these checks concern the algebra
only. In particular they do not assume $f<L-3$, $M<a+1$, or
the contradictory inequality $d\ge a$ in C5. The script tests
C1's gcd conditions, the C2 identities, divisibilities, congruence
and $D$ bound, the auxiliary formulas and $d\mid z$ in C4–C5,
all C6 cuts, the C7 valuation equality, the explicit length-eight
conditions and the C10 congruences and gcd. The negative cases
count prime/cut pairs per record.

| $L$ | bound on $b_1,\ldots,b_{L-2}$ | bound on $s$ | words | cuts | negative cases |
|---:|---:|---:|---:|---:|---:|
|4|18|45|1909|1909|0|
|6|10|30|6933|20799|196|
|8|7|20|6444|32220|276|
|10|5|15|3676|25732|160|
|12|4|12|2076|18684|135|

## C9 — DEAD END: the C6 divisibilities alone are not enough at eight

Take $(a,B,c,d,e,m,j)=(3,4,4,6,32,34,559)$. The exact product has
$aA'=316791936$, $\Gamma=87579648$, $E=87427600$. Thus $z=2$,
$f=1$ and the $K_i$ for $i=2,\ldots,6$ are respectively
$323104,19599,2800,17,559$. Each $b_i$ divides $2K_i$. Thus
C7's lower bound alone cannot close this length. This is not an
orbit: $M=274993/76024$ and $k>M^2$ integral would require
$k\ge14$, so $D\ge5293930015$ contrary to
$D\le549986/322559$ from C2. Exact reproduction:
`py -X utf8 -B eight.py 20 80` (first printed prefix; the example
is also asserted in `verify.py`). `egypt.py` is exploratory code
for C4's Egyptian equation, not used for the proof.

## C10 — PROVED: modular compatibility of different cuts

For any C6 cut let $h_i=\operatorname{den}(zY/N)$, with
denominators always taken in lowest terms. At every prime
$p\mid h_i$,
$$
v_p\left(1-\frac{2\Gamma Y'}{GY}\right)\ge v_p(h_i).
$$
Consequently, for every even $L\ge6$, with $m=b_{L-3}$,
$j=b_{L-2}$ and $U_b=b/\gcd(b,z)$,
$$
\gcd(m,j)\mid z,\quad
s\equiv E/\Gamma-2\pmod{U_m},\qquad
s\equiv E/\Gamma\pmod{U_j}.
$$
Each congruence means that the difference is divisible in the
local rationals by each relevant prime power; in particular the
rational on the right has denominator coprime to the modulus.
Together these restrict $s$ to a single residue class modulo
$U_m U_j$.

Indeed $MR-P=-\sigma z Y/N$ has negative valuation at $p\mid h_i$,
so $v_p(M)<0$ and $(k/M)R-P$ is integral at $p$. The C2 equations
give $k/M=M+2z/G$. Substituting $GY=\Gamma Y'+\sigma RN$ yields
$$
\frac{(k/M)R-P}{MR-P}=\frac{2\Gamma Y'}{GY}-1,
$$
proving the assertion. For the last two cuts, $Y'/Y=s+1,s$ and
$h_i=U_m,U_j$ respectively. If $p$ divided both moduli, both
$2\Gamma(s+1)/G$ and $2\Gamma s/G$ would be units congruent to
1 modulo $p$, making their ratio $(s+1)/s$ congruent to 1,
impossible since $v_p(1/s)\le0$. Thus $\gcd(U_m,U_j)=1$,
equivalent to the gcd claim. At either modulus prime the relevant
unit shows $v_p(G/\Gamma)\ge0$. Multiplying the valuation
congruence by $G/\Gamma=s+E/\Gamma$ gives the stated residues.
The Chinese remainder theorem applies since the moduli are coprime.
In particular C7's lower bound may include $\gcd(m,j)$ as an
additional factor in the lcm defining $U$. This alone precludes
every case $m\mid j$ since $m\ge a>z$.
