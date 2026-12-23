# A-global — round 4

I use the indexing of NB6: $r=\sqrt{k}$, $a=b_0$, $N=L+1$ is the
least tail index, $t=b_L<q$, $\alpha=(q+S)/2$, $S=\sqrt{q(q+4)}$,
$\epsilon=1+\alpha$, $y_i=-x_i'$. Write $P_i=\prod_{h<i}b_h$.
Only the case $L\ge4$ needs consideration by upstream `four_to_two`.
The algebraic identities below also hold for rational nonsquare $k>0$
obtained from an ordered inner word satisfying (i) with $a=1$ (NB6).
Primes and divisibility of continuants require **integral** $k$.

**Scope.** I do not prove the conjecture. C4 gives length-dependent
infinite exclusions on the distinguished branch. C5 gives an extension
to higher unit branches and C6 is an exact nonunit-compatible local
decomposition, not a proof that either factor is trivial.

## C1 — PROVED. The shorter continuant is the branch invariant

Define $\beta_i=(-1)^i U_i/U_i'$ with $U_0=1$, $U_1=a+r$ and
$U_{i+1}=b_i U_i+b_{i-1}U_{i-1}$ for $i\ge1$. Then

$$
\beta_i=\prod_{h=1}^i x_h/y_h,\qquad
\eta=\beta_{L-1},\qquad
\beta_L=\epsilon\eta,\qquad
\beta_N=\epsilon^2\eta .
$$

Here $\eta$ is exactly NB6's norm-one element, not just an element
generating the same field. In particular the sign $(-1)^i$ is essential
in the product formula. The NB6 unit test is equivalent to
$U_{L-1}^2/|N(U_{L-1})|\in\mathbb Z[\alpha]$.

Proof. By the forward recursion, $y_i=b_{i-1}U_{i-1}/U_i$ and
$x_i=-b_{i-1}U'_{i-1}/U'_i$, first at $i=1$ and then inductively.
Hence $U_i'$ has sign $(-1)^i$, and the product telescopes.
Moreover $x_L=t\alpha/q$, $x_N=\alpha$, and
$\alpha/(-\alpha')=\epsilon$, proving the last two factors.
Let the matrix for digits $b_0,\ldots,b_{L-1}$ be
$\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)$
with factors $\left(\begin{smallmatrix}b&b\\ 1&0\end{smallmatrix}\right)$.
Thus $U_L=A+Cr$, $b_{L-1}U_{L-1}=B+Dr$ and
$AD-BC=(-1)^L P_L$. The first row carries a factor $a$ compared to NB6,
which cancels in

$$
\eta=(AD+BC+2BD(\alpha-q)/t)/P_L .
$$

Since $r=(A x_L+B)/(C x_L+D)$, we have
$B-Dr=-(AD-BC)x_L/(C x_L+D)$ and
$B+Dr=((AD+BC)x_L+2BD)/(C x_L+D)$.
Finally $1/x_L=(\alpha-q)/t$, proving $\beta_{L-1}=\eta$.
The test follows from $\beta_i=U_i^2/|N(U_i)|$.

## C2 — PROVED. A branch-free denominator constraint

Assume $k$ integral, and write $M=rq/S=n/d$ in lowest positive terms
(rational by `terminal_field` or NB6). Write $U_i=A_i+C_i r$.
For every such orbit, including nonunits,

$$
  n(Ct+2D)=dtA,\qquad n(At+2B)=dtkC,\qquad
  2n P_L=dt\,|N(U_L)| .
$$

In particular $dt\mid 2nP_L$ and $d\mid2P_L$. More strongly
$d\mid\gcd(Ct+2D,At+2B)$ and $n\mid\gcd(tA,tkC)$.

Proof. Substitute $x_L=t(1+r/M)/2$ into the Möbius expression in C1.
Comparing the two independent coordinates $1,r$ gives the first
two equalities. Cross-multiplication gives the third using
$AD-BC=(-1)^L P_L$ and the sign of $N(U_L)$. Coprimality gives
the divisibilities.

## C3 — PROVED. A common-row obstruction on **all** unit branches

Suppose $\eta\in\mathbb Z[\alpha]$, so $\eta=\epsilon^h$ for $h\ge1$
by NB6 (ordered positive inner word, $L\ge2$, and (i) are assumed).
Let $k_d$ be the part of $k$ supported at the primes of $d$.
Then for **every** $i\ge L-1$:

* if $h+L-1$ is even, $d\mid C_i$;
* if $h+L-1$ is odd, $d k_d\mid A_i$.

In particular define

$$
G_C=\gcd(C_{L-1},C_L),\qquad
G_A=\gcd(A_{L-1}/a,A_L/a),\qquad
F=\frac{d k_d}{\gcd(d k_d,a)} .
$$

The two cases require respectively $d\mid G_C$ or $F\mid G_A$.
This gives a sufficient condition for Sykora: if $d\nmid G_C$ and
$F\nmid G_A$, no such unit tail can occur. If $d=1$, use upstream
`square_ratio` directly since $kq=M^2(q+4)$.

Proof. For each $i\ge L-1$ let $m=h+i-L+1$, $s=(-1)^i$. C1 and
$x_i/y_i=\epsilon$ for $i\ge L$ give $\beta_i=\epsilon^m$.
Put $R_m=\epsilon^m+\epsilon^{-m}$,
$T_m=(\epsilon^m-\epsilon^{-m})/S$. Both are integers by the
recursion $Z_{m+2}=(q+2)Z_{m+1}-Z_m$, starting at $2,q+2$ and $0,1$.
It also gives $R_m\equiv 2(-1)^m\bmod(q+4)$. Since
$U_i/U_i'=s\epsilon^m$ we have

$$
(R_m+2s) C_i = T_m(q/M) A_i,\qquad
(R_m-2s) A_i = T_m(kq/M) C_i .
$$

These follow by adding and subtracting the two embeddings, or by
using $R_m^2-4=S^2 T_m^2$ and $S/r=q/M$. For each prime $\ell\mid d$
write $e=v_\ell(d)>0$. The equation
$n^2(q+4)=d^2 kq$ gives
$v_\ell(q+4)=2e+v_\ell(k)+v_\ell(q)$. Thus for odd $\ell$,
$v_\ell(q)=0$; for $\ell=2$, $q+4$ is divisible by $4$, so $4\mid q$,
then $16\mid q+4$ and $v_2(q)=2$. In either case
$v_\ell(q)=v_\ell(4)<v_\ell(q+4)$.
When $m+i$ is even, $R_m+2s\equiv4s\bmod(q+4)$, of valuation
$v_\ell(q)$. Therefore
$v_\ell(C_i)=e+v_\ell(A_i)+v_\ell(T_m)$.
When $m+i$ is odd, apply the second equation and
$R_m-2s\equiv-4s\bmod(q+4)$ to get
$v_\ell(A_i)=e+v_\ell(k)+v_\ell(C_i)+v_\ell(T_m)$.
The parity is constant, since $m+i\equiv h+L-1\bmod2$.
Finally $a\mid A_i$ for all $i\ge1$ by the matrix product. This
proves the claims, including the prime 2.

## C4 — PROVED. Small defects and a splitting obstruction on the distinguished branch

Suppose $h=1$, $L\ge4$, $k=j^2u\in\mathbb Z$ with $u>1$ squarefree,
and a genuine least tail. Write $X=q+2$, $S=c\sqrt u$. Define

| parity of $L$ | $H$ | $z$ | $I$ | $w$ |
|---|---:|---:|---|---:|
| even | $a$ | $P_L/D$ | $2,\ldots,L-2$ | $L-3$ |
| odd  | $j$ | $jP_L/B$ | $1,\ldots,L-2$ | $L-2$ |

Here $D=b_{L-1}C_{L-1}$, $B=b_{L-1}A_{L-1}$ include the actual
initial digit $a$. In both cases the **defect** $f=H-z$ is an integer,
and

$$
1\le f < H\sum_{i\in I}1/b_i,\qquad
 2H\mid zX,\qquad H\mid f X.
$$

Consequently $f<w$ in even length, and $f<w/\sqrt u$ in odd
length. In particular **all odd distinguished lengths with
$u\ge (L-2)^2$ are excluded**. In length five the only possibilities
are $u=2,3,5,6,7$, and $f=1$ except for the additional possibility
$f=2$ at $u=2$.

There is a further uniform exclusion depending on $H,u$ alone. Define

$$
B_u(H)=\prod_{\substack{\ell\mid H,\ \ell\ {\rm odd\ prime}\\
\ell\mid u\ \text{or}\ -u\ \text{is not a square modulo }\ell}}
\ell^{v_\ell(H)} .
$$

Then $B_u(H)\mid f$. In particular **no distinguished tail is
possible** if $L$ is even and $B_u(a)\ge L-3$, or if $L$ is odd
and $u B_u(j)^2\ge (L-2)^2$. These tests do not require knowing
$q$ or the interior digits. For example $u=3$ and $j$ divisible by
any odd prime $\ell\equiv2\bmod3$ force every odd distinguished
length to satisfy $L>2+\ell\sqrt3$: a square root $v$ of $-3$
would give the nontrivial cube root $(-1+v)/2$ modulo $\ell$,
impossible since $3\nmid\ell-1$. In particular this excludes $L=5$
for the infinite family $k=3(5m)^2$ ($m\ge1$).

Proof. The factorization of round 3 B-distinguished C2 (NB6
divisibility, with $k$ integral and $u$ squarefree) gives
$U_L=z\epsilon$ for even $L$, $U_L=z\sqrt u\,\epsilon$ for odd $L$,
with positive integral $z$ in each case. Comparing the rational part
in the first case and the coefficient of $\sqrt u$ in the second,
and using $a\mid A_L$, gives $2H\mid zX$.

For clarity use the normalized continuants of the NB10 referee
correction R1 (`r03/B-distinguished/referee_v1.md`):
$r_i=a C_i/P_i$ in even length and $r_i=A_i/P_i$ in odd length.
Then $r_1=1$, $r_2=1$ or $1+1/b_1$ respectively, and
$r_{i+1}=r_i+r_{i-1}/b_i$ for $i\ge2$. Thus
$r_{L-1}=H/z>1$, and

$$
f=z(r_{L-1}-1)
=z\sum_{i\in I}\frac{r_{i-1}}{b_i}
<H\sum_{i\in I}\frac1{b_i},
$$

where $r_0=1$ for the odd case. Each summand has $r_{i-1}<r_{L-1}$
by positivity and the strictly positive last increment. Since
$a\le b_i$, the even bound follows. For the odd bound, a genuine
late tail has $b_1\ge a+1$: if $k\le(a+1)^2-2$ then
$r-a< a/(a+1)$ by squaring $r<a+1-1/(a+1)$, hence $x_1>a+1$;
the remaining $k=(a+1)^2-1$ has $g=2a\mid2a^2$, so upstream
`explicit_two` precludes a late least tail. Therefore
$j/b_i\le j/(a+1)<1/\sqrt u$.
Finally $H\mid fX$ since $2H\mid zX$ and $f=H-z$. At an odd prime
dividing $X$, the identity $X^2-u c^2=4$ gives $-u c^2\equiv4$,
so $u,c$ are nonzero modulo that prime and $-u$ is a square.
All prime powers defining $B_u(H)$ must therefore divide $f$.
The cube-root example uses only that the order of a nonzero residue
modulo a prime divides the size $\ell-1$ of the multiplicative group;
here $\ell$ is odd and not 3, so $(-1+v)/2\ne1$.

## C5 — PROVED. Factorization for arbitrary branches and an all-length second-branch test

Assume $L\ge2$, so $B,D>0$. Write $s=(-1)^{L-1}$. Without assuming
integrality of $\eta$,

$$
U_L=\frac{P_L}{D}\epsilon\frac{\eta-s}{1+\epsilon}
   =\frac{rP_L}{B}\epsilon\frac{\eta+s}{1+\epsilon}.
$$

For a unit branch $\eta=\epsilon^h$, let $e=0$ if $s=(-1)^h$,
$e=1$ otherwise. Use C4's **even row** $(H,z,I,w)$ if $e=0$,
its **odd row** if $e=1$, irrespective of $L$.
Put

$$
V_h=\epsilon\frac{\epsilon^h-(-1)^h}{1+\epsilon},\qquad
D_h=\frac{R_h-2(-1)^h}{q+4}.
$$

For $h\ge1$, $V_h\in\mathbb Z[\alpha]$, $D_h=|N(V_h)|\in\mathbb Z_{>0}$,
and $U_L=z(\sqrt u)^e V_h$. For an integral radicand this gives

$$
\operatorname{den}(z)^2\mid u^e D_h,\qquad
z\operatorname{Tr}(V_h)\in 2H\mathbb Z .
$$

In particular if $J=\operatorname{den}(z)$, $L\ge4$ and the tail
is genuine, the integer $f=J(H-z)$ satisfies
$1\le f<J w$ for $e=0$ and $1\le f<Jw/\sqrt u$ for $e=1$.

Proof. In C1's matrix,
$B+Dr=(t/\alpha)U_L$ by the recursion for $y_L$, and
$(B+Dr)/(B-Dr)=s\eta$. Also
$2r(-1)^L P_L=(A+Cr)(Dr-B)+(A-Cr)(B+Dr)$.
Substituting $U_L'=-sU_L/(\epsilon\eta)$ (C1), the right side of
the determinant expansion is $-U_L(B-Dr)(1+1/\epsilon)$, so
$2r P_L=sU_L(B-Dr)(1+1/\epsilon)$.
Substituting $2Dr=(s\eta-1)(B-Dr)$ and
$2B=(s\eta+1)(B-Dr)$ now gives both factorizations.
Since $T^h-(-1)^h$ is divisible by $T+1$ in $\mathbb Z[T]$,
$V_h$ is integral in the given order. Taking norms, using
$N(1+\epsilon)=q+4$ and $\epsilon'=1/\epsilon$, gives $D_h$.
The hypotheses $h\ge1$, $\epsilon>1$ ensure the norm is nonzero.
Now $N(U_L)$ is an integer, giving the denominator divisibility
by reduction to lowest terms. The trace condition follows by comparing
the rational coefficient ($e=0$) or the $\sqrt u$ coefficient ($e=1$)
as in C4. The same normalized recurrence in C4 gives the bounds on $f$:
its derivation of $0<H-z<H\sum_{i\in I}1/b_i$ never used $h=1$ or
integrality of $z$.

**Application: $h=2$, $L$ odd, $q$ squarefree.** Here $e=0$,
$V_2=\epsilon\alpha$, $D_2=q$, $\operatorname{Tr}V_2=q(q+3)$.
Hence $z$ is an integer and $a\mid f q(q+3)$ with $1\le f<L-3$.
Define $B$ in this paragraph only as the product of the full
prime powers in $a$ for primes $\ell\ge5$ with $\ell\nmid u$ and
$-3u$ nonsquare modulo $\ell$. Then $B<L-3$. Indeed, an odd prime of
$q$ divides $u$ because $q$ is squarefree and $\gcd(q,q+4)\mid4$.
An $\ell\ge5$ dividing $q+3$ has $uc^2\equiv-3\bmod\ell$, so
$-3u\equiv(uc)^2\bmod\ell$. Thus $B\mid f$. This excludes cases
of the second branch in arbitrary odd lengths, not just length four.
In length five, $f=1$ and $a\mid q(q+3)$ are necessary.

## C6 — PROVED. Exact split of the obstruction even off the unit branches

Use $Y=2BD/(tP_L)$, the $\alpha$ coefficient of $\eta$, and let
$J=\operatorname{den}(Y)$ in lowest terms. Divide each column by
its own content: $(a_i,c_i)=(A_i,C_i)/\gcd(A_i,C_i)$. Put

$$
G=\gcd(c_{L-1},c_L),\qquad H=\gcd(a_{L-1},a_L),\qquad
W=G\,H/\gcd(H,k).
$$

**For every actual tail with $L\ge2$, whether or not $\eta$ is
integral,**

$$
\boxed{\quad d=\gcd(d,J)\,\gcd(d,W).\quad}
$$

More precisely for a prime $\ell\mid d$, $e=v_\ell(d)$,
$l=v_\ell(k)$, and $\delta=v_\ell(C_{L-1})-v_\ell(A_{L-1})$,

$$
v_\ell(\gcd(d,W))
=\min(e,\max(0,\delta,-l-\delta)).
$$

Thus a nonintegral part of $M$ that has no support on the two
primitive common rows must be absorbed, to its **full multiplicity**,
by the coefficient denominator of $\eta$. For instance the condition
$\gcd(d,JW)=1$ is sufficient for the conjecture by `square_ratio`.
On unit branches $J=1$ and C3 prescribes the same row simultaneously
at every prime, a stronger conclusion than a product of two row tests.

Proof. Fix $\ell\mid d$, write $v=v_\ell$. As in C3,
$v(4)=v(q)$ and $v(1/M)=e$. C1 gives
$YS=4BDr/|B^2-kD^2|$ by subtracting the conjugates of $\eta$.
Therefore

$$
e+v(Y)=v(B)+v(D)-v(B^2-kD^2).
$$

Since $\delta=v(D)-v(B)$, this equals $\delta$ if $\delta>0$
and $-l-\delta$ if $\delta<-l$, by unequal valuations. In the
remaining interval $-l\le\delta\le0$ it is at most zero, including
the equal-valuation case. It follows that
$e-\min(e,v(J))=\min(e,\max(0,\delta,-l-\delta))$.

To pass from one column to the common rows, use
$U_L=(\alpha/t)(B+Dr)$ with
$\alpha=(q/2)(1+r/M)$. Up to a common rational scalar, the next
column is $(B+kD/M,D+B/M)$. If $\delta>0$, the first coordinate
has valuation $v(B)$ and the second at least
$v(B)+\min(e,\delta)$. Thus $v(G)\ge\min(e,\delta)$ while
$v(G)\le\delta$ from the earlier column and $v(H)=0$.
If $\delta<-l$, the second has valuation $v(D)$ and the first
at least $v(D)+l+\min(e,-l-\delta)$. Therefore $v(H)$ lies
between $l+\min(e,-l-\delta)$ and $-\delta$, and $v(G)=0$.
In the middle interval already $v(c_{L-1})=0$ and
$v(a_{L-1})\le l$, so $v(W)=0$. This proves the stated identity
prime by prime.

## C7 — DEAD END. Neither conductor membership nor consecutive powers suffice

First, the wording “tail condition is equivalent to
$U_N\alpha\in\mathbb Z[r]$” in the informal dossier needs the
actual orbit equation in the reverse direction. For $k=2$, $q=32$,
we have $\alpha=16+12\sqrt2\in\mathbb Z[\sqrt2]$. Every $U_i$ obeys
the membership test, while $M=4/3$. The actual tail has digit 4 by
`explicit_two` ($a=g=1$). Thus conductor membership alone is not
sufficient, even with the field and size conditions.

Second, on the genuine orbit $k=23540=2^2\cdot5885$, take $q=535$,
$S=7\sqrt{5885}$, $M=1070/7$. Direct recursion gives digits
$(153,357,401,535,805)$ and

$$
U_2=54774+357r,\qquad U_3=22018995+143514r,\qquad
\beta_2=\epsilon^2,\quad\beta_3=\epsilon^3 .
$$

Nevertheless $x_3=(1604/1605)\alpha$ has trace $1604/3$, not
$b_3=535$. Hence even the exact consecutive powers of the prescribed
order's norm-one unit, with $b_3=q$, do not force $M$ integral.
This is a near miss only; it does not disprove the implication with
the missing trace constraint imposed. Exact reproduction:
`py -X utf8 -B near.py`.

## C8 — COMPUTED. Exact identity checks

From this directory run `py -X utf8 -B check.py`,
`py -X utf8 -B split.py` and `py -X utf8 -B near.py`.
The first script works with pairs of rational coordinates in
$\mathbb Q[r]$, taking floors by integer square root. It checks all
9,900 nonsquare $2\le k\le10^4$ through indices 0–23 (237,600
transitions). The 981 fixed-point hits all start at index two.
No case outside $g\mid2a^2$ in that range had consecutive
$\beta_i,\beta_{i+1}$ with integral traces for $1\le i\le23$.
C7 explains why extrapolating that observation fails.

To test even those identities for which there is no true late tail,
at each $2\le i\le23$ use the **formal** parameters
$t=\operatorname{Tr}(x_i)>0$, $q=-t^2/N(x_i)>0$,
$\alpha=(q/t)x_i$. Here $x_i>1>y_i>0$ gives the signs.
Then $\operatorname{Tr}(\alpha)=q$, $N(\alpha)=-q$, so the C1,
C2 and C5 algebraic identities up to index $L=i$ still apply, though
$t,q$ need not be integers and this is not a tail assertion.
For C6 the proof still works: $v(q+4)>v(q)$ implies $v(q)=v(4)$
by subtraction, even for rational $q$. With
$Z=|A^2-kC^2|$, $m=|AB-kCD|$, the Möbius inverse gives
$x_i=(m+P_i r)/Z$, so $M=m/P_i$ and $Y=BDZ/(mP_i)$;
`split.py` uses these integer forms. In 217,800 formal checks
196,172 had $d>1$: 19,009 carried entirely by the common rows,
673 entirely by the coefficient denominator, 176,490 mixed.

For all 515 NB8 records in `r01/D-compute/mining.json`, the
first script checks the identities both on the rational radicand
$k=1+1/X$ with $a=1$ and on the integral proxy $k=a_{\min}^2(1+1/X)$,
where $X$ is the rational part of $x_1$ in that file. The latter
reuses the same inner word but **forces** $b_0=a_{\min}$: it is not
a genuine orbit at index zero. Both computations include three
steps on the constant tail. Branch counts are 505, 8, 2 for
$h=1,2,3$ respectively. Of the 515 scaled checks, 33 have $d>1$,
all carried by the common rows. The C3 identities and C5 denominator
and trace conditions were checked on the scaled records, including
the higher branches. The C4 general harmonic-sum defect inequality
and splitting divisibility passed on all 421 applicable scaled
records ($h=1,L\ge4$); the simplified length bounds using $a\le b_1$
are not asserted on the proxies. The scripts use integer arithmetic,
`Fraction` and SymPy integer factorization; no floating-point decisions.
