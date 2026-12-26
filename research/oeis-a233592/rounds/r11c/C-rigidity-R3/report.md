# C-rigidity-R3: endpoint parity for the split scan

## C1 — PROVED: interpreting either bounded scan

I use the notation of `oeis-a233592.R3.H2.R1.H{1,2}.R1.lean`, `def H1` in each file. Suppose the scalar hypotheses up through $m^2<k<(m+1)^2$ and the two final coefficient equations hold. Then the genuine orbit hits the fixed quotient $\alpha$ by step $N=(q-m)(q+m+11)$, and the final finite set is exactly the values with odd multiplicity before the least hit $n$. Every member lies in $[m,q)$, and $n\ge5$.

Indeed $k$ is positive and nonsquare by the consecutive-square bounds, so the upstream `Sykora.orbit`, `digit_pos`, `digit_mono` apply. Until the scan freezes, its polynomial $P(X)=A X^2+B X+C$ has $A>0>C$ and root $x_i$ at time $i$. Initially this is $X^2-k$. On nonnegative arguments its sign is the sign of $X-x_i$, by factoring as $(X-x_i)(A X-C/x_i)$. If $P(q+1)\le0$ then the state freezes forever, incompatible with the two final equations: these force $P(q+1)=A>0$. Otherwise $b_i=\lfloor x_i\rfloor\le q$, and `Nat.findGreatest` finds exactly $b_i$ (apply `Nat.findGreatest_eq_iff` with the sign test). Since $b_i>0$, `Int.mul_ediv_cancel_left` gives $(b_i C)/b_i=C$. Thus the update is $-X^2P(b_i+b_i/X)$, with leading coefficient $-P(b_i)>0$, constant $-A b_i^2<0$ and root $x_{i+1}$. This proves the invariant by induction, equivalently using `ZTime.scan_step`. At step $N$ we have $x_N^2=q(x_N+1)$, hence $x_N=\alpha\in(q,q+1)$ by `A233592Astra.root_bounds` ($x_N\ge1$, $q\ge17$). This is a fixed quotient. Choose the least such $n\le N$. No earlier digit equals $q$: by monotonicity it would force $b_{n-1}=q$, giving $x_{n-1}=q+q/\alpha=\alpha$. All later digits are $q$. The toggle updates therefore give exactly the asserted parity set (induct on the scan time using membership in `erase` and `insert`).

Even without the two terminal equations, every recorded digit lies in $[m,q)$: the same induction applies until the first freeze, after which no more toggles occur, and $b_0=m$ by the consecutive-square bounds.

For $n\le4$, `SykoraSplitAux.early_tail` applies because $k$ is positive nonsquare and all digits from 4 onward are $q$. It gives $kq=M^2(q+4)$. Multiplying by $c^2$ and using $k=j^2D$, $c^2D=q(q+4)$ gives $(jq)^2=(cM)^2$ after cancelling $q+4>0$. Thus $c\mid jq$, so $c\mid q$ by coprimality, a contradiction. NB20 also excludes $n=5$ (this first fixed point is the least tail onset because $b_{n-1}<q$); the proofs below only need the weaker upstream bound $n\ge5$.

## C2 — PROVED: both endpoints occur exactly once; odd singleton leaf closed

Put $g=k-m^2$; $1\le g\le2m$. If $b_1=m$ then $\sqrt k-m>m/(m+1)$ by $x_1<m+1$. This forces $k>(m+1-1/(m+1))^2=(m+1)^2-2+1/(m+1)^2$, so $g=2m$. But then $x_1=(\sqrt k+m)/2$, $x_2=\sqrt k+m$ and $x_2^2=2m(x_2+1)$, with $b_2=2m$. All digits from 2 onward are $2m$, hence $q=2m$, contradicting C1. Therefore $b_1>m$.

Write $t=b_{n-1}$ and $a=b_{n-2}$. Use the positive conjugate magnitude $z_0=\sqrt k$, $z_{i+1}=b_i/(b_i+z_i)$; all $z_i>0$ and $z_i<1$ for $i\ge1$. By `A233592Astra.predecessor` with $k$ positive nonsquare, the first hit at $n$, and $q<\alpha<q+1$, we have $t=\alpha z_{n-1}$. Hence $t z_{n-2}=a(\alpha-t)$. Here $a>0$, $\alpha-t>1$ and $z_{n-2}<1$ since $n\ge5$, so $t>a$. By monotonicity both $m$ and $t$ occur exactly once and are distinct.

Consequently `oeis-a233592.R3.H2.R1.H2.R1.H1` holds without using its proposed square test: the premise `T.2.card = 1` is impossible. For `oeis-a233592.R3.H2.R1.H1.R1.H1` the premise `T.2.card = 2` forces precisely $\{m,t\}$, with all interior digits in adjacent equal pairs. This is orbit input, not a purely scalar exclusion.

## C3 — PROVED: the paired interior forces a unit defect

Assume the two-member case in C2. Put $h=q-t\ge1$ and $f=\alpha-q\in(0,1)$. The conjugate identity in C2 gives
$$t>a(h+f),\qquad a\ge b_1\ge m+1.$$
The first complete quotient $x_1$ satisfies
$$F(x_1,1)=0,\qquad F(X,Y)=g X^2-2m^2 XY-m^2Y^2$$
by squaring $\sqrt k=m+m/x_1$. The entire interior, from digit 1 up to and including digit $n-2$, is a product of adjacent pairs by C2: each value occupies a single interval by monotonicity and has even count. For each pair of digit $b$ the two successive substitutions have matrix
$$\begin{pmatrix}b&b\\1&0\end{pmatrix}^2=b\begin{pmatrix}b+1&b\\1&1\end{pmatrix}.$$
Drop the positive scalar $b$ and multiply these matrices in forward digit order, obtaining $U=\left(\begin{smallmatrix}A&B\\C&E\end{smallmatrix}\right)$ with integer entries, determinant one and all entries positive (the interior is nonempty). For $z=x_{n-1}$ this means $x_1=(Az+B)/(Cz+E)$, with $A/C>x_1$ since $AE-BC=1$. Thus the leading coefficient $H=F(A,C)$ of $F\circ U$ is positive: $F(X,1)$ has just one positive zero, namely $x_1$.

Now $z=t+t/\alpha=t\alpha/q$, so $z^2=tz+t^2/q$. It is irrational by `Sykora.orbit`. Write
$$F(AX+BY,CX+EY)=H X^2-KXY-JY^2,\qquad H,K,J\in\mathbb Z.$$
Evaluating at $(z,1)$ and separating the rational and irrational parts gives $K=Ht,\ qJ=Ht^2$ (multiply through by $q>0$, and any nonzero linear coefficient would make $z$ rational). In particular $q\mid Hh^2$ since $t^2-h^2=q(q-2h)$. Determinants of the binary quadratic forms give
$$4m^2 k=K^2+4HJ,\qquad 4m^2 kq=H^2t^2(q+4).$$
Indeed the discriminant scales by $(AE-BC)^2=1$, also a direct polynomial identity. Therefore $Ht<2m\sqrt k<2m(m+1)$, and
$$0<H h^2 < H t^2/a^2 < 2m(m+1)t/a^2 < 2q.$$
Every denominator here is positive; in the last step $t<q$ and $a\ge m+1$. The only possible positive multiple is **$Hh^2=q$**.

Set $R=Hh-1$. Then
$$t=hR,\quad R>a,\quad K=R(R+1),\quad J=R^2,\quad
4m^2k=K^2+4HR^2.$$
Indeed $R>a$ follows from $t>ah$ and $J=R^2$ follows by cancelling $q=Hh^2$ in $qJ=Ht^2$. Moreover $\gcd(g,m)=1$: any common prime would divide every coefficient of $F$, hence also $H,J$; this contradicts $\gcd(H,R)=1$. Finally $x_1<b_1+1\le a+1\le R$ while $g x_1=m(\sqrt k+m)>2m^2$, giving
$$2m^2<gR.$$

## C4 — PROVED: consecutive-square rigidity closes the two-member leaf

Retain C3 and put $P=K+2H$, $W=2m^2+g$. Direct expansion gives
$$P^2-4m^2k=4H(R+H),\qquad W^2-4m^2k=g^2.$$
Since $(W-1)^2-4m^2k=(g-1)^2-4m^2<0$ by $1\le g\le2m$, the integer $P$ satisfies $P\ge W$.

* $h=1$ is impossible. Indeed $f=q/\alpha>q/(q+1)>1/2$ since $q\ge17$. Thus $R=t>a(1+f)>3(m+1)/2$, contradicting $R^2<K<2m(m+1)$.
* If $h\ge3$ then $R\ge3H-1$. Consequently
  $$2P-1-4H(R+H)\ \ge\ 2H^2+2H-1>0.$$
  For example, substitute $R=3H-1+v$ with $v\ge0$; the extra terms are $(8H-2)v+2v^2$. Hence $(P-1)^2<4m^2k<W^2$, so $P=W$.
* If $h=2$ then $R=2H-1$ and
  $$4P-4-4H(R+H)=4H^2+4H-4>0.$$
  Thus $(P-2)^2<4m^2k<W^2$, giving $P=W$ or $P=W+1$. In the latter case
  $$g^2=4H(R+H)-2P+1=R^2.$$
  Then $g=R$ and $2m^2=P-1-R=R(R+1)>gR$, contradicting C3.

It remains to exclude $P=W$. Here $g^2=4H(R+H)$ and $H\mid P$ because $H\mid R+1$. In particular $H\mid g^2$ and $H\mid(2m^2+g)$, hence $H\mid4m^4$ by squaring the congruence. Since $\gcd(g,m)=1$ and $H\mid g^2$, we have $\gcd(H,m)=1$, so **$H\mid4$**.

* For $H=2$, $R=2h-1$ is odd, and $(g/2)^2=2(R+2)$ is $2\bmod 4$, impossible (here $4\mid g^2$ implies $2\mid g$).
* For $H=4$, $16\mid g^2$ forces $4\mid g$. Then $4\mid2m^2+g$ forces $2\mid m$, contradicting coprimality.
* For $H=1$, $2m^2=R(R+1)+2-g<gR$ gives $g>R$. Therefore $(R+1)^2\le g^2=4(R+1)$, so $R+1\le4$. This contradicts $q=h^2=(R+1)^2\ge17$.

Thus the two-member premise is impossible too, proving `oeis-a233592.R3.H2.R1.H1.R1.H1` independently of the proposed residue test. Both arguments are mathematical proofs, not Lean-checked files. No squarefreeness of $D$ or interval-sieve assumptions were required.

## C5 — PROVED: supplementary scalar rigidity for the singleton test

Drop the final scan conditions. Suppose $0<d<q$, $y>0$, $2jy^2<c$, and $2d=cj(Dy^2-x^2)$. The remaining scalar hypotheses imply the following restrictions. We use $D\ge2$ (nonsquare natural) and $c\le q$ (otherwise $c^2D\ge2(q+1)^2>q(q+4)$).

1. **$d\ne m$, even without the offset restriction.** Define $\ell=(q+2)y-c|x|$, a positive integer by $c^2D=(q+2)^2-4$ and $Dy^2>x^2$. If $d=m$, then
   $$2cm=j\big(\ell((q+2)y+c|x|)-4y^2\big)=2j(q+2)-2s.$$
   Since $4y^2<2c\le2q$, this forces $y\ell<4$. But
   $$2j(q+2)(y\ell-1)+2s=j(\ell^2+4y^2).$$
   For $y\ell=1$ the right side is $5j<2s$. For $y\ell=2,3$, the pairs $(y,\ell)=(1,2),(2,1),(1,3),(3,1)$ give at most $37j$, smaller than $2j(q+2)$ since $q\ge17$.
2. **$e=+1$ is impossible.** Write $x=\lfloor qy/c\rfloor+1$ and $u=cx-qy$; `Int.emod_nonneg`, `Int.emod_lt_of_pos` and the division algorithm give $1\le u\le c$. Positivity of the norm implies $u<2y$. Expanding $(cx-u)(cx+4y-u)=c^2Dy^2$ gives
   $$c\big(2x(2y-u)-c(Dy^2-x^2)\big)=u(4y-u).$$
   The right side is positive and strictly below $4y^2<2c/j$, forcing $j=1$ and the bracket to equal 1. Then $2d=c(Dy^2-x^2)=2x(2y-u)-1$ is odd, impossible.
3. **$e=-1$ forces $j=y=1$ and $1\le g\le2$.** Indeed $0\le x=\lfloor qy/c\rfloor-1\le qy/c-1$ since $c\le q$. Thus
   $$2d\ge j(4qy^2/c+2qy-c)>jq(2y-1).$$
   As $d<q$ this forces $j=y=1$. Then $q=cm+s-2$ with $0<s-2<c$, so $x=m-1$ and $c(g+2m-1)=2d<2cm+2(s-2)$ gives $g\le2$.

## C6 — DEAD END: unrestricted arithmetic witnesses

The scalar tests alone cannot contradict either proposed conclusion if one retains just digit bounds $m\le d<q$ (and distinctness for a pair). Here are non-good examples, i.e. $g\nmid2m^2$. For both examples, let $W_0=s(q+2)-2j$. Equal integer quotients for $cm(q+1)$ and $cm(q+2)$ upon division by $W_0>0$ verify the entire `Finset.Icc` implication.

* Singleton: $(q,c,j,D,m,s)=(338,78,1,19,4,28)$, $y=6$, $e=0$, $x=26$, $d=312$. Indeed $338\cdot342=78^2\cdot19$, $4^2<19<5^2$, $78\cdot4+28=340$, $3<28<78$, $312\bmod28=4$, and neither 338 nor 342 is divisible by 78. The two quotients are both 11 for $W_0=9518$. Now $72<78$ and $78(19\cdot36-26^2)=624=2d$.
* Pair: $(q,c,j,D,m,s)=(252,96,1,7,2,62)$, $(d_1,d_2)=(2,192)$, $r=1$. Indeed $252\cdot256=96^2\cdot7$, $2^2<7<3^2$, $96\cdot2+62=254$, $3<62<96$, $192\bmod62=6$, and neither 252 nor 256 is divisible by 96. The two quotients both equal 3 for $W_0=15746$. Now $0\le1<7$ and $2\cdot2\cdot192-96=672=96\cdot7$.

Both have $j=1$ so the coprimality hypothesis is automatic. Neither is a counterexample to a Lean statement; the crucial additional input is C2 for a singleton and the integral determinant-one interior of C3 for a pair.

## C7 — PROVED: general interior defect and Lean implementation details

There is a useful stronger necessary condition for both scans. Keep the terminal equations and scalar hypotheses of C1, but drop the cardinality constraint. Let $V_*$ be the product of the **interior** values of odd multiplicity, not including $m,t$ (empty product 1). Define $g_0=\gcd(g,m^2)$. Then there exists an integer $L$ with
$$0<L,\qquad g_0\mid L,\qquad a^2 L < 2m(m+1)V_*.$$
The two-member proof is the special case $V_*=1$, for which $L=1$ and $g_0=1$.

To see this, apply the upstream `SPPairs.compression` to $u(i)=b_{i+1}$ for length $n-2$, using `Sykora.digit_pos` and `digit_mono` (positive nonsquare $k$ by C1). The set sequence starting at $\varnothing$ and toggling each $u(i)$ is provided by `sequence` in the respective leaf namespace. By membership induction its final set is the interior odd set, or equivalently the C1 set with $m,t$ removed, since neither occurs inside. The compression lemma gives a positive integer factor $G$ dividing each matrix entry and the product identity $\prod u(i)=G^2 V_*$. By `SykoraSplit.signed_det` on this same sequence and length, dividing the entries by $G$ gives an integer matrix $U$ with $(\det U)^2=V_*^2$. In Lean one can use the four witnesses to entry divisibility directly, without `ediv`. The necessary prefix relation
$$x_1(Cz+E)=Az+B$$
follows by induction on the number of substitutions $x_i=b_i+b_i/x_{i+1}$, multiplying through by the positive next quotient at each step, then cancelling $G$. This avoids divisions by matrix entries. In particular $F(Az+B,Cz+E)=0$ by homogeneity, whether or not the denominator's sign was separately established.

The coefficient comparison of C3 still yields $K=Ht$, $qJ=Ht^2$, and now $K^2+4HJ=4m^2kV_*^2>0$. Hence $H\ne0$ and one can negate all three coefficients if necessary to make $H>0$. All three are multiples of $g_0$ by the coefficients of $F$. Set $L=Hq-2K+J$, so $g_0\mid L$ and
$$qL=H(q-t)^2=Hh^2>0.$$
The discriminant gives $K^2<4m^2(m+1)^2V_*^2$ since $J>0$, hence $K<2m(m+1)V_*$. The completely integer estimate is
$$q a^2 L=H(ah)^2 < Ht^2=Kt<2m(m+1)V_*q,$$
using $ah<t<q$ from C2. Cancel the positive $q$. For the two-member case the bound $m(m+1)<a^2$ gives $L<2$; integrality gives $L=1$ as in C3. These steps can use `ring` for the identities, `mul_lt_mul_of_pos_left` for scaled inequalities, and `omega` after bounding $L$. For C4's final divisibility step, $4m^4=(2m^2+g)(2m^2-g)+g^2$; cancel $m^4$ by natural coprimality after transferring nonnegative integer data to naturals. This version also avoids any need for inverse matrices or binary-form libraries.

## C8 — COMPUTED: exact symbolic and finite checks

Script: `research\oeis-a233592\rounds\r11c\C-rigidity-R3\check.py`. From the repository root:

```powershell
py -X utf8 'research\oeis-a233592\rounds\r11c\C-rigidity-R3\check.py' 30000
```

The scan uses the exact positive-root floor $(\operatorname{isqrt}(B^2-4AC)-B)\mathbin{//}(2A)$, asserting both strict polynomial signs. Removing a common positive integer content commutes projectively with the homogeneous update, preserves all sign and equality tests, and changes no toggles. Overshoots freeze; if $B=C=-bA$ then $x_i$ is fixed at digit $b$ and only the parity of the remaining number of steps matters. For the scalar interval sieve the largest $i$ satisfying the antecedent is $\min(q,\lfloor cm(q+2)/W_0\rfloor)$, and if that is zero the check is vacuous. Every $c$ with $c^2\mid q(q+4)$ is enumerated as a divisor of the maximal square root factor, **without** requiring $D$ squarefree. All $1\le j\le\lfloor(c-1)/3\rfloor$ are tested; $m,s$ are uniquely given by `divmod` as $s<c$. The singleton square scan exhausts all admissible positive $y$ and all three offsets (positive divisors mean Python `//` matches `Int.ediv`). The pair residue check enumerates all possible $t<q$ with $t>(m+1)(q-t)$ and $cj\mid 2mt$, using `sympy.sqrt_mod` to decide existence of $r\bmod D$. The separate C4 test enumerates all $h^2\mid q$.

For $17\le q\le30000$ there were 2,937 split factorizations, 156,026 values of $j$ before filtering, and 29,568 scalar tuples after filtering. The exact scans had 28,959 overshoots and 609 fixed points below $q$, with no hits at $q$. Of 240,639 admissible $(\text{tuple},y,e)$ tests, 20 gave integral $0<d<q$ at $e=-1$, 7,818 at $e=0$, and none at $e=1$; none gave $d=m$. Of 11,868 possible endpoint values after the size and divisibility tests, 1,681 admitted a square residue. All 39,251 C4 inputs after $R>m+1$, $\gcd(g,m)=1$, $2m^2<gR$ failed the discriminant equation. These checks support, but are not used in, the universal proofs.

The same run checked 42 rational identities and one matrix identity symbolically with SymPy. As an independent test of the unrestricted pair obstruction, for every scalar tuple through $q=500$ it also explicitly formed $\{r^2\bmod D:0\le r<D\}$ and tested all $m\le d_1<d_2<q$: 161,047 of 5,942,577 such pairs passed the proposed divisibility condition.
