# A-fargap: a backward cap tree

I use the dossier and cite the accepted notebook NB1–NB5, not a new proof of
those results. Let $x_i$ be the complete quotients, $b_i=\lfloor x_i\rfloor$,
$y_i=-x_i'$ (field conjugation), $N$ the first hit of
$\alpha=(q+\sqrt{q(q+4)})/2$, and $\varepsilon=q+1-\alpha$.
In the question's even-$q$ hypotheses, or their odd-$q$ counterparts with
$q\ge2$, $k=j^2u$ is a positive nonsquare by $m^2<k<(m+1)^2$,
$m=b_0$, and $\sqrt k=(j/c)\sqrt{q(q+4)}$. A positive solution of the
fixed-point equation is necessarily $\alpha$, with floor $q$ and next
quotient $\alpha$. Hence we have a constant tail if there is a hit. The
upstream `four_to_two`, `two_iff`, `explicit_two` imply $N\ge5$ when
$c\nmid jq$: otherwise the positive gap $g=k-m^2\le 2m$ would divide
$2m^2$ and the eventual digit would equal $4m^2/g$, yielding
$kq=m^2(q+4)$ and thus $jq=cm$. In all subsequent arguments digits are
positive nondecreasing by upstream `digit_pos`, `digit_mono`. The
conjugate recursion is the one in the cited sibling H1 proof; it applies
because all $x_i$ lie in the same real quadratic field and are irrational
by upstream `orbit`. In particular $y_N=\alpha-q$, $y_0=\sqrt{k}$,
$y_{i+1}=b_i/(b_i+y_i)$, so $0<y_i<1$ for $i\ge1$.

## C1 (PROVED): backward cap and an endpoint test

Define $Z_i=y_i/(1-y_i)$ for $i\ge1$. Assume $N\ge5$ and $b_1\ge B>0$
for a real lower bound $B$. Then $Z_N=\alpha$ and
$$
 Z_{i-1}=\frac{M_i}{Z_i-M_i},\qquad M_i=b_{i-1}\quad (i\ge2).
$$
For $4\le i\le N$,
$$
 \frac{B}{B+1}< Z_i-M_i < \frac{M_i}{B}.
$$
At $i=3$ the sharper test is
$$
 \frac{B}{2B+1}<Z_3-M_3<\frac{M_3}{2B}.
$$
Finally one must have the exact endpoint relation
$$
 Z_2=2b_1+1-\frac1{x_2+1},\qquad M_3<x_2<M_3+1.
$$

Indeed $Z_N=\alpha$ follows from $\alpha^2=q(\alpha+1)$. The recursion
gives $Z_i=M_i/y_{i-1}$, hence $Z_i-M_i=M_i/Z_{i-1}
=M_i y_{i-2}/b_{i-2}$ for $i\ge3$. Since $y_s>B/(B+1)$ for $s\ge2$
by the recursion, the first pair of bounds follows by monotonicity.
Also $y_1=x_1/(2x_1+1)$ by $x_1=m/(\sqrt{k}-m)$, and
$x_1>b_1\ge B$, giving the second pair. Thus
$Z_2=2b_1+b_1/x_1$; the final formula uses
$x_1=b_1(1+1/x_2)$. The inequalities for $x_2$ use irrationality.

## C2 (PROVED): a finite, rigorous backward sieve for arbitrary length

Here is an exact certificate rule, implemented in `caps.py`. Fix $L>0$,
$q\ge Q>2L$ with $Q$ an integer. Assume
$b_1\ge B(q)=q/L-2$. This follows whenever $w\le Lj$, since
$$
x_1=\frac{j(q+2)-w}{w-2j\varepsilon}>\frac{j(q+2)}w-1
$$
by $0<\sqrt k-m=(w-2j\varepsilon)/c$. The numerator is $cm>0$.

Put $z=\varepsilon$, so $0<z=1/(\alpha+1)<1/q$,
$q=z^{-1}-2+z$. A node stores a congruence $q\equiv s\bmod n$ and
polynomials $P,R$ over the rationals with
$Z_i=P(z)/(zR(z))$. Initially $i=N$, $(P,R)=(1-z,1)$ and parity gives
$s\bmod 2$. For any $a,b$ put $F_{a,b}=a+(b-2a)z+az^2=z(aq+b)$.
Choose
$$
 a=P_0/R_0,\qquad b=2a+(P_1-aR_1)/R_0,\qquad
 D=(P-F_{a,b}R)/z^2 .
$$
Thus $D$ is polynomial and $Z_i=aq+b+zD/R$. Subscripts denote
coefficients, with absent coefficients zero. For $t=1/Q$ and
$\|P\|_t=\sum |P_j|t^j$, check
$r=|R_0|-\|R-R_0\|_t>0$ and $a>0$. An enclosure $[e_-,e_+]$ for
$zD/R$ is $[-E,E]$ with $E=t\|D\|_t/r$. Replace its lower or upper
endpoint by $0$ if respectively
$\operatorname{sgn}(R_0)D_0\ge\|D-D_0\|_t$ or
$\operatorname{sgn}(R_0)D_0\le-\|D-D_0\|_t$; the triangle inequality
and constant sign of $R$ justify this.

The two possible cases are interior $i\ge4$ ($f=1$) and endpoint $i=3$
($f=2$). The latter is tested only after at least two steps since
$N\ge5$. C1 says $h=aq+b-M_i$ necessarily satisfies
$$
 \frac{B(Q)}{fB(Q)+1}-e_+
 \le h\le
 \max\left(\frac{aL}f,\frac{aQ+b+e_+}{fB(Q)+1}\right)-e_- . \tag{1}
$$
Indeed $Z_i-M_i<M_i/(fB(q))$ implies
$Z_i-M_i<Z_i/(fB(q)+1)$; the ratio with numerator $aq+b+e_+$
is fractional linear, so its supremum is at $Q$ or infinity. At the
root additionally $h\ge2$ because $b_{N-1}\le q-1$ by minimality (if
$b_{N-1}=q$, $x_{N-1}=q(1+1/\alpha)=\alpha$).

For every $h$ in (1) satisfying $h\in as+b+\frac1d\mathbb Z$,
$d=\operatorname{den}(an)$ in lowest terms, there is exactly one
progression of $q$ modulo $nd$ within $s\bmod n$ with $aq+b-h$
integral. In fact writing $q=s+kn$ gives
$k\operatorname{num}(an)\equiv d(h-as-b)\pmod d$; the multiplier is
coprime to $d$. These progressions exhaust the options by integrality of
$M_i$. The child pair for $Z_{i-1}$ is exactly
$$
 (P_*,R_*)=(F_{a,b-h}R,\ (P-F_{a,b-h}R)/z).
$$
The division is polynomial; the formula follows by C1. Interior children
continue the recursion.

For an endpoint child write $Z_2=Aq+C+e$ with certified bounds
$E_-\le e\le E_+$ by the same rule. C1 implies
$$
 -E_+-1/(B(Q)+1)\le Aq+C-(2b_1+1)\le -E_- . \tag{2}
$$
Enumerate half this difference by the progression rule with coefficients
$(A/2,(C-1)/2)$ and half the interval. One can retest (2) on each output
progression with $Q$ enlarged to its least value $\ge Q$, recomputing
$E_\pm$ there. This is the optional final refinement in `caps.py`.
Thus a hit always leaves either a surviving endpoint or a node at the
chosen depth: the argument takes no upper bound on $N$.

## C3 (PROVED using exact finite rational certificates): wider uniform exclusion

For $q\ge10000$, any late hit ($N\ge5$) satisfies
$$
 b_1<\frac{q}{L}-2,\qquad
 L=\begin{cases}169/50& q\ \text{even},\\13/4& q\ \text{odd}.\end{cases}
$$
Consequently, **for every nonintegral candidate** the gap necessary for
a hit is $w>169j/50$ for even $q$ and $w>13j/4$ for odd $q$. Here the
finite range $2\le q<10000$ uses the exact integer check in round 1
A-escape C4 (used by notebook NB2–NB5), which exhausts all $j<c$
with $c\nmid jq$ and $c^2u=q(q+4)$, $u$ squarefree. Its stopping
conditions are either a digit above $q$ or a smaller fixed point, both
precluding a hit. No new assumption about lower tails is needed.

Proof for $q\ge10000$: applying C2 gives the following complete
interior trees. Each entry records path of $h$'s; residue $s\bmod n$;
$1/a$; $b$; lower error in millionths rounded down (all upper errors
are zero). Powers and comparisons involve only small rational numbers.

|Parity|Path|Residue|$1/a$|$b$|$10^6 e_-$ rounded down|
|---|---|---|---:|---:|---:|
|both|empty|given parity|1|1|−100|
|both|2|given parity|2|−1/4|−63|
|both|3|given parity|3|−5/9|−41|
|even|3,10/9|2 mod 6|10/3|−139/100|−73|
|even|3,10/9,101/100|8 mod 30|101/30|−22071/10201|−192|
|odd|2,5/4|1 mod 2|5/2|−1|−89|
|odd|2,5/4,1|5 mod 10|5/2|−206/125|−203|
|odd|2,5/4,6/5|3 mod 10|3|−143/90|−157|
|odd|2,5/4,6/5,97/90|23 mod 30|97/30|−19054/9409|−343|

No endpoint survives. In particular the two close endpoint options on
the last odd path, with $h=4711/9409$, have residues $856793$ and
$6694253$ modulo $13709010$ before the final refinement in (2), with
differences $-3708/22193521$ and $5714/22193521$ respectively. Both
fail the refined bounds. The even path requires no endpoint refinement.

Reproduction in this folder:

```
py -X utf8 .\caps.py 169/50 10000 4 0 -v
py -X utf8 .\caps.py 13/4 10000 5 1 -v
```

Each ends with `survivors: 0 endpoints: 0`. This completes the proof by
C2. In particular when $c\mid q+4$ the gap has the form $w=c-2j$ by
NB2–NB5's $w>3j$ and the residue modulo $c$ (for the even board step,
$w\le c+1$ and $w$ even already give $w\le c$). Thus the even case
requires $269j<50c$ and the odd case $21j<4c$.

## C4 (PROVED by exact rational certificates): exceptions for $w\le4j$

For even $q$ a hit with $c\nmid jq$ and $w\le4j$ requires $N\ge7$ and
one of these **twenty progressions**:
$$
 q\equiv88\pmod {378},\qquad\text{or}\qquad
 q\equiv1088+1680v\pmod {3030}\quad (0\le v\le18).
$$
In particular the fraction of even integers in this list is at most
$1/189+19/1515=1702/95445$. For odd $q$ the analogous necessary list is
$$
 5\bmod10,\quad23\bmod30,\quad51\bmod70,\quad
 485,215,1055\bmod1110 .
$$
These are upper bounds on possible tail **digits**, not densities among
radicands or a claim that any listed digit works. Proof: use C2 at depth
four with $Q=10000$ (the same finite check as C3 below this). Commands
`py -X utf8 .\caps.py 4 10000 4 0` and
`py -X utf8 .\caps.py 4 10000 4 1` give respectively 20 and 6 interior
children with these exact residues and no endpoint. At four interior
steps the last index processed is $N-3\ge4$, hence $N\ge7$. For
comparison, `py -X utf8 .\caps.py 5 10000 3 0` gives just eight
progressions at depth three and no endpoint, so $w\le5j$ for even $q$
requires $q\equiv4,8,12\bmod14$ or $q\equiv8,2,26\bmod30$ or
$q\equiv6,54\bmod78$. The script's deeper tests can be used for
individual residue classes without increasing the lower cutoff.

## C5 (PROVED): a nonstationarity lemma for the infinite backward tree

Fix any real constant $L>2$. In C2, take the limiting **interior** tree
as $Q\to\infty$: start with all $q$ ($n=1,s=0$) or either parity, use
only $1\le h\le aL$ and $h\ge2$ at the root, and use exactly the same
progressions and polynomial pairs. Every node is well-defined: at the
next step $R_{*,0}=hR_0\ne0$ and $a_*=a/h>0$. Thus slopes after the
first step lie in $[1/L,1/2]$ and never increase. **Along every infinite
path, $d=\operatorname{den}(an)$ exceeds one infinitely often.**

Suppose not. Eventually the modulus $n$ is fixed, and $an$ is a
nonincreasing sequence of positive integers. Thus eventually $a$ is
constant, $0<a\le1/2$, and $h=1$ forever. From any such node use
$X=aq+b-1$ as an indeterminate, where $b$ is this node's offset. All
subsequent digits on the path are $X-k_\ell$ with $k_\ell\in\mathbb Z$,
because their slopes coincide and the digits are all integral on the
same nonempty progression. Write $T_\ell$ for successive values of $Z$
on this path (starting at $\ell=0$). In Laurent series at infinity,
$$
 T_\ell=(X-k_\ell)(1+1/T_{\ell+1}),\qquad
 T_\ell=X+O(1).
$$
In particular $T_0$ has **integral Laurent coefficients**. Indeed put
$t=1/X$, $U_\ell=tT_\ell$, so $U_\ell(0)=1$ and
$U_\ell=(1-k_\ell t)(1+t/U_{\ell+1})$. Simultaneous induction in the
degree gives integrality for all $\ell$ since the reciprocal of a series
with constant term one through degree $m$ uses only integer operations
on its coefficients through degree $m$.

But $T_0$ is an invertible fractional linear transform over $\mathbb Q(X)$
of $\alpha(q)$: every preceding Möbius step has nonzero polynomial
determinant $-M_i$, as its slope is positive. Hence
$$
 H(t)=at(2\alpha-q)
 =\sqrt{(1-rt)(1-(r-4a)t)},\qquad r=b-1,
$$
lies in $\operatorname{Frac}(\mathbb Z[[t]])$, with constant term one.
Here $q=(X-r)/a$ and $H$ denotes the branch with positive constant.

We derive a contradiction without any factorization theorem for power
series. Write $H=F/G$ with nonzero
$F,G\in\mathbb Z[[t]]$. For any prime $p$, any rational $x$ with
$|x|_p<1$ is a point of convergence in $\mathbb Q_p$ for both series.
If either $r$ or $r-4a$ is not integral at $p$, its reciprocal $x$ is
such a point and is a simple root of $H^2$ since $a>0$. This is
impossible: the equality $F^2=H^2G^2$ at the level of local series
around $x$ would give even order on the left and odd on the right.
Precisely, substitution $t\mapsto t+x$ is an automorphism of
$\mathbb Z_p[[t]]$ for $x\in p\mathbb Z_p$: each coefficient converges
by the binomial formula, and the inverse substitution with $-x$ follows
by reducing modulo $(p,t)^m$ for every $m$. One can clear the constant
denominators of $H^2$ before substitution. Thus $r,r-4a$ are integers.

It remains to handle the possible power of two in $a$. Substitute
$t=s/(1+rs)$ and multiply by $1+rs$; then
$J(s)=\sqrt{1+4as}$ is in $\operatorname{Frac}(\mathbb Z[[s]])$. Write
$J=F_1/G_1$ with **integral** series; cancel common powers of 2 so
at least one has nonzero reduction modulo 2. Since
$F_1^2=(1+4as)G_1^2$ and $4a$ is an integer, both then have nonzero
reduction. If $4a$ is odd, the two sides modulo 2 disagree: squares have
only even powers while $sG_1^2$ has a nonzero odd coefficient. If
$4a=2$ then reduction modulo 2 gives $F_1=G_1\bmod 2$ by injectivity
of squaring in $\mathbb F_2[[s]]$. Thus $F_1^2-G_1^2$ is divisible by
4, impossible for $2sG_1^2$. These alternatives exhaust
$0<4a\le2$. This contradiction proves C5.

## C6 (PROVED): arbitrarily strong caps for long preperiods outside sparse sets

For every $L>2$ and $\eta>0$ there is a finite union of residue classes
of natural density below $\eta$, and constants $N_0,Q_0$, such that
**all** late hits with $N\ge N_0$ and $q\ge Q_0$ outside these
classes satisfy $b_1<q/L-2$, hence $w>Lj$. Both parities are included.
In particular for any function $n(q)\to\infty$ the set of tail digits
admitting $N\ge n(q)$ and $w\le Lj$ has upper natural density zero.

Proof. A node of C5 has weight $1/n$ (the density of its progression),
and each child has weight $1/(nd)$. Partition $[1/L,1/2]$ into finitely
many intervals of ratio at most $5/4$, breaking boundary ties
consistently. For a child to stay in its parent's interval requires
$1\le h\le5/4$, since $a_*=a/h$. The grid spacing is $1/d$, so
there are at most $1+\lfloor d/4\rfloor$ such children. Their total
weight is at most the parent's, and at most $3/4$ of the parent's if
$d\ge2$.

From any fixed node, the total weight of descendants at distance $t$
that have stayed in one interval tends to zero. Indeed for each $K$
all such paths of sufficiently large length have at least $K$ steps
with $d\ge2$: otherwise by finite branching one can select an infinite
path with fewer than $K$ such steps (repeatedly take a child with
arbitrarily long continuations), contrary to C5. Weighting each path
additionally by $(4/3)$ for every such step gives a total at most the
initial weight by the preceding bound. This proves the assertion.

For the **union** of descendant progressions, the density tends to
zero even when intervals may change. Induct on the number of intervals
at or below the current slope. For a prescribed error, choose $t$
so the one-interval total weight is below half the error. All descendants
that have remained in this interval that long, no matter their later
behavior, are contained in that union of progressions. There are only
finitely many first exits before or at $t$, each to a lower interval
by nonincreasing slopes. For each, the induction hypothesis makes the
density of its deeper union arbitrarily small. The base case is exactly
the one-interval assertion. Applying this to the finite first level
proves that some fixed depth $D$ has union density below $\eta$.

Finally C5's limiting tree through any fixed depth contains the
interior choices for all sufficiently large $q$ satisfying C2's lower
bound. Indeed at each fixed node (1) for $f=1$ has endpoints tending to
$1,aL$ as $Q\to\infty$; the grid has positive spacing, so no points
outside the closed limiting interval survive for large $Q$. This
argument applies by induction to the finite set of nodes through that
depth. Take $N_0=D+3$ so all $D$ steps have indices at least four.
This proves C6, without selecting a growing depth under an asymptotic
estimate.

## C7 (PROVED): bounded length forces an affine-word or sparse Pell alternative

Fix $L>2$ and an integer $M$. For all sufficiently large tail digits $q$
of a candidate with $5\le N\le M$ and $w\le Lj$, either $u$ is bounded
or the reduced scale $j/c$ belongs to a **finite set of rational
constants depending only on $L,M$**. In the latter alternative the
ratio $w/j$ belongs to a finite set and the entire word
$m,b_1,\ldots,b_{N-1}$ belongs to a finite list of affine words in $q$.
More precisely the possibilities for $1+1/x_1$ are
$S/(q-r)$ or $(q+s)/S$, with $r,s$ from finite sets of rational
constants, and the latter requires bounded $u$.

Proof. Use C2 as in the last paragraph of C6 through the bounded depth,
now also allowing the endpoint. For each endpoint, $Z_2=Aq+C+O(1/q)$
with $A>0$, and (2) implies $Aq+C-(2b_1+1)=O(1/q)$. This difference is
on a fixed rational grid and so vanishes for all sufficiently large
$q$. Thus all $b_i$, $1\le i<N$, lie on one of finitely many affine
words with rational coefficients and positive slopes. Fix any such word
admitting infinitely many hits.

In the indeterminate $q$ write $S^2=q(q+4)$ and $\alpha=(q+S)/2$.
Starting with $x_N=\alpha$ reconstruct
$x_i=b_i(1+1/x_{i+1})$ down to $i=1$ in $\mathbb Q(q,S)$, which is a
quadratic extension since $q(q+4)$ has simple zeros. All divisions are
legitimate, for example by positivity on the large positive real branch.
Write $1+1/x_1=F(q)+G(q)S$ with rational functions $F,G$. For infinitely
many integer $q$ this equals $(j/(cm))S$ and $S$ is irrational (between
$q+1$ and $q+2$). Avoiding finitely many poles, $F(q)=0$ there, so
$F=0$ identically. Since $x_1$ grows linearly, $G\sim1/q$ at infinity.
Write $G=A_0/B_0$ with coprime integer polynomials over $\mathbb Q$,
chosen with equal positive leading coefficients. Then
$\deg B_0=1+\deg A_0$. A nonzero integer $D$ is an integer-polynomial
combination of $A_0,B_0$ by the Euclidean algorithm over $\mathbb Q$ and
clearing denominators.

For each hit, $\sqrt{k}=m A_0 S/B_0$, so
$B_0(q)^2\mid m^2 A_0(q)^2 q(q+4)$. Since $\gcd(A_0(q),B_0(q))\mid D$,
$$
 B_0(q)^2\mid D^2m^2 q(q+4).
$$
In particular $\deg B_0\le2$ as $1\le m\le b_1=O(q)$. If $\deg B_0=2$,
the positive integer $K=D^2m^2q(q+4)/B_0(q)^2$ is bounded.
Since $j/c=m A_0/B_0$ in lowest terms up to cancellation,
$B_0(q)\mid Dmc$ by the same gcd bound. Hence $c\gg q$ and
$u=q(q+4)/c^2$ is bounded. Fix any infinite subfamily of fixed $K,u$.
On this subfamily
$m=\sqrt K B_0(q)/(|D|c\sqrt u)$, and the rational number
$\sqrt K/(|D|\sqrt u)=j/A_0(q)$ is a fixed positive rational, say $v$.
Thus $mc=v B_0(q)$. If $v=v_1/v_2$ is reduced then $c\mid v_1 B_0(q)$.
Since $c^2u=q(q+4)$ and $c\gg q$, a quadratic polynomial
$B_0(q)=a q(q+4)+b q+d$ with integer coefficients gives
$c\mid v_1(bq+d)$. The quotient $v_1(bq+d)/c$ is a bounded integer.
Along an infinite subfamily it is constant, and its limit is
$v_1 b\sqrt u$ since $q/c\to\sqrt u$. As $u\ge2$ is squarefree, this
forces $b=0$, and then $d=0$ since $c\to\infty$. Thus $B_0=a q(q+4)$.
In that case $mc=v a c^2u$, or $m=v a c u$ and $j=v A_0(q)$. As
$A_0(q)=a(q+s)$ with rational $s$, we have
$$
 1+1/x_1=G S=(q+s)/S,\qquad
 \lambda(q)=q+2-q(q+4)/(q+s).
$$
This is the second, sparse alternative.

If $\deg B_0=1$, then $G=1/(q-r)$ with rational $r$. We have
$w/j=q+2-1/G=r+2$, so $r>1$ by NB2–NB5's $w>3j$. Write $r=e/f$ in
lowest terms with $f>0$. Since $k=m^2 f^2 q(q+4)/(fq-e)^2$ is integral,
and $\gcd(fq-e,q(q+4))$ divides the fixed nonzero integer
$e(e+4f)$, the denominator of $mf/(fq-e)$ in lowest terms is bounded
(its square divides $q(q+4)$ and the denominator divides $fq-e$).
This fraction is $j/c\in(0,1)$, giving finitely many rational choices
and hence finitely many affine $m=(j/c)(q-r)$. This finishes C7.

**Density consequence.** For any fixed $L>2$ and any function
$d_0(q)\to\infty$, the set of tail digits with $w\le Lj$ and reduced
denominator $c/\gcd(j,c)\ge d_0(q)$ has upper natural density zero.
Indeed C6 handles $N\ge N_0$ up to arbitrarily small density, and C7
for $N<N_0$ leaves only bounded $u$ as $q$ grows. For a fixed such
$u$, solutions of $(q+2)^2-uc^2=4$ are sparse: the numbers
$T=(q+2+c\sqrt u)/2>1$ are algebraic integers of norm one since
they solve $X^2-(q+2)X+1=0$. For distinct solutions $T_2>T_1$ the
ratio is again an algebraic integer of norm one (inverse equals
conjugate), with rational algebraic-integer trace strictly greater
than two, hence at least three. Thus $T_2/T_1>2$, yielding
$O(\log X)$ solutions with $q\le X$ since $T<q+2$. This uses only
squarefree $u\ge2$ so that the two embeddings are distinct.

## C8 (PROVED): elementary third-from-last cap, independent of the initial gap

For every late hit from an integer nonsquare with $N\ge5$ and $q\ge20$,
write $V=b_{N-3}$. Then
$$
 V+1<
 \begin{cases}
  2q/7 & q\text{ even},\ q\not\equiv2\bmod6,\\
  3q/10& q\text{ even},\ q\equiv2\bmod6,\\
  2q/5& q\text{ odd}.
 \end{cases}
$$
In particular the same strict bounds hold on **every** $x_i$ through
$i=N-3$, including $x_2$ even when $b_1$ is tiny. This is a shorter
parity-sensitive exclusion suitable for the H1 induction approach.

Proof. The gap $g=k-m^2$ cannot divide $2m^2$, since otherwise the
upstream `explicit_two` gives a constant tail at index two (the
positive gap satisfies $g\le2m$). Hence $m\ge2$. In fact $b_1\ge3$
and $b_2\ge4$. If $b_1\le3$, monotonicity leaves $m=2,3$. For $m=3$
the nongood gaps are $4,5$ and $x_1=3(\sqrt{k}+3)/g>4$ in both
cases (use $\sqrt{14}>11/3$ for $g=5$). For $m=2$ only $g=3$
remains, and $3<2(\sqrt7+2)/3<13/4$ by squaring; thus $b_1=3$
and $x_2>12$. This proves the digit bounds. Now $y_2>3/(3+1/2)>4/5$
since $y_1<1/2$, and $y_i>4/5$ for $i\ge3$ since $b_{i-1}\ge4$
and $y_{i-1}<1$.

If $V<q/4$, then $V+1<2q/7$ for $q\ge28$. For $20\le q<28$ and even
$q$, direct integer rounding gives $V+1\le\lceil q/4\rceil<2q/7$
(the four respective upper bounds are $5,6,6,7$). For odd $q\ge20$,
$q/4+1<2q/5$. Hence assume $V\ge q/4$.
Put $t=b_{N-1}$, $U=b_{N-2}$, $H=q+1-t\ge2$, $D=t-HU$.
C1 yields
$$
 Z_{N-1}=\frac{t}{H-\varepsilon},\qquad
 D+U\varepsilon=\frac{U(H-\varepsilon)y_{N-3}}{V},
 \qquad Z_{N-2}=\frac{t}{D+U\varepsilon}-1 .
$$
Indeed $Z_{N-1}-U=U y_{N-3}/V$; the last identity follows by C1.
Thus $H<t/U+\varepsilon\le4(q-1)/q+1/q<4$, and $U<q/H$ since
$t=q+1-H<q-q\varepsilon/H$. Consequently
$$
 D>\tfrac45(H-\varepsilon)-1/H > H-1\qquad (H=2,3;\ q\ge20),
$$
so $D\ge H$. When $H=2$ and $q$ even, $D$ is odd, hence $D\ge3$.
When $H=3$ and $q\not\equiv2\bmod3$, $D\ne3$, hence $D\ge4$.

Finally $V<Z_{N-2}$ and the denominator
$D+U\varepsilon=D+(t-D)\varepsilon/H$ increases with $D$. For
$(H,D_{\min})=(2,2),(2,3),(3,3)$ use $\varepsilon>1/(q+2)$ and
the respective lower bounds
$$
 \tfrac52-\tfrac{5}{2(q+2)},\quad
 \tfrac72-\tfrac3{q+2},\quad
 \tfrac{10}3-\tfrac7{3(q+2)}
$$
for this denominator. Dividing $t=q+1-H$ by each gives respectively
strictly less than $2q/5,2q/7,3q/10$ by cross multiplication. For
$H=3,D\ge4$ the quotient is below $q/4$. This proves C8.

## C9 (PROVED): a second remainder sieve, valid even for unbounded $w/j$

For any nonintegral candidate having a hit,
$$
 b_1=\left\lfloor\frac{cm}{w}\right\rfloor,\qquad
 h:=cm\bmod w>d\,j,
$$
where the following bounds apply (use the strongest applicable row).

|Condition|$R$|$L$|$d$|$k_0$|
|---|---:|---:|---:|---:|
|even $q$|10/3|169/50|137/50|5|
|even $q\not\equiv2\bmod6$|7/2|169/50|29/10|5|
|odd $q$|5/2|13/4|47/25|4|
|even $q\not\equiv2\bmod6$, $q\not\equiv88\bmod378$|7/2|4|299/100|6|

In particular H2 is excluded if $w\mid cm-e$ for **any** integer
$0\le e\le137j/50$, not just $e=0$. This test uses no upper bound
on the gap ratio.

Proof. Again apply the round 1 A-escape C4 check for $q<10000$. Write
$B=b_1$, $\lambda=w/j$ and initially put $v=(cm-wB)/j$, which need not
yet be known positive. C8 gives $x_2<q/R$, so
$x_1=B(1+1/x_2)>B(1+R/q)$. Using C2's expression for $x_1$ yields
$$
 v=q+2-\lambda(B+1),\qquad
 qv>B(R\lambda-2(q+R)\varepsilon).
$$
For each row $B<q/L-2$ by C3, or for the last row by the **depth-four
certificate** in C4 applied directly to $B\ge q/4-2$: its second
progression is $2\bmod6$ and its first is excluded here.
If $v\le d$, substitute $\lambda=(q+2-v)/(B+1)$,
$\varepsilon<1/q$ and multiply by $q(B+1)>0$ to obtain
$$
 P(B):=d q^2(B+1)+2(q+R)B(B+1)-RqB(q+2-d)>0.
$$
This polynomial is convex in $B$. For each row the endpoint values are
negative for $q\ge10000$: substitution gives the convenient common
upper bounds
$$
 P(k_0)\le-7q^2/100+105q+294,\qquad
 P(q/L-2)\le -q^3/2200+4q^2+14 .
$$
For example the four cubic coefficients in the second expression before
bounding are $-41/85683,-70/28561,-6/4225,-1/400$ in row order;
the quadratic coefficients are less than four and the linear ones
nonpositive. Thus $B\ge k_0$ is impossible under $v\le d$.

For $3\le B<k_0$ we have $m\le5$, $u\ge2$ and $k<36$. A nonsquare
$k=j^2u<36$ with $j>1$ must be one of $8,12,18,20,24,27,28,32$.
Here $8,12,18,20,24,27$ all have $g\mid2m^2$. For $28,32$ the formula
$x_1=5(\sqrt k+5)/(k-25)$ gives $B\ge6$. Hence $j=1$ and $v$ is an
integer. If $v\le d$ then $v\le2$ for even $q$ and $v\le1$ for odd $q$.
Repeating the bound $P(B)>0$ with these smaller values in place of $d$
gives a contradiction: the quadratic coefficient in $q$ is at most
$-2$ and the remaining terms are at most $60q+210$ for $3\le B\le5$.
This proves $v>d$ in all cases.

Finally $B+1>x_1>cm/w$ shows $cm-wB<w$; the positivity just proved
identifies this difference with the ordinary remainder. C9 follows.

## C10 (PROVED): short computer-free even-$q$ exclusion

In the **exact H2 hypotheses**, a hit requires $3w>10j$, and if
$q\not\equiv2\bmod6$ it requires $2w>7j$. This version uses neither
a finite scan nor a symbolic certificate. More precisely the following
sharpening of C8 holds for any $N\ge5$ and $q\ge12$:
$$
 V+1<
 \begin{cases}
 (2q-3)/7& q\ \text{even},\ q\not\equiv2\bmod6,\\
 (3q-4)/10& q\ \text{even},\ q\equiv2\bmod6,\\
 (2q-2)/5& q\ \text{odd}.
 \end{cases}
$$

Proof. C8's first paragraph proves $m\ge2$, $y_i>4/5$ for $i\ge2$
without using its $q$ cutoff. Also $y_1=m/(m+\sqrt{k})>2/5$ since
$\sqrt{k}<m+1$ and $m\ge2$. Use $H,D,t,U,V$ from C8. By C1,
$$
 Z_{N-1}-U=\frac{U y_{N-3}}{V}>\frac45,\qquad
 Z_{N-2}-V=\frac{V y_{N-4}}{b_{N-4}}>\frac25.
$$
If $H\ge4$, then
$$
 V+1\le U+1<\frac{q-3}{4-1/q}+\frac15
 <\frac q4-\frac3{10}<\frac{2q-3}{7}.
$$
For $H=2,3$ we still have $U<q/H$ and
$D>\frac45(H-\varepsilon)-1/H>H-1$ since
$\varepsilon<1/(q+1)\le1/13$. Thus C8's three denominator estimates
apply with the same parity restrictions. For $H=2$ and $q$ even,
$$
 V+1<\frac{t}{D+U\varepsilon}-\frac25
 <\frac{2(q-1)(q+2)}{7q+8}-\frac25<\frac{2q-3}7
$$
by cross multiplication (last numerator gap $3q+132$ over $35(7q+8)$).
For $H=3,D\ge4$ we have $V+1<(q-2)/4-2/5<(2q-3)/7$; for
$H=D=3$ we have $V+1<3q/10-2/5$, and $q\equiv2\bmod3$ is
necessary. The remaining odd case $H=2$ gives $V+1<2q/5-2/5$.
This proves the displayed sharpening.

Under H2, $q(q+4)\ge128$ and $q$ even force $q\ge10$;
$q=10$ would force $u=2$ and $c^2=70$, impossible. Hence $q\ge12$.
If $w\le Lj$ then $V+1>x_1>(q+2)/L-1$. Taking $L=10/3$ or $7/2$
in the two even cases contradicts the corresponding bound. For odd
$q$ the analogous elementary estimate alone gives only a $5/2$ cap;
the stronger odd result is C3.

## C11 (PROVED): a progression-or-zero-density dichotomy

Fix any $L>2$, considering either parity or both. Among nonintegral
candidates, if the set of $q$ admitting a hit with $w\le Lj$ has
**positive upper natural density**, then it contains every sufficiently
large member of an arithmetic progression. On that progression the
scale $j/c$ and $N$ are fixed, and the pre-tail digits are fixed affine
functions of $q$.

Proof. Apply C6 with $\eta$ smaller than the assumed upper density.
Then the part with bounded $N$ still has positive upper density.
The bounded-$u$ part of C7 has density zero by its final paragraph.
Thus some affine word in the first alternative of C7 is realized
infinitely often for fixed $r$ and fixed rational $s_0=j/c$.
In particular $m=s_0(q-r)$, $k=s_0^2q(q+4)$ and
$1+1/x_1=S/(q-r)$ identically in the backwards reconstruction.
Choose a common modulus divisible by 2, by every denominator in the
affine word, by the denominator of $s_0$ and by its square.
Some residue class contains infinitely many realizations. Throughout
that class the digits are integral, $k$ is integral,
$s_0 q\notin\mathbb Z$, and $q$ has the prescribed parity. The word
is positive nondecreasing with $b_{N-1}<q$ for all sufficiently large
members, because these are affine inequalities holding infinitely often.
Starting at $\alpha>q$, backward substitution gives
$b_i<x_i<b_i+1$ for each digit, by descending induction using
$x_{i+1}>b_{i+1}\ge b_i$. This includes the index-zero step
$m(1+1/x_1)=s_0 S=\sqrt k$. Thus the forward orbit has exactly this
word and the claimed least hit. If $q(q+4)=c^2u$ with $u$ squarefree,
then $s_0 c$ is integral since $(s_0 c)^2u=k$ is integral, so the
required $j=s_0c$ exists, with $0<j<c$. The ratio $w/j=r+2$ is
unchanged and $c\nmid jq$ on this class. This proves C11; it does
not assert existence of a progression.

## Remaining obstacle

Neither the even board hypothesis nor the odd analogue is fully closed.
C6 gives small density for long prefixes at **fixed** $L$, not
emptiness; its cutoff and required length both depend on $L$. C11 still
permits zero-density exceptions, and the affine alternative itself was
not eliminated. For a concise Lean target I would prioritize C10;
for an initial arithmetic sieve C9 applies even when $w/j$ is unbounded.
