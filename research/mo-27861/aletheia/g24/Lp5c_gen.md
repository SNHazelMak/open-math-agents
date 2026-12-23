# Lp5c — One-step equality and two-step escape

## Claim

Let $a(G)$ be the largest dimension of an elementary abelian $p$-subgroup,
not the generator number $d(G)$. Write $\mathcal E_p$ for the finite
$p$-groups $P$ of class at least three with no nontrivial abelian direct
factor such that $A=\operatorname{Aut}P$ is a $p$-group and $a(A)=a(P)$.
We impose **no** order cutoff in this definition; the small orders below
are training data, not possible periodic members.

**Two-step escape theorem.** No member of a nonconstant periodic
automorphism orbit of finite $p$-groups has an elementary abelian
normal subgroup with cyclic quotient. More precisely, if
$P\in\mathcal E_p$ has such a subgroup and $|P|\ge128$, then $p=2$
and $a(\operatorname{Aut} A)>a(P)$. This is an unbounded assertion;
the cyclic quotient is not assumed to split. A separate necessary
test used in the search is that all members of $\mathcal E_p$ satisfy
$$
       a(P)\ge p^{d(P)-1}-p+1,\qquad
       \log_p |P|\ge d(P)+p^{d(P)-1}-p.                     \tag{1}
$$
In the following search domain there are genuine one-step equality edges,
but every such edge escapes at the next step:

* At orders $128,256,512,729,2187$, the complete list in $\mathcal E_p$ is
  `SmallGroup(256,328)`, `SmallGroup(256,330)`, `SmallGroup(512,871)`,
  `SmallGroup(512,1714)`. In each case $a(\operatorname{Aut}^2P)=a(P)+5$.
  The two order-256 groups have **isomorphic automorphism groups**
  even though only the first has a normal maximum elementary subgroup.
  This part is computer-assisted, conditional on GAP and the SmallGroups catalogue.
* The **unique seed on this list with centre larger than two**, `512.871`,
  belongs to a two-parameter family of members of $\mathcal E_2$ of
  unbounded order and class. Let $k\ge5$, let $N$ be the least power
  of two at least $k$, and let $D$ be any power of two at least $2N$.
  Take $R=\mathbb F_2[t]/(t^k)$ with additive group $R^+$ and set
  $$
     P(k,D)=\langle R^+,x\mid x b x^{-1}=(1+t)b\ (b\in R^+),
                              \ x^D=t^{k-1}\rangle .
  $$
  Here $P(5,16)$ is the seed. For every such $P=P(k,D)$,
  $$
    |P|=D2^k,\quad |A|=D2^{2k-2},\quad
    Z(P)\cong Z(A)\cong C_{2D/N},\quad
    a(P)=a(A)=k,\qquad a(\operatorname{Aut} A)\ge k+2.
  $$
* As a split control, for every $N=2^m$, $m\ge3$, the regular wreath
  product $P=C_2\wr C_N$ satisfies
  $$
      a(P)=a(A)=N,\quad |A|=2^{2N-2}N/2,\quad
      a(\operatorname{Aut} A)\ge N+1.
  $$
  The family results and (1) do not rely on computation; the SmallGroups
  names and finite census do.

No periodic example is claimed. In particular it would be false to
replace two steps by one even for unbounded orders, class at least three,
no abelian direct factor, and a $2$-group successor.

## Proof

### 1. A dimension restriction on a constant-rank edge

In fact (1) needs only that $P$ is nonabelian, $S=Z(P)[p]$ lies in
$F=\Phi(P)$, and $a(\operatorname{Aut}P)\le a(P)$. The condition on
$S$ holds in $\mathcal E_p$, since a maximal subgroup missing a central
element of order $p$ splits it off. Use the Burnside basis theorem
$F=P^pP'$ and write $V=P/F$, $d=\dim V$, $r=\dim S$. Take any
elementary abelian $M$ of dimension $a=a(P)$. It contains $S$, since
$MS$ is elementary abelian. Let $U=MF/F$, $t=\dim U$.

The inner image $I_M$ of $M$ has dimension $a-r$. It commutes with all
the shifts $g\mapsto g f(gF)$, $f\in\operatorname{Hom}(V,S)$, an
elementary group of rank $dr$ since $S\le F$. Its intersection with
these shifts has dimension at most $(d-t)r$: it fixes $M$ pointwise.
Thus $a\ge dr$, $t\le1$, and $a\le 1+\log_p|F|$. These are the
central shifts of [Lpg3, (A)](../g22/Lpg3_gen.md).

Here is the cocycle argument, including the details needed at the prime
two. Put $K=Z(F)[p]$, a $V$-module by conjugation, $L=K^U$,
$W=V/U$, $\ell=\dim L$, $h=\dim H^1(W,L)$. Thus $L$ centralizes
$M$ and is contained in $M$ by maximality. Also $L^W=S$. By
$H^1(W,L)$ we mean the space of crossed homomorphisms
$f(xy)=f(x)+x f(y)$ modulo $f(x)=xu-u$. The dimension of the latter
subspace is $\ell-r$. Inflation along $P\to W$ gives automorphisms
$g\mapsto f(\bar g)g$ in multiplicative notation, fixing $FM$
pointwise. Indeed the cocycle identity is exactly multiplicativity, and
composition adds cocycles as $L\le F$. They form an elementary group
$D$ of dimension $\ell-r+h$. They centralize $I_M$ and all central
shifts, as the two types of displacements lie in $F$ and both types
fix $F$ pointwise. Add to $D$ a $tr$-dimensional complement of the
shifts vanishing on $U$ in the full shift group; restriction to $M$
is injective on this complement. Hence its addition does not change
the intersection with $I_M$.

The inverse image of $D\cap I_M$ in $M$ contains $L$ by the
coboundary construction. Its intersection with $F$ is exactly $L$:
its elements centralize $F$ and $M$. Write its dimension as
$\ell+\epsilon$ with $0\le\epsilon\le t$. Counting the product with
$I_M$ now gives
$$
       h+(t-1)r\le\epsilon .                              \tag{2}
$$
This calculation is [Lop2, §1, (2)](../g21/Lop2_gen.md) with the
explicit assumption $S\le F$ replacing the odd-prime hypothesis.

We recall the elementary module model from [Lop2, §2](../g21/Lop2_gen.md).
For any finite module $T$ over $R=\mathbb F_p[W]$ with $T^W$ of
dimension $r$, embed $T$ in $R^r$ by sending $u$ to the function
$w\mapsto\pi(wu)$, for a linear retraction $\pi:T\to T^W$;
functions with translation action are regular modules. This contains
the constants, and is injective because any nonzero submodule in the
kernel would have a nonzero fixed vector by orbit counting. Then
$(R^r/T)^W\cong H^1(W,T)$ by sending the coset of $v$ to the class
of $xv-v$. Indeed constants belong to $T$, and every cocycle into the
function module is a coboundary there (take $v(w)=f(w)(1)$ for the
action $(xv)(w)=v(wx)$).

If $t=0$, (2) gives $h\le r$. Embed $R^r/L$ in $R^h$ in the same
way and pad with zero rows to get a square $R$-matrix $D_0$ with kernel
$L$. Each entry lies in the augmentation ideal $J$, since $D_0$
kills the constants and group-ring multiplication acts on constants
by augmentation. The crucial additional observation is
$$
                             D_0^{rp}=0.
$$
Indeed $R$ is commutative, every element of $J$ has $p$th power zero
by Frobenius and the exponent of $W$, and all nonleading coefficients
of the characteristic polynomial of $D_0$ belong to $J$. Raise
Cayley–Hamilton to the $p$th power. The kernel of a linear map with
nilpotence index at most $rp$ has dimension at least the dimension of
the domain divided by $rp$ (use the successive kernels of powers).
Thus $a\ge\ell\ge p^{d-1}$.

If $t=1$, put $q=|W|=p^{d-1}$. If $h=0$, the module embedding gives
$\ell=rq$. Otherwise (2) forces $h=\epsilon=1$. For $r\ge2$ the
embedding $R^r/L\hookrightarrow R$ already gives $\ell\ge(r-1)q$.
In these cases $a\ge\ell+1$. It remains to handle $r=h=\epsilon=t=1$.

Take $x$ outside $F$ in the inverse image defining $\epsilon$. Since
$x$ centralizes $F$, we have $K=L$ and $X=\langle x,K\rangle$
elementary of dimension $\ell+1$ in $M$. It is normal: $x^g$ also
centralizes $F$, belongs to $xF$, and therefore commutes with $x$;
$x^{-1}x^g$ belongs to $Z(F)[p]$. Thus $X$ is a $W$-module,
$X^W=S$. Repeat the cocycle construction using $X$ instead of $L$,
without adding central shifts. Its displacements are in $FM$, which
it fixes pointwise, so the same composition argument works. The
intersection with $I_M$ has inverse image contained in
$C_M(F)=X$ (intersect with $F$ and use $t=1$). Consequently
$$
 a\ge(a-r)+(\dim X-r+\dim H^1(W,X))-(\dim X-r),
 \qquad \dim H^1(W,X)\le1 .
$$
Embed $X$ and its submodule $K$ simultaneously in $R$ as above.
Put $T=R/K$. Then $T^W=X/K$ has dimension one, and
$(T/T^W)^W$ has dimension at most one, by the two cohomology
computations. This implies $\dim T\le p$: on the dual module $B=T^*$
we have $\dim B/JB=1$ and $\dim JB/J^2B\le1$ by duality
($(T^W)^\perp=JB$). As $J$ is nilpotent, a lift $b$ of a generator
of $B/JB$ generates $B$ over $R$ by iterating $B=Rb+JB$.
Hence $JB=Ru b+J^2B$ for some $u\in J$, possibly zero.
Iteration gives $JB=uB$, $J^iB=u^iB$, and $u^p=0$. Each successive
factor is a quotient of $B/JB$, proving the bound. We get
$a\ge\ell+1=q-\dim T+1\ge q-p+1$. Finally $a\le1+\log_p|F|$
gives (1).

For example (1) already excludes $d\ge4$ at order $512$, $d\ge3$
at order $2187$, and $d\ge5$ at orders $4096$ and $8192$.

**Test for cyclic pullbacks.** If $e=\dim S/(S\cap P')>0$, then in
fact all maxima are in $F$, and
$$
       \log_p|P|\ \ge\ d+a(P)\ \ge\ d+e\big(1+(d-1)p^d\big). \tag{3}
$$
Indeed $t=1$ would force $I_M$ to contain the whole space of central
shifts vanishing on $U$: the intersection has dimension at least
$(d-1)r$ by counting, and these shifts have exactly that dimension.
As $d\ge2$ their displacements cover $S$, whereas inner displacements
belong to $P'$. Thus $t=0$, $K\le M\le F$, and
$\dim H^1(V,K)\le r$ by (2). Choose $S_0$ complementary to $S\cap P'$
in $S$. A linear complement $K_1$ of $S_0$ in $K$ containing $K\cap P'$
is $V$-stable since $[K,P]\le K\cap P'$. The trivial summand $S_0$
contributes $de$ dimensions to cohomology, leaving
$h_1=\dim H^1(V,K_1)\le r-de$ by additivity of cocycles and
coboundaries. The preceding module construction embeds
$K_1\subset R^{r-e}$ with quotient embedding in $R^{h_1}$ for
$R=\mathbb F_p[V]$. Hence $\dim K_1\ge (r-e-h_1)p^d\ge (d-1)e p^d$,
which proves (3).

### 2. Cyclic-centre lifts of the equality seed

Write $z=1+t$, $s=t^{k-1}$, $J=tR$. The action by multiplication by
$z$ has order $N$ because $z^{2^i}=1+t^{2^i}$. The presentation is
realized by taking $R^+\rtimes C_{2D}$ and identifying the top
involution with $s$ (quotient by the order-two diagonal). This proves
the order by comparison with the normal forms $b x^i$, $0\le i<D$.
The centre is $\langle x^N\rangle$: the vector part must be fixed,
so belongs to $\langle s\rangle=\langle x^D\rangle$, and the power
of $x$ must act trivially. Thus the nonabelian group has no direct
decomposition, since a product of two nontrivial 2-groups cannot have
cyclic centre. The lower central series from the derived group onward
is $J,J^2,\ldots,0$, giving class $k$. Every involution belongs to
$R^+$, since an involution outside would have the form $b x^{D/2}$,
whose square is $s\ne0$ as $N\mid D/2$. Hence the base is
characteristic and $a(P)=k$.

Put $\Lambda=(\mathbb Z/D)^\times$. For $\lambda\in\Lambda$ let
$\sigma_\lambda$ substitute $z^\lambda$ for $z$, and put
$f_\lambda=(z^\lambda-1)/t$ with division in polynomials before
truncation, using an odd positive representative. These substitutions
are ring automorphisms, since the coefficient of $t$ in
$\sigma_\lambda(t)$ is one. We have
$f_{\lambda\mu}=f_\lambda\sigma_\lambda(f_\mu)$, and $f_\lambda$ is
a well-defined unit since $z^D-1=t^D$ and $D>k$.

The full automorphism group consists of maps
$$
             b\mapsto u\sigma_\lambda(b),\qquad
             x\mapsto v x^\lambda
             \quad(u\in R^\times,\ v\in R,\ \lambda\in\Lambda).
$$
Indeed an intertwiner on the cyclic module is determined by its value
$u$ on $1$, which must be a unit for invertibility. Conversely the
displayed maps fix $s$, and $(v x^\lambda)^D=s$ since the vector
sum has $D/N$ identical blocks, an even number. They respect all
relations and generate the base and quotient. Hence $|A|=D2^{2k-2}$.
The shifts $\tau_w:x\mapsto wx$ fixing the base form a normal elementary
subgroup $T\cong R^+$ of rank $k$. In coordinates $c=u/f_\lambda$,
$$
     A/T\cong R^\times\rtimes\Lambda,\qquad (c,\lambda)w=c\sigma_\lambda(w).
$$
Indeed $\tau_w(x^\lambda)=f_\lambda w\cdot x^\lambda$ in mixed
additive/multiplicative notation, giving this action on $T$;
the identity for $f_{\lambda\mu}$ gives the quotient multiplication.
The extension need **not** split.

The kernel of the action of $A/T$ on $T$ consists of $(1,\lambda)$
with $\lambda\equiv1\bmod N$, by applying the action to $1,z$. Its
lifts with $v=0$ and exponent taken modulo $2D$ form a central cyclic
subgroup $C$: explicitly they are
$b\mapsto f_\lambda b$, $x\mapsto x^\lambda$. Here $f_\lambda$
is either $1$ or $1+s$, since $z^N-1=t^N$ and $k\le N$. It is
fixed under every substitution. These lifts commute with $T$ by the
action, and with all zero-shift maps by direct composition. They
give an injective homomorphism on the units $1\bmod N$ modulo $2D$,
since $x$ has order $2D$. The latter group is cyclic of order $2D/N$:
successive squaring raises $v_2((1+N)^{2^i}-1)$ by exactly one,
starting at $\log_2 N$. Also $C\cap T=\langle\tau_s\rangle$ (use
$\lambda=1+D$), and this is all of $T\cap Z(A)$ since the unit
$1+t$ fixes just the line $\langle s\rangle$. Any central element
projects into the action kernel and differs from a member of $C$
by a central shift. Thus $Z(A)=C$.

Let an elementary subgroup of $A$ project to $H\le R^\times\rtimes
\Lambda$. No nonidentity member of $H$ can be in the action kernel:
any lift would be a product of a member of $C$ outside $T$ and a
shift, whose square is nonidentity since $C$ is cyclic with its
involution in $T$. Hence $H$ acts faithfully on $T$. Every
$\lambda$ with $\lambda^2=1\bmod D$ is $\pm1\bmod D/2$ by factoring
$\lambda^2-1$. As $N\mid D/2$, the faithful image of $H$ lies in
$R^\times\rtimes\langle\sigma_{-1}\rangle$.

Let $B$ be the unit subgroup of this image (its intersection with
$R^\times$). If $B\ne1$, let $j$ be the least valuation of $u-1$
for $1\ne u\in B$; otherwise set $j=k$. We have
$j\ge\lceil k/2\rceil\ge3$ since $u^2=1$, $\dim B\le k-j$, and
$T^B=J^{k-j}$ of dimension $j$. If the image contains a semilinear
element $c\sigma_{-1}$ then this element cannot fix all of $J^{k-j}$.
Fixing $t^{k-j}$ and $t^{k-j+1}$ would require
$\sigma_{-1}(t)/t=1\bmod t^{j-1}$ by division of the two unit
congruences, impossible since $\sigma_{-1}(t)/t=(1+t)^{-1}$.
Thus the extra rank one in the projection costs at least one fixed
dimension. The elementary subgroup has rank at most
$\dim H+\dim T^H\le k$, proving $a(A)=k$.

Finally, $A$ has at least four independent binary characters:
two by reducing $\lambda$ modulo eight, the linear coefficient of
$c$, and the constant term of $v$. The last is additive on composition,
since a unit preserves the constant coefficient, the exponent is odd,
and reducing the exponent modulo $D$ adds at most $s$ to the vector.
The central line $\langle\tau_s\rangle$ lies in $[A,A]$ since the
unit $1+t$ gives $[T,1+t]=tT$. The four characters therefore supply
four independent commuting shifts into this line, commuting also
with the inner group. Conjugations by $T$ give rank $k-1$ and intersect
these shifts in dimension at most one: their representatives $w$
must satisfy $tw\in\langle s\rangle$, a two-dimensional space of
possibilities before quotienting by $\langle s\rangle$. Thus
$a(\operatorname{Aut}A)\ge k-1+4-1=k+2$, as claimed.

### 3. Split wreath-product control

Put $R=\mathbb F_2[t]/(t^N)$, $z=1+t$ and $J=tR$. The base of the
regular wreath product is the additive group of $R$ (basis
$1,z,\ldots,z^{N-1}$); a generator $x$ of the top $C_N$ acts by
multiplication by $z$. Its action is faithful. Any elementary subgroup
not in the base projects onto the unique order-two subgroup of $C_N$
and meets the base in the fixed space of $z^{N/2}$, of dimension
$N/2$, or a subspace thereof. Hence $a(P)=N$ and the base is
characteristic. The centre is $J^{N-1}$, the derived group is $J$,
and the lower central series then runs through the successive ideal
powers. In particular the class is $N$, and the centre of order two
precludes any nontrivial direct decomposition.

Write $D=(\mathbb Z/N)^\times$ and $\sigma_\lambda(z)=z^\lambda$.
An automorphism on the base intertwining $z$ with $z^\lambda$ is
$u\sigma_\lambda$ for a unique unit $u$, by evaluating on $1$. The
image of $x$ is $v x^\lambda$ with $v\in J$: its $N$th power is
$(1+z+\cdots+z^{N-1})v=t^{N-1}v$. Conversely these prescriptions
respect the defining relations and generate. The kernel consisting
of shifts of $x$ by $J$ is precisely conjugation by the base, since
the displacements are $tR$. Thus
$$
 A\cong T\rtimes (R^\times\rtimes D),\qquad
 T=R^+/J^{N-1},
$$
with action $u\sigma_\lambda$ on $T$ by naturality of conjugation.
This gives the claimed order, a power of two. The subgroup $T$ times
the central unit $1+t^{N-1}$ gives rank $N$.

For the upper bound, project any elementary subgroup of $A$ to
$H\le R^\times\rtimes D$. Let $B=H\cap R^\times$ have rank $b$,
and let the image in $D$ have rank $s\le2$. Indeed the only
nonidentity solutions of $\lambda^2=1$ modulo $N$ are $-1$,
$1+N/2$, $-1+N/2$, by factoring $(\lambda-1)(\lambda+1)$ and
noting that one factor has 2-adic valuation one. The rank to bound
is at most $b+s+\dim T^H$. If $B=1$, this suffices for $s\le1$;
for $s=2$ a lift $u\sigma_{-1}$ cannot act trivially on $T$,
by applying it to $1$ and $t$.

Otherwise let $j$ be the minimum valuation of $u-1$ for $1\ne u\in B$.
Then $N/2\le j\le N-1$ since $u^2=1$. Thus $b\le N-j$ and
$T^B=J^{N-1-j}/J^{N-1}$ has dimension $j$. For $s=0$ this suffices.
For $s\ge1$, a lift $u\sigma_\lambda\in H$ of a nontrivial element
cannot fix this entire space. In fact with $k=N-1-j$ and
$f=((1+t)^\lambda-1)/t$ (take the positive integer representative
before division), fixing $t^k,t^{k+1}$ forces
$uf^k=1\bmod t^j$ and $uf^{k+1}=1\bmod t^{j-1}$, so
$f=1\bmod t^{j-1}$. The first nonconstant term of $f$ is in degree
$2^{v_2(\lambda-1)}-1$, by the binomial expansion in characteristic
two. Thus necessarily $\lambda=1+N/2$ and $j=N/2$. Here $k=N/2-1$
is odd and $u=f^{-k}v$ with $v\in 1+J^{N/2}$. The substitution
$\sigma_\lambda$ fixes $J^{N/2}$ pointwise: its change to $t$ starts
in degree $N/2$, and $t^{N/2}$ itself is fixed by Frobenius. Hence
$v\sigma_\lambda(v)=1$. But
$$
 f\sigma_\lambda(f)=\frac{(1+t)^{\lambda^2}-1}{t}
                     =1+t^{N-1}\pmod{t^N},
$$
because $\lambda^2\equiv1+N\bmod 2N$. The identity is computed in
polynomials before truncation. Thus $u\sigma_\lambda(u)\ne1$,
contradicting the order of the lift in $H$. This proves the required
loss of one dimension when $s=1$.

When $s=2$, use a lift $u\sigma_{-1}$. On monomials $t^i$ for
$k\le i\le N-3$, its difference from the identity has coefficient
$u_1+i\bmod 2$ in degree $i+1$, and all earlier coefficients zero;
$u_1$ is the linear coefficient of $u$. Thus at least
$\lfloor(j-1)/2\rfloor$ independent directions are lost by their
distinct leading terms. This suffices if $j\ge5$. For $j=4$ we
have $N=8$ and also $b<N-j$: otherwise $B=1+J^4$ would contain
$1+t^5$, which is not fixed by $\sigma_{-1}$ (the degree-six term
changes), contradicting commutativity in $H$. This completes the
upper bound $a(A)\le N$.

For escape, conjugations by $T$ give rank $N-2$ in
$\operatorname{Aut}A$, since $T\cap Z(A)=J^{N-2}/J^{N-1}$ is a
line, as seen from the unit $1+t$. This line lies in $[A,A]$ since
$[T,1+t]=tT$. There are at least four independent binary characters
of $A$: the constant coefficient on $T$, the linear coefficient on
the unit group, and two from $D$ by reduction modulo eight. Each is
a character because the corresponding coefficient is invariant under
the other factors. Shifts along them into the central line commute
with the inner group and give rank four. Their intersection with the
conjugations by $T$ has dimension at most one: a representative
$w\in T$ must satisfy $tw\in J^{N-2}/J^{N-1}$, giving at most two
dimensions before quotienting by the central line. Consequently
$a(\operatorname{Aut}A)\ge N-2+4-1=N+1$.

### 4. Why all elementary-abelian-by-cyclic candidates escape

Suppose $P\in\mathcal E_p$ has an elementary abelian normal subgroup
$M$ with cyclic quotient, and take $M$ as large as possible with
these properties. Write $P=M\langle x\rangle$ with $xM$ of order
$D$. The action on $M$ is unipotent, since a $p$-power of its matrix
is the identity. Decompose it into Jordan blocks
$\mathbb F_p[t]/(t^k)$ with $x$ acting by $z=1+t$.

For odd $p$ the map on each block
$b(z)\mapsto(-1)^k b(z^{-1})$ intertwines the action with its
inverse and negates its fixed line (the top monomial acquires sign
$(-1)^{k-1}$ under substitution). Together with $x\mapsto x^{-1}$
it therefore respects $x^D\in M^x$ and conjugation, and gives an
involution since it squares to the identity and inverts the nontrivial
odd quotient. These relations suffice by the normal forms $b x^i$.
This is the argument of [Lop2, §3](../g21/Lop2_gen.md). It excludes
odd $p$ since $A$ is a $p$-group.

Now $p=2$. In fact $M$ is a maximum elementary subgroup. Every
elementary subgroup not contained in $M$ projects onto the unique
involution subgroup of the quotient. Its intersection with $M$
is fixed by $x^{D/2}$. If that element acts trivially, the existence
of an involution $b x^{D/2}$ implies $x^D=1$, and adjoining $x^{D/2}$
to $M$ contradicts our choice. Otherwise the fixed space has positive
codimension, proving maximal rank of $M$. Moreover there is at most
**one** other elementary subgroup of this rank: equality requires
codimension one, the intersection is then the entire fixed space,
and the solutions of $(b x^{D/2})^2=1$ form one coset of that space
in the $b$-coordinate.

Let $l$ count the blocks and $l_+$ those of length at least two.
Since $S\le M$, $r=l$. Every element of $I_M$ fixes $M$ and is
determined by its displacement on $x$, which belongs to $tM$.
For a central shift the displacement is in $S$, and
$\dim(S\cap tM)=l_+$. The count at the start of §1 gives
$$
              (d-1)r\le\dim(I_M\cap\operatorname{Hom}(V,S))
                       \le l_+\le r.
$$
Thus $d=2$ and every block has length at least two. In particular
$x^D\in S\le tM$. Modulo $tM=[P,P]$, the cyclic factor therefore
has order exactly $D$ and intersects $M/tM$ trivially, so
$d=1+l$. This forces a **single block** of length $k=a(P)$.
The class is $k$, hence $k\ge3$, and $D\ge N$ for the least power
of two $N\ge k$. The assumption $|P|\ge128$ gives $D\ge8$, since
$D\le4$ would force $k\le4$ and $|P|\le64$.

If $D>N$ then $x^{D/2}$ centralizes $M$ so $x^D\ne1$ by the maximal
choice of $M$. We are in §2 with $x^D=t^{k-1}$; its proof works also
for $k=3,4$ **for the escape inequality**, which uses only the shifts,
the unit action, and the four characters ($D\ge8$), not the bound on
$j$ used for equality. If $D=N=k$, we may replace $x$ by $b x$ to
make $x^D=1$, because the norm on $M$ is multiplication by $t^{k-1}$
and therefore hits the fixed line. Now §3 applies.

Finally suppose $D=N>k$. The stabilizer $H\le A$ of $M$ has index
at most two by the uniqueness-of-the-other-maximum argument. For
either choice of $x^D$ (zero or $t^{k-1}$ in $M$), $H$ has precisely
the maps of §2: the norm of $x$ on $M$ is zero because $t^{D-1}=0$,
and $D>k$ makes $f_\lambda$ well-defined. Thus $H$ contains the
rank-$k$ translation group $T$ with the indicated unit action and
has $d(H)\ge4$ by the same four characters. Therefore $d(A)\ge3$:
for index two a $d(A)$-element generating set yields at most
$2d(A)-1$ generators of $H$ by Schreier rewriting (use the identity
and one generator outside $H$ as transversal).

The group $A$ is nonabelian by the nontrivial unit action on $T$.
Its derived group therefore contains a central involution $w$ of
$A$ by the class equation for conjugation. Shifts of $A$ into
$\langle w\rangle$ supply rank $d(A)$ in $\operatorname{Aut} A$.
Adjoin conjugations by $T$; normality of $T$ in $A$ is **not**
required. A representative $b\in T$ of a conjugation belonging to
the shifts must have commutator with the unit $1+t$ central in $A$.
This forces $t^2b=0$, since the commutator is $tb$ up to multiplication
by a unit, and must itself be fixed by $1+t$. The inverse image of
the intersection in $T$ has dimension at most two. Hence
$$
                   a(\operatorname{Aut}A)\ge k+d(A)-2>k .
$$
This proves the local theorem. On a nonconstant periodic orbit each
member belongs to $\mathcal E_p$ by [L2p4, §§3–5](../g23/L2p4_gen.md)
and has order at least $128$ by [P3, claim](../g14/P3_gen.md).
The strict inequality contradicts rank constancy.

### 5. Proof of the finite search reduction

Here and below ranks are elementary ranks unless marked $d$. We use
GAP `RankPGroup` only for generator numbers (and hence for elementary
ranks of abelian groups). To avoid computing millions of automorphism
groups we use the following necessary tests, **not** assumed sufficient.

For $Q=P/Z(P)$ let $b=\dim Z(Q)[p]$. Central shifts of rank $dr$
commute with $Q=\operatorname{Inn}P$, and their intersection with $Q$
lies in $Z(Q)[p]$. Adjoining a maximum elementary subgroup of $Q$ to
the shifts and using §1 therefore gives the tests
$$
   (d-1)r\le b,\qquad
   dr+a(Q)-b\le a(P)\le a(F)+1\le\log_p|P|-d+1 .
$$
The first follows from $a(Q)\ge a(P)-r$ via $I_M$.
The GAP routine `Inspect5` in [Lp5c_check.g](Lp5c_check.g) implements
these tests. The abelian-factor condition is only **weakened** to
$S\le F$ at this stage. All final survivors have cyclic centre, so none
has a direct factor, abelian or otherwise.

At order $512$ use the SmallGroups rank ranges from `small7/smlgp7.g`,
`SMALL_GROUPS_512_TYPES`. Ranks $1,2,3$ occupy respectively IDs
$1$, $2\ldots2044$, $2045\ldots60903$; all higher ranks are excluded
by (1). For additional testing, the native filter also processes rank
four through ID $420514$ except $60904\ldots67612$ (exponent-two
class two, hence ordinary class at most two). Its input therefore has
$413804$ presentations. No structural properties other than the rank
ranges are needed to skip the remaining IDs.

The native order-512 tests are as follows. Temporarily assume $S\le F$;
the program uses $Z(P)[2]\cap F$ for $S$, so this assumption cannot
omit a member of $\mathcal E_2$. Write $K=Z(F)[2]$, $k_0=\dim K$,
$c=\dim Z^1(V,K)$, $u(B)=\lfloor\log_2|\{g\in B:g^2=1\}|\rfloor$.
Set $B_0=\{x\in K:[x,P]\le S\}$, $\delta=dr-\dim B_0$.

1. Section 1 gives $dr\le 1+u(F)$. Also $c\le a(P)$ by the
   automorphisms inflated from $V$ (with displacements in $K$).
2. The preimage in $M$ of the intersection of $I_M$ with the central
   shifts has dimension at least $dr$: the product has dimension at
   most $a(P)$, and the map $M\to I_M$ has kernel $S$. These elements
   centralize $F$ and have commutators in $S$. Since $t\le1$ their
   intersection with $F$ has dimension at least $dr-1$ and lies in
   $B_0$. Thus $\delta\le1$.
3. If $\delta>0$, some such $x\in M$ lies outside $F$. Then
   $c\le k_0+1$: each cocycle $V\to K$ takes $xF$ into $S$, since
   $x$ acts trivially and the cocycle identity at the two orders of
   $xF$ and any $v\in V$ forces invariance. So the associated
   automorphisms centralize $I_M$ (on $M$ they shift only by $S$).
   The preimage in $M$ of their intersection with $I_M$ centralizes
   $F$, hence has dimension at most $k_0+1$. Counting the product
   as in item 2 gives the assertion.
4. If $M\le F$ then $c\le u(F)$. Otherwise each $x\in M\setminus F$
   is an involution with $1+u(C_F(x))\ge c$; when $\delta>0$ one
   must exist that also centralizes $F$ and has $[x,P]\le S$.
   In either case any central involution outside $F$ excludes $P$.

The linear equations computing $c$ are precisely the square and
commutation relations on the basis $v_i$ of $V$: with
$T_i=v_i-1$ acting on $K$, the values $y_i$ must satisfy
$T_i y_i=0$ and $T_i y_j=T_j y_i$. These suffice since they say the
elements $(y_i,v_i)$ in $K\rtimes V$ define a homomorphic section.

**Exact rank engines.** In GAP `Rank5` takes the maximum of the
central elementary rank and the ranks of proper centralizers of
noncentral elements of order $p$, up to conjugacy. This is exact:
an elementary subgroup not in the centre belongs to one of those
centralizers. Skipping centralizers contained in ones already explored
is safe, and a nonabelian group has elementary subgroups of index at
least $p$. A stopped recursion only reports a witnessed lower bound.
`Greedy5` can only reject by an actual `IsElementaryAbelian` witness
of strictly larger rank, and **all** failures to find one go to the
exact recursion. All successors used are pc images of the genuine
`AutomorphismGroup`, never the input group stored by AutPGrp.

For the eight finite successor ranks we additionally use the exact
commuting graph on involutions modulo $S=Z(G)[2]$. Take one vertex
per nonidentity coset represented by an involution, and join commuting
representatives. The maximum clique size is $2^{a(G)-\dim S}-1$:
an elementary subgroup containing $S$ gives such a clique, and a
clique with $S$ generates an elementary group. In
[Lp5c_clique.cs](Lp5c_clique.cs) `Clique` tests successive targets
$1,3,7,\ldots$ by branching on the last vertex in a greedy coloring
order. Earlier vertices of each color are pairwise nonadjacent, hence
the prefix ending in color $i$ has clique number at most $i$; this
justifies every pruning step. The `TABLE` inputs are the squares and
commutators in a binary pcgs, each element encoded by its exponents
with generator 1 in the low bit. Right multiplication by $g_i$ is
tabulated in decreasing $i$ using
$g_i^e w g_i=g_i^{e+1}w^{g_i}$ on suffix words $w$ and
$g_j^{g_i}=g_j[g_j,g_i]$ for $j>i$. Thus all products in a suffix
use tables already available. This works for an arbitrary binary
pcgs; the SmallGroups standard presentations in the native filter
have the additional property that the commutator there is a word
entirely after $g_j$.

## Computational checks

The files below are in this folder. Run with PowerShell 7 from here.
`.\Lp5c_filter.ps1` uses `Add-Type` with [Lp5c_filter.cs](Lp5c_filter.cs)
to read the packed standard presentations installed with GAP 4.16.1,
implementing the trit and bit layout of `small7/smlgp7.g`,
`SMALL_GROUP_FUNCS[18]`. It reads the same 120 relation bits per
presentation as GAP. The first $d$ generators span $P/F$: the code
checks that every relation right side lies in the trailing $9-d$
generators, so those trailing words give precisely $F$ by the rank.
The native [log](Lp5c_filter.out) counts survivors and then rejections
(shift rank, deficit, cocycle bound, central split, outside-involution
test, in order). Final vector
`1700 399423 2533 6625 160 3363`; all 1,700 survivors already occur
through ID 60903. [Lp5c_ids.g](Lp5c_ids.g) is the resulting list.

Run `.\Lp5c_run.ps1 1` etc. for the numbered GAP checks. The runner
records a Cygwin PID and uses `timeout -s KILL 900`, `-q -b -o 8g`,
null stdin, `../screenlib.g` and `ScreenSelfTest()`. Native-rank
verification: `.\Lp5c_clique.ps1 8` (also 9, 10, 12 and 13). The tables
below come from actual runs; no timeouts are counted as rejections.

| Source | GAP input | Called Aut after filters | Not a $p$-group | Strict rank | Equal rank | Log |
|---|---:|---:|---:|---:|---:|---|
| 128 | 2328 | 41 | 5 | 36 | 0 | [1](Lp5c_check1.out) |
| 256 | 56092 | 212 | 4 | 206 | 2 | [2](Lp5c_check2.out) |
| 512, $d=2$ | 759 | 291 | 1 | 288 | 2 | [3](Lp5c_check3.out) |
| 512, $d=3$ | 941 | 259 | 0 | 259 | 0 | [4](Lp5c_check4.out) |
| 729 | 504 | 34 | 29 | 5 | 0 | [1](Lp5c_check1.out) |
| 2187 | 9310 | 163 | 127 | 36 | 0 | [1](Lp5c_check1.out) |

[Check 6](Lp5c_check6.g) / [log](Lp5c_check6.out) recomputes all
120 presentation bits and the native filter decision in ordinary GAP
on the [166-ID sample](Lp5c_sample.g), including all six outcomes;
no disagreement. This is a cross-check, not the coverage argument.

The complete equality chains follow. Each entry is
$(|G|,a(G),\operatorname{class}(G),|Z(G)|,d(G))$.
The `EQ` rows in logs 2 and 3, [check 5](Lp5c_check5.out),
[check 8](Lp5c_check8.out) and the [clique log](Lp5c_check8.clique)
give the following data. Both successors are 2-groups in all four rows.

| ID | $P$ | $A$ | $\operatorname{Aut} A$ |
|---|---|---|---|
| 256.328 | (256,5,5,2,2) | (4096,5,5,2,5) | (131072,10,4,16,9) |
| 256.330 | (256,5,5,2,2) | (4096,5,5,2,5) | (131072,10,4,16,9) |
| 512.871 | (512,5,5,4,2) | (4096,5,5,4,5) | (131072,10,5,16,10) |
| 512.1714 | (512,6,6,2,2) | (8192,6,6,2,6) | (262144,11,5,16,10) |

Thus there are no two-step returns of even the invariants. Independently
of those second ranks, (1) applied to the first successors already
forces strict growth there: their cyclic centres exclude abelian factors,
and $d\ge5$ contradicts (1) if the next rank does not increase.

**Structural cross-checks.** [Check 14](Lp5c_check14.out) computes
cohomology from the basis relations (for general $p$ the norm equation
is $T_i^{p-1}y_i=0$). Across orders $8,16,32,64,27,81,243$, among
316 nonabelian groups with $S\le F$ it finds 24 with
$\dim H^1(V,K)\le r$, of which 20 attain $\dim K=p^{d-1}$. It also
checks the module $X$ in §1 when $r=1$ for each coset represented by
an order-$p$ element outside $F$ centralizing $F$; in three examples at
order 64 both cohomology tests hold and $\dim K=p^{d-1}-p$.
These are tests of module estimates, not assertions of rank equality.

[Check 15](Lp5c_check15.out) enumerates elementary normal subgroups
with cyclic quotient in the four seeds: their orders, in table order,
are $[32,32],[],[32],[64]$. It also checks both choices of $x^N$
at $D=N$ for $k=3,4,5,6,7,9,10$. The stabilizer in §4 really can
have index two: this occurs precisely at $k=3,5,9$ with nonzero
$x^N$ among these tests. For $k=5,6,7$ the split choice gives strict
rank growth and the nonzero choice gives one-step equality.

[Check 17](Lp5c_check17.out) enumerates the conjugacy classes of
maximum elementary subgroups. For `256.328` the two maxima are
normal; for `256.330` the two maxima are conjugate, their common
normal closure has order 64, derived group of order two and quotient
in the source cyclic of order four. Each order-512 seed has just
one maximum. The `MAX` rows give, for each class, the class size,
normal-closure order, its derived order, the SmallGroups ID of the
quotient by that closure, and the order of the image of the maximum
modulo the Frattini subgroup. The last test constructs the two
order-256 seeds' actual successors, obtains an `IsomorphismGroups`
map and checks `IsBijective`; the images are in the log. Thus the
two rows in the table agree from step one *up to isomorphism*, not
just in their five displayed invariants.

**Lifting experiments.**

* [Check 7](Lp5c_check7.out) takes central products of `256.328` and
  `256.330` with $C_{32}$ or $C_{64}$ over the common involution. All
  four have rank 5 and 2-group Aut of order $64|P|$. In fact their
  successor rank is at least 7: the seed automorphisms act fixing the
  cyclic factor since they fix the unique central involution. They
  commute with the cyclic factor automorphisms, which also descend
  and have rank two (inversion and the unit $1+2^{j-1}$ on $C_{2^j}$).
  These actions intersect trivially by restriction to the two embedded
  factors. The log's greedy test separately witnesses rank at least 6.
* [Check 9](Lp5c_check9.out) checks the split family at $N=8,16$.
  The first orders are $2^{16},2^{33}$; the [graph](Lp5c_check9.clique)
  independently gives rank 8 in the first case. Its second successor
  has order $2^{25}$ and a witnessed rank of at least 9.
* [Check 12](Lp5c_check12.out) verifies `IsomorphismGroups` with a
  bijective map from $P(5,16)$ to `512.871`. In these pc presentations
  GAP uses $b^x=x^{-1}bx$; replacing $x$ by its inverse gives the §2
  convention and preserves $x^D=s$. The [graph checks](Lp5c_check12.clique)
  verify rank equality independently at $k=5$, $D=16,32,64,128,256$,
  and at $k=6,7$, $D=16$. The order and centre checks also include
  $(k,D)=(9,32)$. The actual $(5,128)$ chain has orders
  $4096\to32768\to1048576$ and centre orders $32\to32\to128$;
  $(5,256)$ gives $8192\to65536\to2097152$ with centres
  $64\to64\to256$. Both second successors have **exact rank 10**,
  class 5 and $d=10$ by [check 13](Lp5c_check13.out) and its
  [graph computation](Lp5c_check13.clique), which also checks the
  first successor rank 9 at $(9,32)$.
* [Check 10](Lp5c_check10.out) / [graph](Lp5c_check10.clique):
  $P(8,16)$ gives $(4096,8,8,4,2)\to(262144,8,8,4,6)$,
  then a 2-group of order $2^{26}$, rank at least 10, class 7,
  elementary centre of order 64 and $d=15$.
  [Check 11](Lp5c_check11.out) also computes the first successor for
  $P(16,32)$: order $2^{35}$, class 16, cyclic centre of order four
  and $d=6$ (rank 16 by §2, not a graph computation).
* [Check 16](Lp5c_check16.out) uses the list in
  [Lodd4 verification, finding 2](../g23/Lodd4_ver2.md). For its eight
  two-generator class-at-least-three seeds $B$ of order $729$, take
  the pullbacks $P=B\times_{C_3} C_{81}$ for all four projective
  directions $B\twoheadrightarrow C_3$, using reduction on $C_{81}$.
  All 32 constructions have order $3^9$; this is not an isomorphism
  count. The rank is $1+a(\ker(B\to C_3))$, since all order-three
  elements in the cyclic coordinate reduce to zero. The observed
  ranks are 3–5. The §5 inner-centre test rejects 22 at `rc=5`,
  and 10 more fail the rank tests at `rc=7` before computing Aut.
  Independently, no such pullback belongs to $\mathcal E_3$:
  its central element $(1,c^{27})$ for
  a generator $c$ of $C_{81}$ lies outside the derived group by
  projection, so (3) would give $\log_3|P|\ge12$.

## Relevance

[L2p4, §§3–5](../g23/L2p4_gen.md) forces every member of a nonconstant
periodic $p$-group orbit into $\mathcal E_p$. Formula (1) gives a
generator-number test at **every** step. The cyclic-centre lifts
show that even preserving the centre isomorphism type, class at the
tested steps, and elementary rank on an edge is insufficient: a
two-step test can still give a uniform contradiction. Unlike the
long-top trees in [L2c2](../g21/L2c2_gen.md), §2 does not require
the logarithm of the top order to exceed the block length. It includes
the verified seed and arbitrary block lengths. Section 4 excludes all
elementary-abelian-by-cyclic members, including nonsplit extensions
and groups with several Jordan blocks. This does not settle whether
two consecutive equality edges occur elsewhere.
