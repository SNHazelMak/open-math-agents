# P3 — A lower bound at the **minimum** of a periodic $p$-group tower

## Claim

Suppose $G_{i+1}\simeq\operatorname{Aut}(G_i)$ is a nonconstant periodic
sequence of finite $p$-groups. **Every** member $G$ satisfies

$$
|G|\ge
\begin{cases}
2^9 & p=2,\\
p^8 & p\text{ odd}.
\end{cases}
$$

If one centre is elementary abelian, the bound improves to $p^{11}$
at **every** member. Every member has class at least two, and a member
of maximum order and then maximum centre order has class at least three
(at least five in the elementary case). The centre exponent $p^e$ is
constant around the orbit and satisfies

$$
\exp(Z(G)\cap\Phi(G))=p^e\le \exp(G/G').
$$

The odd-prime argument is theoretical. The bound at 2 uses finite GAP
checks, including a check on **central quotients** of order at most 128;
the orders of the other orbit members are not assumed bounded.

## Proof

Write $[x,y]=x^{-1}y^{-1}xy$. Logarithms are base $p$. For a step
$P\to A=\operatorname{Aut}P$, put

$$
Z=Z(P),\quad B=Z_2(P),\quad I=P/Z=\operatorname{Inn}P,\quad
U=P/P',\quad W=I/I',\quad F=\Phi(P),\quad V=P/F.
$$

Use the parameters

$$
n=\log|Z|,\quad r=d(Z),\quad d=d(P),\quad m=\log|I|,\quad
u=\log|B/Z|,\quad v=m-u,\quad o=\log|A/I|,\quad q=m+o.
$$

Here $d(H)$ is the minimum generator number. We use the Burnside basis
theorem, in particular $\Phi(H)=H^pH'$ for finite $p$-groups. We use
the following published results:

* The centre-fixing version of Gaschütz's theorem: a nonabelian finite
  $p$-group has a noninner $p$-automorphism fixing its centre pointwise
  (Webb, as stated in [Fernández-Alcober–Thillaisundaram, Thm 3.3](https://arxiv.org/pdf/1508.00725)).
  Thus $o\ge1$ here, and if $o=1$ **all** automorphisms fix $Z$ pointwise.
* [R. M. Davitt, *On the automorphism group of a finite p-group with
  a small central quotient*, main theorem](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/on-the-automorphism-group-of-a-finite-pgroup-with-a-small-central-quotient/1DC21147C813BA83952DD42A3AFAA27A):
  $|H|$ divides $|\operatorname{Aut}H|$ for noncyclic finite $p$-groups
  of order greater than $p^2$ with $|H:Z(H)|\le p^4$.
* [G. Ban, J. Zhang and S. Yu, *The Lower Bound for the Orders of the
  Automorphism Groups*, Thm 1](https://www.jstor.org/stable/20490213):
  for **odd** $p$, cyclic centre and $|H:Z(H)|=p^5$, either $2|H|$ or
  $p|H|$ divides $|\operatorname{Aut}H|$.

### 1. Exponent propagation and the minimum-order step

There is no cyclic member, by [P1, §1](../g12/P1_gen.md). Take any
$\alpha\in Z(A)$. It fixes $V$ and $\Omega_1Z$ pointwise. Indeed for
each maximal subgroup $M$ and each central $N$ of order $p$ in $M$,
an isomorphism $P/M\to N$ gives an order-$p$ shift $x\mapsto xf(xM)$.
Its fixed group is $M$ and its displacements generate $N$. Therefore
$\alpha$ preserves both $M$ and $N$. Every $M$ contains such an $N$
by the normal-subgroup centre property, and each $N$ lies in some $M$
since $P$ is noncyclic. On each vector space the indicated preservation
of all hyperplanes or lines forces a scalar, necessarily 1 since $A$ is
a $p$-group. Compare [Cutolo, Lemma 4.4](https://www.dma.unina.it/~cutolo/papers/JGT06.pdf).

Commuting with the inner group gives $\alpha(x)=xf(x)$ for a homomorphism
$f:P\to Z\cap F$. On $\Omega_j Z$, $f$ takes values in $\Omega_{j-1}Z$,
since it kills $\Omega_1 Z$. Hence if $\exp f(P)=p^l$, then
$\alpha^{p^l}=1$: in the binomial expansion of $(1+f)^{p^l}$ the term
$\binom{p^l}i f^i$ vanishes since the coefficient is divisible by
$p^{l-\nu_p(i)}$ and $\exp f^i(P)\mid p^{\max(l-i+1,0)}$.
This expansion is valid with additive notation for the central
displacements; it follows by induction from $\alpha(x)=xf(x)$.
Consequently

$$
\exp Z(A)\le\min(\exp(Z\cap F),\exp U).
\tag{1}
$$

The centre exponent cannot fall on a cycle, proving the asserted
exponent constraint. For abelian $P$, $\Phi(P)=P^p$, contradicting
equality. This proves the uniform class bound. For cyclic $Z$ the
displacement of an element of order $p^e$ in $Z(A)$ **surjects** onto
$Z$, so $Z\le F$. If $p=2$, $e\ge2$ and $Z$ is cyclic, then
$\exp W\ge4$. Otherwise $P^2\le ZP'$ gives $Z^2\le f(Z)$, so $f|_Z$
is multiplication by $2$ times an odd number. Then $\alpha^2$ has
displacement $(2+f|_Z)f$ in $Z^4$; the preceding exponent bound applied
to $\alpha^2$ contradicts $|\alpha|=2^e$ (here $|\alpha|$ denotes order).

If orders vary, take **an edge entering the minimum from above**, so
$q$ is the minimum and $o<n$. If orders are constant, take $P$ with
largest centre; then $o=n$ and $|Z(A)|\le |Z|$. In both cases $P$
satisfies the local extremal conditions of [P2, part C](../g13/P2_gen.md):
the second-iterate condition is needed only for constant orders; $D_8$
is fixed and hence absent. Thus $P$ has class $c\ge3$, $n\ge2$, $v\ge2$.
The same class conclusion holds at the maximum specified in the claim.

If $e=1$, apply [P1](../g12/P1_gen.md) at this $P$: its maximum choice
is used only through its (2), precisely $o\le n$ with the centre
tie-break just established. Hence $c\ge5$, $r=n\ge2$,
$u\ge r+1$, $\log|Z_3(P):B|\ge2$, $|P:Z_3(P)|\ge p^{c-2}$, and
$|P|\ge p^{11}$. The lower bound on the *image* needs a little more.
In this paragraph only put $J=Z_3(P)$ and $s=\log|J:B|$. By P1
$Z\le B\le F$ and $B/Z$ is elementary abelian. The automorphisms
$T_0=\operatorname{Hom}(V,Z)$ given by central shifts meet $I$ in
$B/Z$, so $u+o\ge rd$. In particular

$$
q=u+o+s+\log|P:J|\ \ge rd+2+3.
$$

If $q\le10$, then $r=d=2$, $|P|=p^{11}$, $q=10$, $o=1$ and
$u+s\le6$. P1 (1) gives $s\ge u-2+2h-2+1\ge u-1$ with $h\ge1$,
so $u=3$ and $s\le3$. Now $A=IT_0$ with $T_0$ elementary abelian
central, and a vector complement to $T_0\cap I$ gives $A=I\times C_p$.
For odd $p$ inversion of this direct factor is impossible at the next step.

For $p=2$, use P1 §3 (5) with $D=Z$, and write
$h_Z=\log|F:ZF^2[F,P]|$. The resulting subgroup of $A$ has order
at least $2^{4+2h_Z}$ and acts trivially modulo $B$, so its intersection
with $I$ has order at most $|J:Z|=2^{u+s}$. Hence
$4+2h_Z\le u+s+o\le7$, and $h_Z=1$ because $h_Z\ge h$.
This contradicts the next elementary observation with $Q=I$:
$d(I)=2$, $\Phi(I)=F/Z$, and $Z(I)=B/Z$ has rank three.

**Observation.** If $Q$ is a nonabelian two-generator $2$-group,
$L=\Phi(Q)=Q^2$, and $|L:L^2[L,Q]|=2$, then $Z(Q)$ is cyclic.
Indeed $Z(Q)\le L$, since otherwise one of two generators could be
chosen central. If $Q'\le L^2[L,Q]$, work modulo $L^2$. Here $L$
is elementary abelian, $Q'\le[L,Q]$, and
$[x^2,y]=[x,y]^2[x,y,x]\in[L,Q,Q]$. Since squares generate $L$,
$[L,Q]\le[L,Q,Q]$ and nilpotence gives $[L,Q]=1$ in this quotient.
Thus $|L:L^2|=2$ in $Q$, so $L$ is cyclic. Otherwise
$L=Q'L^2[L,Q]$, and $L=Q'$ since the abelian $2$-group $L/Q'$
equals its square. Then $Q/\gamma_3(Q)$ is nonabelian of order eight:
its abelianization is $C_2^2$, and the derived subgroup is generated
by a single commutator of order two by bilinearity. Take $M$ lifting
a cyclic subgroup of order four. On $M/\Phi(M)$ conjugation by an
element outside $M$ has form $1+D$ with $D^2=0$ since its square is
inner on $M$. The images of $Q'$ and $\gamma_3(Q)$ are respectively
$D(M/\Phi(M))$ and $D^2(M/\Phi(M))$, as $Q/M$ is cyclic and $M'$
vanishes there. Thus $\gamma_3(Q)\le\Phi(M)$, making $M$ cyclic,
and $Z(Q)\le L\le M$ as required. This proves the elementary case.

### 2. Counting central maps

Henceforth $e\ge2$. Suppose for contradiction $q\le7$ for odd $p$ or
$q\le8$ for $p=2$. Our $P$ has no nontrivial abelian direct factor.
Indeed, a cyclic direct factor is impossible at odd $p$ by inversion.
For $P=H\times C_{2^a}$ with $H$ nonabelian, the two shear groups and
the diagonal automorphisms give
$|A|\ge|\operatorname{Aut}H|\,2^{a-1}2^2\cdot2$ by
[O2, §2, (1)](../g10/O2_gen.md). Then $|\operatorname{Aut}H|\le2^5$,
so $|H:Z(H)|\le2^4$ by Gaschütz. By Davitt this forces $|A|>|P|$.

Let $T$ consist of automorphisms inducing the identity on $I$ and put
$t=\log |T|$. The Adney–Yen count, with the elementary proof in
[O2, §2](../g10/O2_gen.md), gives

$$
t=\log|\operatorname{Hom}(U,Z)|\ge n+(d-1)r,\qquad
q\ge v+t.
\tag{2}
$$

Indeed a largest cyclic factor of $U$ contributes $n$ by (1). Also
$T\cap I=Z(I)=B/Z$, giving the second bound. The subgroup $X$ fixing
$Z$ as well is $\operatorname{Hom}(W,Z)$ by [P2, (A)](../g13/P2_gen.md).
Thus if $o=1$ then $T=X$, and $U$ and $W$ have identical cyclic factor
orders **truncated at $p^e$**: the ordered factors of a quotient are
termwise no larger, and the largest target factor of $Z$ would detect
any decrease below the truncation. In particular $\exp W\ge p^e$ then.
For a type $(a_1,\ldots,a_d)$ we mean cyclic factors of orders $p^{a_i}$
in decreasing order.

### 3. Odd primes: the small central quotients

For cyclic $Z$, $m=5$ is excluded by Ban–Zhang–Yu. For $m\le4$ there
cannot be a strict drop by Davitt. We give the equality argument too.
First note a useful fact for odd $p$: if $U$ has type $(b,1)$, take
generators $x,y$ lifting this basis, and put $w=[x,y]$. If $c=3$,
$m=4$, and $v=2$, then $I'$ has order $p$ (the commutator map on
$P/B$ is surjective onto $I'$). Thus $W$ has type $(2,1)$.
Here $[w,P]$ has exponent $p$ since $w^p\in Z$. The power formula
$[x,y^p]=w^p$ follows since $\binom p2$ kills the triple commutator.
If $w^p=1$, then also $[x^p,y]=1$, giving $x^p\in Z$ contrary to
$\exp W=p^2$. Hence $y^p\in P'\setminus\gamma_3(P)$.

We record a related fact in any class with $U$ of type $(b,1)$:
if $y^p\notin\gamma_3(P)$, then $P'=\langle y^p\rangle$.
Indeed $P'/\gamma_3(P)$ is cyclic of order $p$ generated by $w$
(the alternating pairing factors through $U$). Put $K=\langle y,P'\rangle$,
normal with cyclic quotient. On $K/\Phi(K)$ let $D$ be conjugation by
$x$ minus 1, a nilpotent operator. The images of $P'$ and $\gamma_3(P)$
are $D(K/\Phi(K))$ and $D^2(K/\Phi(K))$, since $[K,K]$ is killed.
These images coincide by the hypothesis on $y^p$. Thus both vanish,
$K=\langle y\rangle$ by Burnside, and the assertion follows from
$|K/P'|=p$. If $|y|=p^k$, then $y^x=y^{1+p a}$ for $p\nmid a$,
so conjugation by $x$ on $\langle y\rangle$ has order $p^{k-1}$
by binomial expansion for odd $p$. In particular $b\ge k-1$, and
$Z=\langle x^{p^{k-1}},y^{p^{k-1}}\rangle$ by commuting normal forms
with both generators. Since $|Z|>p$, necessarily $b\ge k$
($x^{p^b}\in P'$ is central). The map $x\mapsto xy,\ y\mapsto y$
is an automorphism: it preserves conjugation and $x^{p^b}$ because
$1+(1+pa)+\cdots+(1+pa)^{p^b-1}$ is divisible by $p^b$. These
relations and $y^{p^k}=1$ present $P$ by normal forms.

For cyclic $Z$ and constant orders with $m\le4$, every member has
cyclic centre of order $p^e$ by (1) and our maximal tie-break. At every
member $T$ fixes $V$ and $\Omega_1Z$ ($Z\le F$). If $A=IT$ then all
$p^d$ shifts from $\operatorname{Hom}(V,\Omega_1Z)$ lie in $Z(A)$
by conjugation, impossible since this centre is cyclic. Thus
$v+t<m+e$, forcing $m=4$, $v=2$, $t=e+1$, $U$ of type $(b,1)$.
The preceding facts apply, giving $k=3$ (class three and successive
commutators are powers of $y$). In particular $b=e+1\ge3$.
But $A$ has rank at least three: all assignments

$$
x\mapsto x^{1+p^2 i}y^s,\qquad y\mapsto y^{1+p j},
\quad 0\le i<p^{b-2},\quad 0\le s<p^3,\quad 0\le j<p^2
$$

are automorphisms by the same presentation ($x^{p^b}$ has order at
most $p$, and $1+p^2 i$ preserves the action on $y$). Their number
$p^{b+3}=|P|$ exhausts $A$. The three parameters modulo $p$ add under
composition: the $x$-exponents multiply modulo $p^b$, the $y$-exponents
on $y$ multiply modulo $p^3$, and the shear on $V$ adds. This gives a
quotient $C_p^3$, contradicting $d(A)=2$ established for every member.

If $Z$ is noncyclic, (2) forces $n=3$, $e=2$, $d=2$, $t=5$, $v=2$,
and $U$ of type $(b,1)$. Here $c=3$ and $|I'|=p$. In this situation
$[x^p,y]=w^p=[x,y^p]\in\gamma_3(P)$ has order at most $p$, so
$x^{p^2}\in Z$. Hence $|W|\le p^3$, $m\le4$ and equality of the
orders follows by Davitt. Then $m=4$ and $A=IT$. Also $Z\le F$:
$\Omega_1 Z\le F$ by absence of a direct factor of order $p$, and
$Z\cap F$ contains an element of order $p^2$ by (1).
Thus $A$ fixes $V$, contradicting $x\mapsto xy$ above.

### 4. Odd primes: the remaining case $m=6$, $o=1$, cyclic $Z$

We have $q=7$, $u\ge t-1$, $c\le v+1\le5$, and $T=X$.
In particular $t=\log|W/W^{p^e}|$. If $t=u+1$, then $A=IT$,
so all induced automorphisms on $I$ are inner.

#### 4a. Class three

Put $h=\log|I'|$, so $\log|W|=6-h$.
For $h=1$ we first give a marking count. Here $I'$ has order $p$,
$[P',P]$ has exponent $p$, and $W$ has log order 5 and exponent at
least $p^2$. Types $(4,1)$ and $(3,1,1)$ are impossible: for the
long generator $x$ and **each** short generator $y$ we have
$y^p\in P'Z$, so $[x^p,y]=[x,y^p]\in\gamma_3(P)$ by the odd
power formula. Thus $x^{p^2}$ commutes with all generators and lies
in $Z$. The remaining types are $(3,2),(2,2,1),(2,1,1,1)$.

Mark $P$ by choosing a generator $z$ of $Z$, an ordered cyclic basis
of $W$ and lifts $x_i$ of that basis. There are
$|\operatorname{Aut}Z|\,|\operatorname{Aut}W|\,p^{(e+1)d}$ markings
of the specified type. Set $w$ equal to the first commutator
$[x_i,x_j]$, $i<j$ in lexicographic order, not in $Z$. The markings
are described by

$$
[w,x_i]=z^{p^{e-1}\alpha_i},\quad
[x_i,x_j]=w^{\beta_{ij}}z^{c_{ij}},\quad
w^p=z^\ell,\quad x_i^{p^{a_i}}=w^{d_i}z^{f_i}.
$$

The $\alpha_i,\beta_{ij},d_i$ are residues mod $p$, other exponents
mod $p^e$, and the selected pair has $\beta_{ij}=1,\ c_{ij}=0$.
These relations, with $z$ central of order $p^e$, suffice: the normal
subgroup on $w,z$ has order at most $p^{e+1}$ and the quotient has order
at most $|W|$. Thus two markings giving the same table differ by an
automorphism, and the action on markings is free.

The alternating form $\beta$ and nonzero linear form $\alpha$ satisfy
$\alpha\wedge\beta=0$ by the class-three Hall–Witt identity on triples
of generators. Equivalently, in a basis with first coordinate $\alpha$,
all entries of $\beta$ off the first row and column vanish. Thus $\beta$
has rank two, and for fixed $\beta$ there are at most $p^2-1$ choices
of $\alpha$ (its row plane minus zero). The number of normalized
$\beta$ is the number $N$ of two-planes in the dual space, namely
$1,p^2+p+1,(p^2+1)(p^2+p+1)$ for $d=2,3,4$ respectively.
Commuting each power with its base gives $d_i\alpha_i=0$, at most
$p^{d-1}$ choices in total. Allow $p^{ed}$ choices of the $f_i$.

Put $L=\sum_{i<j}\min(a_i,a_j)$. Commuting the shorter power of each
pair with the other generator determines $[x_i,x_j]^{p^{\min(a_i,a_j)}}$
from the chosen data (triple commutators disappear for odd $p$).
For the selected pair this gives at most $p^{\min(a_i,a_j)-1}$ choices
for $\ell$; then each other pair gives at most $p^{\min(a_i,a_j)}$
choices for its $c_{ij}$. Hence

$$
|A|\ \ge\
\frac{|\operatorname{Aut}W|\,|\operatorname{Aut}Z|\,p^{2-L}}
{N(p^2-1)}
\ \ge\
p^9\frac{(1-1/p)^3(1-1/p^3)}
{(1+1/p^2)(1+1/p+1/p^2)}
>p^7 .
$$

For the middle inequality the three values of $L$ are $2,4,6$;
the abelian automorphism formula (Hillar–Rhea, *Automorphisms of finite
abelian groups*, Thm 4.1) gives $|\operatorname{Aut}W|$ respectively
$p^9(1-1/p)^2$, $p^{13}(1-1/p)^2(1-1/p^2)$ and
$p^{17}(1-1/p)^2(1-1/p^2)(1-1/p^3)$. The last inequality already
holds at $p=3$ and only improves. This excludes $h=1$.

For $h\ge2$, $W$ has log order at most four. If $d=2$, $I'$ is
cyclic of order at most the smaller factor of $W$, so only $(2,2)$
could work. But then $e=2$, $t=4$, $v\le3$, whereas a commutator
of order $p^2$ in the class-two group $I$ gives an independent pair
of order $p^2$ in $I/Z(I)$ by pairing with each generator.
Thus $W$ has type $(2,1,1)$, $e=2$, $h=2$, $I'$ elementary abelian.
Let $D=P'Z$. Then $|D|=p^4$, $D$ is abelian, $[D,P]\le\Omega_1 Z$,
and $D^p\le\Omega_1 Z$: each generator commutator has a short entry
whose $p$th power is in $D$, and use the odd power formula again.

Shift three lifts $x_i$ of the basis by arbitrary $a_i\in D$ and
send $y\in D$ to $yf(yZ)$ with $f:D/Z\to\Omega_1Z$ linear.
Conjugation on $D$ is respected since $f$ kills $Z$; the three
commutator and three power relations each impose one homomorphism
equation in $\Omega_1Z$ (the displacements are
$[a_i,x_j][x_i,a_j]$ and $a_i^{p^{a}}$ for a factor of order $p^a$).
These relations with the multiplication table of $D$ suffice by
collection modulo $D$, and the maps are invertible on $D$ and $W$.
This gives at least $p^{12+2-6}=p^8$ automorphisms, impossible.

#### 4b. Class at least four, $t\ge4$

Now $v\ge3$, so $t=4$, $v=u=3$, $c=4$, and $A=IT$. Also
$\log|W|\ge4$ and $I$ has class three, so $|I'|=p^2$,
$|W|=p^4$, $|I'\cap Z(I)|=p$ and $I'\cap Z(I)=\gamma_3(I)$.
The intersection assertion follows since $I'$ is not central but
contains the nontrivial central subgroup $\gamma_3(I)$.

The image of $B$ in $W$ has order $p^2$. The commutator rows of $B/Z$
in $\operatorname{Hom}(W,Z)$ have index $p$ by P2 and $t=4$.
Their common kernel has order $p$ by finite abelian duality (here
$\exp W\mid p^e$; the annihilator of any row subgroup has index equal
to the order of that subgroup, by restriction or the same two-sided
pairing argument as P2). Thus $B$ cannot be abelian.
If $B\le F$ then $\Omega_1(B/Z)$ has preimage centralizing $F$, since
its commutator rows kill $F$. The alternating pairing on $B/Z$ would
therefore factor through $(B/Z)/\Omega_1(B/Z)$, cyclic for any abelian
group of order $p^3$. This too would make $B$ abelian.

Consequently $d\ge3$ since $P/B$ is noncyclic, and $W$ has type
$(2,1,1)$ with $e=2$. Its image from $B$ has dimension exactly one
modulo $W^p$ (at least one, and $P/B$ requires two generators).
Thus it contains $W^p$. Choose a cyclic basis with lifts $x,y,b$,
$b\in B$, $x$ long and $y,b$ short: the image from $B$ cannot
contain an element of order $p^2$ because it is a quotient of $B/Z$
by the order-$p$ subgroup $I'\cap Z(I)$, and if it were cyclic of
order $p^2$ the pairing on $B$ would factor through this cyclic
image ($[B,P'Z]=1$). The image is then generated by $b$ and $x^p$
modulo $P'Z$. Noncommutativity forces $[b,x]^p\ne1$. Put
$z=[b,x]$, a generator of $Z$, so $Z\le P'$ and $W=U$.
Since $y^p\in P'$, $[b,y]^p=1$. Thus
$b^p Z$ generates $I'\cap Z(I)$, since $[b^p,x]=z^p\ne1$.

Choose $a\in\gamma_3(P)$ with $aZ=b^p Z$. Then $[a,x]=z^p$,
$[a,y]=[a,b]=1$, $a^p\in\Omega_1Z$. For the last assertion,
$\gamma_2/\gamma_3$ has exponent $p$ because all basis commutators
have a short entry; then so do all subsequent lower factors by
bilinearity, giving $a^p\in\gamma_4$ of exponent $p$.
With $w=[x,y]$ we have $P'=\langle w,a,z\rangle$ abelian, since
$[w,a]\in\gamma_5=1$, and $w$ generates $I'/\gamma_3(I)$.
Also $w^p,b^p,x^{p^2}\in\langle a,z\rangle$. Indeed in the
nonabelian group $I/Z(I)$ of order $p^3$ all $p$th powers belong
to its order-$p$ derived group, so $x^p Z$ lies in $I'Z(I)$ and
$x^{p^2}Z$ lies in $Z(I)\cap I'$.

There are now two automorphisms fixing $b,a,z$:

* $x\mapsto xa$, fixing $y,w$;
* $y\mapsto ya z^s$, fixing $x$, sending $w\mapsto wz^{-p}$.
  Write $y^p=w^j a^k z^\ell$ and choose $s$ so that
  $a^p z^{ps}=z^{-pj}$.

Indeed all the commutators other than $[x,y]$ are unchanged and
have unchanged values, since $[a,x]\in Z$ and $[a,b]=[a,y]=[a,w]=1$.
The images of $[x,y]$ are as specified. All powers are unchanged
except for the matched $y^p$ equation in the second map:
$(xa)^{p^2}=x^{p^2}$ and $(wz^{-p})^p=w^p$.
These checks suffice using the multiplication table of $P'$ and
the commutators, actions and relative powers of $x,y,b$ over $P'$;
collection bounds the presented order by $p^4|P'|$.
Both maps fix $V$ and are invertible. On $I$ their actions generate
$p^2$ distinct shifts by the central $aZ$, independently on $x,y$.
Inner automorphisms with displacements in $Z(I)$ form a group of
order $|Z(I/Z(I))|=p$. This contradicts $A=IT$.

#### 4c. Class at least four, $t=3$

This is the only remaining $t$, by (2). Here $e=2$, $U$ has type
$(b,1)$ and $W$ type $(a,1)$ with $a\ge2$. Again choose $x,y,w$
as in §3. If $y^p\notin\gamma_3$, the metacyclic argument there
produces an automorphism nontrivial on $V$. This is impossible:
Müller's theorem (Singh–Garg, [Arch. Math. 119 (2022), 563–567](https://doi.org/10.1007/s00013-022-01792-4))
gives a noninner automorphism in the kernel on $V$ outside the
elementary abelian and extraspecial cases, so $o=1$ makes this
kernel all of $A$.

Hence $y^p\in\gamma_3$. We abbreviate $\gamma_i=\gamma_i(P)$.
As above $\gamma_i/\gamma_{i+1}$ has exponent $p$ for $i\ge2$.
Modulo $\gamma_4$, compute
$1=[x,y^p]=w^p$ by the odd power formula, and likewise
$[x^p,y]\in\gamma_4$. Moreover

$$
\gamma_3^p\le\gamma_5,\qquad \gamma_4^p=1.
$$

Indeed $[w,g]^p\equiv[w^p,g]\equiv1\bmod\gamma_5$
since $[\gamma_3,\gamma_2]\le\gamma_5$ and $w^p\in\gamma_4$.
These commutators generate $\gamma_3$ modulo $\gamma_4$, which
proves the first inclusion since $\gamma_3$ is abelian and
$\gamma_4^p\le\gamma_5$. Then $[h,g]^p=[h^p,g]=1$ for $h\in\gamma_3$
because $c\le5$, giving the second.

Now $B\le F$ since $P/B$ is noncyclic. For $b_0\in B$ write
$b_0=x^{pi}k$ with $k\in P'$. If $k\notin\gamma_3$ then $k$
generates $\gamma_2/\gamma_3$, yet $[k,x]\in Z$ and
$[k,y]\in Z\gamma_4$ since $[x^p,y]\in\gamma_4$.
Thus $\gamma_3\le Z\gamma_4$, forcing $\gamma_4\le\gamma_5$,
a contradiction. Hence $[b_0,x]=[k,x]\in\gamma_4$ has order dividing
$p$ and $[b_0,y]^p=[b_0,y^p]=1$. The rows of $B/Z$ lie in
$\operatorname{Hom}(V,\Omega_1 Z)$, so $u=2$ by $u\ge t-1$.
In particular $[B,F]=1$, $B^p\le Z$ and $v=4$.
If $c=4$ then $[x^p,y]\in Z$, so $x^p\in B$. Also $y^p\in B$.
The class-two quotient $P/B$ would be generated by two elements
of order $p$, hence have order at most $p^3$, impossible.

Thus $c=5$, and $|Z_3(P):B|=p$ since $P/B$ has order $p^4$ and
class three. The elementary abelian quotient
$F/ZF^p[F,P]$ has rank at least two. Indeed $[F,P]\le\gamma_3$
because $P/\gamma_3$ has derived group of exponent $p$.
Modulo $\gamma_3$ the subgroup $F$ is generated by $x^p,w$, with
$w$ of order $p$ and $y^p\in\gamma_3$.
Now $x^p\in Z_3(P)$ since $[x^p,y]\in\gamma_4\le B$.
As $|Z_3(P):B|=p$, we have $x^{p^2}\in B$. Thus
$F^p[F,P]\le B\gamma_3$, by the description modulo $\gamma_3$.
But $w\notin B\gamma_3$ since $P/B$ is nonabelian and generated
by the two images of $x,y$. Meanwhile $x^p$ survives modulo
$ZF^p[F,P]$ independently of $w$ by projection to $W/W^{p^2}$.
This proves the rank assertion.

For arbitrary $b_1,b_2\in B$ shift $x,y$ to $xb_1,yb_2$ and
send $h\in F$ to $hf(h)$ with $f:F/ZF^p[F,P]\to\Omega_1 Z$
linear. As in [P1, §3](../g12/P1_gen.md), the multiplication table
of $F$ and conjugations are preserved since $[B,F]=1$ and $f$
kills $Z[F,P]$. The two power relations impose two homomorphism
equations in $Z$ ($f(x^p)=b_1^p$, and similarly for $y$);
the commutator gives one equation in $\Omega_1 Z$,
$f(w)=[b_1,y][x,b_2]$. They suffice by collection modulo $F$.
At least $p^{2\cdot4+2-2\cdot2-1}=p^5$ distinct automorphisms result,
invertible by Burnside. All are trivial modulo $B$, so at most
$|Z_3(P):Z|=p^3$ per inner coset. This contradicts $o=1$ and
finishes the odd-prime proof.

### 5. The prime two: testing small images via their possible inner groups

The order census checked in `P3_check.g` below shows that among
noncyclic $2$-groups through 256 with $2$-group automorphism group,
none shrink and none preserve both order and a non-elementary
centre exponent. Thus $|P|>256$, $q\le8$ and the step is a strict
drop. By Davitt and $o\ge1$,

$$
5\le m\le7,\qquad m+n\ge9.
$$

Here is the finite test, including the bound justifying the use of
Schur covers instead of enumerating the larger $P$.
Fix a possible $I$ and abelian $Z$. Let $C\to I$ be a Schur cover
with kernel $K$ (central, contained in $C'$, isomorphic to the
Schur multiplier). Call a homomorphism $\chi:K\to Z$ good if for
each order-two $b\in Z(I)$ there is a generator $g$ of $C$ in a
fixed generating set with $\chi([\widetilde b,g])\ne1$, where
$\widetilde b$ is any lift. If $R$ is the number of good maps, then

$$
|\operatorname{Aut}I|\,|\operatorname{Aut}Z|\ \le\ |A|\,R .
\tag{3}
$$

To see this, take a free presentation $I=L/N$ on a finite generating
set. Send $L$ to $C$ using lifts of the generators. This is onto,
since the image times $K$ is $C$ and $K\le C'$ is central.
By Hopf's formula for the Schur multiplier
$(N\cap L')/[L,N]$ has order $|K|$, and it maps onto $K$ since
$L'$ maps onto $C'$. Identify it with $K$. The quotient of
$N/[L,N]$ by this subgroup is a subgroup of the free abelian
$L/L'$, hence free abelian of the same rank (the index is finite).

Central extensions with marked kernel and quotient give relation
maps $N/[L,N]\to Z$ by lifting the generators. The restriction to
$K$ must be good if the kernel is the whole centre: otherwise a
lift of $b$ centralizes the lifts of every generator and the kernel.
Indeed all commutators lifting a commuting pair are in $N\cap L'$,
so the test on $C$ computes precisely these values, and testing a
generating set suffices since these commutators are central.
For a fixed restriction, the number of relation maps, if nonzero,
is $|Z|^{\operatorname{rank}L}$ by the free quotient. Twisting the
lifts by elements of $Z$ changes the relation map by restriction of
a homomorphism $L\to Z$, an action with orbit size
$|Z|^{\operatorname{rank}L}/|\operatorname{Hom}(W,Z)|$.
Equal relation maps give equivalent marked extensions: the central
copy of $Z$ and the lifts, with all relations $n=\chi_0(n)$ for
$n\in N$ for that map $\chi_0$, present the extension by the order
bound modulo $Z$. Hence at most $R|\operatorname{Hom}(W,Z)|$
marked classes occur. On the other hand, changing the two markings
on $P$ gives an orbit of size
$|\operatorname{Aut}I|\,|\operatorname{Aut}Z|\,|\operatorname{Hom}(W,Z)|/|A|$
since the kernel of the action of $A$ on $I,Z$ is $X$ by P2.
This proves (3).

For reproducibility the exact filters used are:

* Enumerate all nonabelian $I$ of orders 32, 64, 128 by SmallGroups.
  For cyclic $Z$, test $\max(2,9-m)\le e\le7-v$ by (2).
  Require $\exp W\ge4$ by §1, and $\exp W\ge2^e$ if $m=7$
  (then $o=1$). Require the cyclic factors of $Z(I)$ to fit in
  $\operatorname{Hom}(W,Z)$ by the embedding in P2. With
  $W$ of type $(a_1,\ldots,a_s)$ require
  $v+e+\sum_{i>1}\min(e,a_i)\le8$ by (1)–(2).
* For noncyclic $Z$, (2) gives $d=2$, $r=2$, $n\le4$ and hence
  $Z$ has factor orders $(4,2),(8,2)$ or $(4,4)$. Require $d(W)=2$,
  $v+n+2\le8$ and $v+\log|\operatorname{Hom}(W,Z)|\le8$.
  In both branches require $\exp Z(I)\le\exp Z$ by P2.
* Discard if $\exp K<\exp Z(I)$: a lift of an element of maximal
  order in $Z(I)$ commutes modulo $K$ with $C$, so a nonidentity
  power would have a central lift. Discard also if
  $|\operatorname{Aut}I||\operatorname{Aut}Z|\ge256|\operatorname{Hom}(K,Z)|$,
  since the zero map is not good. For the remaining pairs enumerate
  all $\chi$ on independent cyclic generators of $K$ and apply (3).

The checks below leave no cyclic case. The only residual noncyclic
pair is $I=\mathrm{SmallGroup}(32,2)$, $Z=C_8\times C_2$,
$W=C_4^2$, $v=2$. But $U$ has largest factor at least 8 by (1) and
second factor at least 4 since it maps onto $W$. Thus
$t\ge(3+1)+(2+1)=7$ and $v+t\ge9$, impossible.
This completes the proof. $\square$

## Computational checks

All transcripts are from GAP 4.16.1 in this directory. Only `P3_check.g`
uses earlier data, the exhaustive GAP order census in `../../search/out`.
Run from this directory, one script at a time, e.g.:

```powershell
$d = '/cygdrive/c/' + ($PWD.Path.Substring(3) -replace '\\','/')
$env:TERM = 'xterm'
foreach ($t in 'P3_check','P3_check_maps','P3_check_rank','P3_check_odd','P3_check_lemmas','P3_screen') {
  & "$env:LOCALAPPDATA\GAP-4.16.1\runtime\bin\bash.exe" --login -c "cd '$d' && timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g '$d/$t.g' < /dev/null > $t.out 2>&1"
  Get-Content "$t.out" -Tail 1
}
```

* `P3_check.g` → `P3_check.out`: all nontrivial SmallGroups through
  $2^8$ and $3^6$, including the cyclic inputs in the first column only.
  Every 2-primary census row ID and cyclic skip was checked. The remaining
  columns restrict to noncyclic inputs with $p$-group Aut. For these the
  script tests no shrinkage, the P2 $|X|p^v$ divisor and cyclic pairing
  in nonabelian cases, and the full $|T|p^v$ divisor for cyclic centre
  with $p<\exp Z\le\exp U$. It recomputes Aut and tests (1) in **every**
  equality case and also for all qualifying $3$-groups, all qualifying
  $2$-groups through 64 and all qualifying $2$-groups with $|A|\le512$.

| $p$ | Inputs | Noncyclic, $p$-Aut | Of these $\exp Z>p$ | Equal orders | Direct (1) tests | Equal non-elementary exponents among direct tests | Equal orders **and** equal non-elementary exponents |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | 58,760 | 56,783 | 5,747 | 17 | 430 | 25 | 0 |
| 3 | 594 | 30 | 3 | 0 | 30 | 2 | 0 |

* `P3_check_maps.g` → `P3_check_maps.out`: for cyclic centre the
  4, 9, 9 pairs at $m=5,6,7$ passing the raw cardinality filter
  all fail (3). The nonzero good-map counts, listed as
  $(|I|,\text{SmallGroups index},e,R)$, are
  $(32,9,4,1)$, $(64,8,3,1)$, $(64,67,3,8)$, $(64,69,3,2)$,
  $(128,75,2,2)$, $(128,611,2,4)$. For all six,
  $|\operatorname{Aut}I|\,2^{e-1}>256R$.
* `P3_check_rank.g` → `P3_check_rank.out`: in the noncyclic branch
  7, 8, 1 pairs pass the initial size filters; one per order remains
  after the multiplier exponent check. Only the order-32 pair in §5
  passes the raw cardinality filter; its $R=24$ gives equality in
  (3) at 256, so the additional $U$ argument is needed.
* `P3_check_odd.g` → `P3_check_odd.out`: independent test of §4
  for all 504 possible order-729 inner groups before filtering. Of 106
  candidate pairs with cyclic target passing the type and size checks,
  41 pass the multiplier exponent test and **none** pass the raw
  cardinality test. No odd-prime computation is needed for the proof.
* `P3_check_lemmas.g` → `P3_check_lemmas.out`: tests on groups of
  class at least three for $3^3,\ldots,3^7$ and $5^3,\ldots,5^5$;
  above 729 restrict to centres of order at least $p^2$. It checks
  Ban–Zhang–Yu on 195 qualifying inputs, the class-three marking
  lower bound on 70, the class-three one-long-factor implication
  on 86, and the $\gamma_4$ and $B/Z$ exponent constraints of §4c
  on 138. The metacyclic branch of that last test had no inputs.
* `P3_screen.g` is independent of the census. It recomputes the
  direct small-group tests through 729 at 3 and through 64 at 2.
  For 128 and 256 it samples every 139th index plus the six known
  equal-order cases, filtering for non-elementary centres and the
  central-map size and exponent bounds before expensive Aut calls.
  It requires at least 17 equal-order edges in total at 2, checks the
  numerical marking inequality at the first ten odd primes, and reruns
  the **entire** §5 central quotient search with the stronger $U$ filter
  applied immediately. Result: `SCREEN PASS` (`P3_screen.out`,
  373 seconds wall time on the shared host).

## Relevance

An exhaustive search for cycles contained in a range does not exclude
cycles that leave the range and come back. Choosing the edge **into**
the minimum, and bounding the automorphism group rather than just the
source, excludes even one small member without any restriction on the
other orders or the period. In particular the elementary-centre
$p^{11}$ bound of P1 is now uniform rather than a bound on a maximum.
By O2 §1 these bounds apply separately to each nonconstant Sylow orbit
of a nilpotent cycle. They do not assert that a nonconstant orbit exists.
