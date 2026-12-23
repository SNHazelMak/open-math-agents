# L2 — leaf_O2: the quotient above the CD top

**Partial result, not a proof of `leaf_O2`.** I obtain an unconditional
branch bound $|P|\ge 2^{15}$, eliminate a noncommuting case at all orders,
and give a quotient obstruction and a smaller exhaustive split below.
In particular the bound does not invoke the earlier order screens.
The suggested direct subwitness on $H_P$ fails: $H_P\cap M$ is *twice*
the size of $H_M$.

## 1. Notation and local facts

Use exactly `Branch 2 1`, `moves`, `proper` in `Skeleton.lean`. Thus
$P=MN$ is a least witness, $W=B(N)\le D=M\cap N$, $H_M\not\le D$,
$H_P\not\le N$, $H_P M<P$. Write $U=B(M),R=B(P)$, and use the CD
notation of CASETREE, abbreviating

$$
 H=H_P,\quad C=K_P,\quad A=H_D,\quad T=K_D,\quad
 B=H_M,\quad F=H_N,\quad B_i=H_{G_i},\quad K_i=K_{G_i}.
$$

Thus $B$ without an argument is a CD **top**, not an elementary centre.
Write $K$ for the even maximal subgroup above $M$. We use right
conjugation $a^g=g^{-1}ag$ and $[a,g]=a^{-1}a^g$.
In particular $[a,g^2]=[a,g][a,g]^g$. A product of commuting involutions
is also written as a vector sum.

Here are details checking the CD input from `cosci/c3/test1/report.md`
H5.5–6 and the max encoding in `review_L1.md`. First $P/D$ is the full
product $C_4\times V$, $V=P/N=C_2^2$. No central involution can be
outside $N$: if one were, it would belong to $M$ (by the cyclic
quotient), and some $G_i$ would be $N\times C_2$. Each $G_j$ would
then have centre strictly larger than $Z(N)$, so contain a central
element outside $N$. Such lifts in two independent directions would
centralize $W$, contrary to $r=2$. Thus $R=U\cap W\le D$.
The three fixed spaces on $W$ have pairwise intersection $R$.
Each has codimension at most one by the Lean maximum, so all have
codimension one since $[W:R]=4$. The three rank-one differences on
$W$ have a common image $Z$ of order two in $R$: the commuting actions
fix each other's image lines, hence the third difference is the sum
of the first two. Distinct kernels force equal image lines. In
particular $[W,M]=Z$. Also $U\le D$: otherwise an element in $U$
outside $N$ would centralize $W$. Hence $UW\le B(D)$.

We repeatedly use the following descent criterion. If $1\ne J\le D$
is normal in $P$, one isomorphism $\alpha:M\to N$ carries $J$ to
itself and isomorphisms between all the $G_i$ carry $J$ to itself,
the induced isomorphisms give a smaller witness in $P/J$. It suffices
that the latter $J$ be given by a common intrinsic rule in the $G_i$;
it need not be intrinsic in the kernels. Also every $G_i\setminus N$
contains an involution: otherwise all three lack them by counting,
all involutions of $M$ are in $D$, and then so are all involutions of
$N$ by isomorphism. Their generated subgroup gives descent.

For clarity, a CD pair in $X$ maximizes $|L||J|$ among elementwise
commuting pairs. Its entries are mutual centralizers. Two optimal
pairs give two more by joining first entries and meeting second
entries, and conversely: the product of the two new weights is at
least the old product. Thus the greatest and least entries exist,
are characteristic, and form a pair $(H_X,K_X)$ with $K_X=Z(H_X)$.
Equal maxima for nested groups imply inclusion of their CD pairs,
and thus nested tops and reverse-nested bottoms.

From $P$ to $N$, intersect each entry with $N$ and adjoin $W$.
Each projection costs its order and forces at least the same gain
in the opposite entry by the fixed-space indices $1,2,4$.
This works also from $G_i$ to $N$ and from $M$ to $D$ using $W$,
which centralizes $D$. Consequently all maxima agree (use $M\simeq N$).
Applying replacement to the extreme pairs, using the nested tops
and bottoms, gives

$$
 H\cap N=F,\quad K_N=CW,\qquad
 B\cap D=A,\quad T=K_M W,\qquad
 B_i\cap N=F,\quad K_N=K_i W.
$$

For example $F\le H\cap N$ contains $W$, and $CW\le K_N$; after
replacement $H\cap N$ cannot exceed the greatest optimizer in $N$,
then its partner is $K_N$. In particular

$$
 q=[B:A]=[F:A]=[T:K_M]=[T:K_N]\in\{2,4\}.
$$

The abelian bottoms $T,K_M,K_N,K_i$ have equal square subgroups:
use the products with $W$, inclusion and isomorphism. Descent if
nontrivial shows all these **bottoms**, including $C$, are elementary
(not an assertion that the tops are elementary).

Any nonzero direction attained by $H$ has a lift in $H$ centralizing
$C$, thus of rank one on $K_N=CW$. Adjoining that lift to $F$
gives a group of order at least $2|F|$ centralizing an index-two
subgroup of $K_N$; maximality forces equality and optimality.
Thus $[B_i:F]=2$ on that line, hence on all lines by isomorphism.
As $B_i\le H$, we get

$$
 HN=P,\qquad B_i=H\cap G_i,\qquad [H:B]=[H:F]=4,\qquad
 [K_N:C]=[K_M:C]=4.
$$

Also $F\not\le D$, since otherwise $(F,K_N)$ would optimize in $D$.
As $H\le K$, $F$ maps onto the even line, $HM=K$, and
$[H\cap M:B]=2$. Put

$$
 Q=P/H\simeq N/F\simeq G_i/B_i,\qquad
 n=\log_2|Q|\ge1,\quad u=\dim R,\quad c=\dim C-u,\quad a=[A:T].
$$

## 2. A rank-two operator and a quotient endomorphism

Fix any kernel isomorphism $\alpha:M\to N$. Choose
$x\in(H\cap M)\setminus B$. It centralizes $C$, and

$$
 C_{K_M}(x)=C,\qquad E=[K_M,x]\le C,\qquad \dim E=2.
$$

Indeed a fixed space of index at most two in $K_M$ would give
an optimal or better pair with $\langle B,x\rangle>B$ in $M$.
Also $x^2\in B$, so the image of the difference lies in its kernel.
In particular $U\le C$. Since $HN=P$, $C^N=R$ and $C\cap W=R$.
For $t\in N$ mapping to a generator of $N/D$, $U$ is $P$-normal
and centralized by $K=HM$. Thus $(t-1)U$ is a plane in $R$, so
$u\ge2$. We have the common overgroup rule

$$
 L=[K_N,N]=[C,N]=[K_i,G_i].
$$

Indeed $K_i=C(W\cap K_i)$, with the second factor centralized by
$B_i$ and $N$; $G_i=NB_i$ and $H$ centralizes $C$.
Consequently $[K_M,M]\ne L$, or there is descent.

On $Q=N/F$ define $f$ by $gF\mapsto\alpha^{-1}(g)H$.
Its kernel has order two, generated by $\xi=\alpha(x)F$,
and its image $Q_0=K/H$ has index two. On $V_0=K_N$ the $Q$-action
is faithful by CD duality. Write

$$
 V_0=C\oplus W_0,\qquad W_0\text{ a two-dimensional trivial
 complement from }W,\qquad \alpha(C)=V_0^\xi .
$$

On $C$, $\alpha$ intertwines the action via $f$ with the action on
$V_0^\xi$. In particular, for $S\le Q$,

$$
 \alpha([C,f(S)])=[V_0^\xi,S],\qquad
 c(f(S))=c(S\langle\xi\rangle)-2,\quad
 c(S)=\operatorname{codim}_C C^S.
$$

The latter follows by taking fixed spaces in the intertwining
isomorphism. In particular $c(Q)=c$, and
$c(\ker f^j)=2j$ as long as the kernels strictly increase up to
that step (then $f(\ker f^j)=\ker f^{j-1}$ by orders).
Also $c(S)>\log_2|S|$ for $S\ne1$: its preimage in $P$ strictly
contains $H$ and centralizes $C^S$, so equality or better is impossible.
Finally

$$
 |P|=2^{u+c+n}(4q)^2 a. \tag{1}
$$

Indeed $[H:A]=[T:C]=4q$.

### Excluded quotient branches

* If $S\ne1$ is characteristic in $Q$ and $f(S)=S$, then
  $\alpha([C,S])=[V_0^\xi,S]\le[V_0,S]=[C,S]$, hence equality.
  This nonzero subgroup is intrinsic in each $G_i$: take the
  commutator of $K_i$ with the preimage of $S$ in $G_i/B_i$,
  using the same central factor argument as for $L$. Here a
  characteristic subgroup of the abstract $Q$ can be transported
  along any identification with the quotient. Descent is impossible.
  In particular every nontrivial fully invariant subgroup of $Q$
  contains $\xi$. Taking $\Phi(Q)$ shows **either $Q$ is elementary
  abelian or $\xi\in\Phi(Q)$**.
* If $q=2$, then $H\cap D=A$, and $D B/B$ has index two in
  $M/B$ and misses $xB$. Thus $\xi\notin\Phi(Q)$: **$Q$ is
  elementary abelian**. Also $\Phi(M)\le B\cap D=A$ whereas
  $\Phi(N)\not\le A$, so $\alpha(A)\ne A$ and $\alpha(T)\ne T$
  by centralizer duality. And $N'\le F\cap D=A$, so $N/A$ is
  abelian and every odd element of $N$ squares into $F\setminus A$.
* In fact **no nontrivial fully invariant cyclic subgroup of $Q$
  can have order $\ge4$**. Here are details. The action of $P$ on
  $K_M/C$ factors through $Q$: $H\cap M$ acts trivially by the
  computation for $x$, but we also need the even lift. For $q=4$
  choose $x\in(F\cap D)\setminus A$ (index two over $A$); it lies
  outside $B$. The quotient $F/A$ is elementary: if cyclic, the
  generator on $T$ would have the same fixed space $K_N$ as its
  square $xA$, since $T=K_MW$ and $C_{K_M}(x)=C$. This contradicts
  strict growth of the kernel on squaring a nonzero nilpotent
  difference. Now $F$ commutes with $x$ on $K_M$ and fixes $C$
  pointwise, hence acts trivially on $K_M/C$ by the injection
  $x-1:K_M/C\to C$. Also $H=BF$ by orders. The case $q=2$ is
  already elementary and needs no such argument.

  Suppose $S=\langle g\rangle$ is fully invariant of order $2^j$,
  $j\ge2$. Then $f(g)$ generates $S^2$ because $\xi\in S$.
  Write $h=2^{j-1}$ and $J=g-1$ on $V_0$. The rank of
  $J^h=\xi-1$ is two. Since $f(g)$ is a square, it acts trivially
  on the two-space $K_M/C$ (a 2-element of $\mathrm{GL}_2(2)$
  squares to one). Transport gives $JV_0\le V_0^\xi$,
  so $J^{h+1}=0$. Thus exactly two blocks have length $h+1$.
  By intertwining, the nilpotency lengths of $J|_{V_0^\xi}$
  and $J^2|_C$ agree (an odd power of $g^2$ gives the same
  filtration). These lengths are $h$ and $\lceil(h+1)/2\rceil$.
  Thus $h=2$. Now $J(V_0^\xi)$ contains $J^2 V_0$ and has its
  same dimension by intertwining. It follows that
  $\alpha([C,S^2])=[C,S^2]$, giving descent by the same intrinsic
  overgroup rule. In particular **cyclic $Q$ forces $|Q|=2$**.

## 3. The line case $q=2$: transport of $T$

Put $T_N=\alpha(T)$, $T_M=\alpha^{-1}(T)$. Both are elementary
abelian; they are normal in their respective kernels. Their
centralizers there are $\alpha(A)$ and $\alpha^{-1}(A)$ by CD
duality. Now $[T,B]=Z$ and $[T,F]=Z_1$ is a line in $R$:
the latter follows from $[F:A]=[T:K_N]=2$, centralization by
$A$ and of $K_N$, and normality in $P$. In particular
$[T_N,F]=\alpha(Z)$ and $[T_M,B]=\alpha^{-1}(Z_1)$.

### 3a. Noncommuting transport with odd image is impossible

Suppose $[T,T_N]\ne1$ (equivalently $[T,T_M]\ne1$) and
$\alpha(x)$ is odd, i.e. $\xi\notin Q_0$. Choose
$m\in T_M\setminus A,\ h\in T_N\setminus A$; then
$B=A\langle m\rangle,\ F=A\langle h\rangle$.
The nonzero commutator $[T,T_N]$ gives $\alpha(Z)=Z_1$.
In particular $[m,A]\le Z,\ [h,A]\le Z_1$. Also
$A'=\alpha(A')$: the distinct index-two subgroups $A,\alpha(A)$
of $F$ are each generated by their intersection and their respective
central subgroups $T,T_N$ (neither lies in the opposite subgroup).

Write $B_0=\langle A,m,h\rangle$ for the CD top on the $m$-line.
Here $[m,h]$ centralizes $A$ since $m,h$ act there by central
differences fixed by both, so $[m,h]\in T$; the two involutions
invert this elementary commutator, hence centralize it.
Thus $\gamma_3(B_0)=\gamma_3(A)=\gamma_3(B)=\gamma_3(F)$,
and all $B_i$ have that third term by isomorphism and inclusion
of $F$. Descent forces it trivial. All $B_i$ have elementary
centre, so now $\Phi(B_i)\le K_i$ (in class two,
$[g^2,j]=[g,j]^2=1$). Hence $\Phi(A)\le C$ since the $B_i$
generate $H$. Also $[A,x]\le C$: it is central in $B_x$ and
in $B_{mx}$ since $[A,m]\le Z$. Thus $A/C$ is central elementary
in $H/C$.

Since $\alpha(x)^2\in F\setminus A$, $x^2$ acts nontrivially on
$T_M$, hence $[m,x^2]\ne1$ ($K_M$ is fixed). Therefore
$[m,x]\notin C$. Every $B_i\setminus F$ has an involution,
by isomorphism and the one in $B_0\setminus F$. On the $x$ and
$mx$ lines these must be in $xhA$ and $mxhA$ since the other
cosets map by $\alpha$ to odd elements as $m\in B,\ A\le B$.
Squaring modulo $C$ gives

$$
 [x,h]\equiv x^2,\qquad [m,h]\equiv[m,x]\pmod C .
$$

Both commutators on the left are nonzero modulo $C$; they are
independent since they lie in distinct $K_i/C$ (the distinct
fixed lines on $W/R$).

Take $t=\alpha(x)$. For $v=x,m$ put $b_v=[v,t]\in H\cap D=A$.
As $h\in t^2 A$ and $[A,v]\le C$,

$$
 [v,h]\equiv [v,t^2]=b_v b_v^t\equiv[b_v,t]\pmod C .
$$

In particular $[m,b_x b_x^t]\ne1$. But $m^t\equiv m\bmod A$
and $[m,b_x]\in Z$ is central in $P$; reducing modulo $A'$
would make $[m,b_x^t]=[m,b_x]$. Thus $Z\le A'$ and
$Z_1\le A'$ by transport. Now $B_0'=A'\langle[m,h]\rangle$,
so $[B_x':A']=2$ and $B_x'\cap C=A'$ by $[x,h]\notin C$.
Consequently $[A,x]\le A'$. Transport gives
$[\alpha(A),t]\le A'$. This is impossible: the map
$a\mapsto[a,t]\bmod C$ on $A$ is a homomorphism since $A/C$
is abelian; its kernel contains $A\cap\alpha(A)$ of index two,
yet its image contains the two independent vectors just found.

### 3b. If $q=2$ and $A=T$, then $E\le R$ and $u\ge3$

Here $T_N\ne T$ forces noncommuting transport. Keep $m,h$ as in
3a; the class-two argument there used no oddness assumption.
For $v=m,x,mx$ set $s_v=[v,h]$. Each $s_v\in K_v$, with the
subscript denoting the line of $v$. For any odd $t\in N$,
$b=[x,t]\in A=T$ and $h\in t^2 A$. The elements $[x,h]$ and
$b b^t$ differ by a factor in $C$. Since $m^t\in mA$, $A$ is
abelian and $[m,A]\le Z$, we have $[m,b b^t]=1$.
Hence $s_x\in C$: it belongs to $K_x$ and is fixed by $m$,
and $H$ is generated by $B_x$ and $m$. Modulo $C$, $s_{mx}$
is the product of $s_m,s_x$ since $A/C$ is central in $H/C$.
The distinct lines $K_m/C,K_{mx}/C$ therefore give
$s_m,s_{mx}\in C$ too.

Now $[T,M]=[K_M,M]$ since $Z\le E$ (use $K_M\cap W$ as below),
so $[h,N]\le[T_N,N]=L\le C$. For $n_0\in N$, conjugating $s_v$
by $n_0$ replaces $v$ by an element of $vA$ and $h$ by an element
of $hC$. Thus $[s_v,N]\le Z_1$. Also $[E,N]\le Z$, since
$E$ is a normal plane containing $Z$ ($xB$ generates the normal
order-two subgroup $(H\cap M)/B$).

Suppose $[E,N]=Z$. The three intrinsic groups $[B_i',G_i]$ have
the same order. For $m$ this group is $[s_m,N]\le Z_1$; for
$x,mx$ it contains $Z$ since $[K_M,x]=[K_M,mx]=E$.
Here $K_M\le T=A$ lies in every $B_i$. Thus the latter two groups
are $Z$, and the first is $Z_1$. If $Z_1=Z$ this descends, since
$\alpha(Z)=Z_1$. Otherwise $[s_x,N]=[s_{mx},N]=1$, forcing
$[s_m,N]=1$ as $s_{mx}=s_x s_m$ (the $s_v$ lie in $C$), again
impossible. Hence $E\le R$. If $u=2$ then $E=R$ and
$\alpha(E)\le W\cap L\le R$, so $\alpha(R)=R$. In this case
$R\le L$ by the plane $(t-1)U$, and
$L\cap Z(G_i)=R$ since $L\le C$ and $G_i\ge N$.
This descends by an intrinsic overgroup rule.

### 3c. Commuting transport with $|Q|=2$: the two intersections

Assume $|Q|=2$, with no restriction on $u$. Noncommuting transport is
excluded by 3a. Thus $T_N,T_M\le A$. We show $a\ge16$ in 3c–3d.
Here $H=K$, $D=A$, $C=U$ by $C^M=U$ and $M\le H$,
$L=[C,N]\le R$, and $[K_M,M]=E\ne L$. The plane $E$ contains
$Z$ because $K_M\cap W$ is a hyperplane of $W$ on which $x$
acts nontrivially. Also $[T,M]=E$ by $T=K_M W$.

Neither $T_M$ nor $T_N$ equals $T$: otherwise $\alpha(A)=A$
by centralizers, contradicting the different quotients $M/A,N/A$.
They project to order-two subgroups of $A/T$ by
$[T_M:K_M]=[T_N:K_N]=2$.
As in 3a, $x^2$ acts nontrivially on $T_M$. Choose an odd
$t\in N$ and put $h=t^2$. Then $h\in\alpha(A)$ since
$\Phi(M)\le A$. Consider the two maximal subgroups

$$
 J_M=A\cap\alpha^{-1}(A)=C_A(T_M),\qquad
 J_N=A\cap\alpha(A)=C_A(T_N).
$$

They have index two by $[B:A]=[F:A]=2$, and are normal in $M,N$
respectively. They are **distinct**. Otherwise their common value
$J$ is normal in $P$, and $A/J$ is central in $P/J$.
Now $h^2\in J_N$, $x^2\notin J_M$, and $[x,h]\in J$ by
$[x,t]\in A$. An involution in $G_x\setminus N$ would have to
lie in $xhA$ (it is even and $xA$ has odd image under $\alpha$),
yet the square of every element there is $x^2$ modulo $J$.

In particular $a\ne8$. Otherwise $J_M$ contains the central
subgroup $T T_M$ with index two, so is abelian, and similarly
$J_N$ is abelian. Their intersection centralizes both, hence is
in $T$, contradicting its index four in $A$.

### 3d. Excluding $a=4$ when $|Q|=2$

Retain the notation of 3c. If $a=4$, then $A/T$ is a plane,
$A'$ has order two, and $h^2\in\alpha(\Phi(A))\le T_N$
because $\Phi(A)\le T$.

Conjugation by $x$ fixes the line of $T_M$ and the independent
vector $x^2T$, so acts trivially on $A/T$. Also $h$ acts trivially
there, and the image of $t-1$ there lies in the projected line
$T_N T/T$. An involution in $G_x\setminus N$
must lie in $xhA$ (it is even and $xA$ has odd image under
$\alpha$). Squaring modulo $T$ shows $x^2\in T_N T$, since
$[x,h]\equiv(t-1)[x,t]\bmod T$. Hence the two lines are distinct.
Choose $a_1\in T_M\setminus T,\ b_1\in T_N\setminus T$.
Then $A=\langle T,a_1,b_1\rangle$ and $\Phi(A)=A'$ as these
generators are involutions. We have

$$
 A'=[T_M,A]=[T_N,A]=\alpha^{-1}(Z_1)=\alpha(Z).
$$

In particular $A'\le R$ by normality, and $h^2\in Z_1$.

Choose $m\in B\setminus A$. We have $[a_1,x]\in K_M\setminus C$:
membership holds by normality of $T_M$ and its index-two bottom
$K_M$, and $[a_1,x^2]\ne1$. In fact this last commutator generates
$A'$ and belongs to $E$ since $[a_1,x]$ is elementary and
$[a_1,x^2]=[[a_1,x],x]$. Further $[a_1,m]\in A'$ and $m$
centralizes $K_M$, so $r_0=[m,x]\in A$ centralizes $a_1$, i.e.
$r_0\in\langle a_1\rangle T$. Now $[m,x^2]\in T$ as $x$ acts
trivially on $A/T$. Since $x^2\in b_1T$, $m$ also acts trivially
on $A/T$. An involution on the $mx$ line must lie in $mxhA$.
As above this implies $(mx)^2\in\langle b_1\rangle T$.
To show $m^2\in T$ without assuming an involutory lift in $mA$, note
that $[m,b_1]\in T$ and $[m,a_1]\in A'$. Thus $B'$ is generated by
$Z,A'$ and $[m,b_1]$. The element $[m,b_1]$ belongs to $K_M$:
indeed $b_1\in x^2T$ and $[m,x^2]=r_0 r_0^x$ belongs to $K_M$
since $r_0\in T_M T$, $[T_M,x]\le K_M$, $[T,x]\le C$,
and $A'\le K_M$. So $B$ has class at most two, with elementary
centre $K_M$, proving $m^2\in K_M\le T$.
It follows that $r_0\in T$, hence $M'\le T$ and $N'\le T_N$.

Write $b=[x,t]\in A$. From the involution in $xhA$ we now have
$[x,h]\equiv b_1\bmod T$ because $h^2\in Z_1$. Thus
$(t-1)(bT)\ne0$ on $A/T$, meaning $b\in a_1\langle b_1\rangle T$.
As $[b_1,x]\in E$ (use $b_1\in x^2T$), we get
$[x^2,t]=b^x b\notin C$. But $[T_N,N]=\alpha(E)=L\le R$ and
$[K_N,N]=L$. Write $x^2=b_1 k$ with $k\in T$. We must have
$[k,t]\notin C$, so $k\notin C_T(h)=K_N$ and $[x^2,h]\ne1$
since $[b_1,h]=1$.

Moreover $T=K_M W$, so $t$ acts nontrivially on $K_M/C$. The
isomorphism $x-1:K_M/C\to E$ is $t$-equivariant, since
$x^t\in x B$ and $B$ fixes $K_M$ pointwise. Hence $E\cap R$ is
a line. Both $Z$ and $A'$ lie in it, so $Z=A'=Z_1$ and
$\alpha(Z)=Z$.

Finally $B_i=\langle A,v,h\rangle$ with $v=m,x,mx$.
We check $\gamma_3(B_i)\le Z$ for each. We have $[A,h]\le R$
since $[A,t]\le T_N$, $[T_N,t]\le R$, $\Phi(A)=Z$.
Also $[A,v]\le T$, $[T,h]\le Z$ and $[[d,v],v]\in Z$ for
each $d\in A$ by $v^2\in A$, $T^2=1$. For
$s_v=[v,h]=[v,t][v,t]^t\in T_N$
use $[v,t]\in A$, $N'\le T_N$ and $\Phi(A)=Z$. This element
centralizes $h$, commutes with $A$ modulo $Z$, and
$[s_v,v]=[v^2,h]$ belongs to $Z$ since $v^2\in\langle b_1\rangle T$.
These checks suffice by taking the class-two quotient modulo $Z$.
On the $x$ line $[s_x,x]\ne1$, so all three third terms equal
$Z$. Descent by $Z$ is a contradiction.

## 4. The plane case at the lower edge

Suppose $q=4$, $A=T$. Then $Q$ is elementary. Indeed
$M/T=(D/T)\times(B/T)$ by the normal complementary factors,
and $B/T\simeq V$. If $\Phi(Q)\ne1$, section 2 gives
$xT\in\Phi(D/T)$ via $D/T\simeq M/B$. Thus a lift of $xT$ lies
in $\Phi(D)\cap F\le\Phi(N)\cap F\le\alpha(T)$; the last
inclusion follows from $\Phi(M)\cap B\le T$. Such a lift acts
with rank two on $T$, impossible since
$[\alpha(T),F]=\alpha([T,B])=\alpha(Z)$.

Now assume also $|Q|=2$. Then $H=K$, $C=U$,
$L\le R$ and $E\ne L$ as above (here use $M=\langle B,x\rangle$).
We will exclude $E\not\le R$, which in particular excludes $u=2$
since then $L=R$. Assume $E\not\le R$.
We have $D/T=\langle xT\rangle$, $M/T$ elementary by the
normal complementary factors $D/T,B/T$, and $N/T$ abelian
since it has a normal subgroup $D/T$ of order two with cyclic
quotient. Also $P/T$ is abelian as $[B,N]\le B\cap N=T$.

Take generators $m_1,m_2$ of $B$ modulo $T$ and set
$v=[m_1,m_2]$. Since $[T,B]=Z$, $B'=\langle Z,v\rangle$ has
order at most four. But $F'\ge E$ so $F'=E$ and $B'$ has order
four. As $E\le C$, $F$ and $B$ have class two. For $t$ odd
in $N$, $[E,t]\ne1$ (else $E\le R$), hence $[B',M]\ne1$.
Thus $[v,x]\ne1$ and lies in $Z$ since $x$ conjugates the
$m_i$ into $m_i T$ and $[T,B]=Z$. It also lies in $E$ since
$T=K_M W$ and $x$ centralizes $W$. In particular $E^t=Z$.

Now $h=t^2\in\alpha(T)$ since $\Phi(M)\le T$. Therefore
$[h,F]\le\alpha(Z)$. It acts nontrivially on $T$ by
$C_N(T)=T$; its rank-one image is $t$-invariant inside $E$,
so $[h,F]=[h,T]=Z=\alpha(Z)$.

On the line of $m\in B\setminus T$, write $r=[x,m],s=[t,m]$
in $T$, $X=x-1$, $J=t-1$ on $T$. We have

$$
 Xr\in Z,\qquad Jr+Xs\in Z,\qquad [h,m]=Js .
$$

The first is $[x^2,m]\in Z$; for the second, compare
$[x^m,t^m]=[xr,ts]$ with $[x,t]^m$ modulo $Z$, using $T$
abelian and $[T,m]\le Z$. Thus $XJs=JXs\in Z$, as $Xs\in E$.
The top $B_i=\langle T,x,h,m\rangle$ has derived group generated
by $E,r,Js$ (these already commute modulo $Z$ with the generators:
use $[T,h]=[T,m]=Z$ and $E\le C$). Thus $\gamma_3(B_i)\le Z$.
If any is nontrivial all equal $Z$, giving descent. Otherwise
$XJs=0$ on every line, so $Xs\in E^t=Z$ and $Jr\in Z$. Also
$J^2s\in Z$. As $G_i=\langle B_i,t\rangle$ and $[E,t]=Z$,
now $[B_i',G_i]=Z$ on all lines. This again descends.

### 4a. The remaining central plane requires $u\ge4$

Keep $q=4$, $A=T$, $|Q|=2$, but now $E\le R$. We give details
since $E=L$ is *not* available. Retain $v,r,s,h,X,J$ from section 4,
using additive notation on $T$; denote the nonzero vector of $Z$
by $z$. As before $F'=E$, $B'=\langle z,v\rangle$ and
$[h,T]=[h,F]=\alpha(Z)$ is a line, say $\langle p\rangle$.
The map $X:K_M/C\to E$ is $t$-equivariant, so now $J(T)\le C$
by $T=K_M W$. Consequently $p\in J(C)=L$. The distinct planes
$E,L$ meet in exactly $\langle p\rangle$, whence $z\in E$
by $\alpha(E)=L$. Also $v\in C$: it centralizes $B$ and
$[B',M]=1$ by transport of $[F',N]=1$.

The identities of section 4 still apply. They give $Jr\in E$
and $XJs=0$. Moreover $J^2r=0$ since $E\le R$. Thus for each
line $B_i'$ is generated by $E,r,Js$, since $z\in E$ and
$[h,x]\in\langle p\rangle$; $Js\in C$ and $r$ commutes with
$B_i$ modulo $\langle z\rangle$. In particular
$\gamma_3(B_i)\le\langle z\rangle$.

If $z=p$, nontrivial third terms descend. If all are trivial,
$Xr=0$, so $r\in K_N=C_T(x)$ and $Jr\in E\cap L=\langle z\rangle$.
Hence $[B_i',G_i]\le\langle z\rangle$, again giving descent if
nontrivial. If these too are trivial, then
$\gamma_3(G_i)=\langle z,Js\rangle$ for each $i$. Indeed in addition
to $B_i'$ the derived group is normally generated by $JT$, $s$
and $k=[x,t]$. The first lies in $C$, with $J^2T=\langle z\rangle$;
for $s$ use $J^2s=0$, $Xs\in Z$ (since $Jr=0$)
and $[T,m]\le Z$. Finally $k\in T\cap\alpha(T)$ by
$N'\le\alpha(T)$; thus $Xk\in Z$ and $Jk=[x,h]\in Z$.
These checks give the upper inclusion since $Js$ is central,
and both generators are triple commutators. Choose the lifts
$m_1,m_2,m_1m_2$; the three $Js$ sum to zero by the commutator
identity, as $[T,B]\le Z$ is killed by $J$. All lie in
$JT\cap R$, whose quotient by $L$ has dimension at most one:
$J(K_N)=L$, $[T:K_N]=4$, and $J$ has rank one on $JT$.
Thus on at least one line $\gamma_3(G_i)\le L$, hence on all
by the intrinsic description of $L$. Now $L/Z$ is a line, so
on at least one line $Js\in Z$. All third terms therefore equal
$Z$, again giving descent.

Suppose $z\ne p$. Then $z\notin L$. Comparing $v^t$ to $v$ using
$m_i^t\in m_iT$ gives $Jv\in Z\cap L=0$. Hence
$B'=\langle z,v\rangle\le R$, and $B'\cap E=\langle z\rangle$
by transport. If $u=3$ this gives
$R=B'+E=E+L$ and $\alpha(R)=R$. It remains to recover $R$
intrinsically in the overgroups.

If the third terms of the $B_i$ are nontrivial, $r$ is not
central in $B_i$, so $B_i'\cap Z(G_i)$ is between $E$ and $R$:
only combinations of $E,Js$ can occur, and $C\cap Z(G_i)=R$.
Multiplication by $L$ now recovers $R$. Otherwise use the
alternating commutator form on $B_i/K_i$, a six-space. The
intersection of the kernels of all linear functionals on $B_i'$
whose scalar commutator form has rank at most two is **$E$**.
Here is the computation. The plane $K_M/C$ has representatives
$y_0,y_1$ with $Xy_0=p$, $Xy_1=z$. Then $[y_0,h]=1$:
$\alpha(T)\cap T$ has index two over $K_N$ (the projection of
$\alpha(T)$ into $F/T$ contains $hT$ but cannot contain $xT$ by
its rank two). On this intersection $X$ has image in
$\langle p\rangle$ since $[\alpha(T),F]=\langle p\rangle$.
So $y_0$ differs from such an element by a member of $K_N$.
Consequently $[y_1,h]=p$. Complete the basis with $w\in W$
moved by $m$, and $x,h,m$. A functional nonzero on $p$ gives
rank at least four already on $x,h,y_0,y_1$. For a functional
killing $p$ but not $z$, use $x,y_1,m,w$: the two nonzero
pairings $x,y_1$ and $m,w$ give rank four regardless of $r$.
When both $p,z$ are killed, only the pairs $m,x$ and $m,h$
can contribute, giving rank at most two. This proves the
intrinsic description and recovers $R=E+L$ as required.

## 5. Residual split and checks

Here is an exhaustive **open remainder**, not an existence assertion:

1. $q=2$, $Q$ elementary, $[T,T_N]=1$. Then $a\ge4$ (the
   distinct $T,T_N$ lie in $A$ and a nonabelian group cannot have
   cyclic quotient by its centre). If $n=1$, then $a\ge16$
   and the two intersections in 3c are distinct.
2. $q=2$, $Q$ elementary, $[T,T_N]\ne1$, $\xi\in Q_0$.
   Then $n\ge2$, $c\ge4$ by the kernel recursion. If $a=1$
   then $E\le R$ and $u\ge3$.
3. $q=4$, $Q$ elementary or noncyclic with $\xi$ in every nontrivial
   fully invariant subgroup and no fully invariant cyclic subgroup
   of order at least four. If $a=1$ then $Q$ is elementary, and
   if also $n=1$ then $E\le R$ and $u\ge4$.

In bullet 1, $n=1$ gives exponent at least $2+2+1+6+4=15$ in
(1), and $n\ge2$ gives at least $2+3+2+6+2=15$.
In bullet 2 even $a=1$ gives at least $3+4+2+6=15$.
In bullet 3 use $c\ge n+1$, $u\ge2$, and $a=1$ or $a\ge4$:
if $n\ge2$ the exponent is at least $2+3+2+8=15$; if $n=1$
use $u+\log_2 a\ge4$. This proves the stated order bound without using an
order-dependent exclusion. It is important not to replace
$H\cap M$ by $B$ or to treat $H$ as a smaller witness.

`leaf_O2_check.g` tests the CD and operator calculations on split
local groups, not witnesses. Their elementary normal base $T$
and small abelian acting group allow an independent CD computation
by enumerating subgroups of the acting group (see the script).
Both examples have $|Q|=2$, $u=2$. For $q=2,4$ respectively GAP
gave $(|P|,|T|,|C|)=(2048,128,16),(8192,256,16)$; the rank-two
fixed-space, CD, and common-overgroup commutator tests passed.
Both have $|M'|=4,|N'|=8$, so they do not test the full
isomorphism-dependent contradictions. A third, nonsplit group
of order 8192 tests section 4 with $E\not\le R$: GAP checked an
explicit $B\simeq F$ carrying $Z$ to itself, and the three pairs
$(|\gamma_3(B_i)|,|[B_i',G_i]|)$ were $(1,2),(1,2),(2,2)$.
Thus it fails overgroup isomorphism as expected. The index-eight
check in 3c had 59 groups of orders 16–64 with elementary centre
and central quotient of order eight; 49 had one abelian maximal,
none had two. All 32 scalar choices in the alternating-form test
of 4a passed. The separate cyclic Jordan
check (cyclic $Q$ of orders 2 through 64, ignoring trivial blocks)
left only two blocks of size 2 at order 2 and two of size 3 at
order 4 before the final descent. No exhaustive witness search is
claimed.
