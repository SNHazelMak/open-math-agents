# O7 — two coupled Chermak–Delgado deficits

**Status: partial reduction, not a contradiction.** The ambient ratio-two branch forces *all five* kernel/overgroup CD tops to be the groups themselves. The other branch either has the same property or forces a second ratio four, with a prescribed optimal abelian subgroup and a prescribed projection onto the even part of $P/D$. The latter double-four branch requires order at least $16384$. A second-centre obstruction applies to all branches.

## Hypotheses and uniformity

Use `Skeleton.lean`, `leaf_O7`: a minimum witness with $P=MN$, $D=M\cap N$, $W\le D$, $H_M\not\le D$, $r=d=s=1$, $b=2$, and `Common`. As in the blueprint let $B(X)=\Omega_1 Z(X)$, $R=B(P)$, $U=B(M)$, $W=B(N)$ and $S=B(D)$. Write $\pi:P\to P/M=C_4$ and $\nu:P\to P/N=V=C_2^2$. Together these identify $P/D$ with $C_4\times V$. The three lines of $V$ give the $G_i$.

Here are the inputs that deal with the max encoding in `review_L1.md`. By the faithful-action result c2/test2 H2.5, $C_P(D)\le N$, so $Z(M)\le D$, and $B(G_i)=C_W(G_i)$. Thus the fixed-space indices are uniform by the overgroup isomorphisms, and all are two, not just the largest. We have $R=U\cap W$, $[U:R]=[W:R]=2$ and $S=UW$. Fix $u\in U\setminus R$, $w\in W\setminus R$, and $t\in N$ with $\pi(t)$ a generator. Normality and the order-two quotients show that

$$
[u,g]=z^{\pi(g)\bmod 2},\qquad [w,g]=z_{\nu(g)}
$$

for $z=[u,t]\ne1$ and an injective homomorphism $v\mapsto z_v$ from $V$ into $R$. Indeed the commutators land in the pointwise fixed $R$, and every direction moves $w$. No relation between $z$ and the plane of the $z_v$ is assumed.

For $X$ let $m(X)$ be the maximum of $|A||B|$ for commuting pairs in $X$, with greatest and least optimal coordinates $H_X,K_X$. They are characteristic and mutual centralizers, $K_X=Z(H_X)$. We use the elementary product argument of c4/test1 H2.1: the pairs

$$
(\langle A,C\rangle,B\cap E),\qquad (A\cap C,\langle B,E\rangle)
$$

commute if $(A,B),(C,E)$ do, and the product of their weights is at least the product of the input weights. This proves the extremal assertions by applying it to optimal pairs and using full centralizers.

Set $m=m(M)=m(N)$, $h=|H_M|=|H_N|$, $k=|K_M|=|K_N|$. Intersecting a commuting pair in $G_i$ with $N$ on both sides and adjoining $W$ on both sides does not decrease its weight: a factor two lost on one side forces a gain of at least two on the other, which must miss $w$. Thus $m(G_i)=m$, so $H_N\le H_{G_i}$ and $K_{G_i}\le K_N$. Applying the replacement to these latter extrema gives

$$
H_{G_i}\cap N=H_N,\qquad K_{G_i}W=K_N.
$$

In particular the three indices defining $b$ are equal by isomorphism, hence all two. Put $C=K_{G_i}$, independent of $i$ by `Common`. Then $K_N=C\times\langle w\rangle$ and $|C|=k/2$. Also

$$
L=C_P(C),\qquad L\cap G_i=H_{G_i},\quad L\cap N=H_N,\quad |L|=4h,\quad \nu(L)=V.
$$

Here we used mutual centralizers and $[N,W]=1$.

## A second-centre obstruction independent of the CD split

For $X=M,N$ let $A_X$ be the preimage of $\Omega_1 Z(X/B(X))$. Set $e=\dim A_M/U=\dim A_N/W$. Then $e\ge2$. Moreover, if $e=2$, **every** kernel isomorphism $f:M\to N$ satisfies

$$
f(Z)\le R,\qquad z\in f(R),\qquad Z=[w,M]=\langle z_v:v\in V\rangle.
$$

In particular for $\dim R=2$ we must have $e\ge3$, since otherwise $f(R)=R$ and $R=B(G_i)$ descends. For $\dim R=3$ and $e=2$, $f(Z)=R\cap f(R)$ is a plane containing $z$ (the equality uses $f(R)\ne R$ by descent).

To see this, put $x=f^{-1}(u)$ and $y=f(w)$. The vectors $wU,xU$ in $A_M/U$ have commutator images of ranks two and one, respectively, so are independent. Assume they span. The involution $x\notin S$ cannot centralize $D$, since $C_M(D)=Z(D)$ by c2 H2.5. Thus $[x,D]=[x,M]=\ell:=\langle f^{-1}(z)\rangle$. As $S\le A_M$ is normal of index two, $x^t\in xS$ and $[x,D]^t=[x,D]$ since $S$ centralizes $D$. It follows that $\ell\le R$. Also

$$
[wx,M]=Z\ell:
$$

the image contains $\ell$ by restriction to $D$, and multiplying the values by those of $x$ gives the full plane from $w$.

Suppose $Y:=f(Z)=[y,N]\not\le R$. Since $Y$ is a plane in $W$, $Y\cap R$ is a line. Conjugating a vector outside $R$ adds any prescribed $z_v$, so some $g\in P$ has $Y^g\ne Y$. But $S$ is also normal of index two in $A_N$, so $y^g\in yS$. Therefore $[y,D]=[y^g,D]\le Y\cap Y^g=Y\cap R$ and $Y^g\le Y\langle z\rangle$, forcing $z\notin Y$. Now $[yu,N]$ has rank at most two: its restriction to $D$ has rank at most one, and adjoining $t$ adds at most one. Yet $[yu,N]=f([wx,M])=Y\langle z\rangle$ has rank three. This proves the obstruction.

## Two elementary estimates

**Double deficit.** If $Y\le X$ and $K_X\not\le Y$, then $4m(Y)\le m(X)$. Combine an optimal pair of $Y$ with $(H_X,K_X)$ by the product argument. Both outputs have a coordinate contained in $Y$, hence neither optimizes in $X$: every optimal coordinate must contain $K_X$. Both weights are at most $m(X)/2$ since all orders are powers of two. If equality holds, *both* outputs have weight exactly $m(X)/2$. This does not assert that $H_Y\le H_X$.

**Cyclic projection.** For $X=N$ or $P$, $|\pi(K_X)|\le2$. Otherwise choose $a\in K_X$ with odd projection. Write $A=H_X\cap M,\ T=K_X\cap M$. Neither contains $u$ since $a$ moves $u$. But $a^2$ fixes $u$, so $(\langle A,u,a^2\rangle,\langle T,u,a^2\rangle)$ commutes and has weight $16|A||T|=m(X)$. Its two coordinates miss $a$, impossible. Moreover if $|\pi(K_X)|=2$, then

$$
m(X)\le4m(X\cap M).
$$

For $|\pi(H_X)|=2$ just intersect both coordinates with $M$. For $|\pi(H_X)|=4$, $u$ centralizes $K_X$ so belongs to $A$, but not to $T$ as $H_X$ moves it. Use $(A,TU)$, of weight $m(X)/4$ in $X\cap M$. With the double deficit this gives equality and the indicated pairs optimize.

## The split

Write $\lambda=m(P)/m$, $\delta=m/m(D)$, $j=|\pi(H_N)|$ and $a=|\pi(K_N)|=|\pi(C)|$. The pair $(L,C)$ gives $\lambda\ge2$, while intersecting an ambient optimal pair with one $G_i$ gives $\lambda\le4$. In fact:

* If $\lambda=2$, then $K_P\le M$ by double deficit. Also $K_P\le C$ by optimality of $(L,C)$, and $K_P=C$ since $K_{G_i}\le K_P$ once $(H_P\cap G_i,K_P)$ optimizes in $G_i$. Consequently $H_P=L$ and $a=1$.
* If $\lambda=4$, both coordinates of the ambient extremal pair must leave every $G_i$, and the intersections with each $G_i$ optimize there. Thus $\nu(K_P)=V$ and $C\le K_P$. In this case $|\pi(K_P)|=2$: projection four was excluded above, and if $K_P\le M$ then $(H_P\cap M,K_P)$ forces $|\pi(H_P)|=4$ and optimizes in $M$. But then $U\le K_P$, impossible as an odd element of $H_P$ moves $u$.

**Case I: $a=1$.** If $j\le2$ then $u\in K_N=C\langle w\rangle$. In fact $u\in C$: otherwise $[u,\ell]=[w,\ell]$ for all $\ell\in L$, impossible since the right side runs through a plane and the left through a line. Thus $\pi(L)$ is even. The pair $(L\cap M,C)$ in $M$ has weight at least $2h\cdot k/2=m$, yet its first coordinate is larger than $H_M$, impossible.

Hence $j=4$, $u\notin C$, and $(L\cap M,CU)$ is a commuting pair in $M$ of weight $h k=m$. Therefore

$$
L\cap M=H_M,\qquad K_M=C\times\langle u\rangle.
$$

Now $L$ itself with kernels $L\cap M,L\cap N$ is a witness: the projections have orders four with the right types, the kernels are isomorphic by characteristicity of CD tops, and its intermediate subgroups $L\cap G_i=H_{G_i}$ are likewise isomorphic. Thus $L=P$ by minimality. The powers $K_M^2=K_N^2=C^2$ give a common isomorphism-invariant value in $D$, so vanish by minimum-witness quotient descent. It follows that

$$
H_M=M,\qquad H_N=N,\qquad H_{G_i}=G_i,\qquad
K_M=U,\quad K_N=W,\quad C=R.
$$

Here $\delta\in\{1,2\}$ because $(D,S)$ has weight $m/2$. For $\delta=2$ it also gives $H_D=D$, $Z(D)=S$. For either value, $N_2=D\langle t^2\rangle=C_P(S)$, and $(N_2,S)$ optimizes in $N$ and every $G_i$ by orders. Thus $Z(N_2)=C_P(N_2)=S$ (a centralizer of $N_2$ centralizes $W$, so lies in $N$). In particular $C_P(D)=Z(D)$: an exterior centralizer must lie in $N_2\setminus D$ and would centralize $N_2$ since it generates it together with $D$.

Also $[Z(D):S]\le2$ by the weight of $(D,Z(D))$. In the strict case $\delta=1$, $H_D=D$, and $e\ge3$. Indeed take $y\in Z(D)\setminus S$; then $y^2\in S$, $[y,P]\le S$. For $g\in M\setminus D$, $g^2\in D$ gives $[y,g]^2[y,g,g]=1$, so $[y,g]$ is fixed by $g$ and lies in $U$. Thus $y\in A_M$. It is independent modulo $U$ of $w,x$ above: a representation involving $x$ would force $x\in D$, making $x,w,U$ commuting involutions and $y^2=1$, impossible.

### A further restriction in Case I at $\lambda=4$

In this subcase let $B=K_P$ and $E_0=R[B,P]\le B\cap D$. Then

$$
E_0/R\text{ is noncyclic},\qquad [P:H_P]=|B|/|U|\ge 8 .
$$

The size ratio need not be a subgroup index. Indeed $Z(P)=R$ since $Z(P)\le N$ and $Z(N)=W$. The ratio formula follows from $m(P)=4m=|P||U|$; the bound follows once we prove noncyclicity, since $\nu(B)=V$. Two facts will be used repeatedly:

* For each $g\in P$ the homomorphism $B\to B,\ x\mapsto[x,g]$ cannot have image of order two. Otherwise $(\langle H_P,g\rangle,C_B(g))$ reaches or exceeds the optimum outside the greatest optimal coordinate.
* Any $x\in B$ satisfying $[x,P]\le R$ belongs to $N$, by c3 H8.3. In particular such elements have index at least four in $B$.

The trivial quotient is thus impossible. Suppose first $E_0/R=\langle yR\rangle$ has order two. Write $[x,g]=y^{\rho_x(g)} r$ with $r\in R$ and $\rho_x(g)\in\mathbf F_2$. Since $P$ fixes $E_0/R$, the maps $\rho_x$ are characters varying linearly with $x$. Now $[x,g^2]=(y^2[y,g])^{\rho_x(g)}$ has image of order at most two as $x$ varies. Thus every square centralizes $B$, so the actions of any $g,h$ on $B$ commute. Expanding the two actions on $x$ gives

$$
[y,h]^{\rho_x(g)}=[y,g]^{\rho_x(h)} .
$$

Fix $h$ moving $y$ (it is not central). Every $x$ with $\rho_x(h)=0$ then satisfies $[x,P]\le R$, contradicting the second fact.

Suppose next $|E_0/R|=2^s$ with $s\ge2$, generated by $yR$. Write $y^g=y^{c_g}r_g$ with $c_g$ odd and $r_g\in R$. Then $y^{2^{s-1}}$ is central, forcing $y$ to have order exactly $2^{s+1}$. The residue $c_g\bmod 4$ defines a homomorphism to the two units modulo four.

For any $g$ in its kernel we claim $[B,g]\le R$. Otherwise the image modulo $R$ is generated by $y^{2^m}R$ with $0\le m<s$. Put $L_0=2^{s-m}$. For $[x,g]=y^a r$, the product of its first $L_0$ conjugates (starting at exponent zero) is

$$
[x,g^{L_0}]=y^{a(1+c_g+\dots+c_g^{L_0-1})}.
$$

Indeed $r^{L_0}=1$, and the parity of the exponent of $r_g$ is $a\binom{L_0}{2}\bmod2$, zero since $L_0$ is divisible by four or $a$ is even. The geometric sum has 2-adic valuation $s-m$: factor it into the $s-m$ factors $1+c_g^{2^i}$, each twice an odd number. As $2^m\mid a$ and exact valuation $m$ occurs, the image on $B$ has order exactly two, forbidden.

The kernel therefore cannot be all of $P$. Take $g$ outside it. Choose $x\in B\setminus N$ with $[x,g]\in R E_0^2$, possible since this condition cuts out a subgroup of index at most two. As $c_g-1$ is twice an odd number, $[y,g]R$ generates $R E_0^2/R$. After multiplying $x$ by a power of $y\in D$ we have $[x,g]\in R$. Together with the preceding kernel calculation this puts $x\in Z_2(P)\setminus N$, impossible.

## Case II: $a=2$

The two estimates give $\delta=4$, and we have $\lambda=4$ as well. Intersecting $(H_M,K_M)$ with each of the three $Y_i=M\cap G_i$ shows that $\nu(K_M)=V$: indeed $m(Y_i)=m(D)$ by the same replacement with $W$ as before, so both coordinates must leave every $Y_i$. Put

$$
J=H_N,\quad H=H_M,\quad K=K_M,\quad
F=H\cap D,\quad T=K\cap D,\quad A=J\cap D,\quad C_0=C\cap D.
$$

In particular $M=DK$, $H=FK$, $|T|=|C_0|=k/4$. For $v\ne0$ fix a lift $k_v\in K$ and put $H_v^*=H_{G_v}$. The following pairs optimize in $D$:

$$
(FW,TW),\qquad
\begin{cases}
(A,C_0 W)&j=2,\\
(A,C_0 W U)&j=4 .
\end{cases}
$$

The first follows since $F,T$ contain $R$ but miss $w$ (which moves $K$); the others are the cyclic projection calculation for $N$. For $j=2$ the argument with $u$ in Case I still gives $u\in C$ and $|\pi(L)|=2$; for $j=4$, $u\notin C$ and $|\pi(L)|=4$.

### A coupled optimal product in Case II

In fact

$$
[K,C]=1,\qquad X:=KC=K_P U,\qquad
C_P(X)=(H\cap L)C,\qquad
[H:H\cap L]=[C_0:T\cap C_0].
$$

To verify this, let $E=L\cap M$. The pair $(E,C_0 U)$ commutes in $M$ and has weight $m/2$: for $j=2$ the orders are $2h,k/4$, and for $j=4$ they are $h,k/2$. If $E\not\le H$, combine with $(H,K)$. The output with first coordinate $EH$ is strictly suboptimal by greatestness. Thus $(E\cap H,K C_0 U)$ must optimize, with equality of the product bounds. This gives $K\le E$ and

$$
[H:H\cap E]=[C_0 U:K\cap(C_0 U)]=[C_0:T\cap C_0].
$$

If $E\le H$, necessarily $E=H$ and $C_0 U\le K$ by centralizers, giving the same conclusions. Write the common index as $p$. Then $X=KC$ is abelian of order $2kp$ and $(H\cap E)C$ centralizes it and has size at least $2h/p$ because $C$ projects onto the even line. This attains the ambient optimum $4m$, proving the asserted centralizer formula and $K_P\le X$. Conversely $C\le K_P$ by the line intersections. Applying the cyclic projection calculation to $P$ gives $K\le(K_P\cap M)U$. Thus $X=K_P U$.

In particular $|\pi(H_P)|=2$ gives $X=K_P$; for $|\pi(H_P)|=4$ it gives $[X:K_P]=2$ since $u$ is moved. The projection of $K_P$ onto $P/D$ is the entire $2C_4\times V$: $C\le K_P$ supplies the even axis, and $\nu(K_P)=V$. Also $H_P\le L$, so $|\pi(H_P)|\le j$.

### A lower bound on the shared base of the plane

**The common central rank is at least three in Case II.** Write $Z=[W,M]$, the plane of the $z_v$. For any kernel isomorphism $f:M\to N$ one has

$$
f(Z)=f([w,K])=[f(w),K_N]\le W\cap[C,N]\le W\cap C=R.
$$

Indeed $K$ maps onto $V$, $Z\le U$, $K_N=CW$ and $C$ is normal in $P$. If $\dim R=2$ this says $f(R)=R$; the overgroup isomorphisms already preserve $R=B(G_i)$, giving quotient descent. It is not necessary that *every* kernel isomorphism preserve a proposed descending subgroup.

In Case II, $[T:U]\ge2$ and $[M:H]\ge4$. Indeed no $d\in D$ acts on $K$ with fixed subgroup of index two: pairing $\langle H,d\rangle$ with that subgroup would reach or exceed $m$ outside $H$. Suppose $T=U$. Then $[K,P]\le T=U$ by normality and the abelian quotient $P/D$. For any $k_1\in K$, conjugation by $t^2$ changes $k_1$ by an element of $\langle z\rangle$, since $[k_1,t]\in U$ and $[k_1,t^2]=[k_1,t][k_1,t]^t$. Write $t^2=c d$ with $c\in C$, $d\in D$. As $C$ centralizes $K$, the fixed-index observation gives $[K,t^2]=1$, hence $[K,t]\le R$.

For $d\in D$, compare $k_1^{dt}$ and $k_1^{td}$. They differ only by $[[k_1,d],t]\in\langle z\rangle$, since $d$ fixes $[k_1,t]$. As $k_1^{td}$ ranges over $K$, the action of $[d,t]\in D$ therefore has fixed index at most two, hence is trivial. Thus $[K,D]\le R$ as well. This gives $K\le Z_2(P)\le N$ by c3 H8.3, contradicting $\nu(K)=V$.

Here is a useful variant without assuming $T=U$. If $p=2$ and $j=4$, then $I=T\cap C$ has index two in $T$ and misses $u$, so $T=IU$. Choose an odd $t\in J$, which centralizes $I$. If $D$ centralizes $T$, the same calculation with $k_1^{dt}$ and $k_1^{td}$ still works: $[K,t]\le T$ and $[K,d,t]\le[T,t]=\langle z\rangle$. Thus $[K,D]\le I$, and $I$ is central in $P$ since $P=\langle K,D,t\rangle$. Choose $k_1$ outside $T$ in the kernel of the homomorphism $K\to T/I,\ k\mapsto[k,t]I$. Then $k_1\in Z_2(P)\setminus N$, impossible. Hence $D$ does not centralize $T$ in this variant.

To see $[D:F]=[M:H]\ge4$, suppose instead $D=FW$ (as $w\notin F$, this is the only smaller case). Then $T$ centralizes $D$, and $p=[F:F\cap A]\le[D:A]\le2$ by the coupled formula and $[D:A]=j[D:F]/4$. For $j=4$, $u\notin C$ gives $p=2$ and the variant just proved applies. For $j=2$ one has $p=1$, so $T$ is elementary by the aligned-intersection proof below, which does not use this bound. Thus $T\le U$ since it centralizes both $D$ and $K$, a contradiction.

Also $[H:K]=[F:T]\ge p^2$: the group $F\cap A$ contains $T C_0$ (use $[K,C]=1$), $[T C_0:T]=p$ and $[F:F\cap A]=[H:H\cap E]=p$ since $H=FK$ and $K\le E$. Hence

$$
|P|=16[M:H][H:K][T:U]|U|\ \ge\ 2048p^2 .
$$

In particular $p\ge4$ forces order at least $32768$. For $p=2$ equality at $8192$ requires $[M:H]=[H:K]=4$, $[T:U]=2$, $|U|=16$.

### Aligned intersection $p=1$: exclusion unless the bottoms are elementary

**Claim.** In Case II with $T=C_0$, the groups $K,C,K_N,K_P$ must all be elementary abelian. This includes the subcase in which $H$ is abelian: then $H=K\le E$ forces $p=1$.

Suppose $T=C_0$. As $U\le T$ we have $j=2$. Now $H\le E$, $E=HW$ by orders ($w$ moves $K$), and

$$
A=FW,\qquad J=AC=FWC,\qquad H=FK.
$$

Here $J=AC$ since $\pi(J)=\pi(C)$, and $C,W$ centralize $F$ since $F\le A\le J$. Thus $H'=J'=F'$. For $v\in V\setminus\{0\}$ choose $k_v\in K$ with $\nu(k_v)=v$. Write $H_v^*=H_{G_v}=J\langle k_v\rangle$. Its factors $FC$ and $\langle w,k_v\rangle$ commute elementwise, and the second factor has derived group $\langle z_v\rangle$. Consequently

$$
(H_v^*)'=F'\langle z_v\rangle.
$$

The orders are independent of $v$. If any $z_v\in F'$, then all three lie in $F'$ and the nontrivial subgroup $F'$ descends by the characteristic rule $X\mapsto(H_X)'$ on kernels and overgroups. Hence $z_v\notin F'$ for every nonzero $v$.

In $H_v^*$ count cosets $gC$ such that

$$
|[g,H_v^*]|=2,\qquad g^2\in C^2,
$$

where the bracket denotes the subgroup generated by the commutators. Both tests are well defined since $C=Z(H_v^*)$ and their joint count is invariant under the given overgroup isomorphisms. Each coset has a unique description

$$
gC=f w^i k_v^j C,\qquad fT\in F/T,\quad i,j\in\{0,1\}.
$$

Indeed $k_v^2\in T$, $F\cap C=T$, $w\notin FC$ (it does not centralize $K$), and $\nu$ detects $j$. For $(i,j)=(0,0)$ the contribution is independent of $v$: the commutator subgroup in the test is just $[f,F]$. Otherwise the commutator subgroup is $[f,F]\langle z_v\rangle$ because the two factors commute, so the first test holds exactly when $f\in Z(F)=T$. The latter identity follows from $H=FK$ and $Z(H)=K$. After subtraction, the count on the three remaining cosets is therefore

$$
1+\mathbf 1_{q(v)=0}+\mathbf 1_{q(v)=r(v)},\qquad
q(v)=k_v^2 C^2,\qquad r(v)=z_v C^2
$$

in additive notation on $T/C^2$ (an elementary group since $T^2\le C^2\le T$). Both maps are linear: $K/T=V$, $K$ is abelian and squaring kills the lift ambiguity modulo $C^2$. Moreover

$$
|\operatorname{im}q|\le [K^2:T^2]=[C^2:T^2]\le 2,
$$

by $K\simeq K_N=C\times\langle w\rangle$ and $[C:T]=2$. If $q$ has rank one, the count is at least two at its nonzero kernel vector $v_0$, and at most two on the other vectors $v_1,v_2$. Equality forces $r(v_0)\ne0$ and $r(v_1)=q(v_1)=q(v_2)=r(v_2)$, impossible by $v_0=v_1+v_2$. Thus $K^2\le C^2$, whence equality by orders. This common square subgroup descends unless trivial. So $K,C$ are elementary.

In this case $K_P=KC$ since $|\pi(H_P)|\le j=2$, so it too is elementary. This last possibility is **not** excluded by the square count: the two zero-square cosets and one coset squaring to $z_v$ give identical counts on every line. Choosing $c\in C\setminus T$ gives an involution outside $D$ centralizing $K$, but not necessarily $M$.

There are additional restrictions in this residual case. Write $\Phi$ for the Frattini subgroup (generated by squares for finite 2-groups). Then

$$
\Phi(H)=\Phi(J)=\Phi(F),\qquad
\Phi(H_v^*)=\Phi(F)\langle z_v\rangle .
$$

Indeed the additional factors in the kernels are elementary and commute with $F$; in $H_v^*$ they contribute exactly $z_v$. If any $z_v\in\Phi(F)$ they all belong by orders, giving descent. Moreover $[\Phi(H),M]=[\Phi(F),D]\le[\Phi(J),N]$ by $M=DK$, and the two ends have equal order. The same common subgroup is $[\Phi(H_v^*),G_v]$ since $z_v$ is central and $k_v$ centralizes $F$. Descent forces it trivial. Thus $\Phi(F)\le R$ and $\Phi(F)\cap\langle z_v:v\ne0\rangle=1$.

Finally $P/T=(N/T)\times(K/T)$ since $[P,K]\le T$. With $Y=D/T$ we have
$$
Y\simeq M/K\simeq N/K_N,\qquad [\,N/C:DC/C\,]=2,\qquad DC/C\simeq Y.
$$
Consequently $N/C$ admits an endomorphism with kernel $\langle wC\rangle$ and image $DC/C$: use the quotient by $K_N/C$ followed by the indicated isomorphism. None of these identifications assumes that an isomorphism $M\to N$ preserves $T$.

### Two small-index exclusions in Case II

Put $b_0=[T:U]$ (not the skeleton's $b$), $q_0=[M:H]=[D:F]$ and $n=[H:K]$. Since $m(D)=m/4\ge |D||S|$, we have $q_0\le2b_0$. We prove:

1. $b_0=2,\ p=1$ is impossible.
2. $b_0=2,\ p=2,\ n=4$ is impossible. Thus the preceding $8192$ equality case at $p=2$ cannot occur.

Assume $b_0=2$ and $p=1$ or $2$. Then $q_0=4$. For $j=2$ the group $T$ is elementary: indeed $C_K(w)=T$, so $f(T)=C_{K_N}(f(w))$ for a kernel isomorphism $f$. As $f(w)$ is even and $U\le C$, this contains $S=UW$ of the same size. Thus $D$ cannot centralize $T$, or else $T\le U$. For $j=4$ one necessarily has $p=2$ and noncentrality follows from the variant above.

Choose $x\in T\setminus U$. The action of $D$ on $T$ fixes $U$ and acts trivially on $T/U$. Its kernel contains $FW$ and is not all of $D$. Choose $d\in D$ outside $FW$. Thus $D=F\langle w,d\rangle$, $[x,d]=a_0\in U\setminus\{1\}$, and $a_0\in R$ because $[T,D]$ is a normal subgroup of $P$ of order two. In fact $d^2\in F$: on $K$, the difference of $d^2$ from the identity sends $k$ to $[k,d][k,d]^d$, equal to $1$ or $x^2 a_0$ according as $[k,d]\in U$ or not. Use again the prohibition of fixed index two. In particular

$$
D/F=C_2^2,\qquad T\text{ elementary }\Longrightarrow[K,d]\le U.
$$

For any odd $t\in N$, conjugation on $D/F$ fixes $wF$, so $[d,t]\in FW$. Its action on $K$ is either trivial or that of $w$. For $k\in K$ the difference between $k^{dt}$ and $k^{td}$ is the difference between $[k,d,t]$ and $[k,t,d]$, by expansion in the abelian $K$ (left-normed commutators). In particular, if $[d,t]$ acts as $w$, these differences run through $Z$, and for $k$ in direction $v$ the difference is $z_v$ since $k^{td}$ has direction $v$.

**When $j=2$.** Since $T$ is elementary we get $[K,M]\le U$, by $M=DK$, and

$$
[k,d,t]\in\langle z\rangle,\qquad
[k,t,d]\in\langle a_0\rangle .
$$

Write $\rho:V\to T/U$ for $v\mapsto[k_v,t]U$; this is a well-defined homomorphism since $[T,t]\le U$. If $\rho=0$, then $[K,t]\le U$ and the differences above lie in just $\langle z\rangle$, so $[d,t]$ acts trivially on $K$. It follows that $[K,d,t]=1$, hence $[K,d]\le R$. The homomorphism $K\to U/R$ given by $k\mapsto[k,t]R$ has a kernel of index at most two, hence contains an exterior element, which now belongs to $Z_2(P)$, impossible. So $\rho$ is nonzero.

Suppose $[d,t]$ acts trivially. Then $[k,d,t]=[k,t,d]$ for all $k$, so $a_0=z$ by nonzero $\rho$. Choose $k$ on the nonzero kernel direction $v$ of $\rho$. We have $[k,t]\in U$ and $[k,d]\in R$. If $[x,t]\notin R$, adjust $k$ by $x$ so $[k,t]\in R$ too, impossible by the brace. Otherwise $[T,t]\le R$. Write $t^2=c d_0$ with $c\in C$, $d_0\in D$. Now $[T,t^2]=1$ since $T$ is elementary and $[T,t]\le R$, so $d_0\in FW$. Unless $d_0\in wF$, we get $[K,t^2]=1$, hence $[k,t,t]=1$, giving the same brace contradiction. Thus in this case $t^2$ acts on $K$ as $w$.

We conclude that **at least one of $[d,t],t^2$ acts as $w$**, and $a_0,z\in Z$: if $[d,t]$ does, the two lines above must span $Z$; otherwise $a_0=z$, and $[k,t^2]=[k,t,t]$ for the chosen $k$ on the kernel direction gives $z_v=z$.

For $p=1$ we obtain a contradiction as follows. Since $[K,M]\le U$, $\gamma_3(M)=\gamma_3(D)$; by inclusion and orders $\gamma_3(N)$ is the same group $G$. And $G\le\Phi(F)$: modulo $\Phi(F)$ the image of $F$ is elementary abelian, $w$ is central in $D$, and conjugation by $d$ on this image squares to the identity since $d^2\in F$. Hence the image of $D$ has class at most two. In particular $G\cap Z=1$ by the aligned case. On the kernel direction of $\rho$, $[k,N]\le U$ and $[U,N]\le\langle z\rangle$, so

$$
[\gamma_3(G_v):G]\le2
$$

on that line and hence all lines. Explicitly, modulo $G\langle z\rangle$, $N$ has class at most two and the additional generator $k$ has central commutators with $N$, so it also centralizes $N'$. Here $G$ is normal in $P$ by characteristicity in $N$. On every line $\gamma_3(G_v)$ contains $z_v$, coming either from $[k_v,[d,t]]$ or from $[k_v,t,t]=[k_v,t^2]$. On the two lines with $\rho(v)\ne0$, it also contains $a_0=[k_v,t,d]$. Since $1\ne a_0\in Z$ and $Z\cap G=1$, this is impossible. This proves assertion 1.

**A scalar test for $n=4$.** Here $J/K_N$ is a plane since $K_N=Z(J)$ and a nontrivial cyclic central quotient is impossible. Thus $J'$ is a line $\langle l\rangle\le R$: two lifts generate modulo the centre, their central commutator squares to one, and $J'$ is normal in $P$. Also $T\le J$ since $K\le L$. The action of $K$ on $J/K_N$ factors through $K/T=V$ by inner triviality on this abelian quotient. Its image has order at most two since $|\operatorname{GL}(2,2)|=6$. Hence on at least one line $[k_v,J]\le K_N\cap K\le C$, the last inclusion because $K$ centralizes $C$ but moves $w$. There $H_v^*=J\langle k_v\rangle$ has class at most two; this holds on every line by isomorphism.

For $y\in J$ one now has $[k_v,y^2]=[k_v,y]^2=[k_v^2,y]\in J'$. If $y^2\in wC$, this forces every $z_v\in J'$, impossible. Hence $J^2\le C$, all $[k_v,y]$ square to one and $k_v^2\in Z(J)\cap K\le C$. Thus $H_v^*/C$ is elementary of dimension four. For each linear functional on $\Omega_1 C$ compose the commutator pairing with that functional. In a basis consisting of two lifts of $J/K_N$, then $w,k_v$, the resulting alternating form is nondegenerate exactly when the functional takes value one on **both** $l,z_v$. Indeed $w$ pairs only with $k_v$, and the first two basis vectors pair to $l$ before applying the functional. This number of functionals is invariant under isomorphism of the tops. It would be twice as large on a direction with $l=z_v$ as on the other directions. Thus

$$
l\notin Z .
$$

For $p=2,\ j=2$ one has $[T,J]\ne1$ since otherwise $T\le K_N\cap K\le C$, giving $p=1$. But $J=AC$, so $[T,J]\le[T,D]=\langle a_0\rangle$. Thus $l=a_0\in Z$, already impossible.

**The remaining $p=2,\ j=4,\ n=4$ case.** Choose $t\in J$ odd. Then $l=z$ since $u\in T\le J$. Put $I=T\cap C$. It has index two in $T$ and $I\cap U=R$, so $T=IU$ and we choose $x\in I\setminus U$. Now $[K,t]\le I$ because $H_v^*$ has class two on every line and $[K,t]\le T$; these commutators square to one by the scalar-test calculation. Also $[T,t]=\langle z\rangle$ since $I\le C$. As before $[k,d,t]\in\langle z\rangle$ and $[k,t,d]\in\langle a_0\rangle$. Their differences cannot span $Z$ since $z\notin Z$, so $[k,d,t]=[k,t,d]$.

If $T$ is elementary then $[K,d]\le U$. Choose $k$ outside $T$ in the kernel of $K\to T/U,\ k\mapsto[k,t]U$; this gives $[k,t]\in I\cap U=R$. If $T$ is not elementary, every element of $I\setminus U$ has nontrivial square, hence $[K,t]\le R$; choose $k$ outside $T$ in the kernel of $k\mapsto[k,d]U$ instead. In both cases $[k,d]\in U$ and $[k,d,t]=1$, so $[k,d]\in R$. Since $F$ centralizes $K$ and $[K,w]\le R$, again $k\in Z_2(P)\setminus N$, impossible. This proves assertion 2.

### Aligned index four

Suppose $p=1$ and $q_0=4$, not assuming $b_0=2$. Then $D/F\simeq M/H\simeq N/J$ cannot be cyclic. Otherwise any odd $t\in N$ generates $N/J$ modulo $J$ since $J$ has even projection. Write $t^2=c d$ with $c\in C$, $d\in D$. As $J\cap D=FW$ and $t^2\notin J$, $dF$ generates $D/F$, so $d^2 F=wF$. On the elementary group $K$ let $B=t-1$ denote the difference operator. Then $BK\le T$ and $B^4 K=Z$ because $t^2$ acts as $d$ on $K$ and $d^2$ acts as $w$. But on $T$ we have $\ker B^2=U$ (the $d$-fixed points, since $F W$ centralizes $T$), $\ker B=R$ (since $J$ centralizes $T$ and $N=\langle t,J\rangle$), and $B^4T=0$. Thus $\dim B^3T\le1$ as $B^2T\le U$ and $\dim B(U)=1$, contradicting the plane $Z$.

In the remaining elementary quotient case, take $d\in D\setminus FW$. Since $d^2\in F$, $[K,d]$ is fixed by $d$ and lies in $T$, hence in $U$. If $n=1$ then $F=T$, and $M$ is generated by $K,w,d$ with $[w,d]=1$ and $[K,M]\le U$. Thus $M$ has class at most two and elementary derived group, excluded by the verified further theorem of `aletheia/r4_no/review_2.md`. This eliminates $p=1,q_0=4,n=1$.

### The last Case II possibility through order $8192$

Suppose $p=1$ and $|P|\le8192$. By the order formula, $b_0\ge4$ and the preceding exclusions, the only remaining row is

$$
q_0=8,\qquad n=1,\qquad b_0=4,\qquad |U|=16,\qquad |R|=8.
$$

Here $F=T$, $H=K$, $J=K_N=CW$, and $A=TW$. We rule out this row. Again $K,C,K_P=KC$ are elementary. Let

$$
\Lambda=P/(KC)\simeq N/C,\qquad Q=D/T\simeq M/K\simeq N/J.
$$

Inside $\Lambda$ the image of $D$ is $Q$ of index two and the image $\bar w$ of $w$ is a central involution in $Q$ with $\Lambda/\langle\bar w\rangle\simeq Q$. Indeed $[P,K C]\le T$ since $[P,C]\le C\cap D=T$, and $D\cap KC=T$. The action of $N$ on $T$ has kernel exactly $J$: an odd element moves $u$, and an even one can be multiplied by $C$ into $D$, where $C_D(T)=A$ since $A=TW$ and $(A,TW)$ optimizes in $D$.

Write $\Delta_g$ for conjugation by $g$ minus the identity on the elementary groups under discussion. No fourth power in $\Lambda$ equals $\bar w$. Indeed $\Delta_g(KC)\le T$, $\Delta_g$ is nilpotent on $T/R$ of dimension three, and $R$ is fixed. So $\Delta_g^4(KC)\le\Delta_g^3 T$ has dimension at most one, whereas $\Delta_w K=Z$ has dimension two.

**The quotient is elementary.** This fourth-power observation excludes cyclic $Q$ of order eight. For nonabelian $Q$ of order eight, $\bar w$ generates its centre and $Q/\langle\bar w\rangle$ is a plane. Thus $\Lambda/\langle\bar w\rangle\simeq Q$ has a plane subgroup, excluding quaternion $Q$. In the dihedral case lift a rotation of order four to $a\in\Lambda$, and a reflection in the plane to $b\in Q$. Then $a^2,b$ generate $Q$ modulo its centre, so $[a^2,b]=\bar w$. Yet $a^b=a^{-1}$ modulo $\bar w$, giving $[a^2,b]=a^{-4}$, again impossible.

Suppose $Q=C_4\times C_2$. Under the isomorphism $M/K\to N/J$ induced by $f$, $\bar w$ maps to a nontrivial element of $DJ/J$ since $f(w)$ is an involution, hence even, and $\pi(J)$ is the even line. If $\bar w$ is not a square, $DJ/J\simeq Q/\langle\bar w\rangle$ is cyclic of order four, whose unique involution is a square, impossible.

Otherwise choose $d\in D$ with $d^2T=wT$. Then $\Delta_d^2 K=Z$, and $\Delta_d T=Z$ with kernel $U$ on $T$, since $\Delta_d K\le T$ and $\dim T/U=2$. An odd $t\in N$ commutes with $d$ on $T$ since $N/J$ is abelian, so $\Delta_t T\le U$ as $t$ fixes $Z$. Write $t^2=c e$ with $c\in C$ and $e\in D$. Here $e\notin A$ because $DJ/J$ is the full elementary subgroup of order four in $N/J$ and $tJ$ has order four. But $\Delta_e K=\Delta_t^2K\le U$. The actions of $d,e$ commute on $K$ since $D/T$ is abelian, whence $\Delta_e\Delta_d K=0$. As $\Delta_d K$ surjects onto $T/U$ by $\Delta_d^2 K=Z$, this says $e$ fixes $T$, a contradiction.

**Elementary $Q$.** Choose $d,e$ lifting a basis of $D/A$. Then $D=\langle T,w,d,e\rangle$ and $N=\langle J,d,e,t\rangle$ for any odd $t$. On $K$ the three operators $\Delta_w,\Delta_d,\Delta_e$ commute and square to zero; $\Delta_w$ kills $T$ and has image in $R$. Moreover $\Delta_d\Delta_e T=0$. Otherwise for some $x\in T$ the vectors $x,\Delta_d x,\Delta_e x$ are independent modulo the joint fixed space $U$: apply $\Delta_d\Delta_e$, then $\Delta_e$ and $\Delta_d$, to a relation. This contradicts $\dim T/U=2$. Hence both $\Delta_d,\Delta_e$ map $T$ into $U$.

If $\Delta_d\Delta_e K\ne0$, both induced maps $T/U\to U$ have rank one: each is nonzero and kills the nonzero image modulo $U$ of its own operator on $K$. Their images coincide because the nonzero mixed product is in both. Thus

$$
[K,M,M]=[T,D]\quad\text{has order two}.
$$

On $C$ the operators of $d,e,t$ also commute and square to zero, by $N/J$ elementary. Every mixed product can be written with last operation by $d$ or $e$, and $[C,N]\le T$, so $[C,N,N]\le[T,D]$. By isomorphism this is equality, since $[K_N,N,N]=[C,N,N]$. Each $[K_{G_v},G_v,G_v]$ has this same value because $k_v$ centralizes $C$. This gives forbidden descent.

We are left with $[K,M]\le U$. Thus

$$
G:=\gamma_3(D)=\gamma_3(M)=\gamma_3(N),\qquad [T,D]\le R.
$$

Indeed adjoining $K$ to $D$ adds only central commutators in $M$, and the second equality follows by orders. The inclusion holds since $[T,D]\le[K,M]\cap[C,N]$ and $[C,N]=[K_N,N]\le W$ by isomorphism. Also $G\ne1$: otherwise $M$ has class at most two and $M'\le K$ is elementary, excluded as above.

In fact $G=[T,D]$. Let $h=[d,e]\in T$. The derived subgroup of $D$ is generated by $h$ and the central subgroup $[T,D]$, so $G$ is generated by $\Delta_d h,\Delta_e h$. If these are independent, $G$ need not *a priori* be the whole image of $T$ merely from dimensions. Instead use the following identities (also covering the dependent case):

$$
\Delta_d h=\Delta_e(d^2),\qquad
\Delta_e h=\Delta_d(e^2).
$$

They follow by expanding $[d^2,e]$ and $[e^2,d]$ since $h$ has order at most two. Interchange $d,e$ if needed so $\Delta_d h\ne0$. Then $h,d^2$ are a basis modulo $U$: the latter has nonzero $\Delta_e$ and zero $\Delta_d$. Both maps take this basis into $G$, as required.

Now $G\cap Z\ne1$. Otherwise first suppose $[K,D]\not\le R$. It contains $Z$ and has order at most $|R|=8$ since $[K_N,N]\le C\cap W=R$. Its intersection with $R$ is therefore $Z$, containing $G$, impossible. If $[K,D]\le R$, compare $k^{dt},k^{td}$ for $k\in K$ and now any $d\in D$. The difference lies in $[T,D]=G$ since $[K,t]\le T$. On the other hand $[d,t]\in J\cap D=TW$ since $N/J$ is elementary; thus the difference lies in $Z$. Trivial intersection forces $[K,t,D]=1$, whence $[K,t]\le U$. Again choose an exterior $k$ with $[k,t]\in R$, contradicting the brace.

Finally choose a direction $v$ with $z_v\in G$. For $k=k_v$, $[k,t,D]\le G$ as before, and $[k,D,t]\le G$ by the same comparison since $[D,t]\le TW$ acts on $k$ by at most $z_v$. Also $[k,t,t]=[k,t^2]\in\langle z_v\rangle$ since $t^2\in J=CW$ and $T$ is elementary. Together with $[k,D,D]=1$ these show that modulo $G$, $k$ has central commutators with $N=\langle D,t\rangle$. Thus $\gamma_3(G_v)=G$, and all three overgroups give equality by orders. Descent through this nontrivial common subgroup finishes the row.

## Residual cases

* **I.** All five tops are full and all five bottoms elementary, $\delta=1$ or $2$, $\lambda=2$ or $4$. For the latter ratio $K_P$ projects onto $V$ and the even line of $C_4$ separately (not necessarily their product), $R[K_P,P]/R$ is noncyclic, and $[P:H_P]\ge8$. At $\dim R=2$ one further needs $W\le N'$ and $U\le M'$: indeed $R=Z\le M'$, and $f(R)\ne R$ by descent, so the $P$-normal $W\cap N'$ contains an element outside $R$. Its commutators supply all of $Z=R$.
* **IIa.** Both ratios four, $p=1$; here $j=2$, the bottoms are elementary, $b_0\ge4$, and either $q_0\ge8$ or $q_0=4,\ n\ge4$ with elementary $D/F$. Order is at least $16384$ by the last exclusion.
* **IIb.** Both ratios four, $p\ge2$, $j=2$ or $4$, and $|\pi(H_P)|\le j$. The bound and small-index exclusions force order at least $16384$ (at least $32768$ if $p\ge4$).

No case above asserts that these necessary conditions are sufficient. In particular the all-top case is not settled by the descent to $L$: there $L=P$ already.

## Tests

`lean/L2/leaf_O7_gap.g`, run from the problem directory in GAP 4.16.1, uses the c4/test1 polar enumerator. The first run of the section checks (orders 16, 32, 64, and a CPU-capped prefix of 128) processed respectively 72, 690, 7038, 1998 sections. The double deficit had 45, 462, 3870, 1106 nonvacuous tests; 45, 380, 2682, 860 were sharp, testing both resulting weights. There were 3, 13, 120, 132 cyclic sections with moving elementary centre and escaping least CD member. No final assertion failed. A stronger exploratory guess $H_Y\le H_X$ in every sharp case did fail and is **not** used.

The product test separately used nine order-2048 markings built from an elementary base of `SmallGroup(32,27)` and cyclic sections of four groups of order 64. CD extrema in a direct product are products: project a commuting pair to both factors for the weight bound, with equality only for products. The tests realize $a=j=2$, uniform $b=2$, `Common`, the two ratio fours and matching CD endpoint orders; three also match the bottom types. All nine passed the product and centralizer checks. They do **not** assert isomorphic kernels or minimality.

`O7Counts` checked 16 triples of local aligned sections with abelian and nonabelian $F$ (ambient order 512), including nontrivial $C^2$. Direct coset enumeration agreed with the square formula in all 48 sections. Only the four triples with zero $q$ had equal counts. These test the local formula, not kernel isomorphism.

`O7Scalar` checked 448 triples of alternating commutator pencils over a three-dimensional elementary centre (all two free cross terms and every nonzero $l$). Direct matrix ranks gave uniform nonsingularity counts exactly for $l$ outside the prescribed plane.

`O7SmallRow` checked 140 order-16 quotient markings before the fourth-power and primitive-element filters; the surviving order-eight types at this preliminary stage are $C_4\times C_2$ and $C_2^3$. In 3906 jointly injective pairs of maps from a plane to a three-space, the 42 nonzero mixed rows and 126 nonzero square-commutator rows satisfied the respective image-rank assertions. These finite tests do not check the entire order-$8192$ argument.

`O7Layers` checked 144 moving second-centre rows over a three-space and 10664 cyclic norm rows ($2\le s\le6$ in the noncyclicity argument). The expected restriction rank, combined rank and norm-image orders all passed.
