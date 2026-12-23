# O7, cycle 2: kernel-first construction

## Shape

Write $P/D=\langle tD\rangle_4\times\langle xD,yD\rangle_{2,2}$,
$N=\langle D,t\rangle$, $M=\langle D,x,y\rangle$. Thus $s_0=t^2$ is
outside $D$ but $x^2,y^2,[x,y]\in D$. An isomorphism from $M$ to $N$
must move $D$: the two quotients by it differ. It need not be induced
by an ambient automorphism; in fact that is impossible.

For a minimal O7 witness the elementary centres satisfy
$U=R\oplus\langle u\rangle$, $W=R\oplus\langle w\rangle$ and
$B(D)=UW$, with $R=B(P)$. Thus $[w,x],[w,y]$ are independent in $R$
and $[u,t]\in R$ is nonzero. This follows from uniform fixed index two
on $W$, $U,W\le D$ and $r=s=1$. A cyclic symmetry of the three lines
could stabilize $N$ setwise but cannot fix it pointwise. The action on
$N/N'$ must be faithful.

Target the full-top subcase of the L2 O7 reduction: $H_X=X$ for the
two kernels and three overgroups. Then $K_X=Z(X)$, and elementary
centres $Z(N)=W$, $Z(M)=U$, $Z(G_i)=R$ realize Common and $b=2$.
Centre orders alone do not certify this: one must check CD weights.
The construction below starts from a kernel identification rather
than equating $x^2$ to $t^2$ or forcing the L2 nonsplit relators.

## GAP runs

`yes_leaf_O7/audit.g` checks the intended markings independently of the
evaluator's maximization over markings. From `research/mo-163306` run
`Read("lean/L3/yes_leaf_O7/audit.g"); O7Audit(8);` in GAP, replacing
8 by the desired number. All eight pc collectors passed
`IsInternallyConsistent`; the indicated quotients are $C_4,C_2^2$
and $P/N$ acts faithfully on $N/N'$ in every one. Except for 7, each
has order 8192 and generator rank 5, the pc order starts with
$x,y,t,a,b$ and $t^2$ is generator 9. Omit generators 3 and 9 for $M$,
1 and 2 for $N$.

1. `cand_1.g` — **85**, MN 1, G 2/3. Start with the explicit kernel
   bijection in `cosci/c1/test1/stemcheck.g`, and use the central tail
   on generator 5 squared, not a direct product. The map sending pc
   indices $(1,2,4,5,6,7,8,10,11,12,13)$ to
   $(3,4,6,5,9,8,7,11,10,12,13)$ is a verified isomorphism.
   Both kernels have derived order 16 and abelianization $C_4^2 C_2^3$.
   But $D$ is abelian and $h=[t,y]$ generates $W/R$ with $[h,y]=1$:
   the $y$ line has twice the centre and 320 square roots of unity
   against 192 on the other lines. In fact if $[t,y]=h\in W$ and
   $[t,y^2]=1$, then $hh^y=1$ and $h^2=1$ force $h^y=h$.
   This prevents the O7 action whenever $h\notin R$.
2. `cand_2.g` — **77.5**, MN 12/14, G 27/42 (best marking).
   Instead take coordinate 14 in the universal central extension of
   the stem in `probe.g` (`O7Study()`). Now $\Phi(P)$ is nonabelian
   and $P$ has class four. The intended kernels have the same LCS
   orders $2048,32,4,2,1$ but centre orders 16 and 8. The enduring
   exceptional line fixes pc element $10\cdot11$, which generates
   $W/R$ here. The original kernel map does not lift.
3. `cand_3.g` — **72.142857**, MN 7/14, G 37/42. Build the sharp
   class-three pencil below with $[a,x]=[b,y]=d$ a fresh central bit.
   The top and bottom CD conditions, centre actions and faithfulness
   on $D\Phi(N)/\Phi(N)$ all work. But $d\in M'\setminus N'$,
   $|M'|=64$ against $|N'|=32$, and $|\gamma_3(M)|=2$ against
   $|\gamma_3(N)|=4$. The $y$ line has 512 square roots of unity
   against 384 on each other line.
4. `cand_4.g` — **80.714286**, MN 9/14, G 39/42. Move $d$ to
   both exterior squares and $[y,x]$. Now the derived orders are both
   32, both abelianizations are $C_4 C_2^4$ and all three overgroups
   have 384 square roots of unity, abelianization $C_4^2 C_2^2$ and
   agree except on the class-size/order distribution. The kernel
   $\gamma_3$ gap persists, and the $x$ line now acts trivially on
   $D\Phi(N)/\Phi(N)$, though not on $N/N'$ since $[t,x]=w\notin N'$.
5. `cand_5.g` — **81.785714**, MN 13/14, G 2/3. Return to the
   class-four lift of 2, adding simultaneous square tails on pc
   letters 7 and 8. The kernels agree on everything except the joint
   histogram (320 vs 256 square roots of unity). The $y$ line still
   fixes the extra elementary central direction.
6. `cand_6.g` — **85**, MN 1, G 2/3. Send letter 11 to $10\cdot11$
   and 8 to $7\cdot11$ in the bijection of 1. Alter $[5,3]$ to
   $10\cdot11$, remove the $[9,5]$ tail and give 5 square 13.
   This gives an **exact kernel isomorphism** with $D$ nonabelian,
   both kernel classes four and both derived orders 32. Still the
   $y$ line fixes $10\cdot11$ and has 320 instead of 192 square
   roots of unity. The two distinct derived-square directions on
   the other lines suggest amalgamating those directions.
7. `cand_7.g` — **57.142857** at order 16384, rank four; the
   evaluator's best marking is MN 7/14, G 23/42. A different cover
   with four middle letters $k,l,m,n$ (positions 9–12) and two
   central letters $A,B$ (13–14); omit 3 and 8 for $M$. Now
   $u=n,w=lmn$ satisfy $[u,t]=A,[w,x]=AB,[w,y]=A$. The elementary
   centre shape is correct, but $Z(N)$ has order 16 while $Z(M)$ has
   order 8, and $M^{ab}=C_8 C_2^3$ versus $N^{ab}=C_4 C_2^4$:
   $x^2=g$ and $g^2=l$ both survive in $M^{ab}$. `O7Marks(7)`
   finds eight centre-compatible markings, none with matching
   abelianizations. For the intended marking the three CD bottoms
   coincide with $K_N$ (order 256), so this has $b=1$, not 2.
8. `cand_8.g` — **89.285714** (best), MN 1, G 32/42. Identify
   the two derived-square bits of 6, retaining an independent bit
   only as the square of 5. The same explicit isomorphism works.
   Both kernels have derived order 16 and abelianization $C_4^2 C_2^3$.
   All three lines now have derived group $C_4 C_2^3$ and LCS
   orders $4096,32,4,2,1$. The $y$ line has 416 square roots of
   unity vs 256, centre order 8 vs 4 and twice the order of the
   involution-generated subgroup. The remaining differences are
   upper central series, derived centralizer abelianization and
   class histogram. `O7Marks(8)` finds no alternative $N$ with
   the prescribed faithful movement of $w$ into $R$.
   In the indicated marking $K_{G_x}=K_{G_{xy}}=K_N$ has order 128,
   whereas $K_{G_y}$ has order 512: Common fails. In fact
   $w=10\cdot11\in\gamma_3(P)$ and $|\gamma_4(P)|=2$, so
   $[w,M]$ cannot have rank two.

For 3 and 4 the actual centre orders for $P,D,M,N,G_x,G_y,G_{xy}$
are $16,64,32,32,16,16,16$, elementary, with $U=\langle R,u\rangle$,
$W=\langle R,w\rangle$ and $[w,x]=p,[w,y]=q,[u,t]=p$.
`O7CD` proves that all five full weights are optimal (65536):
for $A=X\cap\Phi(P)$ abelian and any commuting pair in $X$, take the
preimages $Y,Z$ of their projections to $X/A$. Necessarily
$[Y,Z]\le[A,X]$, and their weight is at most
$[Y:A][Z:A]|C_A(Y)||C_A(Z)|$. Enumerating the two projected
subspaces gives the stated upper bound, hence the CD tops are full,
the bottoms are the centres, $b=2$ and Common holds.
`O7ExactCD(X)` independently reproduces this in 4 and gives the
bottoms quoted for 7 and 8 by intersecting all element centralizers
on cosets of $Z(X)$ and taking maximum weight.

## NO-side lemma: the full-top class-three barrier

**Claim (informal, with an independent finite check below).** In
the full-top case I of the reviewed L2 O7 reduction, if $P$ has class
three then $d(P)\ge6$. No restriction on the order is used.

Use only the case-I conclusions $Z(M)=U$, $Z(N)=W$, $Z(G_i)=R$,
$H_N=N$, $S=UW=B(D)$, $Z(D\langle t^2\rangle)=S$ and the O7
commutators from Shape. In particular $Z(P)=R$. Put $L=\Phi(P)S$.
Since $\gamma_3(P)\le R$ is elementary, derived squares are central,
and $[g^2,h]=[g,h]^2[g,h,g]\in R$. Thus $[\Phi(P),P]\le R$;
$L$ is abelian, centralizes $\Phi(P)$ and has elementary image modulo
$R$. It lies in $N$. Write $\ell=\dim L/R$ and $j=\dim L/\Phi(P)$.
The pair $(L,C_N(L))$ gives

$$
2^{\ell-1}=|L:W|\le |N:C_N(L)|\le |N:L|=2^{d(P)-2-j}.
$$

The vectors $u,w,s_0=t^2$ modulo $R$ are independent. If $\ell=3$,
$P'\le L\cap D=S$. Then $\gamma_3(N)$ has rank at most one while
$\gamma_3(M)$ has rank zero or two, impossible because both kernels
have class three. Hence for $d(P)\le5$ equality holds throughout,
$d(P)=5$, $L=\Phi(P)=C_N(L)$ and $\ell=4$.

Write $L/R=\langle F,w,u,s_0\rangle$ with $F\in D$. Take $a,b\in D$
spanning $D/(D\cap L)$. Denote $[F,a],[F,b],[F,t],F^2$ by
$A,B,T,E\in R$ (additive notation), $[u,t]=z$ and
$[w,x]=p,[w,y]=q$. Then $A,B$ are not both zero since $F$ cannot
centralize $D\langle s_0\rangle$. The two columns
$([F,a],[s_0,a]),([F,b],[s_0,b])$ are independent since $C_N(L)=L$.
The two rows are independent since a combination of $F,s_0$
centralizing $D$ would be in $Z(D\langle s_0\rangle)=S$.

**Collection conventions.** Below use additive coordinates modulo
$R$ in $\langle F,w,u\rangle$. For a vector $v$ in this
three-space write $v_i=[v,i]$ and $Q(v)=v^2$ (only $F$ can have a
nonzero square). For top letters $i,j,k$, $c_{ij}=[i,j]\bmod R$,
$q_i=i^2\bmod R$. The only identities tested are the necessary ones

$$
(q_i)_i=0,\quad (q_i)_j=(c_{ij})_i+Q(c_{ij}),\quad
(c_{ij})_k+(c_{jk})_i+(c_{ki})_j=0.
$$

These follow by collection and class-three Hall–Witt. All commutators
and squares of $x,y,t,a,b$ except $t^2$ lie in $D$. They must span the
three-space modulo $R$ since $L=\Phi(P)$ and all additional squares
and commutators from $L$ lie in $R$. In particular we cannot lose the
$w$ bit. Here are the two normalizations when $N'$ has an $F$ bit:

* If $[a,b]$ has an $F$ bit, choose $F=[a,b]$ and adjust $t$ by
  $a,b$ to kill the $F$ bits of $[t,a],[t,b]$. Jacobi gives $T=0$.
  Choose $a,b$ with $[s_0,a]=z,[s_0,b]=0$, so $B\ne0$ and the two
  commutators are $u$ or $uw$, and $1$ or $w$, modulo $R$.
  Since $b^2$ has no $F$ bit, $B=E$; the square of $a$ gives $A=0$
  or $E$, so adjust $a$ by $b$ to get $A=0$. Now $a^2=F$ or $Fw$,
  $b^2=1$ or $w$ modulo $R$. The $uw$ option for $[t,a]$ is
  impossible: Jacobi on $x,t,a$ and $y,t,a$ would put both $p,q$
  in $\langle z\rangle$.
* Otherwise, if $[t,D]$ has an $F$ bit, choose $F=[t,a]$, with
  $[t,b]$ and $[a,b]$ in $S$. Jacobi gives $B=z$ times the $u$
  bit of $[a,b]$. Both $a^2,b^2$ lie in $S$ since they centralize
  $a,b$ and $(A,B)\ne0$. Then $b^2$ has no $u$ bit and
  $A=E+\epsilon z$, with $\epsilon$ the $u$ bit of $a^2$.

**First normalization.** For $v=x,y$ write $p_v=[w,v]$.
Choose the exterior basis so neither $p_x$ nor $p_y$ is $z$.
Adjust $v$ by $a,b$ to remove the $F$ bits of $[v,a],[v,b]$.
Jacobi on $v,a,b$ now gives $[F,v]=0$. The square identities against
$v$ give $a^2=F,b^2=0$ modulo $R$. Write $v^2=f_v F+\cdots$,
and let $d_v$ denote the $w$ bit of $[v,b]$. Then

$$
0=[v^2,a]=([v,a])_v,\qquad f_v E=[v^2,b]=d_v p_v.
$$

Jacobi on $x,y,b$ puts $d_x p_y+d_y p_x$ in $\langle E\rangle$.
If one $d_v=1$, then $E=p_v$ and the other $d$ vanishes, impossible.
Thus $f_v=d_v=0$, and Jacobi on $x,y,b$ also gives $[x,y]$ zero
$F$ bit since $B=E\ne0$. The squares commute with their own letters, so
neither exterior square has a $w$ bit; collection against the other
letter gives $[x,y]$ no $w$ bit (compare against both $p_x,p_y$).
Hence $\gamma_3(M)=\langle E\rangle$, so equality of third-term
orders forces $z=E$ since $F,u$ occur in $N'$ modulo $R$. But
Jacobi on $v,t,b$ now rules out a $w$ bit of $[t,b]$, and
$[v^2,t]\in\langle z\rangle$ rules it out in $[v,t]$ as well.
No generator supplies $w$.

**Second normalization.** Adjust $v=x,y$ by $a$ so $[v,t]$ has
no $F$ bit. Put

$$
[v,a]=i_v F+r_v w+s_v u,\quad [v,b]=j_v F+d_v w+l_v u,\quad
v^2=f_v F+g_v w+\cdots,\quad [x,y]=H F+J w+\cdots .
$$

Let $m,n$ be the $w,u$ bits of $[a,b]$, and $o$ the $w$ bit of
$[t,b]$. Jacobi and collection give

$$
B=nz,\quad X_v:=[F,v]=i_vT+s_vz,\quad
j_vT+l_vz=o p_v,\quad m p_v=i_v B+j_v A.
$$

The square identities $[a^2,v]=i_v(A+E)$ and
$[b^2,v]=j_v(B+E)$ force both $a^2,b^2$ to have zero $w$ bit
(the right sides each span at most a line). Therefore
$i_v(A+E)=j_v(B+E)=0$. If some $j_v=1$, then $E=B$ and
$A=E+\epsilon z\in\langle z\rangle$. Thus in all cases $m=0$.
We will also use

$$
f_vA=i_v(X_v+E)+r_v p_v,\quad
f_vB=j_v(X_v+E)+d_v p_v,\quad f_vX_v=g_v p_v .
$$

* If $n=1$, then $i_v=0$ when both $j$ vanish. Otherwise $E=B=z$,
  and replacing $a$ by $ab$ if necessary makes $A=0$ (reset
  $F=[t,a]$, changing it only by an element of $S$). Again $i_v=0$.
  Choose $p_x,p_y$ both different from $z$. Since $X_v=s_vz$,
  we get $d_v=g_v=0$. If $A$ is not in $\langle z\rangle$, both
  $j$ vanish and the second identity forces $f_v=0$; hence in all
  cases $r_v=0$. Collecting $[v^2,v']$ against the other exterior
  letter gives $Jp_v\in\langle z\rangle$ if $E\in\langle z\rangle$.
  Even without that hypothesis it gives $Jp_v\in H E+\langle z\rangle$:
  when $E\notin\langle z\rangle$ we have $j_v=i_v=0$, so Jacobi
  on $x,y,b$ gives $H B=0$, hence $H=0$. Thus $J=0$.
  Now $\gamma_3(M)\le\langle z\rangle$ because either $H=j_x=j_y=0$
  or $A\in\langle z\rangle$. Equality of third-term orders forces
  $T\in\langle z\rangle$ since $F\in N'$ and $B=z$. Consequently
  $o=0$, and $[v^2,t]\in\langle z\rangle$ excludes $w$ in $[v,t]$.
  This loses $w$.
* If $n=0$, $B=0$, $A\ne0$, and $[s_0,b]\ne0$ by the column
  condition. Hence $j_v=o=l_v=d_v=0$, and $[t,b]=u$ modulo $R$.
  Choose $y$ with $i_y=0$ (initial adjustments by $a$ are preserved
  under products). We have $f_y A=r_y p_y$ and
  $f_y s_y z=g_y p_y$. If $r_y=1$, then $f_y=1$, $A=p_y$,
  $s_y z\in\langle p_y\rangle$. Jacobi
  $H A=i_x s_y z+r_x p_y+r_y p_x$ contradicts independence.
  Therefore $r_y=f_y=g_y=0$. If $i_x=0$ too, the same argument for
  $x$ gives $H=0$, then $J=0$ from collection, making $M$ class
  at most two.
  Otherwise $i_x=1$, $A=E$, and
  $X_x+r_x p_x=(f_x+1)E$, $X_y+r_x p_y=H E$.
  Since $[y^2,x]=0=H(X_y+E)+Jp_y$, we get $J=H r_x$.
  Thus $M'$ modulo $R$ is contained in $\langle F+r_x w,u\rangle$,
  and $\gamma_3(M)=\langle E\rangle$. The other third term
  contains $E,T,z$, so $E=z$, $T\in\langle z\rangle$.
  Jacobi on $x,y,t$ and $[v^2,t]\in\langle z\rangle$ show that
  neither $[x,t]$ nor $[y,t]$ can have a $w$ bit: such a bit
  requires $p_v=z$ but then Jacobi contributes the other independent
  direction. Finally $H E=X_y+r_x p_y$ and
  $(f_x+1)E=X_x+r_x p_x$ imply $r_x=0$. Then $f_xX_x=0$ gives
  $g_x=0$. Again no $w$ bit survives.

**Reproducible check of these two normalizations.**
`python -B sharp.py` in `yes_leaf_O7` uses $F,w,u$ as masks 1,2,4.
  For central coordinates normalize $p=1,q=2$, $z=1$ or $4$ by
  choice of the exterior basis. Allow $E$ any vector of their span
  or the next basis bit, and likewise $T$ after adjoining $E$.
  `edge` enumerates the three mixed commutators and square per
  exterior letter, obtaining $[F,x],[F,y]$ from Jacobi, then
  `extend` tests every $[x,y]$ and requires that commutators and
  squares generate $L/R$ and that both kernels have class three.
  No equality of central tails is presumed. Of 96 first-case and
  9984 second-case base rows, the resulting 1216 extensions all
  have $\dim\gamma_3(M)=1$ and $\dim\gamma_3(N)=2$ or $3$.

**Remaining normalization (no $F$ bit in $N'$).** Now $N'\le S$,
so $M'$ is elementary and both third terms are lines. Thus $M'$ must
have an $F$ bit (otherwise the rank is zero or two); take $F$ there,
so $E=0$. Choose $a,b$ with $[s_0,a]=z,[s_0,b]=0$; then $B\ne0$
generates $\gamma_3(M)$. Adjust $a,x,y$ by $b$ to make
$[F,a]=[F,x]=[F,y]=1$. No element of $M'$ can have a $w$ bit,
since $F\in M'$ and the $w$ bit alone would supply two independent
commutators. Jacobi on $a,b,t$ now gives $[a,b]\in R$.
Jacobi on $x,a,b$ and $y,a,b$ kills the $F$ bits of $[x,a],[y,a]$.
Since $b^2$ centralizes $b,t$ it is in $W$. The two values
$[b^2,x],[b^2,y]$ lie in $\langle B\rangle$ by collection, so
$b^2\in R$. Hence $[x,b],[y,b]$ also have no $F$ bits, by the same
square identities. Jacobi on $x,y,b$ now kills the $F$ bit of
$[x,y]$, impossible: the commutators of $L$ already lie in $R$.
This completes the proposed barrier. It does not exclude class four,
rank six or higher, or case II.
