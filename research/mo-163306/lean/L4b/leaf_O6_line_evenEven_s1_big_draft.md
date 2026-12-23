# O6.line.evenEven.s1.big — the transported parity and bottom action

**Partial result, not a disproof of the entire leaf.** The parity of the
*images* of the two normalized lifts under the kernel isomorphism is a
useful additional splitting invariant. Both images odd is impossible.
One odd imposes a central commutator layer and a very particular tensor
decomposition. Also $D/H_D$ must have a central Klein four, excluding in
particular **every cyclic $D/H_D$**. These are order-free obstructions.

## 1. Inputs and notation

Use exactly `leaf_O6_line_evenEven_s1_big` in `Skeleton.lean`: minimum
witness, `Branch 1 1`, `b = 2`, `Independent`, `bothEven`, $s=1$,
$[D:H_D]\ge4$. I use the reviewed reductions in
`L3/leaf_O6_draft.md` §§1, 2, 5, 6 (see `L3/leaf_O6_review.md`).
Here is the precise package, with the reasons for the facts used below.

* $D=M\cap N$, $A=H_D$, $E=K_D$, $H=H_N$, $C=K_M$, $B=K_N$,
  $I=B\cap C$. The CD maxima agree for all these ambient groups,
  including $P$. On the line $H_M\cap D=H\cap D=A$ and
  $[H_M:A]=[H:A]=2$. Intersecting the optimal pair in $M$ with $D$
  and adjoining $W=\Omega_1Z(N)$ gives $E=CW$; $B,C$ are distinct
  hyperplanes in $E$, $B=IW$. All are elementary: $E^2=C^2=B^2$
  by orders and $K_{G_i}^2=B^2$ since $B=K_{G_i}W$; a nontrivial
  common value contradicts minimality. Also $C_P(C)=H_M$,
  $C_P(B)=H$ by equality of the CD maxima.
* Write $R=\Omega_1 Z(P)$, $U=\Omega_1 Z(M)$, choose $w\in W-R$,
  $u\in U-R$. Then $[W:R]=[U:R]=2$, $U\le I$, $U\cap W=R$,
  $C_E(D)=UW$ (this last equality uses $s=1$). In particular
  $C_C(D)=U$. For $tD$ generating $N/D$, put $z=[u,t]\ne1$ in $R$.
  Commutation by $u$ is the parity character on $N$, with value $z$
  on odd elements and $1$ on even elements.
* Write $H_i=H_{G_i}$. Choose $h_0\in H_M-A$ in direction 0, and
  $h_i\in (H_i-H)\cap M$ for $i=1,2$; the `bothEven` hypothesis
  permits normalization by $H$. Put $y=h_0h_1h_2\in D$.
  On $B$ their differences from the identity are the three
  transvections $z_i\lambda_i$, $z_i=[w,h_i]\in R$ pairwise distinct
  nonidentity, $z_0=z_1z_2$, $\lambda_i(w)=1$. Indeed $K_{G_i}$
  is their fixed hyperplane, and these are distinct by `Independent`.
  Hence the three forms are independent (evaluate an odd relation
  on $w$); $I=\ker\lambda_0$, so $\lambda_1,\lambda_2$ restrict
  independently to $I$. Thus $[I,y]=Z=\langle z_1,z_2\rangle$.
* Each $[h_i,P]$ and $h_i^2$ lies in $A$, since $H_i/H$ has order
  two and is normal modulo $H$, and these elements also lie in $D$.
  Write $Y=D/A$, $V=M/H_M=Y\times\langle h_1H_M\rangle$ and
  $V'=N/H=Y\times\langle tH\rangle$ using the two natural copies of
  $Y$ and the L3 §6 choice of $t$ with $t^2=e\in H-A$, $[t,P]\le A$.
  In fact $V'\cong V$, so its central elementary subgroup has
  twice the order of that of $Y$, giving such a lift outside $DH$.
  The images of $h_1,h_2$ in $V$ generate a central Klein four $J$:
  they act differently and nontrivially on $I$, and their product
  represents $y$. In particular $yA$ is a nontrivial central involution
  of $Y$. We often omit quotient signs for these elements.
* Set $F=[I,D]$, $T_M=[C,M]$, $T_N=[B,N]$. Then $Z\le F$,
  $[I,M]=F$, $[I,N]=T_N$, and $T_M,T_N\le I$ (use normality and
  the two index-two quotients). Also $T_N=[K_{G_i},G_i]$:
  $B=K_{G_i}W$, $N$ fixes $W$, $h_i$ fixes $K_{G_i}$. In particular
  each $h_i$ centralizes $T_N$. Thus also $[T_N,N]$ is the same
  second rule on each overgroup. The following are the only
  applications of minimality below:

$$
 T_M\not\le T_N,\qquad
 [T_M,M], [T_N,N]\text{ comparable }\Longrightarrow
 [T_M,M]=[T_N,N]=1. \tag{1}
$$

  Indeed comparable terms have equal orders by the kernel isomorphism,
  and a common nontrivial rule descends; the first contains $Z$.

Fix $k\in C-I$; use additive notation on $E$ henceforth. Put
$a=[k,e]\ne0$, $c_i=[k,h_i]$, $g(d)=[k,d]$ for $d\in Y$. These
values lie in $I$ and are well defined modulo $A$ since $A$ fixes $E$.
In fact $a$ is independent of $k$ as $e$ centralizes $I$, and belongs
to $R\cap T_N$: conjugation fixes it since $kI$ and $eA$ are
$P$-fixed, and $a=[[k,t],t]$ with $[k,t]\in I$.
For $i=1,2$ we have

$$
 c_i\notin\langle z_i\rangle,\qquad
 \text{if }h_iA\text{ contains no involution, then }
 c_i\in a+\langle z_i\rangle . \tag{2}
$$

For the first assertion, otherwise $h_i$ fixes a hyperplane of $C$
and adjoining it to $H_M$ gives a larger top in $M$ by the CD weight.
For the second, by L3 §6 there is a largest-order elementary subgroup
$Q$ of $G_i$ not contained in $H$, and it lies in $H_i$. Recall why:
the largest orders in $G_j,N,M$ coincide by $W$-replacement, and the
families localize in their CD tops since their bottoms are elementary.
If one overgroup had only the family in $N$, all three would by counts,
and so would $M$ since $H_M\le G_0$, giving descent. Under the indicated
no-involution hypothesis $Q$ projects just to the line $h_ieA$.
Replacing $Q$ by $(Q\cap A)E$ shows $[E:Q\cap E]\le2$. As
$h_ie$ acts on $I$ with image of the difference $\langle z_i\rangle$
and moves $k$ by $c_i+a$, this proves (2).

## 2. The new parity test

Choose **any** isomorphism $f:M\to N$. It identifies $C$ with $B$,
$H_M$ with $H$, and induces $\bar f:V\to V'$. Let

$$
 L=\bar f^{-1}(DH/H),\qquad \chi:V\to\mathbf F_2,\quad
 \ker\chi=L,\qquad v=f^{-1}(u),\quad z_*=f^{-1}(z).
$$

Thus $\chi(x)=1$ means $f(x)^2\notin M$; it is **not** the original
parity of $x$. For every $x\in V$,

$$
 [v,x]=\chi(x)z_* . \tag{3}
$$

Here and below expressions such as $[C,L]$ use lifts in $M$; the action
factors through $V$. In particular $[C,L]=f^{-1}(F)$ since $[B,DH]=F$.
We have $L\ne Y$: otherwise $v\in C_C(D)=U$ contradicts (3).

**Lemma 1. Both $\chi(h_1)=\chi(h_2)=1$ is impossible.** Indeed
$v\notin I$, since otherwise its two equal nonzero differences
would lie in the disjoint lines $\langle z_i\rangle$. Take $k=v$.
Neither $h_iA$ can contain an involution, since its image under $f$
would be odd. Thus (2) and (3) give

$$
 z_*\in(a+\langle z_1\rangle)\cap(a+\langle z_2\rangle)=\{a\}.
$$

Then $T_M=[I,M]+[v,M]=F+\langle a\rangle\le T_N$, contradicting (1).
This argument does not use $s=1$ or the size of $Y$.

**Lemma 2. $|\Omega_1 Z(Y)|\ge4$.** If both parities are zero,
$\bar f(J)$ is a central Klein four in $Y$. If exactly one is odd
then $\chi(y)=1$. Consequently
$Y=(Y\cap L)\times\langle y\rangle$, and $Y\cap L$ is a nontrivial
2-group since $|Y|\ge4$. Its central involution supplies the other
direction. This excludes cyclic $Y$ and also all noncyclic $Y$ with
a unique central involution, without a bound on $|Y|$.

## 3. One odd image: forced centrality and separation

Relabel so $\chi(h_i)=0$, $\chi(h_j)=1$ for $\{i,j\}=\{1,2\}$.
By (2) we can and do adjust $k$ by $I$ to make $c_j=a$.
Write $Y_0=Y\cap L$, $F_0=[I,Y_0]$.

**Lemma 3.** $[T_M,M]=[T_N,N]=1$. In particular $V,V',Y$ are
elementary abelian.

Indeed $N=DH\langle f(h_j)\rangle$, and
$[B,f(h_j)]=f(\langle a,z_j\rangle)\le W$ is central in $N$. Thus
$T_N=F+f(\langle a,z_j\rangle)$, since $F$ is $P$-normal. Moreover
$f(h_j)$ fixes $T_N$: on $C$ the image of the difference for $h_j$
is central in $M$, but we need also that $h_j$ fixes the differences
for other elements. This follows because $h_j$ is central modulo $H_M$
and therefore its difference operator commutes with all operators of
$M$ on $C$, whose differences kill $\langle a,z_j\rangle$.
So $[T_N,N]=[F,D]\le[T_M,M]$, and (1) applies. The faithful action
of $V$ on $C$ now consists of operators $1+X$ with every product of
two differences zero, proving the last assertion.

**Lemma 4.** In this case

$$
 z_*=z_j,\quad z\notin F,\quad a=z,\quad
 T_M,T_N\le R,\quad [T_M:F]=[T_N:F]=4.
$$

First $v\in I$ by $[v,h_i]=0$ and (2), so (3) gives
$z_*=z_j$. We have

$$
 F=F_0+\langle z_i,z_j\rangle,\qquad
 F_0+\langle z_i\rangle\le f^{-1}(F)=[C,L].
$$

If $z\in F$, then $z_j\in f^{-1}(F)$, whence $F=f^{-1}(F)$ by
orders. But $T_M=[C,L]+\langle a,z_j\rangle\le T_N$, impossible.
Thus $z\notin F$, and $F_*=F_0+\langle z_i\rangle$ has index two in
both $F$ and $f^{-1}(F)$, with $z_j\notin F_*$. Also
$f^{-1}(F)\not\le T_N$, else again $T_M\le T_N$.

For $u_0=[k,t]\in I$, commutation of the actions of $t$ and $M$ on
$E$ gives $[u_0,d]=[g(d),t]$ and $[u_0,h_l]=[c_l,t]$.
The left sides belong to $F$ and the right sides to $\langle z\rangle$
because $T_M\le U$ by Lemma 3. Hence all vanish, giving $T_M\le R$
and $u_0\in U$. So $a=[u_0,t]=z$. Also $T_N\le W\cap I=R$.
Now $a\notin F$, $a\in T_N$, and $f^{-1}(F)$ supplies a further
direction outside $T_N$. Together with $T_M=f^{-1}(F)+\langle a,z_j\rangle$
this proves the two indices.

**Lemma 5 (rank-one replacement).** There is a choice $k\in C-I$
with $[k,h_j]=a$ and

$$
 [k,L]=\langle r\rangle,\qquad r=[k,h_i]\notin T_N .
$$

In particular $h_i A$ must contain an involution.

Proof. Put $I_0=I\cap\ker\lambda_j$. By (3), $I=I_0+\langle v\rangle$
with $v$ fixed by $L$ and moved by $y$ by $z_j$. Identify
$L=Y_0\oplus\langle h_i\rangle$ with
$Y=Y_0\oplus\langle y\rangle$. The commutator tensors on $I_0$ are
identical: $h_0$ fixes $I$, $h_j$ fixes $I_0$, and $y=h_0h_1h_2$.
Their output space is $F_*$. On the $M$ side the action of $L$ on $C$
has an extra **fixed** factor $\langle v\rangle$ and an extra input $k$;
on the $N$ side that of $Y$ on $B$ has an extra fixed factor
$\langle w\rangle$ and an extra input $v$. Count the elements with
commutator image of order exactly two under these actions. Counts agree
by $f$, and the contributions from $I_0+\langle v\rangle$ on the
first side and $I_0+\langle w\rangle$ on the second agree by the
identical restricted tensors. The second side has an additional such
element $v$, so the first has some $k'\in C-I$ of rank one on $L$.
Adding $v$ if needed restores $[k',h_j]=a$ without changing this rank.
Its image is nonzero on $h_i$ by (2), and must lie outside $T_N$
since $[C,L]\not\le T_N$ and $[I,L]=F_*\le T_N$. The involution
assertion follows by (2).

### One further closed subcase in the mixed branch

**Lemma 6.** In Lemma 5, $[k,Y_0]\ne1$. Thus $Y_0$ has a nontrivial
character $d\mapsto[k,d]$ with image $\langle r\rangle$ outside $T_N$.

Suppose $k$ fixes $Y_0$ in the sense $[k,Y_0]=1$. By (2) and the proof
there, a largest elementary subgroup $Q_i$ in $G_i$ not contained in $H$
must project onto $H_i/A$: otherwise its only exterior coset is
$h_i e A$ and the same replacement forces $c_i\in a+\langle z_i\rangle$.
Normalize $h_i\in Q_i$ without changing $h_iA$. Write $m$ for the common
largest elementary order in the overgroups and kernels. Then
$Q_i\cap A$ has order $m/4$, and $(Q_i\cap A)E$ has order $m$
since $h_i$ has fixed index four on $E$. Thus $m$ is also the largest
elementary order in $D$.

Here $p=f^{-1}(k)\in A$: it is in $H_M$, and $[p,H_M]=\langle z_j\rangle$
by $a=z=f(z_j)$. Were it outside $A$ its commutator with $w$ would be
$z_0\ne z_j$. We use the following finite set $\mathcal D$ of cosets
$dA\in Y$:

* there is an involution $x\in dA$ commuting with an elementary subgroup
  $Q\le A$ of order $m/4$.

Every member belongs to $Y_0$ since $f(x)$ is even. Consider such an $x$
in a **nonidentity** coset, or additionally $x=h_i$, $Q=Q_i\cap A$.
In either case $QE$ is elementary of order $m$: for $x\in D-A$ the
fixed index on $E$ is at least four, since otherwise adjoining $x$ to
$A$ and taking its fixed points on $E$ would attain or exceed the CD
maximum in $D$. Also $[E,x]=[C,x]$ as image spaces: $w$ centralizes
$D$ and its difference for $h_i$ is already in $[I,h_i]$.

We claim $f(x)H$ belongs to the copy of $\mathcal D$ in $DH/H$.

* If $f(Q)\not\le A$, multiply $f(x)$ as necessary by a commuting
  involution in $f(Q)-A$ to obtain $x'\in D$ with the same image modulo
  $H$. Then $x'A\in Y_0$ by parity of $f(x')$, so $k$ commutes with
  $x'$. It centralizes $f(Q)\cap A$ but is not in $f(Q)$ since it
  moves every element of $H-A$. Thus $(f(Q)\cap A)\langle k\rangle$
  is the required elementary subgroup.
* If $f(Q)\le A$, then $p$ centralizes $Q$ and $E$, hence $p\in QE$
  by maximality in $D$. It follows that
  $[k,f(x)]\in f([E,x])=[B,f(x)]\le F$. Write $f(x)A=d e^\epsilon A$
  with $d\in Y$. The difference on $k$ is
  $\chi(d)(r+a)+\epsilon a$, because $[k,y]=r+a$ and $[k,Y_0]=1$.
  The vectors $a,r$ are independent modulo $F$ by Lemmas 4–5.
  Thus $\chi(d)=\epsilon=0$, so $f(x)\in D$ and $f(Q)$ suffices.

The images $f(d)H$ of the nonidentity cosets in $\mathcal D$ already
exhaust the nonidentity part of that finite set by injectivity
($f^{-1}(H)\cap D=A$). The extra $h_i$ gives a distinct nonidentity
image because $h_i\notin DH_M$. This contradiction proves Lemma 6.

## 4. The smallest remaining quotient has central bottom commutators

**Lemma 7. If $[D:A]=4$ then $[T_M,M]=[T_N,N]=1$.** By Lemma 2,
$Y=C_2^2$, so $V,V'$ are elementary of rank three. This lemma does
not need the mixed hypothesis. Take $d$ complementary to $y$ in $Y$.
Write $D_1,T_1$ for the differences from the identity on $I$ for
$d,t$. They commute and square to zero; the difference for $y$
has zero product in either order with both, since $Z$ is central
and $h_i$ fixes $T_N$. Thus

$$
 [T_N,N]=\operatorname{im}(D_1T_1).
$$

On $C$ take the three differences for $h_1,h_2,d$. Their squares
are zero. The product of the first two vanishes: it is symmetric
since the actions commute and its image belongs to both distinct
lines $\langle z_i\rangle$ (all differences land in $I$).
Each of the two remaining pair products vanishes on $I$, and on $k$
has value

$$
 D_1 c_i=\lambda_i(g(d))z_i \quad(i=1,2).
$$

All triple products vanish. Hence the dimension $l$ of $[T_M,M]$
is exactly the number of nonzero pair products. For either action
take the intrinsic radical in its acting quotient, namely the elements
fixing the whole first commutator term. These radicals correspond under
$\bar f$. If $l>0$, the radical in $V'$ is just $\langle y\rangle$:
the nonzero product $D_1T_1$ tests the coefficients of $d,t$ separately.
If $l=2$, the radical in $V$ is zero (test against the three generators
and use independence of the two $z_i$), impossible.

Suppose $l=1$; let $i$ be the active index and $j$ the other.
The radical in $V$ is $\langle h_j\rangle$, so $\bar f(h_j)=y$.
Also $c_i$ is not fixed by $d$, hence not in $a+\langle z_i\rangle$.
By (2), $\bar f(h_i)$ belongs to $Y$, and therefore
$L=J$. We may now rechoose $d=\bar f(h_i)$ in $Y$: replacing $d$
by $dy$ does not change the two displayed products since $y$ fixes
both $c_i,c_j$ by the pair-product identities. Thus
$\dim\operatorname{im}D_1=2$ by transport of $[C,h_i]$.

The image of $D_1$ contains $z_i$ and the line $[T_N,N]$.
Also $F=Z+\operatorname{im}D_1$ has dimension at most three, while
$f^{-1}(F)=[C,J]=\langle Z,c_i,c_j\rangle$ has dimension at least
three because $c_i$ is not fixed by $d$. Thus both dimensions are
three, and $c_j\in Z$ since it is fixed by $d$. By (2),
$[C,h_j]=Z$, so $f(Z)=[B,y]=Z$. Consequently
$[T_N,N]=f(\langle z_i\rangle)\le Z$. Its line differs from
$\langle z_i\rangle$ by (1), so $\operatorname{im}D_1=Z$, contradicting
$\dim F=3$. This proves the lemma.
