# L9 — O2: two-sided CD flags and the last mixed column

**Partial, not a whole-leaf proof.** This is `Skeleton.lean`'s
`Branch 2 1`, not the order-8192 problem with the same abbreviation.
The reductions below are for a least witness. All commutators use
$[u,v]=u^{-1}u^v$; a scalar and its order-two subgroup share a name.
All mathematical arguments are independent of the computational checks.

## 1. Entry point and conventions

I use the reviewed reductions of `L7/leaf_O2_draft.md` §§1–8, with
`L7/leaf_O2_review.md` §4. Here are the inputs needed below.

* $P=MN$, $M\cap N=D$, $P/D=C_4\times C_2^2$, and
  $\alpha:M\to N$ is an isomorphism. The three line groups $G_v$
  above $N$ are isomorphic. The even subgroup $K$ contains $M$ with
  index two. $H,A,B,F,B_v$ are the greatest Chermak–Delgado (CD)
  subgroups of $P,D,M,N,G_v$, respectively. They are normal in $P$
  with a common optimal measure. In their CD lattice $X^*=C_P(X)$,
  joins are products, duality reverses inclusions and preserves indices.
  Put $T=A^*=Z(A)$, $C=H^*=Z(H)$, $K_M=B^*$, $K_N=F^*$,
  $K_v=B_v^*$. All these bottoms are elementary.
  $W=Z(N)$, $R=Z(P)$, $T=K_M W$, $K_N=CW$ and
  $[W,M]=z\le R$ with the perfect pairing of $W/R$ and $M/D$.
* $H\le K$, $F=H\cap N$, $B_v=H\cap G_v$, $A=B\cap F=B\cap D$,
  $[H:F]=[H:B]=4$, $q=[F:A]=[B:A]=2$ or $4$.
  $H/A$ is elementary. Choose $x\in(H\cap M)-B$, in $F\cap D$
  if $q=4$. $[K_M,x]=E\le C$ and $x-1:K_M/C\to E$ is an
  isomorphism. $Q=P/H=N/F$ is elementary in all remaining cases,
  $f(gF)=\alpha^{-1}(g)H$, $\ker f=\langle\xi\rangle$,
  $\xi=\alpha(x)F\in Q_0=\operatorname{im}f=K/H$.
  $L_i=\ker f^i$ has dimension $i$ through the stationary index
  $l\ge2$; $L_l\cap Q_0=L_{l-1}$. $C_i=C^{L_i}$ satisfies
  $\alpha(C_{i-1})=C_iW$.
* The scalar colours and their multiplicities are those of
  `L6/leaf_O2_draft.md` §2. In particular two independent commuting
  scalar actors of colour $r$ modulo the centre of a CD group $J$
  force multiplicity at least four in $J$: the two lower covers
  obtained by adjoining them have disjoint dual upper covers.
  For $J^*\le J$ inside $A$ its multiplicities are bounded above
  by those of $A$. A nontrivial common intrinsic subgroup of the
  $G_v$ inside $D$, preserved by $\alpha$, is impossible by passage
  to the quotient, as in CASETREE F13 (one kernel isomorphism suffices).
* Write $W_i=\alpha^i(W)$ through the contacts, and
  $V_0=N$, $V_i=C_{V_{i-1}}(W_i)=\alpha(D\cap V_{i-1})$,
  $F_i=F\cap V_i$. The first contact on the plane is at $j$,
  with old colour $c=\alpha^j(z)$ and scalar actor $y_0\in K_M$
  detecting $x$ by $c$ and centralizing $V_j$; the odd-square
  line has first colour $b$ and second colour $c$.
  In the line case set $j=0$, $a=z$, $b=p=[T,F]$; in the plane
  case set $a=c$. The distance $k$ satisfies $\alpha^k(a)=b$.
  If $b\in E$ then $E=\langle a,b\rangle\le R$, $P'\le A$,
  $[K_M,P]\le C$, and $k\le l$. There is an involution
  $s\in W_{j+k}$ on the odd-square line with scalar action $b$
  on $V_{j+k-1}$. The two colours of the line case are distinct
  and $k\ge2$ by L7 §4 (a first scalar in $A$ of colour $p$
  would kill $A$ and odd squares).

For the use of the L7 flag argument here, the stable summand is
$S=f^l(Q)$, $Q=L_l\oplus S$. The fixed-codimension identity of
`L2/leaf_O2_draft.md` §2 gives $c(L_l)=2l$ and
$c(Q)=2l+c(S)$ by $l$ iterations, hence $C=C^{L_l}+C^S$.
Operators commute since $H$ centralizes $C$. Thus in computing the
image of a stable element from a fixed space of earlier stable steps
one may always use vectors in $C^{L_l}$ (discard the $C^S$ part).
The extra $\xi$-fixed restriction under transport therefore costs
nothing, and $f|_S$ is bijective, so the stable records are
$\alpha$-invariant. This supplies the stable-record clarification
in the review. In applying L7 §6 one takes $e_l\in T$ first and
then $[s,e_l]=1$ to conclude $e_l\in K_N$. For the two involution
directions used in L7 §7.2 the third coset has square
$[\beta,u]=r\ne1$ since $U_j^*$ is central elementary in $U_j$.
No full-frame hypothesis, orientation result for rank one, or
unreviewed L6 contact alternative is assumed.

## 2. Two-sided flags: a class-two reduction for the entire commuting line

In this section $q=2$, $k\ge2$. In particular $H\cap D=A$ and
$[T,B]=z$. The following extends the short intersecting-pair
calculation without assuming that the distance is two.

Choose $u_0\in W$ mapping to $s$ in $k$ steps and put
$u_i=\alpha^i(u_0)$, $u_k=s$. Take $v_k=y\in K_M$ moved by $s$,
and put $v_i=\alpha^{-(k-i)}(y)$. These backward steps exist:
the preimage of $y$ is in $B$, and each $v_i$ for $0<i<k$
centralizes $W$ by shifting the test to $[y,W_{k-i}]=1$, since
$W_{k-i}\le A$. Thus $v_i\in A$ and one can continue. We have
$v_0=m\in B-A$, since $[v_0,u_0]=z$, and, writing
$z_i=\alpha^i(z)$,

$$
 [v_i,u_i]=z_i,\qquad [v_i,u_h]=1\ (h<i).
 \tag{1}
$$

The $u$'s commute pairwise, as do the $v$'s, by shifting back to
$W$ or forward to $y$. Every intermediate $z_i$ has multiplicity
two in $A$ and lies in $R$ by L7 §§4,7. All these elements $u_i,v_i$
are involutions. In particular $u_1,\ldots,u_{k-1}$ and
$v_1,\ldots,v_{k-1}$ are independent separately modulo $T$;
their two spans there have trivial intersection by testing against
the $u_i$ in increasing order and using (1).

Write

$$
 U_{h-1}=C_A(u_1,\ldots,u_{h-1}),\qquad
 J_{i+1}=C_A(v_{i+1},\ldots,v_{k-1}).
$$

The actor $u_h$ is scalar $z_h$ on $U_{h-1}$, for $1\le h\le k$.
Indeed the successive $W_i$ have rank one on the preceding $F_{i-1}$
and the chosen $u_i$ supplies that rank by (1) using $v_i$
(at the last step use $y$). Thus $U_{h-1}=A\cap F_{h-1}$
and the assertion follows from transport. Dually $v_i$ is scalar
$z_i$ on $J_{i+1}$ for $0\le i<k$: for $a'\in J_{i+1}$,
the consecutive tests against $v_{k-1},\ldots,v_{i+1}$ keep the
successive images in $A$, since $C_F(y)=A$. The last image in
$F$ pairs with $y$ by at most $p$, proving the assertion.
These tests give CD pairs at every step: adjoining a new actor to
the dual costs index two and cuts the centralizer by two by (1).
In particular the dual of $U_{h-1}$ is $T\langle u_1,\ldots,u_{h-1}\rangle$
and the analogous statement holds in reverse for $J_{i+1}$.

**Triangular commutators.** For $1\le h<k$,

$$
 [m,u_h]\in T,\qquad [v_{k-h},s]\in T. \tag{2}
$$

First prove $[m,u_h]\in T\langle u_1,\ldots,u_{h-1}\rangle$ by
induction. In $B$ take the CD product of
$T\langle u_1,\ldots,u_h\rangle$ and
$T\langle v_0,\ldots,v_{k-1}\rangle$. The last enlargement by
$m=v_0$ is optimal: $m$ normalizes $T$, commutes with the other
$v_i$, and acts by $z$ on $J_1$ with $u_0$ detecting it.
Omitting $m$ or $u_h$ separately gives two index-two subgroups of
the product, by (1) and the product formula. Thus their intersection
contains $d=[m,u_h]$, so

$$
 d\in T\langle u_1,\ldots,u_{h-1}\rangle\langle v_1,\ldots,v_{k-1}\rangle .
$$

The inductive hypothesis says $m$ normalizes the first factor,
which $u_h$ centralizes. Hence $d$ centralizes that factor as well.
Testing against $u_1,\ldots,u_{h-1}$ in order removes all
$v_i$ for $i<h$. What remains is elementary by (1), so $d^2=1$.
Consequently $u_h^m$ commutes with $u_h$. Both act by $z_h$ on
$U_{h-1}$, which $m$ normalizes. Independence modulo its centre
would cost four copies of $z_h$, impossible. Thus the desired
inclusion follows. Reversing $u,v$ and the indices, working in $F$
with $s$, gives $[v_{k-h},s]\in T\langle v_{k-h+1},\ldots,v_{k-1}\rangle$.
The same CD argument applies since $s$ normalizes $T$ and acts
on $U_{k-1}$ by $p$.

Now $\alpha(T)=K_N W_1\le T\langle u_1\rangle$ (use rank one on
$F$), and likewise $\alpha^{-1}(T)\le T\langle v_{k-1}\rangle$
by the reverse scalar test. Transport $d$ forward $k-h$ times:
it becomes $[v_{k-h},s]$ and lies in $T\langle u_1,\ldots,u_{k-1}\rangle$.
Intersecting the two spans shows $[v_{k-h},s]\in T$; transporting
back and intersecting proves $d\in T$. The same forward and backward
bounds show $[v_i,u_j]\in T$ whenever $0\le i<j\le k$ except
possibly $(i,j)=(0,k)$: shift (2) from both endpoints of that
diagonal.

**The corner and the third term.** Put
$X=C_A(u_1,\ldots,u_{k-1},v_1,\ldots,v_{k-1})$. The CD product
$L$ of the two internal spans over $T$ has $L^*=X$ and $L\cap X=T$
by testing first against the $u$'s and then against the $v$'s in
reverse order. Thus $A=LX$ by optimality. On $X$ the actions of
$m,s$ are by $z,p$ respectively, hence $[m,s]\in A$ centralizes
$X$. On each internal $u_h$ their commutator acts by at most $p$:
$s$ fixes $u_h$, $m$ moves it by a member of $T$, and $[T,s]=p$
is central. Similarly it acts on each internal $v_h$ by at most $z$.
In the expression for $[m,s]$ in $LX$ a first nonzero $v_i$
coefficient would give $z_i\ne p$ on $u_i$, and a last nonzero
$u_i$ coefficient would give $z_i\ne z$ on $v_i$. Therefore
$[m,s]\in T$. It is fixed by $m,s$ since two involutions invert
their commutator.

This also makes $[m,u_h]$ fixed by $s$ and $[v_i,s]$ fixed by $m$
by comparing the two conjugation orders; each is fixed by its own
two endpoints. Hence $[m,A],[s,A]$ are central in
$B_m=\langle A,m,s\rangle$, using $A=LX$. It follows that
$\gamma_3(B_m)=\gamma_3(B)=\gamma_3(F)=\gamma_3(A)$.
Every other $B_v$ contains $F$ and is isomorphic to $B_m$, so the
same third term occurs in all of them. Descent forces it trivial.
Consequently all three line tops have class at most two. As their
centres are elementary, $\Phi(A),[A,s]\le C$ by intersection over
all three tops. In contrast $[A,m]$ is a priori central in $B_m$, and
$[A,x]$ in $B_x$. In $H/C$ the subgroup $T/C$ is central,
and $[A,x]\le K_x\le T$. Thus $A/T$ is centralized by $m,x$;
their commutator centralizes $A$ modulo $C$, but we need more.
For $a'\in A$, write $[a',m]C=\mu w_m C$,
$[a',x]C=\nu w_x C$ additively, where $w_v C$ spans $K_v/C$.
Then $[a',mx]\in K_{mx}$ forces $\mu=\nu$.
Comparing $a'^{mx}$ and $a'^{xm}$ now gives equality, since the two
extra commutators are both $z^\mu$ by the perfect pairing.
Thus $[m,x]$ centralizes $A$ and belongs to $T$. Note that
$[a',m]\in K_M\cap K_N$.

For $a'\in X$ or a $v_i$, $\mu=0$ since $[m,X]\le z$ and $m$
fixes all $v_i$. For $u_h$ the element $[u_h,x]$ lies in $K_x$.
The decomposition $[u_h,m]\in K_m$ alone is insufficient to conclude
that either commutator lies in $C$. We remove this bit in §4.

## 3. The last mixed column (both $E=\langle a,b\rangle$ families)

Write $z_i=\alpha^i(a)$ here, also on the plane, so $z_k=b$.
Suppose $k<l$. The following sharpens the band argument of L7 §7.3:
the **first row anywhere** with a mixed term must be $l-k>k$,
and its first such column must be $l$. In particular both families
require $k=l$ or $l>2k$.

Choose $g_0=x$ in $F_{j-1}\cap xA$ on the plane (using the old
representative to specify the coset) and as usual on the line.
Recursively put $g_i=\alpha(g_{i-1})s^{\epsilon_i}$, adjusting
into $D$ up to $i=l-1$, and $\epsilon_l=0$. This is possible since
the successive images in $Q$ have heights $1,\ldots,l$. On the plane
all $g_i$ for $i\ge1$ are in $V_j$, by the recursion and
$s\in V_j$. Write $D_i$ for their differences on $T$. Choose
$y\in K_M$ detecting $s,x$ both by $b$ as in L7 §7, and put
$d_i=D_i y\in C$. Then

$$
 D_i d_j=D_j d_i,\qquad D_i d_i=0\ (i<l),\quad D_l d_l=b.
$$

Here and below an index $j$ in an array is independent of the
first-contact index. These identities use $P'\le A$ and the even-
and odd-square laws. There are coordinates $r_h,k_h$ for
$C_{h-1}/C_h$ with

$$
 D_v r_h=\delta_{vh}z_h,\quad D_h k_h=z_{h+k},\quad
 D_v k_h=\alpha^h(d_{v-h})\quad(v>h).
$$

Indeed start with $y$ for $k_0$ and either $w_0\in W\cap K_M$
detecting $x$ by $z$ (line) or $y_0$ (plane) for $r_0$.
Each step applies $\alpha$ then removes a $W$ factor, which does
not affect later tests against $N$. The initial actor for $r_0$
kills all $g_i$ with $1\le i<l$ by $D$-membership or the $V_j$
choice. The coordinates and the stated iterates are therefore
defined exactly as in L7 (10)–(11). Set
$\Pi_h=D_h C_{h-1}=\langle z_h,z_{h+k}\rangle$.
By L7 §7 the $z_{k+1},\ldots,z_{k+l}$ are independent modulo the
colour subgroup $S_*$; the $z_0,\ldots,z_k$ are distinct colours
in $S_*$. All these $z$'s are in $R$. Thus for $h<v$ the planes
intersect trivially unless $v=h+k$, when they meet in $z_v$.
Also $b\notin\Pi_l$.

Some mixed term is nonzero, else $d_l\in C_{l-1}$, impossible.
Take **least $i$ over the entire array** with $D_i d_v\ne0$ for
some $v>i$, then least such $v$. Thus *every* $d_h$ belongs to
$C_{i-1}$, and $d_i\in C_{v-1}$. Hence $v=i+k$,
$D_i d_v=D_v d_i=z_v$ and $d_v=k_i\bmod C_i$.

For $1\le s\le l-i$ expand $D_{i+s}d_v$ in these coordinates.
Its first term is $\alpha^i(d_s)$ and the rest is in
$$
 \Pi_{i+s}+\sum_{u=1}^{s-1}\langle\alpha^{i+u}(d_{s-u})\rangle .
$$
For $s<k$, the opposite side $D_v d_{i+s}$ belongs to $\Pi_v$
if $d_{i+s}\in C_{v-1}$; we do not assume this. Rather, for
$s<k$ use the following additional observation. If some column
$v'<v$ has a mixed entry, take the earliest such column and its
first row $i'$. Then $i'\ge i$, and the zero earlier columns
put the common nonzero entry in $\Pi_{i'}\cap\Pi_{v'}$, forcing
$v'=i'+k\ge v$. Thus there are no such columns and the claimed
$\Pi_v$ bound holds. For $s=k$ the opposite side is the diagonal,
zero unless $v=l$, when it is $b$. For $s>k$ expand $D_v d_{i+s}$
using $d_{i+s}\in C_{i-1}$, obtaining
$$
 \Pi_v+\sum_{u=0}^{k-1}\langle\alpha^{i+u}(d_{k-u})\rangle .
$$
The crucial point is that **all** the subscripts $k-u$ are now
strictly smaller than $s$.

If $i\le k$, the equations up through $s=i$ pull back $i$ times,
the exceptional diagonal contributing $z_{k-i}$ if present. By
induction $d_s$ is in the span of $z_0,\ldots,z_{2k+s-1}$:
the planes pull back to $\Pi_s,\Pi_k$, and the additional shifts
are $\alpha^u(d_{s-u})$. These indices exist because $s\le l-i$
and $2k+s-1\le k+l$ for $s\le i$, $i+k\le l$.
Then $d_i\in R$, absurd.

Thus $i>k$. If $v=l$, the equation at $s=k$ gives
$$
 d_k\in \alpha^{-i}(b)+\langle z_1,\ldots,z_{3k-1}\rangle.
$$
The preimage exists by the equation: the other terms all have
actual $i$-fold preimages. This case requires $i=l-k>k$.

### 3.1. The no-wrap argument for $v<l$

Suppose $v<l$ and put $L=l-i>k$. Change the second coordinate
at level $i$ to $k_i^*=d_v$, and at the higher levels propagate it
forward by $\alpha$ and projection to $C$ as before. At the lower
levels use $\alpha^{-1}$ repeatedly, possible by
$\alpha(C_{h-1})=C_hW$. These choices satisfy, for $0\le s\le L$,
$1\le h\le l-s$,
$$
 D_{h+s} k_h^*=\alpha^h(P_s),\qquad P_0=z_k.
$$
Indeed the steps shift the two indices together and the removed
$W$ factors have no action against $N$; for the last pullback at
level one take $\alpha^{-1}(k_1^*)\in K_M$ and pair against $g_s$,
using $g_0=x$. Thus all stated iterates are actual elements.
In particular the new coordinates still form a basis modulo each
next fixed space. Write $e_a=z_a$ in the following coefficient
calculation. By the zero earlier columns and the diagonal at $v$,
$$
 P_s=A_s e_k+B_s e_{2k}\quad(0<s<k),\qquad P_k=0.
 \tag{3}
$$
For $k<s\le L$ use $D_{i+s}d_v=D_v d_{i+s}$, expanding the right
side in the new coordinates from $i$ to $v$, then pulling back $i$
times. This gives
$$
 P_s\in\langle e_k,e_{2k},\,\alpha^u(P_{k-u}):1\le u<k\rangle.
 \tag{4}
$$
All indices in (3)–(4) are at most $3k-1\le k+l$.

Let $r$ be the first $s$ in $(0,k)$ with $B_s=1$. If none exists,
(3)–(4) involve only indices $\le k+s$ for each $P_s$. Expanding
$D_l d_l$ from $C_{i-1}$ therefore uses only $e_h$ for
$i\le h\le k+l$. As $i>k$ this contradicts $D_l d_l=b$ by
independence modulo $S_*$. Assume henceforth $r$ exists. Then the
upper bound for $P_s$ is $k+s+(k-r)$: when $s<k$ use (3), and
when $s>k$ use $2k+u\le 3k-r$ in (4).

**Short remainder $L<k+r$.** For rows and columns numbered
$0,\ldots,L$ let $K_{h,t}$ and $R_{h,t}$ be the coefficients of
$k^*_{i+h},r_{i+h}$ in $d_{i+t}$. The symmetric matrix after
pullback of its entries $D_{i+s}d_{i+t}$ by $i$ steps has form
$$
 M_{s,t}=e_s R_{s,t}+\sum_{h=0}^s \alpha^h(P_{s-h})K_{h,t}.
 \tag{5}
$$
Here $M_{L,L}=\alpha^{-i}(b)$ exists by the formula. The upper
index in (5) is at most $2k+L-r\le k+l$. In particular every
coefficient at an index strictly larger than $k$ can be compared
unambiguously; at $k$ use $b\notin S_A$ and the independence of
the later terms.

For $0\le u<k$, $K_{u,t}$ vanishes unless $t=u+k$. Prove this
by increasing $u$. Compare the coefficient of $e_{k+u}$ in
$M_{u,t}$ and $M_{t,u}$. On the first side it is exactly
$K_{u,t}$: a lower $h$ in (3) has $k+h<k+u$ or
$2k+h>k+u$. In particular $K_{u,u}=0$ by the zero diagonal.
On the second side $K_{h,u}$ with $h<u$ is zero by induction.
Terms with $h>u$ have lower index at least $k+h$, by (3)–(4).
Only the $R$ term at $t=k+u$ is available.

In $M_{L,L}$ the only possible $h<k$ in the sum is now $L-k$,
whose term vanishes by $P_k=0$. For $h\ge k$, $L-h<r$, so (3)
uses only index $k$ (including $P_0$). The whole expression has
indices from $L$ or $k+h$ through $k+L$; applying $\alpha^i$ stays
within $k+l$ and gives $b$ as a sum of later terms, impossible.

**Long remainder $L\ge k+r$.** We show that the longer tail, up
through $e_{2k+l-r}$, really exists and is independent modulo
$S_*$. For $s=r$ in (3), all the iterates $\alpha^h(P_r)$ through
$h=l-r$ are defined in $C$. Subtract the known $A_r e_{k+h}$;
this constructs $e_{2k+h}$ successively through the asserted end,
all in $R$ since applying $\alpha$ to an element of $R$ lands in
$W$ and the expression is in $C$.

Use the intrinsic rank flag of L7 §7: at each step take the span
of all $q$ whose action on the preceding fixed space has rank at
most two. Its nil part advances by exactly $t$, truncated at $l$,
where $t\le r$ is the first positive $s$ with $P_s\ne0$.
Indeed from $L_d$ the pure vectors of heights $d+1,\ldots,d+t$
in the chosen basis have image $\Pi_h$ at their respective heights
$h$, by the zero earlier $P_s$. A vector of height $h>d+t$
already records $\Pi_h$ from $C_{h-1}$. If it contains a lower
coordinate $q_b$ with $d<b<h$, testing on $r_b$ gives $z_b$
outside $\Pi_h$. Otherwise $k^*_{h-t}$ gives
$\alpha^{h-t}(P_t)$ outside $\Pi_h$ since $0<t<k$ and (3)
has distinct shifted indices. The independence here requires only
indices through $k+l$ when a term of index $>k+l$ is absent.
When $B_t=1$ a higher index could occur; to justify the test even
then, pull the proposed inclusion back $h-t$ times. It says
$P_t\in\Pi_t$, impossible by (3). Stable components are separated
as in §1. This proves the flag assertion without assuming
independence of the extended tail.

Choose the first multiple $e$ of $t$ at least $i-1$. Then
$i-1\le e\le i+r-2\le l-k$. At this flag stage add the **whole**
image of the current fixed space under $Q$ to the intrinsic
$S_*(\mathcal P+Y)$ of L7 §7, where $\mathcal P=\sum_{h=1}^l\Pi_h$
and $Y$ denotes the stable record. This is intrinsic using
$K_v$ and $G_v/B_v$; the extra central factor of $K_v$ is
irrelevant. Its stable part is again $\alpha$-stable by §1.
The nil addition is $[C_e,L_l]$ by the direct separation of the
actions. It is contained in the span through $e_{2k+l-r}$ by
the bound for $P_s$, since $h>e$ implies $l-h\le L$.
Conversely it supplies every new tail term by the test with $P_r$
at $l-k<h\le l-r$. Thus the common intrinsic subgroup is precisely
$S_*$ times the full tail and a stable record. A first dependence
of that tail modulo $S_*$ would make its span with $S_*$ invariant
under $\alpha$ (the first dependent term allows the next shift;
$\alpha(S_*)=S_F\langle z_{k+1}\rangle$), giving descent. This
proves the claimed independence.

Finally $D_l d_l$ expands using $r_h,k_h^*$ for $h\ge i$.
All its indices exceed $k$ and are at most $2k+l-r$, a final
contradiction. This proves the last-column assertion in §3.

## 4. The commuting line cannot have $k=l$

Retain the line notation $u_i,v_i,m,s,y$ of §2 and the chain
$g_0=x,g_1,\ldots,g_l=t$ of §3, also when $k=l$. In the latter
case all mixed differences on $y$ vanish by L7 §7. We have
$g_h\in V_{\min(h-1,k-1)}$ for $h\ge1$ by induction:
$\alpha(D\cap V_d)=V_{d+1}$ and $s$ lies in $V_{k-1}$.
Consequently $t$ fixes all internal $u_h$, and
$t^2\in s U_{k-1}$ since $F_{k-1}\cap A=U_{k-1}$.

**Triangular action.** For any $g\in V_{k-1}$,
$$
 [v_h,g]\in T\langle v_{h+1},\ldots,v_{k-1}\rangle
 \quad(1\le h<k),\qquad
 [m,g]\in K_M\langle v_1,\ldots,v_{k-1}\rangle . \tag{6}
$$
To see the first assertion descend in $h$. By induction $g$
normalizes $J_{h+1}$, so $v_h^g$ acts there by $z_h$.
Both $u_h$ and $v_h$ are in this group, and $g$ fixes $u_h$.
If $v_h^g$ is independent of $v_h$ modulo $J_{h+1}^*$ they must
be noncommuting, by the multiplicity bound. In fact this is
impossible. Write $v_h^g$ in the decomposition $LX$ of §2. Its
component in $X$ acts on $X$ by at most $z_h$ and is therefore
central in $X$: in $J_{h+1}$ a noncentral scalar
component in $X$ commutes with $v_h$ and would give a second
independent commuting scalar actor there, impossible. Indeed its
membership in the centre of $J_{h+1}$ would already imply
centrality on $X$.

Testing $v_h^g$ against the $u_j$ for $j\le h$ shows the
$v$-coefficients below $h$ vanish and that at $h$ is one.
Membership in $J_{h+1}$ removes $u_j$ for $j>h$ by descending
tests against $v_j$. Since it acts scalarly on all $v_j$,
the largest remaining $u$-index must be $h$ if there is one.
But a coefficient one there gives square $z_h$ by (1), since
all higher $v$'s commute with $u_h$. This proves the first
assertion. For $m$ the difference lies in $A$ and acts on $J_1$
by at most $z$. Since $J_1$ is the product of $X$ and the internal
$v$'s, a last nonzero $u$-coefficient is impossible. An $X$-component
moving $X$ by $z$ would act by $z$ on $A=LX$, contradicting the
absence of $z$ there. Thus the difference lies in
$T\langle v_1,\ldots,v_{k-1}\rangle$, an elementary subgroup.
It is fixed by $m$ since $(m^g)^2=1$, giving the second assertion.

It follows that
$$
 [A,g]\le J_1\cap C_A(m)\qquad(g\in V_{k-1}).
 \tag{7}
$$
In fact $g$ normalizes $X$, since it fixes the $u$'s and preserves
the span of the $v$'s over $T$. Thus (6) gives the first inclusion
on all generators of $A$. The difference $[m,g]$ centralizes $X$
and all $v_h$, and also all $v_h^g$ by (6). Thus
$[a^g,m]=[a^g,m^g]=[a,m]$ for $a\in X$ or $a=v_h$, since
these commutators are in $z$. For $u_h$ use $u_h^g=u_h$.
These generators suffice since $C_A(m)$ is normal in $A$
($[A,m]\le T$).

**Bit elimination.** Assume $h$ is least with $\mu(u_h)=1$, and
put $d=k-h$. For $0\le r\le d$ let $a_r=\alpha^{r-d}(t^2)$.
Then $a_r\in A$ for $r<d$ by $t^2\in F_{k-1}$.
The tests of $a_0$ against $v_j$ for $h\le j<k$ are trivial if
$j>h$ (shift forward $k-j$ steps to test against $y$ on $A$)
and give $z_h$ if $j=h$ (test $y$ against the odd square).
Thus in the $LX$ decomposition of $a_0$ the $u$-coefficients
above $h$ vanish and that at $h$ is one. Hence $\mu(a_0)=1$.
It follows that $[a_0,x]\in K_x-C$ and is moved by $m$,
so is in $T-K_M$.

Now shift $[a_r,g_r]$ forward one step at a time. At each step
the adjustment by $s$ contributes an element of $C$, since
$[F,s]\le C$ on the line (use $F=\langle A,s\rangle$).
The groups $T\langle u_1,\ldots,u_r\rangle$ for $r<k$ are
centralized by $s$ except for the central image $p$ on $T$.
The first image of $[a_0,x]$ is in $T u_1$: it is in
$\alpha(T)\le T\langle u_1\rangle$ and not in $T$, since
$\alpha^{-1}(T)\cap T=K_M$ (the latter contains $K_M$, has
index at most two in $T$, and equality with $T$ would contradict
the nontrivial action of $u_1$ on $A$). Each subsequent step
preserves the leading shifted coefficient, since
$\alpha(T)\le T\langle u_1\rangle$. Therefore
$[t^2,g_d]$ has $u_d$-coefficient one.
But $[g_d,t]\in A$ since $P'\le A$, so
$[g_d,t^2]\in\Phi(A)[A,t]\le J_1$ by (7), a contradiction.
This proves
$$
 [A,m],[A,x],[A,s]\le C. \tag{8}
$$

**Collapse of the corner.** Since $[x,t]\in A$, (7) gives
$[x,t^2]\in C_A(m)$, using $\Phi(A)\le C$.
Thus $[x,s]\in C_A(m)$ by $t^2\in sA$ and (8).
It belongs to $K_x$ by the class-two conclusion for $B_x$, hence
to $C$ by the perfect pairing. The argument with $mx$ in place
of $x$ gives $[mx,s]\in C$ as well, and so $[m,s]\in C$.
Take an exterior maximum of $G_x$ in $B_x$ (L7 §1). It cannot
contain a member of $xA$ unless its projection on
$B_x/A=\langle xA,sA\rangle$ has dimension two: in dimension one
it would lie in $M$, contrary to the CD top $B$. In every case
it therefore has a member in $xsA$. Its square is trivial, so
$x^2\in C$ by (8) and $\Phi(A)\le C$. The same holds for $mx$.
As $[m,x]\in T$ is fixed by $m$ and $x^2$ centralizes $m$,
it is fixed by $x$ too, hence belongs to $C$ by
$C_{K_M}(x)=C$. We have proved the stronger uniform conclusion
$$
 \Phi(H)\le C.
 \tag{9}
$$

If $k=l$, pull $t\in V_{k-1}$ back $k$ times to $x'\in M$.
The quotient recursion gives $x' H=1$ (its image is
$f^k(tF)$), hence $x'\in H$. By (9), $(x')^2\in C$. But
$\alpha(C)\le T$ and $\alpha(T)\le T\langle u_1\rangle$ give
$t^2\in T\langle u_1,\ldots,u_{k-1}\rangle\le A$, impossible.
This eliminates the entire equality band of R1.3.

## 5. The equality band on the plane, without a second tight line

Suppose $q=4$, $k=l$. This includes the one-tight-line case: the
construction of $s$ in L7 §7.1 needs only $k\le l$, not $b\in E$,
once that numerical condition is supplied. We will use **no**
isomorphism between line groups in the smaller configuration below.

### 5.1. Induced line data

Use a circle for local data, and keep $X^*$ for CD duality:
$$
 P^\circ=V_{j-1},\quad M^\circ=D\cap V_{j-1},\quad
 N^\circ=V_j,\quad H^\circ=F_{j-1},\quad
 B^\circ=A\cap F_{j-1},\quad F^\circ=F_j,\quad A^\circ=A\cap F_j .
$$
Here $\alpha$ maps $M^\circ,B^\circ$ onto $N^\circ,F^\circ$.
The local top groups have the CD duals
$$
 C^\circ=K_N W_1\cdots W_{j-1},\quad
 K_M^\circ=T W_1\cdots W_{j-1},\quad
 K_N^\circ=C^\circ W_j,\quad T^\circ=K_M^\circ W_j .
$$
These follow from L7 §2 by the fixed-index equalities and taking
meets. All are elementary: the $W_i$ through $j$ lie in $A$,
commute pairwise, and centralize $T$. The groups just listed as
tops are CD members of the original $P$ and contain their duals.
The term “local” does not presume a new minimal witness.

Indeed $W^\circ=W_j$ on $H^\circ$ has rank two with scalar $c$,
and on $B^\circ$ has rank one. Its kernel on $H^\circ$ is
$F^\circ$. Thus $[B^\circ:A^\circ]=[F^\circ:A^\circ]=2$,
$[H^\circ:F^\circ]=4$, and the local first colour $c$ is absent
in $A^\circ$: the step $A^\circ<B^\circ$ uses both copies from
$A$ when its dual is included. The final colour $b$ is absent too.
We have $(P^\circ)'\le A^\circ$ since $P'\le A$ (L7 §7.4,
including $b\notin E$), and $W_j$ acts on $V_{j-1}$ by a central
scalar. The groups $A^\circ,B^\circ,F^\circ,H^\circ$ are normal
in $P^\circ$ by these formulas and their descriptions. In particular
the duals are normalized as well. $H^\circ/A^\circ$ is elementary:
the subgroup $F^\circ/A^\circ$ has order two, $H^\circ/B^\circ$
is the old plane, and $H^\circ/F^\circ$ is elementary by the
scalar pairing, with $B^\circ\cap F^\circ=A^\circ$.

Choose $x\in F_{j-1}\cap xA$ as follows. If a maximum projects
onto the plane, L7 §2 gives an involution there. Otherwise take an
involution $d$ on the other tight direction in $F_{j-1}$ (support
preservation, L7 §2) and set $x=ds$. Then $x$ or $xs$ is an
involution. In either case $x\in M^\circ$ and $x\notin B^\circ$.
The map $x-1$ on $K_M^\circ/C^\circ$ is still injective:
the earlier $W$'s centralize $V_{j-1}$ and the original kernel
on $T$ is $K_N$. Of particular importance,
$$
 [K_M^\circ\cap K_N^\circ,x]\le c,
 \tag{10}
$$
since $K_N^\circ=C^\circ W_j$. This works even when $E$ is
not central.

For the rest of §5 omit the circles. Thus the local first colour is
$z=c$, the last is $p=b$, and $u_h$ is from the original $W_{j+h}$.
The $V_h$ used locally are the original $V_{j+h}$, and similarly
for $F_h$. This follows from the centralizer tests (all earlier
$W$'s already centralize $V_j$). The argument of §2 through (2)
and the corner computation applies unchanged: it uses just these
CD pairs, the scalar tests on the indicated flags and the two
absent colours. In particular $A=LX$, and
$$
 [m,A],[s,A]\le T,\qquad
 [v_i,u_h]\in T\cap C_P(m)\cap C_P(s)\quad(0\le i<h\le k).
 \tag{11}
$$
For internal pairs the fixedness follows by conjugating the
commutator, since $m$ fixes $v_i$ and $s$ fixes $u_h$ and the
other changes are in $T$. The corner and edge cases were checked
in §2. The groups $K_M,K_N$ here are precisely $C_T(m),C_T(s)$.
Also (6)–(7) hold: their proofs require no class-two hypothesis
on $A$, only the flags and the absent first colour.

### 5.2. Action of the extra direction

Choose $g_0=x,g_i=\alpha(g_{i-1})s^{\epsilon_i}$ as in §3,
using the **original** $Q$ and evenness test. These elements
for $i\ge1$ lie in the local $V_{\min(i-1,k-1)}$.
We show first that
$$
 [u_h,x]\in T\langle u_1,\ldots,u_{h-1}\rangle,\qquad
 [v_h,x]\in T\langle v_{h+1},\ldots,v_{k-1}\rangle
 \quad(0<h<k).
 \tag{12}
$$
Induct upwards for the first formula. The induction makes $x$
normalize $U_{h-1}$, so $u_h^x$ acts on it by $z_h$. Unless
the desired conclusion holds, it and $u_h$ are independent
modulo the centre and hence noncommuting. In the decomposition
of $u_h^x$ inside $U_{h-1}$ the $X$-part is central in $X$
by the commuting-actor argument of (6). The $v$-indices are
at least $h$, and that at $h$ has coefficient one. A highest
$u$-index greater than $h$ is excluded by testing against the
corresponding $v$ (which lies in $U_{h-1}$). The coefficient of
$u_h$ must be zero, since otherwise the square is $z_h$.
Consequently $[u_h,x]$ has leading $u$-term $u_h$, other $u$-terms
strictly earlier, and possible $v$-terms only at indices at least $h$.

Shift this commutator $k-h$ times, comparing to
$[u_{h+r},g_r]$ after $r$ steps. Adjustments by $s$ conjugate
the commutator by $s$ since $s$ commutes with each $u$. Before
the final step all factors are in $A$, and the conjugation costs
at most $T$ by (11). A $T$ factor introduced at any stage can
advance by at most one $u$-index per step. A $v$-term travels
to $v_k=y\in T$ and then advances by the same bound. Only the
leading $u_h$ can therefore reach $s$ at step $k-h$. The last
commutator would be outside $A$, impossible since $P'\le A$
in the local notation. This proves the first inclusion. Now descend
for the second exactly as in (6): the pairing against $u_h$ still
gives $z_h$ since the lower $u$'s commute with $v_h$, and the
induction for $x$ and $x^{-1}$ preserves the lower flag.

In fact all the off-diagonal coefficients in (12) vanish. Compare
the commutator $[v_i,u_h]$ before and after $x$, in order of
increasing $h-i>0$ for internal indices. By (11) and (10) the
change belongs to $z$. In the expansion, terms of shorter gap
have already vanished in (12), and those of longer gap pair
trivially by (1), also in the product of the two correction terms.
Thus the change is a sum of the coefficient at $u_i$ times $z_i$
and that at $v_h$ times $z_h$. The colours $z,z_i,z_h$ are
independent: any relation among $z_0,\ldots,z_{k-1}$ shifts until
its largest index reaches $k$, contradicting $b\notin S_A$ in
the **original** notation. Hence both coefficients vanish.

As in the proof of (6), $[m,x]\in T\langle v_1,\ldots,v_{k-1}\rangle$:
$x$ normalizes $J_1$ and the first colour is absent. Its action
on each $u_h$ lies in $z$: compare $u_h^{mx},u_h^{xm}$ using
$[u_h,x]\in T$, (10) and (11). A first nonzero $v$-coefficient
is therefore impossible. So $[m,x]\in T$ and
$$
 [[u_h,x],m]=[[u_h,m],x]\in z .
 \tag{13}
$$
Moreover $x$ normalizes $X$ and $[X,x]$ centralizes $m$ by
the same comparison since $[m,X]\le z$. Also $[v_i,x]$ centralizes
$m$ since $[v_i,m]=1$.

### 5.3. Finish

If (13) is nonzero for a least $h$, take $d=k-h$ and $a_r$
as in §4. Again $a_0$ has leading $u_h$-term. Thus
$[a_0,x]\in X$ and is moved by $m$: the $X$-part contributes
nothing by the preceding paragraph, the internal terms contribute
by (13), and $T$ centralizes $X$. The first shift is in
$X u_1$, since $\alpha(X)\le X\langle u_1\rangle$:
indeed it is in $A$ by the test against $v_{k-1}$, commutes with
the $u$'s and with all $v_i$ for $i\ge2$, and testing against
$v_1=\alpha(m)$ detects the nontrivial coefficient. Subsequent
shifts preserve the leading term, with adjustments by $s$ contributing
at most $T$ by (11). This again contradicts
$[g_d,t^2]\in\Phi(A)[A,t]\le J_1$; here $\Phi(A)\le J_1$ follows
from $A=LX$, $[L,L]\le T$ and $L/T$ elementary. Hence
$[A,x]\le C_A(m)$.

Now $[x,t^2]\in C_A(m)$ by (7), since $[m,A]\le T$ is elementary
and central in $A$, so $\Phi(A)\le C_A(m)$. The same is true of
$[x,s]$ by $t^2\in sA$ and $[A,x]\le C_A(m)$ (conjugating an
element of $A$ by $A$ does not change its commutator with $m$).
If $x$ is not itself an involution, $(xs)^2=1$ implies $x^2$
is a commutator of $x,s$ or its inverse. Thus $[m,x^2]=1$.
This remains true of **every** member $x'$ of $xB$: write it
as $x m^\epsilon a$ with $a\in A$, use $[m,x]\in T$ fixed by
$m$, $[A,x],[A,m]\le C_A(m)$, and $\Phi(A)\le C_A(m)$.

Finally $\alpha^{-k}(t)$ exists and lies in the local $M$.
Its original $H$-coset is trivial by the chosen nil chain, so it
lies in $H^\circ=F_{j-1}$ since it belongs to $V_{j-1}\le N$
in the original notation. It is **not** in the local $B$:
otherwise its first image would belong to the original $F$, whereas
$f^{k-1}(tF)$ is nontrivial. Thus it is in $xB$ (the local
$H\cap M$ has index two over $B$). Transporting the equality
$[m,(\alpha^{-k}(t))^2]=1$ forward $k$ times yields
$[y,t^2]=1$, contrary to the final colour $b$. This proves the
plane equality-band exclusion, including $b\notin E$ when $k=l$.

## 6. Greater distance on the one-tight-line plane

Suppose $k>l$; by L7 this requires $b\notin E$, hence whole-plane
support. There is still a rank-one pairing of $W_{j+k}$ on
$F_{j+k-1}$: the pre-contact induction of L7 §7.1 needs no
numerical bound until its claim about the availability of an odd
element at the final step. We exclude both kinds of second contact.

### 6.1. Exterior

Assume it has an exterior member $s$. The local construction of
§5.1, including (11), still applies. Again omit circles. Take
an odd $t$ in the local $V_{l-1}$ over a vector of height $l$ in
the original $L_l$: L7 §7.1 gives a complement to $L_{l-1}$ in
the original $Q$, hence such a lift. As at the end of §5,
$x'=\alpha^{-l}(t)\in xB$. Use an involution $x$ in this coset
from whole-plane support. Set $d=k-l>0$. For $d\le h<k$,
$$
 [v_h,x']^2=1,
$$
since its image after $k-h\le l$ shifts is a commutator with
$y\in T$, which is normal elementary in the local group.
Descending in $h$ now gives
$[v_h,x']\in T\langle v_{h+1},\ldots,v_{k-1}\rangle$:
the current $J_{h+1}$ is normalized by induction, and $v_h^{x'}$
commutes with $v_h$ by the square test. Independence of the
two actors is impossible by the multiplicity bound.

In fact $[v_h,x']\in T$ for $d\le h<k$. The following restricted
version of the coefficient argument in §5.2 avoids assuming
triangularity on indices below $d$. For $d\le n<k$, test $u_n^{x'}$
against $v_j^{x'}$ for $j>n$ in descending order. It commutes
with all of these and therefore has no $u$-coefficient above
$n$. The test at $j=n$ gives coefficient one. This suffices:
the $X$ and $v$ components of $u_n^{x'}$ commute with every
$v_j^{x'}$, so cannot affect the pairing. For $d\le h<n<k$
compare $[v_h,u_n]^{x'}$ with $[v_h^{x'},u_n^{x'}]$, in order of
increasing $n-h$. By (11) the change belongs to $z$ (use
$x'\in xB$ in (10)). As in §5.2 the only remaining terms are
the two coefficients at the opposite indices times $z_h,z_n$.
Both vanish by independence. This proves the assertion.

For $a'\in B$ we have $[v_d,a']\in T\cap C_T(m)\cap C_T(s)$:
use $B=\langle m,L,X\rangle$ and (11). Since $[v_d,x']\in T$,
the commutators of $v_d$ with $x',x$ differ by this same subgroup
($B$ centralizes $K_M=C_T(m)$ and $[T,B]\le z$). To be precise
one can write $x=a'x'$ and use
$[v_d,a'x']=[v_d,x'][v_d,a']^{x'}$; the subgroup in question is
normal under $x'$ by (10). The two square commutators can also
differ by the $B$-action on $[v_d,x']$, which again costs only $z$.
Thus $[v_d,(x')^2]\in z$ since $x^2=1$. But shifting $l$ times
gives $[y,t^2]=b$, so $[v_d,(x')^2]=z_d\ne z$, a contradiction.

### 6.2. Interior: opposite scalar flags on the same space

Continue in local notation. Now $W_k$ is interior. Choose
$u_k\in W_k$ moving $F_{k-1}$ and follow its preimages $u_i$.
Each $u_i$ supplies the rank-one test on $F_{i-1}$, by the
recursion $F_i=\alpha(A\cap F_{i-1})$ for $i\ge1$.
For $1\le i<k$ this test is nonzero on
$U_{i-1}=C_A(u_1,\ldots,u_{i-1})=A\cap F_{i-1}$ by L7 §7.1.
As in §2 its dual is $T\langle u_1,\ldots,u_{i-1}\rangle$;
in particular the $u_i$ for $0<i<k$ are independent modulo $T$.
The final actor $u_k$ centralizes $U_{k-1}$ since $p=b$ is
absent in $A$, so
$$
 u_k\in T\langle u_1,\ldots,u_{k-1}\rangle.
$$
Write $v_k=y\in K_M$ for a direction moving $F$ by $p$.
The $u_i$ for $i<k$ centralize $F_{k-1}$ and $F_{k-1}A=F$;
therefore
$y\in u_k K_N\langle u_1,\ldots,u_{k-1}\rangle$.

Put $v_h=\alpha^{-(k-h)}y$ for $1\le h<k$. As in §2 these
involutions exist in $A$ by the centralization tests against the
local $W$. They commute pairwise. We claim
$$
 v_h\in u_h T\langle u_1,\ldots,u_{h-1}\rangle
                   \langle v_{h+1},\ldots,v_{k-1}\rangle .
 \tag{15}
$$
For $h=k-1$ pull back the preceding expression for $y$ using
$\alpha^{-1}(K_N)=K_M$ and $u_0\in T$. For earlier indices pull
back once more, noting that
$\alpha^{-1}(T)=K_M\langle v_{k-1}\rangle$ since
$T=K_N\langle y\rangle$. Thus (15) holds by descending induction;
all its factors lie in the same elementary group
$T\langle u_1,\ldots,u_{k-1}\rangle$. It follows that multiplying
$v_h$ by a product of the strictly later $v$'s gives an actor
$v'_h\in u_h T\langle u_1,\ldots,u_{h-1}\rangle$.

In fact **$v'_h$ acts on all of $B$ by the scalar $z_h$.**
It does so on $U_{h-1}$ by its expression using $u_h$. It also
does so on $J=C_B(v_{h+1},\ldots,v_{k-1})$ by the backward
test: successive images of a member of $J$ stay in $A$ as
long as required by the tests against $y$, and its last image
is in $F$. Multiplication by the later $v$'s does not affect
this test. These two subgroups generate $B$. Indeed $J$ contains
the centralizer in $B$ of the span of the later $v$'s over
$K_M$. This span is a CD member by successively adjoining the
actors in descending order: at each stage the fixed index is
at most two by the scalar test, and exactly two by optimality
and independence from (15). Its dual is $J$. By the triangular
basis change (15) its intersection with $U_{h-1}^*$ is $K_M$,
so $J U_{h-1}=B$. This proves the scalar assertion.

Take $t,x',d$ as in §6.1. Descending from $k-1$ to $d$, we
have $[v_h,x']\in K_M$. Indeed its square is one by the transport
test in §6.1, which used only $t$ and $y$. Assuming the assertion
for higher indices, $[v'_h,x']$ likewise squares to one: it differs
from $[v_h,x']$ by a product of commutators in $K_M$ and
conjugations by later $v$'s, all centralizing $K_M$.
The two involutions $v'_h,(v'_h)^{x'}$ thus commute and act by
$z_h$ on $B$, which is normalized by $x'$. This colour has
multiplicity two in $B$ (it already has two in $A$ and the new
colour is $z$). Hence $[v'_h,x']\in K_M$ by the commuting-actor
test. Removing the later factors gives the required assertion.

Finally $[v'_d,(x')^2]=z_d$: the original $v_d$ gives that value
by transporting to $[y,t^2]=b$, and the later $v$'s kill the
square by transporting to earlier squares in $A$.
But this commutator is unchanged on replacing $x'$ by any member
of $x'B$, because $[v'_d,x']\in Z(B)$ and $[v'_d,B]\le z_d$
is central elementary and fixed by $x'$. The available involution
$x$ gives a contradiction. This excludes $k>l$.

## 7. A centrality consequence in the long mixed case

Suppose $b\in E$ and $k<l$. Set $i=l-k>k$. The first-column
conclusion of §3 says $D_a d_b=0$ for all $1\le a,b<l$ (here
$a,b$ are array indices). Consequently $[C,L_l,L_l]=1$.
Indeed every coordinate $r_h$ gives central images, and the
only other images beyond $\Pi_h$ are $\alpha^h(d_{v-h})$ for
$v>h$. Differences of height at most $h$ kill these because
$d_{v-h}\in C$ and the images in the coordinate formula lie
in $C$ throughout. A higher difference shifts back $h$ times
to $D_{a-h}d_{v-h}=0$. The fixed remainder $C_l$ contributes
nothing.

The stable summand contributes $[C,S,S]$, which is
$\alpha$-stable: use $\alpha([C,S])=[C,S]$ from §1 and
$f(S)=S$. Mixed images vanish by the fixed-space decomposition.
Thus $[C,Q,Q]=[C,S,S]$ is intrinsic as $[K_v,G_v,G_v]$,
so descent gives
$$
 [C,Q]\le R,\qquad [K_M,M]\le Z(M).
 \tag{14}
$$
The second assertion follows by transport, since
$[K_N,N]=[C,Q]$. Nevertheless $[K_M,M]\not\le R$:
$d_i=[y,g_i]$ with $g_i\in D$ satisfies $D_l d_i=z_l\ne0$.
Also $a=z_0\in[C,Q]$. In fact shift the last display preceding
§3.1 by $i-k$ steps: $\alpha^{i-k}d_k$ occurs as a coordinate
image, and equals $z_0$ modulo $z_1,\ldots,z_{k+l}$, all of
which occur in the planes $\Pi_h$. This derivation uses the
full original $C,Q$, not a quotient of the induced configuration.
