# O6 line, both even, $s=1$, big — incidence and transport

**Partial, not a proof of the whole leaf.** In addition to the reviewed
closures this excludes the mixed rigid pattern (in fact any transport of
$H$ between lines $0,j$), one orientation of the single full line at
$|D/A|=4$, the rigid pattern at that order, and every Sat* case at
$|D/A|=8$. There are also order-free tests on Sat* and further small
two-full exclusions.

## 1. Inputs, notation, and common reductions

The assumptions throughout are those of `leaf_O6_line_evenEven_s1_big`
in `Skeleton.lean`, in particular **minimum** witness. Here are the
inputs from the reviewed `L3/leaf_O6_draft.md` §§1,2,5,6 and
`L4b/leaf_O6_line_evenEven_s1_big_draft.md` §1, Lemmas 1–7 (with its
review). $H_X,K_X$ are the greatest and least Chermak–Delgado (CD)
members of $X$. The CD maxima agree in the groups in question. We use
the following notation:

* $D=M\cap N$, $A=H_D$, $E=K_D=Z(A)$ elementary,
  $H=H_N=A\langle e\rangle$, $H_M=A\langle h_0\rangle$,
  $H_l=H_{G_l}=H\langle h_l\rangle$, $l=0,1,2$.
  Here $h_l\in M$, $y=h_0h_1h_2\in D$, and $e=t^2$ for an odd
  $t\in N$ with $[t,P]\le A$. Odd means odd residue modulo $M$;
  no involution is odd.
* $B=K_N=I+\langle w\rangle$, $C=K_M=I+\langle k\rangle$,
  $I=B\cap C=B_0$, $B_l=K_{G_l}$, $B=B_l+\langle w\rangle$,
  $E=B+C$. We write elementary groups additively. $R,U,W$ are the
  elementary centres of $P,M,N$ respectively, $U=R+\langle u\rangle
  \le I$, $W=R+\langle w\rangle$, $C_E(D)=UW$, $C_I(D)=U$.
  $C_P(A)=E$, $C_P(E)=A$, $C_P(B)=H$, $C_P(C)=H_M$ by CD duality.
* $Y=D/A$, $V=M/H_M=Y\times\langle h_1\rangle$,
  $V'=N/H=Y\times\langle t\rangle=G_l/H_l$ (last identification by
  inclusion). The complements here have order two. The images of
  $h_1,h_2$ span a four-group $J$ in $V$, with sum $y$.
  Also $P/A=Y\times C_2^2\times C_4$. Actions on $C,B,B_l$ factor
  faithfully through the respective quotients. The last two actions
  are identical after removing the fixed input $\langle w\rangle$
  from $B$. Write $\delta_x$ for subtraction of the identity from
  an action, called a *row*. Its image is the set of commutators,
  and its rank is the logarithm of the fixed index. Every nonzero
  row on the relevant bottom has rank at least two: otherwise adjoining
  its lift to the top and taking the fixed bottom attains or exceeds the
  CD maximum, contrary to greatestness.
* $z_l=[w,h_l]$, $z_0=z_1+z_2$, $Z=\langle z_1,z_2\rangle$ is a
  central plane. On $I$ the $h_1,h_2$ rows are $z_l\lambda_l$ with
  independent binary forms; $h_0$ fixes $I$.
  Write $a=[k,e]\ne0$, $c_l=[k,h_l]$ ($c_0=0$),
  $g(d)=[k,d]$ on $Y$, $u_0=[k,t]\in I$ and $z=[u,t]\ne0$.
  Then $a=[u_0,t]\in R$, $z\in R$ and $c_l\notin\langle z_l\rangle$
  for $l=1,2$ by the rank floor. The $h_l$ operators commute on $E$;
  the product of the $h_1,h_2$ differences is zero since its image
  lies in both distinct $z_l$ lines. Thus $g(y)=c_1+c_2$.
* Fix any isomorphism $f:M\to N$, with quotient map
  $\bar f:V\to V'$, $L=\bar f^{-1}(Y)=\ker\chi$, $Y_0=Y\cap L$,
  $v=f^{-1}(u)$ and $z_*=f^{-1}(z)$. Thus
  $[v,x]=\chi(x)z_*$, $L\ne Y$ since $C_C(D)=U$.
  Put $F=[I,D]\supseteq Z$, $F^*=[C,L]=f^{-1}(F)$,
  $T_M=[C,M]$, $T_N=[B,N]=[B_l,G_l]$. Then
  $[I,M]=F\le T_N$, $a\in T_N$, $[E,P]\le I$, every $h_l$ fixes
  $T_N$. In particular $T_M\not\le T_N$, and if the respective next
  terms $[T_M,M],[T_N,N]$ are comparable they vanish. Indeed comparable
  terms have equal orders and a common nonzero term gives descent.

Here and below **descent** means factoring by a nontrivial $P$-normal
subgroup of $D$ preserved by $f$ and suitable isomorphisms between the
three overgroups. This would preserve all the witness requirements at
smaller order. No arbitrary isomorphism is assumed to fix $A,H$, or $N$.

We recall the reductions in `L6/leaf_O6_line_evenEven_s1_big_draft.md`
(called L6 below). The intrinsic rule $[K_X,\Phi(X)]$ is
$[I,\Phi(Y)]$ on $N,G_l$ and $[C,\Phi(Y)]$ on $M$, by projection
of Frattini subgroups. Inclusion and equal orders force equality, so
descent and faithfulness give **$Y$ elementary**. All the nonzero
row ranks above are consequently ranks of involutory actions, but we
do **not** assume joint bilinearity unless second terms vanish.

Call $Y$ recognized if overgroup isomorphisms preserve it in $V'$.
Then they preserve $F$ and $\langle z\rangle$ by the rules
$[B_l,Y]$ and $[C_{B_l}(Y),G_l]$ since $C_{B_l}(Y)=U$.
In the **even** image case ($h_1,h_2\in L$) we have $v\in I$
by the rank floor on $h_1$ and $Y_0\ni y$. If $Y$ is recognized,
then $F^*\subseteq F+\langle a\rangle$ is impossible by L6
Proposition 3: the proof there does not need $a\in F^*$.
Indeed $F^*\le T_N$ makes the second terms comparable using one
complement $d$ to $L$ and $\delta_d^2=0$. Thus $T_M\le U$,
$T_N\le R$. Commuting $t$ with $L$ gives $u_0\in U+\langle v\rangle$;
if $u_0\notin U$, then $z_*=[u_0,d]=[g(d),t]=z$ for
$d\in Y-Y_0$, impossible. Hence $a=z$. If $a\in F$ descend by
$F=F^*$; otherwise $z_*\in F-F^*$, and
$F+\langle z\rangle=F^*+\langle z_*\rangle$ gives descent.

The **mixed** image case has $\chi(h_i)=0,\chi(h_j)=1$ for
$\{i,j\}=\{1,2\}$. These cases are exhaustive: if both are odd,
$v\notin I$ by the disjoint images on $I$, so take $k=v$.
Neither $h_lA$ contains an involution. By the largest-elementary
replacement below, $c_l\in a+\langle z_l\rangle$, so
$c_1=c_2=z_*=a$ and $T_M\le T_N$, impossible.

### Largest elementary transfer

We use the reviewed L6 §3 variable-cost transfer. Every $G_l$ has
an exterior elementary subgroup of the common maximum order $m$,
contained in $H_l$ (L3 §§2,6). Call $l=1,2$ **full** if some such
subgroup projects onto $H_l/A$. If a maximizer $Q$ meets $h_lA$,
that row has fixed index four on $E$, whereas
$[E:Q\cap E]\le[Q:Q\cap A]\le4$ by replacement by $(Q\cap A)E$.
So it is full. Otherwise the only exterior coset it meets is
$h_leA$ and the fixed index is at most two, giving
$c_l\in a+\langle z_l\rangle$. With at least one full line,
$m$ is also attained in $D$ and $p=f^{-1}(k)\in A-E$ by L3 §6.

Write $J_d=[I,d]$ for a single row image, $\gamma(d)=g(d)+F$,
$\alpha=a+F$. Then $\gamma$ is linear since the product correction
lies in $F$. With $n$ full lines, at least $n$ distinct nonzero
rows in $Y$ are **terminal**:
$$
g(d)+a\in J_d,\qquad deA\ \text{contains an involution}.
$$
For clarity, the returning rows $\mathcal D$ have an involution
in $dA$ commuting with some elementary $Q\le A$ of order
$m/[C:C_C(d)]$; hence $\mathcal D\subseteq Y_0$. Add the $n$
full rows to this source using the corresponding intersections with
$A$. Each source $x$ has $[E,x]=[C,x]$ and $QE$ of order $m$.
The map $\bar f$ injects this set into $Y$. For target $d$ the
cost $[C:C_C(d)]$ stays unchanged or doubles according as
$g(d)\in J_d$ or not. If $f(Q)\not\le A$, adjust the involution
by a commuting element of $f(Q)-A$ into $D$. Half of $f(Q)$ suffices
when cost doubles; otherwise adjoin a correction of $k$ by $I$
centralizing the adjusted involution. It is outside $f(Q)$ since it
moves every element of $H-A$. If $f(Q)\le A$, then $p$ centralizes
$QE$, so belongs to it by maximality. Thus $[k,f(x)]\in J_d$.
Either the image lies in $D$ and returns, or it is in $deA$ and
is terminal. At least $n$ images are outside $\mathcal D$.

## 2. CD counts and rigid frame

Use the corrected L5 review §§2–3 and the accepted parts of
`L6/leaf_O6_line_evenEven_s1_big_b_draft.md` (L6b), Lemmas J–S.
Count CD members of order $2|B_l|$, with inside count $n_E(l)$
in $E$ and outside count $o_l$. Only the sum is automatically
invariant. Modulo $B_l$, an inside generator is tested against
$e,h_l,h_le$ by the pairs of values on $w,k$,
$(0,a),(z_l,c_l),(z_l,c_l+a)$ respectively. Each rank-one map
contributes exactly one distinct kernel line. Thus
$$
n_E(0)=2+[a=z_0],\qquad n_E(l)=1+[c_l\in a+\langle z_l\rangle]
\quad(l=1,2).
$$
In general an outside generator $x$ has $x^2\in B_l$ and
$[H_l:C_{H_l}(x)]=2$ by the CD weight. When $n_E(l)=1$ it must
lie in $H-E$, since both exterior rows have rank two on $E$.

The intersection of the centralizers of all counted members is
intrinsic. On a line with at least two inside members the inside
intersection is $A$, and every outside member cuts it strictly by
$C_P(A)=E$. With only one inside member the inside intersection is
$H$. Consequently, if $o_0=0$, the full intersection on every line
has order $|A|$. Every line with at least two inside members then has
zero outside count, the same inside count as line 0, and intersection
$A$. A line with one inside member has intersection $A'\le H$
of index two there; all outside generators belong to a single coset
$xB$ because their join with $B$ centralizes $A'$ and
$|C_{G_l}(A')|=|E|$. That centralizer is elementary by transport.
This proves both L6b exclusions: no inside count two opposite a rigid
three, and at most two outside members on a one-inside line.

In fact whenever $o_0=0$, **every** isomorphism from line 0 to
line $l$ transports $H,B$ to themselves and $z_0$ to $z_l$.
Indeed $H=A\Phi(G_0)$ since $G_0/A=Y\times C_4\times C_2$;
the target intersection is contained in $H$, as is $\Phi(G_l)$,
so the transported $H$ is contained in and hence equals $H$.
Use $B=Z(H)$ and $[B,H_l]=\langle z_l\rangle$.
In particular **all three nonzero elements of $Z$ must agree on
every intrinsic test of the common bottom action**. A test using
$Y$ requires recognition, which we check separately when needed.
Thus, in **any** rigid case where $Y$ is recognized, $z\notin Z$:
the nonzero value on the intrinsic parity line is fixed. This
includes the case where the images of the involutions of $N$ span
$Y$, since every overgroup involution projects into $Y$.

If all $o_l=0$ (Sat*), the common count is two, so $a\notin Z$
by the table and rank floor, and one may arrange $c_1=c_2=a$
by correcting $k$ by $I$. Here $A,E$ are intrinsic. The elements
of $G_l/A$ killed by two project to $Y$, giving recognition.
L6b Lemma S transports also $h_0A$ to $h_leA$ ($l=1,2$) and
$[E,H]=\langle a\rangle$, and $[E,G_l]\le B_l$ by transport from
line 0. For the rank histogram in L6b S2, the repair is **subtraction**:
isomorphism preserves the total histogram on $G_l/A$ and the
histogram on $N/A$ is literally common by inclusion, without any
transport of $N$. Subtract to obtain the exterior histogram. On line
0 the image of $nh_0$ on $E$ is $\langle z_0\rangle+[E,n]$;
on line $l$ it is $\langle z_l\rangle+[E,ne]$ using $c_l=a$,
$[E,N]\le B_l$ and $w$ fixed by $N$. Reindex $n$ by $ne$.
None of the proofs needs invariance of the subset $N/A$.

## 3. Mixed: the rigid case is impossible

We use the reviewed L4b Lemmas 3–6 and L6 §§5–6, not the unverified
order estimates. In mixed both second terms vanish, $a=z\notin F$,
$z_*=z_j$, $v\in I$, $I=I_0+\langle v\rangle$ with
$I_0=I\cap\ker\lambda_j$, and $Y=Y_0+\langle y\rangle$,
$L=Y_0+\langle h_i\rangle$. We may choose $k$ with
$[k,h_j]=a$, $[k,h_i]=r\notin T_N$,
$[k,d]=\rho(d)r$ on $Y_0$ for a nonzero character $\rho$.
The inside pattern on $0,i,j$ is $(2,1,2)$, hence
$o_i=o_0+1=o_j+1$. At least one extra generator on $i$ can be
taken involutory by transporting the two elementary members on 0.

On $I_0$ put $D_d=\delta_d$, $P_i=z_i\lambda_i|_{I_0}$.
The shared tensor $\beta_0$ has rows $D_d,P_i$ on $Y_0,h_i$
or $Y_0,y$ respectively. Its output $F_0'$ does not contain $z_j$:
otherwise $F_0'=F$ gives $F\le F^*$ and $T_M\le T_N$ (L4b
Lemma 4, review repair). The two necessary L6 tests are:

1. Some $d_1\in Y_0$ has $\rho(d_1)=1$ and $\operatorname{rk}D_{d_1}=2$,
   with the rank-increasing failure of L6 §5. In particular its lift
   in $D$ is an involution commuting with an elementary subgroup of $H$
   of order $m/4$ meeting $H-A$. To recall the test, transfer rank-two
   rows in $\ker\rho$ with the commuting $m/4$ witness, plus $h_i$.
   A rank-two image with $[k,f(x)]\in F$ must lie in $D$ over
   $\ker\rho$: writing its residue as $d\,y^\nu e^\epsilon$ forces
   $\rho(d)=\nu=\epsilon$ and the all-one case makes $d+h_i$
   rank one. Otherwise adjust by $f(Q)-A$ as in §1; when $\rho=0$
   adjoin $k$ to return. The extra source forces a failure with
   $\rho=1$ and $[p,x]\notin T_M$.
2. The output dual of $\beta_0$ is spanned by functionals giving
   scalar forms of rank one. Indeed intersect the kernels of all
   rank-at-most-one contractions on the output. On $M$ the three
   independent extra coordinates $z_j,a,r$ separately have rank
   one, and the intersection equals that for $\beta_0$ by extension
   by zero. On $N$ restriction gives inclusion in the other direction;
   orders, removal of $w$ and descent give zero (L6 §6).

In particular $z_i\notin\operatorname{im}D_{d_1}$. Choose a rank-one
contraction $\ell$ nonzero on $z_i$ by test 2. If $z_i$ is in the
image then $\ell D_{d_1}=\lambda_i$ on $I_0$, so
$D_{d_1}+P_i=(1+z_i\ell)D_{d_1}$ has rank one. But $d_1+h_i$
annihilates $k,v$ and must have rank at least two.

**New obstruction.** There is no $b\in B$ whose $Y$-image is
exactly $\langle z_0\rangle$. Otherwise write $b=x+\epsilon v$
modulo $w$ with $x\in I_0$. Since $z_j\notin F_0'$, the $Y_0$
rows kill $x$, and evaluating at $y$ forces $\lambda_i(x)=1$.
Thus for every $d\in Y_0$ the image of $D_d+P_i$ contains $z_i$
and the entire image of $D_d$, strictly enlarging it at $d_1$.
But the row-rank multisets for $L$ on $C$ and $Y$ on $B$ agree by
$f$. For $\rho(d)=0$ the ranks of the two corresponding pairs
$(d,d+h_i)$ and $(d,d+y)$ agree. For $\rho(d)=1$, putting
$p_d=\operatorname{rk}D_d$, $q_d=\operatorname{rk}(D_d+P_i)$,
they are respectively
$$
(p_d+1,q_d),\qquad(p_d,q_d+1).
$$
The difference of sums of squares is $2\sum_{\rho(d)=1}(p_d-q_d)<0$,
a contradiction. In contrast $v$ has $Y$-image $\langle z_j\rangle$.

This even separates the lines using the **whole** action, without
recognition. Indeed $\bar f(h_i)\in Y_0$: in the rank-two transfer
above both the direct and adjusted returns give a row in $Y_0$,
as does the rank-increasing failure. Thus $[f^{-1}(v),h_i]=0$,
forcing $f^{-1}(v)\in I$. Consequently
$[v,f(h_j)]\in f(\langle z_j\rangle)=\langle a\rangle$.
Adding $u$ if necessary kills this last value and keeps the
$Y$-image $\langle z_j\rangle$. There is no full-action column
of image $\langle z_0\rangle$: it would have to vanish on $Y$,
so belong to $UW$, whose full image is just $\langle a\rangle$.
All these image tests agree on $B_l$ by removal of $w$.
Hence **no isomorphism $G_0\to G_j$ sends $z_0$ to $z_j$, or
preserves $H$**. In particular M-a ($o_0=0$) is excluded.

## 4. Even Sat*: a small-rank row must be absorbed

By §1 and $c_1=c_2=a$, some $g(d)$ on $Y_0$ is outside
$F+\langle a\rangle$ (L6 Corollary 4); this already excludes
$|Y|=4$. We prove that **also** some
$$
d\in Y_0-\langle y\rangle,\qquad
\operatorname{rk}\delta_d|_I\le3,\qquad
g(d)\in F+\langle a\rangle                                      \tag{1}
$$
is necessary. As $g(y)=0$, this excludes **all $|Y|=8$**.

Suppose (1) fails. Look at the action of $L$ on $C$; via $f$
this is the recognized $Y$ action on $B$. For a row $x$, its
right support is the annihilator in the input dual of its kernel.
All support tests below survive deletion of a fixed input summand:
every support then lies in the annihilator of the deleted summand.
Write $\kappa$ for the $k$ coordinate, extending the $\lambda_l$
on $I$ by zero on $k$. On $J$ the rows are
$$
z_1\lambda_1+a\kappa,\quad z_2\lambda_2+a\kappa,\quad
z_1\lambda_1+z_2\lambda_2 .
$$
These are rank two with pairwise image intersections the three
distinct lines $a,z_1,z_2$, and pairwise support intersections
the three axes $\kappa,\lambda_1,\lambda_2$.

Every other rank-two row in $L$ must be $d+h_1$ with
$d\in Y_0-\langle y\rangle$, restricting to rank one on $I$.
Indeed on $I$ the $d$ row has rank at least two; adding $h_1$
changes it by rank one. If either row has rank two on $C$, then
the $d$ rank on $I$ is at most three, and $g(d)$ escapes
$F+\langle a\rangle$. The $k$ value on either row then escapes
$F$, proving the assertion. Here $\delta_{h_1}$ kills the output
of $\delta_d$ on $C$ by commutation and centrality of $z_1,a$;
thus the row addition used here is valid even without bilinearity.

For an extra row write its restriction as $p\mu$ of rank one.
Adding either $h_l$ gives a nonzero $Y_0$ row, hence rank at least
two on $I$. Thus $p\ne z_1,z_2$ and $\mu\ne\lambda_1,\lambda_2$
on $I$. Two extras cannot sum to $y$: the two rank-one restrictions
would then have to span $Z$ in their outputs but only $z_0$ remains
available there. Since all extras lie outside $Y_0$, the only plane
all of whose nonzero rows have rank two is $J$.

Every rank-two row now has an intrinsic nonempty proper subset of its
three nonzero outputs. For a $J$ row take the two image intersections
with the other $J$ rows. For an extra row its right support contains
exactly one of the three intrinsic support axes of $J$, namely
$\kappa$, by restriction to $I$. Take the image of the kernel of
that functional under the row; this is the line $p$.

To obtain a test **on outputs alone**, even when isomorphisms move
the row, count membership in the three $J$ images. In each image
two values have count two and one has count one. For an extra row
use membership in the union of all the distinguished extra lines:
$p$ belongs, the other two outputs cannot belong since they escape
$F$ whereas every such line lies in $F$. Thus on **every** rank-two
row the three outputs are not all equivalent. The test transports from
$L$ to $Y$ and is common on the three overgroups. This contradicts
§2 at the row $y$ of $Y$, proving (1).

**Second order-free filter.** Start with $Y^{(0)}=Y$, and put
$$
F_j=[I,Y^{(j)}],\qquad
Y^{(j+1)}=\{d\in Y^{(j)}:g(d)\in F_j+\langle a\rangle\}.
$$
Each is a recognized subspace containing $y$. Indeed $F_j$ is
computable from $B_l$ and the preceding subspace. In the preimage
of that subspace in $G_l$ test the action on $E$ for image contained
in $F_j+\langle a\rangle$. This is independent of representative
because $[E,H_l]=\langle a,z_l\rangle$ and $Z\le F_j$ by the
induction hypothesis. It gives the displayed test since $w$ fixes
$D$, and the product correction for two $d$ lies in $F_j$.
Here $g(y)=0$. In particular (1) forces $|Y^{(1)}|\ge4$.

For any recognized plane $V_2=\langle y,d\rangle\le Y$,
the two intersections $J_d\cap Z$ and $J_{d+y}\cap Z$ must each
be zero or all of $Z$. Indeed count for each nonzero value in $Z$
the nonzero rows of $V_2$ containing it in their image. These
counts agree by §2. The $y$ row and each full intersection contribute
equally; at most two singleton intersections remain, so their total
cannot be a positive multiple of three. Equivalently, for
$r=\dim[I,V_2]$ both other ranks must belong to $\{r,r-2\}$,
since $\delta_{d+y}|_I=\delta_d|_I+\delta_y|_I$. This excludes,
for example, any iterated $Y^{(j)}$ of order four with combined
rank three and one other row of rank two.

## 5. Even with $|Y|=4$

Here $L=J$, $Y_0=\langle y\rangle$. Both second terms vanish by
L4b Lemma 7, so the actions on $C,B$ are bilinear with
$T_M\le U$, $T_N\le R$. In particular if $z\notin F$, then
$[u_0,d]=[g(d),t]\in F\cap\langle z\rangle=0$ for all $d\in Y$,
so $u_0\in U$ and $a=z$.

We use L6 Proposition 5 and Corollaries 6–8, as accepted with
the following repair. The first two give $F^*\not\le T_N$ since
otherwise recognition holds and the only possible terminal is $y$:
one nonfull row can be normalized to $c_j=a$, and the other would
have to escape $F+\langle a\rangle$ by §1, precluding that terminal.
Consequently at least one line is full; $\dim F=\dim F^*\in\{3,4\}$
since $F^*=Z+\langle c_1,c_2\rangle$. Corollary 7 excludes the
one-full dimension-three case. **Repair to its rank estimate:** in
its notation, on $I$ each row $d+l$, $l\in J$, takes $v$ to
$b\in Z-0$ while modulo $Z$ its image equals the nonzero image
of $d$ there. Thus its rank on $I$ is at least two, without using
a rank-three row. For $l=h_i,y$ the $k$ value escapes $F$, so
the rank on $C$ is at least three. The other intersection, kernel
and descent tests of that corollary then apply as reviewed.

### 5a. Dimension four: the two independent images

The $J$ rows of $C$ have ranks $2,2,3$ with the last row $y$;
indeed $c_1,c_2$ are independent modulo $Z$. Label so
$\bar f(h_i)=y$, $\bar f(h_j)=d$. Thus $y,d$ on $I$ have
disjoint two-dimensional images $Z,D_1=J_d$ spanning $F$, and
$d+y$ has rank three. Right supports of the first two intersect
in a line since they do on $J$ (the $k$ coordinate). Put
$$
b=z_*=[v,d],\qquad q=f(z_i).
$$
Then $f(z_j)=b$, and $q$ generates $\delta_y(\ker\delta_d)$
on $I$. Indeed on $J$ evaluation of either row on the other's
kernel gives exactly $z_i$ or $z_j$; transport, delete $w$, and
use $\delta_y(v)=0$, $\delta_d(v)=b\ne0$. In particular
$b\in D_1-Z$. Each $d+l$ on $I$, $l\in J$, has rank at least two
since modulo $Z$ it has full image $D_1$.

### 5b. One full, dimension four

In this case normalize the nonfull coefficient to $a$. The full
coefficient escapes $T_N$ since $F^*\not\le T_N$. Thus $y$ is
not terminal, $g(y)+a\notin Z$. If the full row maps to $y$,
it must return to $\mathcal D$, which would
put $y$ in $\mathcal D$ and force its image $d+y$ also to be a
source image. We detail the necessary check here rather than
assuming the full row is terminal. If the full row is $h_i$,
then $y\in\mathcal D$ and $d+y$ must be terminal. In particular
the $Y$-rows $y$ and $d+y$ have involution lifts in $N$, and
$Y$ is recognized. In either labeling write $h_s$ for the nonfull
row, $h_r$ for the full one.

If $a\in F$ then $z\in F$ (otherwise $a=z$), so
$b\in F^*\cap F=Z+\langle a\rangle$. Hence $a\in b+Z$.
If $a\notin F$ then $b\notin F^*$ and $a=z$.

**First suppose $h_r=h_j$.** The image $d$ is outside $Y_0$,
hence terminal and $g(d)\in a+D_1$. We claim $a\ne b$.
Otherwise $z=f(b)=f(c_i)\in Z-\langle q\rangle$.
Since $[u_0,d]=[g(d),t]\in D_1\cap\langle z\rangle=0$,
we have $[u_0,y]\in\langle q\rangle\cap\langle z\rangle=0$
as well. Thus $u_0\in U$, $a=z$, impossible.
It follows that $g(d)\notin D_1$. Besides $h_i,h_j$, the only
possible rank-two row on $C$ is $d+h_i$: the $d$ row has rank
three; $d+h_j,d+y$ escape $F$ on $k$ (using $a\in T_N$) and
their ranks on $I$ are at least two and exactly three respectively.
If there is an extra rank-two row, $h_i$ is the unique rank-two
row whose sums with both other rank-two rows have rank three:
the remaining pair sums to the rank-four $d+y$. Also that extra
row maps outside $Y$, so on every overgroup its image has no
involution lift, whereas $d=\bar f(h_j)$ has such a lift by fullness.
Thus $y,d$ are recognized individually when there is an extra.
With just two rank-two rows, $Y$ is their span; distinguishing
them individually is addressed below.

The intrinsic parity line $z$ distinguishes them when $a\in F$:
write $a=b+\zeta$ with $\zeta\in Z-0$. Then
$z=f(a)+f(\zeta)$ has its $Z$ component outside $\langle q\rangle$
and its $D_1$ component in $\langle b\rangle$. The two lines
$q,b$ are intrinsic in the respective images by the kernel test.
Thus the components prevent exchange. When $a\notin F$, we need
the following alternative marker for the two-row situation. On $M$,
the plane $\langle h_i,d\rangle$ has combined image
$\langle z_i,a\rangle+D_1$ of dimension four. Neither plane
other than $J$ through $h_j$ does: the $d$ row has rank three
with image $D_1+\langle a\rangle$ disjoint from
$\langle z_j,c_j\rangle$, and the $d+h_i$ row has rank at least
three with image in $D_1+\langle z_i\rangle$, again disjoint.
These tests transport via $f$ and deletion of $w$. Thus $y,d$
are individually recognized in all these cases.

Now $Z$, $\langle b\rangle$, $\langle z\rangle$ are all preserved
on the overgroups. For $a\in F$ descend by $Z+\langle b\rangle
=Z+\langle a\rangle$, since $f(Z)=\langle q,b\rangle$ and
$f(a)\in Z-\langle q\rangle$. For $a\notin F$ descend by
$Z+\langle b,a\rangle$ using also $f(b)=z=a$. Both subgroups
are $P$-normal: $b\in F\le T_N\le R$. **This closes $h_r=h_j$.**

**Now let $h_r=h_i$.** Here $a\notin F$. Otherwise $a=b+\zeta$
with $\zeta\in Z$, and
$z=f(a)+f(\zeta)$ has $D_1$ component outside $\langle b\rangle$
and $Z$ component in $\langle q\rangle$ since $f(a)=f(c_j)$.
But $[u_0,Y]\le\langle z\rangle$, by $[u_0,x]=[g(x),t]$
and $T_M\le U$. Thus $u_0$ kills $y$ and has $d$ value in
$\langle b\rangle$, hence zero. This gives $a=z$, impossible by
the $D_1$ component. Necessarily $a=z\notin F$,
$g(d+y)\in a+J_{d+y}$ and $g(d)\in c_i+J_{d+y}$.

### 5c. Two full, and common small-case markers

When both lines are full, $\bar f(h_i),\bar f(h_j)$ have
involution lifts in $N$ and span $Y$. All involutions of every
$G_l$ project into $Y$ by parity, so $Y$ is recognized, just as
in the remaining one-full orientation. The two terminals span $Y$,
so $g(Y)\subseteq F+\langle a\rangle$ and both $c_i,c_j$
are outside $T_N$ with the same residue modulo $F+\langle a\rangle$.

**No small rigid case remains.** For dimension four the two
rank-two rows in $Y$ have disjoint images. An automorphism of the
common $Y$ action taking $z_0$ to either other value in $Z$ must
fix the $y$ row, hence also the $d$ row, and therefore $q$.
It cannot realize both required transports in §2. For dimension
three the reviewed L6 Corollary 8 gives the special plane on $Y$:
three rank-two images with three distinct pairwise intersection
lines. Two values of $Z$ belong to two images and one to just one.
Again §2 is impossible. Thus $o_0>0$.

**Rank-one column test.** For dimension four in either remaining
case, $q=z_i$ is impossible. Indeed consider the set of nonzero
outputs of columns with image of order two on the **whole** acting
quotient. On $M$ such a column cannot be in $k+I$ since $c_i,c_j$
are independent modulo $Z$. On $I$ its two $J$ values belong to
distinct lines and the $d$ value lies in $D_1$ disjoint from $Z$.
Consequently the possibilities are exactly $b$ and, if
$q\in\{z_i,z_j\}$, also $q$: use the two kernel tests in §5a.
For $q=z_i$, the transported set on $N$ and all $G_l$ is
$\{z,q\}$, since $f(b)=z$ and $f(z_i)=q$. Its two entries are
distinct by injectivity. Recognition fixes $z$, hence also $q$,
and $\langle q\rangle$ gives descent.

For dimension three keep L6 Corollary 8: $c_i=c_j=c$ after
correction, $b=z_*\notin Z$, $F=Z+\langle b\rangle$,
$a=z\notin F$, $g(y)=0$, $g(d)=a$ after correction, and
$\bar f(y)\ne y$ by the repeated right-coordinate test there.
Label $\bar f(h_i)=y$, $\bar f(h_j)=d$. Put
$q=f(z_i)$, $s'=f(c)$; these are distinct nonzero values of
$Z$, with $q$ generating $Z\cap J_{d+y}$ and $s'$ generating
$Z\cap J_d$, and $f(z_j)=b$. The $Y$ action on $I$ has
independent input coordinates $\xi,\eta,\mu$ with
$$
\delta_y=q\xi+s'\eta,\qquad \delta_d=s'\eta+b\mu.
$$
This follows by transporting the $J$ rows and removing $w$.
Again a rank-one column in $M$ must belong to $I$, since on
$k+I$ the $h_i,d$ images are independent modulo $F$.
On $I$, the rank-one output set is precisely $b$ together with
those of $q,s'$ that are in $\{z_i,z_j\}$: if $\delta_y$ is nonzero
its value must be $z_i$ or $z_j$, and $\delta_d$ must be zero
or that same value, giving the stated condition and its converse.
Thus **$q=z_i,\ s'=z_0$ is impossible** by the same $\{z,q\}$
descent. This argument does not exclude $q=z_i,\ s'=z_j$,
where the extra line changes the test.

## 6. Exact residual split and checks

Retain the hypotheses and necessary tests of §§1–2 throughout.
There is no claim of realizability. In the notation of the L6b
review, M-a, N0.1 and N0.2 are excluded in the cases specified
above, not indiscriminately at larger orders.

* **Mixed, M-b only:** $o_0=o_j\ge1$, $o_i=o_0+1$,
  with §3's rank-increasing failure, rank-one contraction span,
  and no $H$-preserving transport between $0,j$.
* **Even, Sat\*:** $|Y|\ge16$ with both an escaping row in $Y_0$
  and an absorbed row (1), §2's rigid frame, $z\notin Z$ and the
  recognized-plane tests of §4.
* **Even, nonSat, $|Y|\ge8$:** either $o_0=0$ and the inside count
  on 0 is two with at least one one-inside line (N0.1), or $o_0=0$
  and the counts are $(3,1,1)$ (N0.2), or $o_0>0$ (N1). Retain
  §1's terminal count, §2's intersection cuts, and the recognition
  obstruction whenever applicable.
* **Even, $|Y|=4$:** all are N1, $F^*\not\le T_N$. In the labeling
  $\bar f(h_i)=y,\bar f(h_j)=d$, the possibilities are:
  1. one full ($i$), dimension four, $a=z\notin F$, $y\in\mathcal D$,
     $d+y$ terminal, $q\in\{z_j,z_0\}$;
  2. two full, dimension four, $q\in\{z_j,z_0\}$;
  3. two full, dimension three, the L6 Corollary 8 constraints and
     $(q,s')$ any ordered distinct pair in $Z-0$ except $(z_i,z_0)$.

GAP 4.16.1: `o6line_reviser.g` checks the mixed split-rank calculation
(6 tiny cases, 96 split rows, 234 equal ranks), 192 one-full tables
(32 extra rank-two rows and 40 two-row plane markers), 48 two-full
tables, six actual order-8192
class-two group sections, and the Sat* right-axis and no-pair tests
(65 extra rows, 3,120 ordered pairs). Of 3,890 rigid-plane tables,
290 passed the equal-incidence filter. The Sat* sum rank can be
**four** as well as three; the proof only excludes rank two.
I also reran `L6/o6line_screen.g` and `L6/o6big_b_lemmaJ.g`
successfully. These local checks
are not a witness enumeration or a substitute for the proofs.
