# O4.strictEven.fullLarge — L7, uniform direction

**Partial, not a proof of False.** The new cuts are the word test (§3),
the compulsory replacement of the marked kernel **on every line** when
the last kernel terms agree (§4), its rank-two obstruction (§5), and the
class-three power test (§6). In particular rows I–III cannot survive with
at most two independent class-size-two characters on the CD bottom, regardless
of the augmentation length or of whether the even group can be recovered.
The final table specifies the remaining cases. No computation below
assumes that an example with all the hypotheses exists.

## 1. Setup and inherited exclusions

Assume the hypotheses of `leaf_O4_strictEven_fullLarge` in
`Skeleton.lean`: minimum witness, `Branch 1 1`, plane, $b=s=1$,
`strictEven`, $2a=e\ge16$, $k\ge4$. I use the reviewed L2 O4 setup,
L3 `leaf_O4_strictEven_draft.md` §§1–5,7–8, L4b
`leaf_O4_strictEven_fullLarge_draft.md` §1 and its $k=4$ exclusion,
and the L5 and both L6 drafts of this same leaf with their reviews.
Below “L6b” means `L6/leaf_O4_strictEven_fullLarge_b_draft.md`, not
the other L6 proof. No use is made of L3 §9.

Use the CD notation

$$
H=H_M,\quad J=H_N,\quad B=Z(H),\quad C=Z(J),\quad
D=M\cap N,\quad F=H\cap D,\quad L=J\cap D,\quad X=H\cap J,
$$
$$
T=B\cap D,\quad T_0=B\cap J,\quad C_0=C\cap D,\quad C_1=C\cap H .
$$

Here $B,C$ are the CD bottoms and $J,C$ are also the top and bottom of
each $G_v$. These subgroups are normal in $P$. The full-product equalities
and centralizer facts are

$$
D=FL,\quad H=FB,\quad J=LC,\quad M=DB=HL,\quad P=NB,
\quad FJ=D\langle t^2\rangle,\qquad N/D=\langle tD\rangle\simeq C_4,
$$
$$
C_P(B)=H,\quad C_P(C)=J,\quad C_P(T_0)=HC,\quad
[C:C_0]=2,\quad [B:T_0]=[C:C_1]=4a/k,\quad [T:T_0]=a/k.
$$

The three lines are $G_v=N\langle b_v\rangle$ for nonzero
$v=b_v T\in B/T\simeq C_2^2$. Each has an involution outside $N$
(CASETREE F4). In particular **its quotient character with kernel $N$
does not lift to a homomorphism to $C_4$**. All involutions are even,
i.e. in $M\langle t^2\rangle$, since $P/M$ is cyclic of order four.

The full centres are elementary:
$U=Z(M)=B\cap C$, $W=Z(N)$, $R=Z(P)=Z(G_v)=U\cap W$,
$[U:R]=[W:R]=2$. Also $Z(D)=UW$, $C_C(F)=UW$. Choose
$u\in U-R$, $w\in W-R$; then $z=[u,t]\in R-\{1\}$ and
$v\mapsto z_v=[w,b_v]$ is an injection onto a plane $Z\le R$.
All even elements fix $U$. For example $Z(G_v)\cap N=C_W(b_v)=R$;
the full-centre assertions and their elementary nature are L3 §2.
The strict CD estimate for $J<Y\le N$ or $J<Y\le G_v$ is
$[C:C_C(Y)]>[Y:J]$; otherwise $(Y,C_C(Y))$ would reach the
optimal weight beyond the CD top. In particular any $b_v$ acts
on $C$ with fixed index at least four. Use the analogous estimate
for $H$ in $M$.

Write $B$ additively when using integral augmentation ideals $\Delta$.
We have $[B,P]\le T$, $[B,L]\le T_0$, $[B,C]\le U$ and $2B\le T_0$.
The latter follows by doubling the pairing with $C$, since $U$ is
elementary and centralized by both groups. Thus $\Delta_N^2 B\le T_0$:
on the elementary quotient $B/T_0$, $N$ acts through $N/FJ$ of
order two. The actions of $M,D,L$ on $B$ coincide, and
$\Delta_J^i B=\Delta_L^i B$ for $i\ge2$ even on single vectors,
since $C$-differences land in $U$ and kill $T_0$.

Set

$$
c=\operatorname{cl}(M)=\operatorname{cl}(N),\quad
\ell=\min\{i:\Delta_L^i B=0\},\quad
p=\min\{i:DZ_i(M)=M\},\quad m=\log_2 k ,
$$
$$
K_D=\gamma_c(D),\quad K_M=\gamma_c(M),\quad K_N=\gamma_c(N).
$$

$Z_i$ is the upper central series. These $K$'s are **last lower
central terms**, not CD bottoms. By L3 §3, $\ell\ge3$: the elements
of $B$ whose differences under $M$ lie in $U$ do not even supplement
$D$. Throughout, a nontrivial common kernel subgroup in $D$ preserved
by the chosen kernel isomorphism and by an isomorphism between each
pair of lines gives a smaller witness, by passing to the quotient
(CASETREE F13). It suffices to use intrinsic rules, possibly different
on kernels and lines. We will also use the actual isomorphism criterion
without any assumption that $N$ is marked on the lines.

## 2. Consolidated L5–L6 tests

These are necessary throughout, before applying the new cuts.

* $k\ge8$. By L6b §§2,3,6,
  $c-1\le p\le\ell\le c$, $\Delta_L^{m-1}(T_0/U)=0$,
  $\ell\le m+1$. The group $A=L/(XC_0)$ of order $k$ is noncyclic
  and acts faithfully on $T_0$ with fixed subgroup $U$; the action
  need not be faithful on $T_0/U$. For $A_1\le A$,
  $[T_0:C_{T_0}(A_1)]\ge|A_1|$ by the optimal pair $(HC,T_0)$.
  $T_0/U$ is noncyclic. For any $gH\in M/H$ of order $2^d$, $d\ge2$,
  $4^{d-1}\le[T_0:C_{T_0}(g)]\le k$. If $p=c-1$, L6b (2) gives
  $K_D=K_M=K_N$, $\operatorname{cl}(P)=c$, and $N=DZ_{c-1}(N)$.
  In particular **$p=c-1$ requires $c\ge4$**: an odd element of
  $Z_2(N)$ would have square in $W\le D$ since $W$ is elementary.
* L5 A0 gives at **every** depth
  $\gamma_r(P)=\gamma_r(N)\Delta_N^{r-1}B=\prod_v\gamma_r(G_v)$,
  $\gamma_r(G_v)=\gamma_r(N)\Delta_N^{r-1}b_v$ and
  $\gamma_r(M)=\gamma_r(D)\Delta_L^{r-1}B$. In particular, for
  $2\le r\le c$, **each** $\gamma_r(G_v)>\gamma_r(N)$ (L5 Γ;
  also §3 below). Testing $r=c$ suffices, by taking further differences.
  Since $\Delta_NB\le N\cap B$, $\Delta_N^c B\le K_N$ and
  $\Delta_N^{c+1}B=0$. Consequently all line classes equal the class
  of $P$, which is either $c$ or $c+1$.
* L6 §§3–5, as corrected by its review: no depth $2\le r\le c$ may
  satisfy both
  $\gamma_r(M)\cap U=\gamma_r(N)\cap W=:Q_r$ and
  $\gamma_r(G_v)\cap R=Q_r$ on one line. Indeed $Q_r$ then contains
  $K_N\ne1$, lies in $R$, and lies in every trimmed line term, so
  equal orders give a common descent through $\gamma_r(-)\cap Z(-)$.
  In particular if $K_M=K_N=K$, then $K\le R$ and **every**
  $\Delta_N^{c-1}b_v$ has a member in $R-K$, not just a member central
  modulo $K$.
* Put $V_v=\gamma_c(G_v)/K_N$ and $V=\gamma_c(P)/K_N$. These are
  elementary and central modulo $K_N$, and $V$ is generated by
  any two $V_v$. Each operator of length $c-1$ on $B$ kills $T$
  modulo $K_N$; the *joint* evaluation is injective on $B/T$,
  not the evaluation at each fixed tuple. The three $V_v$ are
  equal or pairwise distinct, by addition and equal orders.
  In class $c$, $\gamma_c(P)\le R$. In class $c+1$, the nontrivial
  subgroups $\Delta_N^c b_v\le K_N\cap R$ also have the same
  equal/distinct dichotomy. The L6 small-group examples do not
  establish distinct $V_v$ in class $c$.
* To distinguish the intrinsic even **test** from $V_v$, write
  $I(Y)=\{x:x^2\in Y'Y^4 H_Y^2\}$ with $H_Y$ the CD top.
  L6b §§4–5 give
  $I(N)\le I(G_v)\le E_v=FJ\langle b_v\rangle$,
  $V_v^*=\gamma_c(I(G_v))\le K_D A_v$ and
  $K_DV_v^*=K_D A_v=\gamma_c(E_v)$, where
  $A_v=\Delta_L^{c-1}b_v$. Put $a_v=[K_D A_v:K_D]$.
  Necessarily $\max a_v\le[K_D:\gamma_c(I(N))]\min a_v$.
  If $K_M=K_D$, $V_v^*<K_D$ on every line, since equality would
  give descent. If $[G_v:I(G_v)]=2$, the $a_v$ are equal and
  greater than one and $Z_{c-1}(M)\le D$. The same conclusions
  apply if L6b (7b) recovers the even groups: for any power of two
  $q\ge2$ and intrinsic $J^q\le S(J)\le J$, put
  $K_q=N'N^{2q}S(J)$ and test $F^q\le K_q$, $t^q\notin K_q[B,J]$.
  All uses of the index-two test may then use the recovered even group.
* Put $A_\ell=\Delta_L^{\ell-1}B$, $Y=[N,{}_{\ell-1}J]$.
  If $A_\ell\le Y$ (in particular if one exterior lift is silent,
  by L5 Γ_J), then
  $\gamma_\ell(M)=\gamma_\ell(N)=\gamma_\ell(D)Y$,
  $[G_v,{}_{\ell-1}J]=Y$ and
  $\gamma_\ell(D)\not\le\gamma_\ell(I(G_v))Y$ on **every** line.
  Otherwise use the product of the last two intrinsic line rules
  for descent. The equal kernel terms at $\ell$ also have equal
  centre intersections: they centralize $B$ since
  $[\gamma_\ell(M),B]\le\Delta_L^\ell B=0$, so the intersection
  with $W$ lies in $R$, and orders give equality. This is the
  silent-lift repair in the L6 review.
* Retain the L6b (9) absorption test: for no $2\le s\le\ell-1$
  and line can both $\gamma_s(H)\le\gamma_\ell(N)\gamma_s(J)$
  and $\gamma_\ell(D)\gamma_s(H)\le\gamma_\ell(I(G_v))\gamma_s(J)$
  hold. Indeed $A_\ell\le\gamma_{\ell-1}(J)$; the first containment
  makes the two kernel products equal by orders, and the second
  recovers that product on the lines. If $K_D=1$, L6b §5 also gives
  $\ell=c$, $\operatorname{cl}(H)=\operatorname{cl}(J)=c-1$,
  $1<K_M\le\gamma_{c-1}(J)\le W$, $K_M\le R$ and $V_v^*=A_v\ne1$.

## 3. Every nontrivial word has to grow on every line

For any family $\mathcal W$ of ordinary group words let $W_{\mathcal W}(S)$
denote the subgroup generated by their values on $S$. Then

$$
W_{\mathcal W}(N)\ne1\quad\Longrightarrow\quad
W_{\mathcal W}(G_v)>W_{\mathcal W}(N)\qquad\text{for all }v. \tag{15}
$$

In fact for a fixed word and fixed $n_1,\ldots,n_d\in N$, writing each
input as $n_i b_i$, its value is the old value times an additive
function of $(b_1,\ldots,b_d)\in B^d$. Move all $B$-letters to the
right; conjugators act on $B$ through the old letters alone. This works
also for repeated letters and inverses. The correction for just one
nonzero coordinate is in a line's verbal subgroup, being the quotient
of two word values there. Additivity now gives

$$
W_{\mathcal W}(P)=\langle W_{\mathcal W}(G_v):v\ne0\rangle .
$$

Equality on one line with the old subgroup would give equality on all
by inclusion and orders, hence $W_{\mathcal W}(M)\le W_{\mathcal W}(N)$.
The kernels are isomorphic, so this is equality, and the common
nontrivial group is in $D$ and descends. This proves (15). Checking
words separately is sufficient. There is no assumption that all inputs
of a word lie on one line.

Here are explicit cuts not requiring a search over words. Set
$L_r=\gamma_r(N)$ and $X_r(v)=\Delta_N^{r-1}b_v$ for $r\ge2$;
put $X_1(v)=\mathbb Z[N]b_v$. For any $r,s\ge1$ and power of two
$q\ge2$, both following implications are necessary on **each** line:

$$
\begin{split}
[L_r,L_s]\ne1&\ \Longrightarrow\
[X_r(v),L_s][X_s(v),L_r]\not\le[L_r,L_s],\\
L_r^q\ne1&\ \Longrightarrow\
\text{some }n\in L_r\text{ has }
(1+n+\cdots+n^{q-1})X_r(v)\not\le L_r^q .
\end{split}\tag{16}
$$

The subgroups $[\gamma_r(-),\gamma_s(-)]$ and
$\gamma_r(-)^q$ are verbal: allow arbitrary finite products and
inverses of defining lower-central words in the inputs of the outer
operation. For the first implication expand $[L_r X_r,L_s X_s]$;
the factors are normal in the line and the $X$'s commute. For the
second, $(nx)^q=n^q\prod_{i=0}^{q-1}x^{n^i}$ for $x\in X_r$.
These also give exact tests for failure of growth for those rules.

For example, write $h=\operatorname{cl}(P/HC)$ and
$j=\max(3,h+1)$. For every $r\ge j$,

$$
\gamma_r(N)\text{ is abelian},\qquad
\exp\gamma_r(N)\le\min_v\exp X_r(v).                     \tag{17}
$$

Indeed $L_r\le HC$ centralizes $T_0\ge X_r(v)$, so use (16) with
$s=r$ and then with $q=\exp X_r(v)$ (if this exponent is one, use
the basic lower-central growth test). If $2B\le U$, all these terms
are elementary since $\Delta_N^2 U=0$. The same conclusion about
abelianness and exponent holds whenever $[L_r,X_r(v)]=1$ on even a
single line, with that line in the exponent bound. In particular
if $2B\le U$ and $r\ge3$, $2r>\operatorname{cl}(P)$, the elementary
conclusion holds without calculating $h$.

## 4. Moving the marked kernel is compulsory, with a rank cost

Suppose $K_M=K_N=K$. This includes all I–III and part of IV. For
**every** $G=G_v$ there must be an involution $y\in C-R$ with the
following properties, writing $A^*=C_G(y)$, $N_0=N\cap A^*$:

1. $[y,G]$ is a line in $R$, $A^*\ne N$ is maximal in $G$ and
   isomorphic to $N$, with CD top $J$, bottom $C$, and
   $Z(A^*)=\langle R,y\rangle$. Its quotient character does not
   lift to $C_4$.
2. $K^*=\gamma_c(A^*)\ne K$, and $Z_{c-1}(N)\le N_0$.
   Also $Z_{c-1}(A^*)\le N_0$.
3. In I–III, $[y,F]\ne1$. In IV the same holds at least on the
   two lines with $z_v\ne z$ (all three if $z\notin Z$).

To prove this, use the equivalence relation on lines “there exists
an isomorphism carrying $K$ to $K$.” There is more than one class:
otherwise $K\ne1$ descends. Therefore for **each** target $G$ one
can take a source in another class. Transport $N$ and $w$ by a line
isomorphism to $A^*,y$. The intrinsic top and bottom transport, so
$y\in C$; the centralizer description and nonliftability follow
from those of $w$. The image of $K$ differs from $K$, which also
proves $A^*\ne N$. In particular $[y,N]\ne1$.

If $Z_{c-1}(N)\not\le N_0$, then $N=N_0 Z_{c-1}(N)$, and the
upper-central supplement identity of L6b §2 gives
$\gamma_c(N_0)=K$. But $\gamma_c(N_0)\le K^*$ and $|K^*|=|K|$.
This proves both radical inclusions by symmetry. Equivalently, any
weight-$c$ commutator in a class-$c$ group with an input in
$Z_{c-1}$ is trivial by $[\gamma_i,Z_j]\le Z_{j-i}$.

If $[y,F]=1$, then $FJ\le A^*$. It follows that $K_D\le K^*$.
This suffices for I and II. In III, $c=\ell$ and L6b (8) gives
$K=K_DY$ and $[G,{}_{c-1}J]=Y$ on every line; transport therefore
puts $Y$ in $K^*$ as well. In IV we still have $y\in C_C(F)=UW$.
The $wR$ coset would give $A^*=N$ and $uR$ would give the liftable
even parity, so $y\in uwR$. This has class size two only if $z=z_v$,
by testing $t$ and $b_v$ separately. This proves the asserted range.

**Extra defect in the $p=c-1$ cell.** In this case

$$
 KK^*=\gamma_c(G_v),\qquad
 [K:\gamma_c(N_0)]\ \ge\ [K:K\cap K^*]=|V_v|>1 .           \tag{18}
$$

Indeed choose $x\in Z_{c-1}(N)$ odd by §2, so $x\in N_0$.
Here $G_v$ has class $c$; use multilinearity of weight-$c$
commutators. Take the generators $F,J,x,b_v$. Terms omitting $b_v$
lie in $K$, as do terms omitting $x$ since
$\gamma_c(E_v)=K_D A_v\le K_M$. In a term using both, the presence
of an $F$-letter gives zero: $F$ and $B$ are commuting normal
subgroups. Otherwise choose $f_0\in F$ with $b_v f_0\in A^*$ by
property 3. Replacing all $b_v$-letters by $b_v f_0$ leaves the
value unchanged: the error terms containing both $F,B$ vanish, and
the terms with no $B$ have the radical input $x$ in $N$. The
result is in $K^*$ since $J,x,b_v f_0\le A^*$. This proves the
product formula, and the index identity uses $|K|=|K^*|$.

In particular the cost in (18) can be tested on $N$ alone by trying
the hyperplanes $N_0=C_N(y)$, without enumerating isomorphisms.

### The character space on the bottom

Write $S_N$ for the subgroup of $C$ generated by $W$ and all
involutions $y\in C$ with $[y,N]$ of order two. Such a line is
central in $N$ since $C$ is abelian and the difference image
has just one nonzero value (equivalently use that a two-point
conjugacy orbit acts by a transposition). More explicitly,
if $[y,N]=\langle d\rangle$, the commutator identity makes this
group normal, and the character $\chi_y:N/J\to\mathbb F_2$
is given by $[y,n]=d^{\chi_y(n)}$. Conversely an involution
with orbit of size two in the abelian $C$ has this form.
Put $r_N=\dim_{\mathbb F_2} S_N/W$.

The dimension of the span of the characters on **any** collection
of these generators equals the dimension they span modulo $W$.
Indeed let the generated subgroup together with $W$ be $S$,
$d=\log_2[S:W]$, $e=\log_2[N:C_N(S)]$. A basis of the generators
modulo $W$ gives $e\le d$. Also $S<C$: under a kernel isomorphism
its preimage lies among $b\in B$ with $[b,M]\le U$, which do not
supplement $D$ by L3 §3. If $C_N(S)=J$ we thus have
$[S:W]\le[C:W]/2=[N:J]$. Otherwise strict CD gives
$[S:W]\le[C_C(C_N(S)):W]\le[N:C_N(S)]$, since
$[C:W]=2[N:J]$. This proves $e=d$. The proper-span qualification
is essential; with $S=C$ the unqualified statement is false.

Consequently

$$
 K_M=K_N\quad\Longrightarrow\quad r_N\ge2.                 \tag{19}
$$

One generator is $u$, whose character kills $F$; the other is any
of the F-moving $y$ above. More generally if all the characters
annihilating $Z_{c-1}(N)$ among the generators also annihilate $F$,
this cell closes, even for large $r_N$. In (19) it suffices to count
involutions giving actual commutator lines in $R$, because the two
specified ones have that property.

## 5. Excluding two characters in I–III for arbitrary $a,k$

In fact use $r_R\le r_N$, defined by taking in $S_N$ only those
generators with commutator line in $R$ (still include $W$).
I claim that

$$
             \text{in I–III}\qquad r_R\ge3.               \tag{20}
$$

For a line $G_v$ use the analogous subgroup generated by $R$ and
all involutions in $C$ with orbit of size two under $G_v$. Its
generators central in $N$ lie in $W$ and all others restrict to
the generators counted by $r_R$. Thus its rank modulo $R$ is at
most $1+r_R$. Assume $r_R=2$; smaller values were excluded above.
On every line with an F-moving replacement, $u,w,y$ give three
independent elements modulo $R$. Their three characters are
independent: test first on $F$, then on $t$, then on $b_v$.
The three output labels (the nonidentity elements of the respective
commutator lines) are

$$
                         z,\quad z_v,\quad d,
$$

where $d$ is **the same** on all lines: the possible F-moving
elements of the restricted $S_N$ form a single coset modulo $UW$,
which centralizes $F$. Here and below the commutator of a product
of these generators is the sum of their maps, since all values
are central. Independence of the characters means that the rank of
any such sum is the dimension of the span of the *selected labels*.
Thus the nonzero classes of orbit size two are exactly the nonempty
subsets whose labels coincide. There are three, four, or seven such
classes according as the labels are distinct, just two coincide,
or all coincide. Multiplication by $R$ does not change the count
modulo $R$.

This calculation also works in IV when $K_M=K_N$. Indeed the rank
modulo $R$ is intrinsic, so it must be three on **all** lines,
since at least two have replacements moving $F$. The third then
has an orbit-two involution outside $UW$ as well; its nonzero
commutator on $F$ is again $d$.

As the three counts agree, neither $z$ nor $d$ can be among the
three different $z_v$. In fact there is a $z_v$ avoiding both;
any collision on another line strictly increases the count.
If $z=d$, the single class with output label of multiplicity one
is $wR$. Hence $W$ is intrinsic on the lines, recovering $N$ as
its centralizer and descending through $K$. Otherwise there are
exactly the three orbit-two classes. The class $uR$ has liftable
parity, $wR$ does not, and the third does not either: now $z_v\ne z$
everywhere, so §4 gives a nonliftable F-moving replacement on each
line. Consequently $uR$ is intrinsic, so **$E_v=C_{G_v}(u)$ is
intrinsic**. In I–II its last term is $K$; in III the intrinsic
product $\gamma_c(E_v)[G_v,{}_{c-1}J]$ equals $K_D A_vY=K$.
This proves (20).

In IV with $K_M=K_N$ and $r_R=2$ the same argument gives the
intrinsic even groups, $z,d\notin Z$, $z\ne d$, and all $a_v$
equal and greater than one. Further,
$$
 \gamma_c(E_v)[G_v,{}_{c-1}J]=K_D A_vY<K .
$$
Indeed $A_v,Y\le K$; equality on even one line gives equality
throughout by orders. Since $K$ is generated over $K_D$ by the
$A_v$, their images modulo $K_DY$ cannot all be trivial, and have
the same order by the displayed intrinsic rule. Thus $[K:K_DY]\ge4$.

More generally, regardless of rank, in I–III the lines must have
at least two different liftable and two different nonliftable
characters arising from orbit-two involutions in $C$. A singleton
in either family recovers the even subgroup or $N$, respectively,
giving exactly the descents above.

### Cost in augmentation length

In fact the rank satisfies the upper bound

$$
               r_R\le r_N\le\log_2 a-\ell+4 .              \tag{20a}
$$

To see this write $E=T_0/U$, $E^L$ for the fixed part and
$s=\min\{i:\Delta_L^i E=0\}$. We have $s\ge\ell-2$, since
one difference puts $B$ in $T_0$, and one kills $U$. The upper
annihilator chain $0\le E^L\le\ker\Delta_L^2\le\cdots\le E$
has $s$ strict steps: for $0\le i<s$ the image
$\Delta_L^{s-i-1}E$ is killed by $\Delta_L^{i+1}$ but not by
$\Delta_L^i$. Thus $|E^L|\le 2^{m-s+1}$.
For any kernel isomorphism $f$, $f^{-1}(S_N)\cap T_0$ projects
into $E^L$. Its additional index in $f^{-1}(S_N)$ is at most
$2a/k$, since the projection modulo $T$ has order at most two
by L3 §3, and $[T:T_0]=a/k$. Multiplying the bounds proves (20a).
In particular in I–III with $a=k$ and $\ell=m+1$ one must have
$r_N=r_R=3$, $|E^L|=4$, $s=m-1$, and an exterior member of
$f^{-1}(S_N)$, hence a silent lift. If $E^L$ has order two or
no such lift exists that whole extremal cell closes.

### Extra test when $a=k$

Suppose $a=k$, $K_M=K_N$ and $r_R=2$. Then $T=T_0$ and
$C/C_1$ has order four, with $C_0=C_1W$. For each line
$C_C(b_v)=C_1$ by the strict bound. In particular for every
$c_*\in C-C_0$ both maps

$$
 v\mapsto [c_*,b_v],\qquad v\mapsto[c_*w,b_v]
$$

are injective: the pairing is biadditive with elementary values in
$U$, and $T_0$ centralizes $C$. Since the restricted $S_N$ contains
$UW$ of index two, **all** F-moving replacements lie in one
coset $y_0 UW$, and their commutators with $F$ are one fixed
line $\langle d\rangle\le R$.

If $y_0\notin C_0$, each replacement must have
$[y,b_v]=d$ on its line, since this commutator is nonzero.
There are only the two injective maps above with $c_*=y_0$, hence
at most two possible lines. This contradicts the required three
F-moving replacements proved above.

If $y_0\in C_0$, replace it by $y_0w$ if necessary to obtain a
representative $y_1\in C_1$. Multiplying by $w$ does not change
its character on $N$. With $d\ne z_v$ we must have $y\in y_1 U$:
the other coset has commutator $z_v$ with $b_v$. There is a line
with both $z_v\ne z$ and $z_v\ne d$, so such a replacement is
required even in IV. Since $[B,N]\le T=T_0\le J$, $b_v^2\in J$
and $b_v\notin N$,

$$
 G_v/J=(N/J)\times\langle b_vJ\rangle.
$$

The replacement character is zero on $b_v$. Thus the character
of $y_1$ on $N/J$ cannot lift to $C_4$: otherwise it lifts on the
direct product, and changing $y_1$ by $u$ only adds the restriction
of the ambient even parity, which lifts on $G_v$ (not necessarily
on $G_v/J$). This contradicts property 1 of §4.

In particular **in IV with $K_M=K_N$, $a=k$ and $r_R=2$, the abelianization
of $N/J$ must have a direct cyclic factor of order two**, and the
F-moving class must admit a representative in $C_1$ with nonliftable
character on $N/J$. The cyclic factor follows by lifting each
coordinate on factors of order divisible by four. This test is
different from L6b's required pair of liftable parities on each
line, whose lifts need only be even on $J$.

## 6. Class three and the special $K_D=1$ cell

**Power cut.** If $\operatorname{cl}(P)=3$ and even one exterior
$b\in B-T$ has $b^2\in R$, then

$$
 \exp P=4,\qquad P'\text{ is elementary},\qquad
 B^2,C^2\le R .                                             \tag{21}
$$

Indeed $4b=0$ and $\Delta_N(2b)=0$. The normal closure of $b$
in the line satisfies the same two identities, since $2b$ is
central. For $n\in N$ write $\beta=n-1$ on this module. Its
fourth-power norm is $4+6\beta+4\beta^2+\beta^3$, zero since
$\beta^3=0$ and $2\beta=0$. Thus $G_v^4=N^4$, forcing $N^4=1$
by (15), and consequently $P^4=1$ by the isomorphic line cover.
The class gives exponent at least four. Also $2X_2(v)=0$ and
$[N',X_2(v)]\le\gamma_4(P)=1$, so (16) forces $(N')^2=1$.
By the same isomorphic-line argument each line has elementary
derived group, and their product $P'$ is abelian by the class,
hence elementary. For $x\in B$ or $x\in C$, $[x,g]$ commutes
with $x$ by abelian normality, so $[x^2,g]=[x,g]^2=1$.
This proves (21). In particular $B^2\le U$ suffices: the map
$b\mapsto b^2R$ then has kernel of index at most two in $B$.

### Consequences if $c=3$ and $K_D=1$

Use the verified calculation in L6b §§7.1–7.6, including **all** its
cuts (not just the order bound). Here $a=k=2^m$, $m\ge5$,
$M/H\simeq C_4\times C_2^{m-1}$, $M'\le B$, $N'\le C$, $D'\le U$,
$B^2\le U$ and $T=T_0$. Also $N=C_{G_v}(\Phi(J))$ on each line,
$[T,t]\le R$, $[T,L]\le J'\le R$ in the notation of §7.4 there.
It follows that $[T,P]\le R$; hence
$\gamma_3(P)=K_N\Delta_N^2 B\le R$ since $[B,N]\le T$ and
$K_N\le R$ by L6b §7.5. **Thus only class three of $P$ remains,
and (21) holds.**

For clarity, retain these specific L6b marks for a kernel isomorphism
$f:M\to N$: let $H_0=f^{-1}(FJ)$, $L_0=L\cap H_0$, $g\in L-L_0$,
$t=f(g)$, $p_*=f^{-1}(u)$, $\zeta=f^{-1}(z)$. The two elementary
centres of the class-at-most-two groups $H_0,FJ$ are
$U\langle p_*\rangle,UW$, respectively. Put $\mathcal E=T_0/U$ and
$V_0=B/T$. On $\mathcal E$ use $\lambda_i(x)=[x,i]$ for $i\in L$.
The following are L6b (11)–(14) and §7.6:

* Modulo $U$, $[b_v,g]=q_v$, $[b_v,h]=m_h(v)p_*$ for $h\in L_0$.
  The $m_h$ fill $V_0^*$, $\lambda_g(q_v)=z_v$,
  $\lambda_h(q_v)=m_h(v)\zeta$, $\lambda_g(p_*)=\zeta$.
  In $\mathcal E$ the spaces $\langle p_*\rangle$, $q(V_0)$ and
  $v\mapsto[b_v,t]\bmod U$ have direct sum of dimension five.
  The full odd compatibility (13) of L6b §7.4 still applies.
* $K_M=Z+\langle\zeta\rangle$, $K_N=f(Z)+\langle z\rangle$ have
  order eight, $z\notin K_M$, $Z\cap K_N=1$,
  $\gamma_3(E_v)=\langle z_v,\zeta\rangle$.
  $|R|\ge32$, $|P|\ge2^{31}$. No kernel isomorphism transports
  $R$ to itself; $[C_1,F]\not\le R$, $z,\zeta\in H'\cap J'$,
  $|H'|=|J'|\ge16$, $[C_1,t^2]\ne1$.

There is a small **intrinsic radical flag** in this large cell:

$$
\begin{split}
 Z_2(M)&=F\{h\in L_0:m_h=0\}\le D,\qquad [M:Z_2(M)]=32,\\
 F&=H\cap Z_2(M),\qquad T_0=B\cap Z_2(M),\\
 Z_2(N)&=\{x\in FJ:[x,FJ]\le R\},\qquad [FJ:Z_2(N)]=16 .
\end{split}                                                  \tag{22}
$$

To see the first line, modulo $U$ the only mixed commutators in
$M=DB$ come from $B$ against $L$, since $D'\le U$ and $F$ fixes
$B$. An element with nonzero exterior coordinate cannot be radical:
pair it with $g$, obtaining a nonzero $q_v$. Conversely for an element
of $D$ test against $B$: a $g$-component cannot be canceled by a
multiple of $p_*$, and inside $L_0$ precisely the kernel of $m$
works. This gives the index $4\cdot2\cdot4$, and the second line
follows. For the last line use $Z_2(M)\le H_0$. The alternating
commutator form on $H_0$ modulo $U$ is the perfect pairing of
$V_0$ with the two-dimensional $m$-space, valued in
$\langle p_*\rangle\bmod U$. Its radical is exactly $Z_2(M)$.
Transport this description; $f(U)=W$ and $(FJ)'\le U$ (indeed
$D'\le U$, $[C,F]\le C_1\cap Z(FJ)\le U$). Thus the transported
condition $[x,FJ]\le W$ is precisely $[x,FJ]\le R$.
In particular $f(F)=J\cap Z_2(N)$ and
$f(T_0)=C\cap Z_2(N)$, not a presumed transport of $X$ or $D$.

One more index test uses $D_0=FL_0$ and
$d=[C_1:C_1\cap f(T_0)]$. Necessarily

$$
 d\in\{2,4\},\qquad
 [H_0':D_0']=[D':D_0']\,[f(Z):f(Z)\cap D'],\qquad
 2\le [H_0':D_0']\le (4/d)\,[D':D_0'] .                    \tag{23}
$$

Indeed $[C:f(T_0)]=4$, $W\le f(T_0)$ and
$[C:C_1W]=2$. Since $[t^2,C]=f(Z)$ with kernel $f(T_0)$
(transport the action of $g^2\in wU$), the image on $C_1$
has order $d$, at least two. Write $t^2=f_0 c_*$ with
$f_0\in F$, $c_*\in C-C_0$ as in L6b §7.4. Thus
$[C_1,t^2]=[C_1,f_0]\le F'\le D'$. Moreover
$(FJ)'=D'f(Z)$: it contains $D'$ and $[C,t^2]$, while its
only additional generators are $[C,F]$; on $C_1W$ these lie
in $F'$, and $[c_*,F]\le F'[t^2,F]\le D'f(Z)$.
Here $[t^2,N]=f(Z)$ is L6b §7.3. Now use $H_0\cong FJ$ and
$D_0'\le D'\cap H_0'$. The lower bound holds since
$D_0'\le U$ whereas $H_0'$ contains a member of $p_*U$.
In particular $D_0'=D'$ forces $d=2$ and
$|f(Z)\cap D'|=2$; **the entire $D_0'=D',\,d=4$ cell is excluded.**

## 7. Exact outstanding split

Use all tests in §§1–3, (20a), and the power cut (21) when applicable,
including failure of the trimmed descent at every depth, and the class
and equal/distinct split of §2. In the
table “common” requires the actual bad mates of §4 and (18) whenever
$p=c-1$. “Parity” means both independent parities of L6b §4 on
each line (one ambient, one even on $J$ and odd on some element of
$F$), and failure of (7b) for every admissible $q,S(J)$.

| Open row | Additional simultaneous conditions |
|---|---|
| I | $c=\ell+1$, $p=\ell$, $K_M=K_N=K_D\ne1$, class $c$ of $P$, common, $r_R\ge3$, $V_v^*<K_D$ on all lines, parity. |
| II | $c=\ell$, $K_M=K_N=K_D$, $p\in\{c-1,c\}$, common, $r_R\ge3$, $V_v^*<K_D$ on all lines, parity. |
| III | $c=\ell$, $p=c$, $K_M>K_D\ne1$, $A_\ell\le Y$, $K_M=K_N$, common, $r_R\ge3$, $K_D\not\le V_v^*Y$ on all lines, parity. |
| IVa | $c=\ell$, $p=c$, $K_M>K_D$, $A_\ell\not\le Y$, no silent lift, $K_M=K_N$, common, $r_R\ge2$; at equality impose all §5 tests, including $[K_M:K_DY]\ge4$. |
| IVb | As IVa through “no silent lift”, but $K_M\ne K_N$. For $c=3$, $K_D=1$ impose §6 in full, including (21)–(23). |

For I–III impose also the two liftable and two nonliftable orbit-two
character tests. Rows I–II still have the $\ell$-level test whenever
$A_\ell\le Y$. In both IV rows the weak-direction bound and both
forms of even recovery from §2 remain in force. Each row of class
$c$ of $P$ subdivides according to equality or pairwise distinctness
of the $V_v$; if the class is $c+1$ the last-line subgroups of §2
give the corresponding dichotomy. The table is exhaustive by the
L6b class bound and the alternatives on $K_M,K_D,A_\ell,Y$; it is
not an assertion of existence. In particular the replacement test
does not assert that an abstract isomorphism can be chosen to preserve
$N$, or that the involutions furnishing bad mates necessarily exist
outside the indicated conditional cases.

## 8. GAP checks

These are local checks in GAP 4.16.1, not a search for a witness.
The scripts in this directory use CPU cutoffs for the samples, so
totals may vary.

* `fullLarge_words.g`: small groups of orders 16–128, normal abelian
  modules and adjoining one element. 7,652 choices, 59,400 mixed
  commutator identities (3,118 strict increases), 52,656 power-norm
  tests (3,385 strict increases; 14,017 nontrivial equalities),
  43,884 centralizing tests. No assertion failed.
* `fullLarge_mates.g`: 92 aligned distinct maximal-subgroup pairs,
  six with different last terms of equal order. Their radical
  containment passed; none had radical strictly larger than the
  centre. The strict-index tests included 2,362 subsets, of which
  1,496 spanned the whole bottom (the exception excluded by L3
  here). The full-span index is twice the character index in those
  cases; the proper-span indices agreed.
* `fullLarge_cubes.g`: 9,344 class-three central-square choices,
  6,566 with exponent of the old group greater than four, 5,180
  with derived exponent greater than two. The predicted equalities
  held. In 182 binary injection/output tests a fixed nonzero output
  hit at most two inputs (30 equalities). For the three labels
  $z,d,z_v$ in dimension four, 144 of 225 profiles were constant
  (12 with $z=d$); all passed the collision tests.
* `fullLarge_flag.g`: local semidirect product on a binary
  eight-space realizing the $q_v,p_*,m_h$ maps. GAP gave
  $(|M|,c,|K_M|,[M:Z_2(M)],[H_0:Z_2(M)])=(4096,3,8,32,16)$,
  $Z_2(M)\le D$, $B\cap Z_2(M)=T$, and exponent four. This tests
  the first half of (22), not the existence of a second kernel.
  Two further binary semidirect-product controls realized the
  respective pairs $(d,[(FJ)':D'])=(2,2),(4,1)$ in (23).
  The transport in (23) uses the reviewed L6b hypotheses, not
  extrapolation from those models. The annihilator-chain bound
  used in (20a) passed 3,111 abelian normal modules at orders
  16–64, 1,439 moving, including 565 tight moving cases with
  fixed group of order four.
