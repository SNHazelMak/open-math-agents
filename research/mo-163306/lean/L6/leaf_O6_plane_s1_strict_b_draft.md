# L6 independent attempt B — `leaf_O6_plane_s1_strict`

**Partial, not a proof of False.** Further eliminations: the entire binary
kernel layer $[\Lambda:U]=2$ in **all four** rows, the remaining
index-eight row $[M:C]=8$ at **all orders** (in fact the entire
abelian-action $H_M=C$, $n=2$ slice), and the first possible
$k$ in **both** full rows (now $|P|\ge 2^{21},2^{23}$ respectively).
The first uses the **centre of the second centre**, the others the
**fixed subgroup of the central actions on the CD bottom**. None
uses a guessed correspondence between subgroups of abstractly isomorphic
groups. The last section gives the remaining split.

## 1. Notation and inputs

Use the hypotheses of the named Lean leaf and the accepted L5 draft
`L5/leaf_O6_plane_s1_strict_draft.md` (review: accept). Thus $D=M\cap N$,
$P=MN$, $M/D=C_2^2$, $N/D=C_4$, $G_i$ are the three overgroups, and
$H_X,K_X$ denote the greatest and least Chermak–Delgado coordinates.
Write $H=H_N$, $B=K_N$, $C=K_M$, $H_i=H_{G_i}$ and $B_i=K_{G_i}$.
In particular $C,B$ are abelian normal subgroups of $P$, $M=CD$,
$[B:B\cap D]=2$, and $C_P(C)=H_M$, $C_P(B)=H$. Use

$$
 T=C\cap D,\quad B_D=B\cap D,\quad I=C\cap B,\quad
 \Lambda=U C^2[C,M],\quad \Delta=U C^2[C,P].
$$

Here $U=Z(M),W=Z(N)$ and $R=Z(P)=Z(G_i)$ are elementary by L5 (1).
$U,W\le D$, $U\cap W=R$, $[U:R]=[W:R]=2$,
$S=\Omega_1 Z(D)=UW$ by $s=1$. For $w\in W-R$, $C_M(w)=D$ and
$[w,M]$ is a plane in $R$. An odd element of $N$ (a generator modulo
$D$) moves every $u\in U-R$. Write $Q_X=X/H_X$; in either kernel
an element acting nontrivially on $K_X$ has fixed index at least four
by L5 §2(1). We use minimum-witness descent F13: a common nonidentity
intrinsic subgroup of the two kernels and the three lines, contained
in $D$, is impossible. Below $Z_2(X)$ is the second term of the
**upper** central series, not an elementary centre.

## 2. A second-centre obstruction

Let $A=\Phi(D)$. The following three hypotheses cannot hold simultaneously:

$$
 N'\le AW,\qquad A\cap S\le R,\qquad
 t^2\in Z_2(N)\text{ for some odd }t\in N.
$$

In fact put

$$
 J=\{d\in D:[d,D]\le R\}.
$$

**Claim:** $Z_2(N)\cap D=J$. One inclusion follows from
$D'\cap W\le A\cap S\le R$. For the other, let $x\in J$.
It centralizes $A$ (the central commutator homomorphism on $D$ has
elementary image), and centralizes $W$, hence centralizes $N'$.
For every $d\in D$,

$$
 [x,d^t]=[x,d],\qquad [x^t,d^t]=[x,d]^t=[x,d].
$$

Thus $x^{-1}x^t$ centralizes $D$; it belongs to $AW$. To infer that
it lies in $W$, it suffices here that **$A\cap Z(D)\le R$**, rather
than merely the elementary intersection above. In this setting the
stronger fact is automatic: $Z(D)\le TW$ by the optimal pair
$( (H_M\cap D)W,TW)$ in $D$ (L3 §8 or the replacement below).
Since $Z(D)\cap T\le Z(M)=U$ by $M=CD$, actually $Z(D)=S$.
For completeness, intersecting the pair $(H_M,C)$ with $D$ costs
sixteen; adjoining $w$ to both recovers four as $w$ moves $C$ and
centralizes $D$. The resulting weight is $m(M)/4=m(D)$, so its
coordinates contain $Z(D)$. This proves the claim.

No odd element of $N$ belongs to $Z_2(N)$: its square would be in
$Z(N)=W$ because all its commutators are central of exponent two.
So $Z_2(N)=J\langle t^2\rangle$. Every square centralizes $Z_2(N)$
by the same commutator identity. Consequently

$$
 |Z(Z_2(N))|=2|Z(J)|.
$$

On the other side $Z_2(M)\cap D\le J$ since $D'\cap U\le R$.
Equal second-centre orders force $Z_2(M)$ to project nontrivially
modulo $D$. It cannot project onto the whole plane. Otherwise
$M=D Z_2(M)$, so $\Phi(M)\le AU$ by expanding squares: every
member of $Z_2(M)$ has square and commutators in $U$. Consequently

$$
 |\Phi(M)|=|A|\,|\Phi(M)\cap U|/|A\cap U|
 =|A(\Phi(N)\cap W)|<|\Phi(N)|,
$$

using $A\cap U=A\cap W$ by the central cut, kernel isomorphism,
and $t^2\notin D$. Thus $Z_2(M)$ projects onto exactly a line, giving
$Z_2(M)\cap D=J$. But $w\in Z(J)$ is moved by **every** exterior element of
$Z_2(M)$. Hence $Z(Z_2(M))$ lies in $Z(J)$ and even omits $w$.
This contradicts isomorphism, proving the obstruction.

### Application to $[\Lambda:U]=2$

Use L5 §5.1 (7)–(8), including its binary calculation from §4.
In particular $N'\le AW$, $A\cap\Lambda=A\cap R$ and $A\le H_M$.
Since $W\cap H_M=R$ and $S=UW$, these give $A\cap S\le R$.
The group $P$ has class three and elementary centre. In any such
group $[P',P]$ is central elementary, so $(P')^2$ is central;
then $[g^2,h]=[g,h]^2[[g,h],g]$ is central. Thus $t^2\in Z_2(N)$.
All three hypotheses hold, a contradiction. This closes the
binary layer. In particular neither square profile (9)–(11) needs to
be split further.

## 3. A fixed-bottom functor

For any of the five groups define, intrinsically,

$$
 E_X/H_X=\{gH_X\in Z(Q_X):[K_X,g]\le Z(X)\},\qquad
 V_X=C_{K_X}(E_X),\qquad J_X=[V_X,X].
$$

$E_X/H_X$ is L5's $L_X^0$, elementary since $Z(X)$ is elementary.
Its operators fix $K_X^2$ and $[K_X,X]$: they commute with all the
operators on $K_X$ and have differences in the fixed centre. In
particular $\Lambda\le V_M$. Also $V_M\le T$ since $w\in E_M$.
We have

$$
 J_{G_i}=J_N,\qquad J_M\ne1.
$$

Indeed $G_i=NH_i$, $N\cap H_i=H$, $B=B_iW$, $B_i\cap W=R$,
and $[B_i,N]=[B,N]\le B_i$. On the identified action quotients,
$[B_i,n]=[B,n]$ for $n\in N$, so central differences in $N$
and in $G_i$ are equivalent. Therefore $E_{G_i}=E_N H_i$,
$V_{G_i}=V_N\cap B_i$, $V_N=V_{G_i}W$, and $H_i$ centralizes
$V_{G_i}$, proving the first assertion. The second follows from
$V_M\ge\Lambda>U$ (L5 §2(2)).

Here is a useful test independent of the size of the action quotient:

> If $V_M=I$, $V_N\le IW$ and $E_N$ contains an odd element,
> then the configuration is impossible.

In fact put $I_*=I\cap V_N$. Since $W\le V_N$ and $I\cap W=R$,
$V_N=I_*W$ and $[I:I_*]=2$ by the kernel isomorphism. An odd element
$h\in E_N$ moves $u\in U-R$; as $U\le V_M=I$, this yields
$I=I_*U$. Now $M=DC$, $N=D\langle h\rangle$ and $h$ centralizes
$I_*$. Since $I_*\trianglelefteq P$ (both factors are normal),

$$
 J_M=[I,D]=[I_*,D]=[V_N,N]=J_N.
$$

This is a nontrivial common intrinsic subgroup in $D$, a contradiction.

### Abelian action quotients; a general index-two test

Write $F=H_M\cap D$, $L=H\cap D$, $T_0=C\cap H$, $B_0=B\cap H_M$,
$a=[T:I]$, $k=[T_0:I]$, $j=[H:L]$. We have $[B_0:I]=k$ by CD
duality (compare $[C:T_0]$ and $[B:B_0]$).

Whenever $Q_M$ is abelian, $[P,N]\le H$ by $Q_N\simeq Q_M$
and $[H_i,N]\le H$. Consequently $[C,P]=[C,N]\le T_0$,
and $B_D\le E_M$: each $b\in B_D$ fixes $[C,D]\le H$ and its
operator on $C$ commutes with $D$, so $[C,b]$ is fixed by $D$
and lies in $U$. Also $C_C(B_D)=T_0$: a fixed element lies in $T$
since $w\in B_D$, and must centralize $B$ by the kernel fixed-index
bound. Thus

$$
 \Lambda\le V_M\le T_0,\qquad \Delta\le T_0,\qquad |T_0|\ge128.
$$

Indeed, if $V_M=T_0$, $E_M$ fixes $\Delta$ pointwise, so
$|U|\ge32$ by L5 §2.1. Otherwise $[T_0:U]\ge8$ by §2 above and
L5's other cyclic exclusions; $|U|\ge16$ in any case.

Suppose $[N:E_N]=2$. This already implies abelian $Q_N$ since
$E_N/H\le Z(Q_N)$. Then **$T\le E_N$**. For any $x\in T$,
$x^2\in T_0$ and $[B,x]\le I$, so $[B,x]^2=1$ by the product
identity (both abelian normal subgroups centralize $I$).
The operator of $x$ on $B$ squares to the identity; hence it fixes
its own elementary commutator image. If $x\notin E_N$, then
$N=\langle E_N,x\rangle$ fixes this image, since $E_N$ fixes
$[B,N]$. This would give $x\in E_N$, as claimed.

If $a>k$, then $C_B(T)=B_0 W$. Indeed $TH$ is properly above
the top $H$ in $N$, so its pair with $C_B(T)$ has strictly
suboptimal weight. Thus $[B:C_B(T)]>[T:T_0]=a/k$; the reverse
bound $[B:B_0 W]=2a/k$ suffices.

In particular the following entire slice is impossible, **without**
assuming $H_M=C$:

$$
 k=1,\quad a>1,\quad |Q_M|=4a,\quad [M:E_M]=2.
$$

For $T_0=B_0=I$, and $B_D$ induces $2a$ operators, so
$E_M=H_M B_D$ and $V_M=I$. Also $V_N\le B_0W=IW$ since
$T\le E_N$. If $E_N$ has an odd element, apply the test above.
Otherwise $E_N=DB$, forcing $V_N\cap I\le U$, impossible since
$|V_N|=|I|\ge4|U|$.

### Application to self-centralizing bottoms

Assume $H_M=C$, hence $H=B$, $j=2$, and **$Q_M$ is abelian**.
Put $n=[D:TB_D]$. Then $[B_D:I]=2a$, $k=1$ and
$[M:C]=[D:T]=2an$. By the preceding paragraph
$V_M\le I$, $C^2\le V_M$, $\Delta\le I$ and $[I:U]\ge4$.

First, $[C,B_D]\le R$. The operators of $B_D$ on $C$ have differences
in $U$ and fix $\Delta\le I$. Conjugation by any odd $t\in N$ is
trivial on $C/\Delta$ and changes values in $U$ only by the fixed line
$[U,t]$. Thus the quotient of the conjugate operator by the original
has fixed index at most two, so must be trivial by the kernel CD
bound. The original values are fixed by $t$ and hence lie in $R$.
This is also the small-socle calculation in L5 §2.1.

Suppose $a>1$. We have

$$
 C_B(T)=IW.
$$

Indeed $TB$ properly contains the CD top $B$ in $N$, so its pair
with $C_B(T)$ has weight strictly below $|B|^2$. This requires
$[B:C_B(T)]>a$; the opposite bound $[B:IW]=2a$ suffices.

**Odd case.** If $E_N$ contains an odd element $h$, then
$T\le E_N$. For the operators on $B$ commute; $[B_D,T]\le R$
thus implies $T$ centralizes $[B_D,N]$. We have $h^2\in B-B_D$
since $E_N/B$ is elementary. For any $g\in N$,

$$
 r=[h,g]\in B_D,\qquad [h^2,g]=r^2[r,h]\in IW,
$$

since $[B_D,T]\le R$ also implies that $T$ centralizes $B_D^2$.
As $B=B_D\langle h^2\rangle$, $T$ centralizes $[B,N]$. Commuting
operators imply $[B,T]$ is fixed by $N$. This proves the claim,
so $V_N\le IW$.

In fact the two subgroups $D_M=E_M\cap D$, $D_N=E_N\cap D$
must be **distinct**. Both contain $TB_D$ and have the same order:
the images of $E_M,E_N$ modulo $D$ have order four. We have
$E_M=C D_M$, $E_N=D_N\langle h\rangle$. Hence
$V_M=C_I(D_M)$ and $V_N=W(C_I(D_N)\cap C_I(h))$.
If $D_M=D_N$ then $V_N=W(V_M\cap C_I(h))$; the intersection has
index two in $V_M$ by equal orders, and omits $u\in U-R$.
Thus $V_M=U(V_M\cap C_I(h))$. As in the previous test this gives
$J_M=J_N$: the intersection is $I\cap V_N$, normal in $P$.
This is impossible. If $[M:E_M]=2$, the distinct subgroups have
index two in $D$, hence generate $D$; in this case $[I,D]\le R$
as well. Indeed $D_N$ acts on $I$ by differences in $W\cap I=R$;
$D_M$ acts by differences in $U$ but fixes $[C,M]\supseteq[I,D]$,
and $h$ fixes $[B,N]\supseteq[I,D]$, so $[I,D_M]\le C_U(h)=R$.

**Even case when $[M:E_M]=2$.** Here $E_N=DB$, whence $V_N\le IW$,
and $I_*=V_N\cap I$ centralizes $D$. As $I_*\le C$ we have
$I_*\le U$, contradicting $|V_N|\le2|U|<|\Lambda|\le |V_M|$.

**Conclusion for $n=2$.** Since $CB_D\le E_M<M$ and
$[M:CB_D]=n$, we have $E_M=CB_D$ and $[M:E_M]=2$.
Also $a>1$ by $[M:C]=4a\ge8$ (L5). The even case was just
excluded. In the odd case $D_M=TB_D=D_N$ by the orders, also
excluded. This subsumes the entire remaining $[M:C]=8$ case:
L5 §§5.5–5.6 give $H_M=C$, $Q_M$ abelian, $a=2$, $n=2$ there.

## 4. Full products: excluding $k=4$ for $j=2$ and $k=8$ for $j=4$

Write $F=H_M\cap D$, $L=H\cap D$, $X=F\cap L$, $T_0=C\cap H$,
$B_0=B\cap H_M$, $a=[T:I]$, $k=[T_0:I]$, $j=[H:L]$. Assume
$D=FL$ in this section. By L5 §5, $I=U$ for $j=2$ and $I=R$ for
$j=4$, $[F:X]=a$, $[L:X]=4a/j$ and
$C_P(T_0)=H_M B$. By the same CD product identity,
$[B_0:I]=k$ (equivalently $[B:B_0]=[C:T_0]$).
Since $M=H_M L$ and $C\cap H=T_0$, we have $[C,M]\le T_0$.

First $B_D\le E_M$: its differences on $C$ land in $I\le U$, and
it centralizes $[C,M]\le H$. Thus its operators commute with those
of $M$ (both products of the differences vanish). Consequently

$$
 \Lambda\le V_M\le C_C(B_D)=T_0.
$$

Indeed an element of $C_C(B_D)$ belongs to $T$ since $w\in B_D$,
then to $H$ by the fixed-index bound in $N$. We will prove:

* For $j=4$, **$V_M<T_0$**.
* For $j=2$, **$V_M=T_0$ requires $k\ge8$**.

In either case $[T_0:U]\ge8$: if this index were four, the
noncyclic $\Lambda/U$ would force $V_M=T_0$, and $[T_0:U]=2k/j$.

Assume $V_M=T_0$. The centralizer formula above gives
$E_M=H_M B_D$, since $E_M$ centralizes $V_M$. In particular

$$
 [E_M:H_M]=[B_D:B_0]=2a/k,\qquad
 [N:E_N]=[M:E_M]=2k/j
 \tag{1}
$$

using $[M:H_M]=[D:F]=4a/j$. Put $Z_X^0=[K_X,E_X]$. As in §3,
$Z_{G_i}^0=Z_N^0$; also $Z_M^0=[C,B_D]$ contains the nontrivial
plane $Z=[C,w]$, and $Z_N^0$ contains $Z$ by L5 §2.1 (the
product of the three exterior top lifts acts on $B$ by the sum of
the three transvections). Therefore

$$
 [C,B_D]\not\le Z_N^0
 \tag{2}
$$

by equal kernel orders and descent.

Recall that $P/H$ is the internal direct product of $Q_N$ and the
Klein group given by **any two** exterior top lifts $h_1,h_2$
modulo $H$. Indeed $[h_i,N]\le H$ and $h_i^2\in H$ by
$H_i\cap N=H$ and normality; $[h_1,h_2]\le H_1\cap H_2=H$.
The images modulo $N$ give independence. Thus if

$$
 [C,B]\le R,\qquad [C,N]\le H, \tag{3}
$$

we obtain a contradiction: each $c\in C$ acts on $B$ as a product
of the exterior transvections and the action of some $n\in N$.
The transvections have differences in $Z\le R$, so the remaining
operator has central differences too. By the second condition of
(3), $nH$ is central in $Q_N$, so $n\in E_N$.
This gives $[C,B]\le Z_N^0$, contrary to (2).

For $j=4$, (3) holds immediately: $[C,B]\le I=R$ and
$N=DH$, with $[C,D]\le T_0$. This proves the first assertion.

Now suppose $j=2$, $k=4$, so $[N:E_N]=4$ by (1).
Fix an odd $t\in N$. We produce $C_*\le C$ of index at most two
such that

$$
 [C_*,B]\le R,\qquad [C_*,t]\le H. \tag{4}
$$

* If $[C,B]\le R$, use $[Q_N:Z(Q_N)]\le4$. Then $|Q_N'|\le2$
  and $Q_N'$ is central: in the nonabelian case the central
  quotient is Klein, and the commutator of two lifts generates the
  derived subgroup and has square one. By the direct product above,
  $c\mapsto[c,t]H$ is a homomorphism into this subgroup. Take its
  kernel.
* Otherwise $[C,B]\le I=U$ contains an element $u'\in U-R$.
  As $[B,P]=[B,N]\le\bigcap_i B_i$ by the exterior transvections
  and $Z\le[B,N]$, every $h_i$ fixes $u'$. Hence every $h_i$ is
  even modulo $M$. Normalize $h_1,h_2$ into $M$ by multiplication
  by members of $H$ (its image in $N/D$ has order two).
  Also $E_N$ fixes $[B,N]$ pointwise, so $E_N\le DB$.
  Under the direct-product projection onto $Q_N$, $C$ now maps
  into $DH/H=DB/H$ because both normalized lifts lie in $M$.
  Take $C_*$ to be the inverse image of $E_N/H$; its index is at
  most two since $[DB:E_N]=2$. The same decomposition of operators
  used for (3), now in the reverse direction, gives (4).

For $c\in C_*, b\in B$, (4) gives
$[c,b^t]=[c^t,b^t]=[c,b]$: the first equality uses that $[c,t]$
centralizes $B$, and that all the displayed commutators belong to
the abelian group $C$. Thus $[B,t]\le B_D$ centralizes $C_*$.
By the kernel fixed-index bound in $M$, it centralizes all of $C$.
For arbitrary $c\in C$, the commutator product identities now give

$$
 [[c,t],b]=[[c,b],t]\in[U,t].
$$

In detail, $[c,b^t]=[c,b]$, and
$[c^t,b^t]=[c,b][[c,t],b]$ since $[c,t]\in C$ and $[B,t]$
centralizes $C$. The image on $B$ of $[c,t]\in T\le N$ thus
has size at most two. The fixed-index bound in $N$ makes it
trivial. Hence $[C,t]\le H$, and $t$ fixes $[C,B]$, so
$[C,B]\le R$. With $[C,D]\le T_0$ this is (3), a contradiction.

The order effect is large. Both $T_0,B_0$ lie in $X$ with
intersection $I$, and $[H_M:C]=[F:T]=[X:I]$. In fact in *all*
rows $[M:H_M]=[D:F]=4an/j$ for $n=[D:FL]$, so

$$
 |P|=64na^2 [X:I]\,|I|/j\ \ge\ 64n k^4 |I|/j.
$$

With $|R|\ge8$ from L5, this gives $2^{21}$ in S2-full
($k\ge8,\,|I|\ge16$) and $2^{23}$ in S4b-full
($k\ge16,\,|I|\ge8$).

## 5. GAP checks

`lean/L6/o6strict_b.g`, GAP 4.16.1, completed without assertion
failures. The checks isolate local identities and are **not** a search
for a witness.

* Groups of orders 16–64: 197 class-at-most-three elementary-centre
Frattini checks, 834 fixed and 337 moving second-centre cuts; 54
cyclic markings through the first filter, two satisfying the
derived-subgroup filter with 28 nonidentity extension commutators.
None of these small cyclic markings passed the final central cut.
The explicit order-2048 class-three control
$(C_8^2\times C_2^2)\rtimes(C_2\times C_4)$ tests it nonvacuously:
the two actions are inversion and the simultaneous shears
$e_1\mapsto e_1+2e_2,\ f_1\mapsto f_1+f_2$. It gives
$(|J|,|Z(J)|,|Z(Z_2(N))|)=(64,64,128)$.
* Orders 16, 32 and every seventh ID at 64: 63 fixed-bottom checks
(22 nonidentity outputs), 122 compatible line cuts (115 strict),
160648 square corrections including 2776 nonidentity values.
* `lean/L6/o6strict_b_full.g`: 640 index-two operator checks at order
32 (80 with nontrivial action), 21 small central quotients and 28612
local cut/transfer checks with noncommuting normal abelian subgroups
in orders 16, 32 and sampled 64. The latter had no nontrivial
correction; explicit first-row/last-column and rectangle/last-column
controls in $\mathrm{UT}_4(2)$ test respectively a genuine index-two
cut and a genuine nonidentity transfer correction. Both passed.

## 6. Residual split

Use L5 §6's table, with $F=H_M\cap D,\ L=H\cap D$,
$j=[H:L]$, $n=[D:FL]$, $a=[T:I]$, $k=[C\cap H:I]$.
Every surviving row now has **$[M:C]\ge16$** and **$\Lambda/U$
noncyclic**, by the two eliminations above and L5 §§2–4, 5.6.
In particular $|C|\ge512$ by L5 §2.1. All earlier necessary tests
still apply, including nonempty balanced exterior involutions,
$C^2=1$ or $C^2\not\le B^2$, and $|P|\ge32768$.

| residual | conditions |
|---|---|
| S2-full | $j=2,n=1,I=U,\ 8\le k\le a,\ \lvert P\rvert\ge2^{21}$ |
| S2-partial | $j=2,n\ge2,U\le I,\ 1\le k\le a$; if $H_M=C$ and $Q_M$ abelian then $n\ge4$ |
| S4b-full | $j=4,n=1,I=R,\ 16\le k\le a,\ V_M<T_0,\ \lvert P\rvert\ge2^{23}$ |
| S4b-partial | $j=4,n\ge2,U\cap I=R,\ 2\le k\le a,\ \lvert P\rvert\ge65536$ |

The two full rows retain the noncyclic $(C\cap H)/U$ condition.
In all rows impose $J_M\ne J_N$ and the negation of the joint
second-centre obstruction of §2. Impose the two abelian-action tests
in §3 even when $H_M>C$. For example at $|P|=32768$, the only
possibility is $H_M=C,\ |C|=512,\ |Q_M|=16$ (use $[M:C]\ge16$
and $[H_M:C]=1$ or $\ge4$, $|Q_M|\ge8$); if $Q_M$ is abelian then
$|I|=|T_0|\ge128$ forces $a=1$, $n=8$.
In particular $j=4$ cannot occur at that order, since $H_M=C$
would give $H=B$ and $j=2$.
These are necessary conditions,
not existence assertions. The four rows as wholes remain open.
