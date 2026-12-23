# O8, L3: witness construction

## Shape before construction

Use lifts $t,a,b$ of the three generators of $P/D=C_4\times C_2^2$;
$N=D\langle t\rangle$, $M=D\langle a,b\rangle$, and the three overgroups
adjoin $a,b,ab$ separately to $N$. In particular $t^2\notin D$ but both
plane lifts square into $D$. Require faithfulness on $N/N'$ and distinct
derived groups of equal order at least 16, intersecting nontrivially.

The reviewed L2 O8 reduction gives elementary centres $S=Z(D)$, $U=Z(M)$,
$W=Z(N)$ and $R=Z(P)=Z(G_i)$, of dimensions $h+3,h+1,h+1,h$ respectively.
All six intrinsic CD tops (not necessarily the ambient one) are full, so
their common maximum weight is $|D||S|$. On $S$, $T=t-1$ has a chain
$x\mapsto u\mapsto e\ne0$ ending in $R$. For $w\in W\setminus R$, the two
plane lifts send $w$ to $w+z_1,w+z_2$ with $z_1,z_2$ independent in $R$.
Exactly one or two nonzero plane differences have rank one. Consequently
a cycling automorphism preserving **both** $D$ and $M$ is unsuitable.

Rather than imposing more central relations on the L2 symmetric seed, begin
with isomorphic kernels and try to extend their isomorphism. A second test
is to build the centre module explicitly and measure which conditions are
lost. The evaluator maximizes over markings; the intended marking needs
separate checks.

## Results

* `yes_leaf_O8/cand_1.g`: **87.142857** at 8192, evaluator MN=10/14,
  G=1. The marking in the file has MN=9/14. An evaluator-optimal one
  instead uses $M=\langle a,b,u,yt^2,xt^2\rangle$, with the same $N$;
  its square-one count is 320 versus 384. For the intended marking write
  $s=t^2$ and $M=\langle D,as,b\rangle$. Both kernels have abelianization
  $C_4 C_2^4$, derived order 32 and class 3. Rotation on the three
  planes $(a,b),(k_1,k_2),(z_1,z_2)$ fixes $t$ and cycles the overgroups.
  The centre ranks for $P,D,M,N,G_i$ are $3,6,4,4,3$, and the three
  fixed-space indices on $S$ are $4,2,4$. However $[k_i,y]=z_i$ gives
  $|\gamma_3(M)|=4$ while only $[u,t]=e$ contributes to
  $\gamma_3(N)$ of order 2. Also $\langle S,k_1,k_2\rangle$ is abelian
  of order 256, too large for $m(D)=512\cdot64$.
* `cand_2.g`: **80.714286** at 16384, evaluator MN=8/14, G=1.
  This repairs the CD defect: on $D/S$ project the commutator to the
  $z_1$ coordinate. Between $(l,y)$ and $(k_1,k_2)$ its matrix has rows
  $(0,1),(1,0)$ and each side is isotropic, hence it is nondegenerate.
  Commuting pairs in $D$ therefore have weight at most $|D||S|$.
  This bound extends to the other five groups: intersect each coordinate
  with $D$ and adjoin $S$; each projection loss is paid for on the
  opposite side by $[S:S^J]\ge |J|$ for $J\le X/D$. This inequality
  holds for $M/D$ by the fixed indices $4,2,4$, and for $G_i/D$ by
  the independent chain and $w\mapsto z_i$ sectors (a subgroup fixes
  the intersection of the fixed spaces of its two projections in the
  respective sectors). Equality for each full group follows from the
  same centre ranks as candidate 1. `check.g` verifies an order-three
  automorphism cycling the overgroups for both 1 and 2; in 2 the image
  of $k_2$ needs the central correction $k_1k_2z_2$. But $[y,t]=x$ extends the cyclic
  chain to length four, whereas the plane kernel has class three.
  At this marking $|M'|=128$, $|N'|=64$, and MN=5/14.
* `cand_3.g`: **85** at 8192, MN=1, G=2/3. `lifts.g` restricts the
  central extension space of `cosci/c1/test1/cand_stem.g` along its
  explicit kernel isomorphism. The six-dimensional equalizer gave 63
  nonzero classes, of which 28 tied for best marked G=2/3. This one adds
  $z^2$ as a new central generator. `check.g` verifies the extended
  isomorphism, including $x\mapsto t$, $y\mapsto d$, $d\mapsto w$ and
  $w\mapsto t^2$. Both derived orders are 16, all five abelianizations
  agree, but the middle overgroup centralizes the extra direction $h$
  of $Z(N)$: centre ranks $4,5,4$ and square-one counts $192,320,192$.
  In particular this exact kernel match misses O8's common centre.
* `cand_4.g`: **83.928571 targeted**, at $2^{21}$, MN=10/14,
  G=13/14. This is above the ordinary evaluator cap. The larger model
  follows the transport test below: $D$ itself contains a cyclic chain
  $v\mapsto h\mapsto\lambda$ under $j$ and a plane sector on $h,k$,
  with $[k,l]=c$ and $[k,j]=\mu$. The external actions are now on
  $x,u,w$ with $[x,b]=c$ outside the $z_i$ plane and $a^2=e$. We have
  $M=\langle D,a,b\rangle$, $N=\langle D,t\rangle$. All five
  abelianizations are $C_4^2 C_2^9$; both derived groups have order
  64, with intersection of order 16. All three exterior directions
  act nontrivially on $D N'/N'$. Centre orders for $P,D,M,N,G_i$ are
  $64,512,128,128,64$. The central layers still distinguish the kernels:
  $[h,j]=\lambda$ is the sole third-layer direction in $M$, whereas
  $[u,t]=e$ supplies another in $N$. Upper central sizes, derived
  centralizer abelianizations and class/order statistics differ too.
  For each pair of overgroups **only** the class/order statistic differs:
  the extra square $a^2=e$ and the $b$-action on $x$ were invisible
  in abelianization.

  This model also has full intrinsic CD tops. In $D$ use the elementary
  normal subgroup $A_0=S\langle v,h,k,m\rangle$. For each subgroup of
  $D/A_0=C_4(j)\times C_2(l)\times C_2(n)$, projection onto the first
  factor of order $2^i$ costs $i$ fixed dimensions on $v,h$, independently
  of the other two coordinates (the outputs $h,\lambda$ are separate).
  Its intersection with the last two factors costs at least its rank
  on $k,m$ by the independent outputs $c,\mu$. The commuting-pair
  comparison used for candidate 2 gives $m(D)=|A_0|^2=|D||S|$.
  Apply it again over $D$ in each larger group: the plane fixes $U$,
  the cyclic factor fixes $W$, and in a line overgroup the extra
  output $c$ on $x$ cannot cancel $u,e$ or $z_i$. Thus the fixed
  indices pay for every projection and the centre orders give equality.

For GAP diagnostics run `O8file:="cand_1.g";; Read("check.g");` from
`yes_leaf_O8`, changing the number for candidates 1–3. The official scores
are from `evolve/evaluate.ps1`, not from the marked inspector. For 4 use
`O8file:="cand_4.g";; Read("large.g");`. This computes the same 14
invariants on the intended marking only. In groups with elementary centre,
each noncentral coset of the centre has constant order and class size,
so one representative per coset suffices. `large.g` with `cand_1.g`
checked this implementation against the official `EvInv` on the whole
order-8192 group, with exact agreement.

## A transport obstruction for the NO direction

Use the CD-colour reduction in the parallel `leaf_O8_draft.md`, §§1–3;
this is a conditional deduction from that draft, not an independent
audit. The parallel draft subsequently proposed full closure in its
later sections; the following local tests use none of those steps.
In the one-line cases of §3, write $H_1$ for the unique
CD intermediate on the plane, $A_1x=0$, $A_2x=c$, $z_1=A_1w$.
We need only the colour of $D<H_1$ and that $z_1$ is absent among the
colours of $D$.

**Lemma.** Every $f:M\to N$ that is an isomorphism satisfies
$f^{-1}(S)\le D$ and $f(S)\le D$.

**Proof.** Write $B=f^{-1}(S)$, $u'=f^{-1}(u)$ and
$e'=f^{-1}(e)$. Thus $B$ is elementary abelian, contains $U$, and
has order $4|U|$. Also $u'\in M'\le D$, $u'\notin U$,
$[u',M]=\langle e'\rangle$. Suppose $B\not\le D$. Then
$B\cap D=U\langle u'\rangle$ and $BD$ is a CD intermediate, hence
$H_1$. Transposition of the cover $B\cap D<B$ to $D<H_1$ preserves
the colour, giving $e'=z_1$. Equivalently, $[B,S]=\langle z_1\rangle$
and the cover $B\cap D<B$ has colour $e'$ by the cyclic chain.

There is no $d\in D$ with $[d,D]=\langle z_1\rangle$: its centralizer
would have index two and $\langle S,d\rangle$ would have weight at
least $|D||S|$, forcing an index-two CD cover above $S$ of that
forbidden colour. Thus $u'\in S$. Choose $m\in B\setminus D$.
Since $B$ is abelian, $u'\in S^m=U+\langle x\rangle$, so $u'\in xU$.
The action of $D$ on $B$ fixes $u'$; via $f$ it therefore acts through
even powers of $t$ on $S$, and $[m,D]\le\langle z_1\rangle$.

Now $\delta=m^{-1}m^t\in D$ has $[\delta,D]\le\langle z_1\rangle$
by normality of $D$ and centrality of $z_1$. The same forbidden-colour
argument gives $\delta\in S$. Take $n=f^{-1}(t)$; then
$[m,n]\in u'U=xU$, so $[[m,n],t]\notin R$ by the length-three chain.
But $n^t\in nD$, $[\delta,M]\le R$, $[m,D]\le R$, and
$[m,n]\in S$ centralizes $D$. Computing $[m^t,n^t]$ modulo $R$ gives
$[m,n]$, a contradiction. Finally $B\le D$ implies $[S,B]=1$ and
$C_N(S)=D$, giving $f(S)\le D$. ∎

**Corollary.** In fact $B\cap S=U$, $f(S)\cap S=W$ and
$|P|\ge 2^{17}$ under these hypotheses. If $u'\in S$, its
noncentral rank-one action under $M$ gives $u'\in xU$ and $e'=z_1$
(only the first line has rank one). As above $[B,D]\le\langle
z_1\rangle$; now $B\le D$ gives $B\le S$. Equality by order would imply
$f(D)=D$ by taking centralizers, impossible. Thus $u'\notin S$ and
$D$ acts on $B$ through the full cyclic quotient, giving $B\cap S=U$.
The same order intersection conclusion on the other side follows by
duality: $C_M(B)=f^{-1}(D)$, $C_M(S)=D$, and $S\cap B=U$ imply
$Df^{-1}(D)=M$ and $[D:D\cap f^{-1}(D)]=4$, hence $Df(D)=N$.
Taking centralizers in $N$ gives $f(S)\cap S=W$.

In $D$ the two intervals $[S,SB]$ and $[S,Sf(S)]$ have length two,
and $SB$ is abelian, so the dual of the first is disjoint in steps
from the first. In particular $[D:S]\ge 16$. Equality would give
$C_D(B)=SB$ and $D/SB=C_4$. Choose $j\in D$ lifting a generator.
Modulo $S$, conjugation by $j$ on $SB/S$ is a nontrivial transvection
with fixed line $\langle u'S\rangle$. Since $D=\langle S,B,j\rangle$,
its quotient $D/S$ has centre $\langle u'S,j^2S\rangle$: an element
centralizing $B$ modulo $S$ must have even $j$ exponent, and commuting
with $j$ then forces its $B$ component into the fixed line. Both
$u'$ and $j^2$ commute with $D$ modulo $\langle e'\rangle$ by the
cyclic chain. Yet $[D,f(S)]=f([M,S])$ because $Df^{-1}(D)=M$
and $D$ centralizes $S$. This commutator lies in $f(R)\le W\le S$
and contains the plane $f(Z)$, impossible by the centre calculation.
Thus $[D:S]>16$, hence at least 64 by the even colour multiplicities.
Since $e\notin Z$ by the colour reduction, $\dim R\ge3$, $\dim S\ge6$
and $[P:D]=16$. It remains to rule out $[D:S]=64$ with $\dim R=3$.

In that case the half-multiplicities of $D$ are 2 at $\lambda=e'$
and 1 at some $\mu$: transposing the cyclic chain for $B$ gives
two $\lambda$ steps between $S$ and $SB$, and two more by duality.
The bound of two from the colour reduction rules out any extra ones.
Both colours are fixed by $P$ (their multiplicities are distinct and
$D$ is normal), so they are independent in $R$. Thus $R$ has basis
$\lambda,\mu,e$ since $e$ is outside the colour group of $D$. The
plane $Z$ intersects $\langle\lambda,\mu\rangle$ in a line, necessarily
$\lambda\mu$ because no $z_i$ is a colour of $D$. Its other elements
are $e\lambda,e\mu$, since $e\notin Z$. In each $G_i$ the old colours
are $\lambda,\mu,e$ of weights $2,1,2$ and the new one is $z_i$ of
weight 1. For $z_i=e\lambda$ both weight-two colours are generated by
the remaining colours when individually removed. For $z_i=e\mu$ this
holds for only one of them. This is isomorphism-invariant, a
contradiction. Thus either $[D:S]\ge256$ or $\dim R\ge4$, proving
the stated bound.

### A stronger obstruction in the remaining colour case

Here assume $c\notin Z$ and $d(c)=1$ (case 2 of the parallel draft).
I get $[D:S]\ge256$, hence $|P|\ge 2^{18}$. This is a proposed
hand argument; it does not depend on the separate case 1 exclusion.

Suppose $[D:S]=64$. Keep $\lambda=e'$ and $\mu$ above. Then
$\mu=c$, since $d(c)=1$. The two steps from $S$ to $Sf(S)$ have
colours $f(z_1),f(c)$, by transposition from $[W,f(S)]$ in $N$.
Since $f$ transports the multiplicities from $M$ to $N$, these are
respectively $c,\lambda$ (the only weight-one colour in $N$ is $c$;
$e$ is absent in $D$). Put $p=f(z_2)$. The three elements $c,p,\lambda$
are independent in $W$ since $z_1,z_2,c$ are independent. Write

$$v=f^{-1}(x),\quad h=f^{-1}(u),\quad X=f(x),\quad k=f(w),\quad
A=SB,\quad C=Sf(S),\quad K=C_D(B),\quad K'=C_D(f(S)).$$

We have $f(A)=C$, $K=D\cap f^{-1}(D)$, $K'=D\cap f(D)=f(K)$,
$[D:K]=[D:K']=4$. The group $K$ has centre $A$ by CD duality.
Thus $K/A$ is the noncyclic group of order four, and its commutator
pairing has value $c$ on any basis. Indeed the middle interval
$[A,K]$ has only colour $c$; each line above $A$ has centralizer
of index two in $K$ and maximizes in $D$ (its dual is contained in
$K$). In particular $[K,K]=\langle c\rangle$.

The involutions $X,k$ act on $B$ through even powers, so
$[B,f(S)]\le\langle\lambda\rangle$. Yet a nontrivial action of any
element of $B$ on $f(S)$ must move $k$ by one of $c,p,cp$, all
outside this line. Hence $X,k\in K$. As $[X,D]=\langle\lambda\rangle$,
we have $X\in A$ by $[K,K]=\langle c\rangle$. In fact
$X\in hS$ by the cyclic chain on $B$. We have $k\notin A$, since
$C/S$ has dimension two and the only elements of $A$ commuting with
$D$ modulo $S$ are in $hS\cup S$.

Choose $j\in D$ acting on $v$ by $v\mapsto vh$; this is possible by
the full cyclic projection. Then $[h,j]=\lambda$ and $[X,j]=\lambda$.
Choose $l\in K$ with $[k,l]=c$. Multiplying $j$ by $l$ if needed gives
$[k,j]=p$. Put $g=j^2$ and now use $t=f(j)$ as cyclic lift (replacing
the old lift by its inverse or a $D$-translate preserves the fixed
subspaces and $[S,t]\le\langle u,e\rangle$). It centralizes $X,k$,
since $j$ centralizes $S$. We have

$$K=\langle A,k,l\rangle,\qquad
K'=\langle A,k,g\rangle,\qquad [v,g]=\lambda,\quad [h,g]=[k,g]=1.$$

The second equality follows by centralizing $X,k$ and comparing
orders. The elements $v,h,k$ commute pairwise. The two basis elements
of $K'/C$ are $vC,gC$. In particular $f(k),f(l)$ give a basis there.
As $[k,j]=p\in W$, $[k,l]=c\in W$ and $W$ is central in $N$,
write

$$j^t=j\delta,\quad l^t=l\epsilon,\qquad \delta,\epsilon\in K'.$$

To see this, compare the actions of $j^t,l^t$ on $X,k$ with those of
$j,l$, using that $t$ centralizes $X,k$. For every $m\in M$ we also
have $[k,m]^t\equiv[k,m]\pmod W$ because $m^t\in mD$ and $[k,D]\le W$.
Taking $m=f^{-1}(j)$ shows $f(k)\notin vC\cup vgC$: otherwise
$[f(k),j]\in h\langle\lambda,p\rangle$, so $[k,m]\in xU$ (both
$\lambda,p$ belong to $f(R)$), impossible since $[xU,t]\cap W$
is empty when interpreted as the set of individual commutators.
Consequently

$$f(k)\in gC,\qquad f(l)\in vg^\eta C\quad(\eta=0,1),\qquad g^2=1.$$

The last follows because $f(k)$ is an involution and $g$ centralizes
the elementary group $C$. Set $J=\langle h,\lambda,p\rangle\triangleleft
D$. The displayed relations imply $[K',j]\le J$, $(K')^2\le
\langle\lambda\rangle$, $[K',K']\le\langle\lambda\rangle$. Thus
$[g,t]\in J$ by squaring $j\delta$; its $h$ component is exactly
the $v$ component of $\delta$ modulo $C\langle g\rangle$. On the
other hand $[f(k),t]=f(p)$ and $[C,t]\le\langle u,e\rangle$ give
$[g,t]\in f(p)\langle u,e\rangle$. Here $f(p)\in W\langle k\rangle$
as $p\in W$. Comparison forces $f(p)\in W$, $p\in R$ (use
$S\cap f(S)=W$ and $f(U)=W$), and no $h$ component of $[g,t]$.
Moreover $f(p)\notin\langle e,\lambda\rangle$ since
$p\notin\langle\lambda,c\rangle$. Therefore
$\delta\in k\langle S,h,g\rangle$: the $p$ component of $[g,t]$
comes only from $[k,j]$.

Finally write $r=[l,j]=v^\beta h^\gamma k^\alpha s$ with $s\in S$;
this is possible since $K\triangleleft D$ and $j$ fixes $kA$ in the
plane $K/A$, hence acts trivially modulo that line. We have $[l,g]=r r^j\in J$
as $r^2=1$. Modulo $J$, the factor $\epsilon$ commutes with $j,\delta,r$,
and $\delta$ commutes with $r$ but has $[l,\delta]\equiv c$.
Consequently

$$r^t=[l\epsilon,j\delta]\equiv rc\pmod J.$$

Write $J_+=J\langle u,e\rangle$, still normal in $D$.
Since $[h,t]\in\langle u,e\rangle$ by $X\in hS$, and $[k,t]=1$,
the congruence forces $\beta=1$ and $[v,t]\in cJ_+$.
Computing $h^t=[v^t,j^t]$ now gives $[h,t]\in\langle\lambda\rangle$:
the only changes are $[h,j]=\lambda$ and $[v,g]=\lambda$.
Thus $[h,t]=1$, and $X\in hW$. But then
$[f(l),t]\in cJ_+$ from $f(l)\in vg^\eta C$, whereas
$[f(l),t]=f(r)\in x f(k)^\alpha\langle u\rangle f(S)$.
For $\alpha=1$ the last coset is outside $C$ while $cJ_+\le C$.
For $\alpha=0$ it has a nonzero $x$ coordinate in the basis
$C=\langle R,w,u,x,h,k\rangle$, while $cJ_+$ has none
($f(S)=\langle W,X,k\rangle$). This proves the contradiction.
