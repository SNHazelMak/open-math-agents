# L4b YES: O4.equalEven

## Shape

Write $H=H_M,\ J=H_N,\ B=Z(H),\ C=Z(J),\ X=H\cap J,\ I=B\cap C$.
Take $x,y\in H$ mapping to a basis of $P/N$, and $t\in N$ mapping
to a generator of $N/D$. Thus $P=\langle x,y,t,D\rangle$,
$M=\langle D,x,y\rangle$, $N=\langle D,t\rangle$ and the three lines
adjoin $x,y,xy$ to $N$. Squares of $x,y$, fourth powers of $t$ and
all commutators lie in $D$; $t^2\notin D$. No involution of $N$ is
in an odd $tD$-coset. Its square $t^2$ can be a product of involutions,
but cannot be a commutator in $P$.

Use the corrected L3 review: $m(P)=m(D)$, $H_{G_v}=J$,
$e=[M:H]=[N:J]\ge4$, $[J:J\cap D]=2$,
$X=H_D$, $Z(X)=BC$, and $[H:X]=[J:X]=[B:I]=[C:I]=4a$.
On $\Omega_1 Z(D)=R+\langle u,w\rangle$ the shifts of $w$ by $x,y$
are independent in $R=\Omega_1 Z(P)$, and $t$ shifts $u$ by a
nonzero vector of $R$. In EE1 ($a=1$), $U=R+\langle u\rangle<I$.
Both top planes act on the opposite bottom modulo $I$ with rank-two
commutator maps for each nonidentity direction. Every mover outside
$J$ in a line has fixed index at least four on $C$.

The searches below start with L4's EE1 extension $X=BC=C_2^8$,
$|P/X|=64$, $e=4$. EE2 and EE3 require $a\ge2$ and thus
$|P|\ge16ea(4a)^2|I|\ge65536$ since $U\le I$.
This exceeds the order budget in `evolve/SPEC.md`.

## Extension log

No witness in six official evaluations. Best: **81.785714**,
`yes_leaf_O4_equalEven/cand_6.g`. Keep `extension.g` beside the candidates.

Candidates 1–3 resume L4's `TwoCohomology`/`Extension` builds verbatim.
Numbers on the marked pair below are **not** assumed to be those of the
evaluator's maximum over all markings. Write $X$ in bit order
$(a,b,u,i,w,z,p,q)$ with $R=\langle a,b\rangle$, $I=\langle R,u,i\rangle$,
$B=I\langle p,q\rangle$, $C=I\langle w,z\rangle$.

For the CD check in `L4/yes_leaf_O4_equalEven/check.g`, it suffices
to check $|A||C_X(A)|\le |X|$ for every $A\le P/X$. Indeed for two
commuting subgroups the intersection of either with $X$ is fixed by
the opposite projection. Multiplying the two inequalities bounds their
weight by $|X|^2$, attained by $(X,X)$. An optimal projection must give
equality, and its full preimage is then optimal against its fixed group.
In 4–6 the quotient and action on the 256 points of $X$ are unchanged
from 3: the differences land in elementary $I$, unaffected by the new
squares of $z,p,q$.

* `cand_1.g` — **10** (rank six, evaluator cap). $J/X$ is generated
  by $v,\ell$ with $vt^2\in D$; $t^2$ is an involution in $N$. The
  marked CD tops have order 1024 in both kernels and all three lines,
  and the derived increments on all lines are four. But $M/H$ is Klein
  while $N/J$ is cyclic. The kernel derived orders are 64 and 32;
  $\Omega_1$ orders 1024 and 512. Putting $t^2$ in $\Omega_1(N)$ does
  not by itself match this invariant.
* `cand_2.g` — **53.928571**. Put $t^2$ in $J$, taking $v\in D$.
  The derived orders now agree at 64 and both kernels have class three.
  However $v$ shifts $i,z$ by the same vector, so it fixes an index-two
  subgroup of $C$ and the actual top of $N$ doubles. The three derived
  increments are $1,4,4$; a line acts trivially on $N^{ab}$.
* `cand_3.g` — **52.857143**. Independent shifts restore the two
  marked kernel tops but one **line** still doubles its top (see below).
  Derived orders 64 and 128; line increments $1,2,2$. For both 2 and 3
  the marked $\Omega_1$ orders are 4096 and 2048.

### Nonsplit square maps

For 4–6 keep $v\in D$, $J=X\langle\ell,t^2\rangle$ and take $X$ abelian
but **not** elementary. Write $a,b$ for the central basis. The nonzero
differences on $X$ are

| mover | differences |
|---|---|
| $t$ | $u\mapsto a,\ i\mapsto b,\ p\mapsto u,\ q\mapsto i$ |
| $v$ | $i\mapsto a,\ z\mapsto b,\ q\mapsto u$ |
| $x$ | $w\mapsto a,\ z\mapsto b$ |
| $y$ | $w\mapsto b,\ z\mapsto a+b$ |
| $\ell$ | $p\mapsto b,\ q\mapsto a+b$ |

`actions.py` solves overlap equations for powers, commutators and
triples, including the nonzero doubling map in the norms. For the
displayed action, 8 of 64 central square maps on $z,p,q$ passed the
strongest linear test (equal derived orders and generator ranks with
positive equal line increments). `involutions.py` handles the 32
even cosets: on a lift $g$, the square equation on $X$ is
$(1+g)x=-g^2$. Compute the generated subgroup modulo $\Omega_1(X)$
using the power and commutator tails. The 256 retained projected
representatives for those eight maps included none matching both
involution counts and generated orders on kernels and lines. These
are representatives, **not** exhaustive extension classes.

The new GAP builds use `FromTheLeftCollector`, tested for confluence
and converted from `PcpGroupByCollector`. `check.g` verifies the actual
marked pairs. All three groups have order 16384, rank five, $|M'|=|N'|=64$,
both kernel abelianizations $C_4\times C_2^4$, $C_P(N)=Z(N)$,
and derived increments $4,4,4$ (faithful action). The scores below are
from `pwsh -File .\evolve\evaluate.ps1 <candidate> 900`. Tuples are
ordered $M,N,G_x,G_y,G_{xy}$; counts include the identity.

| candidate | score | $|\Omega_1|$ | involutions + identity |
|---|---:|---|---|
| `cand_4.g` | 78.571429 | 1024,1024,1024,2048,4096 | 320,320,320,384,512 |
| `cand_5.g` | 79.642857 | 2048,2048,2048,4096,2048 | 384,384,384,512,384 |
| **`cand_6.g`** | **81.785714** | 1024,1024,2048,2048,2048 | 256,256,384,384,320 |

4 uses $2z=2p=b$, 5 and 6 use $2z=a+b,\ 2p=b$ to separate the
bottom-square lines. The twists in 6 balance both $\Omega_1$ orders
and give positive exterior involution counts in all lines, but leave
128,128,64 outside $N$. In 6 the L3 square problem is explicitly
resolved: $t^4=b$, $q^2=1$, $[q,t^2]=b$, so $t^2=(t^2q)q$ is a
product of two involutions in $N$ despite having order four.
In each example the failing kernel slots are
4, 9, 10 and 14 (lower series, Frattini abelianization, upper series
and class/order histogram). Indeed $M'\le X$ and $[X,M]\le U\le Z(M)$,
while $[v,t]$ has a $q$ coordinate producing a nonzero iterated shift
through $i,b$: classes 3 and 4. The line slots are 10, 11 and 14
for 4–5, and only 10 and 14 for 6.

**Persistent branch failure.** $vx$ fixes $z$ and shifts $w,i$ by
the same vector $a$. Thus its fixed index on $C$ is two; the indices
for $vy,vxy$ are four. Pairing $\langle J,vx\rangle$ with $C_C(vx)$
already gives the same weight $2^{16}$ as $(J,C)$, so $J$ cannot be
the common optimum top. This is independent of the cocycle.
More generally, in this rank-two central pencil, $v$ shifts $i,z$ by
independent vectors $a,b$, and fixes $w$. Choose the line whose
shift on $w$ is $a$. Its shift on $z$ must be independent of $a$,
so becomes zero modulo $\langle a\rangle$ after adding $b$.
No choice of central powers fixes this failure. The examples are
therefore **near-misses**, not examples in the full witness branch.

## A cyclic obstruction (EE1, all orders; proof sketch)

If $A=M/H\simeq D/X$ is cyclic, then $T=N/J$ is cyclic of the same
order $e\ge4$. Let $dX$ generate $D/X$ and put $\delta=d^{e/4}$.
The projection $D/X\to T$ has kernel $L/X$ of order two, where
$L=D\cap J$. Thus $\delta^2 X$ generates $L/X$ and $\delta J$ generates
the unique order-two subgroup of $T$. In particular $\delta$ acts
trivially on $B/I$: $J$ does so by the cover, and a 2-group on an
elementary plane has image of order at most two, so squares act trivially.
In additive notation on $B$ this yields

$$[B,\delta^2]=(\delta-1)(\delta+1)B\le(\delta-1)I\le[C,\delta].$$

The first subgroup has order four by the $J/X$ cover. It is exactly
$[B,M^{e/2}]$, where the power denotes the subgroup generated by powers.
The last is $[C,N^{e/2}]$, hence has the same order by the kernel
isomorphism. Moreover $G_v/J=(N/J)\times C_2$: a line lift from $H$
squares into $X$ and commutes with $N$ modulo $X$. Hence
$[C,G_v^{e/2}]$ is this *same subgroup* for every line. The rule
$Y\mapsto[Z(H_Y),Y^{e/2}]$ now gives common descent, impossible for
a minimum witness. No commutativity of $X$ is required.

## Second obstruction: EE1 with $X$ abelian and $[I:U]=2$

**Proposed NO lemma, not Lean-checked.** This entire subcase is impossible,
without a bound on $|R|$, and without assuming elementary $B,C$ or $I$.
In particular it covers the full abelian-module target in the evaluator
size range. The argument uses the corrected L3 review's cover facts.
Use multiplicative commutators $[h,g]=h^{-1}h^g$ and additive operators on
abelian subgroups.

1. $JD>J$ centralizes $UW\le C$, and $[C:UW]=4$. Its weight against
   $UW$ must be strictly less than $|J||C|$. Thus $e/2=[JD:J]<4$,
   so $e=4$. By the preceding lemma both $D/X\simeq M/H$ and $N/J$
   are elementary planes. Write $D=X\langle d,\ell\rangle$,
   $L=X\langle\ell\rangle$. Then $J/X=\langle t^2X,\ell X\rangle$ is
   central in $N/X$: $\ell X$ is normal of order two, $[d,t]\in L$,
   and therefore $[d,t^2]\in X$. Also $H/X$ is central in $P/X$.

2. On $I$, $d$ fixes $U$ pointwise and shifts $i\in I\setminus U$
   by a nonzero involution $r$. Indeed $d$ cannot fix $IW$ of index
   two in $C$. Since $d,t$ commute on $I$, $r\in R$. For $t$ put
   $\alpha=[u,t]\in R\setminus1$.

   Both $d,t$ act trivially on $B/I$. To see this first for $d$, if
   it moves a vector by $p+I\ne0$, apply the equivariant pairings
   $B/I\to I$ given by commutation with $\ell,t^2$. They send $p+I$
   to two independent elements in $[I,d]$, impossible. Hence these
   pairings have images in $C_I(d)=U$. The same argument for $t$ now
   uses $[U,t]=\langle\alpha\rangle$. In particular $[B,J]\le R$.
   Similarly $d,t$ act trivially on $C/I$: they fix $wI$, so a
   nontrivial action would shift the other generator by $wI$, forcing
   the two independent shifts of $w$ by $x,y$ into $[I,d]$, then
   $[U,t]$, respectively. This proves $[C,H]\le R$ as well.

3. Write $T=t-1$, $V=d-1$ and $L_0=\ell-1$ on $B$ (and on $C$ where
   appropriate). The plane $(t^2-1)B=T((t+1)B)$ is contained in $T(I)$,
   of order at most four since $[I:R]=4$. Hence $T(I)$ is elementary
   of order four, $\ker(T|_I)=R$, and $T(i)=\beta$ is independent of
   $\alpha$. Since $t^2$ fixes $I$, $T(I)\le R$. The same argument
   for $td$ works since $(td)^2 X$ is $t^2 X$ or $t^2\ell X$.
   Thus $\beta+r$ is independent of $\alpha$, in particular
   $r\notin\{\beta,\beta+\alpha\}$.

   Now $2B,2C\le U$: otherwise for $2b\in I\setminus U$ the two
   distinct nonzero vectors $T(2b)\in\{\beta,\beta+\alpha\}$ and
   $V(2b)=r$ would both belong to $2I$, of size at most two.
   This applies on either bottom. Thus $X=Z(X)=BC$ has exponent
   at most four. Moreover $V(B)\le U$: it is killed by two and fixed
   by $d$ since $d^2\in X$.

4. Choose a basis $p,q\bmod I$ of $B/I$ with
   $(t+1)p\equiv u,\ (t+1)q\equiv i\bmod R$. This is possible since
   $T(t+1)$ induces an injection of $B/I$ and $T$ kills $R$.
   Write $[d,t]\equiv\ell^k\bmod X$. On $p$, the difference of
   $TV$ and $VT$ is $kL_0p$ (the commutator images lie in $R$).
   But $VTp=0$ since $2p\in U$, and $TVp\in\langle\alpha\rangle$.
   The cover pencil makes $L_0p$ independent of
   $(t^2-1)p=\alpha$. Consequently $k=0$ and $N/X$ is abelian.
   Commuting the operators on $p,q$ gives
   $Vp\in R$, $TVq=r$, so $r=\alpha$ and $Vq\in u+R$.

5. Let $f:M\to N$ be an isomorphism, $E=f^{-1}(X)$. Then $E\ne X$:
   $M/X$ is elementary, while $N/X$ has a cyclic quotient of order
   four. $E$ is a CD member of $M$ since $X$ optimizes in $N$.
   Hence $EX=H$ by the cover, and $E\cap X=B$ by abelianness
   and orders ($B$ lies in both). Also $M/E\simeq N/X$ is abelian,
   so $[d,\ell]\in E\cap X=B$ and $d,\ell$ commute as operators on
   $H$. For each $h\in E$ set $c_g=[h,g]\in B$ for $g=d,\ell,d\ell$;
   membership follows by normality of $E$ and centrality of $H/X$.
   Then $V c_\ell=L_0 c_d\in R$, forcing $c_\ell\in I+\langle p\rangle$
   since $Vq\notin R$.

   We claim $\ell^2\in B$. First, if $I$ is elementary, then
   $(1+\ell)c_\ell$ has at most two possible values since $1+\ell$
   kills $I$. In the other case, $2I$ has order two and
   $T(2q)=2i\ne0$ while $T(2p)=0$. Thus $2I=\langle\alpha\rangle$,
   $2q\in u+R$ and $2p\in R$. As $2C=2I+\langle 2z\rangle$ for a
   second generator $zI$ besides $wI$, $|2B|=|2C|\le4$. Hence
   $2p\in\langle\alpha\rangle$. Now $h^2\in B$ has order at most
   two since $E\simeq X$. Its $q$-coordinate vanishes, as $2q\notin R$.
   Therefore $2c_\ell=[h^2,\ell]\in\langle L_0p\rangle$, whereas
   $c_\ell\in I+\langle p\rangle$ gives $2c_\ell\in\langle\alpha\rangle$.
   Independence forces $2c_\ell=0$, and $(1+\ell)c_\ell=L_0c_\ell$
   again has at most two possible values. In both cases this is
   $[h,\ell^2]$. If $\ell^2\in X\setminus B$, these commutators span
   a plane by $X=BC$, $EX=H$ and the $H/X$ cover, proving the claim.

   It follows that $f(\ell)^2\in C\le D$, so $f(\ell)$ is even in
   $N/D$ and $f(\ell)J=dJ$ since $\ell\notin H$. Thus
   $f(I)=f(C_B(\ell))=C_C(d)=UW$ (containment and orders).
   In particular $I$ **must** be elementary.

6. The square subgroup of $N/X$ has order two, generated by $t^2X$.
   Since $M/E\simeq N/X$, $H/E\simeq X/B$ is elementary,
   $\ell^2\in B$ and $[d,\ell]\in B$, both $d^2,(d\ell)^2$ lie in
   the same nonzero coset of $X/B$. Their commutators against $E$
   give one and the same plane $\Pi\le R$ by the cover. But for
   $g=d,d\ell$ this plane lies in $(1+g)B$ via $[h,g^2]=(1+g)c_g$.
   Now $2B\le R$ since $I$ is elementary and $T(2B)=0$.
   Both norm maps $1+g$ send $I$ onto $\langle\alpha\rangle$,
   and send $q$ outside $R$ since $Vq\notin R$. Their images on
   $p$ are $2p+Vp$ and $2p+Vp+L_0p$, both in $R$. For both
   intersections with $R$ to contain the same plane $\Pi$, these
   last vectors must agree modulo $\langle\alpha\rangle$ and be
   nonzero modulo it. This contradicts $L_0p\notin\langle\alpha\rangle$.

Thus an abelian $X$ in EE1 needs $[I:U]\ge4$, giving
$|P|=16e|X|\ge32768$. This is a partial obstruction, not a claim
about EE1 with larger $I$ or arbitrary nonabelian $X$.

**Extension to a moved centre.** More generally, when $[I:U]=2$,
every kernel isomorphism must satisfy $f(BC)\le X$, even for nonabelian
$X$. Indeed steps 1–4 used only the abelian group $BC=Z(X)$ (replace
“$X$ has exponent at most four” by this assertion for $BC$).
Let $E=f^{-1}(X)$ and $Y=X\cap E$. Centralizer duality in the CD
lattice of $M$ gives $BC=C_M(X)$ and $Z(E)=C_M(E)$, since the same
optimal pairs from $D$ persist in both kernels. If $BC\not\le E$, then
$Z(E)\not\le X$. Thus $XZ(E)=H$ by the cover, and
$X\cap Z(E)=B$ by orders. Also $BC\cap E=B$: any element of
this intersection centralizes $X$ and $Z(E)$, hence $H$. Consequently
$X=(BC)Y$ by orders, and $H/E\simeq BC/B$ is elementary.

Take $h\in Z(E)$ instead of $E$ throughout steps 5–6. This still lifts
all directions, has order dividing four, and $c_g\in X\cap Z(E)=B$.
The commutator $[d,\ell]\in Y$ centralizes $Z(E)$, which suffices
for commuting the two operators on $h$. For any $b\in X$, evaluating
$[h,b]$ uses only the $BC$-coordinate modulo $Y$, since $Y$ centralizes
$h$. Hence the plane test gives $\ell^2\in Y$ instead of $\ell^2\in B$;
this still gives $f(\ell)^2\in X\le D$. Finally the equal nonzero
cosets in step 6 are taken in $X/Y$ instead of $X/B$. The contradiction
is unchanged. In particular $BC\le E$ and $Z(E)\le X$ are necessary
in the remaining small-$I$ subcase.
