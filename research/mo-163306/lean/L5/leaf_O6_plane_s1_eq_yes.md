# O6 equal-weight plane: L5 construction log

## Shape

Use $D=M\cap N$, $A=H_D$, $E=K_D=Z(A)$, $H=H_N$, $B=K_N$,
$C=K_M$, $I=B\cap C$, with the CD notation of L3. Equal weight gives
$E=BC$, $A=H_M\cap H$ and
$[H_M:A]=[H:A]=[B:I]=[C:I]=q\ge4$. Lift the two generators of
$M/D$ inside $H_M$ and the generator of $N/D$ by $t$; the lines are
the three extensions of $N$ by nonzero directions of $M/D$. Each
exterior top acts on $B$ by a transvection with image
$\langle z_i\rangle$, where $z_3=z_1z_2$ and the $z_i$ span a central
plane $Z$. Its character is one on $w\in W-R$, and all three characters
are independent. Require equal, positive counts of exterior involutions.

Target E2b: $q=4$, $H/A=C_2^2$, projection of $H$ of order two.
Use $A=E$ of order $256$, $D/E=\langle x,y\rangle=C_2^2$,
$H/E=\langle x,t^2\rangle$, $H_M/E=\langle g_1,g_2\rangle$,
$|P|=16384$. Unlike the previous index-four search, try to make
**all three exterior tops even**: use $g_1,g_2,g_1g_2y$. This avoids
the shared-direction conjunction even with elementary bottoms.
On $B/R$ with basis $b_1,b_2,r,u$ take $w=b_1b_2$ and the characters
$b_1^*, b_2^*, b_1^*+r^*$. Thus $y$ moves $b_1,b_2,r$ by
$z_2,z_2,z_3$ respectively. Two more coordinates $a,b$ complete
$C/R=\langle a,b,r,u\rangle$. Make $t$ shear $a$ by $u$ and
$u$ by a nonzero central difference, so $t^2$ acts nontrivially.

## Evaluations

Files are in `yes_leaf_O6_plane_s1_eq/`. `py -B even.py --build`,
`py -B cross.py --build` and `py -B full.py --build` there rebuild
the pc presentations. From the
problem root run `pwsh -File evolve\evaluate.ps1 <file> 900`. Scores
are maxima over markings; all diagnostic statements below concern
the displayed marking. In GAP read `inspect.g` from the problem root
and call `o6inspect(i);` for row $i$. This checks all quotient
subgroups for tightness (681, or 505 in row 3), not just the declared
tops: an abelian normal $E$ bounds the kernel of either projection
of a commuting pair by the fixed subgroup of the opposite projection.
Thus $|V||C_E(V)|\le |E|$ for every quotient subgroup $V$ proves
$m(P)=|E|^2$, and joining all tight preimages in a given section gives
its top. Each model has $d(P)=5$, elementary centre orders
$4,16,8,8,4,4,4$ on $P,D,M,N,G_i$, and every exterior direction acts
nontrivially on $D\Phi(N)/\Phi(N)$. Kernel counts include the identity.

|File|Score|Roots $M,N$|Exterior per line|Marked failure|
|---|---:|---:|---:|---|
|`cand_1.g`|80.714286|256,256|128|All five abelianizations $C_2^4\times C_4$. Equal derived orders 64 on the kernels, but class 3 vs 4 and the roots span subgroups of sizes 2048 vs 1024.|
|`cand_2.g`|83.928571|512,512|128|Shrinking the square image to one line matches the root-generated orders (2048) and the kernel-top counts (256 each). The Frattini types still differ: $C_2^4\times C_4$ vs $C_2^5$. Overgroup tops have 384,384,256 roots.|
|`cand_3.g`|60.357143|320,320|128|Crossed actions repair the common-bottom obstruction, but $[t,y]$ projects onto $x$ and the two independent $[y,g_i]$ contribute to $M'$. Derived orders are 64 vs 32, kernel ranks 6 vs 5. Top counts 256,320;448,448,448.|
|`cand_4.g`|77.5|448,448|128|Elementary layer; the top counts also match (384,384;512,512,512). The kernel derived groups are elementary of order 32, but the Frattini ranks are 7 vs 6 and the exponents differ.|
|`cand_5.g`|80.714286|256,256|64|Take disjoint nonzero square lines on the two bottoms. The kernel derived orders are 64,64 but the ranks of their square images are 1 and 2; the top counts are 64,128;128,128,192.|
|`cand_6.g`|83.928571|256,256|128|E4c. Equal kernel top counts 128 and derived orders 32, but the third terms have orders 4 vs 8. The three overgroup tops have 128,256,256 roots.|
|`cand_7.g`|80.714286|128,128|64|E4c with larger derived groups (64,64;256,256,256). Kernel derived-square ranks 2 vs 1; overgroup top counts 192,128,192.|

In 1, 2, 4 and 5 only the joint order/class histogram separates the
three overgroups among the 14 evaluator invariants. All four put $a$
in a kernel $t$-commutator, so that the chain $a\mapsto u\mapsto z$
creates a fourth lower-central step in $N$ but not $M$. They also
have $T_M=T_N=Z$, where $T_X=[K_X,X]$, fatal for a least witness.

In row 3 instead take $[t,y]=x\bmod E$, with
$[a,t]=b$, $[b,t]=[u,t]=z_3$, $[a,x]=u$, $[b,x]=z_3$,
$[a,y]=z_3$, $[b,y]=uz_3$. Now $T_M=\langle u,z_3\rangle$
is **not** $T_N=Z$, but the fixed line under $t$ appears in the
outer CD interval of $N$. This suggests the following obstruction.

For E4c in rows 6–7 use $q=8$, $H_MD=M$, $HD=N$.
Again $A=E$ of order 256; $P/E$ is the direct product of
$H_M/E=\langle g_1,g_2,g_3\rangle$ elementary and
$H/E=\langle x,t\rangle=C_2\times C_4$, with
$D/E=\langle x,g_1g_2g_3\rangle$. On $B/R$ with basis $b_i$ each
$g_i$ moves only $b_i$ by $z_i$; $w=b_1b_2b_3$. On $C/R$ with
basis $a,b,u$, $x$ moves $a,b$ by independent central values and
$t$ sends $a$ to $au$, moving $u$ by $z_1$. All exterior tops
are now shared; $T_M=T_N=Z$. The shear in $N'$ still gives class 4
vs 3, and the histogram still separates the overgroups.

## A proposed order-free obstruction for both projections

**Claim.** In a least witness in this entire leaf, $T_N>Z$
(so $|T_N|\ge8$). There is no assumption on $q$, $[D:A]$, $A'$
or the parities of the lifts.
This argument has not been independently reviewed.

**CD support test.** Label a cover $X<Y$ by the actual subgroup
$[Y,C_P(X)]$. Along a saturated CD chain the multiset of labels
is independent of the chain: in a diamond with middle entries
$F,G$, the opposite edges have the same label since
$C_P(F\cap G)=C_P(F)C_P(G)$ and $F\vee G=GF$. The commuting factors
cancel. Compare penultimate elements through their meet and induct,
using modularity of the CD lattice (products are set products).
Dual edges have equal labels. A cover of index two has label of
order two: both the cover and its dual are index two. A commutator
of elements of $Y,C_P(X)$ centralizes $X$ and $C_P(Y)$ by normality
in the respective upper members. Thus it lies in $Y\cap C_P(X)$,
so those two groups normalize each other and act trivially on the
order-two factors. The commutator lies in $X\cap C_P(Y)$, giving
a nonzero bilinear pairing on those factors. This is the argument
of L3 `leaf_O8_draft.md` §1, used only for these general CD facts.

Write $\mathcal S_X$ for the **set** of labels in $X$ and $J_X$ for
the subgroup they generate. These rules are isomorphism-invariant and
$J_X\le P'\le D$. The interval
$[E,A]$ is common to both kernels, with all labels unchanged: by
equal weights, partners of these members stay inside the interval,
and conversely. The same applies to $[B,H]$ inside each $G_i$.
To form $\mathcal S_{G_i}$ from $\mathcal S_N$ add just
$L_i=\langle z_i\rangle$ (the two outer edges are dual). In particular
$J_{G_i}=J_N L_i$.

Suppose $T_N=Z$; containment of $Z$ follows by multiplying the three
exterior lifts and using the independent characters. Then $T_M$ is an
elementary plane central in $M$ and $T_M\ne Z$ by descent, since
$T_{G_i}=T_N$ (L3 `leaf_O6_draft.md` §1). Each element of $H_M$ acts
on $B$ with differences in $Z$, by writing it as an exterior lift
times an element of $N$, or just an element of $N$. Thus
$[E,H_M]=[B,H_M]\le Z$. Every upper label between $A$ and $H_M$
is contained in $[H_M,E]$, as is its dual. Hence
$J_M\le J_D Z\le J_N Z$.
If $J_N\cap Z\ne1$, one $J_{G_i}=J_N$, hence all by their equal
orders. Thus $Z\le J_N$, giving $J_M\le J_N$, also equality by
orders. This would give common nontrivial descent. Therefore
$$J_N\cap Z=1,\qquad J_M\cap T_M=1$$
by the kernel isomorphism. These facts hold for either projection.

In either projection $Z(M)=U$. Indeed $Z(N)\le B$ and each exterior
top lift acts there with image $L_i$. Their product belongs to $N$;
the three character values on each element of $Z(N)$ must agree since
$z_3=z_1z_2$. Therefore $[Z(N):Z(P)]=2$ and $Z(N)=Z(P)W$.
Also $Z(P)\le E\le M$ by $C_P(A)=E$, giving $Z(M)=Z(P)U$ by the
kernel isomorphism. The $G_i$ have centre $Z(P)$ since their centres
lie in $C_P(N)=Z(N)$. Thus all five centre-square groups equal
$Z(P)^2$, trivial by descent.

Now assume **middle projection**. Then $U\le I$: $U\le C$ and
the even elements of $H$ fix $U$. Also $e=t^2\in H$ since
$[B,N]=Z$ is central elementary and $C_P(B)=H$.

* **If $t$ moves $T_M$**, its fixed line on $T_M$ is precisely
  $[T_M,t]=L_k\le Z$ since $T_M\le B$. An odd exterior top lift
  moves an element of $T_M$ by $z_k$, so is on line $k$. An even
  exterior top lift is in $MH$, and therefore moves $I$ only by
  $T_M\cap Z=L_k$. In either of the two directions $i\ne k$ the
  lift fixes $I$, hence $I\le B_i$. The optimal intersection
  $H_M\cap H_i$ has partner $CB_i$, of index two in $E=CB$.
  This gives a cover of $A$ in $H_M$ with label $L_i$: its
  upper group contains an exterior lift since $H_M\cap H=A$.
  Therefore $Z\le J_M$, contradicting $L_k\le T_M$.

* **If $t$ fixes $T_M$**, use the commutator pairing
  $$V=C/I,\qquad X=(H\cap D)/A,\qquad
    V\times X\longrightarrow T_M,\quad (cI,xA)\mapsto[c,x].$$
  It is well defined since $H$ fixes $I$ and $A$ fixes $C$, and
  biadditive since $T_M$ is central in $M$. For every nonzero
  subgroup $F\le X$ its annihilator in $V$ satisfies
  $$|F|\,|F^\perp|<|V|.$$
  Indeed the preimage of $F$ in $H\cap D$ commutes with $B$ times
  the preimage of $F^\perp$ in $C$. This pair in $D$ must have
  weight strictly less than $|A||E|$ as its first coordinate
  strictly contains $A$. Since $|V|=q=2|X|$ and $|X|\ge2$, the
  annihilator of $X$ is trivial. The pairing is faithful on both
  sides (also $C_P(E)=A$); both groups embed in groups of maps
  into the elementary plane $T_M$, so are elementary.

  The pairing is $t$-invariant. Write $X_0,V_0$ for the fixed spaces
  and $X_1,V_1$ for the images of $t-1$. The fixed space $X_0$ is
  nonzero by the 2-group action. If $X_1\ne0$, orthogonality gives
  $$|X_0||V_1|\le |V|/2,\qquad |X_1||V_0|\le |V|/2.$$
  Multiplication contradicts $|X||V|=|V|^2/2$. Thus $X_0=X$, and
  $V_1=0$ by faithfulness. In particular $[C,t]\le I$.

  For $c\in C,d\in D$,
  write $c^t=cb$. Since $[c,d]\in T_M$ is central in $P$,
  $[c,d]=[c,d^t][b,d^t]$ with $[b,d^t]\in T_M\cap Z$. Thus
  $[C,d^{-1}d^t]\le T_M\cap Z$ has order at most two. Any such
  element of $D$ must lie in $H_M$: otherwise extending $H_M$ by it
  and restricting $C$ to its fixed subgroup attains or exceeds
  $m(M)$, contradicting maximality. Consequently $[b,d^t]=1$ for
  every $d$, and $[C,t]\le Z(M)$ since $H_M$ also fixes $C$.

  We now have $1\ne[C,e]\le[U,t]\le Z$, with $[U,t]$ of order
  two. Nontriviality holds since $e\notin H_M=C_P(C)$.
  Hence $A\langle e\rangle$ attains the CD maximum with its partner
  $C_E(e)$ (the extension index must be exactly two), and the first
  edge has label one of the $L_i$, contradicting $J_N\cap Z=1$.

### Full projection

Here “shared” means an exterior lift $h_i$ in
$H_i\cap H_M$; it is not the whole `O6.sharedDirection` conjunction.

Take $t\in H$ odd and normalize all three
exterior top lifts into $M$ using $H$. Their actions on $I$ have
image in $T_M\cap Z$, of order at most two, so at least two lifts
fix $I$. As in the moving case above, these two directions are
shared and $Z\le J_M$. Therefore $T_M\cap Z=1$. All three directions
are now shared and $[I,D]\le T_M\cap Z=1$. Since $H_M$ fixes $I$,
$I\le Z(M)=U$; the odd $t\in H$ moves every element of $U-R$, so
$I=R$.

The three independent characters now factor through $B/I$, so $q\ge8$.
All three $L_i$ occur as labels in $M$ and none in $N$, hence none
in $[E,A]$. By equality of the numbers of **distinct order-two labels**
of $M,N$, the interval $[A,H]$ must supply at least three new distinct
order-two labels (the interval below $E$ only repeats dual labels).

Put $X_* = H\cap D$, $X=X_*/A$, $e=t^2$ and $Y=X_*\langle e\rangle$.
Then $[H:Y]=2$ and $Y$ centralizes $BU$ of order $2|B|$, so $Y$ is
optimal with partner $BU$. The final label is $\Delta=[U,t]$ of
order two. We exhibit a saturated chain through $Y$ with **at most
one distinct order-two label outside $T_M$** above $A$.

* If $t$ moves $T_M$, then $1\ne[T_M,t]\le\Delta$, so $\Delta\le T_M$.
  In the chain from $A$ to $Y$ there is just one jump of projection
  to $Y/X_*$ of order two. On every other edge $F<G$ the upper group
  is $(G\cap X_*)F$, and the label lies in $[X_*,E]=[X_*,C]\le T_M$.
  Indeed the partner of $F$ lies in $E$ and commutes with $F$.
* If $t$ fixes $T_M$, apply the strict pairing argument above to
  $X=X_*/A$ and **$V=C/U$**, of sizes $q/4$ and $q/2$. It applies
  unchanged: $X_*$ centralizes $U$, and adjoining $B$ to a preimage
  in $C$ costs the fixed factor $|B:I|$ because $I=R\le U$. Hence
  $[C,t]\le U$. Then $1\ne[E,e]\le\Delta$, since $e\notin C_P(E)=A$.
  So $A\langle e\rangle$ is optimal with first label $\Delta$ as
  in the middle case. Choose a chain through this member and $Y$;
  the only projection jump is the first edge. All intermediate labels
  lie in $T_M$, and the last label repeats $\Delta$.

It follows that two distinct lines of $T_M$ belong to $J_N$, so
$T_M\le J_N$. But $J_M=J_D Z$, with $J_D\cap Z=1$. Since
$J_D\cap T_M=1$ by $J_M\cap T_M=1$, equality of orders gives
$J_N=J_D T_M$. Consequently the intrinsic rule $J_X T_X$ has the
same nontrivial value $J_D Z T_M$ in both kernels and all three
overgroups (use $J_{G_i}=J_N L_i$ and $T_{G_i}=Z$). This contradicts
minimality and completes the argument for $T_N=Z$.

**Consequence for E4c.** The entire $q=8$, full-projection,
$[D:A]=4$ slice is excluded with no assumption on $A'$ or $|R|$.
Indeed $H_MH=P$ by order. Each $h_i$ can be adjusted by $H$ to lie
in $H_M$; their product $y$ lies in $H_M\cap D$ and has $[B,y]=Z$,
so is not in $A$. As $[H_M\cap D:A]=2$, $y$ generates that quotient.
Since $N=H(H_M\cap D)$, $T_N=Z$.

## Consequence within the evaluator's size cap

**Conditional on the proposed argument, no least witness in this
leaf fits the evaluator cap: it would need order at least 32768.**
This is not a general bound for other leaves. The small bottom
calculation follows the idea of the unreviewed L4b construction log,
rechecked here.

Write $l=[D:A]$. Then $N/H$ has order $4l/q$ and the element
$h_1h_2h_3\in N$ has difference image $Z$ on $B$. Since $H$ acts
trivially on $B$, order one is impossible and order two gives
$T_N=Z$. Thus $l\ge q$. The weight bound
$$4|P|\le |P||Z(P)|\le |A||E|\le |A|^2=|P|^2/(16l)^2$$
at $|P|\le16384$ forces equality throughout: $l=q=4$, $|P|=16384$,
$A=E$ abelian of order 256, $Z(P)=R=Z$ of order four. Full
projection here is E4a, already closed; the residual is the middle
projection. Here $|B|=64$, $|I|=16$ and $|S|=16$ for
$S=\Omega_1 Z(D)=UW\le B$. The last equality uses $s=1$ and
$U\cap W=R$. Put $B_0=\bigcap_i B_i$. Then $|B_0|=8$ and
$T_N\le B_0$ by normality of the $B_i$ and their index two in $B$.

If all three exterior lifts are even, $B_0=U$. Hence
$[B,t^2]\le [U,t]$ has order at most two. In $N/H$ the product
of the lifts is a nonidentity even coset with image $Z$. It is
the **only** such coset, since the even part of $N/H$ has order two.
Thus $t^2\in H$, so $t$ inverts $[B,t]\le U$, hence fixes it.
It follows $[B,t]\le R$, and the product coset together with $tH$
generates $N/H$. This gives $T_N=Z$.

Otherwise exactly one lift is odd, as every odd lift moves
$u\in U-R$ by the same nonidentity element of $R$ and the $L_i$
are distinct. Thus $B_0\cap S=R$: the three character values on
$w$ are $111$ and on $u$ a unit vector. Take $t=h_1h_2h_3$ odd,
so $[B,t]=Z$. Take $y\in D-(H\cap D)$. Then
$N=\langle H,y,t\rangle$ and $y^2\in H$. The fixed subgroup
$C_B(y)$ contains $S$ and has index greater than two, since otherwise
adjoining $y$ to $H$ with this partner would be optimal or better
in $N$. Hence $C_B(y)=S$ and $[B,y]\simeq B/S$ has order four.
If elementary then $y$ fixes the image it inverts, placing it in
$B_0\cap S=R$ and again $T_N=Z$.

If $B/S$ is cyclic, choose a generator $bS$ and set $v=[b,y]$ of
order four. Since $y$ inverts it, $v\notin S$ but $v^2\in S$.
Thus $vS=b^2S$ and $v^2=b^4\ne1$. Also $I\cap S=U$ since
$H_M$ moves $w$, so $IS/S$ is the subgroup of order two in $B/S$.
Any $i\in I-U$ has $i^2=b^4$. Now $B^2$ is cyclic of order four,
so $C^2$ is also cyclic of order four and their unique involutions
coincide. Hence $C^4=B^4=B_i^4$ for each $i$ (use $B=B_iW$).
This is common nontrivial descent.

### Mechanical scope

`labels.g` screens local CD edge calculations through order 64:
482 eligible index-two edges at order 64 and 40 moving generator
actions, and checks the fixed line in 3 and the repeated first/last
labels in 6 and 7. `pairing.g` fixes the first projection of the
strict pairing in full-row-rank normal form and tests the other
projection in dimensions 2 and 3; respectively 2 and 24 strict
pencils, with only the identity compatible pair for each. `small.g`
checks 17 cyclic sections and 16 possible inverted elements in
abelian groups of order 64. These local tests do not verify the
entire proof. The strict pairing lemma applies elsewhere whenever
the same strict fixed-index inequality, factor-two size gap and
pointwise-fixed target hold. The common CD interval and $E=BC$ are
specific to equal weight; no closure of the strict sibling is claimed.
