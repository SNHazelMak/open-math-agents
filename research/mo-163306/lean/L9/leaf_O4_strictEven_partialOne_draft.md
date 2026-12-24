# L9 — `leaf_O4_strictEven_partialOne`: repeated commutator characters

**Partial.** The elementary moving row `aOne_alpha_eps1_elem` is impossible,
including both alternatives of the L9b second-difference test. At $n=2$
all three alternatives of the L9b quotient test are impossible.
This does not close the Lean leaf. I retain the L7b closures, not assertions
rejected in the other L7 review.

## 1. Hypotheses and notation

Use the precise minimum-witness, `Branch 1 1`, `hb`, `plane`, `hs`,
`strictEven`, `row` at `Skeleton.lean` 16584–16587. I use the standing
facts of `L7/leaf_O4_strictEven_partialOne_b_draft.md` §§1–2, with the
corresponding `_b_review.md`, and its residual partition (§14). All
citations here are relative to `lean` unless otherwise stated.

Write $D=M\cap N$, $K=M\Phi(P)$, $B=H_M$, $C=H_N$ for the two
Chermak–Delgado tops, $I=B\cap C$, $T=B\cap D$, $C_0=C\cap D$,
$a=[T:I]$, and $Q=P/BC$ with $Q_0=K/BC$ of index two, $n=|Q_0|>1$.
The groups $B,C$ are abelian and normal in $P$, $P=BN$, $M=BD$,
$[B,P]\le T$, and $C$ is the unique CD member of every line $G_i$.
Fix $f:M\to N$ an isomorphism, so $f(B)=C$. Write $R,U,W$ for the
elementary centres of $P,M,N$. In the remaining rows these are the
full centres. We have $U\le I$, $W\cap I=R$, $[W:R]=[U:R]=2$,
$I^Q=R$, $I^{Q_0}=U$. Write $W=R\langle w\rangle$. The line centres
are $R$ and the three $z_i=[w,b_i]$ for exterior lifts $b_i\in B$
are the three nonzero vectors in a plane $\Pi\le R$: the homomorphism
$B\to R$ given by commutation with $w$ has kernel $T$, of index four.
These centre statements also follow from the transvection calculation
of `../cosci/c5L8/test2/report.md` §§2–3. No transvection orbit is
assumed to be preserved by line isomorphisms.

**Descent.** If a nonzero $J\le D$ is the value of one intrinsic rule
on all the lines and $f(J)=J$, it is normal in $P$ (the lines generate
$P$), and the line and kernel maps pass to $P/J$. This contradicts
minimality. In particular two distinct intrinsic kernel and line rules
can be used, or the kernel rule can be replaced by a verified equality
for this one $f$.

## 2. A repeated-character test

In §§2–4 take $a=1$, $B,C$ elementary, as allowed by the accepted
L7b closure of the other $a=1$ rows. Thus $T=I$, $C_0=IW$,
$B/I$ and $C/I$ are binary planes. Use additive notation on these
abelian groups. For $c\in C-C_0$ define $\epsilon:Q\to\mathbb F_2$ by
$[c,q]\equiv\epsilon(q)w\bmod I$. This makes sense since $N/C=Q$,
$[C,P]\le C_0$, and $N$ fixes $w$. Also $G_i/C=Q\times\langle b_i C\rangle$
since $[B,P]\le I$. On $I$, $M$ acts through $Q_0$.

For $X=M,N,G_i$ with its intrinsic elementary CD member $A=B,C,C$,
respectively, and $0\ne\chi:X/A\to\mathbb F_2$ a character, put

$$
 L_X(\chi)=\{r\in A\cap Z(X):\ \exists x\in A,\quad
 [x,g]=\chi(gA)r\quad(g\in X)\}.
$$

This is a vector space by addition of witnesses $x$. Let $J_X$ be the
sum of the spaces of dimension at least two. This is an intrinsic rule:
isomorphisms carry the CD member, the characters and the displayed
equations together. Define $L_I(\chi)$ similarly using $x\in I$,
$r\in R$, with $Q$ acting on $I$, and write $J_I$ for the corresponding
sum. Here $I$ need **not** be intrinsic. For the parity character
$\tau$ with kernel $Q_0$,

$$
 \dim L_I(\tau)=1,
$$

since the possible sources are exactly $I^{Q_0}=U$, with kernel $R$
for the difference by an odd element. For every other nonzero $\chi$,
restriction to $Q_0$ is nonzero; the same sources and targets work
in $M$, using the map $M/B\to Q_0$. Consequently $J_I\le J_M$.

In the **moving** case $\epsilon\ne0$, every vector of $C$ whose
$N$-differences lie in $R$ lies in $IW$, because the other coset
has a difference outside $I$. It follows that

$$
 J_{G_i}=J_I\quad (i=1,2,3).
 \tag{1}
$$

Indeed if a line character takes value one on $b_i$, every nonzero
target must be $z_i$, since its source is in $IW$. Such a character
does not contribute. If the value is zero, the source is in $I$
because $b_i$ moves $w$ and fixes $I$. Conversely each $Q$-character
extends by zero on $b_i$, preserving all its $I$-targets.

Set $y_i=[c,b_i]$. The commutator map $v\mapsto[v,b_i]$ on $C$
commutes with $N$ because $[b_i,N]\le I\le C$. Thus

$$
 [y_i,q]=\epsilon(q)z_i,\qquad \Pi\le L_I(\epsilon).
 \tag{2}
$$

In particular $J_I\ne0$. If every nonzero rank-one commutator
character in $N$ has all its sources in $IW$, then $L_N(\chi)=L_I(\chi)$
for every $\chi$: remove the fixed $w$ component. Now
$J_N=J_I\le J_M$, equality by $f$, and (1) gives descent.

**The exception must be addressed.** A source outside $IW$ can have
differences in $W$ without having differences in $R$. Reducing the
character equation modulo $I$ forces its character to be $\epsilon$
and its target to be in $W-R$. Thus in the only outstanding case we
may choose $c\in C-C_0$ with

$$
 [c,q]=\epsilon(q)w',\qquad w'\in W-R.
 \tag{3}
$$

Equation (2) still holds. The presence of this extra target really
can enlarge the packet in local modules; it cannot be dropped from
the preceding argument.

## 3. Involution lifting and the active part of the quotient

Recall the endomorphism

$$
 \phi:Q=N/C\xrightarrow{\bar f^{-1}}M/B\longrightarrow Q_0\le Q.
$$

It has kernel $\langle\xi\rangle$ of order two with $\xi=f(w)C$,
since $M\cap BC=BW$. On $I$ the action of a preimage under $f$
of a lift of $q$ is that of $\phi(q)$. Also

$$
 C^\xi=f(I),\qquad [C,\xi]=f(\Pi)
 \tag{4}
$$

by transport of $C_B(w)=I$ and $[B,w]=\Pi$. Put $K_i=\ker\phi^i$
starting at $K_0=1$, and take $s$ large enough that the kernels and
images have stabilized. Write $K_*=K_s$, $L=\phi^s Q$. Then
$\phi|_L$ is bijective.

**Lifting obstruction (both elementary rows).** Some involution $x$
of $N$ with $xC\in K_*$ has $C_C(x)\le IW$. Otherwise start at
$x=f(w)$, an involution over $\xi$. Every involution of $N$ has image
in the even part of $N/D=C_4$. If $x\notin D$, multiply by a commuting
element of $C-C_0$ to put it in $D$ without changing its $Q$ image
or its order. The product is nonidentity because $xC\ne1$. If $x\in D$
already, leave it alone. For the resulting $d\in D$, the involution
$f(d)$ satisfies $\phi(f(d)C)=xC$. Thus a nonidentity image of
height $i$ (in $K_i-K_{i-1}$) leads to one of height $i+1$.
This cannot continue past $s$.

In (3) every element over $\ker\epsilon$ fixes $c$, so the obstruction
gives $\epsilon|_{K_*}\ne0$. Let $j$ be the least index with
$\epsilon|_{K_j}\ne0$, and choose $q\in K_j$ with $\epsilon(q)=1$.
Then $\phi^{j-1}q=\xi$.

## 4. Closing the moving row

First, $\Pi$ is periodic under $f$, in the precise sense

$$
 f^j(\Pi)=\Pi,\qquad f^k(\Pi)\le R\quad(0\le k\le j).
 \tag{5}
$$

To see this, each $y_i$ in (2) is fixed by $K_{j-1}$. If a vector
$v\in C$ is fixed by $K_h$ with $h\ge1$, then $v\in f(I)$ by (4)
and $f^{-1}v\in I$ is fixed by $\phi K_h=K_{h-1}$ (for $h\le j-1$).
The latter equality follows from the index-two growth of the kernels
before stabilization: every strict drop of the image has factor two.
Pull $y_i$ back $j-1$ times, giving vectors in $I$. At each step
the difference at the current element is transported to the difference
at its $\phi$-image. The initial difference at $q$ is $z_i$; the
last is at $\xi$, so lies in $f(\Pi)$ by (4). Consequently
$f^{-(j-1)}\Pi=f(\Pi)$ by orders. Every pulled-back difference
lies in $I$ and the preimage of an element of $R$ lies in $U$.
For the claim that the intermediate planes actually lie in $R$,
read the chain **forwards**: the first is $f(\Pi)\le W$ and is
in $I$ by the last difference calculation, hence in $R$. Its
successors remain in $W\cap I$ since $f(R)\le W$ and each is in $I$.
This also works at $j=1$ without a pullback.

If $V\le L_I(\chi)$ is a plane and $f(V)\le R$, then

$$
 f(V)\le L_I(\chi\circ\phi).
 \tag{6}
$$

Indeed $\chi\ne\tau$ by the parity bound. Transport the sources
from $I\le B$ to $C$; the new character is $\chi\circ\phi\ne0$,
and the targets lie in $R$. In the moving row the new sources must
therefore belong to $IW$, so their $w$-components can be removed.

By (2), (5), (6), for every $k\ge0$ the character $\epsilon\phi^k$
has the plane $f^k(\Pi)$ among its targets in $I$. Take a positive
multiple $m$ of both $j$ and the order of the automorphism $\phi|_L$,
large enough that $m\ge s$. Then

$$
 \eta=\epsilon+\epsilon\phi^m
$$

is nonzero on $K_*$ but zero on $L$. Moreover $\Pi\le L_I(\eta)$:
for each target add the two sources for that same target. Iterate
(6) again using (5). This would make every $\eta\phi^k$ nonzero,
whereas $\eta\phi^s=0$. This contradiction closes
`aOne_alpha_eps1_elem`.

## 5. The stationary elementary row

Here $[C,N]\le I$. In the line calculation of (1), a character taking
value one on $b_i$ and nonzero on $Q$ could in principle have a source
outside $IW$. But two independent targets for that character require
two independent exterior sources modulo $I$, and therefore some linear
combination with $wI$ as image. On removing $w$ this last source realizes
its target in $I$ for the restricted $Q$-character. In particular it
is important not to assume (1) just from stationarity.

One valid cut is the following. If there is **no** $c\in C-IW$ and
nonzero character $\chi$ with $[c,q]=\chi(q)r$ for some $r\in R$,
then $J_N=J_I=J_{G_i}$. Indeed a nonzero $Q$-restriction forces sources
into $IW$ as before, and a zero restriction forces them into $W$,
where there is only one possible nonzero target on the line.
Thus $J_I\ne0$ gives descent. If such a $c$ does exist, its character
is nontrivial on $K_*$ by the lifting obstruction of §3. In this
case, if $j$ is least with $\chi(K_j)\ne0$, pulling back $c$ as
in §4 gives $r=f^j(v)$ for some $v\in\Pi$ (one target, **not** a whole plane).
All pullbacks are defined: the starting source is fixed by $K_{j-1}$
and the last difference at $\xi$ is in $f(\Pi)$. This does not give
the periodicity used in (5).

### 5a. An intrinsic truncation: $C^\xi\le IW$ is impossible

This argument is independent of the character cut. Set $s$ equal to
the **first** stabilization index of §3. Assume $C^\xi\le IW$.
We first show $\xi\in\Phi(Q)$. Otherwise $\phi$ maps $\Phi(Q)$ onto
itself by injectivity, so $\Phi(Q_0)=\Phi(Q)$. For $t\in N$ odd,
choose $d'\in\Phi(D)$ with the same image as $t^2$ in $Q$. Then
$t^2(d')^{-1}\in(\Phi(N)\cap C)-D$, whereas

$$
 \Phi(N)\cap C=f(\Phi(M)\cap B)\le f(I)=C^\xi\le IW\le D
$$

since $\Phi(M)\le D$. In fact this same containment gives a parity
epimorphism $\theta:Q\to C_4$ in the present case: as in L7b §12,
the map $N\to N/D=C_4$ on $C$ is valued in $2C_4$ and kills
$C\cap\Phi(N)$, so it extends therefrom to a map $N\to2C_4$.
Subtracting that extension gives the desired epimorphism with even
subgroup $Q_0$. In particular $Q'\le\Phi(Q_0)$ since $\theta$
annihilates $\Phi(Q_0)$ and $[\Phi(Q):\Phi(Q_0)]=2$ by $\xi\in\Phi(Q)$.

The following steps spell out the adaptation of L7b §§12–13. The
essential difference is that the procedure **does not start on $C$**.
Put $A_i=I^{K_i}$, $V=I^L$ and $Q_i=\phi^iQ$. Since every subgroup
below containing $\xi$ has its $C$-fixed space in $IW$,

$$
 f(A_i)=A_{i+1}W,\qquad f(I^{Q_{i+1}})=I^{Q_i}W
 \qquad(0\le i<s).
$$

Indeed $K_{i+1}$ and $Q_i$ contain $\xi$ and project onto $K_i$
and $Q_{i+1}$ by $\phi$, so the calculation is just pulling back
fixed vectors into $I$ by (4). Thus $[I:A_i]=2^i$, $[V:R]=2^s$,
$I=VA_s$ since $Q=K_*L$ and $V\cap A_s=R$. Also $f(A_s)W=A_s W$
by the last flag equality for the kernels, $A_s\cap U=R$ and
$f(U)=W$. If $\ell_0$ denotes the line $[I,\xi]\le f(\Pi)\cap R$,
we have

$$
 [A_i,q]=f^i([I,\phi^i q]),\qquad
 [A_i,q]=\ell_i=f^i(\ell_0)\quad(q\in K_{i+1}-K_i).
$$

The first formula follows by commuting with $f(A_{i-1})=A_i W$;
the second uses $\phi^i q=\xi$. Each $\ell_i\le R$ because
$K_{i+1}/K_i$ is normal of order two and conjugates act identically
on $A_i$. Also $\dim[I,\phi q]\le\dim[I,q]$ using $A_1\le I$.

Let $d$ be the first index with $K_d$ not elementary: $K_*$ contains
an odd element, and none is an involution. As in L7b §13 Step 2,
$K_d$ is abelian and centralizes $L$. Indeed $Q_{s-i}=K_i L$,
so $(K_i L)'\le\Phi(K_{i-1}L)$ by applying $\phi^{s-i}$ to
$Q'\le\Phi(Q_0)$. Inductively the right side is $\Phi L$ for
$1\le i\le d$, and $[K_i,K_i L]$ lies also in $K_*$. Hence
the squares of elements of $K_d-K_{d-1}$ all equal $\xi$:
they are the same by commutativity, lie in $K_1$ by applying
$\phi$, and cannot be trivial. Choose $x_i\in K_i-K_{i-1}$
through $d$, with differences $D_i$ on $I$. A nonzero mixed
product $D_iD_j$ ($i<j$) of least $i+j$ gives
$D_j I\le A_{i-1}$ and $D_i I\le A_{j-1}$ by commutativity,
minimality and $D_i^2=0$. Thus $\ell_{i-1}=\ell_{j-1}$.
If there is no such product, then $D_d I\le A_{d-1}$ and
$D_d^2=D_1$ gives $\ell_0=\ell_{d-1}$. Either repetition makes
the sequence periodic by injectivity of $f$, with period at most
$d-1$. In particular the sum $T_*=\sum_{i=0}^{s-1}\ell_i$ is
$f$-stable and contains the line $f^{-1}\ell_0$ of $\Pi$.

**Truncation retains a whole period.** Write
$\Phi(Q)=K_h\Phi(L)$. To justify this expression, a sufficiently
large iterate of $\phi$ projects onto $L$ identically on $L$ and
kills $K_*$. Its image of $\Phi(Q)$ is $\Phi(L)$. The intersection
with $K_*$ is $K_h$ because it is $\phi$-invariant by inclusion:
an element of maximum height $h$ gives elements at every lesser
height by iteration, generating $K_h$. Moreover

$$
 \phi^{s-d+1}(\Phi(Q))=\Phi(K_{d-1}L)=\Phi(L),
 \qquad h\le s-d+1.
$$

So the last $s-h$ lines $\ell_h,\ldots,\ell_{s-1}$ span $T_*$.

On each line start the L7b §13 Step 3 rank-one procedure on
$C^{\Phi(G_i/C)}$ with $s$ rounds. This is intrinsic. Since
$G_i/C=Q\times C_2$, its starting space is exactly

$$
 C^{\Phi(Q)}=(V\cap A_h)\,(A_s^{\Phi(L)})\,\langle w\rangle .
$$

Here $\xi\in\Phi(Q)$ excludes any other exterior direction; the
remaining assertion follows by decomposing $I=VA_s$ and imposing
both fixed conditions separately. The answer is

$$
 T_*+D_L+\langle z_i\rangle,
$$

where $D_L$ is the same procedure on $A_s^{\Phi(L)}$ under $L$.
For clarity, each round records the sum of images of all differences
of rank at most one on the current domain, then replaces the domain
by their common kernel there. For an element $lk b_i^\delta$
($l\in L,k\in K_*$), the three summands in the domain have images
respectively those of $k,l,b_i^\delta$ alone, since $L$ fixes $V$,
$L$ preserves $A_s$, $K_*$ fixes $A_s$, and $b_i$ fixes $I$.
Hence any qualifier has qualifying components, and testing those
separately keeps the three domains separate. The last direction
contributes $z_i$ and disappears. On $V\cap A_u$, starting at $u=h$,
the rank of $k$ is $\dim[I,\phi^u k]$ since $K_*$ fixes $A_s$.
If $b$ is the greatest height of a rank-at-most-one element of
$K_*$ on $I$, then $b\ge1$ and every lower height occurs by rank
monotonicity. Thus the qualifying elements on this domain generate
$K_v$ with $v=\min(s,u+b)$, by lifting under $\phi^u$ within
$K_*$. The next domain is $V\cap A_v$ and the images recorded
at heights $u<j\le v$ are precisely $\ell_{j-1}$ by restricting
to $V\cap A_{j-1}$. This proves the claimed active answer.
Finally $f(D_L)=D_L$: for the stable domain $E$ one has
$f(E)W=EW$ initially by $f(A_s)W=A_sW$ and
$\phi(\Phi(L))=\Phi(L)$. This identity gives
$f([E,\phi l])=[E,l]$ and persists on taking the common kernel
by the same equivariance and the trivial action on $W$.

One of the $z_i$ is in $T_*$, so equal line orders force all three
answers to equal $T_*+D_L$. This nonzero subgroup of $I$ descends.
Hence $C^\xi\not\le IW$ is necessary in the stationary row.

## 6. The $n=2$ quotient with derived group of order two

Use the notation of L7b §§10–10d. Thus $I$ and the two quotients
$B/I,C/I$ are elementary. Let $d\in D$ map to the generator of $Q_0$,
$[I,d]=\langle p\rangle\le R$, $[I,Q]\le R$, $[I:R]=4$,
$S=N/C\simeq M/B$, $X=CT/C$, $Y=f(BC_0)/C$. Denote the preimage
of $Y$ in $N$ by $\widetilde Y$. It has index two. Write

$$
 F=f(I)=C_C(\widetilde Y),\qquad F_*=f^{-1}(IW),\qquad
 V_M=[B,M'],\quad V_N=[C,N'].
$$

In particular $W\le F$ and

$$
 \Phi(\widetilde Y)\le F,\qquad
 [C,\widetilde Y]\le F. \tag{7}
$$

Indeed $(BC_0)/I$ is elementary abelian, and $[B,BC_0]\le I$.
For $g\in N$ write $D_B(g),D_C(g)$ for the differences on $B/I,C/I$,
and $P(\bar b,\bar c)=[b,c]$ for the bilinear pairing. The operators
depend only on $gBC$. In additive notation, equivariance is

$$
 P(D_B(g)\bar b,\bar c)+P(\overline{b^g},D_C(g)\bar c)
      =(g-1)[b,c]. \tag{8}
$$

For every nonzero $x\in T/I$, $P(x,C/I)$ has dimension at least two
by the strict bound in $N$. Also $\operatorname{im}D_C(d)|_{C_0/I}$
is the line $M'B/B$ under the identification $BC_0/B=C_0/I$:
$M=BC_0\langle d\rangle$ and $|S'|=2$.

**If $X\le Y$ then $Y$ is even.** Indeed $F\le C_C(T)=IW\le D$.
An odd lift in $\widetilde Y$ has square outside $D$, contradicting
(7). This closes L9b (β) without having to recognize $\langle p\rangle$
on the lines.

**The even case (γ) is impossible as well.** In this case
$\widetilde Y=CD$ by indices, so $d\in\widetilde Y$,
$d^2\in F\le IW$ and $[C_0,d]\le F\le IW$ by (7).
Since $M/B$ is nonabelian, some $[y,d]$ for $y\in C_0$ is outside
$I$; it must belong to $wI$. Hence $IW\le IM'$. Now $M/IM'$ is
abelian and generated by the images of $B,C_0,d$, whose squares
all belong to $IM'$. Therefore

$$
 \Phi(M)\le IM',\qquad \Phi(N)\le FN'\le D,
$$

impossible since $N/D$ is cyclic of order four. Note that this
uses $f(I)\le D$; the same shortcut is unavailable in (α).

**Suppose $X\not\le Y$** (L9b (α)). Then $XY=S$, so $\widetilde Y$
maps onto $Q$ and $F\cap I=R$. Because $|F:R|=4$ and $W\le F$, an
odd $t\in\widetilde Y$ gives

$$
 c=t^2\in F-C_0,\qquad F=W\langle c\rangle,\qquad F\cap C_0=W .
$$

For every $g\in N$ we can compute $D_C(g)$ using a lift in
$\widetilde Y$. By (7) and $[C,N]\le C_0$ its image lies in
$\langle wI\rangle$. In particular the image for $d$ on $C_0/I$
is this whole line, and thus

$$
 V_M=\Pi,\qquad V_N=f(\Pi)\le R.
$$

The last inclusion uses $N'\le CT$ since $Q$ is abelian, and
$f(\Pi)\le W$. By (8), $P(D_B(d)\bar h,C/I)\le\langle p\rangle$
for $h\in T$, so $D_B(d)$ kills $T/I$. Since $S=XY$, $Y$ abelian,
$X$ abelian, and $|S'|=2$, **both** odd images $tBC,tdBC$ act
nontrivially on $T/I$: otherwise $[X,Y]=1$. Their difference images
there equal $S'$ inside $X=T/I$. Consequently (8) with $h\in T$
gives

$$
 V_N\le[I,t],\qquad V_N\le[I,td].
$$

Both right sides have order at most four since $[I:R]=4$. Hence
both are $V_N$, so $p\in V_N$ and $[I,Q]=V_N$.

Write $x_b=D_B(d)\bar b\in T/I$ and $z_b=[b,w]$. For all $b\in B$,
(8) gives

$$
 P(x_b,C/I)\le\langle p,z_b\rangle,\quad
 P(x_b,\bar y)\equiv z_b\pmod{\langle p\rangle}
 \quad\text{if }y\in C_0,\ D_C(d)\bar y=\bar w. \tag{9}
$$

Consequently $x_b=0$ exactly when $z_b\in\langle p\rangle$;
otherwise $P(x_b,C/I)=\langle p,z_b\rangle$. In fact $x_b$ is fixed
by $t$ on $T/I$ since $D_B(t),D_B(d)$ commute and $D_B(t)$ has
image in $T/I$. The fixed hyperplane there is $X\cap Y$: $Y$
is abelian, and the action has rank one. Thus representatives of
$x_b$ in $T$ belong to $\widetilde Y$ and centralize $c\in F$.
We may replace $C$ by $C_0$ in the image equality in (9).

If $p\notin\Pi$, the $x_b$ span a plane. But $[C,N]\le IW$
by the bound on $D_C(g)$ above, so $[B,M]\le F_*$.
Now

$$
 F_*\cap I=f^{-1}(F\cap IW)=U,\qquad
 |F_*:U|=4,\qquad
 f([F_*,C_0])=[IW,\widetilde Y]=[I,Q]=V_N.
$$

Thus $[F_*,C_0]=\Pi$, contradicting (9) on any nonzero $x_b$.
Hence $p\in\Pi$. Take $b\in B-T$ with $z_b=p$. By (8) for all
$g\in N$,

$$
 P(D_B(g)\bar b,C/I)\le [I,Q]+\langle p\rangle=V_N .
$$

Thus $[C,G_i']=V_N$ on this line: $G_i=\langle N,b\rangle$,
$N'$ and the mixed commutators normally generate its derived group,
and $V_N\le R$. The line rule is intrinsic, contains $V_N$ on every
line and has constant order, so it is $V_N$ on every line. Now
(9) gives $\Pi\le V_N$ by varying $b$. Equality by orders gives
descent of $\Pi$. This excludes (α).

## 7. Two common tests for the large-$a$, $n>2$ cells

### 7a. A Frattini obstruction not requiring line recognition

No $f$-stable subgroup $J\le D$ contains $B^2[B,M]$. Indeed $M=BD$
gives

$$
 \Phi(M)J=\Phi(D)J\le\Phi(N)J.
$$

Both sides are subgroups because the Frattini subgroups are normal,
and have the same order by $f$. The left side is in $D$, but an
odd element of $N$ has square outside $D$. This works in **every**
row. A computable version is to start at $J_0=B^2[B,M]$ and form
$J_{k+1}=\langle J_k,f(J_k)\rangle$ while $J_k\le D$. This procedure
must leave $D$ in at most $1+\log_2[D:J_0]$ steps by strict growth.
In particular for the notation $X,Y,F$ of §6 but unrestricted
$n>2$, if $X\le Y$ one cannot have all of

$$
 B^2\le IM',\qquad W\le IM',\qquad N'\le IM'.
$$

Otherwise $F\le C_C(T)=IW$, so $f(IM')=FN'\le IM'$ and $J=IM'$
contradicts the obstruction. If $I$ is elementary the first condition
is automatic by the nondegenerate pairing.

### 7b. Strengthening the half-weight comparison

Use L7b §9: $[I:I^H]\ge|H|$ for $H\le Q$ and equality means tight.
Let $\Lambda_0,\Lambda$ be the largest tight subgroups inside $Q_0,Q$,
with orders $\lambda_0,\lambda$. For $Z=M,N,G_i$ and $A=B,C,C$,
respectively, a half subgroup is a subgroup $H>A$ with
$[A:C_A(H)]=2[H:A]$. Denote by $P_M,P_N,P_i$ the preimages of
$\Lambda_0,\Lambda,\Lambda$ in these groups. They are normal
maximal half subgroups of respective relative orders
$2a\lambda_0,a\lambda,2a\lambda$.

First, $\lambda=\lambda_0$ or $2\lambda_0$. In fact any tight $H$
containing an odd element has $H\cap Q_0$ tight: its fixed group
contains $I^H U$ of order $2|I^H|$, so use the lower bound at
$H\cap Q_0$. Apply this to $\Lambda$.

Second, if $H,K$ are **distinct maximal** half subgroups and $H$
is normal, then

$$
 H\cap K=A,\qquad C_A(H) C_A(K)=A,\qquad [A,K,H]=1. \tag{10}
$$

The first claim is L7b's half-intersection inequality. Put
$h=[H:A], k=[K:A]$. The join $HK$ has relative order $hk$ and
cannot be half by maximality. Hence its fixed index is at least
$4hk$, also the product of the two fixed indices. Equality gives
the second claim. The last follows because $K$ fixes its own fixed
subgroup and normalizes $C_A(H)$.

**Matched maxima: $f(P_M)=P_N$.** Here $\lambda=2\lambda_0$ by
orders. In the slack cell this forces the stronger bound

$$
                   4a\lambda_0^2\le n . \tag{11}
$$

Indeed if not, $P_i$ has relative order $4a\lambda_0>2n/\lambda$,
and every half subgroup not contained in $P_i$ has relative order
at most $2n/\lambda$ by the argument of L7b §9. This makes $P_i$
the unique largest half subgroup on every line. **No intrinsic
recognition in the two kernels is needed**, since the stated matching
already carries one chosen subgroup to the other. Now
$I^{\Lambda_0}=I^\Lambda U$ by tightness, and $I^{\Lambda_0}>U$
in the slack row. Therefore

$$
 1\ne[I^{\Lambda_0},M]=[I^\Lambda,M]\le[I^\Lambda,N]
     =[I^\Lambda W,N].
$$

The extremes have equal orders under $f$ (centres of the matched
subgroups), and $[Z(P_i),G_i]=[I^\Lambda,N]$ is intrinsic on the
lines, giving descent. For the tight row $P_M=M,P_N=N$, so the
matching is automatic but the nontriviality step fails.

**Distinct maxima: $f(P_M)\ne P_N$.** This is possible only for
slack. Put $L_1=\pi f(P_M)$, $L_0=\pi f^{-1}(P_N)$ with
$\pi:P\to Q$. Then

$$
 \begin{aligned}
 &L_1\cap\Lambda=L_0\cap\Lambda_0=1,\quad
 |L_1|=2a\lambda_0,\quad |L_0|=a\lambda,\quad
 n\ge a\lambda_0\lambda,\\
 &[I:I^{L_1}]=2|L_1|,\qquad [I:I^{L_0}]=2|L_0|,\\
 &C=I^\Lambda f(I^{\Lambda_0}),\qquad
 B=I^{\Lambda_0} f^{-1}(I^\Lambda W).
 \end{aligned} \tag{12}
$$

Apply (10) first in $N$, then in $M$. The trivial relative
intersections give the orders, disjointness and size bound by
projection. The fixed-space product in $N$ is initially
$I^\Lambda W f(I^{\Lambda_0})$; $W\le f(I^{\Lambda_0})$ removes
the redundant factor. The other product is direct from (10).
Intersecting the two transported fixed spaces with $I$ gives
$I^{L_1},I^{L_0}$ respectively; since each space supplements $I$
in its own CD member, their fixed indices on $I$ are their full
fixed indices. This proves (12). In particular here $X\cap Y=1$,
since the preimages of $X$ and $Y$ are contained in $P_N$ and
$f(P_M)$ respectively. Any nontrivial $X\cap Y$ therefore forces
the matched case, so (11) is necessary for that part of slack.

### 7c. A chain in the tight case, and its limit

Suppose $X\le Y$, with $a>1$ and any $n>2$. This gives a
well-defined epimorphism

$$
 \phi:Q=N/CT\xrightarrow{\ f^{-1}\ }\ M/BC_0=Q_0
$$

where the arrow denotes the map induced by $f^{-1}$ followed by
projection (not an isomorphism). Its kernel is $Y/X$ of order two.
Writing $\xi$ for its generator, $f(I)=I^\xi W$ since
$C_C(T)=IW$. Thus $[I:I^\xi]=2$. In particular this lies in the
matched case of §7b. With $K_i,Q_i,L,s,A_i,V$ as in §5a, the
same fixed-space identities hold:

$$
 f(A_i)=A_{i+1}W,\quad f(I^{Q_{i+1}})=I^{Q_i}W,\quad
 [I:A_i]=[I^{Q_i}:R]=2^i,\quad I=VA_s.
$$

To see this, for a subgroup of $Q$ containing $\xi$ take its full
preimage in $N$, which contains $\widetilde Y$ and has $C$-fixed
group $I^{H}W$. Its preimage by $f$ contains $BC_0$, and its $B$-fixed
group is $I^{\phi H}$. Apply this with $H=K_{i+1},Q_i$ and compare
orders. The product follows by intersection $V\cap A_s=R$. If $I$
is elementary then $\widetilde Y$ has squares in $f(I)\le IW\le D$,
so $\xi$ must be even, just as in §6.

These identities do not identify $I$ or $IW$ by a rule on the
lines. In particular, $\Phi(G_i/C)$ need not be $\Phi(Q)$ in
this setting. The truncated procedure of §5a is not applied here.

## 8. Local GAP controls and residual map

All four scripts in this directory use the prefix
`leaf_O4_strictEven_partialOne`. Each finished in under ten minutes.
These are screens of ingredients, **not** group witnesses, exhaustive
searches for witnesses, or substitutes for the transport proofs.

* `.g`: 126 linear packet models including 54 with an extra target
  outside $R$, 35,520 subgroup restrictions (130 rich cases with
  small fixed-space jump), and 864 quotient endomorphisms with
  2,048 lift stages and 15,809 active-character tests. The extra
  target models are why §2 does not simply assert $J_N=J_I$.
* `_truncate.g`: 54 matrix groups using the L7b filtration family
  but starting at the Frattini fixed space, 498 checks of the
  kernel cutoff, including 161 with the parity epimorphism.
* `_two.g`: 44 quotient configurations with non-contained $X$,
  560 acting elements, 70 even-square and 252 other maximal
  subgroups, 380 cyclic-quotient Frattini checks, 114 binary pairing
  models (96 with $p$ outside the distinguished plane).
* `_half.g`: 6 constructed pairs of distinct normal maximal half
  subgroups; a separate small-group sample found no such pairs.
  The latter run included 326 tight comparisons, 616 restrictions
  and 4,472 Frattini containment tests. Time-capped counts can vary.

All rows retain the original leaf and L7b §14 hypotheses. **No Lean
change is warranted.**

| L7 residual cell | L9 disposition |
|---|---|
| `aOne_alpha_eps0_elem` | **Open.** §5a excludes $C^\xi\le IW$. In the other case either no exterior rank-one source and $J_I=0$, or an exterior source with character active on $K_*$ (§5). |
| `aOne_alpha_eps1_elem` | **Closed**, §§2–4: repeated targets descend unless there is an exterior packet, which contradicts the active-character iteration. |
| `aLarge_n2_derived2` | **Closed**, §6: odd contained case by squares, even contained case by Frattini comparison, non-contained case by (8)–(9) and the line derived-action rule. |
| `aLarge_nMore_tight` | **Open.** §7a applies; either $X\not\le Y$, or the flag and restrictions of §7c hold. |
| `aLarge_nMore_slack` | **Open.** §7a applies; matched maxima require (11), distinct maxima require (12) and $X\cap Y=1$. |
