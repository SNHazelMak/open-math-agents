# L9 — `leaf_O4_strictEven_partialOne`: repeated characters and maximal half subgroups

**Partial.** The elementary moving row `aOne_alpha_eps1_elem` is impossible,
including both alternatives of the L9b second-difference test. At $n=2$
all three alternatives of the L9b quotient test are impossible.
The maximal-half argument in §7d also excludes the matched slack
boundary, with no uniqueness assumption on maximal half subgroups.
Section 7e gives a uniform bound on the fixed spaces of **every**
subgroup of either action quotient in the remaining cases.
Section 7f constructs a two-quotient replacement for the flag of §7c
even when $X\not\le Y$, and obtains a necessary rank-one pairing.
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

### 5b. The first loss of an exterior fixed vector

In the remaining stationary case let $j$ be least with
$C^{K_j}\le IW$. It exists by the lifting obstruction and $j\ge2$
by §5a. In fact
$$
   2\le j\le s-2,\qquad
   \log_2[I:I^{K_i}]=i+\min(i,j-1)\qquad (0\le i\le s).
$$
Indeed $C^{K_i}=f(I^{K_{i-1}})$ for $1\le i\le s$.
The index of $I^{K_i}$ in this fixed group is four before $j$
and two thereafter, proving the formula. Start the involution lift
of §3 at $f(w)$; through height $j-1$ one can always adjust the
lift into $D$ using an exterior element fixed by $K_{j-1}$.
This gives involutive images at each height through $j$. They
generate $K_j$ by the index-two steps and are all even. Since
$K_s L=Q$ and $L\le Q_0$, this first gives $j<s$.

There is a marked line in $\Pi$ whose first $s$ images by $f$
are all in $R$. In fact set $A_i=I^{K_i}$ and
$E_i=[A_{i-1},K_i]$ for $1\le i\le s$. This is the image of
any single difference at height $i$ on $A_{i-1}$, so it has
dimension two before $j$ and one thereafter. It starts at
$E_1=f(\Pi)$ since $C^\xi$ contains an exterior vector.
For $i\ge2$, commuting $f(A_{i-2})=C^{K_{i-1}}$ with $K_i$
gives $E_i\le f(E_{i-1})$, with equality when dimensions agree.
By induction all $E_i$ lie in $R$: the first lies in $I\cap W$,
and subsequent ones lie in $I\cap f(R)$. Pull the line $E_j$
back through these inclusions to obtain the marked line. This
gives a finite orbit segment, not necessarily a periodic orbit.

For one more even step let $x\in N$ be the involution over height
$j$ just constructed. If needed, multiply it by an exterior
$c\in C^{K_{j-1}}-IW$ to get $d\in D$. Though $d$ need not be an
involution, its square lies in $R$: the correction contributes
$[c,x]\in f(E_{j-1})\le W\cap I=R$, the last containment using
stationarity $[C,N]\le I$. Thus $f(d)^2\in W\le D$, so $f(d)$ is
even and supplies a height-$(j+1)$ generator. This gives
$K_{j+1}\le Q_0$, as claimed; in particular $|K_s|\ge16$.

If $s=j+2$, then necessarily $f(w)\notin D$ and
$f^{j+1}(\Pi)\not\le R$. Indeed put $y=f(d)$, adjusting $y$ into
$D$ by the same $c$ if needed. Its adjusted square belongs to
$y^2 A_{j-1}$: $K_{j-1}$ is normal, so $[c,y]$ is fixed by it
and lies in $I$. Now $f(A_{j-1})=A_j W\le D$. Therefore $f(y^2)$
must be outside $D$, or the adjusted element maps to a further
even generator at height $s$. But $y^2\in W\cap f^{j+1}(\Pi)$
and $f(R)\le W\le D$, proving both conditions.
In this equality case the last generator in $Q$ has square $\xi$
and an order-four lift $t$ in $N$: take $t$ to be the $f$-image
of the adjusted $y$. Its square is in $f(w)A_jW$ since
$y^2\in W-R$ and $f(R)\le W$; $f(w)$ centralizes $A_jW$.
Thus $N=D\rtimes\langle t\rangle$ since $t$ is odd.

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

## 7. Tests for the large-$a$, $n>2$ cells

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

### 7d. Maximal half families: matched slack requires strict inequality in (11)

In the matched slack case put $p=a\lambda=2a\lambda_0$, $V=I^\Lambda$
and $J=[V,N]$. By §7b, $\Lambda$ contains an odd element,
$I^{\Lambda_0}=VU$, and $V>R$. The centres of $P_M,P_N,P_i$
are $VU,VW,V$, respectively. Thus
$$
 1\ne [VU,M]=[V,M]\le J=[VW,N]=f([VU,M]),
 \qquad J=[V,G_i].
$$
The inclusion is equality by orders. In particular $f(J)=J$ and
$J\le V\le D$. The difficulty is recognizing $J$ on the lines.
We will prove that
$$
          \Pi\le J,\qquad n>4a\lambda_0^2. \tag{13}
$$

Work in the action quotients $S=N/C\le L_i=G_i/C$, using $C^H$
and $[C,H]$ for fixed and difference groups. Write
$D_0=P_N/C$ and $D_i=P_i/C$ (local notation). These are normal
maximal half subgroups of orders $p,2p$ with $D_0=S\cap D_i$.
Here half means that the fixed index is twice the order, and
maximal always means maximal under inclusion among half subgroups.

**Family comparison.** In any one of these quotients two distinct
maximal halves $H,K$ intersect trivially and $C=C^H C^K$.
Indeed the nontrivial-intersection argument of L7b §9 does not
require normality. Their join has order at least $|H||K|$ and
fixed index at least four times its order (strict bound, and the
join is not half). This index is also at most $4|H||K|$ since
the fixed group is the intersection. Equality gives the product
of fixed groups. In particular on line $i$, for every maximal half
$K\ne D_i$,
$$
        [C,K]=[V,K]\le J. \tag{14}
$$

Each maximal half $H$ of $S$ lies in exactly one maximal half $K$
of $L_i$, with $K\cap S=H$. Existence is by finiteness, uniqueness
by trivial intersections. To check the intersection, if $K$ is
exterior, $C^{K\cap S}$ contains $C^K\langle w\rangle$ and $w$
is not fixed by $K$ (the L8 transvection, `test2/report.md` §3).
If $K\cap S\ne1$, the strict bound gives equality and makes
$K\cap S$ half. This also proves the converse: every maximal half
$K$ of $L_i$ meeting $S$ nontrivially arises this way, by enlarging
$K\cap S$ to a maximal half in $S$ and using uniqueness. The
exceptions have order two.

For $h\ge2$ a power of two let $m(h)$ count maximal halves of $S$
of order $h$, and $e_i(h)$ count those extended to order $2h$ on
line $i$. For $k\ge4$ the intrinsic count of maximal halves of
order $k$ in $L_i$ is
$$
                m(k)-e_i(k)+e_i(k/2).
$$
Downward induction from orders beyond $|L_i|$ proves that every
$e_i(h)$ is independent of $i$. No line isomorphism was assumed
to preserve $S$.

**Competition is compulsory.** Every line has an exterior maximal
half $K\ne D_i$ of order at least $2p$. Otherwise the counts give
$e_i(p)=1$ and $e_i(h)=0$ for $h>p$ on all three lines. Then
the maximal halves of order $2p$ in each line are precisely $D_i$
and the *same actual* maximal halves of order $2p$ of $S$.
Take the multiset of abstract isomorphism types of their full
preimages in $G_i$. It is intrinsic; cancel the common terms
from $N$ to obtain $P_1\simeq P_2\simeq P_3$. But then
$\pi^{-1}\Lambda$ with kernels $P_M,P_N$ is a smaller witness:
it contains $B$, has an odd element, and intersects the three
lines in $P_i$. The original quotient maps therefore remain onto,
and the matched hypothesis gives the kernel isomorphism. It is
proper since $\Lambda=Q$ would imply tightness of $Q_0$.
This contradicts minimality. Applying (14) to an exterior competitor
gives $z_i\in J$ for every $i$, proving the first assertion of (13).

**The boundary.** Suppose $n=4a\lambda_0^2$. Then
$|L_i/D_i|=2n/\lambda=2p$. Thus every competitor just found has
order $2p$, projects onto $L_i/D_i$, and generates $L_i$ together
with $D_i$. In fact this is true of *every* maximal half of order
$2p$ other than $D_i$, exterior or not. Each has $[C,K]=J$ by
(14), since $D_i$ fixes $V$. If there are at least three maximal
halves of order $2p$, the strict majority value of $[C,K]$ recognizes
$J$ intrinsically on all lines and gives descent. Consequently
there are exactly two, $D_i$ and an exterior $K_i$. Put
$H_i=K_i\cap S$, a maximal half of $S$ of order $p$.

We identify all $L_i/D_i$ with $Q/\Lambda$ by the ambient projection.
The map $S\to Q/\Lambda$ has kernel $D_0$, so the image of $H_i$
is a hyperplane (subgroup of index two). These three hyperplanes
are distinct. Indeed $C=V C^{K_i}$ and $V\cap C^{K_i}=R$, so
$[V:R]=4p$. Also $C=V C^{H_i}$, so $[V:V^{H_i}]=2p$. Write
$w=v_i u_i$ with $v_i\in V$, $u_i\in C^{K_i}$. Then $v_i$ is fixed
by $H_i$ and an exterior element of $K_i$ moves it by $z_i$.
Since $[V^{H_i}:R]=2$ and $K_i$ maps onto $Q/\Lambda$,
$$
                     [V^{H_i},Q/\Lambda]=\langle z_i\rangle.
$$
Here $V^{H_i}$ is invariant since the projected subgroup is normal.
The three distinct right sides prove the claim.

Fix line $i$ and take the other two indices $j,k$. Both $H_j,H_k$
are maximal halves of $L_i$: neither can extend there, since the
only exterior maximal halves of order $2p$ intersect $S$ in
$D_0,H_i$. Write $F_i=[C,D_i]$. Then
$$
             [V,H_j]=[C,H_j]=[C^{K_i},H_j]\le F_i,
$$
and similarly for $k$. The equalities follow from the two products
of fixed groups. The inclusion uses $L_i=K_iD_i$: on a vector
fixed by $K_i$ the action of an element written in that order is
the action of its $D_i$ factor. As the two distinct hyperplanes
generate $Q/\Lambda$, this gives $J\le F_i$ (the sum of the
individual difference groups contains all differences by telescoping,
or use the normality of $F_i$). Thus the **intersection** of the
two images from the maximal halves of order $2p$ is $J$ on every
line. This yields the missing intrinsic rule and contradicts descent.
Together with (11) this proves (13).

### 7e. A common saturation obstruction, including stationary elementary bottoms

For a finite 2-group $L$ acting on a finite abelian 2-group $A$ put
$$
        d(H)=\log_2 [A:A^H]-\log_2 |H| \qquad(H\le L).
$$
This is submodular: $d(H\vee K)+d(H\cap K)\le d(H)+d(K)$,
by the product arguments for the orders and fixed spaces. Fix a
power of two $h\ge2$. Call $H$ saturated in $L$ if for all $H<K\le L$
$$
 d(K)-d(H)\ge c([K:H]),\qquad
 c(m)=\begin{cases}1&1<m<h,\\2&m\ge h,\\0&m=1.\end{cases}
$$
Here $c$ is nondecreasing and $c(mn)\le c(m)+c(n)$.

* If $H$ is saturated in $L$, then $H\cap L'$ is saturated in each
  $L'\le L$. For $H\cap L'<K\le L'$, compare $K$ with $K\vee H$:
  $d(K)-d(H\cap L')\ge d(K\vee H)-d(H)$ and
  $[K\vee H:H]\ge[K:H\cap L']$.
* Saturation is transitive. If $H$ is saturated in $L'$ and $L'$
  in $L$, for $H<K\le L$ split the gain at $K\cap L'$ and use the
  previous comparison on the upper step. The two lower bounds add
  to at least $c([K:H])$.

Thus intersections of saturated subgroups are saturated. Write
$T_h(A,L)$ for the least saturated subgroup. It is intrinsic to
the action. The restriction to $L'$ has least saturated subgroup
contained in $T_h(A,L)$, with equality if $T_h(A,L)\le L'$.
In a strict action ($d(H)\ge1$ for $H\ne1$) every half subgroup
$E$ of order at least $h$ belongs to $T_h$ in the sense $E\le T_h$:
adjoining it to any saturated subgroup not containing it costs at
most $1-d(E\cap T)$ for that subgroup $T$. For a nontrivial
intersection the cost is nonpositive; otherwise the index is at
least $h$ and the cost at most one. Both are impossible.

**Claim.** The following actions have $T_h$ equal to the whole acting
group: $(I,Q_0)$, $(I,Q)$, $(B,M/B)$, $(C,N/C)$ and $(C,G_i/C)$.
Use $h=2$ at $a=1$ in the stationary elementary case and
$h=a\lambda$ for $a>1$, whether or not the maxima are matched.

First suppose $a>1$. By absorption in the three strict actions,
the least saturated groups contain the projection kernels to
$Q_0,Q,Q$ respectively. Indeed §7b's maximal halves contain those
kernels and have orders $2a\lambda_0,a\lambda,2a\lambda$, all at
least $a\lambda$ by $\lambda\le2\lambda_0$. Above the kernels, the
fixed groups for a projected subgroup $H$ are, respectively,
$I^H,I^H W,I^H$. Thus all **increments** of $d$ are just those
on $I$ for the projected subgroups. The three least saturated
groups are therefore full preimages of
$$
   T_0=T_h(I,Q_0),\qquad T=T_h(I,Q),\qquad T=T_h(I,Q).
$$
The correspondence here uses only comparisons with overgroups of
the given subgroup, not an assumption about smaller subgroups.

At $a=1$ the same proof works for $M$ and the lines using the
order-two kernels. For $N$, where the projection kernel is trivial,
we must instead prove $T_2(C,Q)=T_2(I,Q)$. Use §3's $K_i$, stopping
at the first stabilization $s$. Every step $K_i<K_{i+1}$ has
index two, with
$$
 [C^{K_i}:C^{K_{i+1}}]\le4 .
$$
For $i=0$ this is (4); for $i>0$ use
$C^{K_i}=f(I^{K_{i-1}})$ by pulling back the action through
$\phi$, as $K_i$ contains $\xi$ and $\phi K_i=K_{i-1}$.
Thus the index is $[I^{K_{i-1}}:I^{K_i}]$, at most the previous
index on $C$ by intersection with $I$. The bound also holds on
$I$. Every saturated subgroup on either module must contain every
$K_i$: once it contains $K_i$, saturation restricts to $K_{i+1}$,
where $K_i$ is not saturated. Above $K_s$ the fixed groups on
$C$ are $I^H W$ by §3's lifting obstruction. The two tests on
these overgroups therefore coincide, as claimed.

Now in both cases the preimage orders in the two kernels agree by
$f$, giving $|T|=2|T_0|$. By restriction $T_0\le T$, and $T$
cannot lie in $Q_0$, since then restriction gives equality.
The fixed groups $I^{T_0}$ and $I^T W$ correspond by $f$, so
$I^{T_0}=I^T U$: the index is two and an odd element moves $U$.
Consequently
$$
 [I^{T_0},M]=[I^T,M]\le[I^T,N]=[I^T W,N].
$$
Equal orders give equality, and the common line rule
$[I^T,G_i]$ is the same subgroup. Descent forces $I^{T_0}=U$.
Saturation then forces $T_0=Q_0$ (a proper overgroup with unchanged
fixed group would lower $d$). This proves the claim.

**Quantitative consequences.** For each of the displayed actions
and every subgroup $F\le L$,
$$
     h^{d(L)-d(F)}\le [L:F]. \tag{14a}
$$
Indeed from a proper $F$ there is always a strict enlargement failing
the saturation threshold. Every positive gain is exactly one and
costs index at least $h$. Multiply along this finite increasing chain.
In particular for $a>1$, with $\delta=\log_2([I:U]/n)$,
$$
 \lambda_0 h^\delta\le n,\qquad
 \lambda h^\delta\le 2n.
$$
Take $F=\Lambda_0,\Lambda$, respectively. At $a=1$ the line
fixed-index bound gives $[I:I^F]\ge|F|$ by taking the preimage
of $F$ in $G_i/C$, so the same inequalities apply with the same
definitions of the largest tight subgroups. In particular every
maximal subgroup of either $Q$ or $Q_0$ has fixed space on $I$
of index over the full fixed space at most four. The assertion
for *all* subgroups in (14a) is stronger than a bound at $F=1$.
When $\delta=0$ the numerical test at $1$ alone excludes nothing.

**Stronger threshold for matched maxima.** In matched slack use the
notation of §7d, and write $A=Q/\Lambda=Q_0/\Lambda_0$ via the
ambient identification. The matched isomorphism induces an
automorphism $\psi$ of $A$ and identifies the $A$-actions on $VU$
and $VW$ via $\psi$. In both actions the fixed indices for *every*
subgroup of $A$ are the same as on $V$, since $U,W$ are fixed
summands modulo $R$. Thus $T=T_h(V,A)$ is $\psi$-invariant for
**every** threshold $h$. If $h=2p$, the line action on $C$ absorbs
$D_i$ and has least saturated group the full preimage of $T$.
Its fixed group $V^T$ is therefore intrinsic on all lines.
The two kernel fixed groups $V^T U$ and $V^T W$ match under $f$.
As in §7d, $[V^T,N]=[V^T,M]$ then descends unless $V^T=R$,
which forces $T=A$ by saturation. Consequently
$$
      (2p)^\delta\le |A|=n/\lambda_0.
$$
Indeed $d(A)=\delta$ on $V$ by tightness of $\Lambda$, so this
is (14a) for $F=1$. In particular if $\delta\ge2$ the lower bound
on $n$ is already $16a^2\lambda_0^3$. The distinction between
$h=p$ and $h=2p$ matters: the latter absorption was only used in
the **lines**, not in the two smaller kernel actions.

**Necessary normal jumps in the same quotient.** In §7d we can
require each exterior competitor of size at least $2p$ to be
normal in its line quotient. In fact for a maximal half $H$ in
$S$ of order at least $p$, its unique maximal extension $K$ in
$L_i$ is normal there exactly when $H$ is normal in $S$.
If $K$ is exterior this follows by uniqueness and $L_i=KS$;
if $K=H$, conjugation by $b_i$ also preserves $H$. To see the
last point, the commutators with $b_i$ in the quotient lie in
$X$ of order $a$. Since $|H|\ge p>a$, two elements of $H$ have
the same commutator with $b_i$, giving a nonidentity element of
$H$ fixed by $b_i$. Thus $H$ and its conjugate as maximal halves
of $L_i$ intersect nontrivially and coincide. Now repeat the
family counts at $k\ge2p$ and the cancellation argument of §7d
with **normal** maximal halves alone, noting $D_i$ is normal.

For each such competitor $K$ put $H=K\cap S$. Its projections
$T<T'$ to $A$ (of $H,K$ respectively) are normal, of index
$[T':T]=2$, with $|T|\ge p$. By the fixed-group products in §7d,
$$
 [V:V^T]=2|T|,\qquad [V:V^{T'}]=2|T'|,\qquad
                 [V^T,T']=\langle z_i\rangle .
$$
For the last equality decompose $w=v u$ with $v\in V$ and
$u\in C^K$; $v$ is $H$-fixed and moves by $z_i$ under an exterior
element of $K$. The fixed index two makes this the entire image.
Hence the sum of the target lines for **all** normal jumps of
these orders and fixed indices in $(V,A)$ must contain $\Pi$.
This sum is $f$-stable by the matched actions on $VU,VW$; it
cannot simply be assumed intrinsic on the lines.

**Transfer to §5b when $\lambda>1$.** The comparison in §§7b,
7d and the strengthened thresholds in this section still work
for $a=1$ in the stationary elementary row if $\lambda>1$.
Indeed for every nontrivial tight subgroup $F$ of $Q$ the
strict bound in $N$ forces $C^F=I^F W$: an exterior fixed vector
would give $[C:C^F]=[I:I^F]=|F|$. This also holds for every
overgroup of $F$, so the preimage of $\Lambda$ is maximal half
in $N$. The other two maximal halves use the order-two kernels
as before. For $h=\lambda$, absorption in $N$ now forces the
least saturated subgroup to contain $\Lambda$, and on that
interval the $C$ and $I$ increments coincide. The least saturated
subgroup on $I$ also contains $\Lambda$: adjoining any tight
group costs at most zero by submodularity and $d\ge0$.
Thus the projection proof works for this $h$, too.

In particular matching is equivalent here to $\xi\in\Lambda$:
$f(P_M)/C$ contains $\xi$, so a nontrivial intersection forces
equality. When matched, $\phi\Lambda=\Lambda_0=\Lambda\cap Q_0$,
and $K_s\le\Lambda$. For the latter, $\Lambda$ has an odd
element; $\Lambda\cap K_s$ contains one too, by subtracting the
stable projection to $L$ (a sufficiently high iterate of $\phi$).
Such an element has height $s$ and its iterates generate $K_s$.
Hence in the matched case $[I^{K_s}:R]=|L|2^{\delta-j+1}$ by
§5b. In particular the tight case requires $|L|\ge 2^{j-1}$;
the active quotient alone cannot be tight.

### 7f. Two quotient maps, without a containment assumption

Take $a>1$. There are epimorphisms
$$
     \alpha:S=N/C\longrightarrow Q,\qquad
     \beta:S\xrightarrow{\bar f^{-1}}M/B\longrightarrow Q_0,
$$
with kernels $X,Y$ of orders $a,2a$. In particular $Y$ is abelian.
For $H\le Q_0$ set $p(H)=\beta(\alpha^{-1}H)$, and start at $1$,
iterating $p$ until the increasing chain stabilizes at $A$. This
is the least fixed point by monotonicity. Set $E=\alpha^{-1}A$.
Then $E\le\beta^{-1}A$ has index two there, $\beta(E)=A$ and
$[Y:Y\cap E]=2$. We have $A=1$ exactly if $X\le Y$.

**Reverse flag.** Starting at $A_0=A$, as long as $A_i\le Q_0$
put $A_{i+1}=\alpha(\beta^{-1}A_i)$. Since $X\le\beta^{-1}A$,
$$
    \alpha^{-1}A_{i+1}=\beta^{-1}A_i,\qquad
    [A_{i+1}:A_i]=2.
$$
Indeed the first step is increasing by $E\le\beta^{-1}A$ and
subsequent steps by monotonicity; the index is by orders. Stop at
the first $s$ with $A_s\not\le Q_0$. Necessarily $A_{s-1}=A_s\cap Q_0$.
No normality of $A$ in $Q$ is asserted.

Write $V_i=I^{A_i}$. The fixed groups on $C$ for $\alpha^{-1}H$
are $I^H W$, and those on $B$ for $\bar f^{-1}(\beta^{-1}H)$
are $I^H$ when $H\le Q_0$, by the centralizer rules of L7b §1.
Consequently
$$
 f(V_i)=V_{i+1}W,\quad [V_i:V_{i+1}]=2\quad(0\le i<s),
 \qquad V_{s-1}=V_s U .
$$
In particular $d(A_i)$ for the $I$-action is constant along this
entire flag. Also $[V_s,N]=[V_{s-1},M]$ is $f$-stable, by the
same order squeeze as in §7e. If $V_s>R$, intrinsic recognition
of this subgroup on the lines would suffice for descent.

For $i<s$ the action of $A_{i+1}$ on $V_i$ factors through its
order-two quotient by $A_i$, and the fixed index is two. Thus
$\ell_i=[V_i,A_{i+1}]$ has order two and lies in $V_{i+1}$.
Commuting $f(V_i)=V_{i+1}W$ with $\alpha^{-1}A_{i+2}$ gives
$f(\ell_i)=\ell_{i+1}$ for $i+1<s$. The use of quotient actions
here is only on $C$ and $B$, respectively.

**A necessary initial pairing.** Put $F=f^{-1}(V_0 W)\le B$.
This is the fixed subgroup for $\bar f^{-1}(E)$, so $F\cap I=V_0$
by $\beta(E)=A$ and $[F:V_0]=2$. Take $b\in F-V_0$. Then
$$
 b\notin I,\qquad b^2\in I,\qquad
 [b,C_0]=f^{-1}(\ell_0),\qquad |[b,C]|=4. \tag{15}
$$
Indeed $YE=\beta^{-1}A=\alpha^{-1}A_1$. Commuting $V_0W=C^E$
with $Y$ therefore gives $\ell_0$ (write elements in order $EY$).
Pull back to get $[F,C_0]=[b,C_0]$ since $V_0$ centralizes $C_0$.
The map on $C$ is a homomorphism, so its image has order at most
four. The strict bound gives at least four, using $bC$ in $N/C$
if $b\in T$ and in its line otherwise. The image is elementary
since $b^2\in I$ and all commutators lie in $I$.

In fact we can prescribe any $w\in W-R$ and choose $b$ to be an
**involution**, with
$$
  f^k(b)\in V_{k-1}-V_k\quad(1\le k\le s),\qquad
  f^s(b)\in U-R,\qquad f^{s+1}(b)=w .
$$
Start at $f^{-1}(w)\in U-R\subset V_{s-1}-V_s$ and pull back
through $f(V_i)=V_{i+1}W$. At each step membership in the next
smaller term would put the previous vector in $V_{i+2}W\cap I
=V_{i+2}$, a contradiction. The last pullback lies in $F-V_0$.
All pullbacks preserve order. For $C_1=C_C(b)$ the pattern (15)
gives $C_1\le C_0$ and $[C_0:C_1]=2$, since $C_1\cap C_0$ and
$C_1$ have the same order. Furthermore
$$
      C_B(C_1)=I\langle b\rangle .
$$
Indeed $[C_1:I]=a>1$, so the strict bound in $M$ gives fixed
index at least $2a$ on $B$, and the displayed subgroup attains it.

This gives two exhaustive alternatives. If $f(w)C\notin E$,
then $b\notin T$ since $[b,w]\ne1$, so the initial line
$f^{-1}\ell_0$ lies in $\Pi$. Moreover $s\ge2$: $A_1$ is generated
by the even $A$ and the image of the involution $f(w)$. Otherwise
$b\in T-I$ since $[b,w]=1$, so **an interior vector** must have
the rank pattern $(1,2)$ on $(C_0,C)$. In particular if $s=1$
only this latter alternative is possible. Here also every
$c\in C_0$ with $[b,c]\ne1$ has $f(c)$ odd, since $f(c)C\in Y-E$
and $A_1\cap Q_0=A$. Hence $f(c^2)\notin D$. This last assertion
is only for $s=1$. These tests use no hypothesis that $I$ is
elementary or that $\alpha^{-1}A$ is characteristic.

## 8. Local GAP controls and residual map

The scripts in this directory use the prefix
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
* `_family.g`: six strict matrix actions, 100 ordered pairs of
  distinct maximal halves, 34 restrictions, 55 interior and 45
  extended members, 49 order-two exceptions, 107 exterior competitor
  checks (22 of at least the distinguished size, all 22 normal;
  the projected fixed indices and target lines were verified). Boundary controls:
  six diagonal halves, 12 generating pairs and six unique directions.
  A separate time-bounded small-group loop checked 4,398 saturation
  families, 12,648 restrictions, 50 absorptions and 116 positive
  growth tests in one run. Counts depend on machine load.
* `_shift.g`: 29,794 two-quotient flags (7,080 disjoint and
  13,964 partially overlapping kernels; 56 nonnormal forward
  endpoints, 16,300 proper reverse endpoints). The fixed-index-two
  screen found 6,177 jumps, including 4,365 with nonelementary
  domain; 50,384 of 185,272 products of involutive lifts with
  involutive fixed-space elements had nontrivial square. The latter
  is a caution against assuming such adjustments preserve order.

All rows retain the original leaf and L7b §14 hypotheses. **No Lean
change is warranted.**

| L7 residual cell | L9 disposition |
|---|---|
| `aOne_alpha_eps0_elem` | **Open.** §5a excludes $C^\xi\le IW$. In the other case either no exterior rank-one source and $J_I=0$, or an exterior source with character active on $K_*$ (§5); §§5b, 7e apply to both. |
| `aOne_alpha_eps1_elem` | **Closed**, §§2–4: repeated targets descend unless there is an exterior packet, which contradicts the active-character iteration. |
| `aLarge_n2_derived2` | **Closed**, §6: odd contained case by squares, even contained case by Frattini comparison, non-contained case by (8)–(9) and the line derived-action rule. |
| `aLarge_nMore_tight` | **Open.** §§7a, 7e, 7f apply; the initial pairing (15) must be exterior with $s\ge2$ or interior. If $X\le Y$ also use §7c. |
| `aLarge_nMore_slack` | **Open.** §§7a, 7e, 7f apply; matched maxima require (13) and exterior competitors on all lines; distinct maxima require (12) and $X\cap Y=1$. |

For the original L7 labels, `aOne_alpha_eps0_Qnoncyclic` reduces
to the first row by L7b, `aOne_alpha_eps1_Qnoncyclic` closes by
L7b and the second row, `aOne_beta_Qnoncyclic` closes by L7b, and
`aLarge_Q_noncyclic` reduces by L7b and the third row to the last
two rows. The estimates above do not identify all flag subgroups
intrinsically, so they are not a uniform closure.
