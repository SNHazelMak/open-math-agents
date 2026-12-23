# L5 — `leaf_O4_equalMixed`: cyclic exclusion, paired exits and involutions

**Reduced, not closed.** In particular the entire cell with $L/X$
cyclic is impossible (all $e$ and $a$), and at $a=4$ the whole even
octet $J_2/X$ must be elementary abelian. I give additional exclusions
for the involution and kernel-transport cells. No assumption that a
kernel isomorphism fixes $D$ or $X$ is used.

## 1. Inputs, and two contrasting centralizers

Use the exact `Skeleton.lean` hypotheses `Branch 1 1`, $b=s=1$,
$H_M N=P$, `equalMixed`, including minimality. Write

$$
H=H_M,\quad J=H_N,\quad B=K_M,\quad C=K_N,\quad
F=H\cap D,\quad L=J\cap D,\quad X=H\cap J,\quad E=BC,\quad I=B\cap C.
$$

Here $K_Y$ denotes the CD bottom, not the even subgroup of $P$.
Use the reviewed L2 `leaf_O4_draft.md` setup and equal-weight
calculation (`CASETREE` §2.1). In brief:

* $P/D=C_2^2\times C_4$, with the two kernels projecting on the
  respective factors. All CD maxima of $D,M,N,G_v,P$ agree, say $m$.
  An optimum in a smaller group stays optimal in a larger one with
  unchanged centralizer. All $G_v$ have the same top $J$ and the same
  CD family as $N$: optimal pairs lie inside $J$, and conversely pairs
  of $N$ persist. The analogous families for $M,N$ agree on the
  interval $[E,X]$, precisely the CD family of $D$.
* The optimal pairs $(H,B),(J,C)$ have meet/join pairs $(X,E),(HJ,I)$.
  Thus $X=H_D$, $E=K_D=Z(X)$, $C_P(E)=X$, $C_P(X)=E$;
  $B=Z(H), C=Z(J)$ are both in $X$ (so $\kappa=1$).
  All these groups are normal in $P$. In particular
  $[H:X]=[J:X]=[B:I]=[C:I]=4a$,
  $H/F=C_2^2$, $J/L=C_4$, $[F:X]=[L:X]=a\ge4$ and
  $[D:FL]=e/a$ with $e=[M:H]=[N:J]$.
* $Z(M)=U$, $Z(N)=W$, $Z(P)=Z(G_v)=R=U\cap W$ are elementary;
  $[U:R]=[W:R]=2$. Choose $u\in U-R,w\in W-R,t\in J$ generating
  $J/L$ in the last case. Then $[u,t]=z\in R-\{1\}$ and
  $hF\mapsto[w,h]$ injects $H/F$ into $R$ (every nonzero line moves
  $w$ and $D$ fixes it). Thus $U\cap C=W\cap B=R$.
* The fixed-index rule: $M-H$ acts with fixed index at least four on
  $B$, and $P-J$ with fixed index at least four on $C$. Indeed in
  the first case adjoin the element to $H$ in $M$, and in the second
  to $J$ in a line $G_v$ containing it. A fixed index at most two
  gives an overweight pair or an optimum above the top.

For clarity here are Lemma J and the repaired Lemma H of
`L4b/leaf_O4_equalMixed_review.md`. Write $J_2=L\langle t^2\rangle$,
normal in $P$ by the characteristic subgroup of order two in $J/L$.
By `fixedRestriction`, $C_B(L)=IU$ and $C_C(F)=IW$.
The element $t^2$ fixes $IU$ since $J$ fixes $I$ and $[u,t^2]=z^2=1$.
Since both $L,F$ contain $X$, their centralizers lie in $E$, so

$$
C_P(L)=C_P(J_2)=CU,\qquad C_P(F)=BW .
$$

The first equality makes $J_2$ optimal, since its order is half that
of $J$ and $|CU|=2|C|$. Each line over $F$ in $H$ has centralizer
$B$ since the moving lift does not fix $w$. Moreover **every**
CD member $X<Y\le H$ has $YF=H$: if confined to a line, a member
must be inside $N$ by F16 (or simply by the line top $J$), and
then $Y\le F$. For $Y\le F$ the dual lies in $E\le D$, so $Y$
is optimal in $D$ and $Y\le X$, impossible. Similarly any member
$X<Y\le J$ is not in $L$.

**Full transport, at every $a,e$.** For every kernel isomorphism
$f:M\to N$, and even for its restriction $H\to J$ postcomposed
with a line isomorphism on $J$, one has

$$
f(F)L=J,\qquad f^{-1}(L)F=H,\qquad
H/(F\cap f^{-1}(L))\simeq C_2^2\times C_4.                 \tag{1}
$$

Indeed $x=f^{-1}(u)$ has conjugacy class size two in $H$
($C_J(u)=J_2$). Thus $x\in X$: outside $X$ in $H$ it would move
$C\le H$ with fixed index at least four. But $x$ cannot centralize
$F$, since every element of $BW-B$ has class size four in $H$
and $B$ is central. Hence $f(F)$ contains an odd element, proving
the product assertions and the simultaneous quotient. In particular
$x$ is an involution in $X$, moved by $F$, whose commutator with $F$
is the nontrivial central line $f^{-1}(\langle z\rangle)$ in $H$.
For an actual kernel map that line is in $U$. This argument does
not identify $X$ with $F\cap f^{-1}(L)$.

## 2. A paired transport test, with its involution information

I rederive the shortest-word argument of `L4b/leaf_O4_equalEven_draft.md`
§2 since it is important that no step assumes that the marks are
characteristic. Use forward maps $H\to J$ as in (1), and backward
maps their inverses. A forward word on $E$ may continue while its
images stay inside $X$; similarly for backward words.

If every forward word stays in $X$, let $S$ be the join of their
images including $E$. For each forward map $f$ one has $f(S)\le S$,
hence equality. Kernel isomorphisms and line isomorphisms therefore
preserve the same actual $S$ (cancel a fixed kernel map for the
second assertion). Pre- and postcomposing with inner automorphisms
also gives normality in $M,N$, hence $P$. Since $1<E\le S\le D$,
quotienting by $S$ preserves both isomorphism comparisons, the two
ambient quotient types and, by correspondence, precisely the three
overgroups. This contradicts minimality. This is descent by a stable
subgroup, not a claim that $E$ itself is intrinsic.

Take a shortest exiting word over both directions, and use the
inverse word on $E$ too. All shorter contiguous words in either
direction stay in $X$, so the two calculations are defined. Orient
the pair forward, writing $\psi$ for this composition, with
$A_-=\psi^{-1}(E)\le H$ and $A_+=\psi(E)\le J$. The composition
identifies the pairs $(A_-,E)$ and $(E,A_+)$ on their joins. At an
intermediate junction the two entries are proper prefix and inverse
suffix images, hence inside $X$; at the endpoints both are in $H$
or both in $J$, respectively. Both entries in each pair are
normal abelian in their join (use normality of $E$ at either end).
Thus the mutual commutators lie in the intersection and centralize
both entries.

Both $Y_M=XA_-$ and $Y_N=XA_+$ are CD members. For example replace
each step $f$ on the forward word by $V\mapsto E\vee f(V)$,
starting at $E$. Before the last step this is a join of suffix
images inside $X$, and inductively a member of the common interval.
At the last step join with $X$ to obtain $XA_+$. The same argument
applies to the backward word. Centralizer equality for these optima
gives

$$
[Y_N:X]=[A_+:C_{A_+}(E)]=[E:C_E(A_-)]=[Y_M:X]=:p .
$$

Thus both words exit, and $Y_M F=H$, so $p\ge4$. The commutator
maps for $Y_M/X$ on $E/C_E(Y_M)$ and $Y_N/X$ on $E/C_E(Y_N)$
are biadditive and transposes under $\psi$ (up to inversion).
In particular both acting groups are abelian. Every nontrivial
direction on the $M$ side moves $E$ with fixed index at least four,
since it moves $C$ with at least that index. Thus **no element of
$E$ has orbit of length two under $Y_N$**. Applying this to $u$
gives $Y_N\le J_2$. As $Y_N\not\le L$, $Y_NL=J_2$ and

$$
4\le p\le2a,\qquad [Y_N:Y_N\cap L]=2 .                    \tag{2}
$$

There is more than just a common index here. The element $y=\psi(w)$
is an **involution** in $Y_N-X$ with

$$
[B:C_B(y)]=4,\qquad [B,y]\ \simeq\ C_2^2 .                \tag{3}
$$

Indeed $E$ acts on $y$ as $A_-$ acts on $w$, and $A_-F=H$.
The commutators are an elementary plane, and $C$ centralizes $J$.
In particular $J$ cannot have all its involutions inside $X$.

Write $\mu=[B^2:I^2]=[C^2:I^2]$, where powers denote subgroups.
They agree by the kernel isomorphism. The abelian square map gives
$[B:I\Omega_1(B)]=\mu$. Since $I$ fixes $y$, the subgroup
$[\Omega_1(B),y]$ has order at least $4/\mu$. Under $\psi^{-1}$
this is the image under $[w,-]$ of a subgroup of commuting
involutions (including identity) in $H$. Thus:

* If $\mu=1$, all three lines have involutions in $H-F$. Also the
  common $B^2=C^2=I^2$ descends by the CD-bottom square rule, so
  $B,C,E$ are elementary. Then $A_+$ is elementary and contains
  involutions in $J_2-L$ by (2).
* If $\mu=2$, at least one line has involutions in $H-F$.
* If all involutions of $H$ lie in $F$, then $\mu\ge4$ and the $y$
  in (3) centralizes $\Omega_1(E)$: indeed
  $\psi^{-1}(\Omega_1(E))\le A_-\cap F$ and $w$ centralizes $F$.

These statements do not replace individual involution support by
its span: the subgroup used in the first bullet really is elementary.

## 3. A uniform cyclic exclusion

First a norm bound, also used in the L4b equal-even draft. Let $g$
act with order $2^d$ on a finite abelian 2-group $B$, $d\ge2$, and
write $V_i=(g^{2^i}-1)B$ additively. If $|V_{d-1}|\ge4$, then

$$
 |V_0|\ge 2^{2d-1}.                                      \tag{4}
$$

Indeed $g^{2^{d-1}}$ inverts $V_{d-1}$. This cannot be a cyclic
group of order at least four, since inversion would be a square
automorphism on it (reduce modulo four). Its involution space has
dimension at least two. The maps $1+g^{2^i}$ carry $V_i$ onto
$V_{i+1}\le V_i$. On that involution space they are the powers
$(1+g)^{2^i}$ of a nilpotent operator, with kernel dimension at least
one, and at least two for $i\ge1$. Multiplying gives (4).

Apply this with the faithful $J/X$ action on $B$ (kernel $C_J(B)=X$).
Every element of $J_2/X$ of order $2^d\ge4$ has its last involution
in $L/X$, so the fixed-index rule gives $|V_{d-1}|\ge4$. Since
$C_B(J_2)=IU$ we obtain

$$
 2^{2d-1}\le2a .                                         \tag{5}
$$

For an odd element of order $2^d\ge8$ modulo $X$ the last
involution is likewise in $L/X$, giving $2^{2d-1}\le4a$.
In particular a cyclic $L/X$ of order $a=2^d$ requires $d\le2$.

**The boundary $a=4$: $J_2/X$ is elementary.** It is abelian of
order eight: $L/X$ has order four and every 2-element of its
automorphism group has square one, so $t^2$ centralizes it.
Suppose $g\in J_2/X$ has order four (an element of order eight is
already excluded by (5)). Then (4) gives $|V_0|=8$,
$C_B(g)=IU=:B_0$, and $V_1$ is an elementary plane: its order
is at least four and at most four by the first norm kernel, and
it is noncyclic. Moreover $V_1\not\le B_0$, else $1+g$ kills
that plane on $V_0$, contrary to the kernel of order two. Thus $g$
induces an automorphism of order four on $B/B_0$ of order eight.

In a 2-subgroup of the automorphism group of an abelian group of
order eight, the centralizer of an order-four element is its cyclic
subgroup. Indeed the cyclic group of order eight admits no such
automorphism; the Sylow 2-subgroup of $\mathrm{GL}(3,2)$ is upper
unitriangular of order eight and dihedral. For $C_4\times C_2$
there are four choices for the long generator and two for the
independent involution; the shears adding the short generator to the
long one and twice the long to the short are involutions with product
of order four. Thus this group too is dihedral of order eight.

Consequently $J_2/X$ has a kernel line $\langle k\rangle$ on
$B/B_0$, complementary to $\langle g\rangle$. The map $k-1$
on $B$ is nonzero by faithfulness, has image inside $B_0$, and
kills $B_0+V_0$ by commutation with $g$. This sum has index two:
the difference for an order-four automorphism of a group of order
eight has image of size four, by the fixed point count and because
an image of order two would be fixed pointwise, forcing its square
automorphism to be the identity. Hence $[B:C_B(k)]=2$, and the
preimage of $\langle k\rangle$ over $X$ is optimal by weight.

Now use the paired exit, not a claim about arbitrary covers.
If $p=8$, then $Y_N=J_2$; biadditivity implies $g-1$ maps $B$
into $B_0$, already impossible. If $p=4$, $Y_M/X$ is the plane
$H/F$, and $Y_N/X$ is also elementary: the pairing with
$E/C_E(Y_N)\simeq Y_M/X$ has trivial left kernel. Every nonidentity
element of $E/C_E(Y_N)$ has orbit of size four on a representative
under $Y_N$, by the no-orbit-two result. Hence every nontrivial
direction of $Y_N/X$ has fixed index four on $E$, since it fixes
no representative outside $C_E(Y_N)$. But the unique elementary
plane in $C_4\times C_2$ contains $k$, a contradiction. This
finishes the boundary and proves

$$
 \boxed{L/X\ \text{noncyclic at every }a;\quad
         a=4\ \Longrightarrow\ J_2/X\simeq C_2^3.}
$$

In particular $M/H\simeq N/J$ is noncyclic, since it contains a
copy of $L/X$ via $L\hookrightarrow M\to M/H$.

## 4. The exterior-only involution cell and a second descent

For a group $A$ let $T(A)$ be generated by its involutions.
Write $\iota(S)$ for the count of involutions in a set $S$. For a
nonzero line $v$ choose any $m_v\in H$ above it, and put

$$
d_v=\iota(Dm_v),\qquad n_v=\iota(Dt^2m_v),\qquad d_0=\iota(Dt^2).
$$

There are no involutions in an odd coset, by the $C_4$ quotient.
Subtracting the common $D$ from the kernel counts, and $N$ from
the three line counts (Lemma C), gives

$$
\sum_v d_v=d_0,\qquad
d_v+n_v=c=(\iota(P)-\iota(N))/3\quad\text{for every }v.
$$

In fact $c>0$: otherwise there are no involutions off $N$, so the
first identity puts all of them in $D$, and the nontrivial common
rule $T$ descends. Here is the additional test when $d_0=0$.
In this case $n_v=c>0$ for every $v$, and

$$
T:=T(M)=T(N)=T(D)\le D.
$$

**Necessarily $T\not\le J$ and $T\not\le H$.** Every kernel
isomorphism preserves $T$ and takes $H$ to $J$, so the two
containments are equivalent. If $T\le J$, then $T=T(J)$, which
is intrinsic in all three overgroups by their common CD top.
Now quotient by $T$: normality follows from $T=T(D)$, the kernel
comparison uses $f(T)=T$, and the line comparison uses the
possibly different rule $T(H_{G_v})$. This contradicts minimality.

Also $[D:T]\ge8$. Indeed (1) for a kernel map, using $f(T)=T$,
gives a $C_4$ quotient of $F/(F\cap T)$ and a $C_2^2$ quotient
of $L/(L\cap T)$. These two groups embed in $D/T$. If $[D:T]=4$
they would both be the whole group with different types.
At $[D:T]=8$ both embedded groups have the same order by kernel
transport. If both have order four, they are distinct subgroups of
index two generating $D/T$, one cyclic and the other elementary.
If both have order eight, $D/T$ has both quotients, so it is
$C_4\times C_2$ (an order-eight nonabelian group has elementary
abelianization). Only the latter alternative forces $FT=LT=D$.
Finally $\mu\ge4$ and the $y$ of (3) lies in $L-X$ and centralizes
$\Omega_1(E)$ by §2. This account does not assume $T(G_v)=T$;
that would contradict $c>0$.

### Normal-copy obstruction (independent of CD theory)

**The exterior-only cell is impossible if every maximal subgroup of
$T$ is generated by its involutions.** In particular it is impossible
for abelian $T$, since an abelian group generated by involutions is
elementary abelian.

Indeed $T\ne1$ is normal in $P$ and $f(T)=T$, so it suffices that
the three $G_v/T$ be abstractly isomorphic. If one line has $T$ as its
unique normal subgroup of that isomorphism type, all three do, and
all line isomorphisms preserve $T$. Otherwise, in **each** line $G$
take a different normal copy $S\simeq T$. Because $S$ is generated by
involutions it cannot be contained in $N$: it would lie in $T(N)=T$.
Thus $Y=S\cap N$ is maximal in $S$. If $Y$ is generated by its
involutions, then $Y\le T$. Hence

$$
[N,S]\le N\cap S\le T,\qquad
G/T=(N/T)\times(ST/T)\simeq(N/T)\times C_2.
$$

Here $NS=G$ and $S\cap T=Y$, so the product really is direct.
This works on all three lines under the stated hypothesis, giving
the smaller witness even if the original line isomorphisms do **not**
preserve $T$. More precisely there must be at least one line in
which every alternative normal copy $S$ has $S\cap N\not\le T$,
and hence has a maximal subgroup not generated by its involutions.
There must also be at least one alternative in each line.

There is a sharper intrinsic filter. Consider the cosets of $T(Y)$ in $S-Y$
that contain an involution. The set is nonempty, and $N$ acts on
it by conjugation. If its size is odd, a coset containing some
involution $x$ is fixed by $N$, so
$[x,N]\le T(Y)\le T$. Again $G/T=(N/T)\times\langle xT\rangle$.
Thus some line must have **even** coset count for every alternative
copy; otherwise all three quotients split as above. Consequently,
as a necessary intrinsic test on $T$, there must exist a maximal
$Y_0<T$ with a positive even number of involution-bearing
$T(Y_0)$-cosets outside $Y_0$. In particular $T(Y_0)<Y_0$.

In this leaf we can insist that **$T(J)\le T(Y_0)$**, so
$[T:T(J)]\ge4$. Indeed restrict alternative copies in each line
to images of $T$ by isomorphisms from any of the three lines.
Every line has a distinct such image: otherwise all isomorphisms
to that line preserve $T$, giving descent. Every such image
contains $T(J)$ since $J$ is the common intrinsic top. In a line
whose quotient by $T$ is not a direct product as above (at least
one exists by minimality), choose any such alternative. Its $Y$
contains $T(J)$, and the isomorphism transporting it back to a
maximal subgroup $Y_0$ of $T$ preserves $T(J)$. This gives the
claim by involution generation of $T(J)$.

## 5. Exhaustive disposition

First discard failures of (1)–(5), the cyclic $L/X$ case, and
$a=4$ with $J_2/X$ nonelementary, all by §§1–3. In the remaining
rows require the actual paired members of §2, not merely a matching
index; at $a=4$ the only choices are $p=4,8$. The following ordered
split is disjoint and exhaustive:

| Cell | Extra tests | Status |
|---|---|---|
| Zero | $c=0$ | Closed by $T$ |
| Exterior only, excluded | $c>0,\ d_0=0$ and ($T\le J$ or $T\le H$ or $[D:T]<8$ or $\mu<4$ or the normal-copy conditions fail) | Closed by §§2,4 |
| Exterior only, residual | $c>0,\ d_0=0$, none of the preceding exclusions | Open; $T$ nonabelian with a maximal subgroup not generated by involutions; all three exterior involution cosets are the translated ones, and the additional restrictions of §4 hold |
| Kernel, top confined | $d_0>0,\ T(H)\le F$ | Open only for $\mu\ge4$ and $y$ centralizing $\Omega_1(E)$ |
| Kernel, top moving | $d_0>0,\ T(H)\not\le F$ | Open; $\mu=1$ requires elementary bottoms and all three lines represented already by involutions in $H$ |

All positive rows must satisfy the count identities; a $2+1$
split in $d_v+n_v$ is impossible. No correspondence between a
particular transported member and an existential index-two member
is assumed. These are necessary filters for a construction, not
examples or a proof that any open row occurs.

**Transfer.** The normal-copy obstruction, stable-subgroup argument
and two involution counts apply in every minimum Case-2 witness
with the corresponding premises; the $T\le J$ descent needs the common CD top.
The paired argument up to the orbit test applies also to equalEven,
as in the L4b draft. The odd transporter, (1), and the $J_2$ step
use $j=4$. The norm bound is independent of CD theory; its numerical
application uses $[B:IU]=2a$ and the fixed-index rule. No transfer
of the common interval or the paired argument to strict weight is
claimed.

## 6. Mechanical checks

`L5/leaf_O4_equalMixed_check.g` is a GAP 4.16.1 local screen, not
a census of the simultaneous hypotheses. No full witness was
tested. The two functions were checked separately (the normal-copy
test was added after the other tests).

* `EMNormalCopies`: orders 8–32 and $D_8\times D_8$. Of 273
  index-two markings with proper nontrivial $T$, 261 had all
  maximals of $T$ involution-generated. There were 637 alternative
  normal copies, 619 with $Y\le T$, 597 of these for the all-maximals
  criterion, 18 with $Y\not\le T$, and 605 odd-coset tests. The
  direct-product, generation and fixed-coset assertions passed.
* `EMCheck`: order 16–32 and a rank- and CPU-limited sample at 64
  (the guard skipped 128). The run saw 668 plane markings, 249
  equal exterior counts, 4 common involution-subgroup controls,
  296 fixed-centralizer controls with 4,032 moving class-size-two
  tests, 528 parity controls, 19 abelian even octets, 416 product
  transports and 33 simultaneous quotient controls.
* The order-eight automorphism check found 4 order-four actions in
  the chosen Sylows. The abelian bases through 16 gave 24 tight
  norm cases (16 nonelementary) and 24 kernel-line checks. The
  unitriangular group over the field of four elements gave 24
  rank-two directions in 2 ordered pairs, and one and two dihedral
  factors tested the inverse-word bookkeeping. No assertion failed.
  The earlier broader run also passed, but took over ten minutes
  wall time on the shared host; the saved script limits the sample.
