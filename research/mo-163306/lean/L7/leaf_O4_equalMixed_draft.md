# L7 — `leaf_O4_equalMixed`: maximum-subgroup graphs and square displacement

**Partial proof, not a proof of `False`.** The six labels at the end
of L6(b) do not all disappear. The new cuts below include:

* At elementary CD bottoms **only Equal-plane is possible**, and it
  needs involutions in $L-X$. In particular this closes Equal-line and
  Double at $\mu=1$ and *all* of $\mu=1,\ T(D)\le X$.
* In **every** row, for each exponent bound admitting $E$ (including
  unrestricted abelian subgroups), there must be a maximum abelian
  subgroup in $J_2$ whose trace is a **nonmaximum but inclusion-maximal**
  admissible abelian subgroup of $D$, inside $L$ but not $X$. Its
  centralizer on $E$ has an exact index. Pure maximum-order tests do
  not see this condition.
* For elementary subgroups, Equal-plane requires such a nonmaximum
  trace even if the bottoms are not elementary (without the location
  in $L$). It forces $m\ge4|K_0|$ and, like Double, requires an
  exterior $N$-involution centralizing $K_0$. There is a further
  order-four action test in §6.
* In the confined cell the sharper square parameter
  $\delta=[B^2:B^2\cap C^2]$ is at least four. An allowed transport
  must displace $X$ by index at least eight. When involutions of $X$
  are central in $X$, there is an actual **one-step** paired exit of
  index at least eight; at $a=4$ its parameters are forced (§7).
* **The entire FULL boundary $a=e=4$ with $X$ abelian is
  impossible**, with no exponent restriction (§8). For nonabelian
  $X$ there must be a strict displacement gap. At this boundary
  with $[X:E]=4$, a gap forces a specific central line transfer
  and only $(p,\rho)=(4,8),(8,16)$ can occur as gaps (§8.5).

## 1. Inputs, including the two review repairs

Take precisely the hypotheses of `Skeleton.lean` `leaf_O4_equalMixed`
(`Branch 1 1`, plane, $b=s=1$, `equalMixed`, minimum witness).
I use `CASETREE.md` F3, F13, F15–16, the reviewed equal-weight setup
of `L2/leaf_O4_draft.md`, and `L5/leaf_O4_equalMixed_draft.md` §§1–3
with its review. Here and below a reference to L6(a) or L6(b) means
`L6/leaf_O4_equalMixed_draft.md` or
`L6/leaf_O4_equalMixed_b_draft.md` respectively, with its corresponding
review. The relevant input implications are recalled here.

Use $[x,g]=x^{-1}x^g$ and write $P$ for the ambient group. We have
$D=M\cap N$, $P/D=V\times C_4$ with $M/D=V=C_2^2$ and $N/D=C_4$.
The lines are $G_v=N\langle m_v\rangle$, $m_vD=v\ne0$. For the
Chermak–Delgado (CD) tops of $M,N$ and their centres write

$$
 H=H_M,\quad J=H_N,\quad B=Z(H),\quad C=Z(J),\quad
 F=H\cap D,\quad L=J\cap D,\quad X=H\cap J,\quad
 E=BC,\quad I=B\cap C.
$$

All are normal in $P$. The maximal CD measure of each of
$D,M,N,P,G_v$ is the same number $b_*$; the weight of a subgroup
$A$ in $Y$ is $|A||C_Y(A)|$. Thus an optimum persists upwards with
unchanged centralizer. The top of every line is $J$; both $N$ and
each line have precisely the optimal family of $J$. Likewise the
family of $M$ equals that of $H$. Duality and the meet and join of
the pairs $(H,B),(J,C)$ give $(X,E),(HJ,I)$, including

$$
 C_P(X)=E=Z(X),\quad C_P(E)=X,\quad C_P(B)=H,\quad
 C_P(C)=J,\quad C_P(I)=HJ,\qquad H_D=X.
$$

In particular $B,C\le X$, and the optimal interval $[E,X]$ is
common. Also $M=DH,\ N=DJ$, $H/F=V,\ J/L=C_4$, and

$$
 [H:X]=[J:X]=[B:I]=[C:I]=4a,\quad
 [F:X]=[L:X]=a\ge4,\quad [D:FL]=e/a,\quad
 e=[M:H]=[N:J],\qquad |P|=16ae|X|.
$$

Here $U=Z(M), W=Z(N), R=Z(P)=Z(G_v)=U\cap W$ are elementary
and $[U:R]=[W:R]=2$. Indeed the equal-weight centre argument in L2
uses $Z(N)\le IW$ and $Z(N)\cap I=Z(P)$, and then descends by the
common squares of all five centres. Choose $u\in U-R$, $w\in W-R$,
$t\in J$ generating $J/L$, and set $J_2=L\langle t^2\rangle$.
Then $z=[u,t]\ne1$ is central of order two. The map
$v\mapsto z_v=[w,m_v]$ embeds $V$ as a plane $Z\le R$:
$D$ fixes $w$ and every line moves it. In particular $C_P(w)=N$.
The fixed-restriction hypothesis gives

$$
 C_B(L)=C_B(J_2)=IU,\quad C_C(F)=IW,\quad
 C_P(F)=BW,\quad C_P(J_2)=CU .
$$

Indeed $t^2$ fixes $IU$, and the last two centralizers are inside $E$.
Thus $J_2$ is optimal, whereas $L$ is not. No CD member $X<Y\le H$
can project to just a line or zero in $V$: it would be inside a line,
its dual would be in $E\le D$, and the line top $J$ would force
$Y\le X$. Hence $YF=H$. Similarly $X<Y\le J$ optimal implies
$Y\not\le L$, by the top of $D$.

An element of $M-H$ has fixed index at least four on $B$, and one
of $P-J$ has fixed index at least four on $C$: adjoin it to the
corresponding top in the kernel or a line; fixed index at most two
would give excessive weight or a larger top. More generally a
nontrivial subgroup of $M/H$ has fixed index on $B$ at least twice
its order by the same argument for its preimage. The analogous
statement holds for $N/J$ on $C$. A kernel isomorphism $f$ identifies
the two actions via $B\to C$ and $D/F\simeq M/H\to N/J\simeq D/L$.
It need **not** take $D$ to $D$.

The two supplementary cases of L6(a) are retained. The quotient
$P/HJ=D/FL$ acts faithfully on $I$, so $[I:R]\ge e/a$. Thus
FULL means $e=a\iff P=HJ\iff I=R$ and gives
$P/X=(H/X)\times(J/X)$, $M=HL,\ N=FJ$ and $F/X\simeq L/X$.
In PARTIAL, $e>a$ and every element of $D-FL$ acts nontrivially
on $I$. **Repair:** $P$ itself is optimal iff $[I:R]=e/a$;
this does not prove FULL. Also, for the refined equal-count test
use a property of the marked triple $(\langle J,g\rangle,J,g)$,
not just the action of $g$ on $J$. Isomorphisms of lines preserve
the top $J$, and subtraction of the actual common $N$ gives equal
exterior counts. The kernel comparison uses $H$ in place of $J$
on the $M$ side.

## 2. Transport and inherited cuts

An allowed forward map $\phi:H\to J$ is a kernel restriction,
optionally followed by the restriction of a line isomorphism;
backward maps are inverses. They preserve optimality and send
$B$ to $C$. For each such map $x=\phi^{-1}(u)$ has class size two
in $H$, hence lies in $X$ (otherwise its action on $C$ has fixed
index at least four). It does not centralize $F$: elements of
$BW-B$ have class size four in $H$ and $B$ is central there.
Thus $\phi(F)$ projects onto $J/L$, and the joint quotient of
$H$ by $F\cap\phi^{-1}(L)$ is $C_2^2\times C_4$.

Descent throughout means quotienting by a nontrivial normal subgroup
inside $D$ preserved by the kernel comparison and the line comparisons.
The two quotient types persist and correspondence gives exactly the
same three lines. In particular a subgroup inside $X$ fixed by **all**
allowed maps descends: kernel maps and inner automorphisms give
normality; cancel one kernel restriction to obtain line invariance.

For clarity, take a shortest exiting word on $E$ in either direction,
using successive forward maps, or successive backward maps. It exists:
otherwise the join of all forward images, including $E$, stays inside
$X$ and is fixed by every forward map, hence descends. Orient the
word forward as $\psi$ and put $A_-=\psi^{-1}(E)$, $A_+=\psi(E)$.
Proper prefixes and inverse suffixes lie inside $X$, so the two
calculations identify $(A_-,E)$ with $(E,A_+)$ on their joins. Both
entries in each pair are normal abelian there by the normality of $E$
at the two ends. Both $Y_M=XA_-$ and $Y_N=XA_+$ are optimal:
at each intermediate step join the image with $E$, giving the join
of the suffix images in the common interval; at the last step join
with $X$ instead. Use the reversed calculation on the other side.
Consequently

$$
 [Y_N:X]=[A_+:C_{A_+}(E)]=[E:C_E(A_-)]=[Y_M:X]=p .
$$

The middle equality is transport, the last one optimality. The
commutators are central in the respective joins, so the two
biadditive pairings modulo their kernels are transposes: $\psi$
interchanges the acting slot $A_-/(A_-\cap X)$ with the slot
$E/C_E(Y_N)$, and similarly for the other two slots. A length-two
orbit of $Y_N$ on $E$ would therefore give fixed index two on $C$
for an element of $H-X$. Applying this to $u$ gives

$$
 Y_M F=H,\qquad Y_N\le J_2,\qquad Y_N L=J_2,\qquad
 4\le p\le 2a,\qquad y=\psi(w)\in J-X,\quad |[B,y]|=4 .
$$

Indeed $[E,y]=[B,y]$ is the transported plane $[w,A_-]=Z$.
The same proof works for **any single** allowed map with
$\phi(E)\not\le X$. If $T(Y)$ denotes the subgroup generated by
involutions, then in the confined cell $T(H)\le F$ one has
$[y,\Omega_1(E)]=1$, by transporting back to involutions in $A_-$.
For $\mu=[B^2:I^2]=[C^2:I^2]$, the image of $\Omega_1(B)$ under
commutation with $y$ has size at least $4/\mu$, since $I$ fixes $y$
and $[B:I\Omega_1(B)]=\mu$. Thus $\mu=2$ gives an involution in
$H-F$, and $\mu=1$ gives them in all three directions. In the latter
case $B^2=C^2=I^2$ descends via the CD bottoms if nontrivial, so
$E$ is elementary.

Apply Lemma X (`L6/xcut_draft.md` §1 and review §2) to $L/X$ on
$B$ and $F/X$ on $C$: faithfulness follows from the double
centralizers, and the fixed indices of the full actions are exactly
$[B:IU]=[C:IW]=2a$. Also $H/X$ and $P/J$ act faithfully on $C$,
with fixed groups $I,R$, respectively. Thus

$$
 \exp(L/X)^2,\ \exp(F/X)^2\le4a,\qquad
 \exp(H/X)^2\le8a,\qquad
 \exp(P/J)^2\le8a[I:R].
$$

Retain L5 §3's reviewed boundary calculation: $L/X$ is noncyclic,
and $a=4$ implies $J_2/X=C_2^3$. The exponent bound leaves only
$a=4$ for a cyclic $L/X$. In that boundary calculation an
order-four automorphism on an abelian group of order eight has
difference image of order four: it has at least two fixed points by
orbit counting, and an image of order two would be fixed pointwise
and the square automorphism trivial. This supplies the review's
fixed-point sentence. No assertion on the equality of the two
embedded subgroups at $[D:T(D)]=8$ is used.

## 3. Why both kernels have escaping maximizers (L6(b), repaired)

Here is the common-module argument, including its order repair.
Suppose an elementary $Q\trianglelefteq P$ inside $D$ meets $W-R$,
is fixed by some kernel isomorphism $f$, and admits lifts
$h_v\in G_v-N$ with $[Q,h_v]\le Z$ on all lines. Minimize its order
and choose $w$ in $Q\cap(W-R)$, without changing $Z$. Write
$\Gamma_Y$ for the image of $Y$ acting on $Q$. Action on $w$
gives $[\Gamma_M:\Gamma_D]=4$. **Conjugation by $f|_Q$ gives
$|\Gamma_N|=|\Gamma_M|$, and $\Gamma_D$ is the same subgroup
in both**, so $[\Gamma_N:\Gamma_D]=4$ as well. Hence
$C_P(Q)\le D$ (fixing $w$ already puts an element in $N$), and
$\Gamma_P/\Gamma_D=P/D$ under the natural identification.

Let $\mathcal R$ be the actions in $\Gamma_P$ trivial modulo
$Q\cap R$, and $\mathcal A_Y$ the actions in $\Gamma_Y$ trivial
modulo $C_Q(Y)$ for $Y=M,N$. These are elementary since the
differences from identity land in pointwise fixed spaces and kill
those spaces. The two $\mathcal A_Y$ have equal sizes. The image
$S$ of $\mathcal R$ in $P/D$ lies in $V\times 2C_4$ and surjects
onto $V$ by the lifts. If $s=|S\cap 2C_4|$, then
$|S\cap V|\ge |S|/2=2s$. Taking preimages of the axes gives
$|\Gamma_M\cap\mathcal R|\ge2|\Gamma_N\cap\mathcal R|$.
Since these intersections lie in $\mathcal A_M,\mathcal A_N$,
respectively, $\mathcal A_N$ cannot be contained in $\mathcal R$.
Some $[q,n]$ therefore lies in $W-R$. Now $Q'=[Q,N]$ is normal in
$P$ and contains $Z$ by commuting that element with the lifts.
Consequently $[Q,P]=Q'$ and $[Q,M]=Q'$ by the equality of orders
under $f$. This gives $f(Q')=Q'$. But a nonzero fixed functional
on $Q$ for the 2-group $N$ exists by orbit counting on its dual,
so $Q'<Q$, contradicting minimality of $Q$.

Maximize abelian subgroup order, subject to the square subgroup
belonging to any isomorphism-closed, subgroup-closed class containing
the trivial group. If every maximizer of one kernel were in $D$,
its family would be the family of $D$. Equality of orders and
numbers of maximizers would give the very same family on the other
side. The elements of square one in the intersection form a nonzero
normal elementary $Q$ fixed by $f$ and containing $W$, since central
involutions can be adjoined in $D$. In each line an exterior abelian
$A$ misses $w$, and $(A\cap N)\langle w\rangle$ is admissible of
the same order whenever $A$ is admissible. Thus the line and kernel
maxima agree. If some line has no exterior maximizer, all three
families equal the common family by counting, so $Q$ descends.
Otherwise the replacements contain $Q$ and provide all $h_v$ for
the preceding contradiction. Hence **both kernels have an exterior
maximizer for every such test**.

For involutions let $d_v,n_v,d_0$ count those in $Dm_v,Dt^2m_v,Dt^2$
respectively. Odd cosets contribute none. Subtract $D$ from the kernel
counts and $N$ from the line counts:
$\sum_v d_v=d_0$, $d_v+n_v=c$ independent of $v$. The elementary
maximizer case just proved implies $d_0,c>0$; this closes EM-ext-res
entirely, including all the previous zero and normal-copy exclusions.

Use the actual subgroups
$V_Y=\Omega_1 Z(T(Y))$ and $K_0=V_D$. They consist of the elements
of square one centralizing all involutions of the indicated group.
We retain L6(b) §4:

$$
 U\le V_M\le K_0,\quad UW\le V_N\le K_0,\quad V_M\cap W=R,
 \qquad |K_0|\ge2|V_N|\ge2|UW|.
 \tag{1}
$$

Indeed $U$ is central elementary in $M$, and every $V_M$ element
commutes with $w$, hence lies in $D$. Exterior $M$-involutions
exclude $w$ from $V_M$. The involutions of $N$ are even and fix
$U$. An $x\in V_N-D$ would give $T(N)=T(D)\times\langle x\rangle$
by multiplying every exterior involution by $x$, contradicting
$|V_N|=|V_M|\le|K_0|$. This proves (1).

When $V_N=UW$, $V_{G_v}=U$ since the latter lies between $U$
and $V_N$ (commute with $w$) and omits $w$. For an actual kernel
map write $x=f^{-1}(u)$, $z_0=f^{-1}(z)$. Then
$V_M=U\langle x\rangle$, $[x,F]=[x,M]=\langle z_0\rangle$,
and $z_0\in R$ since $[V_M,M]$ is normal of order two.
Moreover $z_0\ne z$, or $[V_Y,Y]$ descends on all five groups.
The even subgroup of each line is intrinsic as $C_{G_v}(V_{G_v})$.
At $[K_0:UW]=2$, $K_0=UW\langle x\rangle\le X$,
$[K_0,D]=\langle z_0\rangle$, $[x,t^2]\in\langle z\rangle$
by the action on $V_M/U$, and some exterior involution of $N$
moves $x$ by $z,z_0$ or $zz_0$ since $x\notin V_N$.
**This is a constraint, not an exclusion of $V_N=UW$.**

## 4. New: a detached component is necessary

Fix an exponent bound $2^j$, $j\ge1$, or no bound, and call an
abelian subgroup satisfying it admissible. Write $m_Y$ for the
largest admissible order, $\mathcal A_Y$ for the family at that
order. This is a test of §3. Suppose

1. $m_M=m_N=m_D=m$, and
2. every member of $\mathcal A_M$ outside $D$ projects onto $V$.

On each maximum family form the graph with distinct vertices adjacent
when their intersection has index two in either. Write $b_D$ for
the number of components of the graph on $\mathcal A_D$ and $b_o$
for that on $\mathcal A_M-\mathcal A_D$. Here $b_o\ge1$ by §3.
There are **no** edges between these two parts: a plane-projecting
member has trace of order $m/4$. Thus the graph in $N$, isomorphic
to that in $M$, has $b_D+b_o$ components. At most $b_D$ of them
meet $\mathcal A_D$. Call the others detached. This is a lower
bound of $b_o$ detached components even if some old components
coalesce in $N$.

**Each detached component has an even vertex $A$.** An odd one
misses $u$, and replacing it by its even part times $\langle u\rangle$
gives an adjacent admissible maximum: the even part centralizes $u$.
The new vertex cannot lie in $D$. For any such even vertex,

$$
 T=A\cap D,\qquad |T|=m/2,\qquad
 T\ \text{is inclusion-maximal admissible in }D.             \tag{2}
$$

Indeed a proper admissible extension would have order $m$ and
provide an edge into $\mathcal A_D$. This proves (2) without a
purity assumption on the abelian subgroup lattice.

There is a second count which applies even without the graph.
For a size $r$ let $\ell_r$ count the inclusion-maximal admissible
subgroups of $D$ of that order which cease to be inclusion-maximal
in $N$. Write $o_r(Y)$ for the number of inclusion-maximal
admissible subgroups of $Y$ of size $r$ outside $D$. Then

$$
                         o_r(N)=o_r(M)+\ell_r.              \tag{3}
$$

Every inclusion-maximal subgroup counted in $D$ contains $w$,
so remains inclusion-maximal in $M$, since $C_M(w)=D$. A subgroup
inside $D$ but not inclusion-maximal there cannot become so in
either kernel. Subtracting counts under isomorphism proves (3).
In (2), $\ell_{m/2}>0$, so there must also be an exterior
inclusion-maximal subgroup in $N$ at the **smaller** order $m/2$.

### Consequences for the three elementary rows

Now take $j=1$, $m=m_D$. Each maximum in $N$ has image of order
at most two in $C_4$. An exterior elementary subgroup of $M$
misses $w$, so adjoining $w$ to its trace gives trace order at
most $m/2$ before adjoining. Together with §3 these are precisely
the Equal-line, Equal-plane and Double alternatives of L6(b).
The following tests are necessary:

* **Equal-line.** For some $h\in M-D$ in a maximum with line
  projection $v$, $[K_0,h]=\langle z_v\rangle$. Indeed the trace
  times $\langle w\rangle$ is a $D$-maximum, hence contains $K_0$,
  and $h$ fixes the trace. In particular $C\le K_0$ is impossible
  by the fixed-index rule.
* **Equal-plane.** Equations (2)–(3) apply. Each detached trace
  contains $K_0$ by maximality. In fact $|T|>|K_0|$ since $K_0$
  belongs to every $D$-maximum, hence $m\ge4|K_0|$. Every
  $n\in A-D$ centralizes $K_0$. For comparison, any exterior
  $N$-maximum with $n$ moving $K_0$ has trace $T'$ with
  $[K_0:T'\cap K_0]=2$ since $T'K_0$ is elementary in $D$.
  Then $T'K_0$ is a $D$-maximum and $[K_0:C_{K_0}(n)]=2$.
* **Double.** Every $N$-maximum has trace a $D$-maximum, hence
  every such exterior involution $n$ centralizes $K_0$. Here
  $\ell_m>0$ in (3). Every $M$-maximum projects onto $V$ and has
  trace of order $m/2$, which becomes a $D$-maximum by adjoining
  $w$. Thus the Equal-line commutator test holds simultaneously
  for commuting lifts of all directions, and again $C\le K_0$
  is impossible.

In particular if $C_P(K_0)$ has no involution in $N-D$, only
Equal-line can survive. If in addition no exterior $M$-involution
acts on $K_0$ with fixed index two, all three rows are closed.

## 5. New: simultaneous CD replacement at every large enough exponent

Return to any exponent bound of §4 **admitting $E$**. For every
admissible $A\le P$ set $A_0=A\cap X$. The replacement
$A^\#=A_0E$ is admissible in $X$. Since $X$ is normal and optimal,

$$
 \frac{|A^\#|}{|A_0|}
 =[E:E\cap A]\ \ge\ [E:C_E(A)]
 \ \ge\ [AX:X]=[A:A_0].                                    \tag{4}
$$

The middle inequality is just the weight bound on $AX$, whose
centralizer is $C_E(A)$. Thus **all maxima coincide in order**
in $X,D,H,J,M,N,G_v,P$. For *every* maximizer $A$ equality holds
throughout (4), so $AX$ is optimal and $E\cap A=C_E(A)$.
In particular the $D$-maximizers are exactly those in $X$ and
contain $E$. The $M$-maximizers are in $H$ and those outside $D$
project onto $V$. The line maximizers are all in $J$; no line has
an exterior maximizer. This follows by taking the weight of $AX$
in the relevant subgroup, as its centralizer is inside $E$.

Now (2) applies. Its even $A$ lies in $J_2$ and its trace $T$
lies in $L$. Write $q=[AX:X]$. Then

$$
 \begin{gathered}
 T\not\le X,\qquad 4\le q\le2a,\qquad
 [TX:X]=q/2,\qquad
 C_E(T)=C_E(A)=E\cap A,\qquad [E:C_E(T)]=q.                \tag{5}
 \end{gathered}
$$

Indeed $C_E(T)\le T$ by (2), because adjoining such an element
preserves the exponent bound. The reverse comparison follows
from (4) and $E\le D$. If $T\le X$, then $E\le T$ and
$A\le C_P(E)=X$, impossible. The indices follow since
$[A:T]=2$ and $X\le D$. Thus $TX$ has exactly half weight
and is not an optimum, while $AX$ is one. For the unrestricted
bound one has in addition $C_D(T)=T$ and $C_N(T)=A$:
$C_N(T)/T$ embeds in $N/D$, so is cyclic, and $T$ is central
in $C_N(T)$. This makes the centralizer abelian, so it cannot
properly contain the maximum $A$.

In particular, at $\mu=1$ apply (4)–(5) with $j=1$.
This leaves **only Equal-plane, with $T(L)\not\le X$**, proving
the stated closures. The detached trace cannot be replaced by
an arbitrary subgroup of $L$ of the same order.

## 6. New: inversion on a lifted character

In either elementary Equal-plane or Double fix the exterior
involution $n$ of §4 centralizing $K_0$. For an actual kernel
isomorphism $f$, let

$$
 \beta:M\overset f\longrightarrow N\longrightarrow N/D=C_4,
 \qquad \lambda=\beta\bmod 2,\qquad x=f^{-1}(u).
$$

Then $[x,m]=f^{-1}(z)^{\lambda(m)}$ and $x\in V_M\le K_0$.
If $x\notin V_N$, some exterior involution $n'$ of $N$ moves
$x$ (all involutions of $D$ fix it). Put $d=nn'\in D$. We have
$d^n=d^{-1}$ and $\beta(d)$ odd. Since $n$ is $t^2$ times an
element of $D$, inner conjugation disappears under $\beta$, giving

$$
               \beta(d^{t^2})=-\beta(d)\ne\beta(d).          \tag{6}
$$

Thus $t$ acts with order **four** on the $C_4$-characters of
$D$, already on the orbit of $\beta|_D$, since $t^4\in D$.
Consequently if this action has order at most two then
$f^{-1}(UW)\le V_M\cap V_N$ for **every** actual kernel
isomorphism. This rules out $V_M\cap V_N=U$ in that situation.

In particular for $V_N=UW$ we necessarily have $x\notin V_N$
and $\lambda$ is $t$-invariant: $x^t\in xU$ and
$f^{-1}(z)=z_0\in R$ by §3. On the additive character group,
write $\Delta\beta(m)=\beta([m,t])$. Then $\Delta\beta$ takes
only even values, so (6) gives

$$
 \beta([d,t,t])=(\Delta^2\beta)(d)=2\pmod4,\qquad
 [d,t]\in L-\Phi(D).                                      \tag{7}
$$

For the last assertion, $(\Delta\beta)/2$ is a binary character
nonzero on $[d,t]$; normality puts this commutator in $L$.
Thus these two rows at $V_N=UW$ die, for example, if
$[D,t]\le\Phi(D)$, or if $[D,t,t]\le M'M^4$. No liftability of
an arbitrary parity character is postulated: the lift is $\beta$.

## 7. New: displacement and common square roots

Put $Q=\Omega_1(E)$, $B_1=\Omega_1(B)$, $C_1=\Omega_1(C)$ and

$$
 \delta=[B^2:B^2\cap C^2]=[C^2:B^2\cap C^2]\le\mu .
$$

The equality uses $B\simeq C$. The square map of $E$ gives

$$
 [E:CQ]=[E:BQ]=\delta,\qquad
 [Q:B_1]=[Q:C_1]=4a/\delta .                               \tag{8}
$$

One must **not** assume $Q=B_1 C_1$: roots on opposite sides
can cancel. In EM-ker-conf the paired involution $y$ centralizes
$CQ$ and has fixed index four on $E$, so $\delta\ge4$.

**An eightfold displacement somewhere in EM-ker-conf.** For an
allowed $\phi$ let $\rho=[X\phi(X):X]=[X\phi^{-1}(X):X]$.
The equality follows by transporting the intersections. For the
same reason the numbers of involutions outside $X$ in $\phi(X)$
and $\phi^{-1}(X)$ agree: the two traces are isomorphic under
$\phi$, and the two groups have equal profiles. For some $\phi$
the numbers are positive, or $T(X)$ would be preserved by all
maps and descend. Now $X\phi^{-1}(X)$ is optimal and projects
onto $V$, yet has an involution outside $X$ in $F$ by confinement.
Thus $\rho\ge8$. This works also if $\phi(E)\le X$.

**The central-involutions alternative.** Suppose $T(X)\le E$,
equivalently $T(X)=Q$. For every allowed $\phi$, the element
$x=\phi^{-1}(u)$ is now in $Q$ by §2 and is moved by $F$,
whereas $B_1$ and $w$ are fixed by $F$. Thus $w,x$ are independent
modulo $B_1$ and (8) gives $\delta\le a$ in **both** kernel cells.
If $\delta>a$ an involution of $X$ outside its centre is mandatory.

Some $\phi$ fails to preserve $Q$, or $Q$ descends. For any such
map the two projected elementary subgroups $\phi(Q),\phi^{-1}(Q)$
have the same nontrivial displacement

$$
 d=[\phi(Q):\phi(Q)\cap X]=[\phi^{-1}(Q):\phi^{-1}(Q)\cap X]
 \le 2a/\delta.
$$

Indeed intersections with $X$ here equal intersections with $Q$,
and $\phi(Q)\cap Q$ contains $C_1\langle u\rangle$ since $x\in Q$.
This is a one-step paired exit. In EM-ker-conf,
$\phi^{-1}(Q)\le F$, hence $p=[X\phi^{-1}(E):X]\ge4d\ge8$.
In particular no confined row with only index-four one-step exits
and $T(X)\le E$ remains.

At **$a=4$ in this confined alternative** we have
$\delta=4,\ d=2,\ p=8,\ Y_N=J_2$. Also
$Y_M=C_H(x)$: $X$ fixes $x\in E$ and $\phi^{-1}(E)$ commutes
with $x$, and the index in $H$ is two on both sides. The quotient
$Y_M/X$ is elementary by transposition against the elementary
$J_2/X$ with trivial radicals. The involutions of $H$ lie in
$F\cap Y_M$ since $x$ centralizes them (its image $u$ centralizes
all involutions of $J$). They project onto its line modulo $X$
by $d=2$. Moreover $Q=B_1\langle w,x\rangle$. Take an involution
$k\in\phi^{-1}(Q)-X$; it fixes $B_1,x$ and fixes $w$ by confinement.
Thus $k$ fixes $Q$. For $v=\phi(k)\in Q$ the action of $J_2$ on
$v$ has orbit size exactly four: its commutator image is the
transport of $[E,k]$ of order at least four, and the nontrivial
direction $yX=\phi(w)X$ fixes $v$ in the acting octet. Consequently
$C_{J_2}(v)/X=\langle yX\rangle$.

In the FULL subcase at $a=4$, $H/X$ must be elementary whenever
there is a paired exit of index eight, or of index four. In the
former case take a complement to $(Y_M\cap F)/X$ inside the
elementary $Y_M/X$; in the latter use $Y_M/X$ itself, which maps
isomorphically onto $V$. This splits $H/X$ over $F/X\simeq L/X$
as a plane acting on a plane. A nontrivial such action has image
of order two in $\mathrm{GL}(2,2)$, giving one abelian and two
nonabelian line preimages. But these are $G_v/J$ in FULL and
must be isomorphic. This proves the assertion.

## 8. New boundary exclusion: $a=e=4$, $X$ abelian

Here $X=E=BC$, $I=R$, $U=I\langle u\rangle$, $W=I\langle w\rangle$.
By §7, $H/X$ is elementary. Fix an **actual** kernel isomorphism
$f:M\to N$. It cannot take $X$ to $X$, as $J/X$ has a cyclic
quotient of order four. Thus we have a paired exit of length one:

$$
 A_-=f^{-1}(X),\quad A_+=f(X),\quad Y_M=XA_-,\quad Y_N=XA_+,
 \qquad p\in\{4,8\}.
$$

Put $C_0=C_C(Y_M)$, $B_0=C_B(Y_N)$. Then

$$
 X\cap A_-=B C_0,\qquad X\cap A_+=C B_0.
 \tag{9}
$$

Indeed the inclusions into the right sides hold by abelianness,
and both sides in each have index $p$ in $X$ by optimality.
For each $r\in F$ with $t=f(r)$ odd put $s=t^2$; such $r$ exists
by §2. Since $H/X$ is elementary, $J/A_+$ is elementary too,
so $s\in A_+-X$ and $[B,t]\le B_0$. Use additive notation on
abelian modules and write $D_g(b)=b^g-b$.

### 8.1. The octet $p=8$ is impossible, regardless of the exponent of $X$

Now $Y_N=J_2$, $B_0=U$. The norm gives
$D_s B=(1+t)D_t B\le\langle z\rangle$, since $U$ is elementary
and $t$ moves $u$ by $z$. This is nonzero by faithfulness.
The preimages $q=r^2=f^{-1}(s)$ and $x=f^{-1}(u)$ belong to
$X$. Write $q=b_q c_q$, $x=b_x c_x$ in $BC$. On $Y_M=XA_-$,
$q$ has commutator image $\langle z_0\rangle$ by transport of
$[s,X]$, where $z_0=f^{-1}(z)$; $x$ is fixed. Also $r$ fixes
$q$ and moves $x$ by $z_0$. Here $H=\langle Y_M,r\rangle$:
the index is two and $r$ moves $x$. Hence both $c_q,c_x$ have
commutator images in $\langle z_0\rangle$ under $H$ (the $B$
components are central); their squares lie in $I$. They generate
a plane modulo $W$ in $C/W$: $c_x$ is moved by $r$ and fixed
by $Y_M$, whereas $c_q$ has orbit size two under $Y_M$ and
$w$ has orbit size four there.

Transport this plane back from $C/W$ to $B/U$ by $f$. Every
representative has orbit at most two under $L$, by the kernel
module comparison $L/X\simeq M/H\to N/J\simeq F/X$. The
fixed subgroup of $s$ has index two in $B$ and contains $U$,
so some nonzero direction of the plane is fixed on representatives
by $s$. It has orbit at most two under $\langle L,s\rangle=J_2$,
yet is not fixed since $C_B(J_2)=U$. This contradicts §2.
In particular the confined alternative of §7 is impossible here.

### 8.2. Setup for $p=4$

From now on $p=4$. All vector dimensions below are binary, but
the original abelian groups need not be elementary. Both $C_0/I$
and $B_0/I$ have order four. Write $A=Y_M/X$. Each nonzero acting direction
on either side has rank two on the corresponding bottom: on the
$H$ side by the strict fixed-index bound and on the $J$ side
because every nonfixed column has orbit four under the plane,
so no nonzero row fixes a nonfixed column. Equivalently the
bilinear pairing

$$
 \Theta:A\times C/C_0\longrightarrow C,\qquad
                (h,c)\mapsto D_h c
$$

has no zero on two nonzero inputs, and the pairing on
$(Y_N/X)\times(B/B_0)$ is its transpose under $f$.
In particular $C/C_0$ and $B/B_0$ are elementary planes by the
slot identifications; $Y_M/X\simeq V$ and $Y_N/X\le J_2/X$.
These maps factor through the displayed quotients because $X$
centralizes $E$. Their outputs are fixed by the acting plane
by the normal abelian pairs in §2.

We first extract the structure on $B$. Choose
$\ell X$ the nonzero direction of $(Y_N\cap L)/X$ and
$g\in L-\langle X,\ell\rangle$. Then $sX,\ell X$ span
$Y_N/X$, and $sX,\ell X,gX$ span $J_2/X$. Put
$T=D_t,\ S=D_s=(2+T)T,\ K'=D_\ell,\ G=D_g$ on $B$.
Since $I$ is elementary and fixed, $2+T$ kills $I$. The inclusion
$TB\le B_0$ and rank two of $S$ show that
$2+T:B_0/I\to B$ is injective and $TB+I=B_0$.
In particular $B_0/I$ is elementary, and $T B_0\le I$ since
$(2+T)T$ kills $B_0$.
Choose $e_0\in B_0-U$ and $i,j\in B$ with

$$
 Ti=u,\quad Tj=e_0\pmod I,\qquad
 Si=z,\quad Sj=(2+T)e_0=:z' .
$$

Both first equalities are modulo $I$. The two outputs $z,z'$
are independent in $I$. We claim $2B\le U$ and $T$ on $B_0$
has kernel $I$. Write $2j=\alpha e_0+\beta u\bmod I$, possible
since $2B\le B_0$. Then $2e_0=T(2j)=\alpha(z'-2e_0)+\beta z$.
Since $2e_0\in I$ has square one, $\alpha=1$ is impossible.
Thus $2j\in U$, $Te_0=z'-\beta z$ is independent of $Tu=z$,
and $T(2i)=0$ forces $2i\in I$. Together with $2B_0\le I$
this proves both claims. In particular $2C=f(2B)\le W$,
and $2C\le C_0$ gives $2C\le I$.

The element $t$ normalizes
$Y_N$ and $L$, so fixes $\ell X$; thus $K'$ commutes with $T$,
and $K'B\le I$ since $K'B\le B_0$ and $K'TB=0$.
The map $G$ commutes with $S$ by the elementary octet, so
$GB\le\ker S=B_0$, since $G$ kills $I$. Its restriction to
$B_0$ has kernel exactly $U$: $\ell$ fixes $B_0$ and
$C_B(L)=U$. As $G^2=-2G=0$ (use $g^2\in X$ and $2B\le U$)
we obtain $GB\le U$.

The commutator of $t,g$ modulo $X$ is either trivial or
$\ell X$, because it lies in $L/X$, where conjugation by $t$
fixes $\ell X$ and acts trivially modulo it. In the latter case
$TG-GT=K'$: the extra factor contributes just $K'$ because
the actions fix $K'B\le I$.
Evaluating at $i$ gives $K'i\in\langle z\rangle$, impossible
since $K'i,Si=z$ are independent. Thus $TG=GT$, $J/X$ is
abelian, and

$$
 G e_0=z,\qquad Gi\in I,\qquad Gj\in U-I,\qquad
 K'i\notin\langle z\rangle .                               \tag{10}
$$

Indeed $GTj=G e_0\ne0$ and $TGj\in\langle z\rangle$, while
$TGi=GTi=0$. In particular $[B,L]\le U$, so $[C,F]\le W$
by the kernel comparison. The rows of $H/X$ commute on $C$.

**In fact $[C,H]\le I$.** The rows of $F/X$ send $C_0$ into
$W\cap C_0=I$ under subtraction (they preserve $C_0$), and kill
$W$. Their components into $W/I$ therefore factor through
$C/(C_0W)$ of order two. If one is nonzero, choose a row $r'$
and a column $c$ giving that component and a nonzero row $k'$
with zero component. For $h\in A$, $D_h c\in C_0$ and
$D_{r'}D_h c=D_h D_{r'}c=z_h$ where $h\mapsto z_h$ is
the isomorphism $A\to Z$ from $w$. Hence these $D_h c$ span
$C_0$ modulo $I$. But $D_{k'}D_h c=D_h D_{k'}c=0$, forcing
$k'$ to fix $C_0W$ and have rank at most one. This is impossible.
So $[C,F]\le I$, and $[C,Y_M]\le C_0\cap C_C(F)=I$
by commutation and $C_C(F)=W$. This proves the assertion.

### 8.3. The two rows of $F$ on $C_0/I$

Exactly one nonzero direction $kX\in F/X$ has $f(k)$ even.
Here $f(X)\le J_2$ since $Y_N\le J_2$. For $b\in F$ write
$R_b:C_0/I\to I$ for the restriction of $D_b$, and $\epsilon_b$
for the parity of $f(b)$. For a lift $h\in A_-$ of a direction
of $A$, set

$$
 Q_b(h)=[h,b](h^2)^{\epsilon_b}\bmod B\quad\text{in }
           (B C_0)/B=C_0/I .
$$

Indeed $[h,b],h^2\in X\cap A_-$ by normality and the elementary
quotient $H/X$. The formula is independent of the lift by (9),
$[C_0,F]\le I$ and $2C\le I$. It is linear in $h$ since $A_-$
is abelian; both $R_b,Q_b$ add under multiplying the $b$'s by
$[h,bd]=[h,d][h,b]^d$ and $[C_0,F]\le I$.
The correction $h^2$ matters for nonelementary bottoms.

$$
        R_b Q_b(h)=[h,b^2]=\Theta(h,b^2\bmod B C_0).       \tag{11}
$$

In the last argument identify $X/(BC_0)$ with $C/C_0$.
For the first equality, $[h,b^2]=[h,b]^2[[h,b],b]$ and
$[h,b]^2=[h^2,b]$ since $h,[h,b]\in A_-$. If $\epsilon_b=0$,
the latter commutator vanishes: $f(h^2)\in 2X\le U$ and $f(b)$
is even. This proves (11); the sign of $\Theta$ does not matter
since its outputs are involutions.
For $b=r,rk$ the right side has rank two: under $f$,
the square of every odd element has coset $sX$ since $J/X$ is
abelian and $J_2/X$ elementary, and the chosen lift maps onto
$X/(C B_0)$. For $b=k$ the right side vanishes. Thus
$R_r,R_{rk}$ are injective and $Q_r,Q_{rk}$ invertible.

The rank of $R_k$ is one. Here are the CD length details.
The two intervals $[X,H]$ and $[X,J]$ have equal lengths:
in the kernel lattices subtract the common interval $[E,X]$
from the full lengths and use duality on $[B,E]$ and $[C,E]$.
Both $[X,Y_M]$ and $[X,Y_N]$ are covers, since a single row has
fixed index four. The chain $X<Y_N<J_2<J$ is saturated; hence
$[Y_M,H]$ has length two. An intermediate member over $Y_M$
adds one direction of $F/X$ (the complementary plane), losing
exactly a factor two of the centralizer $B C_0$. Only $kX$ can
do this. This also proves that $R_k$ is nonzero.

Write $p_0$ for the unique nonzero point of $\ker R_k$.
By (11), $\operatorname{im}Q_k\le\ker R_k$.
If $Q_k\ne0$ then $Q_k Q_r^{-1}$ kills $p_0$, since fixing
it would make $Q_{rk}$ singular. Thus
$R_k Q_r+R_r Q_k$ has rank at most one (it kills
$Q_r^{-1}p_0$). By (11) it is also a column of $\Theta$,
so is zero. Since $R_k Q_r\ne0$, we conclude

$$
 P_0:=R_r(C_0/I)=[C_0,F],\qquad
 \operatorname{im}R_k=\langle R_r(p_0)\rangle\le P_0,\qquad
 |P_0|=4.                                                 \tag{12}
$$

### 8.4. Returning through the kernel map and distinguishing lines

Under $B/U\to C/W$ take the inverse image $T_0$ of $C_0W/W$,
a plane. The total image of its two $L/X$ rows is the plane
$f^{-1}(P_0)$ by (12). It must contain $e_0+U$ in its **domain**
$T_0$: otherwise $K'T_0$ spans the whole plane $K'B\le I$,
while $GT_0$ also has a value outside $I$ by (10). Here evaluating
on a quotient means evaluating on representatives, since $U$
is fixed. Consequently $\ell$ corresponds to the rank-one row
$kX$ on $C_0/I$, and $g$ corresponds to one of the two rank-two
rows. Choose $v+U$ completing $e_0+U$ in $T_0$. The output line
of the first row equals the image by the second row of the
first row's kernel by (12), also with $r$ replaced by $rk$.
Hence $K'v=G e_0=z$. By (10), $v$ has nonzero $j$-component,
so $Gv\notin I$ and $f^{-1}(P_0)=\langle z,Gv\rangle$.
In particular $K'i\notin f^{-1}(P_0)$. Therefore for $c=f(i)$,

$$
                  c\notin C_0W,\qquad D_k c\notin P_0 .   \tag{13}
$$

The zero difference of the two columns in (11) gives
$r^2\equiv(rk)^2\bmod B C_0$ (the column radical is zero).
Since $rk$ fixes its own square and $r$ fixes $r^2$, this implies
$[r^2,k]\in[C_0,F]=P_0$. Decompose $r^2$ in $BC$.
By (13) its $C$-component is in $C_0W$; it is outside $C_0$
by (11). Thus (11) identifies $P_0$ with **$Z$**, the output
plane of the $w$ column. The total output span of $\Theta$
has dimension at most three: by transposition its image under
$f$ is spanned by $SB$ and $K'B$, two planes meeting in $z$.
Hence some nonzero $h\in A$ has $D_h c\in Z$, because the
$c$ column has rank two.

For each line, look at the nonzero columns in $C/I$ of rank one
under the action of $G_v/J$, and the number of **distinct output
lines** on them. These are intrinsic counts: $C$ is the common
CD bottom, $I=R$ the centre of each line, and all differences
have image in $I$. The rows are $r,k,h$ for the corresponding
nonzero $h\in A$. On $C_0W/I$ the rank-one columns are exactly

* $p_0$ and $w+I$;
* also $p_0+w$ if and only if $z_h=R_r(p_0)$.

Indeed on any other nonzero $C_0/I$ vector the two $F$ images
are independent by (12) and injectivity of $R_r$. There is
exactly one $h$ with the displayed equality. On the line with
$D_h c\in Z$ there are **no** further rank-one columns: adding
any element of $C_0W$ to $c$ gives a nonzero $h$ output in $Z$
by the plane pairing, and a $k$ output outside $Z$ by (13).
Thus uniformity of the numbers would require exactly three on
every line and this last line to be the exceptional one. But
its three columns then all have the same output line, and on
both other lines the first two columns already give different
output lines. This contradicts the line isomorphisms and completes
the exclusion.

### 8.5. The nonabelian overlap, and the next FULL boundary

Return first to **arbitrary** $a,e$ and nonabelian $X$. For an
allowed map $\phi$ use the one-step $p$, putting $p=1$ if
$\phi(E)\le X$; the reverse displacement of $E$ then also equals
one, by centralizing $E$. Set $K=X\cap\phi(X)$ and retain $\rho$
as in §7. Then

$$
 [K:Z(K)](\rho/p)^2=[X:E],\qquad
 \rho=p\ \Longrightarrow\ \phi(X')=X'.                    \tag{14}
$$

Indeed $C_J(K)=E\phi(E)$ and $C_J(X\phi(X))=E\cap\phi(E)$
by CD duality, the latter centralizer of order $|E|/\rho$.
Both $E\cap K$ and $\phi(E)\cap K$ have size $|E|/p$ by
the two equal displacements. Their product is $Z(K)$: a product
of elements of $E,\phi(E)$ in $K$ has both factors in $K$,
by membership in $X$ and $\phi(X)$ separately. This proves the
formula. When $\rho=p$, $X=EK$ and $\phi(X)=\phi(E)K$, so
both derived subgroups equal $K'$. Thus **some** allowed map
has $\rho>p$ and moves $X'$, else $X'$ descends.

Now suppose $a=e=4$ and $[X:E]=4$. Then $X/E$ is a plane and
$X'=\langle d\rangle$ has order two, generated by the commutator
of two lifts (squares are central). In particular $d\in Z(P)=I$.
For each allowed map $H/X$ and $J/\phi(X)$ are elementary by
§7. The notation $A_\pm,Y_M,Y_N,C_0,B_0$ from §8 is used with
this $\phi$ and $E$ in place of the **transported** $X$:
in particular $A_-=\phi^{-1}(E)$ and $Y_N=X\phi(E)$.
Also write $Y_M^*=X\phi^{-1}(X)$, $Y_N^*=X\phi(X)$.
Every gap has $\rho/p=2$ by (14); $p=1$ is impossible as
$Y_M^*>X$ must project onto $V$.

In a gap with $\phi(X)$ odd, $u\in\phi(X)$ by §2 and its
commutator with an odd element gives $\phi(d)=z$.
This covers $(p,\rho)=(8,16)$ since then $X\phi(X)=J$.

In an even gap necessarily $(p,\rho)=(4,8)$ and $Y_N^*=J_2$.
We have $E\cap\phi(X)=C B_0$ by the inclusion from centralizing
$\phi(E)$ and the index $p$. Thus
$[B_0,J_2]=[B_0,\phi(X)]=\phi(X')$: the last commutator is
nontrivial since $[B_0:U]=2$, and is contained in $\phi(X')$.
We show that its generator is again $z$. Choose any odd $t\in J$
and write $s=t^2$. As before $D_tB\le B_0$ by $J/\phi(X)$
elementary. The subgroup $B_0$ is invariant under $J$, since
$Y_N$ is normal there. Hence $D_t B_0\le U$, using $[B_0:U]=2$.
If $s\notin Y_N$, then $\langle Y_N,s\rangle=J_2$, and
$D_sB_0=(2+D_t)D_tB_0$ is nonzero and contained in
$\langle z\rangle$. If $s\in Y_N$, use §8.2 through (10):
the argument on $B$ requires only $D_tB\le B_0$, the elementary
octet, and the nondegenerate plane pairings of §2, not abelianness
of $X$ or an extension of $\phi$ to $M$. It gives $G e_0=z$.
This proves $\phi(d)=z$ in either case.

We conclude $d\ne z$, since otherwise **every** allowed map
would fix $d$ by (14) and the gap calculation. In fact all gaps
move $d$, and they all move it to exactly the same $z$. Conversely
$[C_0,Y_M^*]=\phi^{-1}(X')$ for any gap, by
$E\cap\phi^{-1}(X)=B C_0$ and $[Y_M^*:Y_M]=2$ (the fixed group
on $E$ strictly shrinks by optimality). Its generator belongs
to $I$: it is in $C$ by normality and central in $H$ since
$d\in Z(J)$. It need not be $z$. If both saturated and gap maps
exist, every line comparison permutes $\{d,z\}$ by postcomposition;
if only gaps exist they all preserve $z$. These statements do
not assume that a line comparison preserves $X$.

There is one extra exclusion in this next boundary.
If $V_N=UW$, then $[V_N,N]=[V_{G_v},G_v]=\langle z\rangle$
by §3, so both automorphisms of $N$ and line comparisons fix $z$.
Since some allowed map takes $d$ to $z$, cancelling its optional
line comparison gives a kernel map doing so, and every other
kernel map differs by an automorphism of $N$ on the left. Thus
**all** allowed maps are gaps. If also $T(X)\le E$, all of them
have $\phi(X)\le J_2$: indeed $\phi^{-1}(u)\in E$ centralizes
$X$. Hence all have $p=4$. In the confined cell this contradicts
the mandatory one-step $p=8$ of §7. This closes the confined
intersection $a=e=4,\ [X:E]=4,\ V_N=UW,\ T(X)\le E$.

## 9. Exact residual predicates and checks

No claim of existence is made. In addition to the leaf assumptions
require §§1–3, (1), all the paired and square conditions (8) and
§7, and **for every exponent bound admitting $E$**, the maximum
and detached-trace conditions (2)–(5). Retain FULL versus PARTIAL
as in §1. For nonabelian $X$ impose (14) and the required gap.
At $a=e=4$, **$X$ must be nonabelian** by §8 and if $[X:E]=4$
the transfer constraints of §8.5 hold.
Within this common filter write:

* **C**: $T(H)\le F$, $\delta\ge4$, some $\rho\ge8$; when
  $T(X)\le E$, require the one-step map and bounds of §7.
* **M**: $T(H)\not\le F$. If $\mu=1$, all three $H$ directions
  have involutions and only the plane row below remains.

The following are the six still-open intersections, with $m$ the
elementary maximum order in $D$. In every row some kernel maximum
on each side escapes $D$.

| C or M | Remaining elementary predicates |
|---|---|
| C-line, M-line | Kernel maximum $m$; a line-projecting $M$-maximum; the index-two action on $K_0$ of §4; $C\not\le K_0$ and $\mu>1$. |
| C-plane, M-plane | Kernel maximum $m$; all escaping $M$-maxima project onto the plane; at least $b_o$ detached components in $N$, (2)–(3), $m\ge4|K_0|$, §6. At $\mu=1$ also (5) for elementary groups, in particular $T(L)\not\le X$. |
| C-double, M-double | Kernel maximum $2m$; all $M$-maxima project onto the plane with trace $m/2$, simultaneous rank-one lifts as in §4, $C\not\le K_0$ and $\mu>1$; $N$-maxima have trace $m$, $\ell_m>0$ and §6 applies. |

Here a letter in a row label is not the subgroup denoted by that
letter in the formulae. These are necessary filters only. In
particular the $V_N=UW$ boundary is retained subject to (6)–(7)
where applicable. No open Lean leaf is claimed closed.

**GAP 4.16.1.** `L7/leaf_O4_equalMixed_check.g` passed. These
are small local controls, not an enumeration of witnesses.

* Orders 8–32 and every seventh group of order 64: 171 cyclic
  markings with exterior maxima, 202 detached vertices including
  Double, 7 moving-$K_0$ tests, 64 plane-side replacements,
  23 preserved and 193 lost inclusion-maximal tests. This sample
  alone had no detached Equal or plane-only control.
* Two additional explicit controls in the script supply both:
  a plane of binary shears on $C_2^4$ gives an order-64 group with
  a plane-only exterior maximum. Adjoining a central $C_8$ and
  marking the subgroup generated by the translation group, one
  shear and the other shear times the central square gives an
  order-512 cyclic-quotient control with a detached Equal vertex,
  trace order 16 and $m=4|K_0|$. They are not a kernel pair.
* Commuting normal abelian subgroup pairs through order 32:
  12,256 square-index checks (694 with extra common roots), 3,384
  nontrivial actions for the index bound, 3,812 nonzero involution
  displacements between isomorphic normal copies, 218 nonabelian
  overlap identities including 128 saturated derivative tests.
  On $C_4^2$,
  384 parity-invariant operator/character pairs gave 384 inverted
  odd-vector checks of (6)–(7). For order 16 there were 39 marked
  split plane extensions, 35 with uniform line commutativity.
* Nonabelian groups through order 32 and every 37th at 64:
  346 CD/exponent settings, 13,835 replacements, 1,935 maximizers
  (1,308 exterior to the chosen $X$), 1,464 parity replacements.

`L7/leaf_O4_equalMixed_boundary.g` additionally checked §8's
local steps: 1,196 order-four norm controls on abelian groups
through order 32, 93,600 binary-plane tests, 32 plane norm
controls (31 nonelementary, 16 with a square outside $I$), 1,664 normalized
commutation tests and 640 forced-column tests, 30 small $Q$-map
tests (three zero differences), and 832 line-profile triples.
The normalized output dimension in the last tests is three;
the proof does not assume a bound on the ambient centre.
