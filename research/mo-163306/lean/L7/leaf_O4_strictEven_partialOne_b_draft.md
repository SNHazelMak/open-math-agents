# L7b — `leaf_O4_strictEven_partialOne`

**Partial proof; do not remove the Lean `sorry`.** I get a simultaneous
elementary-bottom cut on the three $a=1$ branches, excluding beta
entirely. After reaching exponent four, the key is a common rank-one
filtration of the three lines (§13). For $a>1$ I obtain
a cyclic-maximal cut, a boundary half-weight cut and a reduction at
$n=2$ to a nonabelian quotient with derived group of order two.
The last section lists the residual cases. The claims below use neither
the erroneous descent criterion in L4b nor the unaccepted implications
in L5 as black boxes.

## 1. Setting and descent

Take the exact assumptions of `Skeleton.lean` at this leaf, including
minimality, $H_M N=P$, `strictEven`, $2a<e$, and the singleton tops.
Write $D=M\cap N$, $K=M\Phi(P)$, $B=H_M=K_M$, $C=H_N=K_N$ for the
Chermak–Delgado (CD) members, $T=B\cap D$, $C_0=C\cap D$, $I=B\cap C$,
and $R,U,W$ for the elementary centres of $P,M,N$, respectively.
Here $K$ is the even maximal subgroup, not a CD bottom. Fix an
isomorphism $f:M\to N$. Use right conjugation and $[x,y]=x^{-1}x^y$.

Here are the standing facts, with their justifications as in CASETREE
F3, F8–F13, F15–F16, `L4b/leaf_O4_strictEven_partialOne_review.md`
(hypothesis audit and §§1–4) and the accepted §1 of the L5 draft.

* $P/D=C_4\times C_2^2$, $M=BD$, $P=BN$, $N/D=C_4$, $P/N=C_2^2$.
  $U,W\le D$ and $[U:R]=[W:R]=2$. Fix $w\in W-R$. The elementary
  line centres are the fixed spaces on $W$, all equal to $R$; hence
  $C_P(w)=N$. The map $b\mapsto [b,w]$ has kernel $T$ on $B$ and
  image a plane $\Pi\le R$. For $u\in U-R$ and odd $t\in N$ (outside
  $K$), $[u,t]=z\in R-\{1\}$; all even elements fix $U$.
* $B,C$ are normal abelian, and $f(B)=C$. The lines are
  $G_i=N B_i$ where $B_i=B\cap G_i$ and $[B_i:T]=2$. Each has the
  unique CD member $C$. Indeed, intersect a commuting pair with $N$
  and adjoin $W$ to both sides: each side losing a factor two forces
  the opposite side to gain at least two, since the escaping element
  moves $w$. Thus the maximum weights agree, and `hb` puts every
  optimal line member in $N$. The maximum in $P$ is also
  $|B|^2=|C|^2$. Hence $C_P(B)=B$, $C_P(C)=C$, and $C_P(I)=BC$ by
  the optimal pair $(I,BC)$. In particular $U\le I$ since $U\le B$
  and $C$ is even. Also $[B,P]\le T$ since $P'\le D$.
* The strict fixed-index bound in each $X=M,N,G_i$ with CD member
  $A_X=B,C,C$, respectively, is
  $$[A_X:C_{A_X}(Y)]\ge 2[Y:A_X]\qquad(A_X<Y\le X).$$
  Indeed equality of the weight with the maximum is impossible for
  $Y>A_X$, and the orders are powers of two.
* Put $n=e/(2a)>1$, $\pi:P\to Q=P/BC$, $Q_0=\pi K$. Projection to
  $P/D$ gives $[B:T]=4$, $[T:I]=a$, $[C:C_0]=2$,
  $[B:I]=[C:I]=4a$, $[C_0:I]=2a$, $K=MC$,
  $(M,N,G_i)\cap BC=(BC_0,CT,CB_i)$ entrywise.
  The images of $M,D$ are $Q_0$ of order $n$; those of $N,G_i$
  are $Q$ of order $2n$. The $Q$-action on $I$ is faithful.
  By the strict bound, $C_B(C_0)=C_C(B_i)=I$; if $a>1$ then
  $C_C(T)=IW$ (it contains $IW$ and has size at most $2|I|$).
* Put $Z_0=Z(P)$. Then $Z(M)=I^{Q_0}$, $Z(N)\cap I=I^Q=Z_0$.
  For $a>1$, $Z(N)\le IW$, so $Z(N)=Z_0W$; this case and the
  analogous index-two case at $a=1$ give $Z(M)=Z_0U$ by orders,
  $Z(G_i)=Z_0$ since $w$ moves, and the common centre-square rule
  forces $Z_0=R$ by descent. For $a=1$, $C_0=IW$, $B/I$ and $C/I$
  are elementary of order four: $[c^2,b]=[c,b^2]=1$ by the central
  commutator pairing on $BC$. The other possibility is
  $[Z(N):Z_0]=4$, i.e. $C=IZ(N)$, called beta. The index-two case
  is alpha; it splits according as the character $\epsilon$ of $N$
  defined by $c^x\equiv cw^{\epsilon(x)}\pmod I$ is zero (alpha0)
  or nonzero (alpha1), where $c\in C-C_0$. Beta has $\epsilon=0$.

**Descent convention.** A common intrinsic line rule $J\le D$ is
normal in $P$ since the lines generate $P$. If $f(J)=J$, quotienting
by $J$ preserves both quotient types and the isomorphisms, so $J=1$.
In particular a containment between $J$ and its image or inverse image
suffices by finiteness, but an isomorphic copy alone does not.

## 2. The $a=1$ quotient and its verbal cuts

Here $T=I$, $M/B\simeq D/I$, and $N/C=Q$ via inclusion.
Let $\bar f:M/B\to Q$ be induced by $f$ and
$\phi:Q\to Q_0\le Q$ be $\bar f^{-1}$ followed by ambient projection.
Its kernel is $\langle\xi\rangle$ of order two with $\xi=f(w)C$ since
$M\cap BC=BW$. It lies in $Q_0$ since $f(w)$ is an involution and all
involutions are even. In particular $\xi$ is central in $Q$.
For $S\le Q$ use $S_M,S_N$ for preimages under $\bar f$ and $N\to Q$.
Their actions on $I$ are through $\phi(S)$ and $S$, respectively.
On each line $G_i/C=Q\times C_2$ because $[B,N]\le I$ and $B_i^2\le I$.

Use $A=\Omega_1I$, $E_B=\Omega_1B$, $E_C=\Omega_1C$. The L6
draft §§1–3 and its accepted review give the following cyclic cut.
$C_C(f(w))=f(I)$ contains $w$ outside $I$, so $2|A^\xi|\le |A|$.
If $d(g)$ is the nilpotency index of $g-1$ on $A$, then
$d(g)\le d(\phi g)+1$: transport the action on $E_C$ to $E_B$, whose
first differences land in $A$. On a $\phi$-invariant cyclic group
$\langle q\rangle$ through $\xi$, $\phi(q)=q^{2u}$ for odd $u$
when the order is at least four. In characteristic two this gives
$d(q)\le \lceil d(q)/2\rceil+1$, hence $d(q)\le3$ and $q^4$ fixes
$A$. Thus such a group has order at most four. In particular $Q$
cannot be cyclic since $|Q|=e\ge8$. Nor can $Q_0$ be cyclic: then
$\xi\in Q_0^2\le\Phi(Q)$ and $Q/\langle\xi\rangle\simeq Q_0$
cyclic would imply $Q$ cyclic.

**Stronger cut for verbal subgroups.** Suppose $V$ is verbal in $Q$
and cyclic of order at least four with $\xi\in V$. Put $L=\Phi(V)$.
Then $\phi(V)=L$ by the kernel order. The subgroup $L$ is intrinsic
in all line quotients: apply the verbal rule to $Q\times C_2$ then
take its Frattini subgroup, which kills the extra factor. Set
$J=[E_C,L_N]$. This is intrinsic on all lines and lies in $I$ since
$\Phi(Q)$ kills the action on $C/I$. It is nonzero since $\xi\in L$
moves $A$. The crucial comparison, with **no** assertion
$\phi(L)=L$, is
$$
 f^{-1}J=[E_B,L_M]\ \le\ [[E_B,V_M],V_M]\ \le\
 [A,V_M]=[A,L_N]\le J .
$$
Indeed $L_M/B=\Phi(V_M/B)$ under the identification, so modulo double
differences the action on $E_B$ kills $L_M$: products of two
differences vanish and the characteristic is two. The equality in
the middle uses only $\phi(V)=L$ on $I$, not the action of $L_M$.
This gives descent and excludes the order-four verbal case too.

The following stable test and power cut are the accepted parts of
L5 §5. For $S$ intrinsic as the same subgroup of all line quotients,
$\phi(S)=S$, and any torsion layer $E(C)$ for which
$E(C)=(E(C)\cap I)(E(C)\cap Z(N))$, set $J=[E(C),S_N]$. Then
$J=[E(C)\cap I,S_M]\le [E(B),S_M]=f^{-1}J$, so $J=1$. This also
works for $E(C)=C$ when $C=IZ(N)$, hence in beta no nontrivial such
$S$ exists. A verbal subgroup given by words trivial on $C_2$ and
avoiding $\xi$ is such an $S$ by injectivity of $\phi$ on it.

Write $m=\exp B=\exp C$. For $1<2^j<m$,
$$
[B^{2^j}:I^{2^j}]=[C^{2^j}:I^{2^j}]=2,\qquad
\Omega_j C=(\Omega_j I)W,\qquad [\Omega_j B:\Omega_j I]=2.
$$
Indeed $C_0=IW$ gives at most two for the power indices; equality
of the power groups with $I^{2^j}\ne1$ would descend by CD powers.
Now use the sizes of the kernels of the power maps. Beta requires
$m>2$ since $W\le D$ but $Z(N)\not\le D$.

## 3. When $a=1$ and $m>2$, necessarily $\xi\in\Phi(Q)$

Assume the contrary. Then $\Phi(Q)$ is $\phi$-invariant by **inclusion**
(endomorphisms preserve the subgroup generated by squares), and
$\ker\phi\cap\Phi(Q)=1$. Finiteness gives surjectivity on this subgroup,
so $\Phi(Q_0)=\phi(\Phi(Q))=\Phi(Q)$. This is exactly where the
contrary hypothesis is needed; no such equality is used unconditionally.
The stable test with $E_C=AW$ gives $[A,\Phi(N)]=1$.

Choose $b_1\in E_B-A$. In its line $\Phi(G_1)=\Phi(N)[N,b_1]$ by
expanding squares, and $[N,b_1]\le A$ is elementary and centralizes
$\Phi(N)$. Thus $\Psi=\Phi\circ\Phi$ gives $\Psi(G_1)=\Psi(N)$;
monotonicity and equal line orders of this invariant give equality
in all lines. Modulo $\Psi(N)$, $\Phi(D)$ is elementary, and each
generator $b^2,[b,d]$ of $B^2[B,D]$ lies in a line Frattini subgroup
containing $\Phi(D)$, hence has square one and commutes with $\Phi(D)$.
These generators commute mutually since $B$ is abelian. Hence
$\Psi(M)\le\Psi(N)$ using $\Phi(M)=\Phi(D)B^2[B,D]$. Equality and
descent give $\Psi(N)=1$ (already $\Phi(M)\le D$).

Now $\Phi(N)$ is elementary. Its image in $Q$ is $\Phi(Q)$, and
that of $\Phi(D)$ is $\Phi(Q_0)$ since $D$ maps onto $Q_0$.
These coincide by the first paragraph. Thus
$\Phi(N)=\Phi(D)(\Phi(N)\cap C)\le D$, since $E_C=AW\le D$.
The square of an odd element contradicts this. In particular no
elementary $Q$ remains when $m>2$.

## 4. Rank-one isolation and the exponent bound

Still assume $a=1$, $m>2$. Put $S=C_Q(A)$. Then $H=S_N=C_N(E_C)$
is intrinsic as $C_{G_i}(E_C)$ since $w\in E_C$ moves on every line.
$S_M=C_M(E_B)$, so $\phi(S)\le S$, and $\xi\notin S$ by §2.
Consequently $\phi(S)=S$. The stable test and power cut show $H$
centralizes all proper torsion layers of $C$. In beta $S=1$.

Write $E_B=A\langle b_1\rangle$, $E_C=A\langle w\rangle$. Complete
$b_1$ to lifts $b_1,b_2,b_3=b_1b_2$ of the three lines. Write
$z_i=[b_i,w]$, $y_i=[b_i,c]$ for $c\in C-IW$. The three $z_i$ are
the nonzero elements of $\Pi$ and $P_i=\langle z_i,y_i\rangle$
are planes by $C_C(B_i)=I$. Use additive notation for elementary
abelian subgroups. Set
$$
r(q)=\dim [A,q],\qquad J=\sum_{r(q)=1}[A,q],\qquad Y=[A,Q].
$$
For $x\in M$ corresponding to $q$ under $\bar f$, the ranks on $E_B$
and on $A$ are respectively $r(q)$ and $r(\phi q)$; they differ by
zero or one. For $r(q)=1$, if $r(\phi q)=1$, then $[E_B,x]\le J$.
Otherwise $q\in\xi S$ since $\phi^{-1}S=S\langle\xi\rangle$, and
$[E_B,x]=\langle z_1\rangle$ by transport of the action on $E_C$.
Thus $f^{-1}J\le J+\langle z_1\rangle$.

The sum of rank-one images on $E_C$ in line $i$ is exactly
$J+\langle z_i\rangle$: an exterior $b_i x$, $x\in N$, acts on
$A$ as $x$, and on $w$ by adding $z_i$. If $J$ meets $\Pi$
nontrivially, equal orders give $\Pi\le J$ and descent of $J$.
Therefore $J\cap\Pi=0$. In particular the exterior rank-one elements
in line $i$ are exactly $b_iH$. Further,
$$
z_1\in [E_B,(\Phi(Q))_M]\le [A,Q_0]\le Y,
$$
by §3 and the double-difference argument of §2. Thus the intrinsic
subgroups $[E_C,G_i]=Y+\langle z_i\rangle$ all equal $Y$ by orders,
and $\Pi\le Y$. A square root $q$ of $\xi$ must have $r(q)\ge3$:
on $E_B$ the square of the difference for its lift has image
$\langle z_1\rangle$, and on $A$ this square is zero. Thus the
first difference on $E_B$ has image strictly larger than on $A$,
and the latter image contains $z_1$ (the first difference lands in
$A$). Rank at most two would give $z_1\in J$.

Count rank-one involutions in each line and subtract the identical
contribution from $N$. The counts in $b_iH$ agree and are positive
since $b_1$ qualifies. Put $D_*=D\cap S_M$. Then $S_M=BD_*$ and
$H=CD_*$: for the second equality use $\pi D_*=\phi(S)=S$.
For $b\in B$, $s\in H$, $[b,s]\in I$ has square $[b^2,s]=1$
since $b^2$ is in a proper torsion layer of $I$. This commutator
is central in $BH$ because $H$ fixes $A$. Thus $(bs)^4=b^4s^4$.
In particular an involution in the **second** coset gives $b_2^4\in H^4$;
$B=I\langle b_1,b_2\rangle$, $b_1^4=1$, $I\le H$ give
$B^4\le H^4$. Collection gives $S_M^4\le H^4$, hence equality by
$f$; $H^4\le D$ is intrinsic in every line, so descent gives
$H^4=1$. This proves $m=4$.

## 5. The moving action is impossible at $m=4$

Set $F=\Phi(H)$, $K_2=I^2$, $d=b_2^2=b_3^2$, $e_*=c^2$.
The elements $d,e_*$ are independent modulo $K_2$ by the power cut
and descent if $B^2=C^2$. Use bars for images modulo $F$ in $H$.
Here $H$ is normal in $P$ since $H=C_P(E_C)$.

For an exterior rank-one element $x=b_i h$, $h\in H$, the images
of $[C,x]$ and $[E_C,x]$ in $H/F$ are $\bar P_i$ and
$\langle\bar z_i\rangle$, since inner conjugations of $H$ are
trivial there. The image of $[H,x]$ is independent of $h$ too.
Count elements with these ranks, or with equality of these images
for $C,H$, and subtract the same $N$ contribution. Since each coset
is nonempty, $\dim\bar P_i$ is constant, vanishing of $\bar z_i$
is uniform, and $\overline{[H,b_i]}=\bar P_i$ on every line:
on line 1 this follows from $H=CD_*$ and $[b_1,D_*]=1$.

The intersection $\bar P_2\cap\bar P_3$ contains $\bar d$ by the
two involution equations modulo $F$. It also contains the common
image of $[b_2,D_*]=[b_3,D_*]$. If the intersection were zero then
$\Phi(S_M)=\Phi(D_*)B^2[B,D_*]\le F$, since $I\le H$ and $b_1$
centralizes $D_*$. This would descend by equal orders; $F\ne1$
contains $C^2$, and $F\le D$ since $H$ is even ($S=\phi(S)$).
Hence the intersection is nonzero.

Dimension one is impossible: if $\bar z_i\ne0$ then the three lines
are generated by the nonzero $\bar z_i$, which are distinct since
$\bar z_3=\bar z_1+\bar z_2$. If they vanish the same argument uses
the three nonzero $\bar y_i$. Thus the common dimension is two,
so **$P_i\cap F=1$ and each $\bar z_i\ne0$**. For epsilon nonzero,
some $x\in N$ sends $y_i$ to $y_i+z_i$ while fixing $z_i$ by
equivariance of the pairing and $[B,P]\le I$. The invariant
intersection of the last two barred planes has a nonzero fixed
vector under this shear (the difference squares to zero), but
their fixed lines $\langle\bar z_2\rangle,\langle\bar z_3\rangle$
are distinct. This excludes alpha1 when $m>2$.

## 6. Central squares at $m=4$

Now $\epsilon=0$, hence $P_i\le R$ by equivariance. Count rank-one
involutions $x$ with $[H,x]\cap F=1$ and subtract the common $N$
contribution. The first line has $b_1$ since $[H,b_1]=P_1$.
Thus each line has such an exterior element $x=b_i h$. It centralizes
$I$, since $[I,x]=[I,h]\le F$; hence $h\in C$ by $C_N(I)=C$.
For any selected $x$ in line $i$,
$$
x=b_i w^\delta c^\eta u,\quad u\in I,\qquad
b_i^2\equiv \delta z_i+\eta(y_i+e_*)\pmod {K_2}.
$$
The pairs $(\delta,\eta)$ on lines 2 and 3 are nonzero by $d\notin K_2$,
and distinct since equal pairs would give a nonzero element of
$P_1\cap K_2$. Thus one has $\eta=1$. It follows that
$d e_*^{-1}\in K_2 R$. Adjusting $b_2$ by a square root in $I$
therefore ensures $d e_*^{-1}\in R$. In particular
$$
[B^2,M]=[C^2,M]\le [C^2,N]=[C^2,G_i].
$$
Here $B^2=K_2\langle d\rangle$, $C^2=K_2\langle e_*\rangle$,
both contained in $I$, and $B$ centralizes $I$. The two kernel
subgroups correspond under $f$, so descent gives $[C^2,N]=1$.
The adjustment and $P=BN$ then imply
**$B^2,C^2\le R$**, in particular $[B,P],[C,P]\le A$.

For another necessary test put $L=Y+K_2$. On selected elements
$K_2=C_C(x)^2$, since $C_C(x)=I$. Membership $y_i\in L$ and
$y_i+e_*\in L$ can be tested individually by requiring the entire
image on $C$ of $v\mapsto[v,x]$, respectively $v\mapsto v^2[v,x]$,
to lie in $Y+C_C(x)^2$ (use $z_i\in Y$). These truth values are
constant across the three lines by counting selected elements as
above. If both high pairs have $\eta=1$, subtracting gives $y_1\in L$
and hence $y_i\in L$ for all $i$. Otherwise $d\in L$ and one
$y_i+e_*\in L$, hence all three; adding gives $e_*\in L$. Thus
$P_i\le L$ and $d+e_*\in L$ always.

## 7. Additional quotient tests for $a=1$

**Alpha1 needs $\xi\in Q'$ even when $m=2$.** First $\epsilon$ is
nonzero on $Q_0$ (view it as a character of $Q$). Otherwise
$y_1,y_2\in C_I(D)=U$ by $y_i^x=y_i+ \epsilon(x)z_i$, and an odd
element moving both would give the independent $z_i$ in the single
line $[U,t]$. Now let $L'= (N/I)'$ and write $L=N/I$, $D_0=D/I$,
$V=C/I$. Then $[V,D_0]=\langle wI\rangle$, and
$L'\le D_0$ because $N/D$ is cyclic. Consequently
$$
L'\cap V=\langle wI\rangle,\quad
|L'|=2 |(L/V)'|=2|Q'|=2|D_0'|.
$$
Here the first equality uses $D_0\cap V=\langle wI\rangle$, the
second is the order of the image under the quotient map and the last
uses $D_0\simeq M/B\simeq Q$. If $wI\notin D_0'$, the derived
subgroup of $L/D_0'$ has order two, hence is central. Every square
therefore centralizes $D_0$ modulo $D_0'$. Since $cD=t^2D$, $cI$
would also centralize $D_0$ modulo $D_0'$, contradicting
$[V,D_0]=\langle wI\rangle$. This proves the claim under the
specified isomorphism $D_0\to Q$.

**Fixed-space flag.** This works independently of the rank-one
isolation argument. Put $K_i=\ker\phi^i$ and let $s_*$ be least
with $\phi^{s_*}Q=\phi^{s_*+1}Q$. Every strict image drop is by
two, so $|K_i|=2^i$ for $0\le i\le s_*$. Also $s_*\ge2$, and
$\phi K_{i+1}=K_i$ for $i<s_*$ by orders. Thus
$$
 C^{K_{i+1}}=f(I^{K_i})\qquad (0\le i<s_*).
$$
Indeed $K_{i+1}$ contains $\xi$ so fixed elements pull back into
$C_B(w)=I$; on $I$ the pullback acts through $K_i$. This argument
also holds on taking elementary layers. If $m>2$, then
$E_C^{K_i}=A^{K_i}\langle w\rangle$ and
$[A:A^{K_i}]=2^i$. In beta $C^{K_i}=I^{K_i}Z(N)$ gives
$[I:I^{K_i}]=4^i$. Hence in beta
$$
 [I^2:(I^{K_i})^2]=2^i,\qquad
 [I^2:Z_0^2]\ge 2^{s_*},\qquad I^2\le R.
$$
The first equality uses the kernel sizes of squaring; the inequality
uses $Z_0\le I^{K_i}$. This is a lower bound even if the stable image
of $\phi$ is nontrivial. For any $a$, the reviewed L6 xcut Lemma X
also applies to $M/B$ on $B$ by the strict bound and self-centralizer:
$\exp(M/B)^2\le 2[B:Z(M)]$.

## 8. The large-index branch: intrinsic cuts

Assume $a>1$. Retain the accepted cyclic exclusion of
`L5/leaf_O4_strictEven_partialOne_review.md`, “Valid closed branch”.
For completeness here are the argument and the extension to cyclic
$Q_0$. For an intrinsic subgroup rule $F(X)$ containing $X\cap BC$,
write $H=\pi F(M)$ and $L=\pi F(N)$. Then
$$
 |L|=2|H|,\quad Z(F(M))=I^H,\quad Z(F(N))=I^L W,\quad
 Z(F(G_i))=I^{\pi F(G_i)}.
$$
This follows from the three kernels of $\pi$ in §1, the centralizer
equalities there, and $W\le Z(N)$. **In particular**
$[I^H:I^L]=2$ whenever $H\le L$, regardless of any line images:
$f$ identifies the first two centres, and $I^L\cap W=R$.

If $H\le L$, $L$ is not contained in $Q_0$, $I^H>U$, and all line
images equal $L$, then $I^H=I^L U$ by the index and the action on
$U$. Thus
$$
1\ne [I^H,M]=[I^L,M]\le [I^L,N]=[I^L W,N].
$$
Equality of orders by $f$ and the common line rule
$[Z(F(G_i)),G_i]=[I^L,N]$ give descent. Call this the odd cut.

For an abelian CD member $A_X$ let $F_j(X)$ be generated by elements
acting by $S$ with $(S^{2^j}-1)^2=0$ on $A_X$. Qualifiers are closed
under powers by the geometric sum identity. All of $X\cap BC$ qualify
since $[B,C]\le I=Z(BC)$. On $C$ the operator of $b\in B$ is $1+D_b$
with image of $D_b$ in $I$ and $D_b|_I=0$. Thus $D_{bb'}=D_b+D_{b'}$;
for fixed $x\in N$, the test operator on $bx$ is constant plus
additive in $b$, since $x$ preserves $I$ and all products with two
$D$ factors vanish. If qualifying elements in the three lines have
one common image $q$ not attained by a qualifier in $N$, write them
$b_i x c_i$ with $b_i\in B_i-T$, $c_i\in C$. Then
$b_1 b_2 b_3^{-1}\in T$ gives a qualifier in $N$ over $q$, by
adding the first two operator equations and subtracting the third.
Conjugation by $N$ and odd powering preserve qualification and lines.

If $Q$ is cyclic with generator $t$, no odd element qualifies in $N$
at $j=0$: a shear (square-zero difference) on $I$ generating $Q$ has
differences in $I^Q=R$, hence square identity, impossible as $|Q|\ge4$.
Just before the first level with an odd qualifier, squaring that
qualifier gives $L=Q_0$. All lines also have image $Q_0$: otherwise
all have odd qualifiers, brought to the common generator by odd powers,
contradicting the affine test. Then $H=\langle t^4\rangle$ and
$E=I^H$ is elementary of index two over $U$ by transport from $UW$.
For $p\in E-U$, $(t^2-1)p=(t-1)^2p\in[U,t]=\langle z\rangle$ is
nonzero. Hence the centre-commutator rule of the preceding paragraph
gives $\langle z\rangle$ in all five groups, impossible.

**Suppose now $Q$ noncyclic but $Q_0=\langle g\rangle$ cyclic.**
If $g$ is a shear on $I$, $(g-1)I\le I^g=U$, so $g^2=1$ by
faithfulness and $2I\le U$ since $(g-1)(2I)=0$. Thus $n=2$.
Otherwise use $F(X)=F_0(X)\Phi(X)$. We have $H=\langle g^2\rangle$:
no generator of $Q_0$ is a shear on $I$, and the Frattini image
supplies $g^2$. The subgroup $D_*'=\pi f(BC_0)$ consists of shears
on $I$ by transport from $B$ to $C$, and $Q/D_*'$ is cyclic as a
quotient of $M/BC_0$. If $D_*'\le Q_0$ then $D_*'\le\langle g^2\rangle
\le\Phi(Q)$, making $Q$ cyclic. Hence take $t\in D_*'-Q_0$.
Since $\Phi(Q)\le L$ and $|L|=n$, $L=\langle t,g^2\rangle$.
The inequality $I^{g^2}>U$ holds: take a nonzero fixed involution in
the nonzero $g$-stable group $(g-1)I$ by orbit counting; a preimage
is fixed by $g^2$ but not $g$.

Each line image contains $L$ and all have equal size. Equality with
$L$ contradicts the odd cut. Hence each line has a shear qualifier
outside $L$, since its Frattini image is in $L$. Its image is
$g^i t$ with $i$ odd, since even generators of $Q_0$ (generators in
the even part) are not shears. These images cannot form just one
orbit under conjugation and odd powers by the affine test. In
particular $n>2$. Write $tgt^{-1}=g^u$. If $u\equiv3\bmod4$ then
conjugation by $g$ shifts the exponent by $1-u$, reaching every odd
residue. For $u\equiv1\bmod4$, if $t^2\in\langle g^4\rangle$, each
$(g^it)^2=g^{i(1+u)}t^2$ generates $\langle g^2\rangle$ and odd
powers suffice. Hence $t^2$ generates $\langle g^2\rangle$,
$|t|=n$ and $L=\langle t\rangle$.

By the **two kernel centres alone**, $[I^{t^2}:I^t]=2$ as proved at
the start of this section. Since $t$ acts by a shear,
$Y=(t-1)I$ has $|\Omega_1Y|=2$ via $t^2-1=2(t-1)$, hence is cyclic.
Its exponent is $n$ by $t^j-1=j(t-1)$ and faithfulness. It is
$Q$-stable because $\langle t\rangle$ is normal and any generator
gives the same difference image. A shear $h=g^it$ supplied by a
line acts on $Y$ as $g^i$, so its fixed subgroup is $Y\cap U$ of
order two (elementary, and nontrivial by orbit counting). Its image
of differences lies in that subgroup, forcing $n\le4$.

Thus $n=4$, $u\equiv1\bmod4$, $Q$ is abelian, $h^2=1$, and $h$
inverts $Y$. Choose $p$ with $y=(t-1)p$ generating $Y$, and set
$v=(h-1)p$. Then $hv=v$, $2v=0$ and
$(t-1)v=(h-1)y=-2y$. Consequently $ht^{-1}$ fixes $v+y$, of
order four, contradicting $I^{g^i}=U$. This leaves **only $n=2$**
when $Q_0$ is cyclic.

## 9. Large-index half-weight cut, including $a=n$

Use the accepted half-weight argument of L5 §3.1 with the following
boundary repair. Call $L\le Q$ tight when $[I:I^L]=|L|$. The strict
bound in $N$ applied to the preimage of $L$ gives $[I:I^L]\ge|L|$
since its relative order over $C$ is $a|L|$ and its fixed group is
$I^L W$. Tight groups are closed under joins and intersections:
fixed groups intersect for the join and their product lies in the
fixed group for the intersection, while the product of subgroup
orders is at most the product of join and intersection orders.
Let $\Lambda_0,\Lambda$ be the greatest tight groups in $Q_0,Q$,
respectively, of orders $\lambda_0,\lambda$. Thus
$\Lambda_0\le\Lambda$ and both are normal in $Q$.

In $X=M,N,G_i$, call $Y>A_X$ half if equality holds in the strict
bound of §1. Two half groups whose intersection exceeds $A_X$ have
half join and intersection by the same product argument. Preimages
of $L$ (inside the appropriate image) are half exactly for tight
$L$: their relative orders are $2a|L|,a|L|,2a|L|$ and their fixed
groups $I^L,I^L W,I^L$, respectively. Hence the preimages of
$\Lambda_0,\Lambda,\Lambda$ are maximal half groups under inclusion.
Indeed any larger one contains the projection kernel and is itself
a preimage. Any half group not contained in one of these meets it
only at the bottom and has relative order at most
$n/\lambda_0,2n/\lambda,2n/\lambda$, respectively.

If $a\lambda_0^2>n$, the preimage of $\Lambda_0$ is the unique
largest half member of $M$, with relative order $2a\lambda_0$.
In $N$ the largest order agrees by $f$ and exceeds $2n/\lambda$,
so the preimage of $\Lambda$ is unique largest and
$\lambda=2\lambda_0$. In each line the preimage of $\Lambda$ is
also unique largest. The rule selecting these groups is intrinsic.
$\Lambda$ contains an odd element since $\Lambda_0$ is maximal tight
inside $Q_0$. If $\lambda_0<n$ then $I^{\Lambda_0}>U$ by
$[I:U]\ge n$, contradicting the odd cut. Thus $[I:U]=n$.

Suppose $a=n$ and $[I:U]>n$. The previous paragraph forces
$\lambda_0=1$, so $BC_0$ is the unique largest half member of $M$,
of relative order $2n>n$. Then $Y=f(BC_0)$ is the unique largest in
$N$. If $Y\cap CT>C$, their join is half, so $CT\le Y$. Thus $Y$
is the preimage of $\Lambda$ with $\lambda=2$ by maximality, and
the line preimages of $\Lambda$ are unique largest. The same odd
cut contradicts $I>U$.

Otherwise $Y\cap CT=C$, giving $Y(CT)=N$ by orders.
Write $I_*=f(I)=C_C(Y)$. Then $I_*\cap I=I^Q=R$ since $\pi Y=Q$,
and $[I:R]>2n$ while $[C:I_*]=4n$. Hence $C=I I_*$.
Both $I,I_*$ are normal in $N$ (for $I_*$ use $Y\trianglelefteq N$).
Now use this **factorization of $C$ before expanding commutators**:
$$
[C,Y]=[I,Y]\le I,\qquad [C,CT]=[I_*,CT]\le I_*,
$$
because $Y$ fixes $I_*$ and $CT$ fixes $I$. Also
$[C,Y]=f([B,BC_0])\le I_*$ and $[C,CT]\le I$ by the pairing.
Thus each of the two images separately lies in $R$; since $R$ is
central, $[C,N]\le R$. This would imply $[B,M]\le U$ by transport,
contrary to the accepted L3 `leaf_O4_strictEven_draft.md` §3.
This is not an inference from containment in the product of the
two subgroups.

We have proved $[I:U]=n$ whenever $a\ge n$ or $a\lambda_0^2>n$.
In particular $n=2$ forces $[I:U]=2$ since $a\ge2$. The accepted
L5 §3.2 (review, “Proved constraints”, second bullet) now gives
elementary $I$ also at the previously missing $a=n=2$. In applying
that proof, $[c,b]^2=[c^2,b]=1$ once $C^2\le U=Z(M)$, since
$b\in B\le M$.

## 10. At $n=2$, $M/B$ must be nonabelian and $a\ge4$

This section is independent of the exponent-four argument for $a=1$.
First take $n=2$ with arbitrary $a>1$. By §§8–9, $Q$ is Klein,
$I$ elementary, $[I:U]=2$. Both $B/I$ and $C/I$ are elementary by
the pairing: $[b^2,c]=[b,c]^2=1$ and conversely. Choose $d\in D$
over the nonidentity element of $Q_0$, and $t\in N$ with $tD$
generating $N/D$. Write $[I,d]=\langle p\rangle$. This group has
order two since $I^d=U$, and $p\in R$ by normality. Also
$[I,t]\le R$: $(t-1)^2=0$ on $I$, and $[I,t]\le U$ since
$(d-1)(t-1)I=(t-1)(d-1)I=0$. Thus $[I,Q]\le R$.

**Nontrivial movement on $B/I$.** If $[B,M]\le I$, then for any
$g\in M$, $[B,g^2]\le [I,M]=\langle p\rangle$ since $I$ is
elementary. By the strict fixed-index bound this forces $g^2\in B$.
For $g\in M-BC_0$, $[b,g,g]=[b,g^2]=1$ now gives $[b,g]\in U$.
Such $g$ generate $M$, contradicting L3 §3. Therefore $d$ acts
nontrivially on $B/I$ since $M=BC_0\langle d\rangle$. It also acts
nontrivially on $C/I$. Otherwise, by equivariance,
$[[b,d],C]\le [I,d]=\langle p\rangle$. But $[b,d]\in T\le N$,
so the strict bound in $N$ would force $[b,d]\in I$ for every $b$.

### 10a. Excluding abelian $M/B$ for every $a>1$ at $n=2$

Assume $M/B\simeq N/C$ abelian. In particular $[T,N]\le I$ and
$[C_0,d]\le I$. Choose $x_0\in T$ with $t^2=x_0 c$, $c\in C-C_0$,
since $Q$ is Klein. For $x\in T$,
$$
h(x)=[x,c]=[x,t^2]=[x,t,t]\in[I,t]\le R.
$$
Since $d$ fixes $xI$ and $h(x)$, $[c,d]$ centralizes $T$ and hence
belongs to $IW$. Nontriviality of the $d$-action on $C/I$ implies
$[c,d]\in wI$. Thus $[C,d]\le IW$, an elementary group on which
$d$ has differences in $\langle p\rangle$. It follows that
$[C,d^2]\le\langle p\rangle$, forcing $d^2\in C$ by the strict
bound in $N$. Write $\beta=d^2\in C_0$. For later use,
$[T,\beta]=[T,d,d]\le\langle p\rangle$ (interpreting the middle
term as the subgroup generated by individual double differences).

For $b\in B$, put $x_b=[b,d]\in T$. Equivariance on $[b,c]$ gives
$$
 z_b + h(x_b)\in \langle p\rangle,\qquad z_b=[b,w],
 \tag{10a}
$$
since $[x_b,w]=1$. In particular $h(T)\ne1$. Also
$[d,t]\in C_0$ since $N/C$ is abelian. Modulo $I$,
$$
 [d,t,t]\equiv [d,t^2]\equiv [d,c]\equiv w,
$$
using $[d,t]^2\in I$ and $[d,x_0]\in I$.

Set $J_X=[\Phi(X),X]$ for $X=M,N$, $V_M=[B,\Phi(M)]$,
$V_N=[C,\Phi(N)]$. The two pairs have equal orders under $f$.
Since $M/B$ is abelian and generated by $BC_0/B$ of exponent two
and $dB$, $\Phi(M)B=B\langle\beta\rangle$ and $V_M=[B,\beta]$.
We claim
$$
 V_M\le J_M\le V_M\langle p\rangle.
$$
Indeed $\Phi(M)$ is generated by $\Phi(B C_0)$, $\beta$ and the
commutators $[BC_0,d]$ (use the index-two extension).
$\Phi(BC_0)\le I$ since $(BC_0)/I$ is elementary abelian.
$[\beta,d]=1$, $[\beta,C_0]=1$, and $[C_0,d]\le I$. For $x_b$ above,
$[x_b,B]=1$, while $[x_b,C_0]\le\langle p\rangle$ by applying $d$
to the pairing $[b,C_0]$ and using $[C_0,d]\le I$. Finally,
$$
 [b,\beta]=x_b^2[x_b,d],\qquad x_b^2=[b^2,d]\in\langle p\rangle.
$$
These generator checks suffice since $V_M\langle p\rangle$ is normal
in $M$ ($V_M$ is characteristic there).

On the other hand $V_N\le I$: $\Phi(N)\le CT$ because $Q$ is Klein.
But $J_N$ contains $[d,t,t]\notin I$. By equal orders this forces
$$
 p\notin V_M,\qquad J_N\cap I=V_N .
$$
Since $[T,\beta]\le\langle p\rangle\cap V_M=1$, we have $\beta\in IW$.
If $\beta\in I$, then $V_M=V_N=1$, impossible as
$1\ne h(T)=[T,t^2]\le J_N\cap I$. Hence $\beta\in wI$,
$V_M=\Pi$, and $p\notin\Pi$. By (10a), $h(T)$ has dimension at
least two; as $h(T)\le V_N$ and $|V_N|=4$, these groups coincide.
Also $[I,t]$ has order at most four because $t$ fixes $R$ and
$[I:R]=4$. Thus $h(T)=[I,t]=V_N$ and $C_I(t)=R$.

Now $[T,t]\le I$ maps onto $h(T)$ by $t-1$, so $[T,t]R=I$.
Taking differences by $d$ shows that
$\langle p\rangle=[T,t,d]\le J_N\cap I=V_N$. To finish, note that
$h$ factors through $T/I$ and $bT\mapsto x_b I$ is linear
($[T,d]\le I$). Thus $bT\mapsto h(x_b)$ is linear, and (10a)
makes it injective since $p\notin\Pi$. Its image is all of $V_N$,
and cannot contain $p$, again by (10a). This contradiction excludes
the abelian case.

### 10b. Excluding the remaining $a=n=2$ case

**Specialize to $a=2$.** Then $T/I$ and $C_0/IW$ have order two.
Choose $b_0\in B$ such that $x=[b_0,d]\notin I$, and take
$y\in C_0-IW$. Write $z_b=[b,w]$ for $b\in B$, so $bT\mapsto z_b$
is an isomorphism onto $\Pi$. Since $T/I$ is fixed, define the
nonzero linear form $\lambda$ on $B/T$ by
$[b,d]\equiv x^{\lambda(b)}\pmod I$. Note that
$x^2=[b_0^2,d]\in\langle p\rangle$. For $c\in C-C_0$, write
$k_*=[x,y]$ and $h_*=[x,c]$. They are independent since
$C_C(x)=C_C(T)=IW$. The $d$-action on $C_0/I$ fixes $wI$ and
takes $yI$ to $yw^\epsilon I$ (local notation). For all $b\in B$,
equivariance gives, using additive notation in $I$,
$$
 (d-1)[b,y]=\epsilon z_b+\lambda(b)k_* \in\langle p\rangle.
 \tag{10.1}
$$
Indeed $b^d\in b x^{\lambda(b)} I$, and $[x,w]=1$. A second useful
identity is
$$
[b_0,d^2]= x^2 [x,d].
\tag{10.2}
$$

The groups $M/B\simeq N/C$ have order eight and contain an elementary
subgroup of order four ($BC_0/B$ in $M/B$). If not elementary their
Frattini subgroup has order two: the group is noncyclic, so its
Frattini quotient has order at least four. In $N/C$ this Frattini
subgroup is $CT/C$ since $N/CT=Q$ is elementary. In every line
$\Phi(G_i/C)=CT/C$ as well, since $[B,P]\le T$, $B^2\le I$ and
the line contains $N$. We will use the following consequence:

> If the common quotient is not elementary,
> $\Phi(M/B)=BW/B$, $p\in\Pi$ and $[T,M]\le\Pi$, there is a
> contradiction.

Indeed the intrinsic rule $F(X)=C_{A_X}(\Phi(X))$ then gives $T$
on $M$ (centralize $w$), and $IW$ on $N$ and all lines (centralize
$T$). Thus $[IW,N]=[I,Q]$ has order at most four by transport from
$[T,M]$. The line rule $[IW,G_i]=[I,Q]\langle z_i\rangle$, where
$z_i$ runs through the nonzero vectors of $\Pi$, has constant order.
As $p$ is common to $[I,Q]$ and $\Pi$, all these groups coincide
with $[I,Q]=\Pi$. Then $[T,M]=\Pi$ as well, so this common rule
descends.

**Nonabelian quotient.** Here $\epsilon=1$, since $M/B$ is generated
by $C_0$ and $d$ modulo $B$. Its derived subgroup is $BW/B$, hence
so is its Frattini subgroup. In particular $d^2\in BW$. Equation
(10.1) gives $\Pi=\langle p,k_*\rangle$ by the rank two of $b\mapsto
z_b$. Then (10.2) gives $[x,d]\in\Pi$. Since $M=BC_0\langle d\rangle$,
the commutators of $T=I\langle x\rangle$ with these generators all lie
in $\Pi\le R$. Apply the displayed consequence.

Together with §10a this finishes $a=n=2$.

### 10c. A quotient geometry cut for every $a$ at $n=2$

Write $a=2^m$ (local notation), $S=N/C\simeq M/B$,
$X=CT/C\le S$, and $Y=f(BC_0)/C$. Then $X$ and $Y$ are elementary
of dimensions $m$ and $m+1$, respectively, and $S/X=Q$ is Klein.
Let $l=\log_2|S'|$. It is the rank of the difference of $d$ on
$C_0/I$: in $M/B$ the abelian maximal $BC_0/B$ together with $dB$
generates the whole group. Equally, for every $s\in S-Y$,
$[s,Y]=S'$ has rank $l$. In particular $S'$ is elementary.

**Claim:** $l\le2$, and if $l=2$ then $X\not\le Y$.

Assume $l\ge2$. Then $Y$ is the unique abelian maximal in $S$:
any other intersects $Y$ in a hyperplane centralized by some
$s\notin Y$, impossible. If $X\not\le Y$, such an $s$ can be taken
in $X$ and centralizes $X\cap Y$, of codimension two in $Y$, so
$l\le2$. It remains to exclude $X\le Y$.

In this remaining case take $q\in Y-X$ (also used for its image
in $Q$). Write $\widetilde Y$ for the preimage of $Y$ in $N$.
By transport,
$$
 C_C(\widetilde Y)=f(I)=I^q W,\qquad
 [C,\widetilde Y]=f([B,BC_0])\le f(I).
$$
Thus $[I:I^q]=2$ and the action of $q$ on $C/I$ has rank at most
one. It cannot be the nonidentity element of $Q_0$, whose rank on
$C_0/I$ is at least two. Hence $q$ is odd. The two distinct
hyperplanes $I^q,U$ in $I$ intersect in $R$, so
$[I^q,Q]=\langle p\rangle$: use $q,d$ as generators. It follows that
$$
 f(\langle p\rangle)=f([I,M])=[I^q W,N]=\langle p\rangle .
 \tag{10.3}
$$
We need only recognize this subgroup on the lines, not the isomorphism
type of their distinguished copies of $N$.

In $H_i=G_i/C$ denote the image of $b_i\in B_i-T$ by $b_i$ again.
Choose the third lift as the product of the first two. These elements
are involutions centralizing $X$ and $[b_i,S]\le X$. We have
$$
 H_i/X\simeq C_2^3,\qquad
 U_i=\langle X,b_i\rangle,\quad V_i=\langle Y,b_i\rangle .
$$
Indeed $H_i/X$ is generated by $S/X$ and the additional central
involution $b_iX$. If $V_i$ can be recognized by a common intrinsic
rule in the $H_i$, its preimage in $G_i$ has centre $I^q$ (centralize
$C,B_i,\widetilde Y$); the centre-commutator rule with $G_i$ then
gives $\langle p\rangle$, contradicting (10.3).

Put $w_i=[q,b_i]\in X$ for a fixed lift $q\in Y-X$. The three $w_i$
satisfy $w_3=w_1+w_2$ since the $b_i$ centralize $X$. If one is zero,
that line has an elementary maximal $V_i$. Any elementary maximal in
any $H_j$ must intersect $S$ in $Y$ by uniqueness (and $S$ is
nonabelian). On $Y$ an element outside $S$ of form $b_j s$,
$s\in S-Y$, cannot centralize $Y$: $b_j$ has difference of rank at
most one there, whereas $s$ has rank $l$. Thus the only possible
elementary maximal is $V_j$. Equal line types give this intrinsic
member everywhere. Hence we can assume all $w_i\ne0$.

Choose $s\in S-Y$, and put $X_0=C_X(s)$, $k=\dim X/X_0$.
Then $l-1\le k\le l$ since $X$ is a hyperplane of $Y$.
The subgroup $X_0$ is central in $H_i$, as $Y,b_i$ centralize $X$.
An elementary subgroup outside $V_i$ meets $X$ inside $X_0$. Its
image in $H_i/X$ has dimension at most two because
$(q b_i x)^2=w_i\ne0$ for every $x\in X$. Thus if $k\ge2$, all
elementary subgroups of order $2^{m+1}$ are inside $V_i$ and generate
it (use $Y,U_i$). This gives the forbidden intrinsic rule.

We are left with $k=1,l=2$. Write $L=[X,s]$, a line, and
$u=[q,s]\in X-L$ (since $[Y,s]$ has dimension two). Set
$v_i=[b_i,s]\in X$. We detail the small intersection argument so
the recognition does not depend on a choice of $N$ by a line
isomorphism.

* Inside $V_i$ the elementary groups of order $2^{m+1}$ are precisely
  $Y,U_i$, by the absence of involutions over $qb_iX$.
* Outside $V_i$, each such group meets $X$ exactly in $X_0$ and has
  image a plane in $H_i/X$ meeting $V_i/X$ in either $qX$ or $b_iX$.
  In the first case take generators $q x,s b_i^\delta y$ modulo
  $X_0$ with $x,y\in X$. Commutation requires $u+\delta w_i\in L$,
  so $\delta=1$ and $w_i\in u+L$; squaring requires $s^2+v_i\in L$.
  In the second case take $b_i x,s q^\delta y$. Commutation and
  squaring require $v_i+\delta w_i\in L$ and $s^2+\delta u\in L$.
  These conditions follow by collecting modulo $L$, where $X/L$ is
  central. In fact the corrections from $x,y$ to the commutator and
  square are respectively $[x,s]$ and $[y,s]$: $q,b_i$ centralize
  $X$, the commutators with $s$ land in $X$, and $L\le X_0$ since
  $s^2\in X$. Thus the two conditions also suffice and determine
  $x,y$ uniquely modulo $X_0$.

If $s^2\notin\langle L,u\rangle$, choose a line with $w_i\notin u+L$,
possible by the three-term sum. It has no outside elementary member.
The count of order-$2^{m+1}$ elementary groups then forces exactly
$Y,U_i$ on every line, again recognizing $V_i$ by generation.
Otherwise change $s$ by $q^\delta y$ to have $s^2=1$ (using the same
square calculation), redefining $u,v_i$ with this $s$. The spaces
$L,X_0$ are unchanged and $u\notin L$. If any $v_i\notin L$, that
line has no outside member, since the second case now forces
$\delta=0$. Thus all $v_i\in L$. There is exactly one outside member
of the second type on each line, and none of the first type on a
line with $w_i\notin u+L$. By equal counts the three elementary
members on every line are therefore $Y,U_i$ and one outside member
$W_i$ of the second type with $\delta=0$.

The intersections of $U_i$ with the other two have order $2^m$,
while $Y\cap W_i=X_0$ has order $2^{m-1}$. Thus $U_i$ is intrinsic.
Its full preimage is $CB_i$, so $I=C_C(B_i)$ is now intrinsic
on these lines. Among the other two members select those acting on
both $I$ and $C/I$ with difference image of dimension at most one
(the action factors through their cyclic image in $Q$).
$Y$ is selected. Any selected $W_i$ has odd image in $Q$:
its image is $sX\ne X$ since $\delta=0$, and the even nonidentity
image acts with rank at least two on $C/I$. For each selected member,
join it with $U_i$ and take the centre of the preimage in $G_i$.
This is $I^{q'}$ for its odd image $q'$; faithfulness and selection
give $[I:I^{q'}]=2$. As before $[I^{q'},G_i]=\langle p\rangle$
because $q'$ and $d$ generate $Q$ and $I^{q'}\ne U$. The subgroup
generated by these answers is therefore a common intrinsic line
rule giving $\langle p\rangle$, contradicting (10.3). This proves
the claim.

### 10d. Excluding the disjoint direction at $l=2$

Continue with $l=2$ and $X\not\le Y$ in the notation of §10c.
Here $\widetilde Y$ maps onto $Q$ since $XY=S$. Put
$$
 F=f(I)=C_C(\widetilde Y),\quad F_*=f^{-1}(IW),\quad
 V_M=[B,M'],\quad V_N=[C,N'] .
$$
Then $F\cap I=R$, $W\le F$, $|F:R|=4$ and
$[C,\widetilde Y]\le F$ by transport. The $d$-difference on $C_0/I$
has image $M'B/B$ in $BC_0/B=C_0/I$. This image is also contained
in $FI/I$, because $d$ has the same action on $C/I$ as a lift in
$\widetilde Y$ (the whole $BC$ centralizes $C/I$). By dimensions it
is all of $FI/I$, proving $F\le C_0$ and
$$
 V_M=[B,F]\supseteq\Pi,\qquad f(V_M)=V_N .
$$
The formulas use $[B,I]=1$. Also $N'\le CT\cap\widetilde Y$ by
the two abelian quotients, so $V_N\le I\cap F=R$.

Write $D_B:B/I\to B/I$ and $D_C:C/I\to C/I$ for differences by $d$,
and $P(\bar b,\bar c)=[b,c]$ for the bilinear pairing (only in this
section). In additive notation on $I$ we have
$$
 P(D_B\bar b,\bar c)+P(\overline{b^d},D_C\bar c)
      =(d-1)[b,c]\in\langle p\rangle. \tag{10.4}
$$
Now $F_*\cap I=f^{-1}(F\cap IW)=f^{-1}(W)=U$, so
$Z=F_* I/I$ has dimension two. Since
$[C,N]\le FI$ by $N=T\widetilde Y$, we have $[B,M]\le I f^{-1}(I)$;
thus $\operatorname{im}D_B\le Z$.

Choose $h\in T$ mapping outside $Y$ in $S$. The map
$Y\to S'$ given by commutation with $hC$ is onto, with kernel
$X\cap Y$: the image has dimension two and $h$ centralizes $X$.
In particular $s_d=D_B\bar h$ is nonzero and is the image of
$[h,d]\in N'$ in $T/I$ (lift $d$ modulo $CT$ into $\widetilde Y$).
The strict bound gives $\dim P(s_d,C/I)\ge2$. By (10.4)
$$
 P(s_d,C/I)\le\langle p\rangle+[T,F].
$$
Here $[T,F]$ has dimension at most one: $T\cap\widetilde Y$ has
index two in $T$ and centralizes $F$, and $F/(I\cap F)$ is a plane
whose $w$ direction is killed by $T$.
Thus $\langle p\rangle+[T,F]=P(s_d,C/I)\le V_N$.

Take $y\in C_0$ with $D_C\bar y=\bar w$. Equation (10.4) at $h,y$
gives $P(s_d,\bar y)\in\langle p\rangle$, since $h^d$ centralizes
$w$. At arbitrary $b,y$, it gives
$$
 P(D_B\bar b,\bar y)\equiv z_b\pmod{\langle p\rangle}
$$
since $b^d\in bT$. The image of $D_B$ cannot be just $\langle
s_d\rangle$, for then the plane $\Pi$ would lie in a line. Thus
it is $Z$. Since $P(s_d,\bar y)$ dies modulo $\langle p\rangle$,
the image of $\Pi$ modulo that line has dimension at most one.
Hence $p\in\Pi\le V_M$. Equation (10.4) on all inputs therefore
gives $[F_*,C_0]\le V_M$. Applying $f$ gives
$$
 [I,Q]=[IW,\widetilde Y]\le V_N.
$$

Because $D_B$ has rank two and its restriction to $T/I$ has rank
one, there is some $b\in B-T$ with $D_B\bar b=0$. Equation (10.4)
and $\operatorname{im}D_C=FI/I$ give $[b,F]\le\langle p\rangle$.
Thus $[b^g,F]\le V_N$ for every $g\in N$ since $b^g\in bT$.
Use the identity (10.4) with $g$ replacing $d$, whose right side is
now in $[I,Q]\le V_N$. Since $[C,g]\le FI$, it follows that
$[[b,g],C]\le V_N$ for every $g\in N$. Consequently
$[C,G_i']=V_N$ in this line: $N'$ and the mixed commutators normally
generate $G_i'$, and $C,V_N$ are normal in $P$.

Every other line contains $V_N$ in this rule and has the same rule
order, so $[C,G_i']=V_N$ everywhere. Hence
$P(D_B\bar b,C/I)\le V_N$ for **all** $b\in B$. Applying (10.4)
once more yields $[B,F]\le V_N$. Thus $V_M=V_N$ by orders, and
this common nontrivial line rule descends, a contradiction.

In summary, $n=2$ now requires **$a\ge4$ and $|S'|=2$**.

## 11. Two additional necessary tests at $a=1$

**Section squares.** In every remaining case $[B,P]\le A$ and
$B^2\le A$, by §6 or $m=2$. Hence
$$
 (\Phi(M)\cap B)^2=(\Phi(D)\cap I)^2
 \le(\Phi(N)\cap C)^2=(\Phi(G_i)\cap C)^2 .
$$
Indeed $\Phi(M)=\Phi(D)B^2[B,D]$ and
$\Phi(G_i)=\Phi(N)B_i^2[B_i,N]$, with the extra factors contained
in $A$, and all intersections are in the corresponding abelian CD
member. Descent gives $(\Phi(N)\cap C)^2=1$.
If $m>2$ and $|\Phi(Q)|=2$ then $\Phi(Q_0)=1$ by §3 and
$\Phi(M)\le IW$. It is abelian and
$\Phi(M)^2=\Phi(D)^2=1$ since $\Phi(D)\le\Phi(N)\cap C$.
Thus $\Phi(N)$ must itself be elementary in this subcase.

**Centrality of the rank-one action.** For $m=4$, let $F$ be generated
in $Q$ by all $q$ with $r(q)\le1$ as in §4. Then $[F,Q]\le S$ and
$F/S$ is central elementary in $Q/S$. Indeed the analogous rank rule
on $E_C$ in each line quotient gives $F\times C_2$, by the exterior
rank-one description. Thus $L=[F,Q]$ is intrinsic in all line
quotients. We have $\phi F\le F$ by rank monotonicity and $\phi L\le L$.
In the notation of §4, $[E_B,F_M]\le J+\langle z_1\rangle$ and
$[A,F_M]\le J$ because $\phi F\le F$. The group $J$ is invariant
under $Q$ by conjugacy invariance of rank. Thus $[E_B,L_M]\le J$:
modulo $J$, the differences of $F_M$ send $E_B$ into a fixed line
and kill $A$, while all $M$-differences send $E_B$ into $A$.
The two kinds of operators commute modulo $J$ and $B$ acts trivially.
As $z_1\notin J$, $L$ avoids $\xi$. Hence $\phi L=L$, and the
stable test gives $L\le S$. Each rank-one unipotent has square
identity on $A$, proving the exponent assertion. In beta $S=1$,
so this excludes every noncentral rank-one action already in $Q$.

## 12. Complementary flags and parity when $a=1$ and $m=4$

Continue with either alpha0 or beta. Put $s=s_*$ **locally** (not
the branch parameter), $Q_j=\phi^j Q$, $L=Q_s$, and $K_*=K_s$
with $K_j=\ker\phi^j$ as in §7. The endomorphism acts bijectively
on $L$, whence
$$
 Q=K_* L,\qquad K_*\cap L=1,\qquad S=C_Q(A)\le L.
$$
The last fact follows from $\phi S=S$ in §4.

**Both fixed-space flags.** Write $V_j=A^{Q_j}$, so $V_0=R$ and
$V_1=U$. For $j<s$ the group $Q_j$ contains $\xi$ because its image
drops in order. Its fixed subgroup on $E_C$ therefore pulls back into
$C_B(w)=I$ as in §7. Because $E_C=A\langle w\rangle$ we get
$$
 f(V_{j+1})=V_j\langle w\rangle,\qquad [V_j:R]=2^j
 \quad (0\le j\le s\text{ for the index}).
$$
By §7, $[A:A^{K_*}]=2^s$ as well, and the intersection
$V_s\cap A^{K_*}=R$. Thus
$$
 A=V_s A^{K_*},\qquad Q=K_*\rtimes L.
$$
This is an equality of subgroups of $A$, not a claim that $V_s$ is a
$Q$-submodule. However $[A,L]=[A^{K_*},L]$ **is** $Q$-invariant,
and
$$
 f([A,L])=[f(A^{K_*}),L]\le[A^{K_*},L]=[A,L]
$$
since $\phi L=L$ and $f(A^{K_*})\le A^{K_*}W$ by §7. Equality follows.
This is not by itself descent: one still needs a line rule. If
$L\times1$ is characteristic in $Q\times C_2$, the rule of taking
its full preimage and commuting with $E_C$ works, so $L\le S$ in that
case. In beta this forces $L=1$.

**Parity.** Put $\theta:N\to N/D=\mathbb Z/4$ with the odd coset
representative $t$ sent to $1$. By §11, $\Phi(N)\cap C\le E_C\le D$.
Thus $\theta|_C$, with values in $\{0,2\}$, extends to a character
$\chi:N\to\{0,2\}$: extend the corresponding linear functional
from $C\Phi(N)/\Phi(N)$ to $N/\Phi(N)$. Then $\theta-\chi$ factors
through $Q$ as an epimorphism $\tau:Q\to\mathbb Z/4$ reducing to
the original parity. In particular **all involutions of $Q$ are
even**, and
$$
 \Phi(Q_0)=\ker(\tau|_{\Phi(Q)}),\qquad Q'\le\Phi(Q_0).
$$
Indeed $\Phi(Q_0)$ is killed by $\tau$ and has index two in
$\Phi(Q)$ by §3. Every odd square belongs to the other coset.

Choose an odd $g\in K_*$, possible since $L\le Q_0$. Let
$g_i=\phi^i(g)$ for $0\le i<s$. Then $g_i$ generates
$K_{s-i}/K_{s-i-1}$: the first assertion for $g$ follows from
$\phi^{s-1}Q_0=L$ and $|K_*\cap Q_0|=2^{s-1}$, and the rest follow
by surjectivity down the kernel flag. In particular $g_{s-1}=\xi$.
Write $g^2\in K_{s-j}-K_{s-j-1}$ with $1\le j\le s-1$.
If $j=1$, then $g_{s-2}^2=\xi$ and $\phi(g_{s-2})=\xi$;
this contradicts §4 since $r(\xi)=1$ and ranks rise by at most one.
Thus $s\ge3$, $j\ge2$ and $|Q|\ge8|L|$. In fact $g_{s-1-j}$ is
a square root of $\xi$, necessarily of rank at least three.

If $|\Phi(Q)|=2$ this gives a particularly simple cell:
$Q$ is abelian by the parity formula, $Q=C_4\times C_2^r$ with
$r\ge1$ by noncyclicity, and $Q_0=\Omega_1 Q$. Every odd $h$ then
has square $\xi$ and
$$
 \Pi\le[A,\phi h],\qquad r(h)=r(\phi h)+1\ge3 .
$$
Indeed take a lift $x$ in $M$ over $h$ via $\bar f$. Then
$x^2\in wB$, so $[b_i,x,x]=[b_i,x^2]=z_i$ since $[B,M]\le A$.
This proves the first assertion; the second is the same square
calculation on $E_B$ as in §4.

## 13. Uniform rank filtration: no $m=4$

This section uses §§1–7, §11 and the first part of §12 through the
parity epimorphism. Write
$A_i=A^{K_i}$, $A_L=A_s$ and retain $V_s=A^L$. Thus
$A=V_s A_L$, $V_s\cap A_L=R$, and
$$
 f(A_i)=A_{i+1}W\quad(0\le i<s),\qquad f(A_L)W=A_L W.
$$
The first identity is §7. For the second use $A_L\le A_{s-1}$
and $f(A_L)\cap W=f(A_L\cap U)=f(R)$ because $U\le V_s$.

**Step 1: central image lines.** Put $\ell=f(z_1)$, the nonzero
element of $[A,\xi]$ since $[E_B,w]=\langle z_1\rangle$ and
$E_C=A\langle w\rangle$. For $q\in Q$ and $0\le i<s$,
$$
 f([A_i,\phi q])=[A_{i+1},q].
$$
Indeed these are the two transported actions on $A_i$ and $f(A_i)$,
and $W$ is fixed by $N$. Inductively
$$
 \dim [A_i,q]=r(\phi^i q),\qquad
 [A_i,q]=\langle\ell_i\rangle\quad
 (q\in K_{i+1}-K_i),\quad \ell_i=f^i(\ell).
$$
The second assertion uses $\phi^i q=\xi$. These lines are central:
$K_i\trianglelefteq Q$, $K_{i+1}/K_i$ is normal of order two, and
each $Q$-conjugate of $q$ acts identically on $A_i$.
Thus $\ell_i\in R$ and all applications of $f$ here are defined.

**Step 2: a repetition.** There is a least $d$ for which $K_d$ is
not elementary: $K_*$ contains an odd element since $L\le Q_0$,
and no odd involution exists by §12. In fact $K_d$ is abelian.
Inductively, whenever $K_{i-1}$ is elementary and centralizes $L$,
$K_i$ is abelian and centralizes $L$. Indeed $Q_{s-i}=K_iL$ since
$\phi^{s-i}(K_*)=K_i$. Applying $\phi^{s-i}$ to $Q'\le\Phi(Q_0)$
gives
$$
 (K_i L)'\le \Phi(K_{i-1} L)=\Phi L .
$$
Both $K_i'$ and $[K_i,L]$ lie in $K_*$ as well, so vanish.
Start with $K_0=1$. All squares in $K_d$ lie in $K_1$ by applying
$\phi$, and all elements outside $K_{d-1}$ have the same square,
necessarily $\xi$.

Choose $x_j\in K_j-K_{j-1}$ for $1\le j\le d$ and write
$D_j=x_j-1$ on $A$. These operators commute. For $j<d$,
$D_j^2=0$, while $D_d^2=D_1$. If some mixed product $D_iD_j$
is nonzero, take $i<j$ with $i+j$ minimal. Then
$D_j A\le A_{i-1}$ and $D_i A\le A_{j-1}$: the earlier operators
kill each respective image by minimality, including $D_i^2=0$,
and $x_1,\ldots,x_k$ generate $K_k$. Thus
$$
 0\ne D_iD_j A\le\langle\ell_{i-1}\rangle\cap
 \langle\ell_{j-1}\rangle .
$$
If there is no nonzero mixed product then $D_d A\le A_{d-1}$,
so $0\ne D_d^2 A=\langle\ell_0\rangle\le\langle\ell_{d-1}\rangle$.
Either way the sequence $\ell_0,\ldots,\ell_{d-1}$ repeats.
As it is obtained by successive applications of the injective map
$f$, the initial point itself recurs. Hence
$$
 T_*=\langle\ell_i:0\le i<s\rangle\quad \text{satisfies}\quad
 f(T_*)=T_*,\qquad z_1=f^{-1}(\ell)\in T_* .
$$

**Step 3: one intrinsic procedure on any module.** For a group $H$
acting on a binary space $E$ start with $D'=E$ and repeat $s$ times:
record the sum of $[D',y]$ for $y\in H$ of difference rank at most
one on $D'$, and replace $D'$ by their common fixed space in $D'$.
Take the sum of all recorded spaces. This uses the same fixed
integer $s$ for each line; one need not recover $\phi$ or $s$ from
an individual line. The output is preserved by any intertwining
isomorphism. Apply this to $H=G_i/C$ on $E_C$ and, separately,
to $L$ on $A_L$. Denote the latter output by $D_L$. Then
$f(D_L)=D_L$: for any successive domain $D'$ in the latter
procedure, $f(D')W=D'W$ by induction. Indeed this holds initially,
and gives
$$
 f([D',\phi l])=[D',l]\qquad(l\in L).
$$
The next domain satisfies the same equality after adjoining $W$,
because fixed spaces for corresponding qualifying elements match
under $f$ and $W$ is fixed. Here $\phi|_L$ is bijective and
$D'\ge R$, so $D'W=D'\langle w\rangle$. This proves the assertion
for every recorded sum.

**Step 4: computing the line outputs.** The answer on line $i$ is
exactly
$$
 T_*+D_L+\langle z_i\rangle .
$$
First take the subgroup generated in $K_*$ by elements of rank at
most one on $A$. It is $K_b$ for some $1\le b\le s$ (local $b$):
$\xi$ qualifies; if $b$ is the largest height of a qualifier
(height $j$ means membership in $K_j-K_{j-1}$), all its $\phi$
iterates qualify by §4 and have successive heights $b-1,\ldots,1$.
Thus there is a qualifier at every height through $b$.

Suppose the active part of the current domain is $V_s\cap A_u$,
initially $u=0$. The other part is the current domain of the $L$
procedure inside $A_L$, and initially there is also the direction
$w$. This describes the initial space since $A=V_s A_L$.
For an element $l k b_i^\delta$ in the line quotient, $l\in L$,
$k\in K_*$, its difference image is the sum of the separate images:
on the active part only $k$ acts since $l$ acts first and fixes
$V_s$; on the other part only $l$ acts since $K_*$ fixes $A_L$
and $L$ preserves $A_L$; on $w$ only $b_i^\delta$ acts. This
argument does not require $V_s$ to be invariant. Each separate
image is contained in the total image, even when they overlap.
Hence every qualifier has qualifying components, and the separate
components also occur alone. It follows that the recorded sum is
the sum of the three separate answers, and the new domain is the
sum of the three separate fixed spaces: testing components alone
prevents cancellation. The $w$ direction contributes $z_i$ at the
first step and then disappears.

Since $A_u=(V_s\cap A_u)A_L$ and $K_*$ fixes $A_L$, the rank of
$k$ on the active part is $r(\phi^u k)$. Thus the qualifying $k$
generate $K_v$, where $v=\min(s,u+b)$: all heights through $u$
act trivially, and lifting a qualifier of each height through $b$
under $\phi^u$ gives a qualifier at every height $u+1,\ldots,v$.
Here $\phi^u(K_*)=K_{s-u}$, and greater heights cannot qualify.
Consequently the new active domain is $V_s\cap A_v$. A qualifier
at height $j$ with $u<j\le v$ has image exactly
$\langle\ell_{j-1}\rangle$: its difference already has that image
on $A_{j-1}\le A_u$ by Step 1. This completes the induction on the
domains and proves the claimed formula since $b\ge1$.

**Conclusion.** The first line gives precisely $T_*+D_L$ because
$z_1\in T_*$. The other lines contain this group and have the
same order by intrinsicity, so all coincide. The group is nonzero,
contained in $A\le D$, and preserved by $f$. This contradicts
minimum-witness descent. Thus **$m=2$ for $a=1$, and beta is closed.**

## 14. Verification and remaining split

All auxiliary GAP runs are local algebra controls, not a witness
search or a substitute for the transport and descent proofs. The
scripts in this directory have prefix `leaf_O4_strictEven_partialOne_b`:

* `.g`: 868 quotient chains, 1,535 stable and 1,935 dropping
  restrictions, 91 cyclic drops; 14,232 boundary factorizations
  (4,142 nontrivial diagonal cases) in a timed run; 3,072 binary
  plane tests and 768 lift solutions (512 with exactly one high
  coefficient). Time-capped enumeration counts may vary.
* `_rank.g`: 2,692 mixed-bracket controls (zero nontrivial mixed
  images in this sample); 15,501 section-square checks, 3,462 strict
  intersections, 384 nontrivial square groups.
* `_two.g`: six moving and six stationary binary controls, 24 square
  relations, 32,838 square-commutator checks and 322 order-eight
  quotient controls.
* `_graph.g`: 448 elementary-plane calculations (202 forced two
  and 10 forced three), 16 disjoint projected planes, plus an
  order-eight nonzero mixed-bracket example.
* `_flags.g`: 117 quotient flags, 260 odd lifts, 20 shortest cases,
  108 two-stage models and 54 direct computations of the §13
  filtration with active lengths four through six, one- and
  two-step height jumps and overlapping images. These models
  test the indicated local identities, not all witness assumptions.

The L5/L6 cyclic exclusions stand. The new uniform closure is
`aOne_beta_Qnoncyclic` as well as the non-elementary CD-bottom
part of **both** alpha branches. No counterexample is asserted.
The following is the exact residual partition; retain the original
leaf hypotheses in every row. Listed tests are necessary, not
claimed sufficient.

| Open cell | Additional necessary conditions |
|---|---|
| `aOne_alpha_eps0_elem` | $a=1$, alpha0, $B,C$ elementary, $Q,Q_0$ noncyclic, $\lvert Q\rvert=e\ge8$. |
| `aOne_alpha_eps1_elem` | Same with alpha1; $\epsilon\vert_{Q_0}\ne0$ and $\xi\in Q'$ by §7. |
| `aLarge_n2_derived2` | $a\ge4$, $n=2$, $Q$ Klein, $I$ elementary, $[I:U]=2$, $S=M/B\simeq N/C$ nonabelian with $\lvert S'\rvert=2$. |
| `aLarge_nMore_tight` | $a>1$, $n>2$, $Q_0$ noncyclic, $[I:U]=n$. |
| `aLarge_nMore_slack` | $a>1$, $n>2$, $Q_0$ noncyclic, $[I:U]>n$, $a<n$ and $a\lambda_0^2\le n$. |

The two elementary rows also obey the cyclic-subgroup and verbal
cuts of §2 and the fixed-space identity of §7. For $a>1$, the
inequality $[I:U]\ge n$ in §9 makes the last two rows exhaustive
at $n>2$. Neither the $m=4$ complement $E_C=A\langle w\rangle$
nor the parity epimorphism of §12 is asserted for the elementary
rows. In particular the §13 filtration proof is **not** being
applied to a section without proving that its fixed spaces transport.
The unsplit Lean leaf remains open.
