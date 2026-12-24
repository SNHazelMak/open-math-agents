# L9 — O4.strictEven.fullLarge: simultaneous exchange of the two hyperplanes

**Partial, not a whole-leaf proof.** There is a uniform obstruction
to the bad mates of L7. In I–III a bad isomorphism has to move *both*
the cyclic parity and the marked kernel, and the two transported
characters are independent already on $F$. This forces a swap of
commutator subgroups (§2), not just a rank inequality on characters.
In particular **class $c+1$ of $P$ is impossible in I–III and IVa**.
In I–III, **$\dim R=3$ is impossible if either $z\notin Z$ or
$r_R=3$** (§§3a–b). In IVb class $c+1$ forces every line map to
preserve $N$ (§4).
The disposition table at the end retains the unresolved alternatives.

## 1. Hypotheses and accepted inputs

Assume precisely `leaf_O4_strictEven_fullLarge` in `Skeleton.lean`:
a least witness, `Branch 1 1`, plane, $b=s=1$, strict even,
$2a=e\ge16$, $k\ge4$. All L-numbered references below are relative
to `lean/` and refer to the draft and accompanying review of this leaf
unless specified otherwise. Use L3 `leaf_O4_strictEven_draft.md`
§§1–3,7–8, L4b §1 and the $k=4$ exclusion, L5 Γ, L6b §§2–6,
and L7 §§1–7, with the following notational recap:

* $D=M\cap N$, $H,J$ the CD tops of $M,N$, $B=Z(H),C=Z(J)$,
  $F=H\cap D$, $L=J\cap D$, $X=H\cap J$, $C_1=C\cap H$,
  $T=B\cap D$, $T_0=B\cap J$. The groups in this list are normal in
  $P$; $B$ is abelian and centralizes $F$. The CD top and bottom of
  **every** line are $J,C$. We have $D=FL$, $M=BD$, $P=BN$,
  $J=L C$, $H=FB$, $B\cap C=U=Z(M)$ and $[T_0:U]=k\ge8$.
* $W=Z(N)$, $R=Z(P)=Z(G_v)=U\cap W$; these centres are elementary,
  $U=R\langle u\rangle$, $W=R\langle w\rangle$ with both indices two.
  Write $z=[u,t]\ne1$ for $tD$ generating $N/D=C_4$, and
  $z_v=[w,b_v]$ for $b_vT=v\ne0$ in $B/T=C_2^2$. The latter are the
  three nonzero elements of a plane in $R$.
* Fix a line $G=G_v=N\langle b_v\rangle$. Its two characters are
  $\alpha,\beta:G\to\mathbb F_2$, with kernels $E=FJ\langle b_v\rangle$
  (even) and $N$. They are the commutator characters of $u,w$,
  respectively, with values in $\langle z\rangle,\langle z_v\rangle$.
  $\alpha$ lifts to $C_4$ by $P/M$; $\beta$ does not, by an exterior
  involution (CASETREE F4). In particular $\alpha+\beta$ does not
  lift. Their common kernel is $FJ$. Write $B_v=G\cap B=T\langle b_v\rangle$.
* $c=\operatorname{cl}(M)=\operatorname{cl}(N)\ge3$, $K_D=\gamma_c(D)$,
  $K_M=\gamma_c(M)$, $K_N=\gamma_c(N)$. Put $Y=[N,{}_{c-1}J]$,
  $A_v=\Delta_L^{c-1}b_v$, in the additive module notation of L5,
  and
  $$
    X_v=[B_v,{}_{c-1}G],\qquad
    \Lambda_v=[G,{}_{c-1}J].
  $$
  The commutators are left-normed. We use the adjoining formulas of
  L5 A0/A1 and L6b (4):
  $$
   \gamma_c(G)=K_N X_v>K_N,\quad
   \gamma_c(FJ)=K_D,\quad
   \gamma_c(E)=K_D A_v,\quad
   \Lambda_v=Y A_v .
  $$
  For the last equality, $[B_v,{}_{c-1}J]$ is the product of the
  contribution from $T\le N$ (already in $Y$) and the one from $b_v$,
  using $\Delta_J^{c-1}b_v=\Delta_L^{c-1}b_v$; this uses $c\ge3$.
  In particular $\gamma_c(E)\Lambda_v=K_D\Lambda_v$. The subgroup
  $\Lambda_v$ is intrinsic in the line; $Y$ need not be.

The minor repairs of the L7 review are harmless here: the rank estimate
(20a) uses $[T_0:U]=k$ from L3 §1 and L6b §1, and
$[C:W]=[C:U]=4a=2[N:J]$ by L3 §1, $[U:R]=[W:R]$ and $e=2a$.
The argument below does not need the full independence lemma of L7.
The L8 transvection exclusion (`cosci/c5L8/test2`, L2 and corrected
T2) still applies: no kernel isomorphism can carry $R$ onto itself.
We do not use pointwise persistence of an arrow, Lemma FF or the
unproved escape-index statement.

## 2. Exchange lemma

Let $G$ be any finite group, $B_*\trianglelefteq G$ abelian,
$F_*\le C_G(B_*)$, $r\ge2$. Suppose two binary characters
$\xi,\eta$ map $F_*$ jointly onto $\mathbb F_2^2$. Put
$D_*=\ker\xi\cap\ker\eta$. Assume a normal subgroup $K_*$ contains
both $\gamma_r(\ker\xi)$ and $\gamma_r(\ker\eta)$ but **not**
$\gamma_r(G)$. Then

$$
 B_*\le D_*,\qquad
 [B_*,{}_{r-1}G]=[B_*,{}_{r-1}D_*]\le\gamma_r(D_*)\le K_* . \tag{24}
$$

Indeed $G=F_*D_*$, so the actions of $D_*$ and $G$ on $B_*$ are
identical. For $b\in B_*$ choose $f\in F_*$ with
$\xi(f)=\xi(b)$ and $\eta(f)=0$. Thus $bf\in\ker\xi$ and
$f\in\ker\eta$. Modulo $K_*$, both $bf$ and $f$ have trivial
$(r-1)$-fold commutators against $D_*$. This implies the same for $b$:
in any ambient group the sets $Z_0=1$,
$Z_{i+1}=\{x:[x,D_*]\le Z_i\}$ are subgroups, by induction using
normality when $D_*$ is normal (as it is here, also in the quotient).
This proves $[B_*,{}_{r-1}G]\le K_*$. If $B_*$ escapes either kernel,
say $\ker\xi$, then $G=(\ker\xi)B_*$, and L5 A0 gives
$\gamma_r(G)=\gamma_r(\ker\xi)[B_*,{}_{r-1}G]\le K_*$, impossible.
This proves (24), including the stronger containment in $\gamma_r(D_*)$.

There is a useful second assertion. Suppose $N\trianglelefteq G$ has
index two, $F_*\le N$, $G=NB_*$. For $A=\ker\xi,\ker\eta$ or $D_*$
one has

$$
 \gamma_r(A)=\gamma_r(A\cap N)[B_*,{}_{r-1}G].                \tag{25}
$$

Indeed $A=(A\cap N)B_*$ by (24), and $A$ induces the full $G$-action
on $B_*$. Apply A0 in $A$. No assumption of multilinearity in $G$ is
necessary.

**One-character variant.** Still suppose $G=NB_*$ with $N,B_*$
normal, $B_*$ abelian, $F_*\le N\cap C_G(B_*)$. If $A$ is normal
and $AF_*=G$, then
$$
            \gamma_r(G)=\gamma_r(N)\gamma_r(A).             \tag{25a}
$$
Indeed $N=(N\cap A)F_*$, so the action on $B_*$ of $N\cap A$
is the full action of $G$. Write $b=af$ with $a\in A$, $f\in F_*$
for each $b\in B_*$. Modulo $\gamma_r(N)\gamma_r(A)$, both $a,f$
have trivial $(r-1)$-fold commutators against $N\cap A$. As in (24)
so does $b$, and (25a) follows from A0. In particular, whenever
$\gamma_r(G)>\gamma_r(N)$, a maximal subgroup $A$ of index two
with $\gamma_r(A)\le\gamma_r(N)$ **must contain $F_*$**.

More generally (25a) holds with **any** verbal subgroup $V$ in place
of $\gamma_r$. Use the additive word expansion of L7 §3: for fixed
$n_j\in N$ the correction from inserting $b\in B_*$ just after
$n_i$ in the $i$-th argument is determined by $b$ and the actions
of the $n_j$ on $B_*$. Choose representatives $n'_j\in N\cap A$
with those same actions. Choose $f\in F_*$ with $fb\in A$.
Replace $n'_i$ by $n'_i f$, which again does not change its action.
The word value with $b$ inserted now belongs to $V(A)$; the
uncorrected value belongs to $V(N)$. Thus each correction belongs
to $V(N)V(A)$, proving the claim by additivity in the $B_*$-letters.

## 3. I–III: the two transported characters cannot share an axis

Here $K_M=K_N=K\ne1$, with $K\le R$. We have
$$
  K=\gamma_c(N)=\gamma_c(E)\Lambda_v=K_D\Lambda_v,\qquad
  \Lambda_v\le K.                                           \tag{26}
$$
In I–II this follows from $K_D=K$ and $A_v\le K_M$; in III use
$K=K_DY$ and $A_v\le Y$ (L6b (8)). In particular there is no
need to assume $\gamma_c(E)=K$ in III.

In fact any $K$-preserving line map must preserve $E$ and $FJ$:
both transported characters kill $F$ by (25a) and kill $J$ by
intrinsic transport, and only $\alpha$ lifts among the three
nonzero characters on $G/FJ$. On a target with $z_v\ne z$ such
a map must preserve $N$ too, by L7 §4.

For **each** target $G$ there is a line isomorphism from some source
which takes $K$ to $K^*\ne K$. Otherwise compose the maps to that target
and their inverses to get $K$-preserving line maps, and quotient by $K$
using the kernel rule $\gamma_c$ (L7 §4). Transport the source marks
with a star, so $\alpha^*,\beta^*$ have kernels $E^*,N^*$, and
$u^*,w^*\in C$. Then

$$
 K^*=\gamma_c(N^*)=\gamma_c(E^*)\Lambda_v,\qquad
 \Lambda_v\le K^*,\qquad K^*\le R.
$$

Both characters are nonzero on $F$. Otherwise the corresponding kernel
contains $FJ$ (both kill $J$), whence $K_D\Lambda_v\le K^*$, contrary
to (26) and equal orders. They are **independent** on $F$: if their
restrictions coincide, their sum is a nonzero nonliftable character
on $G/FJ$, hence is $\beta$ or $\alpha+\beta$. In particular exactly
one of the two characters takes value one on $b_v$. Let $A$ be the
kernel of the one taking value zero there. Because $AF=G$ and $F$
centralizes $B_v$, all length-$(c-1)$ iterated commutators of $b_v$
against $G$ lie in $\gamma_c(A)\le K^*$. If the character of $A$
is nonzero on $T$, one must also handle elements of $T$; here is
the general argument avoiding any restriction on $T$. For every
$b\in B_v-T$ exactly one character vanishes there, and its kernel
together with $F$ still generates $G$. Thus the same conclusion
holds for **all** exterior $b$. They generate $B_v$, so $X_v\le K^*$.
But the other kernel $A'$ misses $b_v$, hence $G=A'B_v$ and
$\gamma_c(G)=\gamma_c(A')X_v\le K^*$, impossible by strict growth
and $|K^*|=|K|$.

Apply (24)–(25) with $F_*=F,B_*=B_v,r=c$ and these transported
characters. Put $D^*=E^*\cap N^*$ (a transported copy of $FJ$,
not of $D$). Then

$$
\begin{split}
 &B_v\le D^*,\qquad X_v\le\gamma_c(D^*)\le K^*\le R,\\
 &\gamma_c(G)=K K^*,\qquad
 [K_D:K_D\cap K^*]=[K:K\cap K^*]=[\gamma_c(G):K]=:q>1 .
\end{split}                                                \tag{27}
$$

The product equality follows from $\gamma_c(G)=K X_v$; the first
index equality uses (26) and $\Lambda_v\le K^*$. The second uses
$|K|=|K^*|$. In particular $q$ is independent of the line.
As $K,K^*\le R$, every line has class $c$ and so does $P$ by L5 Γ*.
Also $K_D\le K$ gives the sharper bound

$$
                 q\le [K_D:K_D\cap\Lambda_v].               \tag{28}
$$

By (25) the subgroup $\gamma_c(D^*)$ is the product of $X_v$ and
$\gamma_c(D^*\cap N)$. In particular the new contribution on a line
has to fit inside the transported **old $D$-term**, not just inside
the transported $N$-term. These tests are symmetric under inversion
of the chosen isomorphism.

There is a placement condition not present in the L7 rank test:
$$
                   u^*,w^*\in C_1,\qquad
                   [u^*,F],[w^*,F]\le H'\cap R.             \tag{29}
$$
Indeed $C_C(B_v)=C_1$. To see this, if $a>k$, $T$ enlarges $J$
by a factor $a/k$. The strict CD estimate in $N$ gives
$[C:C_C(T)]>a/k$, while $C_1W$ is fixed and has index $2a/k$.
Thus $C_C(T)=C_1W$; the exterior generator moves $w$ and fixes $C_1$.
If $a=k$, then $[C:C_1]=4$, so the strict estimate in $G$ for
$J\langle b_v\rangle$ gives the result directly. Now use $B_v\le D^*$
and $C_1\le F$. Both output lines in (29) are nontrivial.

In particular the two replacements work as orbit-two involutions
**in the ambient $P$**, since $P=BN$ and $C_1$ centralizes $B$.
Their two characters on $F$ factor through $F/(XT)$, of order $k$:
$X\le J$ and $T\le B$. One is liftable even on $F$; for the other
we assert nonliftability only on $G$. On the common kernel of these
two characters in $F$ the $c$-term after adjoining $L$ has index
at least $q$ in $K_D$: indeed that subgroup times $L$ is contained in
$D\cap D^*$. Thus (27) is also a test internal to $D$.

## 3a. An intrinsic label subspace and the rank-three obstruction

For a group $A$ write $D_2(A)$ for the subgroup generated by the
$[x,A]$ of order two. Such $x$ have conjugacy class of size two,
and $[x,A]$ is central by normality. We do not assume the converse
for arbitrary elements of class size two. All the generators needed
in (29) satisfy the order-two condition.

Suppose $A\trianglelefteq P$ and $m(A)=|A||Z(A)|$, where $m$ is
the maximum CD measure. Then **every abelian normal subgroup $B_0$
of $P$ centralizes $D_2(A)$**. To prove this, let $[x,A]=\langle d\rangle$
have order two. If $d\in B_0$ there is nothing to prove. Otherwise
in the image modulo $B_0$ the centralizer of the image of $x$ pulls
back in $A$ to exactly $C_A(x)$. For $b\in B_0$, $x^b$ has the same
image, so $C_A(x^b)\le C_A(x)$ and equality holds by orders. Write
$L_*=C_A(x)$. The CD estimate gives
$[C_A(L_*):Z(A)]\le2$, so $C_A(L_*)=\langle x,Z(A)\rangle$,
and $x^b$ belongs to the same noncentral coset as $x$.
Hence $d^b=d$. This proof uses the index of the centralizer, not a
bound on the number of abstract character labels.

Apply this to $J$ (its own weight with $C$ already equals $m(N)$,
and $m(J)\le m(N)$). It gives $D_2(J)\le C_1$ since $C_P(B)=H$.
Define
$$
 S_*=D_2(H)\cap U,\quad S=S_*\cap R,\quad
 V_*=D_2(J)\cap W=D_2(J)\cap R .
$$
The last equality uses $W\cap H=R$. Every kernel map $f$ carries
$S_*$ onto $V_*$, and $V_*$ is intrinsic on all lines. In particular
$S_*=V_*\ne1$ is impossible by descent. Every bad map
$\psi:G_i\to G_j$ as in §3 sends
$$
                        L_i=\langle z,z_i\rangle
                        \quad\text{into }S .
$$
Indeed its transported elements lie in $C_1$ by (29), have nontrivial
commutators with $F$ and centralize $B$, so their commutator lines
on $H=FB$ are exactly the transported labels. The inverse map is
bad too. On the three indices the undirected graph of bad maps is
connected: any two indices in different $K$-preserving equivalence
classes have such a map, and there are at least two classes.

Now let $Z=\langle z_1,z_2\rangle$ and suppose $\dim R=3$,
$z\notin Z$. Then the $L_i$ are three different planes, exactly the
planes through $z$ in $R$. Thus $\dim S\ge2$, but $S=R$ would give
$S_*=V_*=R$ by dimensions. Hence $S$ is a plane, and every bad map
interchanges the source plane and the target copy of $S$, in the
precise sense
$$
            \psi(L_i)=S,\qquad \psi(S)=L_j .
$$
If $z\in S$, exactly one index has $L_i=S$, a property preserved
along each edge, impossible. Hence $z\notin S$. If $S_*\not\le R$,
normality of $S_*$ in $P$ puts $z=[u,t]$ in $S$, again impossible.
Thus $S_*=S$ and $V_*$ is a different plane. It cannot equal any
$L_i$, since a bad map out of that source preserves $V_*$ and
takes $L_i$ to $S$. Thus $z\notin V_*$. The three intersections
$L_i\cap V_*$ are the three different lines in $V_*$ (the pairwise
intersection of the $L_i$ is $\langle z\rangle$). Exactly one equals
$S\cap V_*$. This property too is invariant along each edge, by the
two displayed equalities and $\psi(V_*)=V_*$. This contradicts
connectivity.

## 3b. When the restricted character rank is three

In I–III suppose $r_R=3$ in the notation of L7 §5. Take the
transported pair of §3 on one target and call its elements $h_1,h_2$,
with output labels $d,e'$ respectively. These elements of $C_1$ have
the same commutator maps on $N$ as on $P$ up to extension trivially
over $B$, so they give orbit-two generators on **every** line.
Together with $u,w$ they span the intrinsic orbit-two space of
involutions on each line modulo $R$: the four characters are
independent by restriction first to $F$, then to $t,b_v$, and the
upper bound is $1+r_R$ by L7 §5. The four independent characters
have labels
$$
                            z,\ z_v,\ d,\ e'.
$$
The orbit-two elements modulo $R$ are exactly the nonzero sums
within each equal-label block: the rank of a sum of the commutator
maps equals the dimension of the span of its selected labels by
independence. In particular the multiplicity profile of the four
labels is intrinsic (a block of size $s$ contributes $2^s-1$ nonzero
classes with that output). Also the span of all the labels is
intrinsic.

Every bad map takes the source pair $u,w$ to orbit-two elements
whose characters are independent on $F$ in the target. Thus the
two target outputs, as an unordered pair with multiplicities, are
exactly $d,e'$: both must involve $h_1$ or $h_2$, and neither
coordinate can be missing from both elements. Applying this to
a bad map out of a source with $z_v\ne z$ gives $d\ne e'$; then
doing so for every source shows $z\notin Z$. Since some $z_v$
avoids both $d,e'$, constancy of the multiplicity profile gives
$d,e'\notin Z$ too. In particular §3a gives $\dim R\ge4$.

Here are further restrictions, writing labels additively:

* If $z=d$ or $z=e'$, say $z=d$, then
  $\dim\langle Z,z,e'\rangle=4$. Otherwise $\langle z,e'\rangle$
  meets $Z$ in just one line, and the ranks of the three label
  spans differ. The repeated label $z$ is fixed by all line maps.
* If the three fixed labels are distinct, they are independent.
  Indeed the rank of their span $Q$ could only drop to two, so
  $z=d+e'$. A bad map interchanges the source pair of labels
  $\{z,z_i\}$ with the fixed pair $\{d,e'\}$ in the target and
  vice versa, by the inverse-map argument. The relation would
  imply $z+z_j\in\{d,e'\}$ on its target, forcing $z_j\in\{d,e'\}$,
  impossible. Now $\dim(Q\cap Z)\ne1$ by constancy of the label
  rank. Hence either $\dim(Q+Z)=5$, or $Z\le Q$. In the latter
  case $Z$ is the kernel in $Q$ of the functional taking value
  one on all three fixed labels, so its three nonzero vectors
  are precisely $z+d,z+e',d+e'$. A bad map out of the index
  $z_i=d+e'$ must land on one of the other two indices, and
  conversely: the unique relation in that source uses both
  fixed-pair labels, and the other two relations use both
  source-pair labels. This star is **not** ruled out by the
  connectedness test alone.

## 4. The relative test in IV

Here $c=\ell$, $Y=[N,{}_{c-1}J]$ and $A_\ell\not\le Y$. The common
order of $\Lambda_v$ shows that $r_0=[\Lambda_v:Y]>1$ on every line:
if it were one the $A_v$ together with the contribution from $T\le N$
would put $A_\ell$ inside $Y$.

On a line admitting an isomorphism from another line moving $N$,
write $N^*$ for the image and $Y^*=[N^*,{}_{c-1}J]$. Then
$$
 \Lambda_v=Y Y^*,\qquad [Y:Y\cap Y^*]=r_0.                   \tag{30}
$$
This is because $N N^*=G$, the factors are normal, and $|Y|=|Y^*|$.
If $\beta^*$ is nonzero on $F$, then $N=F(N\cap N^*)$ and hence
$$
 r_0\ \le\
 [[F,{}_{c-1}J]:[F,{}_{c-1}J]\cap\gamma_c(J)]
 \ \le\ [K_D:\gamma_c(J)].                                  \tag{31}
$$
In fact $Y=[F,{}_{c-1}J][N\cap N^*,{}_{c-1}J]$; the second factor
lies in $Y^*$, as does $\gamma_c(J)$. Both $[F,{}_{c-1}J]$ and
$\gamma_c(J)$ lie in $\gamma_c(FJ)=K_D$, giving the second bound.
If instead $\beta^*$ kills $F$, it kills
$FJ$ and can only be $\alpha+\beta$ since it is nonliftable and
$N^*\ne N$. Then $w^*\in C_C(F)=UW$ and $z_v=z$ (L7 §4).

### A law test in all five rows

Now suppose **some** line isomorphism moves $N$. On every target
there is then a line isomorphism moving $N$ (otherwise compose
through a target on which all maps preserve it). On a target with
$z_v\ne z$ choose such a map. Necessarily $\beta^*(F)\ne0$.
**Then $M,N$, all lines and $P$ satisfy exactly the same group
identities.** Indeed for a word trivial on $N$, it is also trivial
on $N^*\simeq N$, hence on $G$ by the verbal form of (25a).
All lines are isomorphic and their verbal subgroups generate the
one on $P$ by L7 §3. The converse follows from containment.
In particular $\operatorname{cl}(P)=c$ (already (25a) at $c+1$)
and $\exp(P)=\exp(N)$. Thus $K_M,K_N\le\gamma_c(P)\le R$.

Put $K_N^*=\gamma_c(N^*)$; we also have
$$
 \gamma_c(G)=K_N K_N^*,\qquad
 K_N^*\le C\cap(K_N B_v)=K_N U\le UW.
$$
The equality is (25a) with $A=N^*$; the inclusion uses
$K_N^*\le Z(N^*)=\langle R,w^*\rangle\le C$ and
$\gamma_c(G)=K_N X_v$. Since $w^*$ does not centralize $F$,
it lies outside $UW$. Therefore $K_N^*\le R$, independently
recovering $K_N\le R$ by transport.

The very same argument on this chosen map works for every nontrivial
verbal subgroup $V(N)$: simultaneously
$$
 V(G)=V(N)V(N^*),\qquad V(N)\ne V(N^*),\qquad
 V(N)\le Z(N)\ \Longrightarrow\ V(N),V(M)\le R .
$$
Use (25a) in its verbal form and L7 (15). In the central case
$V(N^*)\le C\cap(V(N)B_v)\le UW$ because $G=NB_v$, so again
$V(N^*)\le R$ and transport gives $V(N)\le R$. Then $V(G)\le R$,
which holds on every line by isomorphism; their verbal subgroups
generate $V(P)$ by L7 §3. Hence $V(M)\le R$ too. In particular
these simultaneous tests apply also in I–III, where the required
map exists on every target.

### Consequences in IV

Thus in IVa, where there are bad maps on all lines, **class $c+1$
is excluded and (31) is compulsory**. If the two transported
characters are nonzero on $F$ for a bad map, the independence
argument and (24) still give $X_v\le\gamma_c(D^*)\le K^*\le R$;
here one needs only $\gamma_c(E^*)\le K^*$, which holds in IVa.
Otherwise, on a target with $z_v\ne z$, the liftable character must
kill $F$, hence must equal $\alpha$. Such a map preserves the even
subgroup. It follows that $K_D\Lambda_v=\gamma_c(E)\Lambda_v
\le K^*\cap K$, since $\Lambda_v\le K$ on all lines in IVa.
This forces $[K:K_D\Lambda_v]\ge2$ on such a target.

In IVb failure of (31) or any law of $N$ failing on $P$ implies that all line maps
**must preserve $N$**. This does not give descent by $K_N$,
since $K_M\ne K_N$. In particular the $K_D=1$ case requires
this preservation at every class, not only at class three.

## 5. Local GAP screen

`fullLarge_exchange.g` uses actual normal abelian subgroups in small
2-groups and explicit products of two dihedral groups. It compares
two pairs of maximal subgroups with equal terminal terms within each
pair, but different central terminal terms between pairs. It checks
(24), (25), the product of the two terminal terms and the class cut.
GAP 4.16.1 returned `exchange [ 6346, 6386, 2928, 2928, 96, 0 ]`
(23.2 CPU seconds, timed sampler): 2,928 exchanges, 96 at weight at
least three. No example in the screen had $X_v\cap K\ne1$; the proof
does **not** infer triviality. The label test had 6,204 checks, 2,808
where the original element was moved. The small-group relative sample
was empty in this run, so the script also uses two copies of the
unitriangular group of degree four over the binary field: the five
orders for (30)–(31) were `[64,16,16,4,8]` and `[4,2,2,1,2]` at
relative lengths one and two, with equality in the first bound of
(31). The incidence check tried all 168 linear automorphisms in
dimension three; the 45 allowed pairs of subspaces gave 39 edges
in total, with **no connected graph**. For §3b, after excluding
$z\in Z$ and repeated $d=e'$, the label-profile tests at ranks
three, four and five retained 36, 1,452 and 20,412 triples; among
the distinct-label triples, 24, 72 and 10,920 respectively admitted
connected pair-swap graphs, all in the two stated configurations.
These are local tests, not actual witnesses. The extended (25a)
screen passed on 12,032 choices, including 6,296 pairs with
nontrivial equal-order terms and 96 checks at weight at least
three. It also checked 48,128 verbal
products (squares, fourth powers, second derived subgroups, squares
of derived subgroups), with 6,744 strict increases over the first
factor.

## 6. L7 residual disposition

Keep all L7 §7 requirements in every row, including (20a), the
orbit-two tests and the class-three cuts wherever applicable.
Impose the law and simultaneous verbal tests of §4 on every
row except the all-maps-preserve-$N$ part of IVb.
In rows I–III impose §§3a–b in addition: at centre rank three
$z\in Z$ and $r_R\ge4$; at restricted character rank three impose
the label alternatives of §3b.

| L7 row | L9 disposition |
|---|---|
| I | Open only with the simultaneous exchange (24)–(29) on every line; class $c$ was already required. |
| II | Class $c+1$ excluded; class $c$ open subject to (24)–(29). |
| III | Class $c+1$ excluded; class $c$ open subject to (24)–(29), in particular (28) with $\Lambda_v=Y$. |
| IVa | Class $c+1$ and failure of (31) excluded. Class $c$ open with the alternatives of §4 on every $z_v\ne z$ target. |
| IVb | Open: class $c$ with (31) and moved $N$, or all line maps preserve $N$. The latter includes $K_D=1$; retain the L7 (21)–(23) restrictions at $c=3$. |

The exchange argument does not prove that the two displaced
hyperplanes can be conjugated to the original two, and in IVb even
perfect recovery of $N$ does not transport the unequal kernel terms.
