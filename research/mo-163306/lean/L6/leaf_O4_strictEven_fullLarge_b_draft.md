# L6b — upper central supplements and the intrinsic even subgroup

**Partial, not a proof of the whole leaf.** In the L5 saturated cell I get
two possible classes, bounds on the exponent and module length, and
additional exclusions in both classes. In particular the case with
class strictly greater than the module length is reduced to a one-step
gap with an extra primitive cyclic quotient on **every** line. The
maximal augmentation length is excluded at every $k$. The exhaustive residual
rows are in §8.

## 1. Inputs and notation

Use `leaf_O4_strictEven_fullLarge` in `Skeleton.lean` (minimum witness,
`Branch 1 1`, $b=s=1$, plane, `strictEven`, $2a=e\ge16$, $k\ge4$).
Discard the reviewed $k=4$ case. I use L3 `leaf_O4_strictEven_draft`
§§1–3,7, L4b `leaf_O4_strictEven_fullLarge_draft` §1 and the **reviewed**
L5 Γ and Γ_J arguments, not L3 §9. Here are the inputs to identify
the marks and the precise comparison being used.

* $D=M\cap N,\ P=MN,\ M/D=C_2^2,\ N/D=C_4$. Let $tD$ generate $N/D$.
  "Even" means belonging to $M\langle t^2\rangle$. An involution is
  necessarily even by the quotient $P/M=C_4$.
* $H,J$ are the CD tops of $M,N$ and $B=Z(H), C=Z(J)$ their CD bottoms.
  $J$ is also the CD top of each line $G_v$ over $N$. Write
  $F=H\cap D,\ L=J\cap D,\ X=H\cap J,\ T=B\cap D,\ T_0=B\cap J,$
  $C_0=C\cap D$. All these subgroups are normal in $P$.
  $D=FL,\ M=DB=HL,\ H=FB,\ J=LC,\ N_{\rm ev}=FJ=D\langle t^2\rangle$.
  In particular $P=NB$; each line is $G_v=N\langle b_v\rangle$ with
  $b_v\in B-T$ a lift of $v\in B/T-\{0\}$. Every line has an
  involution outside $N$ (CASETREE F4).
* $B$ is abelian, $C_P(B)=H$, $U=Z(M)=B\cap C$ and $W=Z(N)$ are elementary,
  $[T_0:U]=k$, and $B^2,[B,L]\le T_0$. In fact $[B,C]\le U$ by
  normality; both factors centralize $U$, so $B^2$ centralizes $C$.
  $Q=M/H=L/X$ has a central elementary subgroup $XC_0/X$ with
  quotient $A=L/(XC_0)$ of order $k$ acting faithfully on $T_0$, with
  fixed subgroup $U$. This is faithfulness on $T_0$, not on $T_0/U$.
  Every $g\in M-H$ has $[B:C_B(g)]\ge4$ by the strict CD inequality.
* Put $c=\operatorname{cl}(N)=\operatorname{cl}(M)$,
  $\ell=\min\{i:[B,{}_iL]=1\}$. Subgroup commutators are left-normed.
  Since $[B,M]=[B,L]$ and $C_B(L)=U$, the bound $\ell\ge3$ follows
  from L3 §3: otherwise $[B,M]\le U$ for the supplement $B$.
  Also $\ell\le c$. Write $\Delta_Y$ for the integral augmentation
  ideal on $B$ as in L5. For $i\ge2$ we have
  $\Delta_J^i b=\Delta_L^i b$ because $C$ sends $B$ by differences
  into $U$ and kills $T_0$ by differences, while $L$ sends $B$ into
  $T_0$ and fixes $U$. The actions of $D,M,L$ on $B$ coincide.
* L5 A0 gives
  $\gamma_r(M)=\gamma_r(D)\Delta_L^{r-1}B$ and
  $\gamma_r(P)=\gamma_r(N)\Delta_N^{r-1}B$.
  All remaining cases are saturated:
  $\gamma_c(G_v)>\gamma_c(N)$ on every line. A nontrivial common
  rule value in the kernels and the same actual subgroup obtained by a
  possibly different rule in every line contradict minimality by F13.
  In particular the rule on a line may use $J$, but not assume $N$
  is marked by the isomorphisms.

## 2. Upper-central supplement cut (uniform)

Let $Z_i(Y)$ be the upper central series, $Z_0(Y)=1$. Define

$$
p=\min\{i:DZ_i(M)=M\}.
$$

Thus $p\le\ell$, since $B\le Z_\ell(M)$. The new restriction is

$$
                     c-1\le p\le\ell\le c.                 \tag{1}
$$

Here are the details, including the reason the comparison works even
when the supplement from the upper centre is not itself abelian.

If $D\trianglelefteq Y$ and $Y=DZ_i(Y)$, then

$$
D\cap Z_i(Y)=Z_i(D),\qquad \gamma_{i+1}(Y)=\gamma_{i+1}(D).
$$

Indeed, for $0\le j\le i$ one has
$\gamma_{j+1}(Y)\le\gamma_{j+1}(D) Z_{i-j}(Y)$, by induction:
commuting the second factor with $Y$ drops one upper step, and
$[\gamma_{j+1}(D),Z_i(Y)]\le Z_{i-j-1}(Y)$ by
$[\gamma_d(Y), Z_e(Y)]\le Z_{e-d}(Y)$ with negative indices read
as zero. This last standard inclusion follows by induction on $d$
and the three-subgroup lemma, using $[Z_e(Y),Y]\le Z_{e-1}(Y)$.
The same induction starting at $Z_i(D)$ shows
$[Z_i(D),{}_iY]=1$: at stage $j$ the part from $D$ lies in
$\gamma_{j+1}(D)\cap Z_{i-j}(D)$, the error lies in $Z_{i-j}(Y)$,
and the same two bounds apply. The reverse inclusion follows by
restriction of the iterated commutators to $D$.

Consequently $[M:Z_p(M)]=[D:Z_p(D)]$. But

$$
[D:Z_p(D)]\le [D:D\cap Z_p(N)]\le[N:Z_p(N)]=[M:Z_p(M)] .
$$

Thus $N=DZ_p(N)$ as well and

$$
S:=Z_p(M)\cap D=Z_p(N)\cap D=Z_p(D),\qquad
\gamma_{p+1}(M)=\gamma_{p+1}(D)=\gamma_{p+1}(N).
\tag{2}
$$

Now $[Z_p(M),D]\le S$, and
$[Z_p(M),Z_p(N)]\le S$ by normality of the two upper centres in $P$
and $M\cap N=D$. Hence $[Z_p(M),N]\le S$. As $B\le M=DZ_p(M)$,

$$
[B,N]\le N'\,S,\qquad
\Delta_N^{p+1}B=[ [B,N],{}_pN]\le\gamma_{p+2}(N).
$$

This proves $\gamma_{p+2}(P)=\gamma_{p+2}(N)$ by A0. If $p+2\le c$
we have the forbidden Γ case. This proves (1). In particular:

* If $c=\ell+1$ then $p=\ell$ and (2) gives
  $\gamma_c(M)=\gamma_c(N)=\gamma_c(D)\ne1$.
* If $c=\ell$ and $p=c-1$ we have the very same equality.
* For either class, $\gamma_{c+2}(P)=1$. If $p=c-1$ then even
  $\gamma_{c+1}(P)=1$, so the saturation is an increase in the
  order of the last term, not in class.

The proof of (1) only requires the two kernel isomorphism and
normality assumptions, $M=DB$ with $B$ abelian normal, and Γ.

## 3. Exponent cut for the acting group

For $gH\in Q$ of order $2^d$, $d\ge2$, one has

$$
                  4^{d-1}\le [T_0:C_{T_0}(g)]\le k.       \tag{3}
$$

In particular $A$ is **not cyclic**, and for $k=8$ the entire $Q$
has exponent at most four. This is a bound on the acting group, not
the earlier noncyclicity of the module $T_0/U$.

Write $B$ additively and put $V_i=(g^{2^i}-1)B$.
The fixed-index bound gives $|V_{d-1}|\ge4$. Inversion on $V_{d-1}$
is the action of $g^{2^{d-1}}$, a square automorphism. Hence
$V_{d-1}$ is not cyclic: a square of an odd unit is $1$ modulo $4$.
Its involution space thus has dimension at least two, is $g$-stable,
and lies in every $V_i$, $i\le d-1$. The operator $g-1$ is nilpotent
on this space since $g$ has 2-power order. For $1\le i<d-1$,
$1+g^{2^i}$ therefore has kernel of dimension at least two on that
space (it is $(g-1)^{2^i}$ there). Since
$V_{i+1}=(1+g^{2^i})V_i$, it follows that $|V_1|\ge4^{d-1}$.
The point specific to this leaf is

$$
V_1=(g-1)(2+(g-1))B\le (g-1)T_0,
$$

as $2B,[B,M]\le T_0$. This proves (3). A generator of cyclic
$A$ of order $2^m=k$ would have a lift with $d\ge m$, contrary to
$2m-2>m$ for $m\ge3$.

## 4. The intrinsic even subgroup test

Write

$$
K_D=\gamma_c(D),\quad K_M=\gamma_c(M),\quad K_N=\gamma_c(N),\qquad
E_v=G_v\cap M\langle t^2\rangle=FJ\langle b_v\rangle.
$$

Use $E_v$ for calculations only; it has not been assumed intrinsic.
We have

$$
\gamma_c(FJ)=K_D,\qquad
\gamma_c(E_v)=K_D A_v\le K_M,\qquad
A_v=\Delta_L^{c-1}b_v.                                    \tag{4}
$$

Indeed $FJ=D\langle t^2\rangle$, and the simple commutator of weight
$c$ in $N$ is multilinear on the abelianization with values in
$\gamma_c(N)$: collecting a product in one slot only adds errors in
$\gamma_{c+1}(N)=1$. As $K_N\le W$ is elementary, a slot $t^2$
gives the identity. This proves the first equality, even if $t^2$
does not belong to $J$. For the second use L5 A0, then
$\Delta_{FJ}^{c-1} b_v=\Delta_J^{c-1} b_v=\Delta_L^{c-1}b_v$ since
$F$ acts trivially on $B$ and $c\ge3$. The products $K_D A_v$ are
independent of lifts and generate $K_M$ by A0 on $M$.

For an abstract group $Y$ with CD top $H_Y$ define the subgroup

$$
V(Y)=H_Y\{x\in Y:x^2\in Y'Y^4\}
    =\{x\in Y:x^2\in Y'Y^4 H_Y^2\}.                          \tag{5}
$$

Here powers signify subgroups generated by powers. Both formulas
are just inverse images under the homomorphism
$x\mapsto x^2\bmod Y'Y^4$; more precisely the second takes the
inverse image of the image of $H_Y$. This rule is intrinsic.
For $G=G_v$, we have $V(N)\le V(G)\le E_v$ by $H_G=H_N=J$,
$G'G^4\le M$ and $J^2\le D$. Also $V(G)$ contains an exterior
involution. Hence

$$
\gamma_c(V(N))\le V_v^*:=\gamma_c(V(G_v))\le K_D A_v,
\qquad K_D V_v^*=K_D A_v.                                  \tag{6}
$$

For the last equality choose the exterior involution $x=b_v y$
with $y\in FJ$. Modulo $K_D$ the values $[x,j_1,\ldots,j_{c-1}]$
agree with the corresponding values using $b_v$ for $j_i\in J$.
To justify this comparison, in $E_v/K_D$ the simple
weight-$c$ commutator is multilinear because
$\gamma_c(E_v)=K_D A_v$ and $A_v\le U$ is central in $E_v$
($c\ge\ell$, $J$ even). The $y$ terms lie in $K_D$ by (4).
These simple commutators generate $A_v$ modulo $K_D$, as $J$ and $L$
give the same length-$c-1$ operators on $b_v$ and longer words
vanish. Both $x$ and $J$ are in $V(G_v)$.

**First closure.** Suppose $K_M=K_D$. Then $K_N=K_D$ by orders
and inclusion. If $V_v^*=K_D$ on even one line, (6) and equality
of line orders for the rule give equality on all lines. This
descends by $\gamma_c$ on the kernels and $\gamma_c(V(-))$ on the
lines. In particular one may discard the following cells:

* $[G_v:V(G_v)]=2$ on one line, equivalently $F\le V(G_v)$ there:
  $J$ and an exterior involution already belong to $V(G_v)$.
* Even without that containment, $\gamma_c(V(N))=K_D$ or
  $\gamma_c(V(G_v))=K_D$ for any $v$.

Thus in the remaining common-$K_D$ cell, **each** line admits a
homomorphism $G_v\to C_4$ even on $J$ and odd on some $f_v\in F$.
Indeed the parity maps of such homomorphisms (including zero)
cut out (5): a binary functional on the subgroup of doubles of
$G_v^{\rm ab}/4G_v^{\rm ab}$ lifts to a $C_4$ character by choosing
coefficients on the cyclic order-four factors. The displayed
character and the ambient quotient character have independent
parities. Also $|K_D:\gamma_c(V(G_v))|\ge2$.

**Weak-direction cut, even without kernel equality.** Put

$$
a_v=[K_D A_v:K_D],\qquad d_0=[K_D:\gamma_c(V(N))].
$$

Then

$$
                    \max_v a_v\le d_0\min_v a_v.             \tag{7}
$$

By (6), $|V_v^*|=a_v |V_v^*\cap K_D|$, with the last factor
between $|\gamma_c(V(N))|$ and $|K_D|$; the left hand order is
constant. Thus if $K_D=1$ or $\gamma_c(V(N))=K_D$, and
$K_M>K_D$, no weak direction $A_v\le K_D$ is possible. More
generally, when $[G_v:V(G_v)]=2$ (the index is constant), (4)
forces all $a_v$ equal regardless of $d_0$. A weak direction
then gives $K_M=K_D$, already excluded. If $b_v\in D Z_{c-1}(M)$,
the subgroup $\langle D,b_v\rangle$ has $\gamma_c=K_D$ by the
same upper-centre argument as in §2 (or directly by multilinearity
in $M$). Thus a weak direction also occurs whenever
$Z_{c-1}(M)$ has nontrivial projection to $M/D$.

**Higher cyclic quotient cut.** There is another way of recovering
$E_v$, not requiring that $V(G_v)$ fill it. Let $q\ge2$ be any
power of two, and put $K_q=J N'N^{2q}$. Suppose

$$
            F^q\le K_q,\qquad t^q\notin K_q .               \tag{7a}
$$

Then $E_v$ is intrinsic on every line. Indeed set
$V_q(Y)=\{x:x^q\in H_Y Y'Y^{2q}\}$. On $N$ this is exactly
$FJ$, by passing to the abelian quotient and using (7a).
For $G=G_v$ the denominator is

$$
           J G'G^{2q}=K_q\langle[b_v,t]\rangle\le N .
$$

To see this, $K_q$ is normal, $b_v$ centralizes $F$,
normalizes $J$, and commutes with $[b_v,t]\in T$.
The latter commutator is central modulo $K_q$, as $N'\le K_q$,
and $b_v^2\in J$. After killing it, the quotient is abelian of
exponent dividing $2q$, proving the formula. The map
$v\mapsto[b_v,t]K_q$ is additive on $B/T$ by the same commutation
and $[T,t]\le N'$. Thus $t^q K_q$, a nonzero involution, cannot
generate the same subgroup as the image on **all three**
directions. On at least one line $V_q(G_v)$ is exactly $E_v$,
since adjoining $b_v$ adds no $q$-th power. The rule contains
$E_v$ on every line, so line isomorphisms force equality throughout.

Accordingly the first closure, the constant-$a_v$ conclusion, and
the tests in §5 that use $F\le V(G_v)$ all work under (7a), using
$V_q$ in place of $V$. Equivalently, a single test suffices:
on the abelianization of $Q=N/J$ of exponent $2q\ge4$, test
whether the kernel of the $q$-th power map pulls back to $FJ$.
Indeed (7a) forces the cyclic factors of order at least $2q$ to
consist of just one factor, whose parity is the even character.
If that factor has larger order, increasing $q$ to half the
exponent leaves this parity unchanged.

More generally take any isomorphism-invariant subgroup rule $S(J)$
with $J^q\le S(J)\le J$. Put $K=N'N^{2q}S(J)$. It suffices that

$$
          F^q\le K,\qquad t^q\notin K[B,J].                  \tag{7b}
$$

Use the inverse image of the $q$-torsion modulo
$G'G^{2q}S(J)$ in the line. This subgroup contains $FJ$ and an
exterior involution, hence $E_v$. To show it is proper on at
least one line, work modulo the larger normal subgroup $K[B,J]$
of $P$ (here $K$ is normal since $J,N$ are normal and $S(J)$
is characteristic in $J$). The line denominator is contained in
$K[B,J]\langle[b_v,t]\rangle$: as above, the latter quotient
is abelian of exponent dividing $2q$, since $b_v^{2q}\in J^q$.
Now the same additive map argument applies to $[b_v,t]$ modulo
$K[B,J]$. For clarity, these commutators have square trivial
in the quotient because $[b_v^2,t]\in N'$ and $B$ is abelian.
This proves the sufficiency of (7b). For instance the test works
at $q=2$ if all involutions of $J$ are in $D$, $F$ has exponent
dividing four and $F^2\le J$: choose $S(J)$ generated by its
squares and involutions, so $K[B,J]\le D$.

## 5. Further cuts, including the Γ_J cell

For $r=\ell$ write

$$
K_r=\gamma_r(M),\quad
Y=[N,{}_{r-1}J],\quad A_r=\Delta_L^{r-1}B .
$$

**Silent-lift cut.** Suppose $A_r\le Y$; this is automatic if
some exterior lift is silent in L5 Γ_J. Conversely $A_r\le Y$
also works when no actual lift is silent. By A0 and A1,

$$
\gamma_r(N)=K_r=\gamma_r(D)Y,\qquad
[G_v,{}_{r-1}J]=Y\quad\text{for all }v.                     \tag{8}
$$

Indeed $\gamma_r(M)=\gamma_r(D) A_r\le\gamma_r(N)$, giving equality
by orders, and $Y\le\gamma_r(N)$. A1 uses the $N$-stability of $Y$
and $\Delta_J^{r-1}b_v=\Delta_L^{r-1}b_v$. Now
$\gamma_r(E_v)\le K_r$ by A0 on $FJ\langle b_v\rangle$:
the old factor is in $\gamma_r(N)$ and the new one is in $A_r$.
Hence the intrinsic line rule

$$
              \gamma_r(V(G_v)) [G_v,{}_{r-1}J]
$$

is contained in $K_r$. If $\gamma_r(D)\le\gamma_r(V(G_v))Y$
on even one line it equals $K_r$ everywhere and gives descent.
This includes $F\le V(G_v)$, or $\gamma_r(D)\le Y$, or
$\gamma_r(D)\le\gamma_r(V(N))Y$. In particular a silent lift and
$\operatorname{cl}(D)<\ell$ are incompatible. The rule avoids the
odd operator entirely instead of claiming that its words die.

**Top-term absorption, including nonsilent directions.** For
$2\le s\le r-1$, set $Y_M=\gamma_s(H)$ and $Y_N=\gamma_s(J)$.
Suppose

$$
                       Y_M\le\gamma_r(N)Y_N.                 \tag{9}
$$

We have $A_r\le\gamma_{r-1}(J)\le Y_N$, since $[B,L]\le T_0\le J$.
Therefore $K_rY_M\le\gamma_r(N)Y_N$ and by kernel isomorphism
these are equal to a nontrivial $K^*$. The line rule
$\gamma_r(V(G_v))Y_N$ is contained in $K^*$ by the same A0
calculation on $E_v$. It suffices that on one line
$\gamma_r(D)Y_M\le\gamma_r(V(G_v))Y_N$: this gives equality and
descent. For example, **$Y_M\le\gamma_r(D)Y_N$ and $F\le V(G_v)$**
suffice, without a silent-lift assumption. All products here are
of normal subgroups. Equality of the kernel rules places the common
value in $D$; in particular (9) does not assume a kernel map fixes
either $H$ or $J$.

**When $K_D=1$ at arbitrary class.** In this case $r=c=\ell$,
and both top subgroups have class exactly $c-1$. More precisely

$$
    1<K_M\le Y_N=\gamma_{c-1}(J)\le W,\qquad K_M\le R,
    \qquad \gamma_c(V(G_v))=A_v\ne1
$$

on each line. Indeed $K_M=\Delta_L^{c-1}B\le\gamma_{c-1}(J)$
as above. Also $Y_M=\gamma_{c-1}(H)=\gamma_{c-1}(F)$ is central
in $D$ by $K_D=1$ and centralizes $B$, hence lies in $U$.
Now transport gives $Y_N\le W$, and (6) gives the last assertion
since the directions generate $K_M$. Thus every direction lands
inside the fixed intrinsic subgroup $Y_N$ of its line. Moreover
$Y=[N,{}_{c-1}J]\le Y_N\cap K_N$ and $K_M\not\le Y$ by (8).
These conclusions do not assume $E_v$ or $N$ intrinsic.

## 6. The entire maximal augmentation-length cell is impossible

Set $m=\log_2 k\ge3$. I claim

$$
        \Delta_L^{m-1}(T_0/U)=0,\qquad \ell\le m+1.           \tag{10}
$$

The proof first produces a silent direction from a graded commutator
calculation, then controls the extra odd operator. It allows $T>T_0$.

### 6.1. A binary bracket fact

Let $\lambda_1,\ldots,\lambda_{n-1}$ be nonzero binary linear forms
on a common vector space. The space of forms $\theta$ such that
$\lambda_1\otimes\cdots\otimes\lambda_{n-1}\otimes\theta$ vanishes
on every associative Lie bracket of $n$ vectors has dimension at most
one. The same holds with the variable form at the first position.

Indeed, for $n=1$ the space is zero. If the space has dimension at
least two, choose two independent $\theta$ in it both different from
$\lambda_1$ (a binary plane has three nonzero members). For each,
choose $x$ with $\lambda_1(x)=1,\theta(x)=0$. Test on $[x,W]=xW-Wx$
for an arbitrary bracket $W$ of length $n-1$. This removes the
first fixed letter, leaving both independent forms in the shorter
annihilator, contrary to induction. Reverse the order for the
first-position assertion.

Here is how the fact will be used. In a chain of invariant abelian
sections on which each group difference drops one step, a product
of $n$ differences on the degree-$n$ section is the composition
of the successive degree-one maps. A group commutator of weight
$n$ gives the same degree-$n$ action as the associative bracket
of the differences, by induction from
$[g,h]-1=g^{-1}h^{-1}((g-1)(h-1)-(h-1)(g-1))$.
The prefactor changes only higher degrees. Use left actions or
inverse conjugations throughout. When the intervening sections
are binary lines, evaluating a bracket between a chosen starting
vector and a final scalar functional thus pairs it with the tensor
of the successive characters (in reverse order if composing on
the left). These characters factor through the elementary
abelianization of the acting group, since products of two differences
drop two steps. This argument does not require the original module
to be elementary abelian.

### 6.2. The uniserial chain and the silent direction

Write $B$ additively. Put $E_i=U+\Delta_L^i T_0$ for $i\ge0$.
All $E_i$ are $P$-stable. Modulo $U$ the chain drops strictly until
zero, since the action is nilpotent. As $\Delta_L B\le T_0$ and
$L$ fixes $U$, we have $\ell\le m+2$. Suppose $E_{m-1}>U$;
this includes $\ell=m+2$, since then $\Delta_L^m T_0\ne0$.
All $m$ drops
from $E_0=T_0$ to $E_m=U$ have index two.

In particular every element of $E_i-E_{i+1}$ generates $E_i/U$
under $L$: modulo $U$ its generated submodule plus
$\Delta_L(E_i/U)$ is the whole module, so the quotient by that
submodule equals its own augmentation image and is zero. Thus the
only invariant subgroups modulo $U$ are the chain terms; in particular
the fixed subgroup on $T_0/U$ is $E_{m-1}/U$. Also
$2T_0\le E_2$, since $T_0/U$ is noncyclic by L3 §7. Hence
$2B\le E_1$: indeed $2B\le T_0$ and $\Delta_L(2B)\le2T_0\le E_2$;
the difference from $E_0/E_1$ to $E_1/E_2$ is nonzero for some
element of $L$.

For $0\le i\le m-2$ denote by $\lambda_i$ the nonzero character of
$A$ from $E_i/E_{i+1}$ to $E_{i+1}/E_{i+2}$. At the last step
we have a nonzero map $\lambda_{m-1}:A\to U$ giving the differences
on a lift of the generator of $E_{m-1}/U$. The group $A$ has order
$2^m$ and thus class at most $m-1$ (the abelian case is immediate;
otherwise its abelianization has order at least four). So its
weight-$m$ brackets act trivially. Projecting the last map by all
binary functionals on $U$, §6.1 shows that its image has dimension
one. Write

$$
            [E_{m-1},L]=\Delta_L^m T_0=\langle y\rangle .
$$

Here $y$ is a central involution of $P$ by normality. In particular
$\ell$ is $m+1$ or $m+2$. Put $j=m+2-\ell\in\{0,1\}$, a local
bit unrelated to the projection index. In both cases

$$
        U+[B,L]=E_j,\qquad 2B\le E_{j+1},\qquad
        \Delta_L^{\ell-1}B=\langle y\rangle .
$$

Indeed if $[B,L]$ meets $E_0-E_1$, it generates $E_0$ over $U$,
so $\ell=m+2$ and we already have $2B\le E_1$. Otherwise the
first equality follows from $T_0\le B$, and $\ell=m+1$ since
$\Delta_L^m T_0=\langle y\rangle$. Here
$\Delta_L(2B)\le2E_1\le E_3$ by $2T_0\le E_2$, so
$2B\le E_2$ by the nonzero character on $E_1/E_2$.

Now **every** commutator of weight $\ell-1$ in $L$ acts trivially on
$B$: its differences
lie in that one line by the augmentation inclusion, and the
fixed-index bound forbids a nontrivial action of rank one.

For $b\in B$ let $\mu_b$ be the character of $L$ given by
$(g-1)b\bmod E_{j+1}$ on $E_j/E_{j+1}$. Apply §6.1 again, this time
starting on $B/E_j$ at the chosen $b$ and ending in $\langle y\rangle$,
with fixed letters $\lambda_j,\ldots,\lambda_{m-1}$ (identify the
last image with the binary field). The space of possible $\mu_b$
has dimension at most one. It is nonzero by $U+[B,L]=E_j$. Its kernel

$$
                B_*=\{b\in B:[b,L]\le E_{j+1}\}
$$

is therefore a $P$-normal subgroup of index two in $B$. It contains
an exterior $b_0$ since $[B:T]=4$. This lift is silent:
$\Delta_L^{\ell-1} b_0=0$ by the chain. By (8) the common nontrivial
kernel term $K=\gamma_\ell(M)=\gamma_\ell(N)$ contains $y$.

### 6.3. The odd action on the bottom of the chain

First $[U,P]\le K$. Here are the transport details to ensure this
does not assume the isomorphisms preserve the marks. We have
$2B\le E_{j+1}=U+[E_j,M]$ and $E_j=U+[B,M]$. For a kernel isomorphism
$f:M\to N$, $S=f(E_j)=W[C,N]\le C_0$. If $f(C_0)$ contains an
odd element then $N=(FJ)f(C_0)$, and $f(C_0)$ centralizes $S$
since $C_0$ centralizes $T_0$. Thus
$C^2\le W[S,N]=W[S,F]\le W[C_0,F]$.
Both $C^2$ and $[C_0,F]$ lie in $C_1=C\cap H$, the first by the
elementary pairing with $B$ and the second by normality.
Intersecting gives $C^2\le (W\cap H)[C_0,F]$.
Now $W\cap H=U\cap W$ because $H$ centralizes $B$ and $P=BN$.
Applying $f$ to the last bound puts every square of $f(C_0)$
in $WN'\le D$, impossible for an odd element.

Consequently $f(C_0)\le FJ$. Take $u\in U-W$ and
$z=[u,t]\in U\cap W$ nontrivial as in L4b §1. Then
$p_*=f^{-1}(u)\in B-U$ centralizes $C_0$ because $FJ$ fixes $U$.
In fact $C_B(C_0)=T_0$: it contains $T_0$ and the strict CD bound for
$HC_0>H$ gives $[B:C_B(C_0)]>[HC_0:H]=2a/k=[B:T_0]/2$.
Now $[p_*,M]=f^{-1}(\langle z\rangle)\le U$ puts $p_*$ in
$E_{m-1}-U$ by the fixed subgroup calculation. Hence $f(y)=z$.
Since $f(K)=K$, this gives $[U,P]=\langle z\rangle\le K$.

I claim $[E_{m-1},P]\le K$. Work on $T_0/(K\cap U)$; the last
section $U/(K\cap U)$ is fixed by $P$, and the earlier line
sections are unchanged. The acting group

$$
            \Pi=P/HC,\qquad |\Pi|=2k=2^{m+1}
$$

uses $C_P(T_0)=HC$; $A$ identifies with $HJ/HC$, of index two.
Indeed $[P:H]=8a$ and $[HC:H]=[C:C_1]=4a/k$.
If the claim fails the last difference map, projected to a
nonzero scalar, is the nontrivial character trivial on $A$:
the old last image $\langle y\rangle$ is killed. Every earlier
character remains nonzero on $A$. It follows that a weight-$m$
commutator acts nontrivially. Explicitly, for the first $m-1$
letters in chain order choose elements of $A$ on which the respective
characters are one, and choose an odd element for the last letter.
Bracket the first letter with the bracket of the remaining letters,
recursively. Of the two terms at each step, the one putting this
$A$-element last in action order gives zero; the other strips off
its matching character and yields one at the end.

Thus $\Pi$ has class $m$, so $[\Pi:\Pi']=4$ and all subsequent
lower-central drops are of order two. Its abelianization is
elementary (a cyclic abelianization of a finite 2-group makes the
group cyclic). Consequently $A/\Pi'$ has order two. Choose
$g\in A-\Pi'$. The first two characters for $\Pi$ are nonzero
on $g$ since both restrict nontrivially to $A$. As $m\ge3$,
$(g^2-1)=(g-1)^2+2(g-1)$ induces a nonzero map from $E_0/E_1$
to $E_2/E_3$: the doubling term lands in $E_3$ since
$2E_1\le\Delta_L(2T_0)\le E_3$. Hence $g^2\notin\gamma_3(\Pi)$
by the augmentation inclusion.

But now $\Pi'=\langle g^2\rangle\gamma_3(\Pi)$, so in
$A/\Phi(A)$ the image of $\Pi'$ equals its own commutator with
$\Pi$. Iterating and using nilpotence gives $\Pi'\le\Phi(A)$.
This makes $A$ cyclic, contradicting (3). The claim follows.

### 6.4. Finishing the extremal cell

Modulo $K\cap U$ a $P$-difference sends $E_i$ into $E_{i+1}$
and kills $E_{m-1}$. It remains to start this chain without
assuming $[B,P]\le T_0$. On $B$ put $\alpha=t-1$. For the
silent $b_0\in B_*-T$, all twofold generator differences land
in $E_{j+1}$:

* A first $J$-difference already lands there, and $F$ acts trivially.
* $\alpha b_0\in B_*$ by normality, so a following $J$-difference
  lands in $E_{j+1}$.
* $\alpha^2b_0=(t^2-1)b_0-2\alpha b_0\in E_{j+1}$ since
  $t^2\in FJ$ and $2B\le E_{j+1}$.

The generators $F,J,t$ suffice, since $N$ is finite and a difference
of a product expands into words of positive length in these
differences. The remaining $m-j-1$ differences kill $E_{j+1}$ modulo
$K\cap U$. Thus $\Delta_N^{\ell-1}b_0\le K$, contradicting Γ at
$r=\ell$. This proves $E_{m-1}=U$; as $\Delta_L B\le T_0$,
the length bound in (10) follows.

## 7. Third class with $K_D=1$: a marked quotient and a size cut

Suppose $c=3$ and $\gamma_3(D)=1$. Then necessarily

$$
   a=k\ge32,\quad Q\simeq C_4\times C_2^{m-1},\quad
   |K_M|=|K_N|=8,\quad M'\le B,\quad N'\le C.                \tag{11}
$$

Also $N$ is intrinsic in every line. This restriction uses neither
the uniserial hypothesis nor a bound on $m$.

### 7.1. The square direction

Use $u,w$ in $U-R,W-R$ respectively, where $R=U\cap W=Z(P)$.
Then $z=[u,t]\ne1$ is independent of the odd lift, and
$z_v=[w,b_v]$ gives an injection of $B/T$ onto a plane $Z\le R$,
by the fixed-on-each-line condition in the branch.
By (4) $D$ and $FJ$ have class at most two. Their centres are both
$UW$: for $D$ this is the leaf hypothesis, and for $FJ$ use
$C_P(J)=C$ and $C_C(F)=UW$ (L3 §2). Since those centres are
elementary, the squares of both groups lie in $UW$.

Fix $f:M\to N$ and let $H_0=f^{-1}(FJ)$ and $L_0=L\cap H_0$.
Here $H\le H_0$ and $L_0$ is index two in $L$. Every
$g\in L-L_0$ has $g^2\in wU$: it lies in $UW$, and if in $U$
then $f(g)^2\in W\le D$, impossible. In particular $C_0\le L_0$
because $C^2\le C_1=C\cap H$ and $UW\cap H=U$.
As in §6.3 $p_*=f^{-1}(u)\in T_0-U$, now using $C_0\le L_0$
directly. Write $\zeta=f^{-1}(z)$, so $[p_*,g]=\zeta$.
The centre of $H_0$ is $U\langle p_*\rangle$ by transport, and
its squares and commutators are central elementary. Thus
$h^2\in UW\cap Z(H_0)=U$ for $h\in L_0$ since $w$ moves $B$.
Comparing $(gh)^2$ with $g^2h^2$ in $D$ yields $[g,h]\in U$.
Also $[L_0,L_0]\le U$ by the same intersection. As
$[F,L],F'\le H\cap UW=U$, we have proved

$$
D'\le U,\qquad Q=L/X\text{ abelian},\qquad
Q^2=\langle wX\rangle,\qquad L_0/X=\Omega_1 Q .
$$

In particular $Q\simeq C_4\times C_2^{\log_2(a)-1}$, and $FJ/J$
is the involution subgroup of $N/J$. Thus $H_0$ is intrinsic in
$M$, and $[Z(H_0),M]=\langle\zeta\rangle$ is $P$-normal; hence
$\zeta\in R$.

The even subgroup $E_v$ is intrinsic in $G_v$ in this case.
In $G_v/J$ the only potential extra commutator is $d_v=[b_v,t]J$
since $b_v$ centralizes $F$; it is central, since its lift lies in
$T$ and $N/J$ is abelian. The homomorphism $b\mapsto[b,t]J$
factors through $B/T$. Its three values are all trivial or all
nontrivial by the derived orders of $G_v/J$. In the latter case
they are distinct, and none equals $t^2J$: otherwise the order of
the square subgroup $\langle d_v,t^2J\rangle$ varies. Since
$b_v^2\in T_0$, the elements of square one in $G_v/J$ are exactly
$E_v/J$: an odd element there has square $t^2J$ or $t^2J\,d_v$.

### 7.2. Third terms and squares on the even groups

Write $B$ additively and let $E=T_0/U$, elementary because
$T_0\le D$ and $B\cap UW=U$. For $i\in L$ let
$\lambda_i:E\to U$ be its difference on $T_0$, and let
$\mu_i:B/T\to E$ be its difference on $B$ modulo $U$.
These maps are well defined since $[T,L]\le D'\le U$.
Put $\rho(b)=2b\bmod U$; this also factors through $B/T$.
For $h\in L_0$,

$$
       \mu_h(v)=m_h(v)p_*,\qquad \rho(v)\in\langle p_*\rangle
$$

modulo $U$, by $H_0$ having class at most two. Here $m_h$ is a
binary character on $B/T$. Fix $g\in L-L_0$ and set
$q_v=\mu_g(v)+\rho(v)$ in $E$. On this plane of inputs,

$$
       \lambda_g(q_v)=z_v,\qquad
       \lambda_h(q_v)=m_h(v)\zeta .                         \tag{12}
$$

The first equality is $g^2-1=(g-1)^2+2(g-1)$ and $g^2\in wU$.
For the second commute the differences for $g,h$ on $B$
($Q$ is abelian) and use $\lambda_h(p_*)=0$.
At least one $m_h$ is nonzero: otherwise all $q_v$ are fixed by
$L_0$, so lie in the line $Z(H_0)/U$ since $H$ fixes $B$, contrary
to the first equality of (12).

By (4) $\gamma_3(E_v)$ is spanned by the $\lambda_i\mu_j(v)$.
If some $m_h(v)\ne0$ this is $\langle z_v,\zeta\rangle$; if all
$m_h(v)=0$, it is the single line generated by
$z_v+\lambda_g\rho(v)$. In the latter case **$\rho(v)=0$**:
$q_v$ is fixed by $L_0$ by (12), hence lies in $\langle p_*\rangle$
modulo $U$, and $z_v=\zeta$. If $\rho(v)\ne0$ then
$\mu_g(v)=0$ too, so $\gamma_3(E_v)=1$, impossible by equal
orders and a direction with nonzero $m_h$. Consequently this
last case has third term $\langle z_v\rangle$.
If $\zeta\in Z$, the direction $z_v=\zeta$ has rank one, forcing
all $m_h$ to vanish on both other directions and hence identically.
Thus $\zeta\notin Z$. By (12) the $m_h$ separate the three
directions and

$$
 \gamma_3(E_v)=\langle z_v,\zeta\rangle,\qquad
 K_M=Z+\langle\zeta\rangle,\qquad K_N=f(Z)+\langle z\rangle.
$$

In fact $\rho=0$. The subgroup $\Phi(E_v)$ is generated by
$\Phi(FJ)\le UW$, $2b_v\in U+\langle p_*\rangle$ and
$[b_v,FJ]$, whose elements are in $T_0$ and, modulo $U$, in the
span of $p_*,\mu_g(v)$. These factors commute. Consequently its
square subgroup is generated by $2(g-1)b_v=\lambda_g\rho(v)$.
An index-two kernel of a nonzero $\rho$ would separate the three
lines by this intrinsic statistic. Thus $B^2\le U$.
Now $\Phi(H)=\Phi(F)B^2\le U$, so $\Phi(J)\le W$. Since
$g^2\in\Phi(J)\cap(wU)$ this gives

$$
                           N=C_{G_v}(\Phi(J)).
$$

Indeed every exterior direction moves $w$ and fixes $R$. Finally
$M'=D'[B,L]\le B$, hence $N'\le C$ by transport.

### 7.3. The size cut

Take $t=f(g)$, so $t^2=f(w)r$ for some $r\in W$. Therefore
$[t^2,N]=f(Z)$, disjoint from $\langle z\rangle$.
Since $T\le B\cap N$ and $N'\le C$, $[T,t]\le B\cap C=U$.
Consequently $[T,t^2]\le\langle z\rangle$ by doubling the difference
on $B$ (the image of $t-1$ on $T$ is elementary). Thus $t^2$
centralizes $T$.

If $a>k$, then $[T:T_0]=a/k>1$ and $C_C(T)=C_1 W$. Indeed
$C_1W$ is fixed, has index $2a/k$ in $C$, and the strict CD
bound for $JT>J$ gives fixed index greater than $a/k$.
As $C_P(T_0)=HC$, $C_J(T_0)=XC$, so
$C_J(T)=X C_C(T)=XW$. But $t^2\in FJ$ and $F$ fixes $T$;
this would put $t^2$ in $FXW\le D$. This proves $a=k$.

### 7.4. The odd operator needs two new dimensions

Now $T=T_0$, and $C/C_1$ has basis $wC_1,c_*C_1$ for any
$c_*\in C-C_0$, since $C_0=C_1W$. In fact we can arrange
$t^2=f_0 c_*$ with $f_0\in F$, since $t^2$ centralizes $T_0$
and $C_P(T_0)=HC$. The two maps on $B/T$ given by
$Y_v=[b_v,t^2]=[b_v,c_*]$ and $Y_v+z_v$ are injective:
each $b_v$ acts on $C$ with fixed index at least four by strict
CD in $G_v$, and fixes $C_1$ of index four.

The subgroup $Z(E_v)=U$ is intrinsic on a line: first centralize
$w$ to get inside $FJ$, then take the fixed part of $UW$. Thus
$[Z(E_v),G_v]=\langle z\rangle$ is intrinsic as well. We must
have $z\ne\zeta$, or the common kernel rule $[Z(H_0),M]$ and its
counterpart $[Z(FJ),N]$ descend. More precisely $H_0$ is the
preimage of $\Omega_1(M/H)$ and $FJ$ that of $\Omega_1(N/J)$.
Since $\gamma_3(E_v)=\langle z_v,\zeta\rangle$ is also intrinsic,
$z$ cannot be in $K_M=Z+\langle\zeta\rangle$: any element there
other than $0,\zeta$ belongs to exactly one of the three planes.

Write $\alpha=t-1$ on $B$. Since $\alpha T\le U$ and $t^2$ fixes
$T$, we have $\alpha T\le R$. Put

$$
\nu_v=\alpha b_v\bmod U\in E,\qquad
\pi:E\to R/\langle z\rangle,\qquad x\mapsto\alpha x\bmod z .
$$

These are linear and well defined. Let $S\le E$ be the three-space
spanned by $p_*,q_v$; the independence follows from (12) and
$\zeta\notin Z$. Recall $\rho=0$. For $i\in L$, $[i,t]\in C_0$
because $N'\le C$; write its class modulo $C_1$ as $w^{\sigma_i}$.
Compare the actions of $it$ and $ti$ on $B$. Their discrepancy is
the action difference of $w^{\sigma_i}$ evaluated on a conjugate
of $b_v$ (which has unchanged class modulo $T$). Expanding both
products and working modulo $z$ gives, for $h\in L_0$,

$$
\begin{split}
\lambda_h\nu_v&=m_h(v)\pi(p_*)+\sigma_h z_v,\\
\lambda_g\nu_v&=\pi(q_v)+\sigma_g z_v,\qquad
Y_v=\pi(\nu_v).
\end{split}                                                   \tag{13}
$$

Indeed $2\alpha b_v=\alpha(2b_v)\in\langle z\rangle$ gives the last
identity. Here $\lambda_i$ takes values in $J'\cap U\le R$.

Suppose $\nu_v\in S$ for one nonzero $v$, say
$\nu_v=a_v' p_*+q_x$ (use $q_0=0$). For every $h$ with
$m_h(v)=0$, the first equation yields
$m_h(x)\zeta=\sigma_h z_v$ modulo $z$. Thus $m_h(x)=0$.
The $m_h$ fill the dual of the input plane, so $x=0$ or $v$.
In particular $\nu_v\in\langle p_*,q_v\rangle$.

This last membership is an **intrinsic line test**:

$$
                  G_v'\le N'E_v'U .
$$

Indeed $G_v$ is generated by $FJ,t,b_v$, so the only remaining
commutator generator is $\alpha b_v$; the three subgroups on the
right are normal in the line. Also $E_v'U/U=\langle p_*,q_v\rangle$
since $[FJ,FJ]\le U$ (use $D'\le U$ and $[C,F]\le C_1\cap UW$),
and $N'\le C$ meets $B$ inside $U$. We already recovered $N$
intrinsically. Therefore membership holds for all $v$. By linearity
$\nu_v=a_v' p_*+e_0 q_v$ with a single bit $e_0$ (a linear map
on a binary plane preserving each line is scalar).
Now (13) gives

$$
  m_h(v)(e_0\zeta+\pi(p_*))=\sigma_h z_v.
$$

Every $m_h$ has a nonzero kernel vector, so $\sigma_h=0$ for
all $h\in L_0$, and $\pi(p_*)=e_0\zeta$. Then
$\pi(q_v)=a_v'\zeta+(e_0+\sigma_g) z_v$ and
$Y_v=e_0(e_0+\sigma_g)z_v$ modulo $z$. Thus one of the two
injections above has image of order at most two, impossible.
We conclude

$$
          \dim(S+\nu(B/T))=5,\qquad m\ge5.
$$

This proves (11). In addition $z\in J'$. Otherwise let $A_1$
be the kernel of $h\mapsto(m_h,\sigma_h)$ on $L_0/(XC_0)$.
This is a linear map: $A$ acts by differences into $U$ on $T_0$,
so $A$ is elementary, and the second character factors because
$[X,t]\le C_1$ and $[C_0,t]\le C_1$ (the latter quotient has
order two). Thus $[A:A_1]\le16$. Equations (12)–(13) show its
preimage fixes lifts in $T_0$ of the whole five-space: the possible
errors in $\langle z\rangle$ are in $J'$ and hence trivial.
But the CD inequality $[T_0:C_{T_0}(A_1)]\ge |A_1|$ forces
$[C_{T_0}(A_1):U]\le[A:A_1]$. This inequality follows by enlarging
$HC$ by the preimage of $A_1$ in the optimal pair $(HC,T_0)$.

### 7.5. Separation of the terminal planes

In this case

$$
              Z\cap K_N=1,\qquad |R|\ge32,\qquad
              |P|\ge 2^{31}.                               \tag{14}
$$

First $Z=[B,\Phi(M)]$. In fact $\Phi(M)$ is generated by
$\Phi(D)\le UW$, $B^2\le U$ and $[B,D]\le B$, and includes
$g^2\in wU$. Thus $f(Z)=[C,\Phi(N)]$ is intrinsic in every
line by §7.2. So is the individual direction
$\langle z_v\rangle=[\Phi(J),G_v]$.
If any $z_v$ belongs to $f(Z)$, all do, whence $Z=f(Z)$,
a forbidden descent by the kernel rule $[K_Y,\Phi(Y)]$ with
$K_Y$ here denoting the CD bottom, and the preceding line rule.
Thus $Z\cap f(Z)=1$. Likewise a nontrivial intersection of $Z$
with the intrinsic $K_N$ would imply $Z\le K_N$; two planes
$Z,f(Z)$ in the three-space $K_N$ must meet, impossible.

Also $K_N\le R$: the plane $f(Z)=[t^2,N]$ equals $[t^2,C]$
by transport and $[w,M]=[w,B]$, and is in $W\cap C_1=R$ by
$t^2\in FJ$. Thus $Z K_N\le R$ has order 32. Finally
$|X|\ge |T_0 C_1|=k^2|U|$ by $T_0\cap C_1=U$,
and $|P|=16|D|=32a^2|X|$ since $[F:X]=a$ and $[D:F]=2a$.
Use $a=k\ge32$ and $|U|=2|R|$ to obtain (14).

### 7.6. Which centre hyperplanes can transport

Despite $N$ being intrinsic on every line, **no** kernel isomorphism
$f:M\to N$ can send $R$ to $R$ in this case. In fact

$$
 [C_1,F]\not\le R,\quad z,\zeta\in H'\cap J',\qquad
 |H'|=|J'|\ge16,\qquad [C_1,t^2]\ne1 .
$$

To see this, $C_1W=C_0$ has index two in $C$. The inverse image
$f^{-1}(C_1W)$ therefore contains an exterior vector $b\in B-T$;
since $f^{-1}(W)=U\le T$, choose $b$ with $f(b)\in C_1$.
Some $h\in L_0$ then has $[b,h]\in p_*U$ by (12) and the
full span of the $m_h$. Thus $[f(b),f(h)]\in uW$ is outside $W$
and belongs to $[C_1,F]\le H'$ because $f(h)\in FJ$ and $J$
centralizes $C$. But $H'\le U$ and $f(H')=J'\le R$, proving
the nontransport statement. Commuting this element of $H'-R$
with $t$ gives $z\in H'$, and $\zeta=f^{-1}(z)\in H'$ since
$z\in J'$ by §7.4. Also $J'$ contains $Z,\zeta,z$, independent
as subspaces of dimensions two, one and one. Finally
$[f(b),t^2]=f([b,w])\ne1$. This last element lies in $H'$
as well since $t^2=f_0 c_*$.

## 8. Exhaustive disposition

The following rows are disjoint after the tests above. They still
require $k\ge8$, saturated S, (1), (3), (7), (10), and failure of the
applicable §4–5 descent tests. In the table $A_\ell$ denotes the
**whole** module term, whereas $A_v$ denotes a direction at weight $c$.

| Remaining row | Necessary conditions beyond S |
|---|---|
| I | $c=\ell+1,\ p=\ell,\ K_M=K_N=K_D\ne1$; all $V_v^*<K_D$, both parity characters of §4 on every line. |
| II | $c=\ell,\ K_M=K_D$; $p=c-1$ or $c$, same strict $V_v^*$ and parity conditions. |
| III | $c=\ell,\ K_M>K_D,\ A_\ell\le Y$; $p=c,\ K_M=K_N,\ \gamma_c(D)\not\le V_v^*Y$ on every line. In particular $K_D\ne1$ and both parity characters are required. |
| IV | $c=\ell,\ K_M>K_D,\ A_\ell\not\le Y$; $p=c$, no silent lift, and (7); if $[G_v:V(G_v)]=2$ all three $a_v$ are equal and strictly greater than one, and $Z_{c-1}(M)\le D$. |

In III and IV the strict comparison uses containment of $K_D$ in
$K_M$; it does **not** assert that $K_M$ and $K_N$ are comparable.
In I–III condition (7b), including (7a), must fail for every
applicable rule and $q$; in IV its success
would force the same additional conclusions as index two for $V$.
In IV with $c=3$ and $K_D=1$, impose (11) and the full §7 tests.
One may split I or II further by $A_\ell\le Y$ to apply (8).
The upper-centre argument does not prove $p<c$; the even-subgroup
argument does not establish that $V(G_v)$ fills $E_v$. These are
genuine gaps, not presumed identifications of subgroups by line maps.

## 9. GAP checks (4.16.1)

The accompanying scripts check local identities, not the existence
of a marking satisfying the entire leaf.

* `fullLarge_b_upper.g`: order 32 and a timed sample at 64. For
  $i=\ell$ the counters were `[33770,22455,1752,17545,3259,0]`
  (228.6 s CPU; time cutoff before the 128 sample). The second counter
  has equal upper-centre orders, the third proper upper centres, and
  3,259 had different $(i+1)$-st terms of $P,N$. The $(i+2)$-nd
  terms agreed throughout; they were trivial in this sample.
* `fullLarge_b_norm.g`: six qualifying small actions at order 64,
  followed by four cyclic binary Jordan actions of orders 4 through
  32. All ten passed the noncyclic last-image and norm bounds;
  eight had equality in the bound for $(g-1)(2B+(g-1)B)$.
* `fullLarge_b_even.g`: 507 choices of the even normal subgroup $J$
  with a cyclic-four quotient at orders 16 and 32; 454 had intrinsic
  index two. The elementary terminal comparison had 24 checks, three
  with nontrivial old term. Two larger controls use a pair of binary
  Jordan blocks of size four with a common cyclic-four operator,
  times a dihedral group of order 32, optionally times $C_4$.
  The triples $([G:V(G)],|\gamma_4(V(G))|,|\gamma_4(G)|)$ were
  $(2,2,4)$ on all lines without the extra cyclic factor and
  $(4,2,4)$ on all lines with it. Thus the criterion using the
  actual recovered term can be stronger than the index test.
* `fullLarge_b_chain.g`: the projected associative bracket tests for
  binary dimension two and lengths 3–7 used 9, 27, 81, 243, 729
  prefixes, and dimension three at lengths 3–4 used 49, 343.
  Both head and tail nullities were at most one. For SmallGroups
  of orders 16 through 128 with abelianization of order four the
  final subgroup check tested 540 choices, 180 with a square
  outside the third term; all 180 generated the maximal subgroup.
* `fullLarge_b_quot.g`: for $q=2,4,8$ take $N/J$ of type
  $(2q,q,2)$ with an extra involution shearing the first generator
  by any element of order dividing two and fixing the other factors.
  For each $q$ all 64 ordered pairs of shear values were tested
  with their sum forming the third direction. In all 43 constant
  index profiles the recovered subgroup had index two on every line.
* `fullLarge_b_three.g`: among 105 binary profiles for the two
  independent input directions and a nonzero $m$-family, all 24
  constant profiles have $\zeta$ off the plane and full character
  span. Extensions of $C_4\times C_2^2$ by a single involution
  with commutator $1,t^2,f_1,f_1 f_2$ had triples (derived order,
  Frattini order, number killed by two) $(1,2,16),(2,2,24),(2,4,16),
  (2,4,16)$ respectively, as in the quotient argument.
  The additional binary check of (13) on the dependent-space
  alternative gave 16 compatible assignments and 96 scalar
  identities, with no failure.
