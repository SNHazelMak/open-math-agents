# L3 O2: building the kernel transport first

## Shape

Use the notation of `../L2/leaf_O2_draft.md`, not the unrelated
order-8192 O2. In a least witness, $P/D=C_4\times C_2^2$; the odd lift
$t\in N$ and two lifts in $M$ generate modulo $D$. The latter act on
$W$ by transvections with independent characters on $W/R$ into one common line $Z\le R$:
the three differences on $W$ have rank one, with distinct kernels, and
the third is the sum of the first two. Here $R=B(P),W=B(N)\le D$.

Write $H=H_P$, $C=Z(H)$, $A=H_D$, $T=Z(A)$, $B=H_M$, $F=H_N$.
The O2 constraints require $HN=P$, $HM=K$, $[H:B]=[H:F]=4$ and
$[H\cap M:B]=2$. Hence $x\in(H\cap M)\setminus B$ acts with rank two
on $K_M=Z(B)$: a smaller rank would extend a CD-optimal pair past $B$.
The action on $W$ instead has rank at most one. A kernel isomorphism
$\alpha$ must take $B$ to $F$, $K_M$ to $K_N$ and the square of any
preimage of $t$ to $h=t^2\notin D$. For the elementary-base attempts
$A=T$, this forces a nontrivial **square**, not just an isomorphism
of the two CD tops. The reviewed L2 split, with $A/Z(A)$ noncyclic
when nontrivial, already puts a least O2 witness above the nominal
evaluator size cap. I distinguish marked tests from the evaluator's
maximum over unrelated markings.

## Exact transport in R2 and R3

The first three pc presentations have $P/T=\langle m,x,y,t\rangle$ abelian of
type $(2,2,2,4)$, $h=t^2$, $D=T\langle y\rangle$,
$M=D\langle m,x\rangle$, $N=D\langle t\rangle$. The elementary base
has coordinates $a,w_1,w_2,v_1,v_2,u_1,u_2$ followed by a basis of $R$.
Take $\alpha(m,x,y)=(a,y,t)$ and $\alpha(w_1)=h$; in particular
$y^2=w_1$, $\alpha(x^2)=w_1$. This gives the length-two nilpotent
chain in $Q=P/H$, rather than an automorphism of $P$. The formulas
on the remaining generators are in `yes_leaf_O2/marked.g`, which checks
the maps as bijective GAP homomorphisms, not invariant matches.

For all eight markings GAP found $A=T$, $[B:T]=2$ (1–4, 8) or 4 (5–7),
$[H:B]=[H:F]=4$, $[P:H]=4$ (8 for 4), $[P:HM]=2$,
$HN=P$, $W\le D$, $[W:R]=4$ and all three
line fixed-space indices 2. CD verification uses the projection bound
of L2 `leaf_O2_check.g`: a commuting pair projecting to $I,J$ modulo
$T$ has weight at most
$|I||C_T(I)|\cdot|J||C_T(J)|$. If every factor is at most $|T|$,
then the preimages of all equality projections are optimal (pair
each with its fixed space), and their join is the CD top.
The kernels in all eight are class 3; $C_P(N)=Z(N)$ and the
$P/N$-action on $N^{ab}$ is faithful. None is a witness.

| file in `yes_leaf_O2` | order | $d(P)$ | evaluator | marked score | order of $N'$ | orders of $G_i'$ | involutions in $G_i\setminus N$ |
|---|---:|---:|---:|---:|---:|---|---|
| `cand_1.g` | 32768 | 5 | 71.07143 | 70 | 16 | 64,32,64 | 768,0,0 |
| `cand_2.g` | 65536 | 7 | 10 | 77.5 | 32 | 64,64,128 | 1536,512,0 |
| `cand_3.g` | 16384 | 5 | 87.14286 | 87.14286 | 16 | 64,64,64 | 384,256,256 |
| `cand_4.g` | 262144 | 9 | 10 | 93.57143 | 32 | 128,128,128 | 3072,0,0 |
| `cand_5.g` | 262144 | 8 | 10 | 93.57143 | 64 | 256,256,256 | 0,3072,0 |
| `cand_6.g` | 131072 | 7 | 10 | 78.57143 | 64 | 512,256,256 | 0,1024,0 |
| `cand_7.g` | 131072 | 8 | 10 | 94.64286 | 64 | 256,256,256 | 0,2048,0 |
| `cand_8.g` | 16384 | 5 | 87.14286 | 87.14286 | 16 | 64,64,64 | 384,256,256 |

The installed evaluator did not impose a size cutoff on 1 or 2; it
rejected 2 and 4–7 on rank. The marked numbers use `EvInv`/`EvMatch` directly
on the displayed kernels and lines in order $m,x,mx$ (1–4, 8) or $m,n,mn$
(5–7). To reproduce, in GAP from the candidate directory read
`../../../evolve/evaluate.g`, then `marked.g`, then call `O2L3Check(i);`.

1. $x^2=u_1$ and $[x,t]=aw_1$. The $x$ line adds only one independent
   generator to $N'$ while the other two add two. In the CD top the
   $x$-line has rank-two differences on both $xT$ and $xhT$, and
   even $xh$ cannot be made an involution because $[x,h]=u_2$.
2. Move $x^2$ into a new central coordinate $r$, take $[x,t]=u_1v_2$
   so $[x,h]=r$. Now $xh$ is an involution. But $[m,h]=p$ obstructs
   the same cancellation on $mxhT$; modulo $N'$ its overgroup adds
   both independent commutator directions rather than one.
3. Identify the old $e=p$ and introduce $[x,y]=u_2$, $[y,t]=w_2$.
   This makes all three abelianizations equal and every line has
   exterior involutions; the kernel abelianization is $C_2^4\times C_4^2$.
   However $[x,t]=a$, $[a,t]=u_1$, $[u_1,t]=p$ gives class 4
   and exponent 8 on the last two lines, versus class 3 and exponent
   4 on the first. The CD tops already have derived orders $4,8,8$.
   Here $\dim R=2$, deliberately a nonminimal control for L2 §3b.
4. Lengthen the shift to $x\mapsto y\mapsto b\mapsto t$ with
   $D=T\langle y,b\rangle$ and permute three central axes cyclically.
   Derived orders and all three CD-top derived orders now agree, but
   $x^2=A_2$ cannot be cancelled on $xT$ or $xhT$. The involution-generated
   subgroup has size $16384,8192,8192$ and the last two derived
   centralizers have a $C_4$ in their abelianizations instead of two $C_2$'s.
5. Switch to the R3 plane: $D=T\langle x,y\rangle$, $M=D\langle m,n\rangle$,
   $N=D\langle t\rangle$, $\alpha(m,x,y,n)=(x,y,t,b)$ and $b\in T$.
   The square chain $m^2=V_1,x^2=U_1,y^2=w_2$ leaves only $n$ with
   exterior involutions. The defects in 4 reverse: $\Omega_1$ sizes
   $8192,16384,8192$ and the $C_4$ now occurs on lines 1 and 3.
6. Couple $[m,x]=V_1$ to $m^2$ and $[x,y]=U_1$ to $x^2$ to absorb
   the first square on the mixed cosets. The next square still remains.
   The $U_2$ twist adds an extra independent commutator on line 1;
   the CD-top derived sizes split $8,4,8$.
7. Remove that twist by taking $[m,t]=w_2$, $[n,t]=w_1V_1$. All
   overgroups now have the same derived subgroup and agree on 12 of
   14 invariants. Only $\Omega_1$ sizes ($4096,8192,4096$) and the
   conjugacy class / order distribution differ across the triple.
   The $8,4,8$ split inside the CD tops persists.
8. Return to 3 with $[x,y]=u_1u_2$, $[y,t]=w_1w_2$ and change
   $x^2,y^2,t^2$ by the successive central corrections $z,p,z$.
   This preserves the explicit kernel map. The $x$-line still has
   a $C_4$ in its derived-centralizer abelianization (the product
   $yh$ fixes the new $[x,t]=av_2$ since both actions add $p$).
   The marked pairwise fractions are unchanged at $8,9,13$ out of 14.

**Result:** no witness. Best evaluator score $87.14285714285714$
on `yes_leaf_O2/cand_3.g`, tied by `cand_8.g`. The higher diagnostic
score for `cand_7.g` is not an evaluator result.

## NO-side deductions (informal; build on the reviewed L2 local facts)

### R2, $A=T$: forced involution pattern, and exclusion when $|Q|=4$

Assume this remainder in a least witness. We have $E=[K_M,x]\le R$
by L2 §3b. Take $m\in\alpha^{-1}(T)\setminus T$ an involution and
$a=\alpha(m)\in T\setminus K_N$, so $[a,h]=p=\alpha(z)$ where
$Z=\langle z\rangle$. Choose $w_1\in W$ moved by $m$ and fixed by $x$,
and set $h=\alpha(w_1)\in F\setminus T$, also an involution.
Then $[T,h]=\langle p\rangle\le R$, and $E$ contains $z$ by the
other $W$ direction. Use $Q$, $Q_0$, $f$, $\xi$ from L2 §2.

**No involution in $xT$ or $mxT$.** Otherwise applying $\alpha$
produces an involution in $N$ over $\xi$. For $xT$ use $h$ above;
for $mxT$ replace it throughout this lifting argument by $\alpha(w'_1)$
with $w'_1$ moved by $m$ and fixed by $mx$. Every involution in $N$
is even, hence can be moved into $D$ by multiplying by the chosen
$h$ if needed. The first preimage centralizes the corresponding
element of $W$ by construction (and $T$ is abelian). Thereafter
all preimages in $D$ centralize $W$. Thus adjustment preserves order
two, and preserves the class in $Q$ since $h\in F$. Applying
$\alpha$ repeatedly gives arbitrarily deep $f$-preimages of $\xi$,
impossible because $f$ is bijective on its stable image and
$1\ne\xi\in\ker f$.

In the three isomorphic CD tops $B_i=H\cap G_i$ count involutions
outside the same $F$. The $mT$ coset alone contributes $|T|/2$.
The $xhT$ and $mxhT$ cosets each contribute at most $|T|/2$,
since their actions on $W$ have rank one. Thus both attain that
bound and $mhT$ has none. In particular $xh$ acts with image
$\langle z\rangle$ on $T$, so $E=\langle z,p\rangle$ (rank two on
$K_M$), and $p\ne z$.

**$E$ is intrinsic in all three tops.** Write $u=m,xh,mxh$ respectively,
choosing involutory lifts in those cosets. Then $[T,u]=\langle z\rangle$,
$[T,h]=\langle p\rangle$ with independent characters (restrict to $W$).
Also $[u,h]\notin E$, because otherwise the $uhT$ coset would contain
an involution: $(uh)^2$ could be cancelled by the full rank-two
difference on $T$. As in L2 §3b, $[u,h]\in C$. On $B_i/Z(B_i)$
use $u,h$ and two vectors of $T$ dual to these characters. For a
linear functional on $B_i'=\langle z,p,[u,h]\rangle$ its alternating
form has rank four iff it takes value 1 on both $z,p$, by the
Pfaffian. The two such functionals sum to the unique nonzero
functional killing $E$, recovering $E$ intrinsically. Consequently
$\alpha(E)=E$ is impossible by descent.

**If $|Q|=4$, then $\alpha(E)=E$ anyway.** Put $y=\alpha(x)\in D$,
so $yF=\xi$ generates $Q_0$ and $\alpha(y)$ is odd. As
$\alpha(y^2)\notin T$, $y^2\in T\setminus K_M$ (use $\Phi(M)\le T$
and $K_M=T\cap\alpha^{-1}(T)$). Put $r=[m,y]\in T$;
$m^2=1$ gives $r\in K_M$, and $[r,y]=[m,y^2]=z$.
We have $[C,y]\le[K_N,y]=\alpha(E)\le W\cap C=R$; here
$[K_N,y]=[C,y]$ since $K_N=CW$. If $r\notin C$, write
$r=acw$ with $c\in C$, $w\in W$ since $[T:K_N]=2$. Thus
$[a,y]\in R$. But $\alpha(r)=[a,\alpha(y)]$, and the actions of
$y,\alpha(y)$ commute on $T$ since $N/T$ is abelian. Hence
$[\alpha(r),y]=1$. This gives $r\in C$ by
$C_{K_M}(x)=C$, a contradiction. Therefore $z\in[C,y]\le\alpha(E)$.
Also $p=\alpha(z)\in\alpha(E)$, proving the claimed equality.

### R3, $A=T$: count large elementary abelian subgroups in the CD tops

This appears to exclude the entire elementary-base R3 family, not
just $|Q|=2$. Here $B/T$ and $F/T$ are planes, $B\cap F=T$, and
$H=BF$. In particular $H/T$ is elementary. Write $xT$ for the line
$(F\cap D)/T$. Use $X=x-1$ on $T$; it has rank two and kernel $K_N$
since $T=K_M W$, $C_{K_M}(x)=C$, $K_N=CW$. Put $p=\alpha(z)$;
$[\alpha(T),F]=\langle p\rangle$ since $[T,B]=Z=\langle z\rangle$.

The image of $\alpha(T)$ in $F/T$ cannot contain $xT$ by rank, but
is nonzero: $\Phi(M)\le T$ by L2 §4 ($Q$ elementary), so
$t^2\in\alpha(T)\setminus D$. Thus it is a line $hT$ with an
involutory lift $h=\alpha(w)$ from $w\in W$ since $T=K_M W$.
Put $J=h-1$ on $T$. Then $JT=\langle p\rangle$ (nonzero since
$C_N(T)=T$ by optimality of the pair $(T,T)$ in $N$), and
$\ker J=\alpha(T)\cap T$ by orders. Consequently
$X(\ker J)=\langle p\rangle$: the image lies there by
$[\alpha(T),F]=\langle p\rangle$ and is nonzero by rank.
Here $p$ is central in $H$ because $p\in K_N\le T$ and
$p\in W$; more precisely $X(\ker J)$ is fixed by $B$ as well:
for $b\in B$, $X$ commutes with $b$ on $T$ and $[T,b]\le Z$
is killed by $X$. Thus $E=XT$ is fixed by $B$. Also $JX=XJ=0$
since $p\in K_N$. Hence $X+J$ still has rank two and image $E$:
on $\ker J$ it has image $\langle p\rangle$ and on any other
vector its value lies outside that line.

There is no involution in $xT$, by the same infinite-preimage
argument as in R2 (now every preimage in $xT\subset D$ centralizes
$w$). Thus $x^2\notin E$. Since $[x,h]\in\langle p\rangle$,
there is none in $xhT$ either. In $B/T$ let $nT$ be the line
mapping into $T$ under $\alpha$ modulo $\alpha(T)$, i.e. the image
of $\alpha^{-1}(T\cap F)$ in $B/T$. It has an involutory lift $n$.
For either of the other directions $mT$, its image lies in
$xT\cup xhT$, so $mT$ has no involution.

In $B_m=\langle T,h,x,m\rangle$ examine elementary abelian
subgroups $L$ of order $|T|$. If the projection $I=LT/T$ has
dimension $k$, then $L\cap T$ has codimension $k$ and is fixed by
$I$. The only possible nonzero vectors of $I$ are
$h,mh,mx,mxh$ modulo $T$, so the only possible plane is
$\langle h,mx\rangle$. Write $U=m-1$; $UT=\langle z\rangle$,
already attained on $W$, which $X,J$ kill. Thus $mx,mxh$ have
rank at least two, and $mh$ has rank two unless $z=p$. The
codimension of the common fixed space of $h,mx$ is one plus
the rank of $X+U$ on $\ker J$, i.e. three if $z\ne p$, two
otherwise. Indeed $X(\ker J)=\langle p\rangle$ and $U(W)=Z$.

If $z\ne p$ there are therefore exactly two such $L$: $T$ and
$T_h=\langle h,\ker J\rangle$. The latter is unique because the
involutions of $hT$ form one coset of $\ker J$. Yet $B_n$ contains
both and also $\langle n,C_T(n)\rangle$ of that order, impossible.

If $z=p$, consider the intrinsic subgroup generated by $[L,L']$
for all such elementary subgroups meeting in index two in each.
It contains $Z$ on every line by $T,T_h$. On the $m$ line it
equals $Z$, as follows.

* A projection line is either $h$ or $mh$; each gives at most
  one subgroup as above. Its commutator with $T$ is $Z$, and
  those two subgroups do not meet in index two because their
  fixed hyperplanes are distinct.
* For the plane, write $V=mx-1=X+U$. Its kernel has codimension
  two and lies in $\ker J$ by the common fixed-space computation.
  Any such $L$ must contain $\ker V$ and all involutions of $mxT$,
  which form a coset of $\ker V$. Fix one of them. The lift of
  $h$ commuting with it is unique modulo $\ker V$, so at most
  one $L$ exists. It can meet only $T_h$ in index two: the other
  projections intersect the plane trivially. For this pair the
  $h$-lift of $L$ already belongs to $T_h$ and commutes with $L$;
  the remaining commutators lie in $V(\ker J)=Z$.

As the tops are isomorphic the intrinsic subgroup has order two
on every line, hence is $Z$ on all of them. Now $\alpha(z)=p=z$
gives descent. This argument only treats $A=T$; it does not
establish `leaf_O2`.

Sanity check, not an exhaustive search over groups: over a central
three-space with basis $p,e,f$, take six quotient coordinates
$h,m,x,a,b,w$ and brackets $[b,h]=[a,x]=p$, $[b,x]=e$, $[w,m]=z$.
For $z=p,e,f$ separately vary $[h,x]\in\langle p\rangle$,
$x^2\notin\langle p,e\rangle$, $m^2\notin\langle z\rangle$,
$[m,h],[m,x]$ arbitrary central, all other entries zero. Enumerating
the 1,395 three-spaces for these 9,216 binary quadratic models gave
exactly two totally singular three-spaces when $z\ne p$, and two or
three when $z=p$, with adjacent-pair commutators generating $Z$ in
the latter case. These checks do not assume all CD tops have class two.
