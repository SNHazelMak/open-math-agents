# Ltc — Abelian sources and periodic twisted 2-orbits (revised)

## Claim

Let $A\ne1$ be a finite abelian $2$-group. For a finite $2$-group $P$,
including $P=1$, set

$$
F_A(P)=\operatorname{Hom}(A,Z(P))\rtimes\operatorname{Aut}(P),
$$

where automorphisms act by postcomposition. A periodic orbit is a cyclically
indexed sequence of finite $2$-groups with $P_{i+1}\cong F_A(P_i)$.
Periods are least periods up to isomorphism.

**The only periodic orbits meeting an abelian group are the constant orbit
of $1$ for every $A$, and the constant orbit of $C_2$ for cyclic $A$.**
In particular there is no orbit of least period two meeting an abelian group.
This includes orbits whose other members were not assumed abelian.

**One-step classification.** For every abelian $P$, even without assuming
that $\operatorname{Aut}(P)$ is a $2$-group, $|F_A(P)|\ge |P|$. Equality
holds exactly when $P=1$, or when $A$ and $P$ are both cyclic and at least
one has order two. For the four requested twists the complete list is:

| Twist $A$ | Sources with $\lvert F_A(P)\rvert\le\lvert P\rvert$ | Successor |
|---|---|---|
| All four | $1$ | $1$ |
| $C_2$ | $C_{2^m}$, $m\ge1$ | $C_2\times\operatorname{Aut}(C_{2^m})$ |
| $C_4$ or $C_8$ | $C_2$ | $C_2$ |
| $C_2\times C_2$ | No additional sources | — |

In the $C_2$ row with $m\ge2$, the successor has at least two direct $C_2$
factors and the second successor is not a $2$-group.

## Proof

The trivial group has trivial automorphism group and admits only the
trivial homomorphism from $A$. Thus $F_A(1)=1$, and a periodic orbit
containing $1$ is constant. Assume henceforth that $P\ne1$.

### Orders at abelian sources

Write $P=\prod_{j=1}^r C_{2^{a_j}}$ with $a_1\ge\cdots\ge a_r\ge1$ and
$A=\prod_{k=1}^s C_{2^{b_k}}$ with $b_k\ge1$. Here $r,s\ge1$. An
endomorphism $u$ of $P$ is invertible if and only if it is invertible
modulo $2P$: from $P=u(P)+2P$ one obtains $P=u(P)+2^jP$ for every $j$,
hence surjectivity and then bijectivity.

If the exponents $a_j$ are distinct, maps from a shorter cyclic factor to
a longer one vanish modulo two. The reduced matrix is triangular, so
invertibility requires just odd diagonal entries. The diagonal contributes
$\prod_j2^{a_j-1}$ choices and each pair $i<j$ contributes $2^{2a_j}$
choices from the two independent off-diagonal maps. Hence

$$
|\operatorname{Aut}(P)|=|P|\,2^{-r+2\sum_{j=2}^r(j-1)a_j}.
\tag{1}
$$

In particular this is a power of two. If two exponents coincide, the
matrix $\left(\begin{smallmatrix}0&1\\-1&-1\end{smallmatrix}\right)$
on those two factors, extended by the identity, has order three: it
satisfies $M^2+M+I=0$ and is not the identity even modulo two. This
proves the converse as well.

For arbitrary exponents, count only triangular maps with odd diagonal,
allowing arbitrary components from factor $i$ to factor $j$ for $i<j$ and
zero components in the reverse direction. They are all automorphisms by
the same reduction criterion. Consequently

$$
|\operatorname{Aut}(P)|\ge |P|\,2^{-r+\sum_{j=2}^r(j-1)a_j},
\qquad
|\operatorname{Hom}(A,P)|=2^{\sum_{k,j}\min(b_k,a_j)}\ge 2^r.
$$

The Hom count follows by choosing an image of each cyclic generator
annihilated by its order. Multiplication gives strict growth for $r\ge2$.
For $r=1$, putting $m=a_1$, we get

$$
|F_A(C_{2^m})|=2^{m-1+\sum_k\min(b_k,m)}.
$$

The sum is at least one, and is one exactly when $s=1$ and either
$b_1=1$ or $m=1$. This proves the order classification.

For cyclic $A$, $\operatorname{Hom}(A,C_2)\cong C_2$ and
$\operatorname{Aut}(C_2)=1$, proving fixedness. For $A=C_2$ the Hom
factor for $C_{2^m}$ is the unique subgroup of order two, fixed pointwise
by all automorphisms. The semidirect product is therefore direct. If
$m\ge2$, reduction of the odd units modulo four splits off a $C_2$ via
the section given by $\{1,-1\}$. This supplies a second direct $C_2$
factor in the successor. The order-three matrix above then belongs to
its automorphism group, which embeds in the second successor.

### Why a mixed periodic orbit cannot contain an abelian member

The maximum-order argument for all-abelian orbits would not suffice here.
We give the needed central-exponent argument from [T1, §1](../g15/T1_gen.md)
directly, so no lower bound or external classification is needed.

For any nontrivial finite $2$-group $X$ put $Z=Z(X)$,
$B=\operatorname{Aut}(X)$ and $M=\operatorname{Hom}(A,Z)$. Write
$\exp Z=2^e$; $e\ge1$ by the class equation. Commuting with $M$ and $B$
separately gives

$$
Z(F_A(X))=M^B\times\bigl(Z(B)\cap\ker(B\to\operatorname{Aut}(M))\bigr).
\tag{2}
$$

The first factor has exponent dividing $2^e$. For abelian $X$ it has
exponent dividing two, since inversion is an automorphism and fixes
every map in $M^B$.

Every $\alpha\in Z(B)$ fixes all central involutions $z$ of $X$. Indeed,
this is immediate for $X=C_2$. Otherwise $X/\langle z\rangle$ is a
nontrivial finite $2$-group and has a quotient of order two (for example,
induct on its order by factoring out a central involution until order two).
Thus there is a surjection $\chi:X\to\mathbf Z/2$ with $\chi(z)=0$.
The map $x\mapsto xz^{\chi(x)}$ is an involutory automorphism whose
displacements are exactly $\{1,z\}$. Commutation with this automorphism
forces $\alpha$ to preserve that set and hence fix $z$.

Commutation with inner automorphisms gives $\alpha(x)=xf(x)$ with
$f(x)\in Z$, and centrality of the values makes $f:X\to Z$ a
homomorphism. It kills $Z[2]=\{z\in Z:z^2=1\}$. Thus for any central
element of order dividing $2^j$, $j\ge1$, its image under $f$ has order
dividing $2^{j-1}$. If $\exp f(X)$ divides $2^j$, $j\ge1$, the formula

$$
\alpha^2(x)=x f(x)^2 f(f(x))
$$

shows that the displacement of $\alpha^2$ has exponent dividing
$2^{j-1}$. Since $\alpha^2\in Z(B)$, iteration gives $\alpha^{2^j}=1$;
for $j=0$ the displacement was already trivial. Taking $j=e$ bounds
$\exp Z(B)$ by $2^e$. For abelian $X$ we may start at $j=e-1$, since
all of $X$ is central and $f$ kills $X[2]$.

By (2), central exponent never increases along a twisted edge and
**strictly decreases** from an abelian source of exponent at least four.
It must be constant around a periodic orbit. A nontrivial abelian member
therefore has exponent two. Its automorphism group must be a $2$-group,
since it embeds in the next member. The order-three matrix rules out
rank at least two, leaving $C_2$. Now $F_A(C_2)\cong C_2^s$; if $s\ge2$
the same matrix excludes the following edge between $2$-groups, and if
$s=1$ the orbit is fixed. This completes the proof.

## Computational checks

The proof is independent of computation. I reran `python -B .\Ltc_ver1.py`
in this directory. It counts generator-image lifts modulo two through
order $1024$, cross-checks by literal subgroup generation through order
$32$, and uses semidirect multiplication for cyclic equality cases. It
reported `Aut=Hom=F=1` for **all four** rank-zero cases and
`PASS corrected claim through 1024; literal subgroup enumeration through 32`.

For positive rank through order $256$ the rerun reproduced the original
`Ltc_check1.out` and `Ltc_check2.out` totals: 66 abelian types, 24 with
distinct exponents, 96 eligible type/twist pairs, 10 equalities, three
fixed points and seven exits at the second step. Counting rank zero adds
one type, four eligible pairs, four equalities and four fixed points.
The original GAP checks and `Ltc_s1_screen.g` start at order two. They
were not relaunched because the shared GAP process limit was already met.

I also reran the order test with the verifier's `types` and `aut_count`
for **every** abelian source through order $1024$ and every nontrivial
abelian twist through order $64$, without filtering automorphism groups.
For each cyclic factor of the twist of order $d$, I multiplied the
automorphism count by the number of source elements killed by $d$.
All 4,031 pairs satisfied the inequality and exact equality criterion:
29 trivial-source equalities and 15 positive-rank equalities.

Finally, using Python multiplication tables for all nine groups of order
$1,2,4,8$ (including the dihedral and quaternion groups), I enumerated
the identity-fixing permutations preserving multiplication. For all four
twists, both factors in (2) passed the central-exponent bound, including
the stricter bound at abelian sources of exponent at least four.

## Relevance

For the twisted branch of [D1](../g14/D1_rev.md), abelian groups can be
discarded **as candidate members** of a nonconstant periodic orbit, as
already follows from T1. The one-step classification also identifies all
abelian equality cases, including the trivial group. No conclusion is
drawn about arbitrary preperiodic tails, and the existence of nonconstant
nonabelian twisted orbits and MO 27861 remain open here.
