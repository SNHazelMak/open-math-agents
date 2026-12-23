# Loc — constructing a rank-three subgroup in every odd successor

## Claim

Let $p$ be an odd prime and $T$ a nontrivial finite $p$-group. Write
$V=T/\Phi(T)$, $W=\{z\in Z(T):z^p=1\}$. **If $\operatorname{Aut}(T)$ has
no involution, then the kernel of its simultaneous action on $V$ and
$W$ contains a subgroup isomorphic to $C_p^3$.**

In particular, on any periodic automorphism orbit of nontrivial finite
$p$-groups for odd $p$, **every member has elementary abelian $p$-rank at
least three**. No member can be metacyclic, even if its own automorphism
group and the next several successors are nonabelian $p$-groups. This
is a test for an **incoming** edge, independent of period, order changes
or the sizes of any other members. Rank here means the largest dimension
of an elementary abelian subgroup, not the minimum number of generators.

## Proof

Use $[v,x]=v^{-1}x^{-1}vx$. We give the construction; it does not use
the noninner-automorphism conjecture or any classification of $p$-groups.
We use the Burnside basis theorem for finite $p$-groups, in the form
$\Phi(T)=T^p[T,T]$ and a set generates iff its image spans $V$
(also the convention in [P3, proof, opening paragraph](../g14/P3_gen.md)).
Indeed, every maximal subgroup is normal of index $p$ by the normalizer
condition, so contains $T^p[T,T]$; conversely the hyperplanes of the
elementary abelian quotient by that subgroup have trivial intersection.
The generation criterion follows by containment of every proper subgroup
in a maximal one. For the normalizer condition, a proper subgroup $H$ of
a finite $p$-group $Q$ acts by left multiplication on $Q/H$; the fixed
cosets number $|N_Q(H):H|$, positive and divisible by $p$ by orbit counting.

Assume that there is no involution. The group $T$ is nonabelian, since
inversion works otherwise. Also $W\le\Phi(T)$: if $z\in W$ is outside
some maximal subgroup $M$, then $T=M\times\langle z\rangle$, and
inverting the second factor works. Write $K$ for the kernel in the claim.

**Central shifts.** For $f\in\operatorname{Hom}(V,W)$ the map
$$
                s_f(t)=t f(t\Phi(T))
$$
is an endomorphism by centrality, and $s_f s_g=s_{f+g}$ since
$W\le\Phi(T)$, writing the values of homomorphisms additively in the
subscript. Thus these maps form an elementary abelian subgroup $E\le K$
of dimension $(\dim V)(\dim W)$. They commute with all of $K$, since
every element of $K$ fixes both arguments and values of $f$. If this
dimension is at least three we are done. Otherwise $\dim V=2$ and
$\dim W=1$, since $T$ is nonabelian and its centre is nontrivial.
In particular $Z=Z(T)$ is cyclic (by the elementary divisor decomposition
of a finite abelian group).

**Inner automorphisms.** Put $I=\operatorname{Inn}(T)\cong T/Z$. We
have $I\le K$. If it has an element of order $p$ outside $E$, that
element together with $E$ gives $C_p^3$. Suppose not. We show that
$I$ contains *all* of $E$.

For this, every noncyclic finite odd $p$-group $Q$ has at least $p^2$
solutions of $t^p=1$. Choose a cyclic subgroup $Y=\langle y\rangle$
of largest order $p^a$. Its normalizer properly contains it by the
normalizer condition. Lift an element of order $p$ in $N_Q(Y)/Y$ to
$x$. Write $x^p=y^m$; necessarily $p\mid m$, or $x$ would have order
$p^{a+1}$. Write $y^x=y^q$, with $q\equiv1\bmod p$ since the action
on $Y/Y^p$ has $p$-power order. For $0\le i<p$,
$$
           (x^i y^j)^p=y^{im+j\sum_{k=0}^{p-1}q^{ik}} .
$$
The sum is $p\bmod p^2$: expand $q^{ik}$ modulo $p^2$ and use
$p\mid\binom p2$. Thus for each $i$ there are exactly $p$ choices of
$j\bmod p^a$ making the power trivial, giving $p^2$ distinct solutions.
Apply this with $Q=I$, which is noncyclic since a cyclic central quotient
would make $T$ abelian. All these solutions are in $E$ by assumption,
and $|E|=p^2$, proving $E\le I$. As $E$ centralizes $I$, it corresponds
to a plane $U\le Z(T/Z)$.

**Lifting and shearing.** On $U$ consider
$$
                        vZ\longmapsto v^p Z^p\in Z/Z^p .
$$
It is well defined since $v^p\in Z$ and replacing a lift multiplies
its power by a central $p$th power. It is a homomorphism: commutators
between lifts are central of exponent dividing $p$ because $[v,t]^p
=[v^p,t]=1$ for all $t\in T$; in collecting a $p$th power the
commutator occurs $\binom p2$ times. As $Z/Z^p$ has dimension one,
choose a nonzero kernel element. Multiplying its lift by a central
element, obtain $v\notin Z$ with $v^p=1$ and $[v,T]\le W$.

The map $t\mapsto[v,t]$ is now a nonzero homomorphism to $W$.
Its kernel $M=C_T(v)$ is maximal. Choose $x\notin M$. We claim
$v\in\Phi(T)$. If not, then $v,x$ are independent modulo $\Phi(T)$
because $v\in M$ and $x\notin M$, and hence generate $T$. Thus $T$
has class two with commutator $w=[v,x]$ central of order $p$, and
$x^p\in Z$. If $x^p\ne1$, cyclicity of $Z$ implies
$w\in\langle x^p\rangle$. Thus $\langle x\rangle$ is normal with
complement $\langle v\rangle$ (the noncommuting $v$ has order $p$).
Inverting $x$ while fixing $v$ defines an involution since inversion
commutes with the action on the cyclic normal subgroup. If $x^p=1$,
the presentation with $x^p=v^p=w^p=1$, $w=[v,x]$ central, is exact:
collection gives at most $p^3$ elements, and $|T/\Phi(T)|=p^2$ with
$1\ne w\in\Phi(T)$. Again $x\mapsto x^{-1}, v\mapsto v$ gives an
involution, sending $w$ to $w^{-1}$. Both cases contradict the hypothesis.

Consequently the map fixing $M$ pointwise and sending $x\mapsto xv$
induces the identity on $V$ and fixes $W\le M$. It is an automorphism:
the conjugation action of $xv$ on $M$ equals that of $x$ since
$v\in Z(M)$, and $(xv)^p=x^p$ since $v^p=1$ and $[v,x]$ is central
of order $p$. These relations suffice, by collecting words into
$x^i m$ with $0\le i<p$ and $m\in M$; the images generate $T$.
It has order $p$ since it fixes $v$ and sends $x$ to $xv$. It belongs
to $K$ but not $E$ since $v$ is not central. Together with $E$ it
gives the required $C_p^3$.

**Application.** Each member of the stated orbit is the automorphism
group of its nontrivial predecessor and itself has odd order. Apply the
claim there. An elementary abelian subgroup of a metacyclic group has
rank at most two: its intersection with a cyclic normal kernel and its
image in the cyclic quotient each have rank at most one. This proves
the exclusion. It applies even to odd $p$-group orbits of period one.

## Computational checks

The proof above is independent of computation. These scripts were run
from this directory with GAP 4.16.1, `-q -b -o 8g`, a 900-second hard
timeout per invocation, and `../screenlib.g` self-tests.

`Loc_check9.g` builds the maps in the proof on SmallGroups inputs. For
nonabelian inputs it checks either a specific involution or three
independent, commuting, order-$p$ automorphisms acting trivially on both
$V$ and $W$. In the inner branch it looks for an element of order $p$
outside $Z(I)$, which suffices because $E$ centralizes $I$. Conversely
an inner automorphism of order $p$ central in $I$ is a central shift:
it has central displacements, fixes $Z$ pointwise, and hence its
displacements have exponent $p$ and factor through $V$.

`Loc_check9.out` ends in `CHECK 9 END`. Across all 708 groups of orders
$3^3$ through $3^6$, $5^3$ through $5^5$, and $7^3$ through $7^4$,
49 were abelian. On the other 659 inputs the script verified 86 split
involutions, 12 class-two involutions, and 561 rank-three constructions
(479 using only shifts, 73 adding an inner automorphism, 9 adding a
shear). These are counts by first successful branch, not claims that the
alternatives are mutually exclusive.

For the outgoing search, `Loc_check7.g` and `Loc_check8.g` use
metacyclic groups
$$
 P=\langle x,y\mid y^{p^{a+h}}=1,\quad
 x^{p^b}=y^{p^{a+h-d}},\quad x^{-1}yx=y^{1+p^a}\rangle.
$$
Here $1\le d\le a$, $h>d$, $b>a+h-d$. The PC presentations have a
chain of $b$ generators for successive powers of $x$ modulo $Y=\langle
y\rangle$, and $a+h$ generators for powers of $y$. The scripts verify
the relations and full order $p^{a+h+b}$ (also the upper bound by
collection). They obtain $A=\operatorname{Aut}P$ by the image of the PC
isomorphism and compute $B=\operatorname{Aut}A$. Extra generator and
conjugation checks in `Loc_check7.g` are exploratory, not proof premises.

`Loc_check7.out` and `Loc_check8.out` end in `CHECK 7 END` and
`CHECK 8 END` respectively. All eleven full tower runs had $A,B$ both
$p$-groups. Entries are base-$p$ logarithms; the first row represents
three runs and the last two rows are from `Loc_check8.g`.

| $p$ | $(a,h,d,b)$ | orders of $P,A,B$ (logs) | centre exponents of $P,A,B$ (logs) |
|---|---|---|---|
| 3,5,7 | (1,2,1,3) | 6,7,9 | 2,2,1 |
| 3 | (1,2,1,6) | 9,10,12 | 5,5,4 |
| 3 | (1,4,1,5) | 10,11,14 | 2,2,1 |
| 3 | (2,2,1,4) | 8,11,14 | 3,3,1 |
| 3 | (2,3,2,5) | 10,12,14 | 4,4,3 |
| 3 | (2,3,1,5) | 10,13,17 | 3,3,2 |
| 3 | (3,2,1,5) | 10,15,18 | 4,4,2 |
| 3 | (2,3,2,4) | 9,11,13 | 3,3,2 |
| 3 | (2,4,2,5) | 11,13,16 | 3,3,2 |

## Relevance

The samples give two successive $p$-group automorphism groups, not a
cycle. Growth in these steps would not rule out return after a later
decrease. The incoming-edge construction does: no odd metacyclic seed
can have the required predecessor. Future odd-prime searches can reject
**all** groups without $C_p^3$ before computing their automorphism
groups. This does not exclude higher-rank candidates or settle MO 27861.
