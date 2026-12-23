# H2 — two-sided deficits and the two kernel intervals

**Scope.** These are partial disproof results. Use \(m(X)\) for the maximum
of \(|A||B|\) over elementwise commuting pairs of subgroups of \(X\),
\(\mathcal C(X)\) for the set of first coordinates, and \(H_X,K_X\)
for its greatest and least members. These subscripts do **not** denote
the maximal subgroup \(M\Phi(P)\). All groups below are finite 2-groups.

## PROVED H2.1 — an ambient deficit lemma (no witness assumption)

Let \(P/N=C_2^2\) and \(G_v\) be the preimages of the three lines.
Suppose \(m(G_v)=m(N)=m\) and \(H_{G_v}=H_N\) on every line.
Then \(m(P)=m\), and **every** \(A\in\mathcal C(P)\) has
\(A\le N\) or \(AN=P\).

Here are the lattice facts used in the proof. A maximizing pair consists
of mutual full centralizers, by enlargement. Given commuting pairs
\((A,B),(C,E)\), the pairs
\[
(\langle A,C\rangle,B\cap E),\qquad (A\cap C,\langle B,E\rangle)
\]
commute, and the product of their weights is at least the product of the
original weights, by the subgroup product formula. If both initial pairs
maximize in the same group, so do both outputs, with joins equal to
setwise products. This proves existence and characteristicity of both
extrema and order-reversing centralizer duality. In particular
\(K_X=C_X(H_X)=Z(H_X)\). The lattice is modular: the ordinary modular
identity for subgroups with permuting products holds by writing an
element of a product as a product of two elements.

In \(G_v\) any commuting pair with an exterior coordinate (outside \(N\)
as a subgroup) has weight at most \(m/2\), because every optimum is
inside \(H_N\) and all weights are powers of two. With **both**
coordinates exterior the bound is \(m/4\): combine the pair with
\((H_N,K_N)\) by the displayed inequality. Both outputs still have
an exterior coordinate, so their product is at most \(m^2/4\).

For a commuting pair in \(P\), let \(p,q\in\{1,2,4\}\) be its two
projection orders, sorted decreasingly. Intersect both coordinates
with \(G_v\), choosing the line of an order-two projection if present.
For \((4,4),(4,2),(4,1)\) the cost factors are \(4,2,2\), respectively,
and the bounds in the line are \(m/4,m/4,m/2\). For \((2,2)\) the
cost is one on coincident lines and two on distinct lines; the bounds
are \(m/4,m/2\), respectively. **In the distinct-lines case this last
estimate alone allows equality.** Instead combine the original pair
with \((H_N,K_N)\) in \(P\): each output has exactly one exterior
projection of order two and is therefore contained in a line, with
weight at most \(m/2\). This bounds the original weight by \(m/4\).
The remaining cases \((2,1),(1,1)\) are immediate. This proves the lemma.

## PROVED H2.2 — a forced plane (minimum witness only)

Use the Case-2 coordinates \(P=MN,\ D=M\cap N,\ M/D=C_2^2,\ N/D=C_4\).
They apply by r1 Theorem 4: otherwise \(MN\) has index two and a
least-order element outside it squares into \(N\setminus D\); subtract
the counts on \(D\) in the isomorphic kernels and the counts on \(N\)
in \(MN\) and another overgroup to contradict minimality of that order.

Assume the non-escaping branch \(U=\Omega_1 Z(M), W=\Omega_1 Z(N)\le D\),
\(R=\Omega_1Z(P)\), \(r=d=1\): \(W/R\) and \(W/C_W(G_v)\) all have
order two. (Here \(R=U\cap W\).) A commuting pair in \(G_v\) can be
replaced in \(N\) by intersecting each coordinate with \(N\) and adjoining
\(W\). The cost two for each exterior coordinate is offset by a gain
of at least two on the other side, which meets \(W\) inside \(R\).
Thus \(m(G_v)=m(N)\). Assume \(b=1\), i.e. \(H_{G_v}=H_N\) for every
line as in c3 H5.7. Then all these optimal families equal
\(\mathcal C(N)\): pairs in \(N\) remain optimal, and all optimal pairs
in \(G_v\) are in \(N\). By H2.1 and kernel isomorphism all pairs
optimal in \(M\) are also optimal in \(P\).

If \(H_M\le N\), its whole family is in \(\mathcal C(N)\), hence equals
it by isomorphism and counting. The common least member is nontrivial
since it contains the centre of the nontrivial 2-group \(M\). It lies
in \(D\), is normal in \(P\) and preserved by kernel and overgroup
isomorphisms. Quotienting gives a smaller witness, impossible. Thus
\(H_M N=P\) by H2.1, independently of \(s=\dim(\Omega_1 Z(D)/U)\).

## COMPUTED — first checks

`scan.g` and `local.g` use the supplied archive parser and GAP subgroup
enumerators. `lib.g` enumerates intersections of element centralizers
in the ambient group and their centralizer partners. Intersecting each
pair with a subgroup \(X\) suffices: any commuting pair in \(X\) lies
coordinatewise in such an intersection, by taking the centralizer of
one coordinate in \(P\) and then its centralizer. Thus all optimal pairs
are found and the exterior deficit tests apply to all pairs by inclusion.
`scan.out` reports 8, 59, 31 triples passing the local hypotheses at
128, 256, 512 respectively; the last sample has ten exterior optimal
coordinates. The c3 positive controls in `local.out` (the unitriangular
section over the field of four elements, optionally times a cyclic
factor) add twenty exterior optima and 48 both-exterior tests at
orders 64–512. No assertion failed. These tests are not witness tests.

## PROVED H2.3 — equal lengths and a rank-two cover

This paragraph is local. Let \(D\trianglelefteq X\) and
\(m(D)=m(X)\). In \(\mathcal C(X)\) the interval \([K_D,H_D]\)
is precisely \(\mathcal C(D)\): centralizer duality preserves this
interval, so both coordinates of such a pair lie in \(D\); conversely
all optimal pairs of \(D\) stay optimal. If \(\ell\) denotes length,
\[
\ell(\mathcal C(X))=\ell(\mathcal C(D))+2\ell[H_D,H_X].
\]
Indeed finite modular lattices are graded: induct on interval size,
noting that two distinct coatoms both cover their meet (by modularity
the meet-to-one interval is isomorphic to the other-to-top interval
by join and meet). Thus maximal-chain lengths through any coatom agree.
The two end intervals have equal lengths by centralizer duality.
In particular the upper lengths for isomorphic \(M,N\) with
\(m(M)=m(D)\) coincide.

If \([H_X:H_D]=4\) and this interval has length one, every nonidentity
element of \(H_X/H_D\) fixes exactly \(K_X\) on \(K_D\). Indeed
\(C_X(K_D)=H_D\), and the fixed subgroup contains \(K_X\) of index
four. If the fixed index is two, adjoining the element to \(H_D\)
and taking its fixed subgroup gives either too large a weight or an
intermediate optimum. Here \(H_D,K_D\) are normal in \(X\) by
characteristicity. Write \(C=K_D,\ B=K_X\). In fact **both**
\(H_X/H_D\) and \(C/B\) are elementary, even if \(C\) is not.
If \(C/B\) were cyclic, the group of order four acting on it would
have an involution \(v\) in the kernel, since \(|\operatorname{Aut}(C_4)|=2\).
Then \((v-1)C\le B\) is fixed by \(v\) and killed by 2 because
\(v^2=1\), contradicting \((v-1)C\cong C/B\). With \(C/B\) elementary,
all \((g-1)C\) are elementary. A generator \(g\) of a cyclic acting
group would fix a nonzero coset \(a+B\) by the orbit count, so
\((g-1)a\in B\) is fixed by \(g\) and killed by 2. Thus \(g^2\)
fixes \(a\notin B\), impossible. Each of the three involutions has
image of order four under \(g-1\), contained in \(B\) because
\((g-1)^2=-2(g-1)=0\).

### Application to the minimum witness of H2.2

Write \(S=\Omega_1 Z(D)\). If \(s=\dim S/U\ge2\), replace any commuting
pair in \(M\) by its intersections with \(D\) enlarged by \(S\).
A line projection costs two and forces gain at least two on the
other side since all directions move \(W\); a plane costs four and
forces gain at least four since \(C_S(M)=U\). Thus \(m(D)=m(M)\).
Apply this to \((H_M,K_M)\). Since \(H_D\le H_M,\ K_M\le K_D\)
by equal optima and \(S\le K_D\), the optimal replacement forces
\[
 H_M\cap D=H_D,\qquad K_D=K_M S,\qquad
 [H_M:H_D]=[K_D:K_M]=[H_N:H_D]=[K_D:K_N]=4 .
\]
In particular \(s=2\), since \(K_M\cap S=U\) by \(M=DH_M\).
As \(K_D\) is abelian, \(K_D^2=K_M^2=K_N^2\) by the decomposition,
inclusion and equal orders. These squares also equal \(K_{G_v}^2\);
descent forces them trivial. No intermediate CD member can lie
between \(H_D,H_M\), since it would project onto a line, forbidden
by H2.1. The equal-length lemma gives the same in \(N\). Hence
**both \(H_M/H_D\) and \(H_N/H_D\) are constant-rank-two planes**,
excluding the cyclic case. In particular \(H_N\) projects onto
the order-two subgroup of \(N/D\) (it cannot be inside \(D\) since
its dual is inside \(D\)), and \(L=H_N\cap D\) has index two over
\(H_D\). The line \(L/H_D\) centralizes \(S\), hence \(S\le K_N\).
Thus \(K_D=K_M K_N\).

There is more rigidity on \(S\). Write \(tD\) for a generator of
\(N/D\). Each direction \(v\) of \(M/D\) has kernel \(U\) on \(S\)
for \(v-1\), hence image in \(U\). The three commutators with a fixed
\(w\in W\setminus R\) are the nonzero elements of a plane in \(R\):
the action is trivial on \(W/R\) and no direction fixes \(w\).
Now \(t\) acts on the two-space \(S/U\), fixing \(wU\). If nontrivial
there, choose \(a\in S\) with \((t-1)a\equiv w\bmod U\). As the
actions commute, all three \((v-1)w=(t-1)(v-1)a\) belong to the
single line \((t-1)U\), impossible. Thus \((t-1)S\le U\) and
\((v-1)S\le C_U(t)=R\). Also \(t^2\) centralizes \(S\) because
\(H_N\) does. Hence \((t-1)S\le R\), of dimension two since
\(C_S(t)=W\). In particular \(S\le Z_2(P)\).

The cover argument itself needs only \(m(D)=m(M)\) and
\([H_M:H_D]=4\) in addition to H2.2, not \(s\ge2\).

## PROVED H2.4 — a dichotomy also when \(s=1\)

Continue under H2.2, with no bound on \(s\). Either \(m(D)=m(P)\),
or \(m(P)=4m(D)\) and the **least** member \(K_M\) projects onto
the plane. In the latter case put \(F=H_M\cap D,\ T=K_M\cap D\);
then
\((F W,T W)\) is an optimal pair in \(D\) and its interval
\([T W,F W]\) is isomorphic to \(\mathcal C(M)\).

First, if \(K_M\le D\), the optimal pair
\((H_M\cap H_N,K_M K_N)\) in \(P\) is also in \(N\). Its first
coordinate therefore contains \(K_N\), so \(K_N\le D\); the pair
is in \(D\), giving equality. The same argument with \(M,N\)
exchanged works if \(K_N\le D\). Conversely equality puts both least
members in \(D\). In the strict case \(K_M\) projects onto the
plane by H2.1; \(K_N\not\le D\), and \(s=1\) by H2.3.

Here is the local calculation for \(M\), independent of \(N\) apart
from the given \(W\le Z(D)\) with \(|W:C_W(M)|=2\), moved by every
direction of \(M/D\). Put \(Y=M\cap G_v\). Replacement with \(W\)
gives \(m(Y)=m(D)\), and for the greatest/least pair gives
\(H_Y\cap D=H_D,\ K_D=K_Y W\) exactly as above. Intersecting
\((H_M,K_M)\) with \(Y\) costs four, so the strict ratio is two or
four. Write the resulting ordered pair as \(A\ge B\).
Its weight is at least \(m(Y)/2\). Combine it with
\((H_Y,K_Y)\); at least one of the two outputs must be optimal
or the weight product would be at most \(m(Y)^2/4\).
Consequently \(A\le H_Y\) or \(B\le H_Y\) (the other output's
second coordinate contains \(B\)). Either gives \(B\le H_Y\).
Thus \(H_Y=H_D B\) and \(T\le H_D\).

The three \(K_Y\) coincide. Indeed \(K_M\) acts on the abelian
\(K_D\) through its plane modulo \(T\), and on each line the action
fixes \(K_Y\) pointwise. Since \(K_D=K_Y W\), it has the form
\(1+z_v\lambda_v\), where \(z_v=[w,v]\) for a fixed
\(w\in W\setminus C_W(M)\) and \(\lambda_v:K_D\to\mathbb F_2\)
is a character with kernel \(K_Y\). The \(z_v\) are three distinct
nonzero vectors in a central plane fixed by all the actions. Multiplying
two actions gives the third, forcing the three characters equal by
independence of the first two vectors. Denote the common kernel by \(T_0\).
Now \((H_D K_M,T_0)\) commutes with weight \(2m(D)\). The ratio
two would make it optimal in \(M\), contradicting \(K_M\not\le D\)
since the second coordinate would contain \(K_M\). So the ratio is four.

Now both intersections \(A,B\) optimize in \(Y\). Hence \(F\le H_D\)
and \(T_0\le T\). Since \(F,T\) centralize each other, adjoining \(W\)
to both in \(D\) multiplies their weight by four: neither contains
\(w\), which moves \(K_M\), and both contain \(C_W(M)\). This gives
an optimum in \(D\), so \(K_D\le T W\). Also
\(F W\le H_D\). The same replacement on any optimizing pair in
\(M\) maps both coordinates into this interval: each contains
\(K_M\), projects onto the plane and misses \(w\). Its inverse on
the interval sends \(C\) to \((C\cap F)K_M\). Indeed \(F\) has
index two in \(F W\), each such \(C\) contains \(W\), and adjoining
\(K_M\) after intersecting costs two then gains four. Apply this to
both coordinates (centralizer duality interchanges the endpoints);
they still commute since \(K_M\) centralizes \(F\). Both maps
preserve inclusion and undo one another, since all members in \(M\)
contain \(K_M\) and \(F\cap W=C_W(M)\). One cannot simply assume
that the interval is the entire lattice of \(D\).

## PROVED H2.5 — cyclic-side restrictions in the strict case

Still in H2.4's strict case, \(K_N\) projects onto **exactly the
order-two subgroup** of \(N/D\). Indeed if \(k\in K_N\) projects
onto a generator, put \(A=H_N\cap D,\ B=K_N\cap D\). Neither
contains \(u\in U\setminus R\), since \(k\) moves \(u\) and centralizes
\(H_N\). But \(k^2\) fixes \(u\) because \(U/R\) has order two and
\(R\) is fixed. Then \((\langle A,u,k^2\rangle,\langle B,u,k^2\rangle)\)
commutes, of weight \(16|A||B|=m(N)\). Neither side contains \(k\),
contradicting leastness of \(K_N\).

If \(H_N\) too has projection of order two, \((A,B)\) is optimal
in \(D\) and \(\mathcal C(N)\cong[B,A]\) by intersection with \(D\).
The inverse adjoins \(K_N\), since all members contain \(K_N\) and
\(K_N\) centralizes \(A\). If instead \(H_N\) projects onto \(C_4\),
\(U\le A\) because it centralizes \(K_N\), and \(B\cap U=R\)
since the elements centralizing \(H_N\) in \(U\) are fixed by the
generator. Hence \((A,B U)\) optimizes in \(D\) (weight
\(2|A||B|=m(N)/4\)). These are optimal pairs, **not necessarily**
the greatest/least pair.

## PROVED H2.6 — further obstruction in the two-plane case

The following results cover **minimum non-escaping witnesses** in
either of these two branches:

* \(r=d=1,\ b=1,\ s\ge2\);
* \(r=d=2\).

In the second branch each replacement from \(G_v\) to \(N\) gains
at least four for every cost two. Thus \(b=1\) automatically;
H2.1 and the proof of H2.2 give the same forced plane. Since
\(S\ge UW\), \(s\ge2\); the replacement, index and cover arguments of
H2.3 work unchanged. Here \(S=UW\) and \([S,H_M]\le R\) since
all three actions on \(W\) have kernel \(R\) for \(v-1\) and square
to the identity. This checks all the facts from c3 H5 needed below
without assuming that the two rank patterns coincide.

Write \(A=H_D,\ C=K_D,\ I=K_M\cap K_N,\ L=D\cap H_N\).
In both branches \(C=K_M S=K_M K_N,\ S\le K_N\), and
\[
[C,H_M]\le R,\quad [C,H_N]\le I,\quad
[D:A]\ge2,\quad [L:A]=2 .
\]
The second inclusion uses normality of \(K_M\) in \(P\), the fact
that \(H_N\) fixes \(K_N\), and the common kernel in H2.3.

### The index-two obstruction when \(r=1\)

If \(D=L\), then \(I=U\): the elements of \(K_M\) fixed by \(D\)
are precisely \(U\), since \(M=DH_M\) and \(K_M\) is elementary.
On the other hand their fixed subgroup is \(I\) by the nontrivial
line \(L/A\) acting on \(C\). Now \(N/A\) is abelian: \(D/A\) is
normal of order two, hence central, with cyclic quotient. The
generator \(tD\) has \(t^2\in H_N\setminus D\), since \(N/H_N\)
has order two. Put \(T=t-1\) on \(K_M\). The action of \(t^2\)
gives \(\ker T^2=I\), with \(T^2\) of rank two. On \(I=U\),
\(T\) has rank one. Thus \(T\) acts nontrivially on \(K_M/I\)
(else \(T^2\) has rank at most one), and has square zero there.
Take \(a\) with \(Ta\notin I\). Both \(T^2\) and \(B=\ell-1\)
for \(\ell\in L\setminus A\) commute with \(T\), have kernel
\(I\), and have images in \(I\). Consequently \(T^2(Ta)\) and
\(B(Ta)\) are nonzero in the **same** line \(T(I)\); they coincide.
But \(T^2+B\) corresponds to \(t^2\ell-1\), since \(T^2 B=0\);
its kernel must also be \(I\), a contradiction. Thus
\([D:A]\ge4\) when \(r=1\).

### Transport of the elementary atom

Any kernel isomorphism \(f:M\to N\) must move \(A\). Indeed
\(M/A=(D/A)\times(H_M/A)\) by the normal complementary factors,
so \(|\Phi(M/A)|=|\Phi(D/A)|\); \(\Phi(N/A)\) strictly contains
\(\Phi(D/A)\) by the cyclic order-four quotient \(N/D\).
Thus \(E_N=f(C)\ne C\), since centralizers are transported.
Likewise \(E_M=f^{-1}(C)\ne C\). In the corresponding kernel
each \(E_X\) is an elementary abelian atom above \(K_X\), just as
\(C\) is by duality. The atoms \(C,E_N\) commute exactly when
\(E_M,C\) do, by applying \(f^{-1}\).

If they commute, \(CE_N\) is abelian of order \(4|C|\) inside
\(A=C_N(C)\). Its weight paired with itself is at most
\(m(D)=|A||C|\); hence \([A:C]\ge16\).

If they do **not** commute, put \(Q_X=C_X(E_X)\) and
\(B_X=A\cap Q_X\). The two distinct coatoms \(A,Q_X\) have
product \(H_X\), so \([A:B_X]=4\). As \(C\) is an atom and
not in \(Q_X\), \(C\cap Q_X=K_X\), whence \(A=B_X C\).
Also \(H_X=A E_X\) by the cover property. The group \(B_X\)
commutes with both elementary factors \(C,E_X\), and their mutual
commutators lie in \(K_X=Z(H_X)\). Therefore
\[
\gamma_3(H_X)=\gamma_3(A),\qquad
\Phi(H_X)=\Phi(A)[C,H_X].
\]
In the first identity the two elementary factors generate a commuting
partner to \(B_X\) of class at most two; in the second use the
product-square formula and \(C\le Z(A)\).
The first gives descent unless \(H_M,H_N\) have class at most two,
since \(H_{G_v}=H_N\). Then their commutators have exponent two
because \(K_X\) is elementary, so their squares are central.
Thus \(\Phi(A)\le I\), as it belongs to both \(\Phi(H_X)\le K_X\).
Both \(\Phi(H_X)\) lie in \(I\) by the inclusions above.

In fact **both \(\Phi(H_X)\) lie in \(R\)**. Since
\([C,H_M]\le R\), \(M=D H_M\) and \(H_M\) centralizes
\(\Phi(H_M)\), one has
\[
 [\Phi(H_M),M]=[\Phi(A),D]\le[\Phi(H_N),N].
\]
The outer groups have equal order by isomorphism. Also
\([\Phi(H_N),G_v]=[\Phi(H_N),N]\), because \(G_v\) is generated
by \(N\) and a lift in \(H_M\), which centralizes \(I\); the
commutator subgroup with \(N\) is normal in \(P\).
This common subgroup gives descent if nontrivial. Now the two
Frattini groups are fixed by their respective kernels and, as
subgroups of \(I\), by both greatest members. To see centrality
also for \(\Phi(H_M)\), note that \(\Phi(A)\le\Phi(H_N)\le R\)
since \(P=N H_M\); then use \([C,H_M]\le R\).
Both Frattini groups have rank at least two by the rank-two action,
so \(\dim R\ge3\) (otherwise they equal \(R\) and give descent).
Finally \(D=L\) is impossible here even for \(r=2\): \(Q_M=f^{-1}(A)\)
projects onto the plane by \(A Q_M=H_M\). Thus
\(N/A\simeq M/Q_M\simeq D/(D\cap Q_M)\). If \(D=L\le H_N\),
\(\Phi(D)\le I\le K_M\le Q_M\), contradicting the cyclic quotient.

### Consequence at all orders

For \(a=[D:A]\), \([C:S]>a\), by strict nonoptimality of
\((D,S)\) since \(A<D\). If \(a\ge4\), the stronger bound
\([C:S]\ge4a\) holds: \(D H_N>H_N\) has index \(a/2\) over
\(H_N\) and centralizes \(S\), so \([K_N:S]>a/2\) by the same
strict argument in \(N\). Use \([C:K_N]=4\).
Now \(\dim S=\dim R+r+2\), with \(\dim R\ge2\) from the two
independent commutators in the rank-one case and from a rank-two
image in the other. In the commuting case use \([A:C]\ge16\);
in the noncommuting case use \(a\ge4,\ \dim R\ge3\). Multiplying
\[
 |P|=16\,a\,[A:C]\,[C:S]\,|S|
\]
gives **at least 65,536 when \(r=d=1,\ b=1,\ s\ge2\)** and
**at least 131,072 when \(r=d=2\)**, in a minimum witness.
The all-order structural alternatives, rather than these numerical
consequences alone, are the intended obstructions.

## PROVED H2.7 — the other \(b\): a rank-one trichotomy

This is a **single-section** result: assume \(P/N=C_2^2\),
\(W=\Omega_1 Z(N)\), \([W:C_W(P)]=2\), every line moves \(W\),
and \(H_{G_i}\not\le N\) for all three lines. No witness assumption
is needed. Then the following alternatives are exhaustive:

1. The three \(K_{G_i}\) are distinct. Then \(m(P)=m(N)\).
2. They coincide with \(K_0\), \(m(P)=2m(N)\),
   \(K_P=K_0\), and \(H_P=H_{G_1}H_{G_2}\).
3. They coincide, \(m(P)=4m(N)\), and \(K_P N=P\).
   The interval description in H2.4 applies with \(P,N\) in place
   of \(M,D\).

For details, set \(B=K_N,\ H=H_N\). Replacement as in H2.2 gives
\(H_{G_i}\cap N=H,\ B=K_{G_i} W\), with both indices two.
Choose \(h_i\in H_{G_i}\setminus N\). On \(B\) conjugation by \(h_i\)
has the form \(1+z_i\lambda_i\), where \(z_i=[w,h_i]\) for a fixed
\(w\in W\setminus C_W(P)\), and \(\ker\lambda_i=K_{G_i}\). All
three actions kill the central plane \(Z=\langle z_1,z_2\rangle\)
under subtraction of the identity, and \(z_3=z_1+z_2\). Thus
\(y=h_1h_2h_3\in N\) acts by the identity plus
\[
 z_1(\lambda_1+\lambda_3)+z_2(\lambda_2+\lambda_3).
\]
By greatestness of \(H\), no element of \(N\setminus H\) fixes
an index-two subgroup of \(B\) or all of \(B\): adjoining it to
\(H\) and using that fixed subgroup would reach or exceed \(m(N)\).
Thus the displayed difference has rank zero or two, corresponding
to equal or independent characters (all take value one on \(w\)).
In particular \(y\in H\) or \([B,y]=Z\), respectively. This
recovers c3 H5.7 under the stated hypotheses. In both cases
\[
 [K_{G_i},G_i]=[K_{G_i},N]=[B,N],
\]
since \(h_i\) centralizes \(K_{G_i}\) and \(W\) centralizes \(N\).

In the equal case \(H_{G_1}H_{G_2}\) has order \(4|H|\) (both
factors normal in \(P\)) and commutes with \(K_0\); hence the
ambient ratio is at least two. Conversely suppose the ratio exceeds
one. Then \(H_P\) projects onto the plane. If \(K_P\) projects
onto the plane, H2.4's local calculation gives case 3. Otherwise
take a line containing \(K_P\). Intersecting the extremal pair
with it costs two, so the ratio is two and that intersection
optimizes. Hence the least member of this line lies in \(K_P\)
and is centralized by \(H_P\). Adjoin to \(H\) a lift in \(H_P\)
of any direction and take that same least member as partner. This
optimizes in the chosen direction, forcing equality of all three
least members by orders. Now the equal-case pair already constructed
optimizes in \(P\), so \(K_P\le K_0\), giving equality and case 2.

## PROVED H2.8 — excluding a stationary kernel and one line alternative

In **any minimum non-escaping witness**, \(H_M\not\le D\).
Indeed \(r>0\) since otherwise \(U=W=R\) and all \(B(G_i)=R\)
by \(C_P(N)=Z(N)\) (r6, applicable to every witness); this descends.
Here \(B(G_i)\) denotes \(\Omega_1 Z(G_i)\). The common codimension
\(d\) is positive, since if zero \(W\) is fixed by all of \(P\).
If \(d\ge2\), replacement gives \(H_{G_i}=H_N\), and the descent
in H2.2 works regardless of \(r\). The same is true if \(d=1,b=1\).

Suppose \(d=1,b=2\) and \(H_M\le D\). Then
\(\mathcal C(M)=\mathcal C(N)\) by inclusion and isomorphism.
Use \(B=K_M=K_N,\ H=H_M=H_N\) and the lifts \(h_i\) as above.
No \(h_i\) is in \(M\), since otherwise \((H_{G_i},K_{G_i})\)
would optimize in \(M\) outside \(D\). Since \(h_i^2\in H\le D\),
all three project to the order-two element of \(P/M\). Thus
\(y=h_1h_2h_3\notin H\). Each action difference on \(B\) has
image the order-two line \([W,h_i]\), by \(B=K_{G_i}W\).
If \(r=2\), the three rank-one actions on \(W\) have distinct
kernels (pairwise intersection \(R\)) and a common image line:
commutation makes each preserve and hence fix the image line of
each other, and the sum of maps with distinct kernels and distinct
image lines would have rank two. The action of \(y\) on \(B\)
then has rank at most one after subtraction, impossible. These are
all cases since two fixed hyperplanes intersect in \(R\).
For \(r=1\) H2.7 gives \([B,y]=Z\), so
\([B,M]\le[B,P]=[B,N]\). Equality by isomorphism and
\([K_{G_i},G_i]=[B,N]\) yield descent by this nontrivial group.

There is a further restriction when \(r=d=1,\ b=2,\ m(D)=m(M)\)
and \([H_M:H_D]=2\). This includes the \(q=2\) case of c3 H5.5.
Here \(H_M\) projects onto a line \(v_0\), and \(H_N\) projects
onto the even line of \(N/D\) (otherwise its pair would optimize
inside \(D\)). Put \(I=K_M\cap K_N\). The two least members are
distinct hyperplanes in \(K_D\), since \(W\le K_N\) and \(H_M\)
moves \(W\); hence \(K_N=I W\). The product \(H_M H_N\) paired
with \(I\) optimizes in \(G_0\): \(H_M\cap H_N=H_D\) and the two
factors centralize \(I\). Thus \(K_{G_0}=I,\ H_{G_0}=H_M H_N\).
Choose \(h_0\in H_M\setminus D\), and lifts \(h_1,h_2\) on the
other lines. Call a lift even if its projection in \(P/M\) is
zero or of order two. An even lift can be chosen in \(M\) by
multiplication by an element of \(H_N\).

At least one of \(h_1,h_2\) is even. Otherwise \(y=h_0h_1h_2\)
is in \(D H_N\). If the three least members coincide, each
\([I,h_i]=1\); if distinct, \([I,y]=[K_N,y]=Z\le[I,D]\),
since \(W\) centralizes \(y\) and \(H_N\) centralizes \(I\).
In either case \([I,h_1]\le[I,D]\). Modulo the \(P\)-normal
subgroup \([I,M]\), both \(M\) and the odd lift \(h_1\) centralize
the image of \(I\), so \([I,N]\le[I,M]\). Therefore
\([K_N,N]=[I,N]\le[K_M,M]\), again equality and descent by
H2.7. This subgroup is nontrivial, since \(H_N<N\) by its
order-two projection and \(C_N(K_N)=H_N\).

Finally, if the three least members coincide, the lift chosen
in \(M\) centralizes \(I\) of index two in \(K_M\), yet lies
outside \(H_M\), contradicting greatestness. Thus **the line case
requires independent characters, \(m(P)=m(N)\), and at least one
additional even lift.** In particular the common-character branch
with \(s\ge2\) must have \(q=4\).

## PROVED H2.9 — full projections give a common commutator

In a minimum non-escaping witness with \(d=1,\ s\ge2\), suppose
\(H_N D=N\). Then **\(H_D=D,\ H_M=M,\ H_N=N,\ H_{G_v}=G_v\)**.
This works also when \(r=1\), without a hypothesis about how
\(K_M,K_N\) intersect. Indeed the replacement giving \(m(D)=m(M)\)
in H2.3 uses only the two stated bounds. It gives
\(H_M\cap D=H_D,\ K_D=K_M S\), so \([H_M:H_D]\le4\).
By isomorphism and the full projection equality holds and
\(M=D H_M\). Thus \(s=2\) and \(K_N\cap S=W\), since centralizing
\(H_N\) in \(S\) now means centralizing \(N\). Hence \(K_D=K_N S\)
as well, by index four. Consequently
\[
[K_M,M]=[K_M,D]=[K_D,D]=[K_N,D]=[K_N,N].
\]
The right side equals \([K_{G_i},G_i]\) by H2.7's elementary
commutator calculation if \(b=2\), valid here also for \(r=2\).
If \(b=1\), the same kernel rule \([K_X,X]\) need not agree on
overgroups. Instead that case is already impossible by H2.1–3:
the upper cover argument only needs \(d=1,\ s\ge2\), and contradicts
full cyclic projection. Thus descent forces \([K_D,D]=1\), i.e.
\(H_D=C_D(K_D)=D\). The other equalities follow by orders.

## PROVED H2.10 — a Frattini deficit (every Case-2 marking as specified)

Assume \(M\simeq N\), \(R=\Omega_1 Z(P)\le D\), \(W\le D\) and
\([W:R]=2\); no minimality is needed. Write
\(A_0=\Phi(M), B_0=\Phi(N), T_0=A_0\cap B_0,\ Z=[W,M]\).
Then \(Z\le R\cap A_0\) and
\[
 Z\not\le B_0\quad\Longrightarrow\quad
 [A_0:T_0]\ \ge\ 2[Z:Z\cap B_0].
\]
In particular **\(\Phi(P)\ne B_0 Z\)**. Indeed \(A_0\le D\),
but \(B_0\not\le D\) since it contains \(t^2\), and the two have
equal size. Therefore
\[
2[R\cap B_0:R\cap T_0]\le[B_0:T_0]=[A_0:T_0].
\]
If \(Z\not\le B_0\), then \(W\cap B_0=R\cap B_0\), since an
element outside \(R\) would generate \(W\) with \(R\) and \(B_0\)
is normal. By isomorphism
\(|R\cap B_0|=|U\cap A_0|\ge|R\cap A_0|\), proving the inequality.
For the final assertion \(B_0<\Phi(P)\) by the same order and
containment argument, and \([A_0:T_0]\le[\Phi(P):B_0]\).

One application in the full-top case of H2.9 with \(r=1\) is
that alternative 3 of H2.7 would require \(K_P\cap N>R\).
Otherwise \(|K_P|=4|R|\), so \(m(P)=4m(N)\), \(K_N=W\)
give \([P:H_P]=2\). Since \(w\in W\setminus R\) moves \(K_P\),
\(P=H_P\langle w\rangle\), whence \([K_P,N]\le Z\).
Every \(G_i\setminus N\) has an involution in a minimum witness:
if none do (they have equal counts), all involutions of \(M\)
lie in \(D\), and the same follows in \(N\) by counts. Then the
subgroup generated by involutions is common in both kernels and
all overgroups, giving descent. Now \(G_i/N\) splits by such an
involution and \(\Phi(G_i)\le B_0 Z\), since \(P=K_P N\) and
\([N,P]\le B_0 Z\). The \(G_i\) cover \(P\), so their squares
generate \(\Phi(P)\), contradicting the deficit.

Equivalently useful for the minimum \(r=1\) branch: if all three
actions on \(N/\Phi(N)\) have rank one after subtracting the
identity, then \([W,P]\le\Phi(N)\). Indeed the commuting rank-one
differences fix each other's image lines pointwise, so the third is
the sum of the first two. With exterior involutions as above, their
images generate \(\Phi(P)/B_0\) by squaring in each split extension.
If these lines coincide, any nonzero image on \(W\) generates that
whole quotient; if they differ, the rank-one sum forces a common
kernel, and again any nonzero image on \(W\) generates the quotient
under the three actions. Both contradict H2.10.

## COMPUTED — supplementary checks and coverage limits

Reproduce from `research\mo-163306` with
`.\cosci\c4\test1\run.ps1 <basename>` (GAP 4.16.1 via bundled
`cygpath`/bash, hard limit below ten minutes per call). Logs have
the matching `.out` names. Group and archive prefixes are CPU capped,
so counts may vary. No complete witness occurs in this range; checks
of local hypotheses do not check the minimality implications themselves.

* `scan` used all groups at 16–32, then 79, 355, 218, 55 inputs
  at 64–512. The 128/256 inputs are from the archived pair lists;
  the 512 inputs are three product controls and a SmallGroups stride.
  There were 32, 96, 3172, 296, 112 matched kernel markings from
  32 through 512, **none** with \(m(D)=m(M)\). `archive` supplements
  this with every order-64 group, reverse archived prefixes (132
  and 48 at 128 and 256) and 30 distinct 512 IDs from the first 50
  `TRIPLE` records of worker 0. The latter run has 31, 0, 13, 16
  locally admissible planes, 150 exterior optimal coordinates, and
  6285 strict-index tests. Samples can overlap; abelian groups and
  groups of generator rank greater than five are skipped.
* `sections` checks the length formula in 45, 297, 295, 128, 15
  equal-weight sections from 32 through 512, and H2.4's strict
  interval calculation in 11, 29, 11, 11, 11 escaping-least sections.
  The index-four primitive cover did not arise there. `local` supplied
  four positive cover controls, including non-elementary bases.
  `cyclic` checks the cyclic half in equal-size local endpoint cases;
  at 128 it includes 72 mixed-projection cases. `operator` checks the
  H2.6 index-two obstruction after choosing a basis with the restriction
  to \(I\) a single size-two Jordan block plus trivial summands and
  the two-dimensional quotient in Jordan form. Orders 16–512 have
  8, 32, 128, 512, 2048, 8192 rank-two squares. Every possible
  commuting injection agrees with the square on the nonzero fixed
  quotient vector, ruling out the pencil.
* `exchange` tests the two elementary factors and the characteristic
  identities on seven local sections of orders 64–4096, with nontrivial
  third commutator and Frattini-square terms at 1024 and 2048. The
  dihedral products here test only the algebraic decomposition, not
  that their ambient group is its own greatest CD member.
  `comm` tests the full-projection commutator identity on eight cyclic
  and plane sections, with nontrivial outputs in both families.
* `triple` checks the rank-one alternatives on samples at 16–512 and
  realizes all three ratios \(4,2,1\) in the single-section groups
  SG(32,27), SG(64,73), SG(256,55999), respectively. These have
  elementary abelianization and are not proposed witnesses.
  `phi` checks the Frattini index inequality on 188, 2152, 6288,
  1089 markings at 64–512, requiring just equal Frattini orders
  and \(R\le D\) initially. Among the further matched central
  dimensions and non-escaping \(W\), 8, 376, 28 had \(r=1\) at
  128–512. None had \(Z\not\le B_0\); the quantitative nonzero
  case therefore rests on the argument, not those examples.
* `near` tests the marked c1 cross, stem, axis1, axis2 and h1weak
  controls. Cross and stem have equal kernel/base optimum and two
  of three lines passing H2.1's local test; the third has a larger
  greatest member. An initial attempt at full polar enumeration for
  the r8/r9 controls reached the time limit. `normal` instead completes
  all seven r8 and three r9 files: for normal \(X\) its two extremal
  members are \(P\)-normal. Thus it suffices for \(m,H,K\) to intersect
  cores of element centralizers (centralizers of normal closures),
  since the centralizer of each extremal member is obtained this way.
  This is not an enumeration of all CD members. Only `cand_chain_24`
  and `cand_chain_44` pass all three local hypotheses; both have
  unequal kernel weights. The scripts check the specified or recovered
  markings, not every alternate marking on each near miss.

## DEAD_END / CONJECTURED / WITNESS

The strict ratio-four interval in H2.4 need not exhaust the base
lattice, even with the specified elementary-centre action. `proper`
constructs a local control SG(128,2264) with base of order 32 and
\(|K_D|=8,\ |H_D|=32,\ T W=F W\) of order 16. Its abelianization
is elementary. Thus equating those interval endpoints would create
a false shortcut to a common derived subgroup.

The plane-transport alternatives still allow commuting atoms, or
different central Frattini subgroups of the two greatest members.
There is no proof here that an isomorphism preserves a nontrivial
common subgroup in these residual cases. The \(s=1\) intervals and
the other rank-one branches also remain open, as does escaping \(W\).
No conjectural exclusion is being used. No new candidate witness
was proposed, so no new evaluator score or Lean solution is claimed.
