# O1: closing plane transport by two synchronized chains

**Status: proved informally, including O1d. The same proof closes O5.** In fact the argument does not need minimality, once the indicated branch data hold. The new step is §4: run the inverse-domain chain on **both** $A$ and $D$. The last strict step exhibits the forbidden quotient without requiring the eventual stable subgroup to be normal in either kernel.

## 1. Inputs and the plane

For `leaf_O1` take `w.Branch 2 2`, `w.HM ⊔ w.N = ⊤`, `w.imageN = 2`. For `leaf_O5` instead take `w.Branch 1 1`, `w.b = 1`, the same plane and middle hypotheses, and `2 ≤ w.s`. Here $D=M\cap N$, $U=\Omega_1 Z(M)$, $W=\Omega_1 Z(N)\le D$, $S=\Omega_1 Z(D)$, $R=U\cap W$. Fix an isomorphism $f:M\to N$. Fullness gives

$$
M/D\simeq C_2^2,\qquad N/D\simeq C_4.
$$

Write $m(X)$ for the maximum of $|B||E|$ over elementwise commuting subgroup pairs in $X$, $\mathcal C(X)$ for the family of first coordinates of maximizing pairs, $H_X,K_X$ for its greatest and least members, respectively. Set $A=H_D$, $C=K_D$. We use only the following CD basics (`cosci/c4/test1/report.md`, H2.1 and H2.3). Optimal pairs are mutual centralizers. The lattice is closed under intersections and joins, the latter being products; indeed combining two optimal pairs by joining the first coordinates and intersecting the second, and vice versa, cannot decrease the product of their weights. Centralizers give the order-reversing duality, so $K_X=Z(H_X)$. The extrema are characteristic. In particular $A,C$ are normal in both $M,N$.

Here are details deriving the precise inputs needed below; these also explain why both ranks work.

* In O1 each line $G_v$ fixes exactly $R$ on $W$: the fixed indices are constant by CASETREE F11 (the centres of the isomorphic overgroups have equal elementary ranks and $C_P(N)=Z(N)$), and $r=d=2$. In O5 the same conclusion holds with $r=d=1$. Thus all three fixed indices are $4$ in O1, $2$ in O5. In both cases $[S:C_S(M)]\ge4$: in O1 already $W\le S$ has fixed index four, and in O5 use `hs` since $C_S(M)=S\cap U$.
* For a commuting pair in $G_v$, intersect both coordinates with $N$ and adjoin $W$. Each exterior coordinate costs two and gains the indicated fixed index or more on the opposite coordinate. Thus $m(G_v)=m(N)$, and in O1 the gain is strict on exterior pairs, so $H_{G_v}=H_N$. In O5 equal weight gives $H_N\le H_{G_v}$, and `hb` makes this equality.
* For a commuting pair in $M$, intersect both coordinates with $D$ and adjoin $S$. A coordinate projecting onto a line costs two and gains at least two opposite it by the action on $W$. A coordinate projecting onto the plane costs four and gains at least four since together with $D$ it generates $M$ and $D$ centralizes $S$. Thus $m(D)=m(M)=m(N)$.
* All optimal pairs of $D$ remain optimal in both kernels; in particular $K_M,K_N\le C\le A\le H_M,H_N$, and $C_M(C)=C_N(C)=A$. Also $S\le C$ since $Z(D)\le K_D$. As $H_M N=P$, we have $D H_M=M$. Applying the preceding replacement to $(H_M,K_M)$ gives the optimal pair $(H_M\cap D,K_M S)$ in $D$; its first coordinate contains $A$ and therefore equals $A$. Hence

$$
H_M\cap D=A,\quad C=K_M S,\quad [H_M:A]=[H_N:A]=4,
\quad [D,H_M]\le A,\quad H_M/A\simeq C_2^2.
$$

The commutator inclusion follows from normality of $D,H_M$ in $M$. The equality of the two indices follows by $f(H_M)=H_N$. The middle hypothesis gives $[H_N:H_N\cap D]=[H_N\cap D:A]=2$.

* There is no CD member strictly between $A$ and $H_M$: such a member projects to a line, and its dual is contained in $C_M(A)=C$ by equal weights. The pair would therefore be optimal in the corresponding $G_v$ and its first coordinate would have to lie in $H_N\le N$, impossible. Nor is there a CD member strictly between $A$ and $H_N$. Indeed the interval $[C,A]$ in either lattice is precisely $\mathcal C(D)$ by duality, since both coordinates then lie in $D$. Finite modular lattices are graded (distinct coatoms cover their meet, giving induction on interval size); by duality the total length is the common interval length plus twice the upper length. The two total lengths agree by $f$, so both upper lengths are one.

In particular this proof needs neither the rank-two operator assertion about $t-1$ nor any order bounds from earlier rounds.

## 2. No escaping iterate

This is the fixed-isomorphism observation of `L2/leaf_O1_yes.md`, rederived here. Define $S_0=S$ and $S_i=f(S_{i-1})$ while the previous subgroup lies in $D$. Put $T_0=C$ and, as long as no escape has occurred, $T_i=C\vee f(T_{i-1})$.

Inductively $T_{i-1}\in\mathcal C(D)$ and $T_{i-1}=\langle K_M,S_0,\ldots,S_{i-1}\rangle$. Thus

$$
f(T_{i-1})=\langle K_N,S_1,\ldots,S_i\rangle\in\mathcal C(N).
$$

If $S_i\le D$, joining this with $A$ cannot give $H_N$ since $H_N\not\le D$. By the cover it is contained in $A$, so $T_i\in[C,A]$ as claimed. If $k$ is the first escape, the join instead gives $H_N$; all the generators except $S_k$ are in $A$. Consequently $AS_k=H_N$. The elementary abelian group $S_k$ contains

$$
e\notin D,\qquad \ell\in D\setminus A
$$

by the middle hypothesis. For $1\le j<k$, $S_k$ commutes with $S_j$: apply $f^j$ to $[S_{k-j},S]=1$, valid because $S_{k-j}\le D$. Also $\ell$ centralizes $S$.

Let $\mathcal I$ be the **set** of cosets $xA$ with a representative $x\in D$ having $x^2=1$ and centralizing $S_1,\ldots,S_{k-1}$. There are two maps from this set to $N/H_N$:

$$
p(xA)=xH_N,\qquad q(xA)=f(x)H_N.
$$

The second is well-defined and injective by $f^{-1}(H_N)\cap D=A$; the first identifies $A$ and $\ell A$. But $q(\mathcal I)\subseteq p(\mathcal I)$. Indeed $f(x)$ centralizes $S_1,\ldots,S_k$ since $x$ also centralizes $S$. As $N/D$ is cyclic of order four, either $f(x)$ or $f(x)e$ lies in $D$. Both square to one, since $f(x)$ commutes with $e$, and both centralize $S_1,\ldots,S_{k-1}$. They represent the same $H_N$-coset. The image-size contradiction proves that no escape can occur.

## 3. The smaller chain has only full drops

Define $F_0=A$ and $F_i=A\cap f(F_{i-1})$ for $i\ge1$. These are the common duals of $T_i$: indeed

$$
C_N(T_i)=C_N(C)\cap C_N(f(T_{i-1}))
        =A\cap f(C_M(T_{i-1})).
$$

The duals agree in $D,M,N$ by equal weights for the optimal pairs in $D$. Thus every $F_i$ is in the common interval. The chain is decreasing by induction, and

$$
[F_{i-1}:F_i]=[A f(F_{i-1}):A]\in\{1,4\},
$$

since the join lies between $A$ and $H_N$ in $\mathcal C(N)$. Finiteness gives a first $n\ge0$ with $F_n=F_{n+1}$. Put $B=F_n$. Then $B=f(B)$ by containment and order, and $[A:F_i]=4^i$ for $0\le i\le n$.

## 4. The second chain and the terminal contradiction

Write $\operatorname{Sq}(X)=\{x^2:x\in X\}$, just a set. Since $D/A$ is a subgroup of $N/A$ and the square of a generator lift of $N/D$ lies outside $D$, we have

$$
|\operatorname{Sq}(D/A)|<|\operatorname{Sq}(N/A)|. \tag{1}
$$

If $n=0$, $f(A)=A$, but $M/A=(D/A)\times(H_M/A)$ by §1. The second factor has exponent two, so the isomorphism $M/A\simeq N/A$ contradicts (1).

Suppose $n\ge1$. Define $D_0=D$ and $D_i=D\cap f(D_{i-1})$. This too is a decreasing chain. The key intersection is

$$
D_i\cap A=F_i.
$$

Indeed $f^{-1}(A)\le H_M$, so a member of $D_{i-1}$ mapping into $A$ already lies in $D\cap H_M=A$. This proves the formula inductively. Now $[D_{i-1}:D_i]\le[N:D]=4$. For $i\le n$ the reverse cumulative bound follows from

$$
|D|/4^i\le |D_i|=|F_i|[D_i A:A]\le (|A|/4^i)[D:A].
$$

So equality holds throughout: $D_i A=D$ and $[D:D_i]=4^i$ for $i\le n$.

Consider $g:D_{n-1}\to N/A$ given by $x\mapsto f(x)A$. Its image has order $|D_{n-1}|/|F_n|=4[D:A]=[N:A]$, since $f(D_{n-1})\cap A=F_n$. Its kernel is $f^{-1}(F_n)=B$ by stability. In particular we need normality of $B$ **only in $D_{n-1}$**, which follows from this kernel description.

We have $D_{n-1}=D_n F_{n-1}$ by $D_n A=D$ and $D_{n-1}\cap A=F_{n-1}$. Their intersection is $B$. Furthermore

$$
[D_n,F_{n-1}]\le B,\qquad z^2\in B\quad(z\in F_{n-1}). \tag{2}
$$

To see this, membership in $F_n$ means that the element and its first $n$ inverse iterates under $f$ all lie in $A$, by the defining recursion. For $x\in D_n$, these inverse iterates of $x$ all lie in $D$. For $z\in F_{n-1}$ the first $n-1$ inverse iterates and $z$ itself lie in $A$, and the $n$th inverse iterate exists and lies in $f^{-1}(A)\le H_M$. At every position the commutator of the two entries and the square of the second therefore lie in $A$, by $[D,H_M]\le A$ and the exponent of $H_M/A$. These are exactly the iterates of $[x,z]$ and $z^2$, proving (2).

It follows that every square in $N/A$ is a square in $g(D_n)$: write an element as $g(x)g(z)$ and use (2). But

$$
g(D_n)\simeq D_n/B=D_n/(D_n\cap A)\simeq D/A.
$$

This contradicts (1). Equivalently, the last strict step forces $N/A\simeq(D/A)\times C_2^2$ at **every** positive chain length. There is no need to show $A/B$ central, to descend by $B$, or to assume that any overgroup isomorphism preserves $B$.

## 5. Split for encoding and relation to L2

For either leaf the shortest split after §1 is: first escaping iterate (closed by §2), otherwise stationary from the start (closed by (1)), otherwise positive finite terminal length (closed by §4). No residual branch remains. One can equivalently use induction with invariant $[D_i:D_{i+1}]\le4$ and $[D_i,F_{i-1}]\le F_i$, $z^2\in F_i$ for $z\in F_{i-1}$, $i\ge1$, as in (2).

For compatibility, the earlier O1 split is also exhaustive **in this order**, taking each predicate only after the preceding ones fail. Write $H_v=M\cap G_v$, $I=K_M\cap K_N$, and $\Lambda_1(X)=[K_X,X]$, $\Lambda_{j+1}(X)=[\Lambda_j(X),X]$.

1. **O1a:** the three $H_v$ are isomorphic. Then $(M;f^{-1}(D),D)$ is a smaller witness: its quotient types follow from $N/D,M/D$, the kernels are isomorphic via $f$, and its three intermediates are precisely the $H_v$.
2. **O1b:** some $j\ge2$ has $\Lambda_j(N)\ne1$ and comparable $\Lambda_j(M),\Lambda_j(N)$. Equal orders force equality, and the overgroups give the same subgroup as explained below; quotient descent contradicts minimality.
3. **O1c:** $\dim R=2$ and $[C,D],[I,N]$ are comparable. The analogous level-one descent works here.
4. **O1d:** none of the above. **Closed by §§1–4**, without any further hypothesis on level one. In particular for $\dim R>2$ the equality of the two first terms has not been excluded by the L2 argument.

For the optional O1b/c shortcuts, the rank-two cover calculation of c4 H2.3 applied on the $N$ side says any element of $H_N\setminus A$ fixes exactly $K_N$ on $C$ (a larger fixed subgroup would give an intermediate optimum or exceed the maximum). Applying it in $D\cap H_N$ gives $S\le K_N$. In O1, $[C:K_M]=4$ by equal measures, $K_M\cap S=U$ since $M=DH_M$, and $[W:R]=4$, so $S=UW$, $C=K_M W$, $K_N=IW$. Choose **$m_v\in(H_M\cap G_v)\setminus D$** by fullness of $H_M$ modulo $N$. These lifts centralize $K_M$ and $I$, and $[W,m_v]\le R$ because the involutory action on $W$ has fixed space $R$. Thus

$$
\Lambda_1(M)=[C,D],\quad \Lambda_1(N)=[I,N]\le I,\quad
\Lambda_1(G_v)=[I,N][W,m_v].
$$

Here $I$ is normal in $P$ by characteristicity of the two bottoms in the normal kernels, $M=DH_M$, $G_v=N\langle m_v\rangle$, and $S$ centralizes $D$. The extra factor is central in $P$, and the lifts centralize $I$, so all levels from two on agree for $N,G_v$. For $tD$ generating $N/D$, $t^2$ acts trivially on $S$ since its coset has a representative in $H_N$ and $S\le K_N$. Therefore $t-1$ on the normal elementary $U$ has square zero, kernel $R$ (as $P=M\langle t\rangle$) and rank two. Thus when $\dim R=2$, $R=[U,t]\le[I,N]$ since $U\le I$. The common nontrivial term in O1b or O1c is intrinsic on all five groups and normal in $P$, so quotienting preserves all the isomorphisms and quotient types (F13). This last rank argument is **not** needed for O5.

## 6. GAP checks

`leaf_O1_tests.g` (GAP 4.16.1, `-q -b --quitonbreak`) passed. It tests local implications, not the nonexistent full conjunction.

* On nonabelian SmallGroups of orders 16, 32, 64 it took all full Case-2 markings with isomorphic kernels and one isomorphism per marking. The respective counts were 0, 32, 264. There were 32 and 224 escapes at orders 32 and 64, all at the first iterate. The correction $f(x)\mapsto f(x)e$ was used 32 and 448 times. For normal trial sections $A$ with $f^{-1}(A)\cap D\le A$ and $S_{k-1}\le A$, it checked the coset image sizes modulo $A$ and $Af(A)$ and $S_k\cap D\le A$ in 32 and 224 cases. Indeed $Af(A)\cap f(D)=f(A)$ under these trial hypotheses, so the same injection applies.
* For the chain test the local assumptions are $f^{-1}(A)\cap D\le A$, $[D,f^{-1}(A)]\le A$, and $\Phi(f^{-1}(A))\le A$, with $A$ normal in both kernels. There were 32 and 712 positive-length sections, including 156 of length at least two. It checked the intersection, cost, commutator and square inclusions at every step. As required, **none** of these positive chains had all drops of index four.
* To exercise the terminal implication nonvacuously, separate direct-product controls keep $[H_N:H_N\cap D]=2$ but change $N/D$ to $C_2^2$. A shift of consecutive two-dimensional blocks with a common dihedral factor realizes lengths 0 through 5. All assertions passed, including the terminal kernel, elementary complement, Frattini-size and abelianization comparisons for positive lengths. These are prescribed sections, not asserted to be CD tops or witnesses.
