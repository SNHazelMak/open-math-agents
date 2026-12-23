# O5d-1 — plane transport at rank one

**Proved informally.** In fact `leaf_O5` follows without `h : O5.apart w`, so this also closes `leaf_O5d_2`. The synchronized chains of `L3/leaf_O1_draft.md` §§1–4 transfer. Below is a self-contained version with two simplifications: `b = 1` handles the overgroups directly, and starting the chains at $H_M,M$ makes even a stationary first step at $A$ part of the same terminal calculation. No comparison of commutator towers is needed.

## 1. What changes from O1

Let $f:M\to N$ be a witness isomorphism. Write $D=M\cap N$ and $G$ for any strict intermediate subgroup between $N$ and $P$. By `c.full` and the witness quotients,

$$
M/D\simeq C_2^2,\qquad N/D\simeq C_4.
$$

Write $B(X)=\Omega_1 Z(X)$, $W=B(N)$, $S=B(D)$, $U=B(M)$. By `c.safe`, $W\le D$, hence $W\le S$. Write $m(X)$ for the maximum of $|Y||Z|$ over elementwise commuting subgroup pairs in $X$, $\mathcal C(X)$ for the lattice of first coordinates attaining it, and $H_X,K_X$ for its top and bottom. Put $A=H_D$, $C=K_D$.

Here are the CD facts used (CASETREE F15), with proofs for clarity. Maximizing pairs are mutual centralizers, so centralization is an order-reversing involution on $\mathcal C(X)$. Given two maximizing pairs, join their first coordinates and intersect their second coordinates, and also perform the reverse operations. Both resulting pairs commute, and the product of their weights cannot decrease since $|Y\vee Z||Y\cap Z|\ge |Y||Z|$. Thus both maximize and both size inequalities are equalities: joins are products. This proves the lattice assertions, including existence and characteristicity of its extrema and $K_X=C_X(H_X)\supseteq Z(X)$. Isomorphisms carry these lattices and pairs to each other.

**Overgroups.** In Lean `b` is the maximum of the indices $[H_G:H_G\cap H_N]$. Thus `hb` gives $H_G\le H_N\le N$. Both coordinates of every maximizing pair in $G$ lie in $H_G$, so $m(G)=m(N)$ and $H_G=H_N$. Also $B(G)\le H_G\le N$, hence $B(G)=C_W(G)$. Since the $G$ are isomorphic, these fixed subgroups all have the same order. The definition of `d` and `c.rank.2` now give $[W:C_W(G)]=2$ on **every** line (indices are powers of two). This argument does not require a separate centralizer theorem. Unlike O1, a cost of two on a line may only gain two, not four; a strict gain must not be asserted here.

**Kernel replacement.** By `hs`,

$$
[S:C_S(M)]=[S:S\cap U]\ge4.
$$

For a commuting pair $(Y,Z)$ in $M$, replace it by $((Y\cap D)S,(Z\cap D)S)$ in $D$. The new pair commutes as $S\le Z(D)$. The loss $[Y:Y\cap D]$ is offset by the gain $[S:S\cap Z]$ on the opposite coordinate:

* For loss two pick $x\in Y\setminus D$. Then $N\langle x\rangle$ is a line, so $[W:C_W(x)]=2$. Consequently $[S:S\cap Z]\ge[S:C_S(x)]\ge2$.
* For loss four, $DY=M$ and $D$ centralizes $S$, so $S\cap Z\le C_S(Y)=C_S(M)$.

The same estimates with the coordinates switched show that the weight cannot decrease. Thus

$$
m(D)=m(M)=m(N)=m(G).
$$

Every optimal pair of $D$ remains optimal in both kernels and has the same centralizers there. In particular $K_M,K_N\le C\le A\le H_M,H_N$, $S\le C$, and $C_M(A)=C_N(A)=C$, $C_M(C)=C_N(C)=A$. By `plane`, $DH_M=M$. Replacing $(H_M,K_M)$ gives the optimal pair $(H_M\cap D,K_M S)$ in $D$ (the first coordinate already contains $A\ge S$). Therefore

$$
H_M\cap D=A,\qquad C=K_M S,\qquad H_M/A\simeq C_2^2,\qquad [D,H_M]\le A .
$$

The last inclusion follows by normality of the two subgroups in $M$. Also $A$ is normal in both kernels, being characteristic in $D$. Since $f(H_M)=H_N$, we get $[H_N:A]=4$. By `middle`, $[H_N:H_N\cap D]=[H_N\cap D:A]=2$.

**The two covers.** An intermediate CD member $A<Y<H_M$ would have image a line modulo $D$ and its dual would lie in $C_M(A)=C\le D$. This pair would maximize in $G=NY$, yet $Y\not\le N$, contradicting $H_G\le N$. Thus $H_M$ covers $A$.

For $X=M,N$ the interval $[C,A]$ in $\mathcal C(X)$ is precisely $\mathcal C(D)$: a member there and its dual are in $D$, and conversely optimal pairs in $D$ remain optimal. The maximum length of a strict chain in $\mathcal C(X)$ equals the length of this interval plus twice that of $[A,H_X]$. Indeed, cutting an interval at any member $T$, the maps $Y\mapsto Y\cap T,Y\mapsto Y\vee T$ send a chain to chains in the lower and upper intervals. Every strict step is strict in at least one image by the product-size equality above, and conversely the two longest chains concatenate. Cut at $A,C$ and use duality between $[K_X,C]$ and $[A,H_X]$. Now $f$ identifies the total lengths, so $H_N$ covers $A$ too.

These are exactly the inputs to the rest of O1. In particular, **no step below uses the rank**, any assertion that $S=UW$, or any of the optional §5 shortcuts in the O1 draft.

## 2. No escaping iterate

Starting with $S_0=S$, form $S_i=f(S_{i-1})$ as long as $S_{i-1}\le D$. Start also with $T_0=C$ and put $T_i=C\vee f(T_{i-1})$ at nonescaping steps. We claim that until the first escape,

$$
T_i=\langle K_M,S_0,\ldots,S_i\rangle\in\mathcal C(D).
$$

This holds initially by $C=K_M S$. Inductively $f(T_{i-1})=\langle K_N,S_1,\ldots,S_i\rangle$ belongs to $\mathcal C(N)$. Its join with $A$ is $A$ or $H_N$ by the cover. If $S_i\le D$, the join lies in $D$ and so equals $A$ by `middle`. Thus $T_i\in[C,A]$ and the generator description follows from $K_N\le C$.

Suppose $k$ is the first escape. The join is now $H_N$, so $H_N=AS_k$ because all earlier generators are in $A$. Choose $e\in S_k\setminus D$ and $\ell\in (S_k\cap D)\setminus A$, the latter possible since $H_N\cap D=A(S_k\cap D)>A$. Both square to one. Moreover $S_k$ commutes with $S_j$ for $1\le j<k$: transport $[S_{k-j},S_0]=1$ by $j$ applications of $f$, all defined up to that step.

Let $Q$ be the set of $x\in D$ squaring to one and centralizing $S_1,\ldots,S_{k-1}$; put $Y=\langle Q\rangle$. Then $\ell\in Q$. For $x\in Q$, $f(x)$ centralizes $S_1,\ldots,S_k$ because $x$ also centralizes $S_0$. If $f(x)\notin D$, then $f(x)D=eD$, the unique order-two element in $N/D$. Hence $f(x)e\in D$; it squares to one because $f(x)$ commutes with $e$, and still centralizes $S_1,\ldots,S_{k-1}$. In either case $f(x)\in QH_N$. Thus $f(Y)\le YH_N$, a subgroup since $H_N\triangleleft N$. This is impossible:

$$
[Y:Y\cap A]=[f(Y):f(Y)\cap H_N]
\le [Y:Y\cap H_N]<[Y:Y\cap A].
$$

The first equality uses $f^{-1}(H_N)\cap D=A$, and strictness uses $\ell$. This subgroup version of the O1 counting argument does not presume that $Q$ is closed under multiplication.

## 3. Synchronized chains, including the stationary case

Index from zero as follows (this shifts the O1 indices by one):

$$
F_0=H_M,\quad X_0=M,\qquad
F_{i+1}=A\cap f(F_i),\quad X_{i+1}=D\cap f(X_i).
$$

Both chains are decreasing, with $F_1=A$, $X_1=D$. For $i\ge1$, $F_i$ is the common dual of $T_{i-1}$ in $D,M,N$. This is true for $F_1$, and the induction is

$$
C_N(T_i)=C_N(C)\cap C_N(f(T_{i-1}))=A\cap f(C_M(T_{i-1})).
$$

Consequently all $F_i$ belong to $\mathcal C(M)$, including $F_0$, and $A f(F_i)\in[A,H_N]$ in $\mathcal C(N)$. Thus

$$
[F_i:F_{i+1}]=[A f(F_i):A]\in\{1,4\}.
$$

Let $n$ be the first index with $F_{n+1}=F_n=:B_*$; finiteness gives such an index and $n\ge1$. Then $f(B_*)=B_*$ by inclusion and order.

Three elementary invariants suffice:

1. $X_i\cap H_M=F_i$ for all $i$. This starts at zero, and $X_{i+1}\cap H_M=A\cap f(X_i)=A\cap f(X_i\cap H_M)$ because $f^{-1}(A)\le H_M$.
2. $[X_i:X_{i+1}]\le4$ by $[N:D]=4$. For $1\le i\le n$,

   $$
   |M|/4^i\le |X_i|=|F_i|[X_i A:A]\le (|H_M|/4^i)[D:A]=|M|/4^i.
   $$

   Thus all these drops are full and $X_i A=D$.
3. $[X_{i+1},F_i]\le F_{i+1}$ and $z^2\in F_{i+1}$ for every $z\in F_i$. At $i=0$ this is $[D,H_M]\le A$ and the exponent of $H_M/A$. At the next step the commutators and squares lie in $A$ by normality and $F_{i+1}\le A$, and in $f(F_{i+1})$ by applying $f$ to the preceding step's inclusions. Hence they lie in $F_{i+2}$.

## 4. Last strict drop

The homomorphism $g:X_{n-1}\to N/A$, $x\mapsto f(x)A$, has kernel $B_*$: indeed $f(X_{n-1})\cap A=F_n=B_*=f(B_*)$. Its image has size

$$
|X_{n-1}|/|F_n|=4[M:H_M]=4[D:A]=[N:A],
$$

so $g$ is onto. We have $X_{n-1}=X_n F_{n-1}$ since the intersection is $F_n$ and both final drops have index four. By invariant 3 the images of these factors commute and the second image has exponent at most two. Hence every square in $N/A$ is a square in $g(X_n)$. But

$$
g(X_n)\simeq X_n/B_*=X_n/(X_n\cap A)\simeq D/A.
$$

Therefore the **sets** of squares in $N/A$ and $D/A$ have the same size. This contradicts strict inclusion: a lift $t$ of a generator of $N/D\simeq C_4$ has $t^2A\notin D/A$. Only normality of $B_*$ in $X_{n-1}$ (as a kernel) was used. This ends the proof, including $n=1$.

## 5. Scope and mechanical checks

The common lemma for Lean can take `w`, `w.M ⊔ w.N = ⊤`, `w.W ≤ w.D`, `1 ≤ w.d`, `w.b = 1`, `w.HM ⊔ w.N = ⊤`, `2 ≤ w.s`, `w.imageN = 2`. It concludes `False`. It proves both O5 residuals and also applies in O1 after obtaining the overgroup containment and the plane bound as in the accepted O1 review. It does not give the cover in branches with `b = 2`, or the plane replacement with `s = 1`. No minimality, order bound, descent, or unverified citation is used.
