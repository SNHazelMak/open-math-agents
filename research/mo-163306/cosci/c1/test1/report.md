# H4 — crossed central covers

## PROVED: exact gluing criterion

Fix a marked finite group $Q$ with subgroups $U,W$ of equal order. Write $A=C_2$. Suppose their inverse images under a central extension $P\to Q$ with kernel $A$ are abstractly isomorphic. Transport both projections to a single group $Y$ and call their kernels $L,T$. If $L=T$, we necessarily have an isomorphism of bases $U\to W$ identifying the two restriction classes. Otherwise $L\cap T=1$. Then $Y$ embeds by its two projections in $U\times W$; its image lands in the fiber product over $R=Y/(LT)$, which has order $|U||W|/|R|=|Y|$. Thus the image is the whole fiber product. In particular there are central involutions $z\in U,w\in W$ (images of $T,L$) and an identification $U/\langle z\rangle\simeq W/\langle w\rangle$. Conversely any such identification gives this double cover with distinct central projection kernels. This works even if $U\simeq W$: one must not skip either option in that case. For elementary abelian $A$ of larger rank the same proof gives the fiber product **after** factoring $L\cap T$; this does not automatically solve the residual lifting problem.

An identification in the second case determines the two required extension classes: pull back $W\to R$ along $U\to R$, and vice versa. Compare the kernel pair and two edges of a spanning tree of the overgroup triple. For each edge choose one of the two kinds of gluing above. In the first kind require equality of restriction classes up to the chosen base isomorphism; in the second prescribe both restriction classes. A single ambient extension exists with these gluings iff the resulting affine linear system on $H^2(Q,A)$ is consistent. Indeed a section with identity at 1 gives multiplication $(x,a)(y,b)=(xy,a+b+c(x,y))$; associativity is the linear cocycle equation and changing section adds a coboundary. Restriction and pullback are linear, and equality modulo coboundaries is exactly equivalence preserving projection and kernel. Thus consistency is sufficient as well as necessary; abstract isomorphisms on distinct edges need not agree on overlaps. For fixed bases of larger elementary abelian kernels the same restriction argument works with fully specified extension classes.

## PROVED: stem reduction and a search on much smaller parents

Suppose $J=M'\cap N'\ne1$. It is normal in $P$, hence contains a central involution (the conjugation orbits of size greater than one are even). More generally it contains subgroups normal in $P$ of every order $2^k\le |J|$, by induction in the quotient. Quotienting by any of them preserves the abelianizations of **all five** marked subgroups and the ambient group, since $J\le N'\le G_i'$. In a single central step every gluing of the second kind must use $z\in U', w\in W'$; both projection kernels are in $Y'$. In addition the fiber product must have derived group of size $2|U'|$. These are necessary only for a stem step, but every witness with $J\ne1$ has such a step. No unproved claim about descent of isomorphisms is needed.

For an order-1024 witness under the recorded bounds $|M'|=|N'|\ge16$, $|P'|>|M'|$, and $MN=P$, one has $|D|=64$ and $|J|\ge |M'||N'|/|P'|\ge4$. It suffices to start at order 256, or 128 when $|P'|=32$. The quotient markings have equal abelianizations in both comparisons even if neither comparison holds abstractly. A search over these parents must keep non-isomorphic intermediate markings until the final lift.

## COMPUTED: control reruns

From the problem root, GAP 4.16.1 with `cosci/c1/gen1/sections.g` then `cosci/c1/gen1/pairsections.g` confirmed no rank-one common cover for the indicated kernel pairs of r8 128/1621, 256/53064, 256/53089 and r7 F1 128/1617. Two of three g9_A1 overgroup pairs fail; all three SG(128,696) pairs pass the ordinary section screen. These tests concern the specified markings, not all markings.

## PROVED: all-depth restriction test, not just a one-step screen

Set $H=M'$, $F=N'$, $J=H\cap F$, $b=|N/F|$, $r=[F:J]=[H:J]$. Use the parent $Q=P/J$ and write bars for images in it. In particular $\bar D$ is abelian and contains $\bar H\times\bar F$. If $r>1$ this inclusion is strict: otherwise, writing $N=D\langle t\rangle$, one has $\bar F=[\bar D,t]=[\bar F,t]$ since $[H,N]\le J$. The last equality is impossible: the automorphism induced by $t$ on the nontrivial abelian 2-group $\bar F$ has nontrivial fixed points by the orbit count, so its difference from the identity is not onto. Thus

$$|Q|=4br,\qquad r>1\implies b\ge 8r.$$

In particular $b\le16$ implies $|Q|\le128$, without bounding the order of the original witness.

Let $L=J^2[J,P]$, $C=J/L$. For $J\ne1$ we have $C\ne1$: any nonzero normal 2-subgroup $B$ of a finite 2-group has $B^2[B,P]<B$ since the dual of the nonzero elementary abelian Frattini quotient has a nonzero fixed vector by the orbit count. The same argument in the quotient gives the following saturation rule:

* If $K\trianglelefteq P$, $K\le J$ and $KL=J$, then $K=J$.

Construct the universal elementary central extension $E\to Q$ with kernel $A$ by taking one coordinate cocycle for each vector of a **basis** of $H^2(Q,\mathbf F_2)$. The central extension $P/L$ is obtained by a coefficient map $f:A\to C$ because its coordinate classes are linear combinations of this basis. This map is onto: otherwise some nonzero linear functional of $C$ kills its image and the corresponding extension by $C_2$ splits; that contradicts $C\le(P/L)'$. Hence $E\to P/L$ is onto with kernel in $A$. The choice of 1-cochains identifying the extensions does not affect images of intrinsic word subgroups.

For any of the five subgroups $U$ of $P$ and any verbal subgroup $W$, let $S_W(U)=W(\widetilde U)\cap A$, where $\widetilde U$ is the preimage of $\bar U$ in $E$. Then

$$f(S_W(U))=(W(U)\cap J)L/L.$$

Indeed verbal subgroups commute with epimorphisms, and an element mapping into $C$ was already in $A$. The intersection on the right is normal in $P$ since all five $U$ are normal. Thus $J\le W(U)$ iff $f(S_W(U))=C$. In particular $S_{'}(M)$ and $S_{'}(N)$ must both map onto $C$. This converts inclusion relations in a single elementary central cover into restrictions on **arbitrarily deep, possibly noncentral** lifts. This is the key improvement over direct class enumeration.

## COMPUTED theorem (finite GAP certificate plus the preceding proofs): $|N/N'|\ge32$

This is **not** a full disproof. It implies no witness of order 1024 (and $|P|\ge2048$) when combined with the supplied round-6 bound $|N'|\ge16$. The new abelianization bound itself does not use that bound, rank or action hypotheses, or the earlier exhaustive 512 computation.

Reduction details: $MN=P$ is necessary. Otherwise $MN$ has index two, and for an element of minimum order outside $MN$, its square belongs to $N\setminus M$ by both projections. Its smaller order occurs in $M\setminus N$ by equal order profiles, hence outside $MN$ by comparing $MN$ with another overgroup and subtracting $N$, impossible. Thus $P/D=C_4\times C_2^2$. For $b\le16$ enumerate $Q$ of orders 16, 32, 64, 128 as above. An abelian $Q$ is impossible: the first subgroup of elements killed by a power of two projecting nontrivially to $Q/\bar M$ has image of order two by squaring. It therefore projects onto a line modulo $\bar N$ by equality of the kernel abelianizations. Just one overgroup contains the entire subgroup, contradicting their equal abelianizations. If $|Q'|=r$, both disjoint derived groups in $Q$ are $Q'$ itself, so $Q$ is abelian. This justifies both skips in `bases.g`.

For each group surjecting onto $C_4\times C_2^2$ (necessary abelianization generator and exponent filters), `EvTriples` uses all 2-planes in the mod-2 dual, and `EvKernelsToC4` uses all epimorphisms to $C_4$ up to inversion. Keep equal abelianizations, disjoint derived kernels, $|\bar N^{ab}|\le16$, and complementary quotients. GAP found no parent markings below 128 and 1,209 on 32 groups of order 128. None has both actual isomorphism comparisons by `IdGroup` (so $J=1$ cannot work). For $J\ne1$, `cert.g` checks these contradictions:

* **no stem (795):** one required stem space is zero.
* **derived squares (392):** $W(Y)=(Y')^2$ is trivial on all five base subgroups and one of the two kernel $S_W$ contains a required stem space. Thus $W(M)=W(N)=J$ by saturation and equal orders. Since $N\le G_i$, also $W(G_i)=J$ for all $i$. This would force both comparisons already in the parent.
* **all R (16):** $R(Y)=(Y')^2[Y',Y]$ is trivial on the three base overgroups and one of their $S_R$ contains a required stem space. Hence every $R(G_i)=J$ by saturation and equal orders, but the base overgroups are not all isomorphic.
* **two proper images (6, all SG(128,696)):** one base overgroup has trivial $R$ and $S_R$ containing the $N$ stem space, so its lift has $R=J$. The other two have nontrivial $R$ in the base and therefore their lifted $R$'s of the same order as $J$ cannot contain $J$. Their $S_R$'s must both have proper images under $f$. Yet the latter two subspaces contain a common nonzero vector $v$ of a two-dimensional required stem space $S$, and their sum contains $S$. If $\dim C=2$, $f(v)\ne0$ and both proper images are the same line, impossible. If $\dim C=1$, both are zero, also impossible. Larger dimension is excluded by surjectivity from $S$.

Reproduce from `research\mo-163306`: `.\cosci\c1\test1\run.ps1 parents` writes `parents.dat`; then `.\cosci\c1\test1\run.ps1 cert` prints the counts and asserts no unresolved markings. `coho.g` uses GAP `TwoCohomology` for the trivial one-dimensional module on the pc generators and `Extension` with the transposed basis of relation tails, i.e. one vector per power/conjugation relation. It checks sizes, epimorphism and kernel. The ambient group of this computation is a universal test device, not a candidate witness.

`check.g` rebuilds genuinely crossed fiber products from pairs of central involutions with unequal quotients and verifies the isomorphism, both maps, sizes and central kernels. It checks 6 such pairs at order 16 and 10 each at orders 32, 64, 128, 256 and 512; it also checks saturation 1,040 times (using the derived group as the normal subgroup). See `check.out`. These are samples, not the exhaustive parent certificate.

## PROVED: no central elementary intersection of index two, at any order

Here is a separate, computer-free consequence of following the **moving** central kernels. Assume
$$J\le Z(P),\quad J^2=1,\quad [H:J]=[F:J]=2.$$
Choose a smallest witness satisfying these conditions. I use two prior results: `aletheia/r2_no/draft_2.md`, Theorem 11 (no witness with derived kernel of order two), and `aletheia/r4_no/review_2.md`, further theorem (no witness with kernels of class at most two and elementary abelian derived subgroups). In particular $J\ne1$. Every quotient by a nontrivial subgroup of $J$ respected by both comparisons would still satisfy the displayed conditions, hence is forbidden. No minimality outside this family is used.

Write $V=M/D$, $N=D\langle t\rangle$, $G_v=N\langle u_v\rangle$ for a lift $u_v\in M$ of each nonzero $v\in V$, $A_v=G_v'$, $U=HF$, and $c_v=[u_v,t]$, with $[a,b]=a^{-1}b^{-1}ab$. Use $Y^2$ for the subgroup generated by squares. Put $I(Y)=\Omega_1(Z(Y)\cap Y')$.

**1. The central lines.** Both $H,F$ are central modulo $J$ since their images are normal of order two. Thus $[U,P]\le J$ is central elementary, so $U$ centralizes $P'$ (commutation with a fixed element of $U$ is a homomorphism), and $U$ is abelian. We have
$$I(M)=I(N)=J,\qquad K_v:=I(G_v)>J.$$
Indeed either kernel having larger $I$ would have central elementary derived group, precisely the excluded round-4 case. All $K_v$ contain $J$, so equality once would force equality throughout and yield the forbidden descent. Therefore $K_v\cap F=J$ since $N\le G_v$.

Write bars for reduction modulo $J$. The group $\bar D$ is abelian. In $\bar N=\bar D\langle\bar t\rangle$ the commutator with $\bar t$ on $\bar D$ has image $\bar F$ of order two. Its kernel $\bar E$ has index two in $\bar D$; equivalently $E=\{d\in D:[d,t]\in J\}$. Thus $Z(\bar N)=\bar E\langle\bar t^2\rangle$ has index four. Since any isomorphism $\phi:M\to N$ respects $J$, $Z(\bar M)$ also has index four.

**2. Ruling out $[D,M]\not\le J$.** In this case $\bar D$ has nonzero proper image in $\bar M/Z(\bar M)$: it cannot map onto since it is abelian. Commutation against $\bar D$ therefore has rank one on $V$ (the central quotient of a nonabelian group of order four modulo center is a Klein four with nondegenerate commutator pairing). Exactly two directions have $[D,u_v]J=H$, and the third has $[D,u_v]\le J$. In $G_v/F$ the subgroup $N/F$ is abelian with cyclic quotient, so $A_v/F$ is generated by $[D,u_v]F/F$ and $c_vF$. On the third direction $[u_v^2,t]=c_v^{u_v}c_v\in F$ and $[c_v,u_v]\in J$, so $[A_v:F]\le2$. Hence on the other two directions $A_v=U$, and since those two lifts generate $M$ modulo $D$, they give $P'=U$. By orders all $A_v=U$.

Each $K_v/J$ is a line of $U/J$ different from $\bar F$. Two coincide, and hence the same involution above their common line centralizes two overgroups and therefore $P$. It cannot be in $H$ by $I(M)=J$, so it is $hf$ for some $h\in H\setminus J$, $f\in F\setminus J$. If $h^2=f^2\ne1$, all five derived-square subgroups are this same nontrivial line and we descend. Otherwise $H,F$ are elementary abelian, and $\lambda=[h,-]=[f,-]:P\to J$ is a homomorphism. Let $B=\lambda(N)$ and $B_*=\lambda(M)$. These have equal nontrivial orders by isomorphism and the round-4 exclusion. Each $\gamma_3(G_v)=B\langle\lambda(u_v)\rangle$ has the same order. But $\lambda(D)\le B\cap B_*$ and $B/\lambda(D)$ is cyclic elementary, so $[B_*:B\cap B_*]\le2$. Some direction therefore gives just $B$, hence all do. This yields $B_*=B=\gamma_3(G_v)$, again a forbidden descent.

**3. The crossed quotients.** We now have $[D,M]\le J$, so $\bar D=Z(\bar M)$. As on the third direction above, $[A_v:F]\le2$. Therefore
$$[A_v:F]=2,\quad A_v=FK_v,\quad K_v=J\langle e_v\rangle,$$
where $e_v$ is an involution centralizing $G_v$. Choose $f\in F\setminus J$; by absorbing a factor of $J$ into $e_v$ we have $c_v=e_v f^{\delta_v}$, $\delta_v\in\{0,1\}$. The nonzero elements $\ell_v=\bar e_v\in\bar E$ satisfy $\ell_{x+y}=\ell_x+\ell_y$ for basis directions with product lift: $c_{x+y}=c_x^{u_y}c_y\equiv c_xc_y\bmod J$, since $[D,M]\le J$. Thus $e_xe_ye_{x+y}$ belongs to $F$, and as commuting central involutions of $N$ their product belongs to $I(N)=J$.

Set $D_*=E\langle t^2\rangle$. We have $\phi(D)=D_*$ and $D_*'=E'$ because $[E,t^2]=1$. Thus $D'=E'$ by orders, and $\phi(D')=D'$. Also $|Z(D)|=|Z(D_*)|=2|Z(E)|$, whence $D=E Z(D)$ since $Z(D)\cap E\le Z(E)$. We may choose $f=[d_0,t]$ for $d_0\in Z(D)\setminus E$. Then $f\in Z(D)$ by normality, and $[f,M]=1$: conjugating $[d_0,t]$ by $M$ changes $d_0$ by central elements and $t$ by factors of $D$, which centralize $d_0$ and $f$.

Use additive notation in the abelian groups $D_0=\bar D$, $Z=\bar D_*$, $E_0=\bar E=D_0\cap Z$. The groups $D_0,Z$ are isomorphic via $\bar\phi$ and contain $E_0$ with index two. Hence the minimum order outside $E_0$ is the same, say $2n$, by subtracting counts. Take $d\in D$ with $\bar d$ of this order outside $E_0$, and put $g=2\bar d$, $s=\bar t^2\in Z\setminus E_0$ (here $\bar t^2$ denotes the group square in $\bar N$). Choose $x=\phi^{-1}(t),y=\phi^{-1}(d)$, a basis modulo $D$, and use the lifts $x,y,xy$ as subscripts. Set $h=[x,y]$. For $w_u=\overline{u^2}\in D_0$ we have
$$\bar\phi(w_x)=s,\qquad\bar\phi(w_y)=g,\qquad w_{xy}=w_x+w_y+\bar h.$$

The quotient $G_u/K_u$ contains $N/K_u$, **not** necessarily $N/J$. Its latter subgroup has center $Z/\langle\ell_u\rangle$ because $\ell_u$ is central and disjoint from $\bar F$. The element $v_u=u d^{\delta_u}$ is central modulo $K_u$: it commutes there with $D$ and its commutator with $t$ cancels modulo $K_u$. Thus the center of $G_u/K_u$ is generated by $Z/\langle\ell_u\rangle$ and this extra element, whose square is represented by $w_u+\delta_u g$. In particular $w_u\in E_0$: the square modulo $J$ lies in $D_0$ and is central modulo the central line disjoint from $\bar F$, so is already central in $\bar N$.

**4. Detecting movement by the power threshold.** Let $B=2nZ$. The $2n$-power subgroup of the center just computed has order
$$\frac{|B+\langle n w_u\rangle+\langle\ell_u\rangle|}{2},$$
since $ng=0$. We have $nw_y=0$ and $nw_x,nw_{xy}\notin B$. Indeed, $Z[n]$ (elements killed by $n$) is contained in $E_0$, and $2Z\le 2E_0+D_0[n]$ by doubling a representative of order $2n$ outside $E_0$. Thus $Z[n]+2Z\le D_0[n]+2D_0$. Membership $nw_u\in B$ would give $w_u\in D_0[n]+2D_0$, impossible for $u=x,xy$ since $\bar\phi(w_u)$ lies outside $E_0$.

The three orders agree since $K_u$ is intrinsic. Each $nw_u$ has order at most two modulo $B$, so necessarily
$$\ell_y\notin B,\quad \ell_x\equiv nw_x,\quad\ell_{xy}\equiv nw_{xy}\pmod B.$$
Adding gives $\ell_y\equiv n\bar h\bmod B$. Hence $n=1$. In particular $2D_0=2Z=2E_0$ and
$$e_x\equiv x^2,\qquad e_y\equiv h\pmod{D^2J}.$$

**5. The involution threshold.** Since $[D,M]\le J$ is central elementary, $D^2J$ centralizes $M$. The product $e_xe_y$ centralizes $xy$ and each factor centralizes its own lift. Consequently
$$[h,x]=[e_y,x]=[e_x,y]=[x^2,y]=h^2[h,x].$$
Thus $h^2=1$, and $H,F$ are elementary abelian. We also have $[h,y]=1$, $[h,D]=1$. Put $q_M=[h,x]$, $q_N=[f,t]$; both are nontrivial by the round-4 exclusion, and $\phi(q_M)=q_N$ since $\phi(h)$ equals $f$ modulo $J$.

Fourth powering is a homomorphism in both $M,N$: in either $Y$, the derived subgroup is elementary abelian and $[Y',Y]\le J$ is central elementary. Squares centralize $Y'$, $[a^2,b]\in J$ so squares commute, and squaring $(ab)^2=a^2b^2[b,a]^b$ gives the assertion. Now $y^2\in J$ and we can adjust $x$ by an element of $D$ so its square is $e_x$ modulo $J$ by the displayed congruence and $[D,x]\le J$. Thus the subgroup killed by four in $M$ projects onto $M/D$. By equal counts and common intersection with $D$, the corresponding subgroup of $N$ projects onto $N/D$. Squaring a lift of a generator gives an involution in $N\setminus D$, hence one occurs in $M\setminus D$. It can only be over $y$: $w_x,w_{xy}\notin 2D_0$. Therefore $y^2\in D^2[D,y]$. Moreover
$$[D,y]\le D'\langle q_M\rangle$$
by applying $\phi$: $[D_*,d]\le D'\langle q_N\rangle$ since $[t^2,d]\in q_N J$ and in fact $[t^2,d]=q_N$ by $[d,t]\in fJ$ and $F^2=1$.

Finally $C_u=C_{G_u}(G_u')=\langle D,t^2,u\rangle$ since $A_u=FK_u$ and $[f,t]=q_N\ne1$. Both $C_x^2,C_y^2$ contain
$$T=D^2\langle t^4,q_M,q_N\rangle$$
by the commutators $[t^2,d]=q_N$ and $[e_x,y]=[e_y,x]=q_M$ (the square subgroup contains the derived subgroup). We have $C_y^2=T$: the preceding bounds handle $y^2,[D,y]$, and $[D,t^2],[y,t^2]\le\langle q_N\rangle$ since $[D,t]\le F$, $[y,t]=e_y f^{\delta_y}$ and $e_y$ centralizes $t$. Thus the indicated generators commute and square trivially modulo $T$ (which is normal there by these same commutator bounds, or by $D^2$ and $t^4$ centralizing the generators). But $x^2\notin T$ since $w_x\notin 2Z=2D_0$. The intrinsic centralizers cannot be isomorphic, a contradiction.

### PROVED extension: no central $J$ of index two, regardless of exponent

In a minimal witness among those with $J\le Z(P)$ and $[H:J]=[F:J]=2$, the kernels have class at most two. Otherwise $J=Z(M)\cap H=Z(N)\cap F$ by the indices. Hence $\bar M\cong\bar N$ as above. In the argument of steps 2–3 up through the bound $[A_v:F]\le2$, only the quotient modulo $J$ and the equal overgroup derived orders are used: in the first branch there is a direction centralizing $\bar D$, and in the other branch all do. In particular $[A_v:F]\le2$ always. Put $T_v=Z(G_v)\cap A_v$. Then $J\le T_v$, $T_v\cap F=J$, $[T_v:J]\le2$. Equality $T_v=J$ once would imply it throughout and make $P/J$ a witness with derived kernel of order two. Thus $[T_v:J]=2$ for all $v$.

Now either every $T_v$ contains an involution outside $J$ or none does (compare involution counts and subtract $J$). In the former case $T_v^2=J^2$ since $T_v$ is abelian, so $J^2$ is intrinsic to both kernels and to all overgroups. Factoring it out yields precisely the central elementary index-two situation just excluded. In the latter case $\Omega_1(T_v)=\Omega_1(J)$ gives a descent by $\Omega_1(J)$. This preserves the central index-two conditions; it need not preserve kernel class, which is why minimality was **not** restricted by kernel class.

It remains to exclude **class-two kernels** in this minimal witness. Thus $H\le Z(M)$, $F\le Z(N)$, $U\le Z(D)$, and $[U,P]\le J$ is central of exponent at most two because $U^2\le J$. In particular $U$ is abelian. We still have
$$F\le A_v\le U\langle c_v\rangle,\qquad c_v^2\in U.$$
Indeed modulo $F$ the commutator subgroup is generated by the images of $[D,u_v]$ and $c_v$, and $[u_v^2,t]=c_v^2[c_v,u_v]\in F$ with $[c_v,u_v]\in H$.

**Claim.** $P$ has class at most three and $\gamma_3(P)$ has exponent at most two.

First, either $H,F$ both contain involutions outside $J$ or neither does, by equal counts. In the first case $H^2=F^2=J^2=U^2\ne1$, where nontriviality uses the round-4 exclusion. The abelian $T_v=Z(G_v)\cap A_v$ all contain $J$. If $T_v^2=J^2$ once, this holds for all by orders, giving descent by $J^2$. Thus every $T_v$ contains an element outside $U$, so $c_v\in U Z(G_v)$.

In the second case $I(M)=I(N)=\Omega_1(J)$, so all $I(G_v)$ strictly contain this subgroup by minimality. If each has an involution outside $U$, again $c_v\in U Z(G_v)$ for all $v$. Otherwise there is an involution of some $I(G_v)$ in $U\setminus J$. It is $hf$ with $h\in H\setminus J$, $f\in F\setminus J$ because neither factor has outside involutions. As it centralizes $N$ and $F\le Z(N)$, we get $H\le Z(P)$. If $F\le Z(P)$ too, then $[D,P]\le U\le Z(P)$ implies $[D,P']=1$. Otherwise $[f,-]$ induces a nonzero homomorphism on $V$; at least two directions do not centralize $F$. For each of these, no diagonal involution in $U\setminus J$ can centralize $G_v$, hence $I(G_v)$ contains an element outside $U$, giving $c_v\in U Z(G_v)$ for those two directions.

In summary there is a basis with both mixed commutators centralizing $D$ (also automatic if $[D,P']=1$), and either $H\le Z(P)$ or both basis commutators belong to their respective $U Z(G_v)$. Since $X=P'$ is generated by $U$ and these two commutators (the subgroup is normal by $[D,P]\le U$), $[X,D]=1$. For a basis commutator $c$, each $[c,u]$ with $u\in M$ lies in $H$ and has square one because $u^2\in D$ and $H\le Z(M)$. Also $[c,t]\in F$. The actions of $u,t$ commute on $X$ since $X\le D$ is abelian. If $H\le Z(P)$, $[c,u]$ is central and commuting the actions gives $[c,t,u]=1$. Otherwise $c\in U Z(G_v)$ gives $[c,t]\in[U,P]\le Z(P)$, so $[c,u,t]=1$ instead. Thus both types of commutators are central. Finally $c^2=[u_v^2,t][c,u_v]^{-1}$ centralizes $t$, so $[c,t]^2=1$. Together with the bound on $[U,P]$ this proves the claim.

**Power threshold.** Write $e=\exp X\ge4$, $k=e/2$. Under the claim, each direction has a lift $u\in M$ with $u^k\in Z(P)$ (`aletheia/r8_no/draft_2.md`, Lemma 20). Here is the argument for these hypotheses. As $[X,P]$ is central elementary, $X^2$ is central, and for $r$ a multiple of four
$$ (ab)^r=a^rb^r[b,a]^{\binom r2}.$$
For $r=4$ square $a^2b^2[b,a]^b$ and use $[b^2,a^2]=[b,a]^4$; repeated squaring gives the formula for powers of two, all that is needed. Thus $r$-powering is a homomorphism for powers of two $r\ge2e$. At the first such $r$ with kernel not contained in $M$, the kernel images modulo $M,N$ have the same order by counts. The latter cannot be one line, by equal overgroup counts. Hence both have order four. Squaring a kernel element $a$ generating modulo $M$ shows $r=2e$, and $s=a^2\in N\setminus D$ has $s^e=1$. Since $[s,P]\le X^2[X,P]$ has exponent dividing $k$, $(sp)^e=p^e$.

If there is no root of $x^k=1$ outside $N$, there is none in $N\setminus D$ either by kernel counts. Then no root of $x^e=1$ can generate modulo $M$ (square it). In $N$ the subgroup generated by these latter roots is $\langle s,T_e(D)\rangle$ of index two over $T_e(D)$, where $T_e(Y)=\langle y\in Y:y^e=1\rangle$; indeed $s$ normalizes $T_e(D)$, $s^2\in T_e(D)$ and roots in $sD$ correspond to those in $D$. But $s$ gives an $e$-th root outside $D$ in $M$ by counts, hence one in each $G_v\setminus N$ by counts. Multiplying by $s$ if needed gives one in every direction in $M$, forcing $[T_e(M):T_e(D)]\ge4$, impossible. Thus the minimum order outside $N$ is at most $k$ and occurs in each direction. Such an element $p$ cannot generate modulo $M$, by squaring and using the kernel counts again. Either $p$ or $pt^2$ is the required lift: $p^k=1$, $[t^2,p]$ is central and $t^{2k}=t^e$ is central by $[t^e,w]=[t,w]^e[[t,w],t]^{\binom e2}$.

Since $M$ has class two, these lifts give
$$H^k=(D')^k\le F^k,$$
and equality holds by orders. For $e\ge8$ they also give $[u,t]^k=1$ since $\binom k2$ is even and triple commutators have exponent two. The same is true with $t$ replaced by any element. Thus $X^k=F^k$ (conjugation of commutators changes them only by central involutions), and all five derived $k$-power subgroups give a common nontrivial descent. Hence $e=4$ and $H^2=F^2=(D')^2=J^2=:S\ne1$, using $D'\le J\le H$ and the round-4 exclusion.

For the final contradiction let $C_v=C_{G_v}(A_v)$. It contains $D$ by $[X,D]=1$ and contains $t^2$ since $[X,P]$ is central elementary. If the $C_v$ are proper (simultaneously by isomorphism), each has cyclic image modulo $D\langle t^2\rangle$ since $G_v/(D\langle t^2\rangle)$ is a Klein four. That normal subgroup is central modulo $U$ inside $G_v$ by $[D,P]\le U$ and $[u_v,t^2]\in U$. Hence $D'\le C_v'\le U$, giving $(C_v')^2=S$ for every $v$. If instead $C_v=G_v$ throughout, the chosen lifts with central squares have $[u_v,t]^2=[u_v^2,t]=1$, so $A_v^2=S$ throughout. Both give a descent by $S$, since $H^2=F^2=S$. This finishes the central index-two exclusion.

## COMPUTED and DEAD_END: a sharp crossed-line example and simultaneous lift

`cand_cross.g` is an order-2048 group deliberately realizing the exceptional $n=1$ crossed-line configuration of steps 3–5. `cross.g` verifies the marked kernel isomorphism by generator images, both quotient types, $|J|=4$, $|K_i|=8$, and $Z(G_i/K_i)\cong C_2^5$ for all three. The abelianizations also agree. The last centralizer test separates them: $|C_i^2|=(8,4,8)$. Official score **19** because $|N'|=8$. This is a nonvacuous control for the final contradiction, not a witness.

`linear.g` computes restriction matrices by collecting power and conjugation tails on lifts of subgroup pc generators in the universal extension and then reducing modulo coboundaries. `fixphi.g` takes the kernel of the difference for the two inclusions related by the explicit $\phi$. Of dimension 16 in ambient cohomology, 6 dimensions preserve this particular kernel isomorphism. There are 32 simultaneous stem classes among these 64. Mask 36908 has nonzero tails in positions 3,7,10,18,21,45 in GAP's triangular order. `cand_stem.g` realizes this extension explicitly, and `stemcheck.g` verifies its projection, both kernel quotient types and the lifted isomorphism. Official score **85**, order 4096, $|N'|=16$, $|J|=8$, exact kernel match. For this marking the overgroup centers have orders $(8,16,8)$, involution counts including identity $(192,320,192)$ and centralizer-square sizes $(16,8,16)$. This marking is excluded by the new theorem even though it passed the supplied evaluator's hard filters.

`survey.g` gives a stronger failure of this route: in the universal extension of the order-2048 base, the full preimage $\widetilde J$ of the order-four intersection has trivial square subgroup and $[\widetilde J,E]$ is the line encoded by 8192. In every one of the five lifted groups $Y$, $\Phi(Y)'$ is exactly that same line, with trivial projection. Hence **no central elementary abelian extension of any rank with kernel in both derived kernels** repairs this marked base. Indeed for a simultaneous stem extension, the coefficient map is onto and the preimage of the old intersection is the new intersection. The line maps to a common intrinsic subgroup. Dividing by its image (possibly trivial) leaves a central elementary intersection of index two in each derived kernel, which the theorem excludes.

Reproduce each `.g` driver above with `.\cosci\c1\test1\run.ps1 <basename>` from the problem root, and the two scores with `.\evolve\evaluate.ps1 .\cosci\c1\test1\cand_cross.g 480` and the analogous `cand_stem.g` command. Scoring reflects the evaluator at run time, not later mathematical exclusions.

## PROVED: reduction to small exponents for class-two kernels, without any intersection-index bound

If there is a witness with class-two kernels, take one of smallest order among witnesses with kernel class **at most** two. Then
$$\exp H=\exp F=4,\qquad \exp X\in\{4,8\}.$$
Here $X=P'$. This is a reduction for a minimal example, not a claim about all such groups. The round-4 exclusion gives $\exp H=\exp F\ge4$. As $H,F$ are central in their own kernels, $J$ is central in $P$ and $U=HF\le Z(D)$. We have $[H,P]=[H,t]\le J$ of exponent dividing four and $[F,P]\le J$ of exponent dividing two: $t^4,u_v^2$ belong to $D$. Also $[D,M]^2\le D'$ by class two, so $[[D,M],t]$ has exponent at most two.

**Collection bounds.** $X$ is generated by $U$ and two mixed commutators $c=[u,t]$ for basis directions, since $[D,P]\le U$. Then $[X,D]$ is central elementary. Indeed modulo $J[2]$ both $[[D,M],N]$ and $[[D,N],M]$ vanish, so $[[M,N],D]$ vanishes by the three-subgroups identity (or commute the two actions on $D$: each fixes the other's displacement and those displacements belong to $Z(D)$). Thus $[X,X]\le J[2]$. Also $\gamma_3(P)\le U$, $\gamma_4(P)\le J$. For $u_0\in M$, $[c,u_0]^2=[c,u_0^2]\in J[2]$. Likewise
$$[c,t]^2=[c^2,t]=[c,u,t]^{-1}\in J[2],$$
since $c^2=[u^2,t][c,u]^{-1}$, $[c,u]^2\in J$ and $[c,t]\in F\le Z(D)$. These identities and the bounds on $[U,P]$ show $\exp\gamma_3(P)\mid4$, $\exp\gamma_4(P)\mid2$: the generators $[c,u_0],[c,t]$ of the third layer modulo $[U,P]$ have central squares and $[U,P]$ is central. In particular $\gamma_3(P)^2$ and $X^4$ are central.

For $a,b\in P$, $c=[b,a]$ (now not necessarily a mixed basis commutator), we have
$$
(ab)^4=a^4 b^4 c^6 z,\qquad
(ab)^r=a^r b^r c^{\binom r2}\quad(r=8,16,\ldots),
$$
where $z$ is central of order dividing two. To check this, $[b^2,a]=c^2[c,b]$ and $[b^2,a^2]=c^4z_1$ with $z_1\in Z(P)[2]$, by $\gamma_3^2,\gamma_4\le Z(P)[2]$. Likewise $[X,a^2]\le Z(P)[2]$ and $[X,a^4]=1$, since $[X,a]\le U$ and $[U,P]$ is central, with the triple commutators involving $X$ in $\gamma_4$. Squaring $(ab)^2=a^2b^2 c^b$ now gives the first formula. Repeated squaring gives the rest because $[b^r,a^r]=c^{r^2}$ for powers of two $r\ge4$ by powering the central $[b^2,a^2]$.

**Using the bounds.** If $e=\exp X\ge8$, $k=e/2$, the preceding power-threshold proof again gives lifts $u$ in every direction with $u^k\in Z(P)$. Here are the changes: powering by $2e,4e,\ldots$ is a homomorphism by the new collection formula. For $s=a^2$, individual $[s,p]$ have exponent dividing $k$ since $[a,p]^2$ and $[[a,p],a]$ commute and have orders dividing $k$. Thus the same root count and generated-root proof applies. For the even correction by $t^2$, $[t^2,g]^2$ is central, and $\binom k2$ is even; even for $k=4$ the extra correction $z$ is central. Finally $t^e$ is central by multiplying $e$ successive conjugates of $[t,w]$: these commute since they differ by elements of $U\le Z(D)$, and the exponents of the next two commutators are $\binom e2,\binom e3$, divisible by four and two respectively.

The class-two calculation gives $S=H^k=F^k=(D')^k=J^k$. If $S\ne1$, let $T_v=Z(G_v)\cap A_v$. We have $S\le T_v^k$. Equality once would hold throughout and contradict minimality by descent. Thus all $T_v$ have an element outside $U$ since $U^k=S$. As $A_v\le U\langle c_v\rangle$, $c_v^2\in U$, each $c_v$ belongs to $U Z(G_v)$, so it centralizes $D$. Consequently $[c_v,u_v]^2=1$ for the chosen lifts. Then $1=[u_v^k,t]=c_v^k[c_v,u_v]^{\binom k2}$ forces $c_v^k=1$. Thus all $A_v^k=S$ by $F\le A_v\le U\langle c_v\rangle$, a contradiction.

We have proved $H^k=F^k=1$. If $e\ge16$, then $4\mid\binom k2$ so the very same $[u_v^k,t]$ equation kills $c_v^k$ even without the centralizer argument. This gives $X^k=1$ since $X$ is generated by $U$ and the two $c_v$ and $[X,X]$ is central elementary, impossible. Thus $e=8$ and $\exp H=4$ in this branch, as claimed.
