# Round 6 NO — review of draft 1

**Verdict: no_proof.** The draft does not claim a complete disproof. Lemmas 1–3 and Theorems 4–6 are correct. The reported absence of small configurations is false, but does not enter their proofs.

**Additional exclusion proved below:** no witness has $d(M')=2$ and $\Phi(M')=\Phi(N')$ cyclic. In particular this closes the whole residual $\Sigma$ in the draft, including noncyclic $(P')^2$. This does not settle unequal Frattini subgroups, a common noncyclic Frattini subgroup, or higher derived rank.

## Numbered issues

1. **Major for the computational claim, not for the theorems — §4, line 156.** The supplied `verify_sq.out` records only order 64. At order 128 the assertion is false: there are **144** Case-2 pairs with $d(H)=d(F)=2$ and $|P'|\ge8$, in $\mathrm{SmallGroup}(128,i)$ for $850\le i\le867$. For example, in GAP's pc presentation for $i=850$, take
   $M=\langle f_2,f_3f_5,f_4,f_6,f_7\rangle$ and $N=\langle f_1,f_4,f_5,f_6,f_7\rangle$. Then $P/M=C_4$, $P/N=C_2^2$, $MN=P$, $|P'|=8$, and $H,F$ are Klein four groups. The kernels have IDs $(32,27)$ and $(32,6)$, so this is not a witness. The lower bound for (FC) with $|H|\ge8$ remains true: (FC) forces $|F|=|H|$, and $N/D=C_4$ forces $|N/N'|\ge8$ if $N$ is nonabelian (a cyclic abelianization of a finite 2-group forces cyclicity).
2. **Minor, missing reverse inclusion — §3, line 133.** Step 2 of Theorem 5 gives only $\Psi'(G_v)\le T$. One must show that at least one selected maximal has nontrivial derived squares, for example by also requiring $Q(G_v)\le N$. The local implication fails in $G=D_{16}\times C_4$, with rotation $r$, reflection $s$, and central generator $z$ of the second factor: take $D=\langle r\rangle$, $N=\langle r,zs\rangle$. Then $G/D=C_4\times C_2$, and the intrinsic $Q=C_G(G')=\langle r,z\rangle$ is maximal and contains $D$, but $\Phi(Q')=1$ while $|\Phi(N')|=2$. This tests the proposed inference, not all the residual hypotheses.
3. **Minor, notation — Theorem 5 Step 1, line 83.** The index of $\Phi(G_v)D/D$ is four in $G_v/D$, not in $G_v$. Equivalently $[G_v:\Phi(G_v)D]=4$, giving exactly the asserted conclusion.
4. **Minor, scope — §3, line 135.** A nonabelian Sylow 2-subgroup of $\mathrm{GL}_3(2)$ shows that the proof of Lemma 1 no longer works; it does not alone show that the lemma's conclusion fails for a realizable configuration. Say “the argument breaks down” unless giving such an example.

## Independent mathematical audit

- **Inputs.** $P/D$ abelian gives $X\le D$, and $P=MN$ gives $[D,P]\le HF$ by normality. Thus $D/R$ is central and $P/R$ has class at most two. The same-factor pairings vanish modulo $R$ and mixed pairings have exponent dividing two, giving (I1), including surjectivity. The commutator of $t,u$ and $F$ are in $A_v$, and killing $R\langle c_u\rangle$ makes the image of $G_v$ abelian; this subgroup is normal since $[X,P]\le R$. This gives (I2). For (I3), the two types of isomorphisms descend separately, and $T\le D$ preserves the marked quotients. Only the **Klein-four** exclusion from (I4) is needed: round 4 NO Theorem 8 and Corollary 12 for class at most two, and round 5 NO Theorem 9(D),(E) otherwise. In the latter, the disjoint case has the fourth-power obstruction; for nontrivial intersection the two nontrivial actions on Klein groups have the same fixed line, enabling descent. No circular use of round 6 is needed.
- **Lemma 1.** The images on both two-dimensional Frattini quotients have order at most two, so $X$ centralizes both modulo $T$. In particular $[H,F]\le T$, and generation by $H,F$ gives $R^2=T$.
- **Lemma 2.** In $X/T$ the subgroup $R/T$ is central elementary abelian. Thus every square in the upper bound for $A_v$ belongs to $T\langle c_u^2\rangle$, and the lower bound supplies both generators. The index bound follows from $c_u^2\in R$. Both other bounds follow as stated.
- **Lemma 3.** The lift error is in $R$, central of exponent at most two **modulo $T$ inside $X$**; no centrality in $P/T$ is needed. The commutator correction is the pullback, along $\beta$, of the alternating commutator pairing of $X/T$ on $X/R$. This justifies both the sign convention and bilinearity.
- **Theorem 4.** Equal orders of the $S_v$ force all to equal $T$ if one does, because they all contain $T$. Descent then has derived kernel $H/T=C_2^2$. In the remaining branch any kernel vector of $\beta$ would yield a square in $T$, proving injectivity.
- **Theorem 5.** After the index notation correction, each maximal maps to a cyclic subgroup or to $\langle t^2D,uD\rangle$; the mixed pairing vanishes in all cases. The selected maximals include $N$, proving the reverse inclusion here. The two functors are preserved by arbitrary isomorphisms.
- **Theorem 6 and remark.** A normal subgroup of order two is central. Each indicated failure produces an intrinsic subgroup equal to $T$ by order, uniformly across all three groups. The nontrivial elementary square subgroup forces exponent exactly four. For $D_8,Q_8$, the conjugation image has derived subgroup equal to the inner automorphism group of order four, impossible in a 2-group of order at most eight. The automorphism orders follow by counting images of the two generators: $2\cdot4$ and $6\cdot4$, respectively.

## A. Closing the residual $\Sigma$

Assume a witness satisfying (FC) with $|T|=2$. By the draft, $H,F\cong C_4\times C_2$ and Theorems 4 and 6 apply. Set

$$
E=H[2],\qquad B=F[2],\qquad U_v=\gamma_3(G_v).
$$

Here $H[2]$ denotes the subgroup of elements of order dividing two, and similarly for $F$. Both $E,B$ are Klein groups containing $T$. The actions on the order-two quotients $H/E,F/B,E/T,B/T$ are trivial, so

$$
[H,P]\le E,\quad [F,P]\le B,\quad [EB,P]\le T.
$$

### A1. Intrinsic scalar forms

For $Y=M,N,G_v$ the map

$$
b_Y(a,b)=[a,b]^2\in (Y')^2
$$

is alternating bilinear on $Y/\Phi(Y)$ over $\mathbb F_2$. Indeed $Y'$ is abelian, its square subgroup is central elementary abelian, and the commutator product rules become additive after squaring. Homomorphisms to elementary abelian groups kill $\Phi(Y)$. For $M,N$ the target is the line $T$; for $G_v$ it is the plane $S_v$.

If $b_N$ has rank at least four, then $T$ is intrinsic in every $G_v$. In fact, for each line $L\le S_v$ take the rank of the scalar form $b_{G_v}\bmod L$. For $L=T$, commutators involving $D$ have square in $T$ by (I1) and Lemma 1. Thus the form factors through $G_v/D$ and has rank exactly two, since $c_u^2\notin T$ and $G_v/D$ is two-generated. For $L\ne T$, restriction to $N$ has rank at least four, since $T\to S_v/L$ is an isomorphism. Pullback along $N/\Phi(N)\to G_v/\Phi(G_v)$ cannot increase rank, so no injectivity assumption on that map is needed. The unique rank-two line is therefore $T$ and (I3) gives a forbidden Klein-derived witness. Hence

$$
\operatorname{rank} b_M=\operatorname{rank} b_N\le2,
$$

where the equality uses $M\cong N$.

### A2. Mixed off-diagonal commutators

Choose lifts $x,y$ of a basis of $V$. We claim $[c_x,y],[c_y,x]\in E$. First $b_M(c_x,x)=b_M(c_y,y)=b_M(c_{xy},xy)=0$, since each commutator belongs to the corresponding elementary $U_v$. Also $b_M(c_x,c_y)=0$ because $c_y\in D\le G_{xD}$ and $c_x\in A_{xD}$. Now $c_{xy}=c_x^y c_y\equiv c_xc_y\bmod H$, and $H\le\Phi(M)$. Expanding gives

$$
b_M(c_x,y)=b_M(c_y,x).
$$

If these values were nonzero, the matrix on $(c_x,c_y,x,y)$ would have zero upper-left block and invertible off-diagonal block $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$, hence rank four regardless of $b_M(x,y)$. This contradicts A1 and proves the claim.

For $u=x,y$ we also have $[c_u,D]\le E$ and $[c_u,t]\in B$, since these commutators are in $U_{uD}$ and in $H,F$, respectively. Together with the diagonal and off-diagonal bounds this gives

$$
[X,P]\le EB,\qquad [[X,P],P]\le T,\qquad [X,X]\le T.
$$

Indeed $X=\langle R,c_x,c_y\rangle$ by (I1), $P=\langle D,x,y,t\rangle$, and $EB$ is normal. For the last inclusion, modulo $T$ each $a\in X$ has all commutators central, so $g\mapsto[a,g]T$ is a homomorphism killing $P'=X$.

### A3. A characteristic containment separates two lines

The polar form in Lemma 3 is now zero. By Theorem 4, $\varphi$ is linear and injective. For any lift $u$,

$$
p_u=[u^2,t]=c_u^2[c_u,u],\qquad q_u=[c_u,u]\in E .
$$

Here $q_u$ lies in $U_v$ and in $H$, and $c_u^2$ is in the central elementary $S_v$; the displayed commutator identity follows also from $A_v$ abelian. Thus $p_u$ is an involution or identity, and belongs to $F$ since $u^2\in D$. Consequently $\varphi$ takes values in $EB/T$. Since this space has dimension at most two, injectivity forces $E\cap B=T$ and $\varphi:V\to EB/T$ is an isomorphism. In particular $p_uT,q_uT$ are the two independent coordinates in $(B/T)\oplus(E/T)$.

Take first the direction with $p_u\notin T$ and $q_u\in T$. Then $S_v=B$. **We have $U_v\le B$**: modulo $B$, the images of $F,c_u$ and every $[d,u]$ for $d\in D$ are central in $G_v$. For $F$ this follows from $[F,P]\le B$; for $c_u$ use $[c_u,N]\le F\cap U_v\le B$ and $q_u\in T$. Put $h=[d,u]$. Then $[h,N]\le F\cap U_v\le B$ and

$$
[h,u]=h^{-2}[d,u^2]\in TF\le F,
$$

since $h\in H$ and $d,u^2\in D$; also $[h,u]\in U_v$, hence it lies in $B$. These elements normally generate $G_v'$ because killing them makes $N\langle u\rangle$ abelian. Their centrality modulo $B$ proves the containment.

On the direction with $p_u,q_u\notin T$, the line $S_v/T$ is diagonal in $(B/T)\oplus(E/T)$. But $q_u\in U_v$ has a nonzero pure $E/T$ coordinate, so $U_v\not\le S_v$. This contradicts the isomorphism-invariance of

$$
\gamma_3(G)\ \le\ (G')^2.
$$

Thus **no witness satisfies (FC) with $|T|=2$**.

## B. Reduction from cyclic $T$

Assume (FC) and $T$ cyclic. The case $T=1$ contradicts (I4); order two was just excluded. For $|T|>2$, Theorem 4 says each $S_v$ has cyclic maximal subgroup $T$. If one $S_v$ is cyclic, all are cyclic and $\Phi(S_v)=T$, giving descent by $T$. Otherwise each $S_v$ is noncyclic and two-generated (adjoin one element to a generator of $T$), so

$$
|\Phi(S_v)|=|S_v|/4=|T|/2,\qquad T^2\le\Phi(S_v),\qquad \Phi(S_v)=T^2.
$$

This time descend by $T^2$, intrinsic in both kernels and all overgroups via $Y\mapsto\Phi(\Phi(Y'))$. In the quotient the derived kernels have rank two and common Frattini subgroup $T/T^2$ of order two, impossible by A. This proves the advertised cyclic common Frattini exclusion.

## GAP verification

- `review_filter_1.g` / `.out`: the order-128 counterexample and all 144 pairs. Necessarily $X=D$ and $P/X=C_4\times C_2^2$ for the stated filter. For each generating coset $tX$ of a cyclic order-four subgroup, the script takes $N=\langle X,t\rangle$ and every unordered pair of complementary order-two cosets generating $M/X$. Each actual pair occurs twice for the generator of $N/X$ and three times for the unordered basis of $M/X$, giving $864/6=144$.
- `review_checks_1.g` / `.out`: direct structural checks on 16 and 400 pairs at orders 16 and 32, then 2,928 sampled at 64. At orders 128 and 256 the script restricts to derived rank two on both sides and $|X|\ge8$. All 144 order-128 pairs satisfy (FC), 48 with index pattern $(1,1,1)$ and 96 with $(1,2,2)$. Of 1,256 sampled order-256 pairs, 684 satisfy (FC), including 32 with pattern $(2,2,2)$ and $T=1$, and eight with $|T|=2$ and pattern $(1,1,1)$. No failed assertions in the final run. The 64 and 256 samples reached their time bounds before IDs 267 and 15120 respectively; neither is exhaustive. GAP also gives automorphism orders 8 and 24 for the nonabelian groups of order eight, with Sylow 2-subgroups having derived order two.
- `review_near_1.out`: independent rerun of `verify_near.g` reproduces $64+16+64+128=272$ rows and the indicated profiles. These are matched invariants, not an isomorphism certification.
- `review_examples_1.g` / `.out`: a nonvacuous control uses two copies of $D_{16}=\langle r,s\rangle$ and a cyclic factor $\langle z\rangle$ of order four. In their direct product take $x=(r,1,1)$, $y=(1,s,1)$, $t=(s,r,z)$, $D=\langle(r^2,1,1),(1,r^2,1)\rangle$, $M=\langle D,x,y\rangle$, $N=\langle D,t\rangle$, $P=MN$. It has order 256 and distinct kernel IDs $(64,115),(64,103)$. Taking a direct product of the whole marking with $D_{16}$ gives order 4096, $H,F=C_4\times C_2$, $|T|=2$, and all three $S_v$ central Klein groups, $A_v$ abelian and $U_v$ elementary. The three coordinate pairs are $(1,0),(0,1),(1,1)$, and $U_v\le S_v$ is true, true, false. This tests the index-two branch, **not** a witness. The three scalar ranks are $2,2,4$ on each overgroup. The central product of two $D_{16}$ identifying the central involutions has order 128 and scalar rank four; multiplying by $D_{16}$ gives the unique rank-two line with other ranks four and six. The script checks the intrinsic-$Q$ caveat and cyclic maximal descent on groups of orders 16 through 256 as well.
