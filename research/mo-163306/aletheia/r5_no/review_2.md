# Round 5 NO — verification of draft 2

**Verdict: no_proof.** The draft does not claim a complete disproof. Theorems 8–10 are correct, including the exclusion of every cyclic kernel derived group. The claim of *pairwise* separation in §2 needs a further argument, and Remark 2 is false. Neither issue invalidates the main partial theorems.

**Further results below:** every witness has $M'\cap N'\ne1$, without any restriction on the derived groups. No witness has $d(M')\le2$ and $(P')^2$ cyclic. In particular **no ambient group with $P'\cong C_{2^k}\times C_2^2$ can work**, regardless of the marking. This includes the derived types of all four named near-misses. A separate quotient argument explains the marked 2+1 splits. These results do not settle the general question.

## Numbered issues

1. **Major, scope of inference — §2 line 55, Theorem 8(B) lines 200–205, §5 line 274.** Conjecture 6 asks for $G_y\not\cong G_x$ and $G_y\not\cong G_{xy}$ separately. The proof uses *three-way* equality of derived orders to infer $c_y\in FH^2$ from $c_x,c_{xy}\in FH^2$. Assuming just $G_y\cong G_x$ gives no such information on $c_{xy}$. The proof rules out a witness, but not yet a single matching pair. Control 2 below has $M\cong N$, $|A_x|=|A_y|=8$, $|A_{xy}|=16$, $c_y\notin R$, and both relevant centralizers nonabelian. It refutes the proposed discriminator under the pair of order equalities, **not** the conjecture. Section B below repairs the pairwise result.
2. **Minor for the main results, false mathematical assertion — §4 Remark 2, line 267.** For $H=C_4\times C_2$, *every* automorphism acts trivially on $H/H[2]\cong C_2$, so $(\sigma-1)H\le H[2]$. Consequently $(\sigma-1)^2=-2(\sigma-1)=0$ for every involutory action, the opposite of the draft's claim. With $J=1$, $[R,K]=[H,M]$ and this implies class$(K)\le3$. It is $\exp K'\le2$ that may fail: $K'$ contains $H$. Control 3 below realizes this with isomorphic kernels. All five nonidentity involutions of $\operatorname{Aut}(C_4\times C_2)$ gave zero squared difference.
3. **Minor, attribution — line 128.** Round 2 NO `draft_2.md` lines 145–146 already states the two-functor version with $\Theta,\Psi$, and line 340 explicitly uses distinct constructions. Lemma 7 is correct, not a new strengthening.
4. **Minor, unverified citation — line 266.** No precise reference is needed for the order-eight claim. If $H=M'$ were $D_8$ or $Q_8$, the conjugation image $B\le\operatorname{Aut}(H)$ of $M$ would be a 2-group with $B'=\operatorname{Inn}(H)$ of order four. The automorphism groups have orders 8 and 24 respectively: count images of a rotation and reflection ($2\cdot4$), or two quaternion generators ($6\cdot4$). Thus $|B|\le8$, forcing $|B'|\le2$, a contradiction. This avoids relying on a guessed section of Huppert.

## Proof audit

- **Case reduction and imported hypotheses.** The Case-1 argument compares the minimum order in $G\setminus N$ with half that order: squaring lands in $N\setminus D$, and the two profile equalities transport this back to $G\setminus N$. The earlier nonabelian and derived-order-two exclusions can also both be taken from round 4's class-at-most-two, elementary-derived theorem: a normal subgroup of order two is central. I checked `r4_no/draft_2.md` Steps 0–4 with the correction $J\le Z(P)$, and `r4_no/review_2.md` A–D. In particular the nonzero mixed images are forced by the centralizer indices; when the third term has order at least four, the conjugacy-size test recovers $W_v$, hence $E_v$, and the Frattini commutator test recovers the pair $(L,\langle b_v\rangle)$. The final line-count inequality is strict at $J_0$, and the other baseline summands coincide outside the common $D'$. No use of this round's results is required.
- **Lemmas 1–4 and Corollary 5.** The normality, square map modulo $D^2M'$, and biadditive commutator modulo $HF$ are correct. A generator change for $tD$ means an odd power, harmless in the mixed image of exponent two. The maps are natural for the stabilizer of the marked pair, not for all automorphisms. The retraction and moved-kernel example in §3 are correct.
- **Lemma 7, minimum-order lemma, Lemmas 8a–b.** Both families of isomorphisms descend independently. The image of a hypothetical torsion subgroup projects onto $V$, so its intersections with the two factors have unequal sizes, contradicting the kernel counts. The derived bounds follow by taking a normal subgroup containing the generator commutators, and when $D$ is abelian the indicated images really are subgroups. If $J=1$, the two action images are isomorphic and factor through groups of exponents two and four, the latter cyclic; hence both have order at most two.
- **Theorem 8(A).** $R\le Z(P')$ follows from the abelian automorphism groups. Thus $[P',P']\le J[2]$ by centrality of the squares. Both power maps have well-defined targets: $c_u^2\in R$ and $e/2$ is even. The second map is taken only after the first vanishes. Its product correction lies in $T$ even for $e=4$. The formula for $A_v^{e/2}$ uses both inclusions in Lemma 8a, not equality with the upper bound. Minimality applies among cyclic-derived witnesses, since the other two branches have no minimality assumption.
- **Theorem 8(B).** The norm congruence follows from surjectivity onto $F$; the odd exponent $a$ is taken modulo $e$. The order bounds are valid, including $|A_y|\le4e$ because $c_y^2\in F[D,y]$. The equality arguments for $e=8,4$ are valid under the witness hypothesis. The stronger interpretation is issue 1.
- **Theorem 8(C).** The target $F^2$ of the fourth-power map has order two. Once that map vanishes, both $[u,t^2]$ and $[D,K]$ have exponent dividing two. The complementary commutator excludes involutions in either even coset; the class-two formula excludes $m\ge3$. The fourth-root count on each $D$-coset is a fiber count for the homomorphism $d\mapsto d^4$ on $D$. The last contradiction uses orders of power subgroups, not an unjustified descent by $D^4$.
- **Theorem 9(D).** The images for $x$ and $xy$ both lie in the fixed space, giving the inclusion for all of $[D,M]$. Thus the commutator of $x^2$ with $y$ is nontrivial for every lift. The other even coset has the same obstruction because $t^4$ centralizes $M$ and $y$ centralizes $R$. With $\exp K'\le2$ the three factors of $(ab)^2$ commute, and fourth powers multiply. **9(E):** both nontrivial action images on the Klein groups fix the same line, including when $H=F$. If fourth terms vanish, choosing just one direction acting nontrivially forces the two commutator subgroups inside that line; every other third term contains it and has the same order. The descents use the correct functors. **Theorem 10** follows.

## A. Stronger exclusion: disjoint derived groups of any order

Use the draft's notation. Suppose $J=1$ in a witness. Then $D$ is abelian, $R=H\times F$, and the cross actions vanish by Lemma 8b. Elementary abelian $H$ is already excluded by Theorem 10. Hence $H$ and $F$ are abelian but not elementary abelian. Powers of groups below mean generated power subgroups.

### A1. Trivial action on the derived kernels

Here $R\le Z(P)$. Since $F=[D,t]$ and $t^4\in D$, we have $[d,t]^4=1$ for all $d\in D$, so $\exp H=\exp F=4$. For $u\in M$, $[d,u]^2=[d,u^2]=1$. Consequently $[D,M]\le H[2]$, and for **any** basis lifts $u,w$,

$$
H=[D,M]\langle[u,w]\rangle,\qquad H^2=\langle[u,w]^2\rangle,\qquad |H^2|=|F^2|=2.
$$

Thus Theorem 8(C) works with two changes: replace $[D,M]\le H^2$ by $[D,M]\le H[2]$, and replace “$[u,w]$ generates $H$” by “$[u,w]^2$ generates $H^2$.” Explicitly $c_u^2[c_u,u]\in F$ with $[c_u,u]\in H[2]$, so the same additive map $V\to F^2$ vanishes by equality of derived exponents. Then $[u,t^2]$ has order dividing two, and $[D,K]\le H[2]F^2$. This suffices for the complementary commutator, the class-two power bound and **all** the fourth-root and fourth-power subgroup comparisons in 8(C). No cyclicity is used there. This is a contradiction.

### A2. Nontrivial action

Both images have order two. Choose $x,y$ as in 8(B), write $\sigma$ for conjugation by $x$ on $H$, and write $H$ additively when applying operators. Put

$$
U=[D,x],\quad U_*=[D,xy],\quad W=[D,y],\quad W_F=[D,t^2],\quad h=[x,y].
$$

The following equalities use the **actual** kernel isomorphism, but do not require it to preserve $D$:

$$
W=C_M(H)'=(1+\sigma)H,\qquad W_F=C_N(F)'=(1+t)F,\qquad |W|=|W_F|.
$$

Indeed $C_N(F)=D\langle t^2\rangle$, and $[d,t^2]=[d,t][d,t]^t$ ranges over $(1+t)F$. Transport this equality to $C_M(H)=D\langle y\rangle$; the image of $t$ acts by the unique nonidentity action $\sigma$. Also $y^2\in D$ and $y$ centralizes $H$, so $2W=0$.

Both $U$ and $U_*$ are inverted by $\sigma$, by $[d,u^2]=1$ for $u=x,xy$. Since $[d,xy]=[d,y][d,x]$, $W$ is inverted as well. As $H=U+W+\langle h\rangle$ (kill $[D,M]=U+W$ and use the two remaining generators), $(1+\sigma)H$ is generated by $(1+\sigma)h$. Hence $|W|\le2$. Moreover $2h\in U$ by $[y^2,x]=[y,x]^2$, so $2H\le U$. Also $(\sigma-1)H\le U$, whence $W\le U$. Replacing $x$ by $xy$ proves $W\le U_*$ as well. The product formula now gives $U=U_*$.

In fact $|U|>|W|$. Otherwise $U=W$ has order two since $2H\ne0$. Then $H=U+\langle h\rangle$ and $2h$ generates $U$. But $(1+\sigma)h$ also generates $U$, so $\sigma h=h$. The action fixes $U$ too, a contradiction.

Now $A_x,A_{xy}$ contain $FU$, whereas $A_y=FW\langle c_y\rangle$ and $c_y^2\in FW$. Thus

$$
2|F||W|\ \le\ |F||U|\ \le\ |A_x|=|A_{xy}|=|A_y|\ \le\ 2|F||W|.
$$

Equality gives $A_x=A_{xy}=FU$. Since $y$ centralizes $R$, the product formula for $c_{xy}$ gives $c_y\in FU$, hence $A_y=FU$ too.

Write $E_u=\langle D,t^2,u\rangle$ and $C_u=C_{G_u}(A_u)$. Then $C_y=E_y$: the even subgroup centralizes $FU$ and every odd element acts nontrivially on $F$. Also $C_x\le E_x$ by the same odd-element test. Equal indices force $C_x=E_x$, so $x$ centralizes $U$. Since it also inverts $U$, $2U=0$. Now $[y,t^2]=c_y c_y^t\in W_F$ because $c_y\in FU$ and $t$ centralizes $U$. Consequently

$$
C_y'=WW_F,\qquad C_x'\ \supseteq\ UW_F .
$$

The first equality follows by commuting the generators of $E_y$; $WW_F$ is central there. These products have orders $|W||W_F|$ and $|U||W_F|$ since $H\cap F=1$. This contradicts $C_x\cong C_y$ and proves the exclusion.

## B. Pairwise centralizer-line theorem

In Case 2 assume only $M\cong N$, $J=1$, $H$ not elementary abelian, and $c(P)$ a line. Choose $y$ on that line and either complementary $x$. Then $D$ is abelian, $D\langle y\rangle$ is abelian, and $H=[D\langle y\rangle,x]$ is inverted by $x$ since $x^2\in D$. This is a nontrivial action; by transport $t$ inverts $F$, so $t^2$ centralizes $D$.

Suppose $G_y\cong G_x$. As above, $|A_y|\le2|F|$ and $A_x\ge F[D,x]\ge FH^2$. Hence $[D,x]=H^2$ has order two and $A_x=FH^2$. Since $H=H^2\langle[x,y]\rangle$, $H$ is cyclic of order four (iterate $H=H^2\langle[x,y]\rangle$ until the power subgroup vanishes).

For $C_u=C_{G_u}(A_u)$, we have $C_x=\langle D,t^2,x\rangle$ and $[x,t^2]=1$ since $c_x\in FH^2$ is inverted by $t$. Thus $C_x'=H^2$ while $\gamma_3(G_x)=F^2$, and their intersection is trivial. On the other line $A_y\le D$, so $C_y=\langle D,t^2,y\rangle$ as well. We have

$$
[y,t^2]=c_y^2[c_y,t]\in F
$$

because $c_y^2=[y^2,t]\in F$. This element is fixed by $t$ (it is $c_y c_y^t$ and $t^2$ centralizes $D$), hence lies in $F^2$. Thus $C_y'\le F^2\le\gamma_3(G_y)$. Either $C_y'=1$ or its intersection with $\gamma_3(G_y)$ is nontrivial. Both possibilities contradict an isomorphism. This proves the conjecture in the stated subcase, without any assumption on $G_{xy}$.

**Extension to elementary abelian $H$ of order at least four.** Again $H=[D\langle y\rangle,x]$ is inverted by $x$, now a trivial action. Thus $R\le Z(P)$, and $t^2$ centralizes $D$. Since $c(P)$ is a line, $[D,x]\ne1$. The bounds $|A_y|\le2|F|$ and $A_x\ge F[D,x]$ force $A_x=F[D,x]$ if $G_x\cong G_y$. Then $A_x$ is central and elementary abelian, so $G_y$ also has central derived subgroup of exponent two. Its subgroup $\langle D,t^2,y\rangle$ is abelian of index two, since all squares in $G_y$ are central.

But $G_x$ has no abelian subgroup $B$ of index two. If $D\le B$ then $B\le C_{G_x}(D)$, of index four: the two nontrivial actions of $x,t$ on $D$ commute, have order two, and are different since their commutator images are in disjoint groups. If $D\not\le B$ then $BD=G_x$ and $D\cap B$ is central of index two in $D$, contradicting $|D:C_D(t)|=|F|\ge4$. Thus **Conjecture 6 holds whenever $J=1$ and $|H|\ge4$**.

## C. An obstruction from the ambient derived group

**Claim.** No witness has $d(H)\le2$ and $X^2$ cyclic, where $X=P'$.

Indeed $T=H^2=F^2$ by cyclicity of $X^2$ and equality of orders. It is nontrivial by Theorem 10, since $H/H^2$ has order at most four. Conjugation by $P$ on either $H/T$ or $F/T$ has abelian image (a 2-subgroup of $\operatorname{GL}_2(2)$ or smaller), so $[X,R]\le T$. Therefore $R^2=T$, and Lemma 8a gives

$$
A_v^2=T\langle c_u^2\rangle,\qquad |A_v^2:T|\le2
$$

because $c_u^2\in R$. Equal orders inside the cyclic $X^2$ give a common $S=A_v^2$. If $S=T$, descend by Lemma 7 to derived kernels of order at most four, impossible by Theorem 10.

Otherwise every $c_u^2$ for nonzero $uD$ generates $S$, so every such $c_u$ centralizes $S$. Choose independent $xD,yD$. Then $[c_x,c_y]\in X^2\cap R$ (the quotient by squares is abelian and $X/R$ is elementary abelian). Its square lies in $T$, so it belongs to $S$ by cyclicity. Hence it commutes with $c_x,c_y$, and its square is $[c_x^2,c_y]=1$. It therefore lies in the nontrivial subgroup $T$ of the cyclic group $X^2$. Modulo $T$ the product error in $c_{xy}\equiv c_x c_y\bmod R$ is central of exponent two. Thus $c_{xy}^2\equiv c_x^2 c_y^2\equiv1\bmod T$, a contradiction.

**Consequence.** No witness has $X\cong C_{2^k}\times C_2^2$ for $k\ge1$. Only $d(H)=3$ remains after the claim, as $H[2]\le X[2]$. In that case $H[2]=F[2]=X[2]$, and $X/X[2]$ cyclic forces $H=F$ and $X/H$ cyclic. By Lemma 3, $X/H$ is trivial or of order two, and $A_v/H=\langle\beta(v)\rangle$. Order two contradicts equal derived orders since $\beta$ has a kernel line. If trivial, $H=F=A_v$ for every $v$, and descent gives abelian kernels, impossible.

## D. A common explanation of the four 2+1 splits

The following is a sufficient condition, not a general proof of Conjecture 6. Suppose $T\le D$ is normal and is the same intrinsic subgroup of each $G_v$, so an isomorphism of two overgroups would descend. This includes $T=(G_v')^2$ independent of $v$. Suppose $c(P)$ and the centralizer image in $P/T$ are both lines. They correspond: the first maps into the second and the direction space does not change.

Work **in the quotient**, suppressing bars. Assume $P$ has class at most two and $P'$ has exponent dividing two. Let $n$ be the least order in $M\setminus D$ and suppose $M,N$ have matching counts of roots of unity for powers of two through $n$. Then $n$ is also the minimum in $N\setminus D$, so no element outside $K$ has order dividing $n$. Write $b=|\{d\in D:d^n=1\}|$. Let $yD$ be the centralizer direction.

* **$n=2$:** suppose $y$ can be chosen to be an involution centralizing $D$, and some $t$ generating $N/D$ has order four. Then $s=t^2$ is a central involution outside $D$. Each of $sD,yD$ has $b$ square roots of unity. Equality of kernel counts rules out involutions in either other nonzero $M$-coset. Multiplication by $s$ duplicates the counts in each even pair. Hence $G_y$ has $4b$ square roots of unity and each other overgroup has $2b$.
* **$n\ge4$:** suppose $yD$ contains an element of order $n$. Powering by $n$ is a homomorphism by the class-two formula; write $S$ for its kernel. The image of $S$ in $K/D$ contains the order-two axis from $N/D$ and meets that axis in exactly two points. Its intersection with $V$ has the same size by the kernel counts and contains $yD$, so is exactly that line. Since the image contains the axis, it is the product of these two intersections. Each represented coset contributes $b$ roots. Again $G_y$ has $4b$ and each other $G_v$ has $2b$. In fact here the minimum-order line is determined even without a centralizer assumption.

The test in `audit_quotients_2.g` takes **$T=(P')^2$**. For every one of the 272 invariant-matched markings it checks equality with $(M')^2,(N')^2,(G_v')^2$ and computes the quotient cosets. The quotient has class two, derived exponent two and centralizer image a line in all cases. The table uses root counts **including the identity**, not exact-order counts. The two columns of counts refer to quotient overgroups.

| candidate | markings | $\lvert T\rvert$ | $n$ | $b$ | marked line | each other line |
|---|---:|---:|---:|---:|---:|---:|
| g9_A1 | 64 | 2 | 2 | 16 | 64 | 32 |
| g9_B1 | 64 | 4 | 2 | 16 | 64 | 32 |
| g10_B2 | 16 | 2 | 4 | 128 | 512 | 256 |
| g10_A1 | 128 | 4 | 2 | 24 | 96 | 48 |

For the three $n=2$ rows the coset $yZ(D)$ contains eight square roots, and $tD$ contains 32 fourth roots. For g10_B2 the two kernel counts at exponent two are 48; at exponent four both are 256, and $yD$ contributes 128 fourth roots. These checks suffice even without certifying all 272 kernel isomorphisms. In particular the equality of the involution counts in g10_B2 has a different explanation from the other three rows: all quotient involutions already lie in $D$.

## GAP verification and limits

- `audit_small_2.out` reruns `verify_1.g`: 0, 80, 568, 5,996 matched pairs at orders 16, 32, 64, 128, and 416 sampled at 256. The 1,160 line cases at 128 and 128 sampled line cases at 256 had no failure. The maps, mixed commutator and six stabilizer tests passed. `audit_structural_2.out` reruns `verify_2.g`: the 23,440 configurations and two zero specialized counters agree with §6. The latter checks alone cannot validate the specialized arguments.
- `audit_controls_2.out` reruns `verify_symmetry_1.g`, `verify_cyclic_1.g`, `verify_extensions_1.g`, `verify_near_1.g`. The moved marking, nine cyclic controls, five further controls and all first-marking profiles agree. `audit_quotients_2.g` / `.out` use all four candidates, skipping abelian $N$ and testing equality of `EvInv`, not equating the latter with isomorphism.
- `audit_disjoint_2.g` / `.out` check five larger controls with **explicit bijective kernel homomorphisms**. The first two use factors $\mathrm{SG}(128,8)$, the third $\mathrm{SG}(256,5)$. On control 2 the orders of $C_x',C_y'$ are both two but their intersections with the respective third terms have orders one and two. On control 3 ($H=C_4\times C_2$) all three derived orders are 32, yet the three derived orders of their centralizers are 8, 4, 8. Control 4 has class-two kernels with $|[D,M]|=4>|H^2|=2$; it tests the modified power argument of A1. Control 5 uses $\mathrm{SG}(256,3700)$ and has three derived orders of eight but abelian maximal counts $(0,1,0)$. None is a witness.
- `audit_squares_2.g` / `audit_squares_bounded_2.out` model $X=P'$ using groups of orders 16–256, not necessarily realized as derived groups. The script takes up to 20 eligible normal pairs per group, sampling ambient IDs at orders 128 and 256, then adds four abelian controls. There were 1,231 checks, 994 in nonabelian $X$; 172 had $|X:R|=4$, including 19 where the squares were not all in $T$. Each of the 172 had a nonzero coset with square in $T$. The order-eight automorphism checks also passed.
- **Runtime caveat:** an initial uncapped version of the auxiliary normal-pair test exceeded ten minutes at order 64 and exited on an invalid sampling range before order 128. No process was stopped or killed. Its results are not used; the corrected, bounded version above is the reproducible check.

**Still open.** The results do not exclude noncyclic derived kernels of order at least eight with nontrivial intersection in general. For example the arguments here do not settle elementary abelian rank three with noncentral kernel action and nontrivial intersection, or $C_4\times C_2$ with nontrivial intersection and noncyclic $(P')^2$. Nor do they give a general centralizer-line theorem when the quotient hypotheses of D fail.
