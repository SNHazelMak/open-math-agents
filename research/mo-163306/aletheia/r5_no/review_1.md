# Round 5 NO — verification of draft 1

**Verdict: no_proof.** The draft expressly does not claim a complete answer. Lemmas 1–4 and Corollary 5 are correct. The concluding YES filter does not follow, and two numerical assertions are false. Conjecture 6 remains unproved.

**Additional partial disproof, independent of Conjecture 6:** the arguments below exclude **all cyclic kernel derived groups**, and also **Klein four kernel derived groups in class at least three**. They use the earlier exclusions of Case 1 and derived order at most two. Together with the round-4 class-two result this leaves only noncyclic kernel derived groups of order at least eight. I also exclude noncentral elementary abelian kernel derived groups of arbitrary size when their intersection is trivial.

## Numbered issues

1. **Major — §4, line 139, “By Corollary 5(b) and Lemma 4”.** The automorphism must stabilize the *marked* kernel to preserve its line. If it moves $M$, it transports $c(P,M,N)$ to $c(P,\tau M,N)$ in the common space $P/N$; the three marked lines can rotate. Thus the proposed YES filter may discard precisely the orbit the search is meant to use. Only a theorem such as Conjecture 6, not the equivariance argument, would justify the unconditional filter. See the explicit control below. The restriction at line 129 would likewise apply only within whatever scope of the conjecture is actually established.
2. **Major, false computation — §4, line 126, “g10_B2, where all power statistics agree”.** `verify_near_1.out` gives counts of elements of exact orders $1,2,4,8$ equal to $(1,79,688,1280)$ on the marked line, versus $(1,79,304,1664)$ on each other line. Thus the fourth-root counts are **768 versus 384**, already separating the groups. The equal involution counts and Frattini abelianizations quoted in §3.1 are correct. A single example of a twisted count increasing in $D_8$ does not prove impossibility of a proof by power counts under these hypotheses. The cover identity also works for arbitrary element weights fixed on $P$, not only powers.
3. **Minor, false totals — §3.2, lines 110 and 115.** `cline_small.out` has 536, not 600, all-distinct full-image cases. The full-image subtotal is **5,484**, grand total **6,644**. The exact per-order totals are 0, 80, 568, 5,996 at orders 16, 32, 64, 128 respectively. Thus 5,996 is precisely the order-128 count, not a different normalization. The 1,160 line cases and their subdivision are correct.
4. **Minor — §3.1, lines 83–96.** “Only tested predicate” must be scoped to the Boolean containment/centralizing flags in `line_probe.g`. The separate `line_probe2.g` finds another selector in the first g10_A1 marking, namely $\ker q$. Also the first script skips abelian $N$, and equality of `EvInv` is not itself an isomorphism check. Keep the caveat at line 106; do not promote all 272 invariant matches to certified isomorphisms.

## Proof and computation audit

- **Lemma 1:** conjugation preserves both factors defining $M\cap C_P(D)$ and the product with $D$. The resulting image is intrinsic to the triple, not asserted to be characteristic in $P$ alone.
- **Lemma 2:** squaring on the abelian group $M/M'$ is multiplicative. Its composite modulo $W$ kills $D$, with values in $D/W$ of exponent dividing two. Both defining factors of $W$ are normal, and $D'\le M'$. The displayed commutator identity has the correct orientation.
- **Lemma 3:** in fact $[D,P]\le M'N'$ by $P=MN$. Modulo this product $D$ is central, hence the commutator is biadditive on $P/D$. Mixed commutators generate the derived quotient, have exponent dividing two, and replacing the cyclic generator by an odd power has no effect. This proves all parts, including surjectivity.
- **Lemma 4 and Corollary 5:** both quotient diagrams commute by normality and generator independence. The stabilizer of a point on a three-point set has orbits of size at most two. There is no guarantee it actually transposes the other two. The statement about *stable* alternative kernels follows by applying the same argument to each such kernel separately.
- **§4, full centralizer image:** $C_M(D)\cap D=Z(D)$, so the commuting product description and $Z(D)\le Z(M)$ follow. Normality gives $[C_M(D),t]\le C_M(D)\cap D$, and $[D,M]=D'$.

`verify_1.g` independently enumerates index-four kernels via maximal subgroups of maximal subgroups of $P/P'$. Those containing its Frattini subgroup are the elementary-quotient kernels (deduplicated by the first containing maximal); the others have a unique containing maximal. It checks the maps, normality, and the full-image consequences on all matched pairs through order 128 and samples of unmatched pairs, plus stabilizer generators on six small markings. At order 256 the sampled IDs are 1–200 and multiples of 50 from 250 to 56050; 416 matched pairs include 128 line cases. No line failure occurred. This is **not** an exhaustive order-256 test. Re-parsing all 272 blocks of `line_probe.out` confirms that only the fourth of the nine Boolean flags varies, true just on the odd line. `verify_near_1.g` independently recomputes the first marking of each candidate, including the complete element-order counts.

**Moved-kernel control.** Let $D=C_2^3$, let $t$ of order four act by a single unipotent block of size three, and put $P=(D\rtimes\langle t\rangle)\times\langle x,y\rangle$ with $\langle x,y\rangle=C_2^2$. Take $N=D\langle t\rangle$, $M=D\langle xt^2,y\rangle$. Since $t^2$ acts nontrivially, the centralizer line is $yN$. Cycling $x,y,xy$ and fixing $N$ pointwise cycles the overgroups and moves $M$. The three lines rotate. `verify_symmetry_1.g` gives $P=\mathrm{SG}(128,1613)$, kernels $\mathrm{SG}(32,46)$ and $\mathrm{SG}(32,6)$, and successive line indices $2,3,1$. This tests the **symmetry inference only**: $M\not\cong N$, so it is not a counterexample to Conjecture 6. The same script verifies both signs for the twisted-count comparison in $D_8$: four versus two for a cyclic maximal subgroup and two versus four for a Klein four maximal subgroup.

## Further partial disproof

Use Case 2 and write $H=M'$, $F=N'$, $J=H\cap F$, $R=HF$, $V=M/D$, $K=M\langle t^2\rangle$. Powers of a subgroup denote the subgroup generated by those powers. For a lift $u$ of a nonzero $v\in V$, put $c_u=[u,t]$ and $A_v=G_v'$. We use the draft's commutator convention $[a,b]=a^{-1}a^b$. By Lemma 3,

$$
[D,P]\le R,\qquad c_u^2\in R,\qquad F\langle c_u\rangle\le A_v\le R\langle c_u\rangle,\qquad K'\le R.
$$

Indeed $G_v=\langle D,t,u\rangle$, and modulo $R$ its only possible nontrivial generator commutator is $c_uR$; commutation with $t^2$ vanishes there. If $D$ is abelian we have more precisely

$$
F=[D,t],\qquad A_v=F[D,u]\langle c_u\rangle .
$$

Here $[D,t]$ is the image of the homomorphism $d\mapsto[d,t]$. The proposed subgroup for $A_v$ lies in $D$, and conjugating any of its elements by $t$ or $u$ changes it by an element of $F$ or $[D,u]$, respectively, so it is normal and the quotient is abelian.

**Minimum-order observation.** Write $2^m$ for the least order outside $N$. Equality of kernel order profiles gives identical profiles on $M\setminus D$ and $N\setminus D$. Every element outside $K$ squares into $N\setminus D$, so has order at least $2^{m+1}$. Each $G_v\setminus N$ contains the same positive number of elements of order $2^m$. Consequently

$$
S=\{k\in K:k^{2^m}=1\}
$$

cannot be a subgroup: otherwise its image in $K/D=C_2\times V$ projects onto $V$, and the intersections of this image with the two coordinate factors must have equal order, by $|S\cap M|=|S\cap N|$. If the image has order four, those intersections have orders at least two and exactly one; if eight, they have orders four and two.

**Descent used below.** If a subgroup $T$ is selected identically from $M,N$ by some isomorphism-invariant construction and identically from all $G_v$ by another, then all needed isomorphisms descend modulo $T$, which is normal in $P$ since characteristic in $N$. This is round 2 NO, `draft_2.md`, Lemma 10. The only earlier impossibility inputs needed below are round 1 NO, `draft_1.md`, Theorem 4 (Case 1), and round 2 NO, `draft_2.md`, Theorem 11 and its order bound (kernel derived order at most two). No classification theorem is needed.

### A. Cyclic kernel derived groups with nontrivial intersection

Suppose there is a witness with cyclic $H\cong F$; choose one of least order among such witnesses. Put $e=|H|=2^k\ge4$. Because the automorphism groups of cyclic groups are abelian, $P'$ centralizes both $H$ and $F$. Thus $R$ is abelian of exponent $e$, central in $P'$. Also $[P',P']\le D'\le J$ and $(P')^2\le R$, so every commutator in $P'$ is central there and has order dividing two.

If $J\ne1$, write $T$ for the common order-two subgroup of $H$ and $F$. The map

$$
v\longmapsto c_u^e\in T
$$

is well-defined and additive: $c_u^2\in R$ and $R^{e/2}=T$; the lift and product errors are in $R$ by Lemma 3; the class-two power formula on $P'$ has even commutator coefficient $\binom e2$. Its kernel contains a nonzero direction. On that direction $A_v$ has exponent $e$, whereas a nontrivial value gives exponent $2e$. Hence the map vanishes.

Now $c_u^{e/2}\in R[2]=\{r\in R:r^2=1\}$, and

$$
v\longmapsto c_u^{e/2}T\in R[2]/T
$$

is again well-defined and additive: the $R$-errors are killed modulo $T$, as are commutators since $[P',P']\le J[2]=T$. The target has order at most two because $R$ is abelian generated by at most two elements. Moreover

$$
A_v^{e/2}=T\langle c_u^{e/2}\rangle
$$

by the two bounds on $A_v$ and centrality of $R$ in $P'$. Equal orders of these power subgroups force the second map to vanish as well. Thus $H^{e/2}=F^{e/2}=A_v^{e/2}=T$ for all $v$. Descent gives a smaller cyclic-derived witness, impossible.

### B. Disjoint cyclic kernel derived groups: nontrivial action

Let $J=1$. Then $D$ is abelian, $[H,N]=[F,M]=1$ (each lies in $J$), and $R=H\times F$. Let $t$ act on $F$ by the odd exponent $a$. Since $F=[D,t]$ and $t^4\in D$, for every $d\in D$,

$$
1=[d,t^4]=[d,t]^{1+a+a^2+a^3}.
$$

Hence $e\mid(1+a)(1+a^2)$, and $a\equiv-1\pmod{e/2}$ because $1+a^2\equiv2\pmod4$. In particular $a^2\equiv1\pmod e$. If the action is nontrivial, $[F,t]=F^2$ (also for $e=4$). By $M\cong N$ the action of $M$ on $H$ has order two with the same exponent, and $D$ acts trivially. Choose $x,y$ lifting a basis of $V$ so $C_M(H)=D\langle y\rangle$.

Since $y^2\in D$ and $y$ centralizes $H$, $[D,y]$ has order at most two. Also $[y^2,t]=c_y^2[c_y,y]\in F$ with $[c_y,y]\in[D,y]$. Consequently

$$
|A_y|\le4e,\qquad A_x,A_{xy}\ \supseteq FH^2,\qquad |FH^2|=e^2/2,
$$

where subscripts denote directions. This excludes $e>8$. For $e=8$ equality forces $A_x=A_{xy}=FH^2$. The identity $c_{xy}=c_x^y c_y$ then gives $c_y\in FH^2$, since $y$ centralizes $R$. Therefore $c_y^2=[y^2,t]\in F$, so $c_y\in F H[2]$. This gives $|A_y|\le 2e$, a contradiction.

For $e=4$ the action is inversion. Thus $[d,t^2]=[d,t][d,t]^t=1$ for all $d\in D$. The group $C_N(F)=D\langle t^2\rangle$ is abelian; so too is $C_M(H)=D\langle y\rangle$. Thus $[D,y]=1$, $|A_y|\le 2e$, and again equality gives $A_x=A_{xy}=FH^2$. As above $c_y\in FH^2$, so also $A_y=FH^2$. Conjugation by $t$ inverts every element of $FH^2$; hence $[u,t^2]=c_uc_u^t=1$ for $u=x,y$. Now

$$
C_{G_v}(G_v')=\langle D,t^2,u\rangle
$$

for $u=x,y$: the indicated index-two subgroup centralizes $FH^2$, whereas $t$ does not. This intrinsic subgroup is abelian for $y$ and nonabelian for $x$ because $[H,x]=H^2\ne1$. This is a contradiction. In this subcase the distinguished direction really is the centralizer line.

### C. Disjoint cyclic kernel derived groups: trivial action

The congruence forces $e=4$. Both kernels have class two and $R\le Z(P)$. Thus $K$ has class at most two with derived exponent dividing four. Since $u^2\in D$ for $u\in M$ and $D$ is abelian, $[d,u]^2=[d,u^2]=1$ for every $d\in D$, so $[D,M]\le H^2$. Any two lifts $u,w$ of a basis of $V$ have $[u,w]$ generating $H$ (the remaining generator commutators lie in $H^2$). In particular $[u^2,w]=[u,w]^2\ne1$. There are no involutions in $M\setminus D$ or, by equal profiles, $N\setminus D$.

We need two details to count fourth powers:

- $v\mapsto c_u^4$ is additive by Lemma 3 since $D$ is abelian and $R$ has exponent four. Its values lie in $F^2$, since $c_u^2[c_u,u]=[u^2,t]\in F$ and $[c_u,u]\in H^2$. Equal exponents of $A_v$ force this map to vanish (exponent four on a nonzero kernel direction and eight on a nonzero value).
- $[c_u,t]^2=[c_u^2,t]=1$ since $c_u^2\in R$. Hence $[u,t^2]=c_u^2[c_u,t]$ has order dividing two. Also $[D,K]$ has exponent dividing two, by $[D,M]\le H^2$ and $[D,t^2]\le F^2$. Therefore $[(t^2)^i u,w]^2=[u,w]^2\ne1$ for a complementary lift $w$. No element of $K\setminus N$ is an involution, so $m\ge2$. For $m\ge3$ the class-two power formula makes $k\mapsto k^{2^m}$ multiplicative on $K$, contrary to the minimum-order observation. Thus $m=2$.

Put $L=D^4$, $b=|\{d\in D:d^4=1\}|$, $f(v)=u^4L$, $g=t^8L$ in $D/L$. Since $[D,K]$ has exponent dividing two, $(kd)^4=k^4d^4$ on $K$. Each $D$-coset there therefore contributes either zero or $b$ fourth roots of unity. In the two cosets above a nonzero direction the criteria are respectively $f(v)=1$ and $gf(v)=1$, since $(t^2u)^4=t^8u^4$. Each direction contributes equally and positively. There are no fourth roots outside $K$.

If $g=1$, all three $f(v)=1$, giving $4b$ roots in $M$ versus $2b$ in $N$. If $g\ne1$, $N$ contributes just $b$, so none of the three $f(v)$ is trivial. Hence all three equal $g^{-1}=g$ (as $t^4\in D$, $g^2=t^{16}L=1$). Thus $|M^4:L|=2$, while $t^4L$ has order four in $N^4/L$. This contradicts $|M^4|=|N^4|$ without requiring any isomorphism to preserve $L$. This finishes the cyclic case.

### D. Noncentral elementary abelian derived groups, disjoint case

Assume $H,F$ elementary abelian, $J=1$, and $[H,M]\ne1$. Again $D$ is abelian and $[H,N]=[F,M]=1$. The image of $M$ on $H$ factors through $V$, but is cyclic because it is isomorphic to the image of $N$ on $F$, which factors through $N/D$. Thus both images have order two. Choose lifts $x,y$ as in B, and set $H_0=C_H(M)$. For $u=x,xy$, $[d,u^2]=1$ implies $[d,u]^u=[d,u]^{-1}=[d,u]$, so $[D,u]\le H_0$. As $x,xy$ generate modulo $D$, $[D,M]\le H_0$. Thus $[x,y]\notin H_0$, else $M'\le H_0$. This argument holds for any lift $x$ of that direction. In particular

$$
[x^2,y]=[x,y]^x[x,y]\ne1 .
$$

Now $t^2$ centralizes $R$, $[t^2,M]\le R$, and $R$ has exponent two. Hence $t^4$ centralizes $M$. Since $y$ centralizes $R$, $(t^2x)^2$ has the same nontrivial commutator with $y$ as $x^2$ (the other factors are $t^4$ and an element of $R$). This excludes involutions in both even cosets above the $x$-direction. Thus $m\ge2$.

But $K'\le R$, and $[R,K]\le[H,M]\le H_0\le Z(P)$ because an involutory linear action in characteristic two fixes its differences. Hence $K$ has class at most three and $K'$ has exponent dividing two. Fourth powering is multiplicative: $[a^2,b]$ is central of exponent dividing two, so $[a^2,b^2]=1$, and $[a^2,K']=1$ as well. Squaring $(ab)^2=a^2b^2[b,a]^b$ gives $(ab)^4=a^4b^4$. Iterating by ordinary squares on the commuting fourth powers shows $S$ is a subgroup, a contradiction.

### E. Noncentral Klein four derived groups with intersection

Suppose $|H|=|F|=4$, both elementary abelian, $[H,M]\ne1$, and $J\ne1$. Conjugation by $P$ on either Klein four group has image of order at most two ($|\mathrm{GL}_2(2)|=6$). The nontrivial action fixes a unique line and its commutator image is that line. When $H\ne F$ it is $J$ in both groups by normality; when $H=F$ it is the same line for both nontrivial restricted actions. Call it $T$. Thus

$$
\gamma_3(M)=\gamma_3(N)=T,\quad [R,P]=T\le Z(P),\quad
T\le\gamma_3(G_v)\le R,\quad \gamma_4(G_v)\le T .
$$

The third-term bounds use $F\le G_v'\le D$ and $[D,P]\le R$. If any fourth term is nontrivial, all equal $T$ and descent is impossible by the derived-order-two exclusion. Otherwise all third terms are central in their respective groups. Choose a direction such that $M_v$ acts nontrivially on $H$, possible since these subgroups cover $M$. Then $[G_v',N]\le F$ and $[G_v',M_v]\le H$ are both central in $G_v$, hence lie in $C_F(N)=T$ and $C_H(M_v)=T$ respectively. As $G_v=NM_v$, this forces $\gamma_3(G_v)=T$. Equal sizes force the same on every direction, again giving impossible descent. Together with D this finishes the noncentral Klein four case.

## Additional test scope

`verify_cyclic_1.g` checks nine constructed controls, including $\mathrm{SG}(256,14226)$ and $\mathrm{SG}(256,4689)$ with common involution, the latter with derived exponents $(8,4,8)$. Control 9 has all three derived groups of order eight and centralizer abelianness `(false,true,false)`. Control 6 has identical fourth-root counts on the kernels and across the overgroups but fourth-power subgroup indices 2 and 8 over $D^4$. `verify_extensions_1.g` checks five controls, including $\mathrm{SG}(256,13875)$ with noncentral Klein four derived groups, a disjoint order-1024 example with outside involution counts $(0,48,0)$, and cyclic order-eight derived groups both disjoint and intersecting. Larger controls are needed: disjoint cyclic order-four derived groups force $|D|\ge16$ and equality would give $D=HF$ with $[D,t]\le F^2$, impossible. These controls test intermediate implications; they are not asserted to satisfy all witness assumptions. The arguments above, not finite sampling, are the basis of the partial exclusions.
