# Round 10 NO — review of draft 2

## Mechanical screen

**Verdict: wrong (a local false claim, not a refutation of Theorem 8).** Corollary 7a(c), last parenthesis, fails the subgroup test below. The draft explicitly makes no global disproof claim.

I ran all nine pre-existing `.g` files separately under GAP 4.16.1, checking the output, not merely the exit code. No file defines `Candidate()`, so there was no evaluator invocation to make.

* `coinv_check.g`: 2,067 split pairs, zero failures. `modules.g` and `modules2.g` gave the saved results apart from timings, including weak-filter counts $(24,24,9,9),(117,78,6,4),(117,78,6,4),(59,42,6,5)$. `modules3.g` reproduced 20 of 22 and Table 2. Some top-level closures give unbound-global syntax warnings; the runs reached their completion markers.
* `review_modules.g`: same orbit counts by the permutation-action method. `review_joint.g`: 256 automorphisms, 160 passing the image-size test, 96 the ranks and common cyclic quotient, 32 the norm test, all 32 with elementary image of order four. `review_planes.g`: 48 exterior lifts for each of the two order-1024 controls, 32 binary tests, 630 rank-two pencils. These models are **not** witnesses.
* `review_check.g`: all IDs through 64 and time-limited initial segments of 2,149 order-128 and 1,061 order-256 IDs, no witness or assertion failure. `t0.g` reproduced precisely the reported `iostream dead?` failure. This diagnostic is not an enumeration certificate; its output agrees with §6.
* New `review2_small.g` and `review2_small.out` test Lemma 2 on split index-two pairs (one exterior involution suffices since changing the lift acts by an inner automorphism on $N$), Corollary 3 on triples with exterior involutions and equal abelianizations, and Lemmas 4 and 6 on isomorphic Case-2 markings. I also ran the same function with `(128,90000,2278)` and `(256,45000,51000)`; see `review2_extra.out`. These are the GAP counters (a timed-out last ID can contribute individual tests before all its markings are finished):

|Order|First ID|Completed IDs|L2|C3|L4 and L6(i,ii,iv)|
|---:|---:|---:|---:|---:|---:|
|16|1|14|50|4|0|
|32|1|51|256|33|80|
|64|1|267|1761|331|568|
|128|2149|129|3794|1329|1856|
|128|2278|51|1927|1253|0|
|256|26000|377|3601|1038|480|
|256|51000|612|16181|0|0|

  No such marking had three split lines, so the simultaneous guard for 6(iii) was **not** reached. There cannot be ambient groups in this range meeting the order-4096 hypotheses. The script additionally checked all 28 eligible exponent-eight subgroups for Lemma 1, 84 order-four subgroup tests for A5 and 48 index-two subgroups of copies of $C_4^2$ for 7a. These are local tests, not evidence that a full witness exists.
* **Failed draft claim:** `review2_order8.g` independently enumerates the four weak $C_4^2\times C_2^2$ classes. Each has exactly **one** order-eight $Q$ containing $\Sigma_Z$ and projecting to $S$, always of type $[2,2,2]$, never $[2,4]$. It also checks all 24 relevant automorphisms of $C_4^2$ and all three elementary intermediate planes in the abelian product used below.
* Additional checks for the partial results below: `review2_row9.g` checks 2,520 ordered pairs on the four-space and both possible $U$ types; `review2_row10.g` checks 416 marked products of order 64 (128 nonabelian, ambient IDs 192, 194, 195 across the full test) and the possible cyclic common quotients. `review2_pencils.g` checks 48 binary triples, 24 matching the scalar-form counts, all 24 giving the elementary-case centralizer contradiction; it also checks the 24 cyclic-case inversion patterns in IV, with zero survivors. See the corresponding `.out` files.
* `review2_descent.g` tests the central elementary section used in V on 876, 9,324 and 87,186 ordered pairs of normal subgroups at orders 16, 32 and 64, and the common-Frattini product step on 109,772 marked order-64 products. No assertion failed. These are checks on local implications only.

## Numbered issues

1. **False — line 185, Corollary 7a(c), “The other order-$8$ choice of $Q$ is $C_4\times C_2$.”** In rows 10, 12 and 13, $\Sigma_Z$ is elementary of order four and has image $S$ of order four in $W$. Thus it misses $2Z\le2Y$. Every order-eight subgroup of $Z$ has index two and contains $2Z$. If it also contains $\Sigma_Z$, it is $\Sigma_Z+2Z=Z[2]$. The abstract subgroup type $C_4\times C_2$ occurs in $Z$ but is **not** a choice in this screen. Delete the parenthesis and “if moreover”: the conclusion on the two central lines is unconditional for this branch.
2. **Minor, unjustified at point of use — lines 195–200.** Round 9 Proposition 17 gives $H/J\simeq C_2^2$ and $|F/J|=4$, not $F/J\simeq C_2^2$. An abstract $M\simeq N$ need not preserve $J$. The first four steps and the start of A5 use only the order. Move the type assertion to the end of A5, where it is proved. The 96 pre-norm cases in `review_joint.g` include 64 with cyclic restricted image.
3. **Minor, scope — lines 8, 386 and 371.** Table 2 lists *sets* of allowed pairs, not a unique pair in rows 10, 12, 13. Also there are five weak $C_8$ rows with $|\Sigma_Y|=8$; “the two” in line 371 requires the restriction $Z\simeq C_4\times C_2^2$ from Proposition 17. Proposition 7 itself correctly states which two classes its own filters remove.
4. **Minor, research suggestion — line 395.** The missing square identity is not the only difference. Even for $|Q|=4$, $U$ can have different types in the weak table; $F/J$ need not be elementary and $X=HF$ does not follow from injectivity of $Q\to S$. In particular the order-eight-generator calculation B3 cannot simply be reused. See the restrictions below.

## Independent proof check

I use the previously accepted lower bound and order-4096 size restrictions (Round 9 NO, Theorems 12 and 16) as inputs. The exterior involutions follow by minimality: if absent, equal involution counts put all involutions in $D$, and the subgroup generated by them gives a common nontrivial descent. Once one exterior piece has an involution, all do. Thus the split hypotheses of Round 9 Lemma 3 and Proposition 3a apply. Reducing $Y$ modulo doubles gives $W$, and the image of $Z$ is $E$. In particular the rank and image identities (F4)–(F5) are applicable here, not merely consequences of faithfulness on the abelianization.

* **Lemma 1:** correct. In Round 9 Proposition 17, the first projection type uses the sum of the three shifted norms to put $t^4$ in $HF\Phi(D)$; in the second, $t^4F$ is the nonzero double in $Z$. Thus $A/H=2Y_M\le2U+\Delta U$. If $U$ has exponent at most four, each of its elements is a double plus an involution in $Y_M$, and $\tau$ acts by an odd scalar on $2Y_M\simeq C_4$. Both summands on the right are then elementary, impossible. The exponent is exactly eight by the embedding, giving the asserted type. The subsequent bound on $\Delta U$ and the regular-action exclusion in Proposition 17 now go through: $X<D$ by exponent, whereas regularity forces $X(B\cap D)=D$ and hence $X=D$ in either projection type. The plane forces $H/J\to S$ to be an isomorphism by orders, excluding elementary $Z$.
* **Lemma 2 and Corollary 3:** correct. In the split quotient by $N'$, the difference subgroup is normal and the quotient by it is abelian. Conversely its generators are commutators. The complement survives by the projection to $G/N$; uniqueness of elementary-divisor multiplicities permits cancellation.
* **Lemmas 4 and 6:** correct. The cyclic-quotient derived-group computation requires no splitting: quotient out the commutators with the cyclic lift and the base becomes central. Apply this to $P/H$ and $N/D'$; $D'\le J$. For Lemma 6 the lifts may be in $M$ on $Y$, so the difference on $Z$ is in $HF/F$. The two projected image equalities use (F4), and the orders use $|H|=|F|$, not an identification of their quotients by $J$.
* **Propositions 5 and 7 and Table 2:** correct for exactly the tests stated. Central inversion supplies the missing factor in the pointwise quotient stabilizer; it fuses no subgroup classes. The $M$-side enumeration by the smaller conjugation group may repeat types but misses none. The code imposes both subgroup containments and the two exact projected subgroups before matching orders and mod-two ranks. This is not a classification of realizable extensions. **Corollary 7a(a,b)** and the implications in (c) before its final parenthesis are correct: in (b) the nontrivial image of $\Phi(F)$ first forces $|\Phi(F)|=|\Phi(H)|=2$, after which $\Phi(H)\le J$ implies equality.
* **Theorem 8, A:** valid with issue 2 repaired. The involution-count argument does give an involution outside $M$. Rank-one nilpotence modulo doubles puts its norm in $2Y_M$. Since $tF$ must have order eight and $Q$ injects into $W$, $t^4H$ misses $\Delta U$. Every subgroup of $U$ of order four contains $4Y_M$, so $t^4H$ generates $2Y_M$. This forces $\Delta Y_M=\Delta U=U[2]$. Finally $2Z$ and $\langle t^4F\rangle$ are the same nonzero line in the cyclic group $2Y$, proving the two congruences for $d^2$.
* **B:** valid. The plane is fixed pointwise, giving $[H,P]\le J$ by injectivity. The two images of $e,dH$ in B3 force $\Delta(U[2])=4Y_M$; hence $T=JK$ and $[K:C]=2$. For $|K|=2$, commutation modulo $K$ on the generators $d,t,H,F$ gives $fK$ and $[H,d]K,[H,t]K$; the latter span $JK/K$ by dimension. Their actual representatives generate $J$ since $J\cap K=1$. The displayed centrality calculation is valid because $[F,D]=1$ and $H$ is elementary. In B6, central commutators with $X$ kill $P'$, and the power formula then kills $[t^4,u]$. The complement in B7 follows since $2Y\cap Z=2Z$ and $Q+2Z=Z[2]$.
* **C:** valid. In the calculation quotient $[H,d]=1$ and $[f,d]=f^{-2}$ follow from the central square. Altering the two basis lifts by $d$ kills their commutators with $t$ modulo $HT$. Additivity of $p_v$ is for the specified lifts $x,y,xy$, not arbitrary lifts. Inverting $hf^{\kappa_v}z$ gives the claimed cancellation of $f^{-2\kappa_v}$; the three tensor coefficients must coincide and hence vanish. In the second application of the claim, $M$ fixes $[F,N]$ because the changes to $F$ are central and those to $N$ lie in the abelian $X$; it fixes $\Phi(F)$ since the changes to $F$ square to one. Thus the use of $C_0=1$ is justified.
* **D:** valid. For $C_v=G_v'$, the formula for $R(G_v)$ follows because $[F,g_v]\le[C_v,N]$ (conjugation changes generators of $N$ by central factors modulo this subgroup), and each $[n,g_v]$ is inverted by $g_v$. The lift of $I_v$ works here via $Q$, without assuming $B\cap D=F$. At $|K|=4$ the two-dimensional scalar pencil has exactly one common radical line in $S$; the central square modulo $K$ gives the required vanishing of $q$ there. At $|K|=2$, the isotropic hyperplane on $M/A$ contains $FA/A$ and projects onto $V$ because the common orthogonal of $dA$ is $D/A$. Replacing $t$ by $td$ does not alter $[d,t]$ in this abelian-$D$ branch. The conjugation calculation therefore forces a four-element image of $[f,M]$ modulo $K$, contradicting its order bound of two.

Thus the exponent-eight exclusion stands. The following are **additional** deductions, not claims of the draft.

## Further partial disproof: rows 9, 10, 11 and all order-eight $Q$ cases

Keep the draft notation, with $K=R(N)$, $K_M=R(M)$ and $R(G)=[G',G]\Phi(G')$. These are normal in $P$ for the kernels. Write $X_0=HF$. Two useful strengthenings are

$$
X/F=Q+\Sigma_Y,\qquad D/X_0\simeq Z/Q\simeq U/\Delta U.
$$

Indeed $P=MN$ gives $P'=HF[M,N]$, and the second statement is the third isomorphism theorem. In particular the pair $(4,8)$ cannot occur in rows 10 and 12, since there $\Sigma_Z=\Sigma_Y$ has order four. Also $KH/H=\Delta^2 U+\Phi(\Delta U)$: modulo $H$, $D$ is abelian and $F$ has image $\Delta U$. The endomorphism $\Delta$ induces a surjection $U/\Delta U\to\Delta U/\Delta^2U$, and likewise at each later step.

### I. Rows 10–13 with $|Q|=8$

By issue 1 and row 11, $Q=Z[2]$ in every case. By the table, $U=C_4^2$, $\Delta U=C_4\times C_2$, $X=X_0$, $|J|=2$. Thus $J$ is central. Since $\Phi(F)$ maps nontrivially into $F/J$ and has order at most two, it is disjoint from $J$. Consequently $F'\le J\cap\Phi(F)=1$, so $F$ and $H$ are abelian of type $C_4\times C_2^2$. We have $\Phi(H)=J$. Also $[H,N]\le J$, so $[H,F]=1$ (commutation with any $h\in H$ is a homomorphism on $N$). Thus $X$ is abelian.

The rank-one nilpotent action modulo $2U=2Y_M$ gives $\Delta^2U\le2U$. The preceding surjection gives $|\Delta^2U|\ge4$, hence equality. Thus $|K|\ge4$. But $K_M\le H\cap B$ since $S$ is fixed pointwise, and $|H\cap B|=4$. Hence $K_M=H\cap B$, and $K$ maps isomorphically to the elementary plane $2U$, so $K_M$ too is elementary.

In rows 10, 12, 13 every difference on $Q$ lies in both $\Sigma_Z$ and $2Y$ (the plane is fixed), so vanishes. Then $[H,M]\le J$, contradicting $|K_M|=4$.

In row 11, each $(\sigma_v-1)Y$ has order four by the coinvariant order and lies in $Q$. It maps onto the line $I_v$ with kernel $2Z$. The three lines in $S$ are distinct by Round 9 Lemma 4. Thus $G_v'=F H_v$ where the $H_v$ are the three index-two subgroups of $H$ containing $K_M$ (take preimages in $H$). Exactly one is $H[2]$, since $K_M$ is elementary. In the abelian $X$ the squares of the three derived subgroups have orders $2,4,4$: the common factor is $F^2$, and the extra line is $H^2=J$ disjoint from it. This contradicts isomorphism.

### II. Row 9

Here $Q=S$ under projection, $|J|=2$, and $X=X_0$. On the four-space $E$, $S=[E,V]$ has dimension three. Thus $E$ is the regular $\mathbb F_2[V]$-module: lift a generator of $E/S$; its generated submodule has quotient equal to its own augmentation ideal times that quotient, hence zero since the augmentation ideal has cube zero. The cyclic module has dimension four, the dimension of the algebra. Writing the algebra as $\mathbb F_2[p,q]/(p^2,q^2)$, $S=(p,q)$ and each nonidentity difference on $S$ has image the **same** line $\langle pq\rangle$.

Now $\Delta U$ is elementary (all automorphisms of $C_4\times C_2^4$ induce the identity modulo its involutions) of order eight, and $[U:\Delta U]=2$. Hence $|\Delta^2U|\ge4$ and $|\Delta^3U|\ge2$. On the other side, $[H,M]J/J$ is precisely the common line just found, so $|K_M|\le4$. Hence $|K|=|K_M|=4$, $K\cap J=1$, and $\Phi(F)\le K\cap J=1$. Thus $H,F$ are elementary and $[F,D]\le K\cap J=1$. In particular $[H,X]=1$.

I claim $K_M$ is central in $M$. For $d\in D$, $h\in H$ and $m\in M$, $[h,d]\in J$ is central, $d^m\in dX$, and $H$ centralizes $X$, so $[h^m,d]=[h,d]$. Thus $D$ centralizes $[H,M]=K_M$. For each $v$, the exterior involution $g_v$ inverts $[h,g_v]$, hence fixes it since $H$ is elementary. The images of these commutators fill the common line modulo $J$, so $g_v$ centralizes $K_M=[H,g_v]J$. Also $t^2$ centralizes $H$ since $[H,t]\le J$ is central of exponent two. Therefore the lifts in $M$ obtained by adjusting $g_v$ by $t^2$ if needed centralize $K_M$. This proves the claim. But $[K,N]$ projects onto $\Delta^3U\ne0$ modulo $H$, contradicting transport from $M$.

### III. The remaining row 10

Now $|Q|=4$, $X=X_0$, $Q=\Sigma_Z=\Sigma_Y$ is elementary and injects into $W$. We have $Z/Q=C_4$ since $Q$ misses $2Z$. Therefore $U/\Delta U=C_4$; a cyclic factor of order four splits off since $\exp U=4$. Thus either $(U,\Delta U)=(C_4^2,C_4)$ or $(C_4\times C_2^2,C_2^2)$. The first possibility below is also a useful caution against identifying $F/J$ with $H/J$.

In both cases $[H,P]\le J$, $[F,M]\le J$, and $K_M\le J$ by the fixed plane. Choose $d$ generating $D/X$ so $D=\langle d,H,F\rangle$, $dB$ spans $E/S$, and $v\mapsto h_v=[d,x_v]J$ is an isomorphism $V\to H/J$ by the common-kernel plane. Each $G_v'/F$ is precisely the corresponding line in $Q$, by the coinvariant order. Thus $G_v'=F H_v$ where $H_v/J=\langle h_v\rangle$.

**Cyclic $\Delta U$.** Now $F/J=C_4$ forces $F,H$ abelian of type $C_4\times C_2^2$ as in I. The kernel $J$ is elementary (a generator of the cyclic quotient splits it off). Put $L_0=\Phi(H)\le J$, a central line. Then $J/L_0$ is central modulo $L_0$ and $[H,N]\le J$, so $[H,F]\le L_0$. Since $F$ and $H$ centralize $J$, commutation gives a linear map

$$
H/J\longrightarrow\operatorname{Hom}(F/J,L_0).
$$

Its target has dimension one. If it is nonzero, precisely one $G_v'$ is abelian. Otherwise all are abelian, but the nonzero squaring map $H/J\to L_0$ vanishes on just one line. As $F^2$ misses $J$, the three square orders are $2,4,4$. Either way is impossible.

**Elementary $\Delta U$.** Here $2Y_M\le U$ has order four and is killed by $\Delta$: the rank on $Y_M/2Y_M$ equals that on the image of $U$, so $\Delta Y_M\le\Delta U+2Y_M$ is elementary. Consequently $\ker(\Delta|_U)=2Y_M$ by orders. The intersection $\Delta U\cap2Y_M$ is a line by the rank on $D/A$. Rank-one nilpotence gives $\Delta^2U=\Delta U\cap2Y_M$. Set $T=A\cap F$, $f=[d,t]$, $C=K\cap J$. As in Theorem 8, $T/J$ corresponds to this line, $T=JK$, and $f$ generates $F/T$: indeed $dH$ generates $U/\Delta U$ and hence $\Delta(dH)$ generates $\Delta U/\Delta^2 U$. We have $|K|\in\{2,4\}$.

If $|K|=4$, then $K_M=J$. Exactly as in Theorem 8D the scalar pencil on $W$ has a unique common radical line in $S$ (the form through $F/T$ has radical $S$). If $\Phi(H)\le K$, then $q=0$ and the formula in D immediately separates the $R(G_v)$; it uses only the injective lift via $Q$. Otherwise $J=C\Phi(H)$ is generated by two distinct normal lines and hence central elementary. Then $[H,P]\le J$ implies $[H,X]=1$, and $F$ is abelian by transport from $H$. Now $X$ is abelian, $\Phi(F)\le C$, and the nonzero squaring map on $H/J$ again separates the three derived square orders.

**The remaining $|K|=2$ case: scalar forms on centralizers.** Here $C=1$, both $H,F$ are elementary, $[F,D]=[J,N]=1$, and $J$ is central by exactly the generating-commutator argument in Theorem 8 B5: modulo $K$, $F$ is generated by $f$ and $[H,d],[H,t]$; the latter generate $J$ and are fixed by $M$ since $[H,X]=1$. Put $L_0=K_M\le J$. Replace $t$ by $td$ if necessary to put $tB$ in the common kernel, hence $[t,M]\le F$; $f$ is unchanged because $[F,D]=1$.

Identify $J$ with a two-space with first axis $L_0$. On $H/J$, write

$$
[h,d]=(a(h),0),\qquad [h,t]=(c(h),b(h)).
$$

These are linear forms since $J$ is central. Here $b\ne0$ since the two displayed commutator images generate $J$. For $u\in M$ lifting $v$, conjugation of $f=[d,t]$ modulo $K$ gives $[f,u]=[[d,u],t]$ modulo $K$ since $[t,u]\in F$; both sides lie in $J$, so this is equality. In particular $[f,u]$ modulo $L_0$ is $b(h_v)$.

Compare the scalar alternating commutator forms of Round 9 §2. On $M/A$ use $dA,fA$ and two lifts of a basis of $V$; $dA,fA$ are independent since $dH$ maps to a generator modulo $\Delta U$, while $fH$ is in $\Delta U$ but outside $2Y_M$. The first two vectors commute. A scalar form has rank four exactly when its two rows of pairings with the last two vectors are independent (expand the alternating determinant). For scalars on $H/L_0$ nonzero on $J/L_0$, the second row is $b$ and the first ranges over all four possibilities since $v\mapsto h_v$ is invertible. The other scalars give zero second row. Thus exactly two forms have rank four.

On $N/B$ use two lifts from $H/J$ and $dB,tB$. For a scalar on $F/K$ restricting to $(r,s)$ on $J$, the two cross-pairing functionals are $ra,rc+sb$; the value on $fK$ is free. Exactly two rank-four forms therefore require $a,b$ independent: $r$ must be one and exactly one of $c,c+b$ must lie outside $\langle a\rangle$ with $a\ne0$.

Finally $C_N(F)=D\langle t^2\rangle$ since $F$ is elementary, $[F,D]=1$ and $[F,t]=K$ is a nonzero central line. This centralizer has an abelian subgroup of index two generated by $H,F,d^2,t^2$: $[H,d],[H,t]$ are central involutions or trivial, and $[d,t^2]\in K$ central implies $[d^2,t^2]=1$. The index follows by projection onto $D/X$ and $N/D$. Hence all scalar commutator forms of this centralizer have rank at most two.

But $C_M(H)$ maps onto $V$ since $[H,M]\le L_0$ and the action of $d$ is nontrivial ($a\ne0$); adjust each lift by $d$ if necessary. This centralizer contains $d^2,f$ and has central elementary derived subgroup contained in $H$. Against the adjusted lifts, $d^2$ pairs by $[d^2,u]=[[d,u],d]$ since $H$ is elementary, and $f$ pairs by the formula above. Thus on $d^2,f$ and the two lifts the cross rows, after applying a scalar on $H$ extending $(1,s)$ on $J$, are $a,c+sb$. Some $s$ makes them independent. This gives rank at least four, impossible since $C_M(H)\simeq C_N(F)$. This finishes row 10.

### IV. Rows 12 and 13 require $|K|=4$

Here too $Q=\Sigma_Z$ is elementary of order four, projects injectively onto $S$, and $Z/Q=U/\Delta U=C_4$. Use the same $d$ generating $D/X_0$, $f=[d,t]$, $T=A\cap F$, and $h_v=[d,x_v]J$ as in III. The map $v\mapsto h_v$ is still an isomorphism: each rank-two difference kills $S$ and induces an isomorphism $W/S\to S$, and the three differences sum to zero since $S$ is fixed. We have
$$
[H,P]\le J,\quad [F,M]\le J,\quad K_M\le J,\quad
X\le X_*:=HF\langle d^2\rangle.
$$
The last inclusion follows from the image of $X/F$ in $W$ being $S$ and $Z\cap2Y=2Z=\langle d^2F\rangle$. As before $U$ is either $C_4\times C_2^2$ with elementary $\Delta U$ or $C_4^2$ with cyclic $\Delta U$. In the former case $KH/H=\Delta^2U$ is a line by III; in the latter $\Phi(F)$ already projects onto $2\Delta U$, a line. Thus $2\le|K|\le4$.

Suppose $|K|=2$. Then $K\cap J=1$, $[F,D]=[J,N]=1$, $F,H$ are abelian (elementary in the first case, of type $C_4\times C_2^2$ in the second), and $L_0=K_M$ is central of order two. In both cases $F/T$ is generated by $fT$: in the cyclic case $\Delta(dH)$ generates the cyclic image since it generates modulo $\Delta^2U\le2U\cap\Delta U=2\Delta U$. Also $T=JK$. The argument of B5 still gives central $J$: $[H,X_*]=1$ because $[H,d]\le L_0$ and $[F,D]=1$; modulo $K$, $fK$ and the images of $[H,d],[H,t]$ generate $F/K$. The latter images generate $JK/K$ by orders and the commutators themselves are fixed by $M$ as in B5. In particular $J$ is an elementary plane.

Use the coordinates $a,b,c$ of III. We cannot assume $[t,M]\le F$ now. Nevertheless for $u$ lifting $v$, write $d^u=dh$, $t^u=tw$ where $hJ=h_v$, $w\in X_*$. Since $X_*$ is abelian, $[d,w]\in L_0$, and $[h,t]\in J$ is central, expansion of $[dh,tw]$ gives
$$
[f,u]=[d,w][h,t].
$$
Hence the second coordinate is still $b(h_v)$. Both scalar-form counts of III apply unchanged: $dA,fA$ commute and are independent, and the two lifts from $H/J$ commute. Thus $a,b$ are independent. In particular $C_M(H)$ maps onto $V$ by adjustment with $d$, and has index two by transport from $C_N(F)$ (the latter has index at most two since $[F,D]=1$ and $[F,t]\le K$ is central). This forces $[f,t]$ to generate $K$.

For elementary $\Delta U$, the centralizer argument of III now applies: the row paired by $f$ on the adjusted lifts may have a different first coordinate $c'$, but the second is still $b$, so some $c'+sb$ is independent of $a$. This excludes the elementary case.

For cyclic $\Delta U$, write $K=\langle k\rangle$ with $k=f^2=[f,t]$, so $[d,t^2]=f^2[f,t]=1$. Also $[H,t^2]=[F,t^2]=1$ by centrality and exponent two of $J,K$. Thus $t^2$ is central in $N$ and
$$
C_N(F)'=[D,D]=[H,d]=L_0.
$$
Therefore $C_M(H)'$ has order two. It is not $L_0$, because $f\in C_M(H)$ pairs with the adjusted lifts by the nonzero second coordinate $b$. But $d^2\in C_M(H)$, and $[d^2,M]\le L_0$ by the square formula and $H^2=L_0$. Hence $d^2$ commutes with $C_M(H)$, and with $M$ since it also commutes with $d$. Expanding $[d^2,u]$ now gives
$$
h^2=[h,d]\quad(h\in H)
$$
first for $h=[d,u]$, then for all $h$ since both maps are linear on $H/J$ and the $h_v$ span it. This common map is $a$ in the coordinates of III.

Write $g_v=m_v t^{2\epsilon_v}$ with $m_v\in M$. Let $\chi:M\to\mathbb F_2$ describe the action on $H$, so $[h,m]=[h,d]^{\chi(m)}$ and $\chi(d)=1$. In $X_*/J$, use coordinates $H/J$, $F/J=\langle fJ\rangle\simeq C_4$, and $\langle d^2J\rangle\simeq C_2$ (independent because $dX_0$ has order four and $d^4\in J$). The map $m\mapsto[t,m]J$ is additive since $[X_*,M]\le J$. Call its $f$-parity and $d^2$ coordinates $\rho(m)$ and $\ell(m)$. We have $\rho(d)=1$, and $\rho$ kills $X_0$ since $[t,X_0]\le JK$. Also $\ell$ kills $D$ since $[t,D]\le F$.

For $w_v=[t,g_v]=[t,m_v]$, inversion by $g_v$ gives $w_v^2\in J$, since $t^2$ centralizes $N$ and $[X_*,M]\le J$. Hence $\rho(m_v)=0$. Thus $\chi(m_v)=(\chi+\rho)(m_v)$ is a linear function $\kappa(v)$ on $V$: the sum kills both $X_0$ and $d$. This is a consequence of the involution calculation, not an assumption about arbitrary lifts.

Likewise $[d,g_v]=[d,m_v]$ is inverted. Its square is $a(h_v)$, and conjugation adds $\kappa(v)a(h_v)$ in the central line $L_0$. Thus $\kappa(v)=1$ on the two vectors with $a(h_v)\ne0$, and by linearity $\kappa$ is zero on the third. Write
$$
w_v=h'_v d^{2\ell(v)}z_v,\qquad h'_v\in H,\quad z_v\in JK.
$$
Here $JK$ is central elementary, and $h'_vJ,h_v$ are independent because they represent the images of $tB,dB$ under the rank-two map (the extra $d^2$ lies in $B$). Since $d^2$ commutes with $M$, inversion gives in additive coordinates on $J$
$$
(1+\kappa(v))\,a(h'_vJ)=\ell(v)\,d^4
$$
with the left side viewed in $L_0\le J$. The right side is linear and vanishes on the two independent vectors where $\kappa=1$. But on the third vector $h_v$ is in the kernel of $a$ and $h'_vJ$ is not, a contradiction. This proves IV.

### V. Two further descent tests

In rows 12 and 13 we now have $K_M=J$, $|K|=4$, and $C=K\cap J$ a line (the image of $K$ modulo $H$ is the line in IV). Set $T_*=JK$. Then $T_*/C$ is central elementary in $P/C$, being the product of two normal lines. Also $R(G_v)\le T_*$: indeed $G_v'\le X_*$, $[H,P]\le J$, $[F,P]\le JK$, $[d^2,M]\le J$ by the fixed plane and $H^2\le J$, and $[d^2,N]\le K$ by central elementary commutation in $N/K$. Finally $d^4\in J$, so $X_*/T_*$ is elementary as well.

It follows that both $\Phi(R(G_v))$ and $[R(G_v),G_v]$ lie in $C$. Each of these subgroup rules is monotone and isomorphism-invariant. If one is nontrivial on $N$, it must therefore give $C$ on $N$, on all three $G_v$ and on $M$ (by equal order and the same containment for $M$). This gives a smaller witness, impossible. Hence $K$ and $J$ are elementary and centralized by $N$ and $M$, respectively.

In rows 1–5, 12 and 13 a common nontrivial $\Phi(F)=\Phi(H)=C_1$ is impossible. It would be a central line in $J$; $J/C_1$ is central modulo $C_1$, and $[H,N]\le J$ since $Q$ maps injectively to the fixed plane. Thus $[H,F]\le C_1$, giving $\Phi(X_0)=C_1$. In rows 1–5 and 12, $G_v'=X_0$ by the coinvariant orders, since $X=X_0$ and $|G_v'/F|=4$. In row 13 at least one $G_v'$ is $X_0$: the commutator $[t,x_v]$ modulo $X_0$ is linear in $v$ with values in the normal line $X/X_0$ of $P/X_0$, and $[D,M]\le H$. For a nonzero vector in its kernel $G_v'\le X_0$, giving equality by orders. In every row under discussion each $\Phi(G_v')$ contains $C_1$ by monotonicity, and thus equals it by isomorphism. Descent by $C_1$ is again impossible.

## Scope

With these deductions the cases not excluded here at order 4096 are rows **1–8, 12 and 13**. In rows 12 and 13, $|Q|=|R(N)|=4$, $R(M)=J$, $U/\Delta U=C_4$ (so $U$ is not elementary), and $|X/F|$ is respectively 4 and 8. This is a list of remaining necessary conditions, not a realizability assertion. Neither the bound 8192 nor a global answer follows.
