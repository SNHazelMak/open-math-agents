# MO 163306 — Round 10 NO, draft 2

**Status: partial (no_proof).** Order $4096$ is **not** closed. This draft proves:

1. the missing exponent sentence of Round 9 Proposition 17 (Lemma 1);
2. the coinvariant criterion $G_v^{ab}\cong Y/(\sigma_v-1)Y\times C_2$ (Lemma 2, Corollary 3);
3. **Theorem 8: at $|P|=4096$, $N/N'\not\cong C_8\times C_2^3$.** The argument is the one supplied in `review_1.md` (“Further partial disproof”), re-checked line by line here and written out in full;
4. a refined, computer-certified module screen (Proposition 5, Proposition 7): after Theorem 8 exactly **13** $\operatorname{Aut}(Y)$-classes of module data remain (9 of type $C_4\times C_2^4$, 4 of type $C_4^2\times C_2^2$), and for each one the orders $|H/J|$ and $|X/F|$ are pinned down.

So every witness has $|P|\ge4096$, and an order-$4096$ witness has $N/N'\cong C_4\times C_2^4$ or $C_4^2\times C_2^2$ with module data in Table 2.

**Changes from draft 1.**

* **Retracted** (review issue 1): the claim that “module invariants alone cannot close order 4096” and that any further exclusion needs commutators of weight $\ge3$ or squares in $F$. That claim is false as stated. The inclusion $\sum_v(\sigma_v-1)Z\le HF/F$ (Lemma 6) is a module-level constraint not used in draft 1. Coupled with $|HF/F|=|FH/H|$, it already removes a $C_8$ row (row 15). The fixed-norm argument in Theorem 8(A) removes row 16.
* Review issue 2 (the stabilizer of $Z$) is repaired in the proof of Proposition 5.
* Review issue 3 is repaired in §2.
* Review issue 4: the diagnosis of the ANUPQ failure is withdrawn. Only the observed failure is reported.

Notation follows Round 9 NO (`r9_no/draft_2.md`, §1):

* $D=M\cap N$, $F=N'$, $H=M'$, $J=H\cap F$, $X=P'$;
* $A=\Phi(M)$, $B=\Phi(N)$, $L=\Phi(P)$;
* $V=P/N=M/D\cong C_2^2$, $N=D\langle t\rangle$;
* $g_v$ is an exterior involution in $G_v\setminus N$, and $x_v\in M$ is a lift of $v\in V$;
* $Y=N/F$ (written additively), $Z=D/F$, $\sigma_v$ the automorphism of $Y$ induced by $g_v$ (equivalently by $x_v$, since $N$ acts trivially on $Y$);
* $Y_M=M/H$ (additive), $U=D/H\le Y_M$, $\tau$ the automorphism of $Y_M$ induced by $t$, and $\Delta=\tau-1$;
* $W=N/B$, $E=DB/B$, $\delta_v=\sigma_v-1$ on $W$, $I_v=\delta_vW$, $S=\sum_v\delta_vE$.

## 1. Standing facts used (all accepted in earlier rounds)

* (F1) $|P|\ge4096$ (Round 9 NO, Theorem 12). So a witness of order $4096$ has least order, and Round 9 NO Lemma 1 gives an exterior involution $g_v$ on each of the three lines.
* (F2) At $|P|=4096$: $|F|=|H|=16$, $|Y|=64$, $d(F)=d(H)\ge3$. The type of $Y$ is $C_4\times C_2^4$, $C_4^2\times C_2^2$ or $C_8\times C_2^3$ (Round 9 NO, Theorem 16 and §6).
* (F3) $V$ acts faithfully on $W$ (Round 9 NO, Proposition 3a; Round 8 NO, Theorem 6).
* (F4) (Round 9 NO, Lemma 3 and Theorem 2.)
  * The three ranks $\operatorname{rank}\delta_v$ are equal.
  * $L/B=\sum_vI_v$ has dimension $\ge2$.
  * $S=HB/B\ne0$.
* (F5) $\dim L/B=1+\operatorname{rank}(\Delta\mid M/A)$ and $\dim S=1+\operatorname{rank}(\Delta\mid D/A)$ (Round 9 NO, Proposition 3a).
* (F6) $P/D\cong C_4\times C_2^2$ (Round 1 NO, Theorem 4). Hence $X\le D$.
* (F7) Round 9 NO, Lemma 4: if $\dim W=4$, the action is the **plane** ($\dim L/B=\dim S=2$) or the **regular** action ($\dim L/B=3$, $\dim S=1$).
* (F8) Round 1 Lemma A: every involution of $P$ lies in $M\Phi(P)=M\langle t^2\rangle$.

## 2. Completion of Round 9 Proposition 17

### Lemma 1 (the exponent-8 sentence)

In Round 9 NO Proposition 17, $D/H\cong C_8\times C_2$.

**Proof.** The proof of Proposition 17 establishes three facts before the type of $D/H$ is used:

* $|D/H|=16$;
* $D/H$ is abelian;
* $D/H$ has exponent at least $8$. The exponent-$\le4$ alternative makes both $2(D/H)$ and $\Delta(D/H)$ elementary, which contradicts $A/H=2Y_M\le 2(D/H)+\Delta(D/H)$.

Since $D/H\le Y_M\cong C_8\times C_2^3$, the exponent is exactly $8$. An abelian group of order $16$ and exponent $8$ is $C_8\times C_2$. $\square$

**Correction to draft 1 (review issue 3).** The rest of the proof of Proposition 17 uses this type. The bound $|\Delta(D/H)|\le4$ uses the plane of involutions $\langle 4(dH),e\rangle$ of $C_8\times C_2$. So it is the *repaired* proof that yields the remaining conclusions:

* $D/F\cong C_4\times C_2^2$;
* $H/J\cong C_2^2$;
* the action is the plane.

The exclusion of the elementary projection type and of the regular action is part of these conclusions. The last step of that proof also shows that $HF/F$ maps **isomorphically** onto $S$, because $H/J$ maps onto $S$ and both have order $4$.

## 3. The coinvariant criterion

### Lemma 2

Let $N\trianglelefteq G$ with $[G:N]=2$. Let $g\in G\setminus N$ be an involution, and let $\sigma$ be the automorphism of $Y=N/N'$ induced by $g$. Then
$$
G/G'\cong Y/(\sigma-1)Y\times C_2 .
$$

**Proof.**

1. $N'$ is characteristic in $N$, hence normal in $G$. Put $\bar G=G/N'=Y\rtimes\langle\bar g\rangle$.
2. Every commutator of $\bar G$ lies in $(\sigma-1)Y$, because $Y$ is abelian and $[y,\bar g]=(\sigma-1)y$.
3. The subgroup $(\sigma-1)Y$ is $\sigma$-stable, since $\sigma(\sigma-1)=-(\sigma-1)$. It therefore equals $\bar G'$.
4. Since $G'\ge N'$, we have $G/G'=\bar G/\bar G'=(Y/(\sigma-1)Y)\rtimes\langle\bar g\rangle$, with $\bar g$ acting trivially.
5. The element $\bar g$ has order $2$ in this quotient because it maps onto $G/N$. $\square$

**Corollary 3.** In a least-order witness (in particular at $|P|=4096$), the groups $Y/(\sigma_v-1)Y$ are pairwise isomorphic.

**Proof.** Lemma 2 applies on each line by (F1). Then cancel the factor $C_2$ in the isomorphic groups $G_v^{ab}$, comparing elementary-divisor multiplicities. $\square$

**GAP test** (`coinv_check.g`): 2,067 tests (all groups of order 16, 32, 64; all index-two $N$; one involution outside $N$), 0 failures. The review's independent `review_check.g` repeated this with 0 failures.

## 4. Module screens

### Lemma 4 ($M$-side constraints)

* (a) $Y_M\cong Y$.
* (b) $\tau^4=1$ on $Y_M$, and $\tau$ is trivial on $Y_M/U\cong C_2^2$.
* (c) $X/H=\Delta Y_M$.
* (d) $FH/H=\Delta U$.

**Proof.**

* (a) This is $M\cong N$.
* (b) $t^4\in D\le M$ acts trivially on the abelian group $M/H$. Also $[M,t]\le X\le D$.
* (c) $P/H$ has the abelian normal subgroup $M/H$ with cyclic quotient $\langle tM\rangle$, so $(P/H)'=[M/H,t]$.
* (d) $D/H\le Y_M$ and $D/F\le Y$ are abelian, so $D'\le H\cap F=J$. In $N/D'$ the subgroup $D/D'$ is abelian with cyclic quotient $\langle tD\rangle$. Hence $F=N'=[D,t]D'$, and so $FH/H=[D,t]H/H=\Delta U$. $\square$

### Lemma 6 (the $HF$ inclusions)

Let $Q=HF/F\le Z$ and $\bar X=X/F\le Z$. Then:

* (i) $\Sigma_Z:=\sum_v(\sigma_v-1)Z\le Q$;
* (ii) $\Sigma_Y:=\sum_v(\sigma_v-1)Y\le\bar X$ and $Q\le\bar X$;
* (iii) the image of $Q$ in $W$ is $S$, and the image of $\bar X$ in $W$ is $L/B$;
* (iv) $|Q|=|H/J|=|F/J|=|\Delta U|$ and $|\bar X|=|X/H|=|\Delta Y_M|$.

**Proof.**

* (i) $(\sigma_v-1)Z=[D,x_v]F/F$, and $[D,x_v]\le[M,M]=H$.
* (ii) $(\sigma_v-1)Y=[N,g_v]F/F$, and $H\le X$.
* (iii) The first statement is $S=HB/B$ (F4). For the second, $L/B=\sum_vI_v\le XB/B\le L/B$.
* (iv) $HF/F\cong H/J$ and $FH/H\cong F/J$, with $|H|=|F|$. Then use Lemma 4(c),(d). Also $|X/F|=|X/H|$. $\square$

### Proposition 5 (weak screen; computer-certified)

Consider data $(Y,Z,V)$ with:

* $Y$ as in (F2);
* $Z<Y$ of index $4$ with $Y/Z$ cyclic;
* $V\cong C_2^2$ a subgroup of $\operatorname{Aut}(Y)$ acting trivially on $Y/Z$.

Up to $\operatorname{Aut}(Y)$, exactly **22** classes satisfy (F3), (F4) and Corollary 3:

* 9 for $C_4\times C_2^4$;
* 4 for $C_4^2\times C_2^2$;
* 9 for $C_8\times C_2^3$ (4 with $Z\cong C_4\times C_2^2$, 5 with $Z\cong C_2^4$).

The per-step counts are $(24,24,9,9)$, $(117,78,6,4)$, $(117,78,6,4)$ and $(59,42,6,5)$. They are in `modules.out`, and the review reproduced them independently.

**Repair of the orbit argument (review issue 2).** After fixing $Z$, the classes must be taken under $\operatorname{Stab}(Z)$, not under $S_0=\{\alpha\in \operatorname{Stab}(Z):\alpha=1\text{ on }Y/Z\}$. Inversion $-1$ is central in $\operatorname{Aut}(Y)$. It stabilizes $Z$ and induces the nonidentity automorphism of $Y/Z\cong C_4$, so $\operatorname{Stab}(Z)=S_0\times\langle-1\rangle$. Conjugation by $-1$ is trivial, so $S_0$-classes of subgroups equal $\operatorname{Stab}(Z)$-classes and no classes fuse. The classification is of subgroup images $V\le S_0$, not of based homomorphisms $C_2^2\to S_0$. Rows 1–5 below are five distinct classes with the same numerical data.

### Proposition 7 (coupled screen; computer-certified, `modules3.g`/`modules3.out`, 137 s CPU)

Add the following necessary conditions to Proposition 5. They are justified by Lemmas 4 and 6 and (F5):

* there are subgroups $Q\le\bar X\le Z$ such that:
  * $\Sigma_Z\le Q$ and $\Sigma_Y+Q\le\bar X$;
  * $Q\Phi(Y)/\Phi(Y)=S$ and $\bar X\Phi(Y)/\Phi(Y)=L/B$;
* there is a subgroup $U'<Y$ of index $4$ with $Y/U'\cong C_2^2$ (playing the role of $U$, via (a)), and some $\tau\in\operatorname{Aut}(Y)$ of order dividing $4$, trivial on $Y/U'$, such that:
  * $\operatorname{rank}(\Delta\mid Y/2Y)=\dim L/B-1$;
  * $\operatorname{rank}(\Delta\mid U'\to Y/2Y)=\dim S-1$;
  * $(|\Delta U'|,|\Delta Y|)=(|Q|,|\bar X|)$.

Then **20 of the 22 classes survive**. The two that die are the $C_8\times C_2^3$ classes with $r=1$, coinvariants $C_4\times C_2^2$ and $|\Sigma_Y|=8$ (one for each type of $Z$). One of them is draft 1's row 15.

**Method.**

1. $Q$ and $\bar X$ run over all subgroups of $Z$.
2. $\tau$ runs over conjugacy-class representatives of the subgroup of $\operatorname{Stab}(U')$ that is trivial on $Y/U'$, for each $\operatorname{Aut}(Y)$-orbit of $U'$.
3. All of the conditions are invariant under that conjugation, so the search is exhaustive.

**Table 2 (the 13 classes with $Y$ of exponent 4).** Here $r=\operatorname{rank}\delta_v$, and "co" is the type of $Y/(\sigma_v-1)Y$. The column $(|Q|,|\bar X|)$ lists the values allowed jointly by both sides, and the last column lists the allowed $D/H$.

| # | $Y$ | $Z$ | $r$ | $\dim L/B$ | $\dim S$ | co | $\lvert\Sigma_Y\rvert$ | $\Sigma_Z$ | $(\lvert H/J\rvert,\lvert X/F\rvert)$ | $D/H$ |
|---|---|---|---|---|---|---|---|---|---|---|
| 1–5 | $C_4\times C_2^4$ | $C_2^4$ | 2 | 2 | 2 | $C_4\times C_2^2$ | 4 | $C_2^2$ | $(4,4)$ | $C_2^4$ or $C_4\times C_2^2$ |
| 6 | $C_4\times C_2^4$ | $C_2^4$ | 1 | 2 | 2 | $C_4\times C_2^3$ | 4 | $C_2^2$ | $(4,4)$ | same |
| 7 | $C_4\times C_2^4$ | $C_2^4$ | 2 | 3 | 1 | $C_4\times C_2^2$ | 8 | $C_2$ | $(2,8)$ | same |
| 8 | $C_4\times C_2^4$ | $C_2^4$ | 2 | 3 | 2 | $C_4\times C_2^2$ | 8 | $C_2^2$ | $(4,8)$ | same |
| 9 | $C_4\times C_2^4$ | $C_2^4$ | 2 | 3 | 3 | $C_4\times C_2^2$ | 8 | $C_2^3$ | $(8,8)$ | same |
| 10 | $C_4^2\times C_2^2$ | $C_4\times C_2^2$ | 1 | 2 | 2 | $C_4^2\times C_2$ | 4 | $C_2^2$ | $(4,4),(4,8),(8,8)$ | (8,8) only with $C_4^2$ |
| 11 | $C_4^2\times C_2^2$ | $C_4\times C_2^2$ | 1 | 2 | 2 | $C_4\times C_2^2$ | 8 | $C_2^3$ | $(8,8)$ | $C_4^2$ only |
| 12 | $C_4^2\times C_2^2$ | $C_4\times C_2^2$ | 2 | 2 | 2 | $C_4^2$ | 4 | $C_2^2$ | $(4,4),(4,8),(8,8)$ | (8,8) only with $C_4^2$ |
| 13 | $C_4^2\times C_2^2$ | $C_4\times C_2^2$ | 2 | 2 | 2 | $C_4^2$ | 8 | $C_2^2$ | $(4,8),(8,8)$ | (8,8) only with $C_4^2$ |

In rows 10, 12 and 13, $D/H$ ranges over $C_2^4$, $C_4\times C_2^2$ and $C_4^2$ when $|H/J|=4$.

### Corollary 7a (consequences, all from Table 2 and Lemma 6)

* (a) **Rows 1–9** ($Y=C_4\times C_2^4$, $d(N)=5$). Here $Z\cap 2Y=0$, so $Z$ embeds in $W$ and $|H/J|=|S|$. Thus:
  * $|J|=4$ in rows 1–6 and 8;
  * $|J|=8$ in row 7;
  * $|J|=2$ in row 9.
* (b) **Row 11.** We get $|H/J|=8$, $|J|=2$ and $X=HF$. Moreover:
  * $H/J\cong\Sigma_Z\cong C_2^3$;
  * $F/J\cong\Delta U$ is an index-two subgroup of $D/H\cong C_4^2$, hence $F/J\cong C_4\times C_2$.

  Since $d(H)\ge3$ and $|H|=16$, we have $|\Phi(H)|\le2$ and $\Phi(H)\le J$, so $\Phi(H)=J$. Also $\Phi(F)J/J=\Phi(F/J)\ne1$ and $|\Phi(F)|=|\Phi(H)|=2$. Hence $\Phi(F)$ and $J=\Phi(H)$ are **distinct** central subgroups of order $2$ in $P$, with $\Phi(F)\cap J=1$. (They are central because they are normal of order $2$.)
* (c) **Rows 10, 12, 13 with $|H/J|=8$.** The screen forces $D/H\cong C_4^2$, so $F/J\cong\Delta U\cong C_4\times C_2$ and $|J|=2$. As in (b), $\Phi(F)\not\le J$ and $|\Phi(F)|=2$. If moreover $HF/F=Z[2]$, then $H/J$ is elementary, and (b) applies verbatim: $\Phi(H)=J\ne\Phi(F)$. (The other order-$8$ choice of $Q$ is $C_4\times C_2$; that case is not analysed further here.)

Row 11 in particular is close to the hypotheses of the Round 2 descent lemma. However, the functors that cut out $J$ and $\Phi(F)$ differ ($\Phi(M')$ in $M$, $\Phi(N')$ in $N$), so no descent follows directly. This is recorded as a lead, not a result.

## 5. Theorem 8: the $C_8\times C_2^3$ type is impossible at order 4096

**Credit.** This is the argument of `review_1.md` (“Further partial disproof”). It adapts Round 9 Lemmas 7–9, which assume $B\cap D=F$, to $B\cap D\ne F$. I re-derived every step; the points needing extra justification are expanded below.

**Theorem 8.** No witness of order $4096$ has $N/N'\cong C_8\times C_2^3$.

Assume such a witness exists. By Lemma 1 and Round 9 Proposition 17, the following hold, with $HF/F$ mapping isomorphically onto $S$:

* $U=D/H\cong C_8\times C_2$;
* $Z\cong C_4\times C_2^2$;
* $H/J\cong F/J\cong C_2^2$ and $|J|=4$;
* the action is the plane.

### A. The fixed norm

**A1.** By (F5), $\Delta$ has rank $1$ on $Y_M/2Y_M$. It is nilpotent there, being induced by a $2$-element, so $\Delta^2Y_M\le 2Y_M$.

**A2. $P\setminus M$ contains an involution.**

1. Suppose not. Then all involutions of $N$ lie in $M$, hence in $D$.
2. $M\cong N$ gives equally many involutions in $M$ and $N$, and those of $N$ lie in $M$. So the involutions of $M$ are exactly those of $N$, all in $D$.
3. Then every involution of $P$ lies in $N$, contradicting the existence of $g_v$.

**A3.** By (F8), such an involution has the form $u=mt^{2}$ with $m\in M$. In $Y_M$, $u^2=1$ gives
$$
t^4H=-(1+\tau^2)(mH)=-(\Delta^2+2\tau)(mH)\in 2Y_M .
$$

**A4. $t^4H\notin FH/H$.**

1. $tF$ has order $8$. Otherwise $Y=\langle tF\rangle\oplus Z$ would have type $C_4\times C_4\times C_2^2$.
2. If $t^4\in FH$, then $t^4F\in HF/F$. Also $t^4F\in2Y$ maps to $0$ in $W$. Since $HF/F\to S$ is injective, this would force $t^4F=0$, contradicting step 1.

**A5.** $4Y_M$ is a line contained in every order-$4$ subgroup of $U$. A cyclic one contains it as its subgroup of doubles, and an elementary one equals $U[2]\ni4(dH)$.

* $FH/H=\Delta U$ has order $4$, so $4Y_M\le FH/H$.
* By A4, $t^4H\in2Y_M\cong C_4$ lies outside $4Y_M$. Hence $t^4H$ generates $2Y_M$.
* $\tau$ fixes $t^4H$, so $\Delta(2Y_M)=0$ and $2\Delta Y_M=0$.
* Therefore $FH/H=\Delta U\le\Delta Y_M=X/H\le U[2]$. Both ends have order $4$.

Hence:
$$
X=HF,\qquad FH/H=U[2],\qquad |\Sigma_Y|\le|X/F|=4.
$$

**A6. The square condition.**

1. Choose $d\in D$ with $2(dH)=t^4H$. This is possible since $2Y_M=\langle t^4H\rangle\le 2U$. Then $dH$ has order $8$, and $D=\langle d,X\rangle$ because $U/U[2]\cong C_4$ is generated by $dH$.
2. $dF$ has order $4$ in $Z$, because $Z/(HF/F)\cong C_4$. So $d^2F$ is the unique nonzero double in $Z$, namely $t^4F$.
3. So $d^2t^{-4}\in H\cap F$, that is,
$$
d^2\equiv t^4\pmod J. \tag{*}
$$

### B. The next layer

Put $K=R(N)=[F,N]\Phi(F)$, $K_M=R(M)$ and $T=A\cap F$.

1. **$[H,P]\le J$ and $[F,M]\le J$.**
   * $[H,N]\le F\cap H$.
   * $[H,M]\le F$, because $V$ fixes $HF/F\cong S$ pointwise.
   * $[F,M]\le H$, because $F\le D\le M$.
2. **Size of $K$.** $\Phi(H)$ and $\Phi(F)$ lie in $J$, since $H/J$ and $F/J$ are elementary. So $K_M\le J$ and $|K|=|K_M|\le4$. Also $K\ne1$: otherwise $N$ has class $\le2$ with $N'$ elementary, which is excluded by the Round 4 review theorem. Finally $|\Phi(H)|\le2$, because $d(H)\ge3$.
3. **The action of $\Delta$ on $U$.** Write $U=\langle dH\rangle\oplus\langle e\rangle$ with $e$ an involution.
   * $\tau e\in U[2]\setminus\{0,4(dH)\}$, since $4(dH)$ is fixed. So $\Delta e\in\{0,4(dH)\}$.
   * $\Delta U=U[2]$ has order $4$. This forces $\Delta e=4(dH)$ and $\Delta(dH)\notin\langle4(dH)\rangle$.
4. **The subgroups $T$ and $C$.**
   * By Dedekind ($H\le A$), $TH/H=A/H\cap FH/H=2Y_M\cap U[2]=4Y_M$. So $T/J$ is a line, and $f:=[d,t]$, which represents $\pm\Delta(dH)$, generates $F/T$.
   * $[F,t]H/H=\Delta(U[2])=4Y_M$ and $[F,D]\le[F,M]\cap D'\le J$.
   * Hence $K\le T$ and $KH/H=4Y_M$, so $T=JK$.
   * Put $C=J\cap K$. Then $|C|=|K|/2$.
5. **$T/C$ is central elementary in $P/C$.**
   * If $|K|=4$: $J/C$ and $K/C$ are normal lines with product $T/C$.
   * If $|K|=2$, then $C=1$ and the following hold.
     * $\Phi(F)\le J\cap K=1$, so $F$ and (by $M\cong N$) $H$ are elementary.
     * $[F,D]\le J\cap K=1$, and $[J,N]\le J\cap[F,N]\le J\cap K=1$.
     * In $N/K$, $F/K$ is central and generated by $fK$ together with the commutators of $H$ with $d$ and $t$. These lie in $J$. As $f\notin T$ and $J\cap K=1$, they generate $J$.
     * Conjugation by $M$ moves $H$ by factors in $J$ (central in $N$) and moves $d,t$ by factors in $X=HF$. These factors centralize $H$: $[H,X]\le[H,H][H,F]=1$, because $H$ is abelian and $[H,F]\le[F,D]=1$. For $h\in H$, $j\in J$ and $x\in X$, we get $[hj,dx]=[h,d]^x=[h,d]$, since $[h,d]\in J$ is central in $N$; the same holds for $t$. So these generating commutators are fixed by $M$.
     * Hence $J$, and therefore $T=J\times K$, is central elementary.
6. **Consequences modulo $C_0$.** Let $C_0\le J$ be normal in $P$ with $T/C_0$ central elementary. Work modulo $C_0$.
   * $[X,P]\le[H,P][F,P]\le JK=T$ is central. For $x\in X$, the map $u\mapsto[x,u]$ is a homomorphism into an elementary abelian group. It therefore kills $P'=X$. So $X$ is abelian.
   * $X/J$ is elementary and $J$ is central elementary, so $\exp X\le4$.
   * For $u\in P$, $[t^4,u]=[t,u]^4[[t,u],t]^{6}=1$. So $t^4$ is central, and by (*) **$d^2$ is central modulo $C_0$**.
7. **The elements $h_v$.** In $W$, $(tB,dB)$ complements $S$:
   * $dF$ has order $4$, so it lies outside $Z[2]=(HF/F)+2Z$;
   * $E$ has dimension $3$.

   By the plane structure (Round 9 Lemma 4), $v\mapsto h_v:=[d,x_v]J$ is an isomorphism $V\to H/J$.

### C. Rank $r=2$ is impossible

**Claim.** For every $C_0$ as in B6, $K_M\le C_0\Phi(H)$.

Work modulo $C_0\Phi(H)$. Here $H$ has exponent $2$.

1. **$[H,d]=1$ and $[f,d]=f^{-2}$.**
   * $1=[d^2,u]=[d,u]^2[[d,u],d]$ for $u\in M$. This gives $[[d,u],d]=1$, and the $[d,u]$ span $H$ modulo the central $J$. So $[H,d]=1$.
   * $1=[d^2,t]$ gives $[f,d]=f^{-2}$, since $X$ is abelian.
2. **Choice of lifts.**
   * Commutation with $t$ is a homomorphism from $M$ to the central line $X/HT$, and it is nonzero on $d$. So the basis lifts $x,y\in M$ can be chosen with $[t,x],[t,y]\in HT$.
   * Put $x_v=x,y,xy$.
   * By (F8) and $D=\langle d,X\rangle$, $g_v\equiv x_vd^{\kappa_v}\pmod{X\langle t^2\rangle}$ with $\kappa_v\in\{0,1\}$. Here $d^2\in t^4J$ is absorbed by (*), and $P/X$ is abelian.
3. **The commutators $[t,g_v]$ and $[d,g_v]$.**
   * We have $[t,X],[d,X]\le T$ and $[d,t^2]=f^2[f,t]\in K$.
   * Hence $[t,g_v]\equiv f^{\kappa_v}\pmod{HT}$, and $[d,g_v]\equiv[d,x_v]\pmod T$.
4. **The maps $b_v$ and $p_v$.** Let $b_v(hJ)=[h,x_v]$ and $p_v=[f,x_v]$, both valued in the central image of $T$.
   * Both are additive in $v$.
   * $b_v$ also computes $[h,g_v]$, because $[H,d]=[H,X]=1$ and $[h,t^2]=[h,t]^2=1$.
5. **$b_v(h_v)=0$.** The involution $g_v$ inverts $c=[d,g_v]\in HT$, and $HT$ has exponent $2$ here. So $[c,g_v]=c^{-2}=1$.
6. **$b_v(hJ)=p_v^{\kappa_v}$.** Write $[t,g_v]=hf^{\kappa_v}z$ with $h\in H$ and $z\in T$.
   * $hJ$ is independent of $h_v$. Indeed $\delta_v$ kills $S$ and has rank $2$, so $\delta_v(tB)=hB$ and $\delta_v(dB)=h_v$ are independent.
   * Inverting by $g_v$, and using $[f,g_v]=[f,x_v][f,d]^{\kappa_v}=p_vf^{-2\kappa_v}$ (note $[f,t^2]=[f,t]^2=1$), gives $b_v(hJ)=p_v^{\kappa_v}$.
7. **$b_v=0$ for all $v$.** In additive notation, $b_v=\ell_v\otimes\kappa_vp_v$, where $\ell_x,\ell_y,\ell_{xy}$ are the three distinct nonzero functionals on $H/J$, with sum $0$.
   * Since $\sum_vb_v=0$, the three vectors $\kappa_vp_v$ coincide.
   * A common nonzero value would need all $\kappa_v=1$ and $p_x=p_y=p_{xy}\ne0$. This contradicts $p_x+p_y=p_{xy}$.
   * So every $b_v=0$. With $[H,D]=1$ this gives $[H,M]=1$ here, proving the Claim.

**Conclusion of C.**

* If $|K|=2$: $C=1=\Phi(H)$, so $K_M=1$, which is impossible.
* If $|K|=4$: $K_M=J=C\Phi(H)$ with $\Phi(H)\ne C$. This has the following consequences.
  * $J$ is generated by two normal lines, so it is central elementary.
  * $[H,P]\le J$ gives $[H,X]=1$. So $H$, $F$ (by $M\cong N$) and $X=HF$ are abelian.
  * Transport from $K_M=J$ makes $K$ elementary and centralized by $N$.
  * $M$ fixes $[F,N]$ and $\Phi(F)$ elementwise. It moves $F$ by central involutions in $J$ and $N$ by elements of the abelian group $X\supseteq F$.
  * So $T=JK$ is central elementary. Apply the Claim with $C_0=1$: $J\le\Phi(H)$, contradicting $|\Phi(H)|\le2$.

### D. Rank $r=1$ is impossible

**Set-up.** Use the scalar commutator forms of Round 9 §2:

* $\beta:W\times W\to F/K$;
* on $M/A$, the analogous forms modulo $K_M$.

$M\cong N$ transports the spaces of forms.

1. **The map $q$.** For $hB\in S$ with $h\in H$, put $q(hB)=h^2K$. This is well defined: $H\cap B=J$ (orders, since $HB/B=S$ has order $4=|H/J|$), and $F/K$ is central elementary in $N/K$.
2. **$R(G_v)/K=\langle\beta(I_v,W),q(I_v)\rangle$.**
   * $G_v'F/F=G_v'/F=(\sigma_v-1)Y\le X/F=HF/F$, and this maps isomorphically to $I_v$.
   * The proof of Round 9 Lemma 6(1) applies verbatim. Its generators $c=[n,g_v]$ satisfy $c=hf'$ with $c^2\equiv h^2\pmod K$, because $[F,D]\Phi(F)\le K$.
3. **Choice of $t$.** By rank one, the $\delta_v$ have a common kernel hyperplane, which does not contain $dB$ (Round 9 Lemma 9). Replace $t$ by $t_0\in\{t,td\}$ in that kernel. Then $[t_0,M]\le F$, since $X/F$ embeds in $W$.

**Case $|K|=4$.** Then $K_M=J$.

1. **Every nonzero scalar form of $M$ has rank $2$.**
   * $[F,M]\le J$, so the line $FA/A\cong F/T$ is in every radical.
   * A nonzero alternating form with a nonzero radical on a $4$-space has rank $2$.
   * Hence every nonzero form on $W$ also has rank $2$.
2. **The form $\omega_0$.** Composing $\beta$ with $F/K\to F/T$ gives a form $\omega_0$. It satisfies $\omega_0(dB,tB)\ne0$ and $\omega_0(H,\cdot)=0$ (as $[H,N]\le J\le T$). So $\operatorname{rad}\omega_0=S$.
3. **The common radical.** Two independent rank-$2$ forms on a $4$-space whose sum has rank $2$ have radicals meeting in exactly a line:
   * disjoint radicals give a rank-$4$ sum;
   * equal radicals give equal forms.

   So the common radical of all forms meets $S$ in exactly one line.
4. **$q(h_v)=\beta(dB,h_v)$.**
   * $d^2$ is central modulo $C\le K$ (B6, since $T/C$ is central here).
   * $(d^{x_v})^2=(d[d,x_v])^2$ then gives $q(h_v)=\beta(dB,h_v)$.
   * As $I_v=\langle h_v\rangle$, $R(G_v)=K$ holds exactly when $h_v$ lies in the common radical.
5. **Contradiction.** $R(G_v)=K$ for exactly one $v$, while the other two $R(G_v)$ are larger. This contradicts $G_x\cong G_y\cong G_{xy}$.

**Case $|K|=2$.**

1. **$D$ is abelian.** By B5, $H$ and $F$ are elementary, $[F,D]=1$, and $J,T$ are central. By B6 with $C_0=1$, $d^2$ is central. As in C1, $[H,d]=1$. Hence $D=\langle d,H,F\rangle$ is abelian.
2. **A common isotropic hyperplane.**
   * All forms on $W$ vanish on the hyperplane $E$.
   * Transport gives a common isotropic hyperplane $Y_0\le M/A$ for all scalar forms of $M$.
   * Among them are the two independent forms obtained through $H/K_M\to H/J$. Each has rank $2$ with radical containing $FA/A$.
   * A $3$-dimensional isotropic subspace for a rank-$2$ form contains its radical. So $FA/A\le Y_0$.
3. **$Y_0$ maps onto $V$.**
   * Under these two forms, the common orthogonal of $dA$ is exactly $D/A$:
     * $[d,D]\le J$;
     * for $u\notin D$, $[d,u]\equiv h_v\ne0\pmod J$.
   * $D/A$ has dimension $2$, so $dA\notin Y_0$.
   * Hence $Y_0\cap D/A$ has dimension $\le1$, and $Y_0$ maps onto $V$.
4. **$[f,M]\le K_M$.** Since $fA\in Y_0$ and $D$ is abelian, $[f,x_v]\in K_M$ for all $v$. Together with $[f,D]=1$, this gives $[f,M]\le K_M$.
5. **The commutators $[f,u]$.**
   * $[d,t_0]=f$, since $D$ is abelian.
   * For $u\in M$, conjugating by $u$ modulo $K$ gives $[f,u]\equiv[[d,u],t_0]\pmod K$. This uses $[t_0,u]\in F$ central in $N/K$, and $[d,u]\in D$ commuting with $f$.
   * Since $D$ is abelian, $F/K$ is generated by $fK$ and $[H,t_0]K/K$. With $|F/K|=8$, the latter has order $4$, and it lies in $JK/K$, which has order $4$.
   * Since the $[d,u]$ span $H/J$ and $[J,t_0]\le K$, the elements $[f,u]K$ span $JK/K$, of order $4$.
6. **Contradiction.** By step 4, $[f,M]K/K$ has order at most $|K_M|=2$. This contradicts step 5. $\square$

**Consistency with the screen.** Proposition 7 independently kills one of the two $C_8$ rows with $|\Sigma_Y|=8$ (row 15) using only Lemma 6. A5 kills both, since $|\Sigma_Y|\le4$. The review's `review_joint.g` confirms the A-part numerically: all 32 admissible $\tau$ on a fixed $U=C_8\times C_2$ give $\Delta U$ elementary of order $4$. The proof itself is not computer-dependent.

## 6. Exhaustive enumeration of $N$ (not done)

`LoadPackage("anupq")` succeeds, but `Pq(...)` fails with `failed to find any more of line (iostream dead?)` (reproduce with `t0.g`). The standalone binary `pq.exe` runs from bash. No cause is claimed (review issue 4).

The sound pruning for a $p$-group-generation run is unchanged from draft 1. Keep only the lower-exponent-$2$-central-series quotients $Q$ with $|Q'|\le16$ and $Q^{ab}$ a quotient of $C_4\times C_2^4$ or $C_4^2\times C_2^2$. **No enumeration claim is made.**

## 7. What is proved, what is open, and what would close order 4096

**Proved in this round (rigorous; computer use only in Propositions 5 and 7, which are exact finite computations):**

* Lemma 1, Lemma 2 and Corollary 3.
* Lemmas 4 and 6.
* **Theorem 8**: $Y\not\cong C_8\times C_2^3$ at order $4096$.
* Table 2 and Corollary 7a, which pin $|H/J|$ and $|X/F|$ for each surviving class. In particular, row 11 forces:
  * $|J|=2$;
  * $\Phi(H)=J\ne\Phi(F)$, both central lines;
  * $F/J\cong C_4\times C_2$ and $H/J\cong C_2^3$.

**Open.** Order $4096$ with $Y\cong C_4\times C_2^4$ (rows 1–9) or $C_4^2\times C_2^2$ (rows 10–13), and every order $>4096$.

**Routes to close order 4096.**

* **Rows 10–13 (plane, $d(N)=4$).** Section 5 applies almost verbatim when $|H/J|=4$ and $HF/F\cap2Y=0$, because then $HF/F\to S$ is injective. The point that fails is (*). Here $\exp Y=4$, so $t^4\in F$ and the fixed-norm step A gives no information. A replacement square condition for $d$ is needed, for example via $d^2\in Z\cap 2Y$. The sub-cases with $|H/J|=8$ (always in row 11) need a new argument. Corollary 7a(b) is the starting point: two distinct central lines $\Phi(F)$ and $\Phi(H)=J$.
* **Rows 1–9 ($d(N)=5$).** Here $B\cap D=F$ holds, so Round 9 Lemma 6 applies. A classification of the rank-$5$ actions analogous to Round 9 Lemma 4 is needed. Table 2 restricts these to $(r,\dim L/B,\dim S)\in\{(2,2,2),(1,2,2),(2,3,1),(2,3,2),(2,3,3)\}$, with the stated $|H/J|$.
* **Computation.** $p$-group generation as in §6, once a working `pq` interface is available.

No claim is made about the global question. Neither a disproof nor a witness has been obtained.

## 8. Files

* `modules.g`/`.out`: the weak $N$-side screen.
* `modules2.g`/`.out`: the weak screen plus the uncoupled $M$-side filter.
* `modules3.g`/`.out`: the coupled screen of Proposition 7.
* `coinv_check.g`/`.out`: the test of Lemma 2.
* `t0.g`: the ANUPQ failure.
* Review scripts: `review_check.g`, `review_modules.g`, `review_joint.g`, `review_planes.g`.
