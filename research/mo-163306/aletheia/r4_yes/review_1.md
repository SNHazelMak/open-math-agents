# Round 4 YES — review of draft 1

**Verdict: wrong.** There is no claimed witness or general solution. The *full* cheap-key rejection of the logged sample is supported, but the asserted earlier rejection is false in a fully completed row of that very sample. Conjecture 8 is false, including for moving kernels. The regular wreath family can be excluded by rank.

## Numbered issues

1. **Wrong — §3.1, lines 222–225; §4, lines 247–248; §5, lines 272–273.** In `sym_body.g:63–67`, `STATS.key` is incremented **after** equality of the full `CheapKey`, not after the derived-order and abelianization checks. The zero count says nothing about how many pairs reached `CheapKey`. Moreover, line 61 skips $MN\ne P$, so the sample does not compare every $C_4$-kernel without qualification.

   I reran **all 18** homomorphism classes for $H=\mathrm{SG}(192,191)$, $U=\mathrm{SG}(16,2)$, independently counting each stage (`review_check_1.g`, `AuditR4`). The original `r4.out:28–29` has counter difference $[18,50,7,752,0]$, exactly reproduced. Of the 752 comparisons, **eight** agree on derived order and abelianization, including **six with $M^c\ne M$**. In each, $M=\mathrm{SG}(256,6757)$ and $N=\mathrm{SG}(256,13325)$ up to isomorphism; $|M'|=|N'|=4$, $M^{ab}\cong N^{ab}\cong C_2^2\times C_4^2$, $|P'|=16$. They first separate at $|Z(M)|=32$ versus $|Z(N)|=16$; the exponents are also different, 4 versus 8. These tests do not depend on the enumeration order of homomorphisms. The six moving instances have class-two $P$, $M'\ne N'$, nontrivial action on $N$, and no Proposition E forbidden involution. `review_cand_1.g` selects a moving instance; `review_cand_1.eval` reports 77.5, not a witness. Replace the claimed separator by the full cheap key. Also, *derived order* is not *derived length*.

2. **Wrong as a proposed obstruction — Conjecture 8, lines 252–255.** Issue 1 already refutes this. For an independent hand-checkable example, set
   $$
   B=\langle k\rangle\rtimes\langle t\rangle,\quad |k|=|t|=4,\quad k^t=k^{-1},\qquad
   P=Q_8\times B,\qquad N=Z(Q_8)\times B.
   $$
   Write $Q_8=\langle i,j\rangle$ and let $\tau$ cycle $i,j,ij$ while fixing $B$. This has order three and cycles the lines in $P/N$. Define $F:P\to C_4$ additively by $F(t)=1$, $F(k)=F(j)=0$, $F(i)=2$. These values respect the presentations, and $F(N)=C_4$ gives $MN=P$ for $M=\ker F$. Here $M=\langle it^2,j,k\rangle\cong Q_8\times C_4$: the first two generate the graph of $Q_8\to\langle t^2\rangle$ sending $i$ to $t^2$ and $j$ to 1, and $t^2$ is central. It is moved since $j\in M$ but $ij\notin M$. Both derived orders are 2 and both abelianizations are $C_2^2\times C_4$, whereas the centers are $C_2\times C_4$ and $C_2^3$. Setting $F(i)=0$ gives a fixed-kernel example too. GAP confirms $P=\mathrm{SG}(128,1082)$, $M=\mathrm{SG}(32,26)$, $N=\mathrm{SG}(32,23)$, and each $G_i=\mathrm{SG}(64,59)$. The conjecture does **not** assume $M\cong N$, so earlier exclusions for actual witnesses do not disqualify these counterexamples. Even restricting to class at least three would not suffice: take the product of the example from issue 1 and both kernels with a common dihedral group of order 16, extending $\tau$ trivially; the quotients and movement persist, the abelianizations acquire the same factor, and both derived orders are multiplied by four.

3. **Major — §5, lines 285–287.** An automorphism cycling the three overgroups yields one of $3$-power order by removing the prime-to-3 part, not automatically one of order 3 still cycling them. In a cyclic group of order 9 mapping onto $C_3$, the order-three subgroup is in the kernel. Theorem 6 neither supplies an order-three lift nor excludes every fixed-$M$ witness. Thus even a true order-three-only replacement for Conjecture 8 would leave a lifting gap. On the YES side, `IdGroup` applies here to kernels of order at most 256, not arbitrary larger-family kernels.

4. **Minor — Lemma 7, lines 153–155, 166–167, 175–176.** Explicitly assume $V\cong C_2^2$ is normalized and acted on nontrivially by $c$, or stipulate the displayed $C_4\times A_4$ decomposition as a hypothesis. Merely centralizing $z$ does not imply it: $C_4\times V\times C_3=\mathrm{SG}(48,44)$ is abelian. With the intended action, all three deductions are correct. Also, being nonzero on $U$ does not imply that $F$ moves: for a direct factor $U=C_2$ with trivial action, add its nonzero homomorphism into $2C_4$ to the projection. Say simply “every non-$\tau$-invariant $F$ moves its kernel.” The search keeps one representative up to sign per kernel.

5. **Minor — §3.1, lines 182, 198–220.** `t0.out` lists **70**, not 72, eligible order-192 groups. The six logs have 137 `DONE` rows, **96 complete**, 15 partially processed and 26 with zero homomorphisms tested. The 41 `CAP` lines are included in the 137. Per-run complete counts are $(1,16,13,65,0,1)$. The r4 completed $H$ ranges examine 13 possible IDs but actually log only IDs $2,10,12,13,14$ for each. The sums $1804,5868,3202,67768,0$ are correct **with multiplicity**, not a count of distinct group isomorphism types. The filters do not record how many kernels moved. The score 61.43 for `cand_sym_1024.g` reproduced, but the evaluator maximizes over all eligible $N$; it does not identify the maximizing $N$ as the specific one used for candidate selection.

6. **Minor — lines 55–56, 98–100, 265, 267.** The orbit contains three distinct kernels since a nontrivial orbit has size divisible by 3; they are isomorphic to $N$ only **assuming** $M\cong N$. Lemma 4 proves the specified direct-cube assertion, not a classification of all symmetric constructions: remove the general necessity claim about gluing versus outer actions unless proved. Lemma 3 states only the $N$ conclusion, not all of Theorem 6(b). If $\tau$ fixed $D$ pointwise, it would preserve $D$ and act trivially on $N/D\cong C_4$ by coprimality, so Lemma 6.0 would force it to fix $N$ pointwise. This supplies the missing implication without assuming $D$ stable a priori. The wreath size bound concerns **hypothetical witnesses**, not arbitrary wreath products.

## Verified partial results

* **Lemmas 1 and 2.** The action on the three lines is faithful and order three means a 3-cycle. Stabilizing the kernel induces a 3-power-order element of $\operatorname{Aut}(C_4)=C_2$, hence the identity. The reverse implication is immediate.
* **Lemma 3 as stated.** The invoked paragraph of round 2, Theorem 6(b), uses only the action on $N$ and $P/N$ in constructing the centralizing supplement. Neither the direct-factor contradiction nor the cited quaternion central-product exclusion requires stability of $M$.
* **Lemma 4 as stated.** With the given commutator convention, both identities in the normality argument are valid. The displayed commutators isolate every generator of $H'$ in each coordinate, giving $N'=P'$.
* **Lemma 5.** The sum is the regular permutation module's coinvariant projection. The only rotating quotient kills the full trivial summand, hence has kernel $X^4$. The sum description of $F|_{X^4}$ in fact holds even if $F$ moves. Nonabelian $X$ with a $C_4$ quotient necessarily has order at least 16.
* **Lemma 6 and Lemma 7 under the displayed $C_4\times A_4$ hypothesis.** $P$ is the inverse image of the normal Sylow subgroup, and conjugation restricts with order dividing three. In the specified projection case, $z^2$ is in the required coset, both kernels are stable, and the prohibited commutator containment makes $P/N'$ abelian. These are valid applications of Proposition E, Theorem 6(c), and Theorem B.
* **Search logic.** The maximal-subgroup intersection method is exact: if $X^c\ne X$ and $X^{c^2}$ contains their intersection, the three distinct maximals contain that same index-four subgroup, hence $c$ preserves it and cycles the overgroups. Conversely every rotating quotient supplies just such a triple. Enumeration on the abelianization with epimorphisms identified up to sign is complete. The full-key no-hit conclusion is supported for the logged builds only.

## Additional verified obstruction: the regular wreath family is impossible

Use the forced $N=X^4$ of Lemma 5. Write $d=d(X)$; a witness requires $X$ nonabelian, so $d\ge2$. For **any** epimorphism $F:P\to C_4$, the restriction to $N$ is the sum of four copies of $h:X\to C_4$. This $h$ is onto since $F(V)$ has exponent at most two. Let $M=\ker F$, $L=M\cap N$. Then $M/L\cong V$.

In fact $L'=X'^4$: for any $x,y\in X$ placed in the same coordinate, balance their $h$-values separately in two different auxiliary coordinates to give elements of $L$. Their commutator is supported in the original coordinate and equals $[x,y]$ there. The reverse inclusion follows from $L\le N$.

Write $A=X^{ab}$, $B=\ker(\bar h:A\to C_4)$ and choose $a\in A$ with $\bar h(a)=1$. Thus
$$
L^{ab}=\{(a_v)\in A^V:\ \textstyle\sum_v\bar h(a_v)=0\}.
$$
Conjugation by $M$ on this group factors through the regular permutation action of $V$: the base acts trivially modulo $X'^4$. Write $e_v(b)$ for a single-coordinate vector. As a $V$-module the displayed kernel is generated by $e_1(B)$ and $\Delta_s=e_s(a)-e_1(a)$ for two generators $s$ of $V$. Indeed $\Delta_{uv}=\Delta_u+u\Delta_v$, and modulo $B^V$ all sum-zero vectors in $C_4^V$ are combinations of differences. Since $B\le A$ is abelian, $d(B)\le d(A)=d$ by comparing their subgroups of elements killed by 2. The image of $L$ in $M/\Phi(M)$ is a quotient of the coinvariants of $L^{ab}$, so has dimension at most $d+2$. Including the two generators of $M/L$ gives
$$
d(M)\le d+4<4d=d(N)\qquad(d\ge2).
$$
This excludes all twists on $V$, not only invariant $F$. It does not settle the original question.

## Reproducibility

Run GAP 4.16.1 from this directory with `gap -q -b -T review_check_1.g`; see `review_check_1.out`. Tests include split groups of orders 16, 32, 64, 128 and 256, both order-128 counterexamples, the cube and wreath controls, and the completed r4 row. The two larger wreath examples $X=C_4\times C_2$ and $X=\mathrm{SG}(16,4)$ both have $d(N)=8$, $d(M)=5$ for the tested untwisted and twisted projections. No `IdGroup` call exceeded order 256. Both candidate scores were obtained using the project's `evaluate.g` directly to keep generated files in this directory.
