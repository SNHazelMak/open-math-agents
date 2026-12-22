# MO 163306, round 8 YES: moved kernels over a stable intersection

## STEP 0 — mechanical screen before reading the argument

From `research\mo-163306\aletheia\r8_yes` run `python audit.py`. It checks the saved logs, including equality of the eligible and completed ID sets, the stage counts, the exact list of parameters entering the second screen, the first differing entries there, and the three reported scores. It is **not** an independent rerun of GAP.

For a direct replay, use the GAP 4.16.1 command in `CONTEXT.md` with the Cygwin working directory set to this directory. For example:

```powershell
$rt='C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime'
$dir=& "$rt\bin\cygpath.exe" -u $PWD.Path
& "$rt\bin\bash.exe" --login -c "cd '$dir' && /opt/gap-4.16.1/gap -q -b checksmall.g < /dev/null"
```

Each named driver below is a separate invocation; its output is the corresponding `.out`. Check for `ALLDONE`, not just absence of errors. The three `verify` drivers instead give `MARK`, `GROUPS`, `SHAPES`, `PDER`. `score.ps1` runs a byte-for-byte local copy of `..\..\evolve\evaluate.ps1` and `evaluate.g` to keep the generated driver in this directory. Run the three scores sequentially, e.g. `.\score.ps1 cand_256_53064`.

| Driver or file | Expected screen |
|---|---|
| `checksmall.g`, `checkrank.g` | 19 direct examples at ambient orders 16 through 512; 7 abelian-model batches through ambient order 1024 |
| `bases128.g`, `scan128a.g`, `scan128b.g` | 2328 bases checked for eligibility; 140 + 103 completed IDs; no stage-5 rows |
| `order256b.g`, `scan256a.g`, `scan256b.g` | 34 distinct extension bases; 23 + 3 completed IDs; 192 stage-5 rows |
| `info256.g`, `bases256c.g`, `high1.g`, `high2.g`, `high3.g` | rank ranges; 466 IDs checked for eligibility; 16 + 89 + 128 completed IDs; 818 stage-5 rows |
| `postall.g`, `posttail.g` | 834 + 176 profiles checked, all separated |
| `cand_128_1621.g`, `cand_256_53064.g`, `cand_256_53089.g` | `.eval` scores 87.142857, 87.142857, 80.714286; all `valid:false` |
| `verify128.g`, `verify256.g`, `verify256c.g` | Direct checks of the designated kernels, in that order |

## Result and scope

**No witness.** The new rank obstruction below gives $d(D)\ge4$ in these moved families at *every* order. The finite computation closes F1 and F2 at $|D|=128$, including the old timeouts and capped groups. It also excludes them for $|D|=256$ with $d(D)\ge6$, and for a specified sample at ranks 4 and 5. The most interesting failed construction, `cand_256_53064.g`, has **identical kernel element-order profiles, isomorphic derived groups and centres, but classes 4 and 5**.

The supplied `CONTEXT.md` in this checkout ends with the round-6 material, census and tools. For round 7 I used `r7_yes/draft_2.md` and its corrections in `r7_yes/review_2.md`. I use the given lower bound $|M'|=|N'|\ge16$ from `r6_no/review_2.md`, further partial disproof A–E, following `r6_no/draft_2.md`, Corollary 10. The computational exclusions are conditional on this prior result and the GAP SmallGroups and automorphism computations. No symmetry of $C_P(M)$ and $C_P(N)$ is assumed.

## 1. Construction and filters

Use right conjugation, $x^y=y^{-1}xy$. Let $V=\langle b,c\rangle=C_2^2$, $c=b^t$, $c^t=bc$, $|t|=3$, so $V\langle t\rangle=A_4$. Use the same letters for the automorphisms induced on $D$. Choose $\alpha\in C_{\operatorname{Aut}D}(A_4)$ and $d\in D$ fixed by $\alpha,b,t$ with $\alpha^4=\operatorname{Inn}(d)$, meaning $x^{\alpha^4}=x^d$. Adjoin $z$ acting as $\alpha$, commuting with $A_4$, with $z^4=d$. Set
$$
P=D\langle z,b,c\rangle,\quad N=D\langle z\rangle,\quad
M=D\langle bz^2,c\rangle .
$$
F1 is $d=1$; F2 permits arbitrary $d$, **including** 1. Counts labelled F2-only below mean $d\ne1$, not that the extension cannot split after changing lifts.

**Lemma 1 (construction, round 7 Lemma 6).** These data give $|P|=16|D|$, $M\cap N=D$, normal kernels of the required quotient types, and pairwise isomorphic overgroups above $N$.

*Proof.* First form the semidirect product with complement $C_{4|d|}\times A_4$; $\alpha^{4|d|}=1$. For the cyclic generator $\hat z$, $\hat z^4d^{-1}$ centralizes every generator, has order $|d|$ by projection and powering, and generates a subgroup disjoint from $D$. Quotient by it and take the preimage of $C_4\times V$ modulo $D$. In that quotient the two specified kernels correspond to complementary subgroups of types $C_2^2,C_4$. The three-cycle fixes $N$ and permutes the three nonzero lines of $P/N$. Its conjugation gives the required isomorphisms. Rotating gives the other two moved kernels, so one marking suffices. This does not treat the fixed complement $D\langle b,c\rangle$. $\square$

**Lemma 2 (derived and action filters).** With $Y=D/D'$ written additively, put $W=D/N'$, $Q=D/M'$. Then
$$
N'/D'=(\alpha-1)Y,\qquad M'/D'=(b\alpha^2-1)Y+(c-1)Y.
$$
In a witness $A_4$ acts faithfully on $W$, hence $|W|\ge8$, with equality only for $C_2^3$. Also $Z(M)\le D$.

*Proof.* The lifts in each kernel commute. Factoring out $D'$ and all commutators with the indicated lifts makes that kernel abelian, and the displayed sums are precisely those commutators. They are invariant under the respective commuting operators. The $A_4$-action on $W$ is defined because $\alpha$ commutes with it.

If this action is not faithful, its kernel contains $V$ (the three involutions are conjugate, and a normal subgroup containing a three-cycle also contains nontrivial commutators with $V$). Thus $P/N'$ is abelian. Then $M'=N'=P'$ by equality of orders. Here is the strict-order argument of round 1, Theorem B: in $A=P/P'$ let $X=M/P'$ and $E=N/P'$. They are isomorphic. For $L=A[2^k]$, the indices $[A:X+L]$ and $[A:E+L]$ agree because the first equals $|2^kA|/|2^kX|$ and similarly for $E$. At the first $k$ for which $L$ has nontrivial image in $A/X=C_4$, its image has order two since $2L$ lies in $X$. Consequently exactly one of the three index-two overgroups of $E$ in $A$ contains $L$; the other two have fewer elements killed by $2^k$. But $G_i'=P'$ since $N\le G_i$, contradicting isomorphic abelianizations. This proves faithfulness. Among abelian groups of order at most eight only $C_2^3$ can have automorphism group containing $A_4$: the others have automorphism-group orders in $\{1,2,4,6,8\}$. Finally any element of $M\setminus D$ acts on $W$ as a nonidentity element of $V$, so cannot centralize $D$. $\square$

**Lemma 3 (abelian base; short argument specific to this family).** A witness here has nonabelian $D$.

*Proof.* Suppose $D$ abelian. Transport $D\le N$ along an isomorphism $N\to M$, obtaining abelian normal $F$ with $M/F=C_4$. If $DF=M$, then $D\cap F$ is central and the commutator pairing factors through $C_4\times C_2^2$ in its two arguments. Its values generate a group of order at most four, since the cyclic generator paired with two involutions suffices and both values square to one. This contradicts the prior lower bound. Otherwise $F\ne D$ by the quotient types, and $F\cap D$ has index two in $D$. Any $f\in F\setminus D$ acts on $D$ with commutator image of size at most two, since it fixes $F\cap D$ pointwise. This image depends only on $fD$ since $D$ is abelian. If $fD$ is shifted (one of $bz^2D,bcz^2D$), rotation gives the bound for both shifted generators, hence $|M'|\le4$ by Lemma 2 using those commuting generators. Otherwise rotation gives $|[D,b]|,|[D,c]|\le2$.

In this last case transport $D\le M$ into $N$ to obtain abelian normal $B$ with $N/B=C_2^2$. Again $DB=N$ would imply $|N'|\le4$ by the same pairing argument with the factors reversed. Otherwise $D\cap B$ has index two in $D$ and $z^2\in B$, so $|[D,z^2]|\le2$. Thus $|M'|\le 2^3$, again impossible. This is consistent with the more general stable-abelian exclusion of `r5_yes/review_2.md`, Additional theorem. $\square$

**Lemma 4 (norm and fixed space).** Write $F_0=Y/2Y$, $T=F_0^{\langle t\rangle}$, $X=\alpha-1$ on $F_0$. In a witness
$$
\bar d\in X^2T.
$$
If $Y$ is elementary abelian, $\bar d\ne0$, so $\dim T\ge3$ and $d(D)\ge5$. In particular F1 cannot have elementary abelian $Y$.

*Proof.* The involution $c$ lies in $M\setminus D$. Counting involutions and subtracting the common $D$ shows that $N\setminus D$ contains one too. It must be $z^2x$ for $x\in D$, so $d\,x^{\alpha^2}x=1$. Modulo $\Phi(D)$ this gives $\bar d=X^2\bar x$. Apply $1+t+t^2$ to both sides: this fixes $\bar d$, commutes with $X$, and projects to $T$ in characteristic two. If $Y$ is elementary and $d\in D'$, then $M^{ab}$ is generated by elements of order dividing two, whereas $N$ surjects onto $C_4$. Thus $\bar d\ne0$. Since $X^4=0$, $X^2T\ne0$ requires $\dim T\ge3$. The action of $t$ on $F_0$ is nontrivial: if trivial then $t-1$ sends $Y$ into $2Y$, so successive squarings of $t$ give the identity modulo successively larger powers of two, impossible for a nontrivial order-three action on $W$. Its nonfixed summand has dimension at least two. $\square$

## 2. A rank obstruction independent of the size of $D$

**Lemma 5.** No moved F1/F2 witness has $d(D)\le3$.

*Proof.* By Lemma 4's argument $t$ acts nontrivially on $F_0$. If $\dim F_0\le3$, the nonfixed summand has dimension two and is irreducible (the polynomial $s^2+s+1$); the fixed summand has dimension zero or one. A commuting 2-power order operator $\alpha$ must be the identity on $F_0$: on the irreducible summand the invertible commuting maps are $\mathbb F_4^\times$, and the fixed summand admits only the identity. Hence $d\in2Y$ in additive notation by Lemma 4. Write $r=\dim F_0$. Modulo squares and commutators the ranks of $N,M$ are respectively $1+r$ and $2+\dim(F_0/[F_0,V])$. Indeed the sole power relations beyond those of $D$ are $z^4=d$ in $N$ and $(bz^2)^2=d,\ c^2=1$ in $M$; none now imposes a mod-two relation. Equality forces $\dim[F_0,V]=1$. This invariant line is impossible if $r=2$, and if $r=3$ it must be the fixed line. Thus $F_0/[F_0,V]$ is irreducible of dimension two.

Now put $B=Y/4Y$. Since $(\alpha-1)B\subseteq2B$, expanding $\alpha^2$ gives $\alpha^2=1$ on $B$. Consequently $Q/4Q=R:=B/[B,V]$. The mod-two reduction of $R$ is the irreducible module just obtained. Every abelian group here with a $t$-action decomposes as the direct sum of its fixed group and the image of $t-1$, by the idempotent $(1+t+t^2)/3$ (three is invertible). This decomposition respects quotients and reduction modulo two. In particular $R$ has no nonzero fixed element: a nonzero fixed summand would have nonzero mod-two reduction. Hence $d$ maps to zero in $R$, and
$$
M^{ab}/4M^{ab}\cong R\times C_2^2 .
$$
The left side surjects onto $C_4$ since $N$ does. Thus $2R\ne0$, and multiplication by two from the irreducible $R/2R$ onto $2R$ forces $|2R|=4$. It follows that $R=C_4^2$.

Write $B=S\oplus U$ for its fixed and nonfixed summands. Then $S$ is cyclic nontrivial, and $U$ has two generators and exponent dividing four. Since $S$ maps to zero in $R$, $U$ surjects onto $R$ and hence maps isomorphically. Thus $[B,V]=S$. On $S$ the three conjugate involutions of $V$ act identically since $t$ acts trivially there; as the third is the product of the first two, all act trivially. Each $(v-1)B$ then has exponent at most two: $v$ fixes its image and $v^2=1$. So $S=C_2$ and $d$, being fixed and in $2B$, is zero in $B$.

Finally $\alpha$ fixes $S$ and preserves $U$. On $U$ the image of $\alpha-1$ lies in $2U$, an irreducible module, so has order one or four. Therefore $|B/(\alpha-1)B|$ is 32 or 8. The order of $N^{ab}/4N^{ab}$ is four times this since $d=0$ in $B$. Neither 128 nor 32 equals $|R\times C_2^2|=64$. $\square$

The independent `rank.g` check works on all abelian $Y$ of rank at most three and orders $1,2,4,\ldots,64$. It uses `AllHomomorphismClasses` in a permutation copy of $\operatorname{Aut}Y$, all commuting $\alpha$ of order dividing four, and all fixed $d$ satisfying the norm equation in $Y$. Faithfulness on $W$ is imposed. The `RANK` vector counts bases, faithful embeddings up to conjugacy, retained tuples and mod-two matches. There were 21 mod-two matches across these batches; each failed modulo four. This tests the rank argument on abelianization models, not a census of nonabelian lifts.

## 3. Exhaustive enumeration within the stated families

**Lemma 6 (transversal search).** For $A=\operatorname{Aut}D$, the following enumeration misses no eligible marked construction, up to conjugating its data.

1. Use representatives of the classes of order-three elements in one Sylow 3-subgroup of $A$. For each such $t$, use representatives $\alpha$ of conjugacy classes in $C_A(t)$ having order dividing $|D|$.
2. With $C=C_A(\alpha)$ and $L=C_C(t)$, run through a right transversal $Lx$ in $C$, setting $b=x^{-1}x^t$. Keep involutions satisfying $b b^t=b^{t^2}$, nontrivial on $W$, once per $L$-orbit. Set $c=b^t$.
3. For each tuple use every $d\in D$ fixed by $\alpha,t,b$ with $\alpha^4=\operatorname{Inn}(d)$.

*Proof.* Every order-three element is conjugate into the chosen Sylow subgroup; possible repetitions are harmless. The remaining conjugacies in step 1 fix $t$. Since $D$ is nonabelian, $D/Z(D)$ is noncyclic, and every element order in it divides $|D|/4$ (its cyclic subgroup has index at least two, and $|Z(D)|\ge2$). Thus $\alpha^4$ inner implies $\alpha^{|D|}=1$; there is no order-eight cutoff. The map $x\mapsto x^{-1}x^t$ is constant on $Lx$, and every admissible $b$ arises by taking $x=c$, since $c^{-1}c^t=c(bc)=b$. Conversely the retained relation gives commuting distinct involutions $b,b^t$ rotated by $t$; their product has order two, and the generated group with $t$ is $A_4$. Conjugating by $L$ fixes $\alpha,t$ and bijects the allowed $d$ sets, so retaining one $b$ from each orbit is valid. $\square$

**Lemma 7 (cheap separators).** For $k=2,4,\ldots$ a power of two, the order of $H^{ab}/kH^{ab}$ is
$$
\min(k,s)^{4/s}\,[D:H'D^k\langle d^{\max(1,k/s)}\rangle],
\qquad (H,s)=(N,4)\ \text{or}\ (M,2).
$$
Here $D^k$ denotes the subgroup generated by $k$th powers. For a coset $yD$ of order $m$ in $H/D$ and $x\in D$,
$$
|yx|=m\,\big|y^m x^{y^{m-1}}\cdots x^y x\big|.
$$

*Proof.* In the abelianization the $D$ image is $D/H'$, and the other generators commute, with exactly the power relations of Lemma 5 (their images in $H/D$ are independent). Modulo $k$th powers the cyclic factor of order $s$ contributes $\min(k,s)$ choices; its $s$th power $d$ imposes the displayed additional relation on $D/H'$, obtained by taking the least common multiple of $k,s$. The extra generator $c$ for $M$ contributes another factor two. The second formula follows by multiplying out $(yx)^m$; the order of $yx$ is divisible by $m$. $\square$

`screen.g` uses permutations on the elements of $D$. It requires $16\le |N'|\le |D|/8$, and $\Phi(D)\le N'$ at the upper endpoint by Lemma 2. At order 128 the endpoints coincide; $W$ is a three-dimensional quotient of $F_0$ on which $t$ fixes a line. Thus $F_0$ must have a fixed vector too (apply $1+t+t^2$ to a lift), explaining the preliminary test $[F_0,t]\ne F_0$. `Tight8` in the high-rank run additionally requires an involution over $z^2D$, and for elementary $Y$ requires $d\notin\Phi(D)$ and $\dim T\ge3$ (Lemma 4). These are necessary, not heuristic.

The script computes the two derived subgroups **inside $D$**, then compares their orders, abelianizations of the kernels via Lemma 7, derived-group `IdGroup`, and involution counts outside $D$, in that order. The last test compares $z^2D$ with $cD$ plus twice $bz^2D$; rotation equates the two shifted counts.

`shape.g` reconstructs each surviving action and checks its relations. It compares the element-order distribution outside $D$, then class, then centre size. For $N$ use inversion to pair $zD,z^3D$. For class start at $D$ and iterate $K\mapsto[K,D]\prod_u[K,u]$ with the lifts of the outside generators. The first step is $H'$ and subsequent steps give the lower central series: modulo $[K,D]$ the images of $k^{-1}k^u$ are additive in $k$ because $K\le D$, and the generated subgroup is stable under the lifts since their commutators with any element of $K$ belong to it. Thus generators of $K$ suffice. For centrality of $yx$, $y$ a chosen product of the commuting lifts, require $x$ fixed by all of them and $(w^y)^x=w$ on generators $w$ of $D$. `small.g` compares these formulas with actual groups, checks the norm and centre constraints and compares the transversal with brute force on small automorphism groups. `IdGroupsAvailable(512)` is **false** here (`info256.out`); `IdGroup` was used for the much smaller derived groups. No row survived to require full kernel `IsomorphismGroups`.

## 4. Finite results

The columns record the first separator, except that “next” counts rows needing `shape.g`. Counts are parameter rows, **not** distinct groups. `DONE` gives the two five-entry histograms, then counts of $t$, filtered $\alpha$, $\alpha$ with some possible $d$ before checking $b$, transversal entries, retained $b$ orbits and tested tuples, followed by elapsed seconds.

| Sample | $d$ | derived order | kernel abelianization | derived ID | involutions | next |
|---|---|---:|---:|---:|---:|---:|
| 128, all eligible | 1 | 430 | 124 | 80 | 0 | 0 |
| 128, all eligible | nonidentity | 954 | 284 | 336 | 8 | 0 |
| 256, extensions | 1 | 3904 | 1510 | 1592 | 672 | 88 |
| 256, extensions | nonidentity | 18912 | 8230 | 4824 | 2528 | 104 |
| 256, rank 6 or 7 | 1 | 4424 | 5626 | 1230 | 916 | 16 |
| 256, rank 6 or 7 | nonidentity | 18756 | 15712 | 4190 | 2080 | 802 |

**Order 128.** `bases128.g` visits all 2328 IDs. It skips abelian groups, rank below three, $|D'|>|D|/8$, and automorphism groups of order prime to three. These skips follow from Lemmas 2, 3 and 5 (the script retains rank three as a control). Exactly 243 eligible IDs finished; all 33 F1 timeouts, 11 F2 timeouts, eight named caps and the omitted tails are included. No automorphism size cap. In particular 1121 yielded no admissible $b$, 2221 no eligible $\alpha$, and 2327 eight nonidentity-$d$ rows all failing abelianization. Among all 2216 rows only 1621 reached involutions; 1620 already fails on **derived-group ID**, a stricter check than derived abelianization.

**Order 256.** `order256b.g` forms $D_0\times C_2$ and all $(D_0\times C_4)/\langle(u,z^2)\rangle$ for central involutions $u$ of bases $D_0$ with IDs 1617, 1618, 1620, 1621, 1602, 1639, 1640, 2169, 1121, 2221 and 2327 at order 128. Of 34 distinct resulting IDs, 26 pass eligibility. Of their 192 second-stage rows, 96 fail element orders, 24 class and 72 centre size. Separately GAP `SmallGroupsInformation(256)` identifies 55626–56091 as all rank-six and rank-seven IDs. Of 466, 233 pass eligibility; of the 818 second-stage rows, 810 fail element orders and eight centre size. The two samples overlap in nine eligible bases; do **not** add their totals as distinct searches. Their union has 250 eligible IDs. The lower-rank eligible sample is precisely 6853, 27524, 27537, 53039, 53040, 53059–53064, 53089–53091 and 53136–53138.

## 5. Three scored candidates and the remaining gap

Each `cand_*.g` calls `build.g`, gives the designated tuple via `Marking8()` and returns its ambient group via `Candidate()`. The three lists encode the images of GAP's minimal generators under $\alpha,b,t$ by positions in `AsList(D)`; the last integer indexes $d$. The evaluator maximizes over markings, so the direct checks, **not** the score, establish the following facts. All three markings have $|P'|=64$, $|J|=4$.

| Base | $\lvert P\rvert$ | score | common derived ID | obstruction in the marked kernels, $M$ then $N$ |
|---|---:|---:|---|---|
| $(128,1621)$ | 2048 | 87.14 | $(16,11)$ | 64 vs 80 elements squaring to one, including identity; class 4 vs 5 |
| $(256,53064)$ | 4096 | 87.14 | $(16,11)$ | class 4 vs 5 despite identical element orders and cyclic centres of order four |
| $(256,53089)$ | 4096 | 80.71 | $(16,10)$ | elementary centres of orders 32 vs 16 despite identical element orders and class three |

For 53064 both kernels have abelianization $C_4\times C_2^4$, 160 elements squaring to one, and respectively 96, 416 and 256 elements of orders 2, 4 and 8 outside $D$. It is a central-product extension of the 1620/1621 bases. Merely making the full order distributions agree does not remove the class difference.

**Open.** In these moved families the unsearched order-256 possibilities are at ranks four and five, with non-elementary abelianization required at rank four. Larger bases, other extensions (notably twisting the $V$ lifts), and configurations without such a cycling symmetry remain open. An isomorphism of the marked kernels in any admissible construction would suffice by Lemma 1. None of the computations excludes other markings on arbitrary groups, nor do they settle MO 163306.
