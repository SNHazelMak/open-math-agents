# MO 163306, round 5, YES track (construction): draft 2

**Status: no witness found; no claim that the question is solved.** Changes from draft 1, following
`review_1.md`:

* §1 is strengthened (Theorem 2). For abelian $D=M\cap N$, at one specific power level the three non-trivial $D$-cosets of
  $M$ cannot all have the same count. Consequently no symmetric construction has a cycling automorphism that
  fixes the $C_4$-kernel over abelian $D$. This holds unconditionally, without a split hypothesis, and for every $|P|$.
* New Proposition 4 describes the moved kernels with $\tau(D)=D$. Over $D$ there are exactly four complementary
  $C_4$-kernels: $\tau$ fixes one and cycles three. It also gives the counting constraint on the moved ones and shows
  that the fixed one is never isomorphic to $N$.
* The false Remark 4 is corrected (issue 1). Moving $M$ need not move $D$.
* §2 is corrected (issues 2–4): no novelty claim and no "further from a witness" comparison; the best cycling score
  is 77.5; all sampling guards are stated; and a new pair-level run uses reproducible count caps. It records a new
  stage-5 near-miss, which lies inside a region already closed in round 4.
* Issue 5: the $D_8$ example now states $|s|=2$.

Notation is as in `CONTEXT.md`: $(P,M,N)$ with $P/M\cong C_4$, $P/N\cong C_2^2$ and $D=M\cap N$. A witness is in Case 2
(Theorem 4 of round 1), so $Q:=P/D\cong C_4\times C_2^2$, with $N/D=\langle\bar a\rangle\cong C_4$ and $M/D\cong C_2^2$.
Put $e=\bar a^2$. For $X\le P$ let $c_k(X)=\#\{x\in X:x^{2^k}=1\}$, and for $q\in Q$ let
$i_k(q)=\#\{x\in P:xD=q,\ x^{2^k}=1\}$. A *cycling automorphism* is $\tau\in\operatorname{Aut}P$ with $\tau(N)=N$ that
induces an automorphism of order 3 on $P/N\cong C_2^2$. Such a $\tau$ permutes $G_1,G_2,G_3$ transitively, so it forces
$G_1\cong G_2\cong G_3$. Note that MO 163306 does **not** assume such a $\tau$. All statements below that mention
$\tau$ concern symmetric constructions only.

---

## 1. Counting obstructions over an abelian intersection

### Lemma 1 (coset power counts over an abelian normal subgroup)
Let $X$ be a finite group, $D\trianglelefteq X$ abelian, and $s\in X$, $n\ge1$ with $s^n\in D$. Then
$\#\{x\in Ds:x^n=1\}$ is $0$ or $|\ker T|$, where $T:D\to D$, $T(d)=\prod_{i=0}^{n-1}s^ids^{-i}$. In a 2-group this
number is therefore $0$ or a power of 2.

*Proof.* $(ds)^n=d\,(sds^{-1})(s^2ds^{-2})\cdots(s^{n-1}ds^{-(n-1)})\,s^n=T(d)s^n$. Each factor lies in $D$ by normality.
$T$ is a homomorphism because $D$ is abelian and each $d\mapsto s^ids^{-i}$ is an automorphism of $D$. So the solution
set of $T(d)=s^{-n}$ is empty or a coset of $\ker T$. $\square$

*Checks.* `v_lemma2.out`: all 21,696 counts (every group of order 64, abelian $D$ with quotient $C_4\times C_2^2$, every
coset, $k\le3$) are $0$ or a power of 2. The reviewer's `review_1.out` re-verifies this at orders 16–64 and on
sampled groups of orders 128/256.

Abelianness cannot be dropped. Take $X=D_8\times\langle s\rangle$ with $|s|=2$, $D=D_8\times1$, and let $r\in D_8$ be a
reflection. The coset $Ds=D(rs)$ contains the six involutions $ds$ with $d^2=1$, so its count is 6.

### Theorem 2 (equal $M$-coset counts are impossible over abelian $D$)
Let $P$ be a finite 2-group in Case 2 as above, with $D$ abelian and $c_k(M)=c_k(N)$ for all $k$ (true if $M\cong N$).
Let $j\ge1$ be the least integer with $y_j:=i_j(e)>0$. Then the three non-trivial cosets $v_1,v_2,v_3$ of $M/D$ do
**not** all satisfy $i_j(v_1)=i_j(v_2)=i_j(v_3)$.

*Proof.* The integer $j$ exists, because the coset $De$ is non-empty and $P$ is a 2-group. Write $z_k=i_k(\bar a)$. Inversion maps
$D\bar a$ onto $D\bar a^{-1}=D\bar a^3$, so $i_k(\bar a^3)=z_k$, and
$$c_k(N)=c_k(D)+y_k+2z_k,\qquad c_k(M)=c_k(D)+i_k(v_1)+i_k(v_2)+i_k(v_3).$$
We claim $z_j=0$. If $j=1$, every element of $D\bar a$ maps to an element of order 4 in $P/D$, so it has order
$\ge4$. If $j>1$ and $x\in D\bar a$ has $x^{2^j}=1$, then $x^2\in De$ (as $(da)^2=d\,(ada^{-1})\,a^2$) and
$(x^2)^{2^{j-1}}=1$. That gives $y_{j-1}>0$ and contradicts the minimality of $j$. If all three $i_j(v_\ell)$ equal
some $x_j$, then $c_j(M)=c_j(N)$ gives $3x_j=y_j>0$. But $e$ satisfies $a^4\in D$, so Lemma 1 (with $s=a^2$, $n=2^j$)
makes $y_j$ a power of 2, which is not divisible by 3. This is a contradiction. $\square$

This is the reviewer's "stronger fixed-kernel obstruction" with the proof written out in full. It uses only
$c_j(M)=c_j(N)$ at the single level $j$, needs no transport of $D$, and uses no earlier exclusion theorem.

### Corollary 3 (no cycling automorphism fixes the kernel over abelian $D$)
Let $(P,M,N)$ be a witness with $D$ abelian. No cycling automorphism $\tau$ satisfies $\tau(M)=M$. In particular:

1. There is no such $\tau$ when $M$ splits over $D$ or when $M\setminus D$ contains involutions (the split hypothesis of draft 1
   is unnecessary).
2. **Split $C_4\times A_4$ family, abelian base.** Let $S=U\rtimes(\langle z\rangle\times(V\rtimes\langle c\rangle))$, with
   $U$ an abelian 2-group, $|z|=4$, $V\cong C_2^2$, and $c$ of order 3 centralising $z$ and acting non-trivially on $V$.
   Let $P=U\rtimes(\langle z\rangle\times V)$, $N=U\langle z\rangle$ and $M_0=U\rtimes V$. Then $(P,M_0,N)$ is never a
   witness.

*Proof.* If $\tau(M)=M$ and $\tau(N)=N$, then $\tau(D)=D$. The natural map $M/D\to P/N$ is a $\tau$-equivariant
isomorphism ($MN=P$, $M\cap N=D$), so $\tau$ permutes $v_1,v_2,v_3$ transitively. Since $\tau$ is an automorphism with
$\tau(D)=D$, it follows that $i_k(v_1)=i_k(v_2)=i_k(v_3)$ for every $k$. This contradicts Theorem 2. For (2), $D=U$ is
abelian, and conjugation by $c$ fixes $N$ and $M_0$ and cycles the $G_i$ (r4_yes, Lemma 7). $\square$

*Checks.*
* `review_1.out`: there are 6,032 markings with equal profiles on the three Klein cosets, and every one fails the
  count equality at the first non-empty $De$ level. Ninety-six split-family action classes are all separated.
* `profiles2.out` (new): at orders 32 and 64, all 7,632 markings $(C,W_0)$ over abelian $D$ were tested. None
  satisfies the fixed-kernel count conditions.
* In the new census `d1.out`/`d2.out` (§2), every $\tau$-fixed pair with abelian $D$ has $c_j(M)\ne c_j(N)$ at the
  Theorem 2 level. That is **96/96** pairs in d1 and ****42/42**** in d2, including the fixed stage-5 near-misses
  of §2.3.

### Proposition 4 (moved kernels with $\tau$-stable $D$)
Let $\tau$ be a cycling automorphism, and let $M$ be a $C_4$-kernel with $MN=P$ and $\tau(D)=D$. Let $\sigma$ be the
automorphism of $Q=P/D$ induced by $\tau$, and $\Omega=\Omega_1(Q)\cong C_2^3$.

1. $\Omega=\langle e\rangle\oplus W_0$, where $W_0$ is the **unique** $\sigma$-invariant complement of $\langle e\rangle$ in
   $\Omega$. The $C_4$-kernels $L\supseteq D$ with $L\cap N=D$ correspond bijectively to the four complements $W$ of $\langle e\rangle$ in
   $\Omega$, namely $W_f=\{w+f(w)e : w\in W_0\}$ for $f\in\operatorname{Hom}(W_0,\mathbb F_2)$. The automorphism $\tau$ fixes
   $M_0=\pi^{-1}(W_0)$ and permutes the three $M_f$ ($f\ne0$) cyclically, so the three $M_f$ are mutually isomorphic.
2. Let $x_k=i_k(w)$ for $w\in W_0^\#$ and $x'_k=i_k(w+e)$ for $w\in W_0^\#$. Both are independent of $w$. Then for $f\ne0$
   $$c_k(M_f)=c_k(D)+x_k+2x'_k,\qquad c_k(M_0)=c_k(D)+3x_k .$$
   So $c_k(M_f)=c_k(N)$ holds for all $k$ if and only if $x_k+2x'_k=y_k+2z_k$ for all $k$.
3. If $D$ is abelian, then $M_0\not\cong N$. If, moreover, $M=M_f$ is a witness kernel, then at the least level $j$ of
   Theorem 2 we have $x_k=x'_k=0$ for $k<j$ and $x_j+2x'_j=y_j=2^g$.

*Proof.* (1) $2Q=\langle e\rangle$ is characteristic, so $\sigma(e)=e$. Since $\Omega\cap(N/D)=\langle e\rangle$, the map
$\Omega/\langle e\rangle\to Q/(N/D)\cong P/N$ is a $\sigma$-equivariant isomorphism, so $\sigma$ acts on
$\Omega/\langle e\rangle$ with order 3. By Maschke's theorem ($\gcd(3,2)=1$), the $\mathbb F_2\langle\sigma\rangle$-module
$\Omega$ has an invariant complement $W_0$ to $\langle e\rangle$. The other complements are the graphs $W_f$, and
$\sigma(W_f)=W_{f\circ\sigma^{-1}}$ because $\sigma$ fixes $e$. Here $W_0$ is the irreducible 2-dimensional module with
$\sigma$ of order 3, and $\operatorname{Hom}_{\langle\sigma\rangle}(W_0,\mathbb F_2)=0$. So $f\mapsto f\circ\sigma^{-1}$
fixes only $f=0$ and permutes the three non-zero $f$ cyclically. Now let $L$ be a $C_4$-kernel with
$L\supseteq D$ and $L\cap N=D$. Then $L/D\cong C_2^2$, so $L/D\le\Omega$, and $e\notin L/D$; hence $L/D$ is a complement
$W$. Conversely, for every complement $W$ we have $W\cap\langle\bar a\rangle=0$. So $\bar a$ has order 4 in $Q/W$, which has order 4;
thus $Q/W\cong C_4$ and $\pi^{-1}(W)\cap N=D$. Since $\tau(D)=D$, $\tau$ acts on this set of kernels through $\sigma$.
(2) $\sigma$ permutes $W_0^\#$ transitively and $\{w+e\}$ transitively, and $\tau$ preserves $D$-cosets. So the
coset counts are constant on these orbits. $W_f^\#$ consists of $\ker f\setminus0$ (one element of $W_0^\#$) and two
elements $w+e$.
(3) $c_k(M_0)=c_k(D)+3x_k$, and the argument of Theorem 2 gives $c_j(M_0)\ne c_j(N)$. The remaining statement is
the proof of Theorem 2 with $z_k=0$ for $k\le j$ and $y_k=0$ for $k<j$. $\square$

**What Proposition 4 does and does not give.** In a symmetric construction over abelian $\tau$-stable $D$, the four
complementary kernels split as $1+3$: the fixed one is never $\cong N$, and the three moved ones are isomorphic to
each other. Unlike Theorem 2, the level-$j$ equation $x_j+2x'_j=2^g$ is solvable in $\{0\}\cup2^{\mathbb N}$ (for example
$(x_j,x'_j)=(0,2^{g-1})$, $(2^{g-1},2^{g-2})$ or $(2^g,0)$). So this counting argument gives **no** obstruction for
moved kernels, and I do not claim one. Empirically, however:

* `profiles2.out`: at orders 32 and 64, none of the 7,632 abelian-$D$ markings satisfies all the moved-kernel count conditions
  (equal profiles on $W_0^\#$ and on $W_0^\#+e$, and $x_k+2x'_k=y_k+2z_k$ for every $k$). Nonabelian $D$ cannot occur
  there, since $|D|\le4$.
* `profiles3.out` (order 128, partial): order 128, SmallGroup ids 1–1939 (stopped by the deadline): 4,448 abelian $D$ (71,168 markings) and 272 nonabelian $D$ (4,352 markings); **0** pass the fixed-kernel conditions and **0** pass the moved-kernel conditions (nonabelian $D$ included, where Lemma 1 is not available). These are necessary symmetric-profile conditions only, so no actual $\tau$ is constructed; the data suggest, but do not prove, that the moved-kernel equations are also unsolvable.

### Remark 5 (corrected version of draft 1's Remark 4)
Moving $M$ **need not** move $D$. Take $P=\langle z\rangle\times\langle u,v\rangle\cong C_8\times C_2^2$,
$N=\langle z\rangle$ and $M=\langle u,z^2v\rangle$, with $\tau$ fixing $z$ and $u\mapsto v\mapsto uv\mapsto u$
(`review_1.out`, "moved M and stable D"). Then $\tau(M)\ne M$, $D=\langle z^4\rangle$ is $\tau$-fixed, and
$|M\cap\tau(M)|=4>|D|$. This is exactly the situation of Proposition 4. When $\tau(D)\ne D$, the three kernels
$\tau^i(M)$ meet $N$ in the three distinct subgroups $\tau^i(D)$, and Theorem 2 and Proposition 4 say nothing.
All three types occur in the census (§2.2). The dichotomy "fixed kernel ⇒ Theorem 2 applies" applies only to constructions that **have** a cycling automorphism.

---

## 2. Symmetric families: census, corrected

### 2.1 Draft 1 runs c1–c3 (corrections only)
Harness `census.g`. For $S=U\rtimes_\rho H$ the run takes the classes $\rho$ in `AllHomomorphismClasses(H, Aut U)`,
sets $P=\mathrm{Syl}_2(S)$ and takes $\tau$ to be conjugation by an element $c$ of order 3. **Guards (sampling restrictions, all
stated):** a build is skipped unless $|S:P|=3$ with $P\trianglelefteq S$ and $d(P)\ge3$ (harmless in Case 2, where $P/D$
needs three generators). A base $U$ is skipped unless $3\mid|\operatorname{Aut}U|$ and $|\operatorname{Aut}U|\le10^6$.
The divisibility filter is a genuine restriction: $c$ may act trivially on $U$ and still cycle the lines of $P/N$. Each
$U$ was capped at 15 s of wall time, and the whole run was stopped by `timeout 570`. Wall-time caps do **not** specify a
reproducible subset of actions. $N$ ranges over $\tau$-invariant $X\cap X^c$ ($X$ maximal, $X^c\ne X$, $X^{c^2}\supseteq
X\cap X^c$). It is discarded if it is abelian, if $|N'|<4$ (Theorem 11) or if $|N'|\ge|P'|$ (Theorem B). Then all
$C_4$-kernels $M$ with $MN=P$ are compared with $N$ on the stages 1 $|X'|$, 2 $X^{ab}$, 3 $X'^{ab}$, 4 $\exp X$,
5 $Z(X)^{ab}$, 6 class, 7 $c_1$, 8 $c_2$, 9 class profile.

| run | $H$ | $\lvert U\rvert$ | $\lvert P\rvert$ | $U$ ids with a logged `DONE` | $P$ | $N$ (discarded) | pairs (moved) | separators 1/2/3/≥4 |
|---|---|---|---|---|---|---|---|---|
| c1 | SG(96,70) | 64 | 2048 | 2, 19, 55 (55 capped at 80/208) | 148 | 564 (172) | 3120 (2904) | 3074/28/18/0 |
| c2 | SG(48,31) | 64 | 1024 | 2, 19, 55, 56, 57 (last three capped) | 385 | 1197 (964) | 6784 (6360) | 6496/288/0/0 |
| c3 | SG(24,3) | 128 | 1024 | 5, 36, 40, 41, 164, 169 | 203 | 991 (260) | 2200 (2106) | 1474/726/0/0 |

The totals are for the logged `DONE` rows, including capped prefixes and counted with multiplicity: 12,104 pairs, 11,370
moved, separators 11,044/1,042/18, and none later. Only cumulative histograms were saved for c1–c3, not pair-level
records. The reviewer's `review_row_1.out` independently re-enumerates the row SG(96,70) × SG(64,19) and matches
(264 pairs, separators 218/28/18). Of the 18 stage-3 pairs, 14 have $M'^{ab}=C_2^3$ versus $N'^{ab}=C_2\times C_4$
(with equal exponent 8), and 4 have $C_2^2\times C_4$ versus $C_2\times C_8$.

**Corrections (issues 2, 3).**
* These runs are **extensions and rechecks**, not new families. `r4_yes/r1.out` already covered SG(48,31) on SG(64,19),
  `r4_yes/r5.out` sampled SG(64,56), and `r4_yes/s5.out` covered all six SG(24,3) bases of c3.
* Round 4's 11 close pairs consisted of 4 for SG(96,70) and 7 for SG(96,71). Their third test was centre order. In the stage order used here they all fail at
  stage 3: $M'^{ab}=C_2^3$ versus $N'^{ab}=C_2\times C_4$ (`r4_yes/near3.out`, `review_row_1.out`). Draft 1's claim
  that order 2048 is "further from a witness" is **withdrawn**, because the samples use different tests and are incomplete.
* The best recorded cycling example is `r4_yes/review_cand_1.g`, with evaluator score **77.5**. 74.29 is only the score of
  `r4_yes/cand_near_96_70.g`.

### 2.2 New pair-level runs d1, d2 (reproducible caps)
Harness `census2.g` uses the same guards and stages as above, except that $|\operatorname{Aut}U|\le10^5$. The cap is
**count-based**: for each $U$, the first 20 classes of `AllHomomorphismClasses(H, Aut U)` in GAP's returned order (GAP
4.16.1). Each pair prints one `PAIR` line with flags `moved` ($\tau(M)\ne M$), `tauD` ($\tau(D)=D$), `Dab` and the
first separator, and each fixed pair with abelian $D$ is checked against Theorem 2.

* **d1:** $H=$ SG(96,71) (never reached in c1), $|U|=64$, $|P|=2048$. Completed $U$ ids: 2, 19, 55, 56, 57, 60, 64.
  That gives **2,760 pairs**, separators 2,226/449/21/0/**64**, no key match, Theorem 2 check 96/96. By type:

| type (moved, $\tau D=D$, $D$ abelian) | sep 1 | sep 2 | sep 3 | sep 5 |
|---|---|---|---|---|
| fixed, $D$ nonabelian | 268 | 11 | 3 | 0 |
| fixed, $D$ abelian | 20 | 60 | 0 | 16 |
| moved, $\tau D\ne D$, nonabelian | 816 | 96 | 0 | 0 |
| moved, $\tau D\ne D$, abelian | 228 | 108 | 0 | 0 |
| moved, $\tau D=D$, nonabelian | 804 | 30 | 12 | 0 |
| moved, $\tau D=D$, abelian | 90 | 144 | 6 | 48 |

* **d2:** $H=$ SG(96,70), $|U|=64$, ids $\ge56$ (not reached in c1): completed $U$ ids 56, 57, 60, giving **640 pairs** with separators 472/104/0/0/**64**, no key match, and Theorem 2 check 42/42. No pair has $\tau(D)\ne D$. The 64 stage-5 pairs again come from $U=$ SG(64,56), classes 2 and 5 (48 moved with $\tau D=D$ and abelian $D$, 16 fixed with abelian $D$). The build for class index 2 has $|P|=2048$, $|P'|=16$, $P$ of class 2 and $d(P)=6$ (`nm2.out`).

### 2.3 A stage-5 near-miss, and why it is not progress
In d1, $U=$ SG(64,56) with action classes 2 and 5 (`cnt` 1 and 4), there are 64 pairs that agree on $|X'|$, $X^{ab}$, $X'^{ab}$ and
$\exp X$. They are 48 moved pairs ($\tau(D)=D$, $D$ abelian) and 16 fixed pairs (abelian $D$). The first separator is the centre:
$Z(M)\cong C_2^4\times C_4$ versus $Z(N)\cong C_2^6$. The explicit file is `cand_96_71_64_56.g`. `nm.out` analyses three of these pairs (class index 2; `nm2.out` confirms that the class-index-2 builds for both SG(96,70) and SG(96,71) have $P$ of class 2, while class index 5 was not rechecked): $|P|=2048$, $|P'|=16$, $P$ of class 2, $d(P)=6$, $D\cong C_2^5\times C_4$, $M'\cong N'\cong C_2^2$ with
$M'\ne N'$, $c_1(M)=64\ne128=c_1(N)$, and $\Phi(M)^{ab}=\Phi(N)^{ab}$. However, for class index 2, $P$ has class 2, so $M$ has class $\le2$ with
$M'$ elementary abelian. Those pairs lie in a region **already closed** by the round-4 theorem (`CONTEXT.md`, Round 4). The
evaluator returns score 10 (`cand_96_71_64_56.eval`: "d(P)>5 too many N", outside its scope). These pairs only
illustrate Proposition 4 (moved over abelian $\tau$-stable $D$, separated by $c_1$) and Theorem 2 (the fixed ones).

---

## 3. What is proved, what is missing

**Proved (rigorous, verified on examples):** Lemma 1; Theorem 2, so no witness over abelian $D$ has equal level-$j$
counts on the three $M$-cosets; Corollary 3, so no cycling automorphism fixes the $C_4$-kernel over abelian $D$, which
kills the split $C_4\times A_4$ family over abelian bases for every order; and Proposition 4, which describes the $1+3$ structure of
complementary kernels over a $\tau$-stable $D$, the moved-kernel count equation, and $M_0\not\cong N$.

**Computational (samples, not a census):** c1–c3 give 12,104 pairs, d1 gives 2,760 and d2 gives 640. There is no key match. The
closest pairs (stage 5) lie in a closed region.

**Missing.** A symmetric YES construction over abelian $D$ must use a moved kernel. Either $\tau(D)=D$, and then by
Proposition 4 it is one of three mutually isomorphic $M_f$, which must satisfy $x_k+2x'_k=y_k+2z_k$ for every $k$ (no marking passes these necessary conditions at orders ≤ 64, nor at order 128 for ids ≤ 1939); or $\tau(D)\ne D$, where nothing is proved. Nonabelian $D$ escapes Lemma 1 entirely.
Closing the gap would need either (a) a proof that the moved-kernel equations of Proposition 4 have no solution, or an example that satisfies them,
or (b) a nonabelian-$D$ analogue of Lemma 1 (for example, control of $i_j(e)$ modulo 3). No witness has been
found.
