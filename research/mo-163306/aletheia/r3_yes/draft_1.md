# MO 163306, round 3, YES track (construction): draft 1

**Status: no witness found.** This draft gives the following.

* A complete reduction theory for the **direct-product family** $P=A\times B$ (Lemmas 1–5). When $B$ is indecomposable, every product witness either comes from a smaller witness or lies in a precisely described "mixed" sub-family.
* A **full-order-256 prefilter**, followed by a *capped* order-1024 amalgam sweep over all $Y=\mathrm{SmallGroup}(256,i)$ with $|Y'|=4$ (sub-cases (i)–(iii) of Case 2).
* A search of the product family at $|P|\in\{512,1024\}$.
* Two scored candidate files.

Throughout, the setting is that of `CONTEXT.md`. $P$ is a finite 2-group with $M\cong N\trianglelefteq P$, $P/M\cong C_4$ and $P/N\cong C_2^2$; $G_1,G_2,G_3$ are the three subgroups strictly between $N$ and $P$; and $D=M\cap N$. A *witness* is such a triple with $G_1\cong G_2\cong G_3$. The following earlier results are used and are not re-proved:

* Theorem 4 (a witness has $MN=P$ and $P/D\cong C_4\times C_2^2$, i.e. Case 2);
* Theorem B;
* Lemma 10 (Descent);
* the amalgam Lemma 1 of `r2_yes/draft_2.md`.

The only external theorem used is the **Krull–Remak–Schmidt theorem** for finite groups: two direct decompositions of a finite group into indecomposable factors have the same number of factors, and the factors are pairwise isomorphic after reordering. See D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., GTM 80, Springer 1996, Theorem 3.3.8. A consequence is **cancellation**: if $X\times Z\cong Y\times Z$ with all groups finite, then $X\cong Y$.

---

## 1. The direct-product family

**Setup.** Let $A,B$ be finite 2-groups, $A_0\trianglelefteq A$ with $A/A_0\cong C_4$, and $B_0\trianglelefteq B$ with $B/B_0\cong C_2^2$. Put
$$P=A\times B,\qquad N=A\times B_0,\qquad M=A_0\times B .$$
Then $P/M\cong A/A_0\cong C_4$ and $P/N\cong B/B_0\cong C_2^2$. The three subgroups between $N$ and $P$ are $G_i=A\times B_i$, where $B_1,B_2,B_3$ are the three subgroups strictly between $B_0$ and $B$.

### Lemma 1 (product criterion)
$(P,M,N)$ is a witness if and only if both of the following hold:

* (a) $B_1\cong B_2\cong B_3$;
* (b) $A_0\times B\cong A\times B_0$.

Every product witness is in Case 2, and $P/D\cong C_4\times C_2^2$.

*Proof.* Condition (b) says exactly that $M\cong N$.

By cancellation, $A\times B_i\cong A\times B_j$ holds if and only if $B_i\cong B_j$. So $G_1\cong G_2\cong G_3$ is equivalent to (a).

Finally, $D=A_0\times B_0$, so $P/D\cong A/A_0\times B/B_0\cong C_4\times C_2^2$. $\square$

### Lemma 2 (rank constraint)
In a product witness, $d(B)\le d(B_0)+1$. In particular, the following pairs never occur:

* $(B,B_0)=(C_2^2,1)$;
* $(C_2^3,C_2)$;
* more generally, any $(B,B_0)$ with $d(B)=d(B_0)+2$.

*Proof.* For 2-groups, $\Phi(X\times Y)=\Phi(X)\times\Phi(Y)$, so $d(X\times Y)=d(X)+d(Y)$.

Comparing ranks in (b) gives $d(A_0)+d(B)=d(A)+d(B_0)$.

Since $A/A_0$ is cyclic, $A=\langle A_0,x\rangle$ for a single element $x$, so $d(A)\le d(A_0)+1$. Hence $d(B)=d(B_0)+d(A)-d(A_0)\le d(B_0)+1$. $\square$

### Lemma 3 (square reduction)
Suppose $A\cong B$, and fix an isomorphism $\alpha:A\to B$. Then $(A\times B,\,A_0\times B,\,A\times B_0)$ is a witness if and only if $(B,\alpha(A_0),B_0)$ is a witness.

Consequences:

* A witness of the form $X\times X$ (with the product structure above) is never of minimal order.
* In particular, the "doubled" construction does not produce a new witness. That construction takes $P=X\times X$ with an automorphism $\tau$ of order 3 acting on one factor, chosen to cycle the $G_i$.

*Proof.* By (b) and cancellation of $B\cong A$, we get $A_0\times B\cong B\times B_0$, which holds if and only if $A_0\cong B_0$.

So the triple $(B,\alpha(A_0),B_0)$ satisfies all of the following:

* $B/\alpha(A_0)\cong C_4$;
* $B/B_0\cong C_2^2$;
* $\alpha(A_0)\cong B_0$;
* condition (a).

That is, it is a witness. Conversely, if $(B,K,B_0)$ is a witness, take $A=B$ and $A_0=K$; then (a) and (b) hold. $\square$

**Remark (doubled construction).** A computer check of the doubled construction found nothing. The check took $X$ of order 16 and 32, and of order 64 up to SmallGroup(64,249) (`square_body.g`, `square_32_64.out`). This agrees with Lemma 3, which reduces the construction to $X$ itself being a witness, and order $\le 256$ is excluded.

### Lemma 4 (indecomposable $B$: descent)
Suppose $(A\times B,\,A_0\times B,\,A\times B_0)$ is a product witness and $B$ is directly indecomposable. Then $A\cong B\times A_1$ for some $A_1$, and $A_0\cong A_1\times B_0$.

Transport the surjection $A\to A/A_0\cong C_4$ to a surjection $f:B\times A_1\to C_4$ with kernel $\cong A_0$. Then:

1. If $f|_{A_1}=1$, then $(B,\ker f|_B,B_0)$ is a witness of order $|B|<|P|$.
2. If $f|_{B}=1$, then $(A_1\times B,\,\ker f|_{A_1}\times B,\,A_1\times B_0)$ is a product witness of order $|P|/|B|$.

Hence a **minimal** product witness with $B$ indecomposable has $f$ nontrivial on both $B$ and $A_1$ (the *mixed* case).

*Proof.* Take Remak decompositions of both sides of (b). The indecomposable factor $B$ on the left is isomorphic to an indecomposable factor on the right. That factor cannot lie in $B_0$, because $|B_0|<|B|$. So $A\cong B\times A_1$. Cancelling $B$ in $A_0\times B\cong B\times A_1\times B_0$ gives $A_0\cong A_1\times B_0$.

*Case 1.* Here $\ker f=\ker(f|_B)\times A_1$, and $f|_B$ is onto $C_4$. Write $K=\ker f|_B$. Then $K\times A_1\cong A_0\cong A_1\times B_0$, so cancellation gives $K\cong B_0$. Also $B/K\cong C_4$, $B/B_0\cong C_2^2$, and (a) holds, so $(B,K,B_0)$ is a witness.

*Case 2.* Here $\ker f=B\times K_1$ with $K_1=\ker f|_{A_1}$ and $A_1/K_1\cong C_4$. Then $K_1\times B\cong A_0\cong A_1\times B_0$, so (b) holds for the pair $(A_1,K_1)$. Condition (a) is unchanged, so Lemma 1 applies. $\square$

**Worked obstruction.** Take $B=Q_8$ and $B_0=Z(Q_8)$; here (a) holds, since all $B_i\cong C_4$. By Lemma 4, any witness needs $A=Q_8\times A_1$ and $A_0\cong A_1\times C_2$. Hand checks of the two simplest choices:

* $A_1=C_4$: a mixed kernel of $Q_8\times C_4\to C_4$ is again $\cong Q_8$, but $A_1\times C_2=C_2\times C_4$.
* $A_1=C_8$: the kernel has exponent 4, but $C_8\times C_2$ has exponent 8.

So neither choice gives a witness. The candidate `cand_product_512.g` ($Q_8\times C_8\times Q_8$, $|P|=512$) was scored with the evaluator; see §3.

### Lemma 5 (trivial case)
If $A$ and $B$ are both abelian, there is no product witness.

*Proof.* In that case $P$ is abelian, so $P'=1$. This contradicts Theorem B, which requires $|M'|<|P'|$. $\square$

I also considered a stronger statement: no product witness exists whenever $A$ alone is abelian. I could not prove it. KRS only forces $B$ and $B_0$ to have the same multiset of *nonabelian* indecomposable factors, and that is not obviously contradictory. So the stronger statement is **not** claimed.

---

## 2. Order-1024 amalgams over $|Y'|=4$ (sub-cases (i)–(iii))

The amalgam parametrisation (Lemma 1 of `r2_yes/draft_2.md`) builds $P$ of order $4|Y|$ from a group $Y$ that has two kernels:

* a $C_4$-kernel $D_a$;
* a $C_2^2$-kernel $D_b$, with $D_a\cong D_b$.

I swept $|Y|=256$, so $|P|=1024$, restricted to the still-open region with small derived subgroup.

### 2.1 Prefilter (exhaustive over order 256)
The prefilter is `scan256_body.g`, with outputs `scan_{t0,a,b,b2,c,d,d2}.out`. Together the ranges cover all ids $1\ldots56092$. For each $Y=\mathrm{SmallGroup}(256,i)$ it checks:

* $Y$ is nonabelian;
* $|Y'|=4$;
* $d(Y)\le5$;
* Lemma 2 of round 2: some $C_4$-kernel of $Y$ has the same `IdGroup` (order 64) as some $C_2^2$-kernel.

| range | nonabelian | $\lvert Y'\rvert=4$ | of these $d\ge6$ | pass |
|---|---|---|---|---|
| 1–400 | 397 | 25 | 0 | 13 |
| 401–14000 | 13590 | 608 | 0 | 337 |
| 14001–27241 | 13238 | 422 | 0 | 237 |
| 27242–28000 | 759 | 277 | 0 | 26 |
| 28001–42000 | 14000 | 0 | – | 0 |
| 42001–54630 | 12629 | 276 | 0 | 176 |
| 54631–56092 | 1457 | 433 | 433 | 0 |
| **total** | | **2041** | **433** | **789** |

### 2.2 Amalgam enumeration (capped)
The enumerator is `amalgam3.g`, a copy of `r2_yes/amalgam.g` with these changes:

* a per-$Y$ time guard;
* a histogram of the *first separating invariant*;
* recording of the involution-count triples $c_1=(\#\{g\in G_i:g^2=1\})_i$;
* builds with $d(P)<3$ are skipped (Theorem 12 of round 2).

The runner is `am1024_body.g`. The runs were:

* `am_s0`: all 13 passes from range 1–400, with caps $(\text{MAXTH},\text{MAXPHI},\text{sec}/Y)=(20,20,40)$.
* `am_a1`, `am_a2`: the first 54 passes of range 401–14000, with caps $(20,20,40)$.
* `am_r0`, `am_r1`, `am_r2`: further passes, with caps $(3,3,8)$; each run stops after 450 s.
* `am_q0`–`am_q2` and `am_z0`–`am_z2`: the remaining passes, with smaller caps.

The exact coverage is given in §3.

**Observations.**

* Every built $P$ had $G_1,G_2,G_3$ separated by a cheap invariant (`invEq=0` everywhere). In almost every case the separating invariant was the abelianisation of the $G_i$ (index 1 of the invariant vector).
* The involution triples are almost always of the shape $(x,2x,x)$ up to order, for example $(8,16,8)$, $(16,32,16)$, $(32,64,32)$.
* The exceptions were $Y=1139$, where one build gave $(16,16,16)$ (separated by abelianisation anyway); $Y=1138$, with $(32,48,32)$; $Y=1156$, with $(32,24,24)$ and $(48,24,24)$; and $Y=1248$, with $(8,8,16)$.

These are empirical observations, not theorems. The sweep is **not exhaustive**: most $Y$ with many builds hit the caps.

---

## 3. Computations: final tallies and scored candidates

### 3.1 Order-1024 amalgam sweep (`am_*.out`)
Runs `s0`, `a1`, `a2`, `r0`, `r1`, `r2`:

* **272** of the 789 prefilter passes were processed.
* For 176 of these $Y$, at least one $P$ was built; **4457** builds in total.
* 113 builds were discarded by Theorem B ($|P'|=|Y'|$), Theorem C ($D$ central) or Theorem 12 ($d(P)<3$).
* The remaining **4344** builds were all separated by the invariant vector $\bigl(G/G',\ |G'|,\ |Z(G)|,\ \exp G,\ \text{class statistics}\bigr)$. The first separating invariant was:
  * index 1 (abelianisation): 4262 builds;
  * index 3 ($|Z(G_i)|$): 22 builds;
  * index 5 (conjugacy-class order/size statistics): 60 builds.
* **No build had $G_1,G_2,G_3$ with equal invariant vectors** (`invEq=0` everywhere, no `INVEQ` or `CANDIDATE` line).
* 220 of the $Y$ hit the $\theta/\varphi$ caps, and 121 hit the per-$Y$ time limit.

**Continuation runs** `q0`–`q2` (caps $(2,2,4)$) and `z0`–`z2` (caps $(1,1,3)$) processed a further 227 + 258 $Y$:

* 228 more builds, 173 of them compared;
* separation by abelianisation in 167 builds and by $|Z|$ in 6;
* `invEq=0` throughout.

**Grand total.**

* **757 of the 789** prefilter passes were processed, at least partially.
* **4685** $P$ of order 1024 were built.
* **4517** builds were compared, and all were separated by cheap invariants: abelianisation 4429, $|Z(G_i)|$ 28, class statistics 60.
* **No** build had three $G_i$ with equal invariants.
* 32 passes with ids $>53215$ in range 42001–54630 were not reached.
* Most $Y$ were truncated by the caps, so this is a **sample, not a census** of the order-1024 amalgams over $|Y'|=4$.

### 3.2 Product family (`product.g`, `product.out`)
The search enumerated every pair $(B,B_0)$ satisfying all of the following:

* $|B|\le64$;
* $B/B_0\cong C_2^2$;
* condition (a) of Lemma 1, checked by `IdGroup`;
* the rank bound of Lemma 2.

There are 125 such pairs, and none has $|B|=4$. For each pair, it then took every $A=\mathrm{SmallGroup}(n_A,i)$ with $n_A\le128$ and $|A||B|\in\{512,1024\}$, and every $C_4$-kernel $A_0$ of $A$. For each, it tested condition (b) by $\mathrm{IdGroup}(A_0\times B)=\mathrm{IdGroup}(A\times B_0)$; both groups have order $|P|/4\le256$.

Result: **13562 tests, 0 hits**, completed in 462 s without hitting the time guard.

By Lemma 1, there is **no product witness of order 512 or 1024 with $|B|\le64$ and $|A|\le128$.** The pairs with $|A|=4$ (so $|B|\ge128$) are not covered.

### 3.3 Scored candidates (`evolve/evaluate.ps1`)

| file | $\lvert P\rvert$ | score | evaluator summary |
|---|---|---|---|
| `cand_amalgam_1024_1139.g` (first amalgam over SmallGroup(256,1139)) | 1024 | **87.14** | Case 2, $d(P)=4$, $M\cong N$ matched, G-invariant match $0.714$ |
| `cand_product_512.g` ($Q_8\times C_8\times Q_8$) | 512 | 19 | only Case-2 pairs with $\lvert N'\rvert=2$ (excluded by Theorem 11) |

Neither candidate is a witness (score 100 would be required).

---

## 4. What is proved, what is missing

**Proved in this draft.**

* Lemmas 1 and 4: when $B$ is directly indecomposable, a *minimal* product witness must be *mixed*. That is, $A\cong B\times A_1$, $A_0\cong A_1\times B_0$, and the $C_4$-quotient of $A$ is nontrivial on both factors. Decomposable $B$ is not reduced.
* Lemma 2 gives a necessary rank condition.
* Lemma 3 shows that doubled constructions $X\times X$ never yield a minimal witness.

**Not proved / open.**

* Whether a *mixed* product witness exists.
  * A mixed witness would require $A_0=\ker f\cong A_1\times B_0$, where $f:B\times A_1\to C_4$ is nontrivial on both factors.
  * Closing this case would need a description of the kernels of such "diagonal" maps. Writing $\ker f$ as a subdirect product, it is a fibre product of $\ker(f|_B)$-cosets and $\ker(f|_{A_1})$-cosets over $C_4$, or over $C_2$ when the images have order 2.
* The order-1024 amalgam sweep is capped and only covers $|Y'|=4$ with $d(Y)\le5$. The 433 groups with $|Y'|=4$ and $d(Y)\ge6$ were not enumerated.
* Sub-case (iv), $|M'|\ge8$, was not attacked by construction in this round.

**What would close the gap.**

* *YES:* a mixed product witness, or an amalgam over $|Y|=256$ that passes the invariant filter, followed by a successful `IsomorphismGroups` check.
* *NO track:* an extension of Lemma 4 to decomposable $B$, together with a proof that the mixed case is impossible, would exclude every witness of product type. Product type means $P=A\times B$ with $M=A_0\times B$ and $N=A\times B_0$.
