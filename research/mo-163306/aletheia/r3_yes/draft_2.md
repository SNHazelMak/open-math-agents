# MO 163306, round 3, YES track (construction): draft 2

**Status: no witness found.** This draft revises draft 1 in line with `review_1.md`; each numbered review issue is addressed below (§5 lists where). New in this draft:

* **Lemma 5′** (either abelian factor, or $B'=B_0'$, excludes a product witness) and **Proposition 5″** (no product witness of order $\le1024$).
* **Lemma 6** (derived subgroup of a mixed kernel, exact fibre-product form) and **Lemma 7** (central-shear reduction of the mixed case).
* **Theorem 8 (computer-assisted).** No product witness exists with $B$ directly indecomposable, $|B|\le64$ and $|A|\le1024$. Such $P$ can have order up to $65536$.
* Completion of the order-1024 amalgam prefilter coverage. All 789 passes are now processed at least partially, but the sweep is still a capped sample.

Throughout, the setting is that of `CONTEXT.md`:

* $P$ is a finite 2-group with $M\cong N\trianglelefteq P$, $P/M\cong C_4$ and $P/N\cong C_2^2$.
* $G_1,G_2,G_3$ are the three subgroups strictly between $N$ and $P$, and $D=M\cap N$.
* A *witness* is such a triple with $G_1\cong G_2\cong G_3$.

The following earlier results are used and are not re-proved:

* Theorem 4: a witness has $MN=P$ and $P/D\cong C_4\times C_2^2$, i.e. it is in Case 2. Hence $d(P)\ge3$.
* Theorem B: $|M'|=|N'|<|P'|$.
* Lemma 10 (Descent).
* The amalgam Lemma 1 of `r2_yes/draft_2.md`.
* The exhaustive non-existence of witnesses of order $\le256$.
* The quaternion-factor exclusion in `r1_yes/review_2.md` ("Additional construction: a quaternion direct factor"). It states: for every finite 2-group $X$ and every surjection $f:Q_8\times X\to C_4$, $\ker f\not\cong Z(Q_8)\times X$.

The only external theorem used is the **Krull–Remak–Schmidt theorem** for finite groups: two direct decompositions of a finite group into indecomposable factors have the same number of factors, and the factors are pairwise isomorphic after reordering. See D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., GTM 80, Springer 1996, 3.3.8. Its consequence used here is **cancellation**: if $X\times Z\cong Y\times Z$ with all groups finite, then $X\cong Y$.

---

## 1. The direct-product family

**Setup.** Let $A,B$ be finite 2-groups, $A_0\trianglelefteq A$ with $A/A_0\cong C_4$, and $B_0\trianglelefteq B$ with $B/B_0\cong C_2^2$. Put
$$P=A\times B,\qquad N=A\times B_0,\qquad M=A_0\times B .$$
Such a triple is called a *product configuration*, and a *product witness* if it is a witness. The three intermediate subgroups are $G_i=A\times B_i$, where $B_1,B_2,B_3$ are the subgroups strictly between $B_0$ and $B$. Each of them contains $A$, so they correspond under projection to the subgroups between $B_0$ and $B$.

### Lemma 1 (product criterion)
$(P,M,N)$ is a witness if and only if (a) $B_1\cong B_2\cong B_3$ and (b) $A_0\times B\cong A\times B_0$. Every product witness has $D=A_0\times B_0$ and $P/D\cong C_4\times C_2^2$.

*Proof.* (b) is $M\cong N$. By cancellation, $A\times B_i\cong A\times B_j$ if and only if $B_i\cong B_j$. The last claim is immediate. $\square$

### Lemma 2 (rank)
In a product witness, $d(B)\le d(B_0)+1$.

*Proof.* For a finite 2-group, $\Phi(X)=X^2X'$, and this commutes with direct products. So $d(X\times Y)=d(X)+d(Y)$, and (b) gives $d(A_0)+d(B)=d(A)+d(B_0)$. A lift of a generator of $A/A_0$ together with generators of $A_0$ generates $A$, so $d(A)\le d(A_0)+1$. $\square$

In particular $(B,B_0)=(C_2^2,1)$ and $(C_2^3,C_2)$ never occur.

### Lemma 3 (square reduction)
Suppose $A\cong B$ via $\alpha$. Then $(A\times B,A_0\times B,A\times B_0)$ is a witness if and only if $(B,\alpha(A_0),B_0)$ is a witness.

*Proof.* With $A\cong B$, cancellation of $B$ makes (b) equivalent to $A_0\cong B_0$. Normality and the cyclic quotient transport along $\alpha$, and (a) is unchanged. The converse takes $A=B$ and $A_0=K$. $\square$

So a "doubled" construction $X\times X$ is a witness only if $X$ already is one. In particular, the construction in which an automorphism of order 3 of one factor cycles the $G_i$ gives nothing new. The computer check in `square_body.g` / `square_32_64.out` agrees: $X$ of order 16 and 32, and of order 64 up to SmallGroup(64,249), gave no hit.

### Lemma 4 (indecomposable $B$: descent)
Let $(A\times B,A_0\times B,A\times B_0)$ be a product witness with $B$ directly indecomposable. Then $A\cong B\times A_1$ for some $A_1$, and $A_0\cong A_1\times B_0$.

Transport $A\to A/A_0\cong C_4$ to a surjection $f=(g,h):B\times A_1\to C_4$, with $\ker f\cong A_0$; here $g=f|_B$ and $h=f|_{A_1}$. Then:

1. If $h=0$, then $(B,\ker g,B_0)$ is a witness of order $|B|<|P|$. It need not be a product configuration.
2. If $g=0$, then $(A_1\times B,\ker h\times B,A_1\times B_0)$ is a product witness of order $|P|/|B|$.

*Proof.* Apply Krull–Remak–Schmidt to (b). The indecomposable factor $B$ on the left matches an indecomposable factor on the right. That factor cannot be a factor of $B_0$, since $|B_0|<|B|$. So $A\cong B\times A_1$, and cancelling $B$ gives $A_0\cong A_1\times B_0$.

In branch 1, $\ker f=\ker g\times A_1$, so cancellation gives $\ker g\cong B_0$. In branch 2, $\ker f=B\times\ker h$, so (b) holds for $(A_1\times B,\ker h)$, and (a) is unchanged. $\square$

**Scope (review issue 1).** Lemma 4 shows that a witness of minimal order among **all** witnesses, if it is a product witness with $B$ indecomposable, must be *mixed* ($g\ne0\ne h$). It does **not** give this for minimality within the product family alone, because branch 1 leaves the product form. Decomposable $B$ is not reduced.

### Lemma 5′ (abelian factors; strengthens draft 1's Lemma 5)
A product configuration with $M\cong N$ is not a witness if either of the following holds:

* (i) $A$ is abelian;
* (ii) $B'=B_0'$, in particular if $B$ is abelian.

*Proof.* We have $P'=A'\times B'$, $M'=A_0'\times B'$ and $N'=A'\times B_0'$.

* (i) If $A$ is abelian, then $M'=1\times B'=P'$.
* (ii) If $B'=B_0'$, then $N'=P'$, so $|M'|=|N'|=|P'|$.

Either way Theorem B is contradicted. $\square$

### Proposition 5″ (no product witness of order $\le1024$)
There is no product witness with $|P|\le1024$.

*Proof.* Order $\le256$ is excluded exhaustively, so take $|P|\in\{512,1024\}$. By Lemma 5′, both $A$ and $B$ are nonabelian.

* **Bound on $|B|$ from below.** $|B|\ge4$ because $B/B_0\cong C_2^2$, and $|B|=4$ forces $B=C_2^2$, which is abelian.
* **Bound on $|A|$ from below.** $A$ has a $C_4$ quotient and is nonabelian. The nonabelian groups of order 8 are $D_8$ and $Q_8$, and both have elementary abelian abelianisation. So $|A|\ge16$.
* **Resulting ranges.** Hence $8\le|B|\le64$ and $16\le|A|\le128$.

`product.g` enumerated exactly this range: all $B$ of order $4,\dots,64$ satisfying (a) and Lemma 2, and all $A$ of order $8,\dots,128$. It tested (b) by `IdGroup` for every $C_4$-kernel $A_0$. Result: 13,562 tests and no hit (`product.out`). $\square$

### Lemma 6 (mixed kernels)
Let $g:B\to C_4$ and $h:A_1\to C_4$ be homomorphisms with $f=(g,h)$ onto. Write $C_4$ additively and put:

* $I=g(B)\cap h(A_1)$;
* $U=g^{-1}(I)$ and $V=h^{-1}(I)$;
* $H=\ker f$.

Then the following hold.

1. $H=\{(u,v)\in U\times V: g(u)=-h(v)\}$. This is the fibre product of $U$ and $V$ over $I$ (via $g$ and $-h$), and its projections are exactly $U$ and $V$.
2. $H'=U'\times V'$.
3. If $g$ and $h$ are both onto, then $H'=(B\times A_1)'$. Consequently, in Lemma 4 a mixed product witness has restriction images of orders $\{|g(B)|,|h(A_1)|\}=\{2,4\}$.
4. If $|g(B)|=2$ and $h$ is onto, then $U=B$, $V=h^{-1}(2C_4)$, and $|B'|\,|V'|=|A_1'|\,|B_0'|$.
5. If $g$ is onto and $|h(A_1)|=2$, then $U=g^{-1}(2C_4)$, $V=A_1$, and $|U'|=|B_0'|$.

*Proof.*

*Item 1.* If $g(b)+h(a)=0$, then $g(b)=-h(a)\in I$, so $(b,a)\in U\times V$. For the projections, if $u\in U$ then $g(u)\in I\subseteq h(A_1)$, so some $v$ satisfies $h(v)=-g(u)$, and then $(u,v)\in H$. The projection to $V$ is surjective by symmetry.

*Item 2.* The inclusion $H'\le U'\times V'$ holds coordinatewise.

For the reverse inclusion, pick $v_0\in V$ with $h(v_0)$ generating the cyclic group $I$; if $I=0$, take $v_0=1$. Each $u\in U$ has a lift $(u,v_0^{k})\in H$. For $u_1,u_2\in U$, the lifts $(u_1,v_0^{k_1})$ and $(u_2,v_0^{k_2})$ have commutator $([u_1,u_2],1)$, since powers of $v_0$ commute. So $U'\times1\le H'$. Symmetrically $1\times V'\le H'$.

*Item 3.* If both $g$ and $h$ are onto, then $I=C_4$, $U=B$ and $V=A_1$, so $H'=(B\times A_1)'$ by item 2. Transported to $A$, this gives $A_0'=A'$, hence $M'=A_0'\times B'=P'$, contradicting Theorem B. Onto $f$ forces at least one of $g,h$ to be onto, and mixed means neither is $0$. So the image orders are $\{2,4\}$.

*Item 4.* We have $I=2C_4$, so $U=B$ and $V=h^{-1}(2C_4)$. The equation follows from $|H'|=|A_0'|=|A_1'||B_0'|$, using $A_0\cong A_1\times B_0$ from Lemma 4.

*Item 5.* Symmetrically, $V=A_1$ and $U=g^{-1}(2C_4)$, and cancelling $|A_1'|$ gives $|U'|=|B_0'|$. $\square$

This corrects review issue 7. The fibre product is taken over the **intersection of the images**, of the preimages $U,V$, and not of the full factors.

### Lemma 7 (central shear)
Let $f=(g,h):B\times A_1\to C_4$.

1. If there is a homomorphism $\psi:B\to Z(A_1)$ with $h\circ\psi=-g$, then $\ker f\cong B\times\ker h$.
2. If there is a homomorphism $\chi:A_1\to Z(B)$ with $g\circ\chi=-h$, then $\ker f\cong\ker g\times A_1$.

*Proof.* For part 1, define $\sigma(b,a)=(b,\psi(b)a)$.

* $\sigma$ is a homomorphism because $\psi(b')$ is central: $\sigma(b,a)\sigma(b',a')=(bb',\psi(b)a\psi(b')a')=(bb',\psi(bb')aa')$.
* $\sigma$ is bijective, with inverse $(b,a)\mapsto(b,\psi(b)^{-1}a)$.
* $f(\sigma(b,a))=g(b)+h\psi(b)+h(a)=h(a)$.

Hence $\sigma^{-1}(\ker f)=B\times\ker h$. Part 2 is symmetric. $\square$

**Corollary 7.1.** In Lemma 4, suppose the witness is minimal among all witnesses. Then:

* (2,4): if $|g(B)|=2$ and $h$ is onto, then $\Omega_1(Z(A_1))\le\ker h$;
* (4,2): if $g$ is onto and $|h(A_1)|=2$, then $\Omega_1(Z(B))\le\ker g$.

*Proof.* Consider case (2,4), and write $g=2\varepsilon$ with $\varepsilon:B\to\{0,1\}$ a homomorphism. Suppose some central involution $z\in A_1$ satisfies $h(z)\neq0$. Since $z^2=1$, $h(z)=2$. Put $\psi(b)=z^{\varepsilon(b)}$; this is a homomorphism because $z^2=1$. Then $h\psi(b)=2\varepsilon(b)=g(b)=-g(b)$. So Lemma 7 gives $A_0\cong\ker f\cong B\times\ker h$, and Lemma 4 branch 2 yields a smaller product witness. This contradicts minimality.

Case (4,2) is symmetric: Lemma 7 gives $\ker f\cong\ker g\times A_1$, and cancellation yields the smaller witness $(B,\ker g,B_0)$. $\square$

### Theorem 8 (computer-assisted)
Let $B$ be directly indecomposable with $|B|\le64$. Then there is no product witness $(A\times B,A_0\times B,A\times B_0)$ with $|A|\le1024$. These $P$ have order $|A||B|$, up to 65,536.

*Proof.* Suppose such a witness exists. By Lemma 4, $A\cong B\times A_1$ with $|A_1|=|A|/|B|$, and there is an onto $f=(g,h):B\times A_1\to C_4$ with $\ker f\cong A_1\times B_0$. Conversely, any such data give a product witness provided (a) holds. By Lemmas 2 and 5′, the pair $(B,B_0)$ satisfies all of the following:

* $B$ is nonabelian;
* $B'\ne B_0'$;
* $d(B)\le d(B_0)+1$;
* condition (a).

We now split by the order of $B$.

* **$|B|\le4$.** $B$ is abelian, so this is impossible.
* **$|B|=8$.** The only pair satisfying (a) and Lemma 2 is $(Q_8,Z(Q_8))$ (`product.out`). It is excluded for every $A$ by the quaternion-factor exclusion cited above, applied with $X=A$: then $P=Q_8\times A$ and $N=Z(Q_8)\times A$, and $M=A_0\times Q_8$ is the kernel of the surjection $P\to A/A_0\cong C_4$, so $M\not\cong N$.
* **$16\le|B|\le64$.** There are exactly 113 such pairs: 2 of order 16, 20 of order 32 and 91 of order 64. They are listed on the `PAIRS` lines of `mxB_c2.out`.

Consider the three possibilities for $f$.

* **Unmixed, branch 1.** This gives a witness of order $\le64$, which is impossible.
* **Unmixed, branch 2.** This gives a product witness of order $|A_1||B|=|A|\le1024$, contradicting Proposition 5″.
* **Mixed.** `mixed_body.g` (runs `mxB_16`, `mxB_32`, `mxB_64a`, `mxB_64b`, `mxB_c2`) enumerated every one of the 113 pairs. For each pair it took every $A_1=\mathrm{SmallGroup}(n,i)$ with $2\le n$ and $n|B|\le1024$, and every mixed onto $f=(g,h)$ up to the overall sign $f\sim-f$, which does not change $\ker f$. Here $g$ runs over one epimorphism per $C_4$-kernel of $B$ (`GQuotients`) together with all order-2 maps, and $h$ over all homomorphisms $A_1\to C_4$ of order 4 (both signs) or order 2. It then:
  * skipped both-onto $f$ (Lemma 6.3);
  * skipped $f$ violating the derived-order condition of Lemma 6.4/6.5;
  * otherwise computed $H=\ker f$, of order $\le256$, and compared it with $A_1\times B_0$ by the invariant vector $\bigl(H^{ab},|H'|,|Z(H)|,\exp H,$ class order/size multiset$\bigr)$, followed by `IdGroup` on a match.

All runs finished without the time guard:

| run | pairs | mixed $f$ | both onto | derived filter | kernels compared | invariant matches |
|---|---|---|---|---|---|---|
| `mxB_16` | 2 | 24264 | 3092 | 7740 | 13432 | 0 |
| `mxB_32` | 20 | 55558 | 3360 | 34300 | 17898 | 0 |
| `mxB_64a`, `mxB_64b` | 91 | 70894 | 6164 | 48254 | 16476 | 0 |
| `mxB_c2` ($A_1=C_2$) | 113 | 150 | 0 | 48 | 102 | 0 |
| **total** | | **150866** | **12616** | **90342** | **47908** | **0** |

No kernel even matched the cheap invariants, so no `IdGroup` call was needed. $\square$

As an independent check, every one of the 47,908 computed kernels satisfied $|H'|=|U'||V'|$ (Lemma 6.2): the script prints `ERROR Lemma6` otherwise, and no such line occurs. The earlier unpruned runs `mx_16`, `mx_32` and `mx_64` (stopped by `timeout`) compared both-onto kernels too, and recorded no invariant match.

**Scope.** Theorem 8 covers indecomposable $B$. For decomposable $B$, the search covers only the subfamily $A=B\times A_1$, whose converse direction is valid for any $B$. A product witness with indecomposable $B$ of order $\le64$ would need $|A|\ge2048$ and $|P|\ge2^{15}$.

---

## 2. Order-1024 amalgams over $|Y'|=4$ (sub-cases (i)–(iii))

### 2.1 Prefilter (exhaustive over order 256; lossless)
`scan256_body.g`, with outputs `scan_{t0,a,b,b2,c,d,d2}.out`, ran over all ids $1\ldots56092$. It selected $Y=\mathrm{SmallGroup}(256,i)$ that satisfy:

* $Y$ is nonabelian;
* $|Y'|=4$;
* $d(Y)\le5$;
* some $C_4$-kernel of $Y$ has the same `IdGroup` (order 64) as some $C_2^2$-kernel (Lemma 2 of round 2).

**The rank filter loses nothing (review issue 4).** If $|Y|=256$, $|Y'|=4$ and $d(Y)\ge6$, then $|\Phi(Y)|\le4$. Since $Y'\le\Phi(Y)$, this forces $\Phi(Y)=Y'$. Then $Y/Y'$ is elementary abelian, so $Y$ has no $C_4$-kernel and cannot be an amalgam base. All 433 such groups have rank exactly 6 (`verify_review_1.g`). Therefore the 789 passes are **all** the bases in the slice $|Y'|=4$.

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
`amalgam3.g` is `r2_yes/amalgam.g` with the following changes:

* a cooperative per-$Y$ time guard;
* a histogram of the first separating invariant;
* recording of involution triples;
* builds with $d(P)<3$ are skipped (Theorem 4, Case 2).

**Correction (review issue 6).** Draft 1 attributed the $d(P)<3$ skip to Theorem 12. It comes from Theorem 4 / Case 2.

The runner is `am1024_body.g`. Caps are $(\text{MAXTH},\text{MAXPHI},\text{sec}/Y)$:

* `am_s0`: $(20,20,60)$;
* `am_a1`, `am_a2`: $(20,20,40)$;
* `am_r*`: $(3,3,8)$;
* `am_q*`: $(2,2,4)$;
* `am_z*` and the new `am_w0`: $(1,1,3)$.

The per-$Y$ seconds are a cooperative guard, not a hard bound. For example, `am_q1.out` records 74 s at ID 27007.

**New run `am_w0`.** This processed the 32 previously unreached passes (IDs 53218–53283). It built 5 groups $P$; all were compared, and all were separated by abelianisation.

### 2.3 Tallies (all runs)
* **789 of 789** passes processed, at least partially.
* **4690** builds.
* **168** builds rejected by Theorem B. For these, $|P'|=|Y'|$, so the abelianisations of the $G_i$ already differ. No other pre-comparison filter fired.
* **4522** builds compared. The first separating invariant was:
  * abelianisation: **4434**;
  * $|Z(G_i)|$: **28**;
  * class statistics: **60**.
* **No** build had equal invariant vectors.
* `capped=true` was flagged for 220 $Y$ in the runs `s0`–`r2`. This **includes** the 121 time-guard flags, so it is not a count of the $\theta/\varphi$ cap alone. In `q*`, `z*` and `w0`, nearly all $Y$ are capped.

This is a **sample**: one or a few gluings and actions per base. It is not a census of order-1024 amalgams over $|Y'|=4$.

**Involution triples (corrected, review issue 5).** The logs store, for each base, the *set* of triples $c_1(G_i)$, without multiplicities. Most triples have the shape $\{x,x,2x\}$ up to order, for example $(32,64,32)$ and $(48,24,24)$. The complete list of other triples logged in all `am_*.out` is as follows.

* **Equal triples:** 1139 $(16,16,16)$, 3783 $(16,16,16)$, 3820 $(16,16,16)$, 5832 $(16,16,16)$, 6538 $(8,8,8)$, 10333 $(32,32,32)$, 13350 $(16,16,16)$. All of these were separated by abelianisation or by another invariant.
* **Other shapes:**
  * 1138 $(32,48,32)$;
  * 1156 $(32,24,24)$;
  * 1157 $(32,8,8)$;
  * 6757, 10331 and 13340, each $(64,96,64)$;
  * 13370, with $(32,48,32)$ and $(48,32,32)$;
  * 13373 $(48,48,32)$;
  * 13474, 15634, 15736 and 15783, each $(24,32,24)$;
  * 13505 $(8,32,8)$;
  * 14089, with $(24,24,32)$ and $(24,32,24)$;
  * 26324 $(32,48,32)$.

The triples at 1248 $(8,8,16)$ and 1156 $(48,24,24)$ in draft 1 are of the shape $\{x,x,2x\}$ and are not exceptions.

---

## 3. Scored candidates (`evolve/evaluate.ps1`) and exact obstructions

Review issue 8 applies here. The evaluator scores the best configuration it searches, and it short-circuits above rank five. A score below 100 is therefore not by itself a proof of non-witness. The exact obstructions are as follows.

| file | $\lvert P\rvert$ | score | exact obstruction |
|---|---|---|---|
| `cand_amalgam_1024_1139.g` | 1024 | 87.14 | Kernels $M\cong N\cong$ SG(256,1139), $(\lvert M'\rvert,\lvert N'\rvert,\lvert P'\rvert)=(4,4,8)$, class 3, $d(P)=4$. The overgroup abelianisations are $[2,4,8]$, $[2,2,2,8]$, $[2,8,8]$, which are pairwise distinct. Involution counts are $(16,16,16)$, but fourth-root counts are $(128,256,128)$ and $\lvert G_i'\rvert=(8,8,4)$. |
| `cand_product_512.g` ($Q_8\times C_8\times Q_8$) | 512 | 19 | A product configuration with $B=Q_8$, which is excluded for every $A$ by the quaternion-factor exclusion (§1, Theorem 8 proof). The evaluator found only Case-2 pairs with $\lvert N'\rvert=2$. |

No new candidate was written this round: no configuration reached even an invariant match.

---

## 4. What is proved, what is missing

**Proved.**

* Lemmas 1–4 and 5′.
* Proposition 5″: no product witness of order $\le1024$.
* Lemma 6: the exact fibre product, $H'=U'\times V'$, mixed image orders $\{2,4\}$, and the derived-order equations.
* Lemma 7 and Corollary 7.1: central shear, and $\Omega_1(Z(\cdot))$ in the kernel for a minimal mixed witness.
* Theorem 8 (computer-assisted): no product witness with indecomposable $B$, $|B|\le64$ and $|A|\le1024$.
* The order-256 prefilter is lossless for $|Y'|=4$.

**Not proved / open.**

* A mixed product witness with $|B|\ge128$, or with $|A|\ge2048$.
* Product witnesses with decomposable $B$ outside the form $A=B\times A_1$.
* The order-1024 amalgam sweep is a capped sample. Bases with $|Y'|\ge8$ (sub-case (iv) and part of (iii)) and order 2048 were not swept. The reviewer's three order-512 bases for order 2048 pass the kernel prefilter but produced no build in a capped sample.
* No sub-case (i)–(iv) of Case 2 is closed in general by this draft.

**What would close the gap.**

* *YES:* an amalgam build or a mixed product configuration passing the invariant filter, then `IsomorphismGroups` on the three $G_i$, then an evaluator score of 100.
* *NO, product family:* two steps would be needed. First, an extension of Lemma 4 to decomposable $B$; this needs a KRS argument for the indecomposable factors of $B$ that do not appear in $B_0$. Second, a structural proof that the surviving mixed shapes (2,4) and (4,2) are impossible, given $\Omega_1(Z)$ in the kernel (Corollary 7.1) and the derived equations of Lemma 6.

---

## 5. Response to review_1 issues

1. The minimality qualification is stated after Lemma 4. Draft 1's line 5 claim ("complete reduction" for decomposable $B$) is withdrawn.
2. Lemma 5′ adopts the strengthening; Proposition 5″ records the resulting exclusion of all product witnesses of order $\le1024$.
3. The quaternion family is cited from `r1_yes/review_2.md` for every $A$. Draft 1's hand checks are superseded.
4. The rank filter is justified in §2.1, so the prefilter is lossless.
5. The exception list is corrected and completed in §2.3, with the set-not-multiset caveat. Theorem B is noted as implying the separation of the 168 discarded builds.
6. Metadata is corrected in §2.2–2.3: `s0` caps, the source of the $d(P)\ge3$ filter, capped ⊇ timeout, and the cooperative guard. The 32 unreached passes are now processed (`am_w0`).
7. The fibre product is corrected in Lemma 6, and extended by Lemma 7.
8. The score interpretation is corrected, with exact obstructions given in §3.
