# MO 163306, round 4, YES track (construction): draft 2

**Status: no witness found.** This draft studies configurations with an automorphism $\tau$ of $P$ that stabilises $N$
and cycles $G_1,G_2,G_3$. For these, $G_1\cong G_2\cong G_3$ is automatic (Lemma 1), and the only remaining condition
is $M\cong N$. Theorem 6 of `r2_yes/draft_2.md` covers only a $\tau$ that also stabilises $M$. The case where $\tau$ moves
$M$ was new in draft 1.

New or corrected in this draft:

* the false separator claim of draft 1 is replaced by exact, stage-by-stage counts (§4);
* Conjecture 8 is **retracted**, with a verified counterexample (Proposition 9);
* the regular wreath family is **proved impossible** (Theorem 5, the reviewer's argument, re-derived in full);
* Lemma 3 is strengthened to $\tau|_D\ne\mathrm{id}$, and Lemma 7 has its hypothesis fixed;
* a second, instrumented search (2,154 more groups $P$ of order 1024, including the new $H$ of order 24) gives 787 pairs
  agreeing on $|M'|$ and $M^{ab}$, all separated by an isomorphism invariant. The closest misses have $|M'|=8$ and
  class 3 (§4.3).

Notation and standing results are as in `CONTEXT.md`. A *witness* is $(P,M,N)$ with $M\cong N$, $P/M\cong C_4$,
$P/N\cong C_2^2$ and $G_1\cong G_2\cong G_3$. $D=M\cap N$. Conjugation is $x^g=g^{-1}xg$. I use the following without
re-proof:

* Theorem 4 (every witness is Case 2, so $MN=P$);
* Theorem B ($|M'|=|N'|<|P'|$);
* Theorem 11 ($|M'|\ge4$);
* the Round 3 restrictions ($|P'|\ge16$; Theorem F);
* Theorem 6 and Lemma 6.0 of `r2_yes/draft_2.md`;
* Proposition E of `r3_no/draft_2.md`;
* the quaternion central-factor exclusion of `r1_yes/review_2.md`;
* restriction (B) of Round 1 ($N$ nonabelian).

## 0. Response to review 1

| # | Issue | Action |
|---|---|---|
| 1 | The "separated by $\lvert M'\rvert$ or $M^{ab}$" claim is false. The counter `key` counts only full-`CheapKey` agreement. $MN\ne P$ is skipped. | **Retracted.** Wave 1 (r1–r6) is now described as separated by the full cheap key only (§4.1). Wave 2 (s1–s5) uses a new harness, `sym_body2.g`, which counts every stage and logs every pair that agrees on $\lvert M'\rvert$ and $M^{ab}$ (§4.2). Skipping $MN\ne P$ is justified by Theorem 4, which is now stated. "Derived length" is corrected to "derived order". |
| 2 | Conjecture 8 is false. | **Retracted.** Proposition 9 gives the counterexample, re-verified by my own script `v_conj8.g`. |
| 3 | Lifting gap: a cycling automorphism yields one of 3-power order, not of order 3. | **Fixed.** All statements are now for $\tau$ of 3-power order (Remark 2a). The claim "Conjecture 8 + Theorem 6 ⇒ no cycling automorphism" is withdrawn: Theorem 6 gives only necessary conditions. `IdGroup` scope is now stated as $\lvert M\rvert=\lvert N\rvert=256$. |
| 4 | Lemma 7's hypothesis is too weak, and "non-zero on $U$ ⇒ moves" is false. | **Fixed.** The $C_4\times A_4$ decomposition is now a hypothesis. The sentence now reads "every non-$\tau$-invariant $F$ moves its kernel". |
| 5 | Counts: 70 (not 72) groups of order 192; rows were complete/partial/zero; totals are with multiplicity. | **Fixed** in §4.1. |
| 6 | Orbit isomorphism needs $M\cong N$. The general remark after Lemma 4 is unproved. Lemma 3 wording. The wreath bound concerns hypothetical witnesses. | **Fixed.** The remark is deleted, Lemma 3 is restated and strengthened, and the wreath bound is superseded by Theorem 5. |

---

## 1. Cycling automorphisms

### Lemma 1 (cycling criterion)
Let $P$ be a finite 2-group, $N\trianglelefteq P$ with $P/N\cong C_2^2$, and $\tau\in\operatorname{Aut}P$ with
$\tau(N)=N$, such that the induced map $\bar\tau$ on $P/N$ has order 3. Then $\tau$ permutes $G_1,G_2,G_3$ cyclically,
so $G_1\cong G_2\cong G_3$.

*Proof.* The $G_i$ are the preimages of the three lines of $P/N\cong\mathbb F_2^2$. The group $\mathrm{GL}_2(2)\cong S_3$
acts faithfully on the three lines, so an element of order 3 acts as a 3-cycle. Then $\tau|_{G_i}$ gives the
isomorphisms. $\square$

### Lemma 2 ($\tau$ fixes $M$ iff it fixes $F$)
Let $\tau$ be as in Lemma 1, of 3-power order, and let $M=\ker F$ for an epimorphism $F:P\to C_4$. Then $\tau(M)=M$
if and only if $F\circ\tau=F$.

*Proof.* If $\tau(M)=M$, then $\tau$ induces an automorphism of 3-power order of $P/M\cong C_4$. Since
$|\operatorname{Aut}C_4|=2$, it is trivial, so $F\circ\tau=F$. The converse is immediate. $\square$

**Remark 2a (lifting).** Let $\alpha\in\operatorname{Aut}P$ stabilise $N$ and cycle the $G_i$. Write $|\alpha|=3^su$
with $3\nmid u$. Then $\tau=\alpha^u$ has 3-power order and still cycles the $G_i$, since a 3-cycle raised to a power
prime to 3 is a 3-cycle. Its order may be $3^s$ with $s\ge2$, and a power of $\tau$ of order 3 may act trivially on
$P/N$. Every statement below is therefore made for $\tau$ of **3-power order**; Theorem 6 is also stated in that
generality. The constructions of §3 produce $\tau$ of order dividing 3.

### Lemma 3 (non-triviality on $N$ and on $D$)
Let $(P,M,N)$ be a witness and let $\tau$ be as in Lemma 1, of 3-power order. Do not assume $\tau(M)=M$. Then
$\tau|_N\ne\mathrm{id}$ and $\tau|_D\ne\mathrm{id}$.

*Proof.* **$\tau|_N\ne\mathrm{id}$.** The first paragraph of the proof of Theorem 6(b) applies. It uses only:

* $\tau(N)=N$;
* $\bar\tau$ has no non-zero fixed vector on $P/N$;
* $\tau$ has 3-power order;
* Theorem B;
* the quaternion central-factor exclusion.

That exclusion uses $M\cong N$ but not $\tau(M)=M$.

**$\tau|_D\ne\mathrm{id}$.** Suppose $\tau$ fixes $D$ pointwise. Then $\tau(D)=D$, and $\tau$ induces an automorphism
of 3-power order of $N/D\cong C_4$ (Case 2), which is trivial. So all four cosets of $D$ in $N$ are $\tau$-stable. By
Lemma 6.0 (applied to $X=N$, $E=D$), the fixed points in each coset form a coset of $C_D(\tau)=D$. Hence $\tau$ fixes $N$
pointwise, contradicting the first part. $\square$

### Lemma 8 (moving orbits)
Let $\tau$ be as in Lemma 1, of 3-power order, and let $M$ be a $C_4$-kernel with $MN=P$ and $\tau(M)\ne M$. Then
$M_j:=\tau^j(M)$ for $j=0,1,2$ are three distinct $C_4$-kernels, each with $M_jN=P$. Moreover, $(P,M_j,N)$ is a witness
if and only if $(P,M,N)$ is one.

*Proof.* **The three kernels are distinct.** Since $|\tau|$ is a power of 3, $\gcd(2,|\tau|)=1$, so
$\langle\tau^2\rangle=\langle\tau\rangle$. If $\tau^2(M)=M$, then $M$ would be fixed by $\langle\tau^2\rangle\ni\tau$,
a contradiction. So $\tau^2(M)\ne M$. And $\tau(M)=\tau^2(M)$ would give $M=\tau(M)$ after applying $\tau^{-1}$.
Hence $M$, $\tau(M)$ and $\tau^2(M)$ are pairwise distinct.

**The rest.**

* $\tau^j(M)N=\tau^j(MN)=P$, and $P/\tau^j(M)\cong P/M\cong C_4$.
* $\tau^j(M)\cong M$ via $\tau^j$, so $\tau^j(M)\cong N$ iff $M\cong N$.
* The $G_i$ do not depend on $M$.

$\square$

Lemma 8 lets a search test one kernel per $\langle\tau\rangle$-orbit. The harness does not exploit this.

---

## 2. Two symmetric families that cannot work

### Lemma 4 (the direct cube)
Let $H$ be a finite 2-group and $\varepsilon:H\to C_2$ an epimorphism. Put $P=H^3$ and
$N=\{(a,b,c):\varepsilon(a)=\varepsilon(b)=\varepsilon(c)\}$, and let $\tau$ permute the coordinates cyclically. Then
$N'=P'$, so by Theorem B no $M$ makes $(P,M,N)$ a witness.

*Proof.* Let $E=\ker\varepsilon$ and $t\in H\setminus E$, and put $W=\langle E',[E,t]\rangle$.

* $W\trianglelefteq H$. $E'$ is normal in $H$. For $e,e'\in E$ we have $[ee',t]=[e,t]^{e'}[e',t]$, so
  $[e,t]^{e'}\in W$. Also $[e,t]^t=[e,t]^{-1}[e,t^2]$, and $[e,t^2]\in E'$ because $t^2\in E$.
* Modulo $W$ the generators $E\cup\{t\}$ commute, so $H'=W$.
* For $e,e_1,e_2\in E$ we have $[(e_1,1,1),(e_2,1,1)]=([e_1,e_2],1,1)$ and $[(e,1,1),(t,t,t)]=([e,t],1,1)$, all in $N'$.
  So $H'\times1\times1\le N'$.
* By symmetry $P'=H'^3\le N'\le P'$.

$\square$

(Draft 1's remark after Lemma 4, that a symmetric construction "must" glue the coordinates or use outer actions, was
not proved and is withdrawn.)

### Theorem 5 (the regular wreath family is impossible)
Let $X$ be a finite 2-group, $V\cong C_2^2$, and $P=X\wr V=X^V\rtimes V$, with $V$ permuting the coordinates regularly.

**(a)** If $\tau$ is induced by an element of order 3 of $\operatorname{Aut}V$, permuting the coordinates through the
affine action, then $N=X^V$ is the only $\tau$-invariant $N\trianglelefteq P$ with $P/N\cong C_2^2$ and $\bar\tau$ of
order 3 (draft 1, Lemma 5).

**(b)** If $X$ is nonabelian, then $\ker F\not\cong X^V$ for **every** epimorphism $F:P\to C_4$, invariant or not. If $X$
is abelian, then $X^V$ is abelian. Either way, no witness has the form $(X\wr V,M,X^V)$, with or without a cycling
automorphism.

*Proof.* (a) is Lemma 5 of draft 1; the review verified it.

(b) For abelian $X$, restriction (B) applies. Now let $X$ be nonabelian, so $d=d(X)\ge2$, and put $B_0=X^V$.
* **$F|_{B_0}$ is a sum.** Let $\iota_v:X\to B_0$ be the coordinate embeddings. For $u\in V$ we have
  $\iota_v(x)^u=\iota_{vu}(x)$, and $F$ is constant on conjugacy classes since $C_4$ is abelian. So
  $F\circ\iota_v=h$ is independent of $v$, and $F(x_v)_v=\sum_vh(x_v)$.
* **$h$ is onto.** $F(V)\le\Omega_1(C_4)$, because $V$ is elementary abelian. Since $P=B_0V$ and $F$ is onto, $F(B_0)$
  contains a generator, so $h$ is onto.
* Let $M=\ker F$ and $L=M\cap B_0$. Since $F(B_0)=C_4$, $MB_0=P$, and $M/L\cong P/B_0\cong V$, so $d(M/L)=2$.
* **$L'=X'^V$.** $L'\le B_0'=X'^V$. Conversely, for $x,y\in X$ and a fixed coordinate $v_0$, pick distinct coordinates
  $v_1,v_2\ne v_0$ and $a,b\in X$ with $h(a)=-h(x)$ and $h(b)=-h(y)$ ($h$ is onto). Then
  $\tilde x=\iota_{v_0}(x)\iota_{v_1}(a)\in L$, $\tilde y=\iota_{v_0}(y)\iota_{v_2}(b)\in L$, and
  $[\tilde x,\tilde y]=\iota_{v_0}([x,y])$. Hence $\iota_{v_0}(X')\le L'$ for every $v_0$.
* **The structure of $L^{ab}$.** Let $A=X^{ab}$, let $\bar h:A\to C_4$ be induced by $h$, and let $B=\ker\bar h$.
  Then $L^{ab}=L/X'^V=\{(a_v)\in A^V:\sum_v\bar h(a_v)=0\}$. Elements of $B_0$ act trivially on $L/X'^V\le A^V$, so
  $M$ acts on $L^{ab}$ through $M/(M\cap B_0)=M/L\cong V$, by permuting coordinates regularly.
* **Generators of $L^{ab}$.** Fix $a\in A$ with $\bar h(a)=1$, and write $e_v(c)$ for the vector with $c$ in coordinate
  $v$ and 0 elsewhere. Every $(a_v)\in L^{ab}$ can be written $a_v=n_va+b_v$ with $b_v\in B$ and $\sum n_v\equiv0\pmod4$.
  So
  $$(a_v)=\sum_ve_v(b_v)+\sum_{v\ne1}n_v\bigl(e_v(a)-e_1(a)\bigr)+e_1\bigl((\textstyle\sum n_v)a\bigr),$$
  and the last term lies in $e_1(B)$, since $\bar h(4ka)=0$. Let $\Delta_v=e_v(a)-e_1(a)$, and let $s,t$ generate $V$.
  Then $e_v(b)=v\cdot e_1(b)$, $\Delta_{uv}=u\cdot\Delta_v+\Delta_u$, and $\Delta_1=0$. So $L^{ab}$ is generated as a
  $\mathbb ZV$-module by $e_1(B)\cup\{\Delta_s,\Delta_t\}$.
* **Counting.** $L\Phi(M)/\Phi(M)$ is a quotient of $L/[L,M]L^2$ (because $[L,M]\le\Phi(M)$ and $L^2\le\Phi(M)$). This
  is the $\mathbb F_2$-coinvariant space of the $V$-module $L^{ab}$, and it is spanned by the images of the module
  generators. So its dimension is at most $d(B)+2\le d(A)+2=d+2$. Here $d(B)\le d(A)$ for a subgroup $B$ of a finite
  abelian 2-group $A$, since $|\Omega_1(B)|\le|\Omega_1(A)|$.
* Since $M/\Phi(M)$ is spanned by the image of $L$ and lifts of two generators of $M/L$,
  $$d(M)\le d+4<4d=d(B_0)\qquad(d\ge2).$$
  So $M\not\cong B_0$.

$\square$

The review's GAP check (`review_check_1.out`) agrees: for $X=C_4\times C_2$ and $X=\mathrm{SG}(16,4)$, $d(N)=8$ and
$d(M)=5$ in both the untwisted and the twisted case.

---

## 3. The split $A_4$-family $P=U\rtimes Q$

### Lemma 6 (construction)
Let $H$ be a finite group of order $3|Q|$ with a normal Sylow 2-subgroup $Q$ and an element $c$ of order 3. Let $U$ be a
finite 2-group, $\rho:H\to\operatorname{Aut}U$ a homomorphism, $S=U\rtimes_\rho H$ and $P=U\rtimes Q$. Then $P$ is the
normal Sylow 2-subgroup of $S$, and $\tau=\iota_c|_P$ has order dividing 3. For every $\tau$-invariant
$N\trianglelefteq P$ with $P/N\cong C_2^2$ and $\bar\tau$ of order 3, $(P,M,N)$ is a witness iff $M\cong N$ for some
$C_4$-kernel $M$. By Theorem 4 such an $M$ has $MN=P$.

*Proof.* $P$ is a normal 2-subgroup of index 3. Apply Lemma 1. $\square$

### Lemma 7 (the $C_4\times A_4$ sub-family with the projection kernel)
Assume $Q=\langle z\rangle\times V$, with $|z|=4$, $V\cong C_2^2$, $c$ centralising $z$, normalising $V$ and acting
non-trivially on $V$. So $H=\langle z\rangle\times(V\rtimes\langle c\rangle)\cong C_4\times A_4$. Let $N=U\rtimes\langle
z\rangle$, let $F:P\to\langle z\rangle$ be the projection, so $M=U\rtimes V$ and $D=U$. If $(P,M,N)$ is a witness,
then:

1. $z^2$ acts non-trivially on $U$;
2. $9\mid|\operatorname{Aut}N|$ and $d(N)\ge4$;
3. $[U,V]\not\le U'[U,z]$.

*Proof.* Here $N$ is $\tau$-stable ($c$ normalises $U$ and centralises $z$), and $P/N\cong V$ with $c$ acting with order
3.

1. $z^2\in N\cap\Phi(P)$, $F(z^2)=2$, and $z^2$ is an involution, so $z^2\in C(2,0)$. Since $[z^2,V]=1$, $z^2$
   centralises $M$ iff it centralises $U$, which Proposition E forbids.
2. $F\circ\tau=F$, so $\tau(M)=M$ (Lemma 2), and Theorem 6(c) applies.
3. $N'\trianglelefteq P$, and $N'\ge U'[U,z]$. If $[U,V]\le U'[U,z]$, then $P/N'$ is generated by pairwise commuting
   images of $U$, $z$ and $V$, so $P'\le N'$, contradicting Theorem B.

$\square$

Every $F$ that is not $\tau$-invariant moves its kernel (Lemma 2), and is not constrained by Theorem 6. Both searches
take all $C_4$-kernels, keeping one epimorphism up to sign per kernel.

---

## 4. Searches

Both harnesses build $S=U\rtimes_\rho H$ for $\rho$ in `AllHomomorphismClasses(H, Aut U)`, with $H$ from the list in
`t0.out`:

* $H$ of order $3\cdot2^a$ with a normal Sylow 2-subgroup on whose Frattini quotient $c$ acts non-trivially;
* there are 1, 2, 6, 19 and **70** such $H$ of orders 12, 24, 48, 96 and 192.

Then:

* $|U|=1024/|Q|$;
* $N$ is found exactly as $X\cap X^\tau$ over maximal subgroups $X$ (the review verified this);
* $N$ is discarded if it is abelian or $|N'|\ge|P'|$ (restriction (B), Theorem B);
* $M$ runs over all $C_4$-kernels with $MN=P$ (Theorem 4).

### 4.1 Wave 1 (draft 1: runs r1–r6, `sym_body.g`)
The harness checks, in order, $|M'|$, then $M^{ab}$, then the full `CheapKey`
$=(M^{ab},|M'|,|Z(M)|,\exp M,\{\!\{(\text{order},\text{class size})\}\!\})$, then `IdGroup`. Only the last two stages
were counted.

* **Correct claim:** among the 67,768 compared pairs (counted with multiplicity; 1,804 builds; 5,868 $\tau$-invariant
  $N$; 3,202 discarded), **no pair agrees on the full cheap key**, so there is no hit.
* **Retracted:** draft 1 said all pairs were separated already by $|M'|$ or $M^{ab}$. That is false. The review's audit
  of the completed row $H=\mathrm{SG}(192,191)$, $U=\mathrm{SG}(16,2)$ found 8 pairs agreeing on both, 6 of them moving.
  These are $M=\mathrm{SG}(256,6757)$, $N=\mathrm{SG}(256,13325)$, separated by $|Z|=32$ vs $16$ and $\exp=4$ vs $8$.
* **Completeness:** the six logs have 137 `DONE` rows:
  * 96 complete;
  * 15 partial;
  * 26 with zero homomorphisms tested.

  All 41 `CAP` rows are among these. This is a **sample** of the family.

### 4.2 Wave 2 (this draft: runs s1–s5, `sym_body2.g`)
`sym_body2.g` is `sym_body.g` with counters after every stage. It records:

* whether $M$ moves ($M^c\ne M$);
* for every pair that agrees on $|M'|$ and $M^{ab}$, a `NEAR` line naming the first separating component of
  `CheapKey`: 3 = $|Z|$, 4 = exponent, 5 = class profile.

Each run was stopped by its own `timeout 540`, so every run is partial. Its last `DONE` line gives cumulative counts
$[P,N,NB,M,M_{mov},d,ab,ab_{mov},\mathrm{sep}(Z,\exp,\mathrm{cls}),key]$.

| run | $H$ ($\lvert U\rvert$) | rows (complete) | final counters |
|---|---|---|---|
| s1 | 192_992–997 (16), new | 27 (0) | [636, 1320, 1086, 10208, 8976, 2964, 544, 462, [0,0,544], 0] |
| s2 | 24_13 = $C_2\times A_4$ (128), new | 5 (3) | [255, 655, 457, 864, 864, 192, 168, 168, [0,0,168], 0] |
| s3 | 96_70, 96_71 (32), new | 28 (15) | [970, 3050, 1373, 3600, 3036, 80, 75, 57, [0,11,64], 0] |
| s4 | 48_33 (64), new | 2 (1) | [61, 245, 72, 1160, 1068, 538, 0, 0, [0,0,0], 0] |
| s5 | 24_3 = $\mathrm{SL}_2(3)$ (128), new (quaternion $Q$) | 8 (4) | [232, 1128, 9, 6912, 6600, 1038, 0, 0, [0,0,0], 0] |

**Totals (with multiplicity):**

* 2,154 groups $P$;
* 6,398 $\tau$-invariant $N$, of which 2,997 were discarded;
* 22,744 pairs, of which 20,544 have $M$ moved;
* 4,812 agree on $|M'|$;
* **787 agree on $|M'|$ and $M^{ab}$** (687 moved);
* of those 787, **11** are first separated by the exponent and **776** by the class profile;
* **0** agree on the full cheap key, and **0** hits.

### 4.3 Near-miss census and proved necessary conditions
The 787 `NEAR` pairs fall into four types:

| count | $\lvert P'\rvert$ | class $P$ | $\lvert M'\rvert$ | separator | excluded as a witness by |
|---|---|---|---|---|---|
| 320 | 4 | 2 | 2 | class profile | Theorem 11 ($\lvert M'\rvert\ge4$) |
| 392 | 8 | 2 | 4 | class profile | Round 3 ($\lvert P'\rvert\ge16$) |
| 64 | 16 | 2 | 4 | class profile | only by the computed invariant ($M'\ne N'$ in all; Theorem F not checked) |
| 11 | 32 | 3 | 8 | exponent | only by the computed invariant |

The 11 class-3 near-misses are in the open region (iv) ($|M'|\ge8$). `near3.g`/`near3.out` rebuilds two of them,
$H=\mathrm{SG}(96,70)$ with $U=\mathrm{SG}(32,2)$, hom index 19, and $H=\mathrm{SG}(96,71)$ with $U=\mathrm{SG}(32,2)$,
hom index 1. In all of them:

* $|P|=1024$, $d(P)=4$, $P'\cong C_2^3\times C_4$ ($|P'|=32$), $Z(P)\cong C_2^4$;
* $N=\mathrm{SG}(256,10515)$, of class 3, with $N'\cong C_4\times C_2$ and $\exp N=8$;
* $M\in\{\mathrm{SG}(256,7668),7676,7687,7688\}$, of class 2, with $M'\cong C_2^3$ and $\exp M=4$;
* $|M'\cap N'|=2$, and $Z(M)\cong Z(N)\cong C_2^4$.

So $M\not\cong N$ (even $M'\not\cong N'$). `cand_near_96_70.g` builds the first one. Evaluated with
`evolve/evaluate.g` (run file `run_eval_near.g`), it gives **score 74.29**, `Gmatch = 1`, `MNmatch = 0.43`
(`cand_near_96_70.eval`). That is better than draft 1's candidate (61.43), but below the review's moving instance
(77.5). It is **not a witness**.

**Observed obstruction pattern (not proved).** In every near-miss with $|M'|\ge4$, the class or exponent of $M$ and $N$
differ:

* in the class-3 cases, $N$ (the kernel transverse to $\tau$) has class 3 and exponent 8, while the $C_4$-kernels have
  class 2 and exponent 4;
* in the class-2 cases, the class profiles differ.

### Proposition 9 (Conjecture 8 of draft 1 is false)
Let $B=\langle k,t\mid k^4=t^4=1,\ k^t=k^{-1}\rangle$ and $P=Q_8\times B$ with $Q_8=\langle i,j\rangle$. Let $N=Z(Q_8)\times
B$, let $\tau$ map $i\mapsto j$, $j\mapsto ij$ and fix $B$, and let $F(i)=2$, $F(j)=F(k)=0$, $F(t)=1$. Then:

* $\tau$ has order 3, stabilises $N$ and cycles the $G_i$;
* $M=\ker F$ is moved by $\tau$, and $MN=P$;
* $|M'|=|N'|=2$ and $M^{ab}\cong N^{ab}\cong C_2^2\times C_4$;
* but $Z(M)\cong C_2\times C_4$ and $Z(N)\cong C_2^3$.

*Proof.*

* $\tau$ is an automorphism of $Q_8$ of order 3, so it stabilises $N\supseteq Z(Q_8)$ and acts on
  $P/N\cong Q_8/Z(Q_8)$ with order 3.
* $F$ respects the relations: $F(i^2)=4=0=F(j^2)$, $F(i^{-1})=-2=2=F(i)$ (for $i^j=i^{-1}$), and both sides of
  $k^t=k^{-1}$ map to 0. $F(t)=1$ gives $F(N)=C_4$, so $MN=P$.
* $j\in M$ but $\tau(j)=ij\notin M$, so $M$ is moved.
* $M=\langle it^2,j,k\rangle$, where $\langle it^2,j\rangle\cong Q_8$ (since $t^2$ is central of order 2), so $M\cong
  Q_8\times\langle k\rangle\cong Q_8\times C_4$.
* $N\cong C_2\times B$.
* The derived orders, abelianisations and centres follow from these descriptions.

The script `v_conj8.g`/`v_conj8.out` confirms all of this: $P=\mathrm{SG}(128,1082)$, $M=\mathrm{SG}(32,26)$,
$N=\mathrm{SG}(32,23)$, each $G_i=\mathrm{SG}(64,59)$. $\square$

So a NO proof for the symmetric family cannot rest on $|M'|$ and $M^{ab}$ alone. As the review notes, multiplying by a
common factor gives class-3 versions.

---

## 5. What is proved, what is missing

**Proved (this round):**

* Lemmas 1, 2 and 8, and Remark 2a, for $\tau$ of 3-power order.
* Lemma 3: $\tau|_N\ne1$ and $\tau|_D\ne1$, even when $\tau$ moves $M$.
* Lemma 4: the direct cube is never a witness.
* **Theorem 5:** no witness has the form $(X\wr C_2^2,M,X^4)$ for any twist $F$, so the regular wreath family is
  empty.
* Lemma 7, under the stated $C_4\times A_4$ hypothesis.
* Proposition 9: the retraction of Conjecture 8.

**Computational (samples, not censuses):**

* Wave 1: 67,768 pairs, none agreeing on the full cheap key.
* Wave 2: 22,744 pairs. 787 agree on $|M'|$ and $M^{ab}$, and every one is separated by $|Z|$, exponent or class
  profile. 11 of them lie in region (iv) ($|M'|=8$, class 3).
* No witness anywhere.

**Missing:**

* a census of the split family:
  * capped or partial rows;
  * the remaining $H$ (192_998–1541, 96_72–229, 48_49/50);
  * all $U$ of order 128 for $|H|=24$;
  * $|H|=12$ with $|U|=256$;
  * $U$ with $|\operatorname{Aut}U|>10^5$;
* non-split symmetric $P$ ($Q\cap U\ne1$);
* a proof explaining the observed exponent and class separation.

**What would close the gap.**

* *YES:* a $\tau$-invariant $N$ and a (moving) $C_4$-kernel $M$ that agree on the full cheap key, followed by an
  isomorphism test (for $|M|>256$, `IsomorphismGroups` or ANUPQ `StandardPresentation`).
* *NO, for this family:* a proof that the transverse kernel $N$ and the $C_4$-kernels always differ in an isomorphism
  invariant. Proposition 9 shows that this invariant must go beyond derived order and abelianisation. Even then, Remark
  2a shows that such a proof only covers witnesses that have a cycling automorphism.

**Files in `aletheia/r4_yes/`:**

* Wave 1: `sym_body.g`, `t0.g/.out`, `r1`–`r6.g/.out`, `cand_sym_1024.g/.eval`.
* Wave 2:
  * `sym_body2.g` (instrumented harness);
  * `s1`–`s5.g/.out`;
  * `near3.g/.out`;
  * `cand_near_96_70.g/.eval`, `run_eval_near.g`;
  * `v_conj8.g/.out`.
* Review files: `review_check_1.g/.out`, `review_cand_1.g/.eval`.
