# P6: closing the large-quotient cases of the order-$2^9$ minimum

## Claim

Let $G_{i+1}\cong\operatorname{Aut}G_i$ be a nonconstant periodic orbit of finite $2$-groups whose minimum order is $2^9$. Let $P$ be the member chosen in P3 §1 and P4: the source of an edge entering the minimum from above if orders vary, otherwise a member of maximum centre order. Put
$$A=\operatorname{Aut}P,\ |A|=2^9,\qquad Z=Z(P),\ \exp Z=2^e,\qquad I=P/Z\cong\operatorname{Inn}P,\ |I|=2^m,$$
$$W=I^{ab}=P/ZP',\qquad u=\log_2|Z(I)|,\qquad h=\log_2|\operatorname{Hom}(W,Z)|.$$

**(a) Theorem, case $m=8$.** If $|P:Z(P)|=2^8$, then:
1. Every automorphism of $P$ fixes $Z$ pointwise. The group $T$ of central automorphisms (those inducing the identity on $I$) is $\{x\mapsto xf(x): f\in\operatorname{Hom}(W,Z)\}\cong\operatorname{Hom}(W,Z)$.
2. **(N1)** $\exp W\ge\exp Z$.
3. $h\in\{u,u+1\}$.
4. **(N2b)** If $h=u$, then $T\le\operatorname{Inn}P$ and $Z(I)\cong\operatorname{Hom}(W,Z)$, i.e. they have the same abelian invariants.
5. **(N2a)** If $h=u+1$, then $A=\operatorname{Inn}P\cdot T$ is a central product with $Z(A)=T$, and $\exp\big(Z(I)\cap\Phi(I)\big)\ge\exp Z$.

**(b) Computation.** Apply (a) together with P4's necessary conditions: the counting bound $v+t_0\le 9$, the embedding $Z(I)\hookrightarrow\operatorname{Hom}(W,Z)$, P2 (A1), (F1), and the Schur-cover inequality $|\operatorname{Aut}I|\,|\operatorname{Aut}Z|\le 2^9R$ with $\exp M(I)\ge\exp Z(I)$. Then no pair $(I,Z)$ survives for
* $I=\mathrm{SmallGroup}(128,i)$ with $1091\le i\le 2328$ (no new theory is needed here; P4 Step 3 already kills all 68 cheap pairs), or
* $I=\mathrm{SmallGroup}(256,i)$ with $333\le i\le 28046$.

**Consequence.** Together with P4, the order-$2^9$ minimum of a nonconstant $2$-group Aut-orbit is possible only if $(I,Z)$ is one of P4's **21 explicit pairs**:
* the 18 pairs with $m\le 6$, all with $|P|=512$;
* $(128,2)$ with $C_4\times C_2$;
* $(128,65)$ with $C_4$;
* $(128,75)$ with $C_4$.

In particular there is no case with $|P:Z(P)|=2^8$, and the only $m=7$ cases are those three. The open part of "min order $\ge 2^{10}$ for $2$-group cycles" is exactly this explicit list.

**Status: proved.** The theory in (a) and the finite computation in (b) are both complete.

## Proof

Logarithms are base 2. Notation follows P4 (`g15/P4_rev.md`): $v=m-u$, $U=P/P'$, $T$ is the group of automorphisms inducing the identity on $I=P/Z$, $t=\log|T|$, $n=\log|Z|$, $o=\log|A:\operatorname{Inn}P|=9-m$.

The following verified facts are used.
* By P3, every member $G$ of the orbit satisfies $\exp(Z(G)\cap\Phi(G))=2^e$, with $e$ constant around the orbit, and $e\ge2$ (P4 Step 0).
* P4 Step 1a: $P$ has no abelian direct factor. P4 Step 1: $t\ge t_0:=\log|\operatorname{Hom}(U',Z)|$, where $U'$ is $W$ with its largest cyclic factor raised to $\exp Z$, and $|\operatorname{Inn}P\cdot T|\le 2^9$.
* Webb's centre-fixing form of Gaschütz's theorem (as stated in Fernández-Alcober–Thillaisundaram, arXiv:1508.00725, Thm 3.3): a nonabelian finite $p$-group has a noninner automorphism of $p$-power order fixing its centre elementwise.

**Standard facts.**
* (i) An inner automorphism $\iota_g$ lies in $T$ iff $[x,g]\in Z$ for all $x$, i.e. iff $g\in Z_2(P)$. Hence $T\cap\operatorname{Inn}P\cong Z_2(P)/Z=Z(I)$, of order $2^u$.
* (ii) A central automorphism $\alpha$ satisfies $\alpha(x)=xf(x)$ with $f(x)=x^{-1}\alpha(x)\in Z$, and $f$ is a homomorphism $P\to Z$. For $g\in P$ we have $\alpha\iota_g\alpha^{-1}=\iota_{\alpha(g)}=\iota_{gf(g)}=\iota_g$. So $[T,\operatorname{Inn}P]=1$.
* (iii) Conversely, if $\beta\in A$ centralises $\operatorname{Inn}P$, then $\iota_{\beta(g)}=\iota_g$, so $\beta(g)g^{-1}\in Z$ and $\beta\in T$. Thus $C_A(\operatorname{Inn}P)=T$.

### (a)1. All automorphisms fix $Z$, and $T\cong\operatorname{Hom}(W,Z)$

Since $m=8$ and $|A|=2^9$, we have $|A:\operatorname{Inn}P|=2$. $P$ is nonabelian (class $\ge3$ by P4 Step 0), so Webb gives a noninner $\alpha\in A$ fixing $Z$ elementwise. Then $A=\operatorname{Inn}P\cup\alpha\operatorname{Inn}P$. Inner automorphisms fix $Z$ elementwise, so every element of $A$ does.

Let $\alpha\in T$ with $\alpha(x)=xf(x)$ as in (ii). Since $\alpha$ fixes $Z$, $f(Z)=1$. Since $Z$ is abelian, $f(P')=1$. So $f\in\operatorname{Hom}(P/ZP',Z)=\operatorname{Hom}(W,Z)$.

Conversely, for $f\in\operatorname{Hom}(W,Z)$ (viewed on $P$) the map $\alpha_f(x)=xf(x)$ is an endomorphism, because $f(x)$ is central. It is injective: $xf(x)=1$ forces $x\in Z$, hence $f(x)=1$ and $x=1$. It induces the identity on $I$, so $\alpha_f\in T$.

Finally, $\alpha_f\alpha_g(x)=xg(x)f(xg(x))=xg(x)f(x)$ because $f(Z)=1$. So $f\mapsto\alpha_f$ is an isomorphism $\operatorname{Hom}(W,Z)\to T$. In particular $t=h$.

### (a)2. (N1)

Let $2^{w_1}=\exp W$ and suppose $w_1<e$. The cyclic factors of $U'$ and $W$ agree except that the top factor $C_{2^{w_1}}$ of $W$ becomes $C_{2^e}$ in $U'$. Hence
$$|\operatorname{Hom}(U',Z)|/|\operatorname{Hom}(W,Z)|=\prod_j \gcd(2^e,z_j)/\gcd(2^{w_1},z_j),$$
where the $z_j$ are the invariant factors of $Z$. Every factor is $\ge1$. The factor with $z_j=2^e$ equals $2^{e-w_1}\ge2$. So $t_0\ge h+1>h=t$, contradicting $t\ge t_0$ (P4 Step 1). Hence $w_1\ge e$.

### (a)3. $h\in\{u,u+1\}$

By (i), $T\cap\operatorname{Inn}P$ has order $2^u$ and lies in $T$, so $u\le t=h$. Also
$$2^9=|A|\ \ge\ |\operatorname{Inn}P\cdot T|=2^{8}\cdot 2^{h}/2^{u},$$
so $h\le u+1$.

### (a)4. (N2b)

If $h=u$, then $|T|=|T\cap\operatorname{Inn}P|$, so $T\le\operatorname{Inn}P$. Hence $T=T\cap\operatorname{Inn}P\cong Z(I)$ by (i). With (a)1, $Z(I)\cong T\cong\operatorname{Hom}(W,Z)$.

Moreover $Z(A)\le C_A(\operatorname{Inn}P)=T\cong Z(I)$ by (iii). $Z(A)$ is the centre of the orbit member $A$, so $\exp Z(A)=2^e$ by P3. Therefore $\exp Z(I)\ge\exp Z$. (Given (N1), this also follows from $Z(I)\cong\operatorname{Hom}(W,Z)$, since $\exp\operatorname{Hom}(W,Z)=\min(\exp W,\exp Z)$.)

### (a)5. (N2a)

If $h=u+1$, then $|\operatorname{Inn}P\cdot T|=2^9=|A|$, so $A=\operatorname{Inn}P\cdot T$. By (ii) the two factors commute elementwise, and $T\cong\operatorname{Hom}(W,Z)$ is abelian.

*Centre.* Write $x=\iota\tau$ with $\iota\in\operatorname{Inn}P$ and $\tau\in T$. Then $x$ commutes with $\operatorname{Inn}P$ iff $\iota\in Z(\operatorname{Inn}P)$, and then $x$ automatically commutes with the abelian group $T$. Thus $Z(A)=Z(\operatorname{Inn}P)T$. Now $Z(\operatorname{Inn}P)$ consists of the $\iota_g$ with $[g,P]\le Z$, i.e. $g\in Z_2(P)$, so $Z(\operatorname{Inn}P)=T\cap\operatorname{Inn}P\le T$ by (i). Hence $Z(A)=T$.

*Frattini subgroup.* For a product $A=HK$ of commuting $2$-groups, $\Phi(A)=\Phi(H)\Phi(K)$. Indeed $\Phi(H)=H^2H'$ and $\Phi(K)$ lie in $A^2A'=\Phi(A)$. Conversely, $A/\Phi(H)\Phi(K)$ is generated by the images of $H$ and $K$, which commute and are elementary abelian, so it is elementary abelian. With $H=\operatorname{Inn}P$ and $K=T$ this gives $\Phi(A)=\Phi(\operatorname{Inn}P)\,T^2$.

*Intersection.* By Dedekind's law ($T^2\le T$),
$$Z(A)\cap\Phi(A)=T\cap\Phi(\operatorname{Inn}P)T^2=\big(T\cap\Phi(\operatorname{Inn}P)\big)T^2=\big(Z(\operatorname{Inn}P)\cap\Phi(\operatorname{Inn}P)\big)\,T^2.$$
The last step uses $T\cap\operatorname{Inn}P=Z(\operatorname{Inn}P)$. This is a product of two subgroups of the abelian group $T$, so its exponent is the maximum of their exponents. Since $\exp T\le\exp Z=2^e$, we get $\exp T^2\le 2^{e-1}$.

By P3 applied to the member $A$, $\exp(Z(A)\cap\Phi(A))=2^e$. Hence $\exp(Z(\operatorname{Inn}P)\cap\Phi(\operatorname{Inn}P))=2^e$. Under $\operatorname{Inn}P\cong I$ this reads $\exp(Z(I)\cap\Phi(I))=2^e\ge\exp Z$. $\square$(a)

### (b) Finite elimination

For each nonabelian $I$ in the stated id ranges and each abelian $Z$ of order $2^n$ with $\exp Z\ge4$ and $n\le6$ (P4 Step 1 bounds $n\le6$), the script removes $(I,Z)$ as soon as one of the following necessary conditions fails. Each condition is a proved consequence of a genuine $P$ with these invariants.
1. P4 Step 1: $v+t_0\le9$.
2. P4 Step 2: termwise embedding of $Z(I)$ into $\operatorname{Hom}(W,Z)$.
3. P2 (A1): $h<n+u$.
4. (F1): cyclic $Z$ forces $\exp W\ge4$.
5. For $m=8$ only, (N1) and then:
   * $h=u$: (N2b), i.e. the invariants of $Z(I)$ equal those of $\operatorname{Hom}(W,Z)$, and $\exp Z(I)\ge\exp Z$;
   * $h=u+1$: (N2a), i.e. $\exp(Z(I)\cap\Phi(I))\ge\exp Z$;
   * other $h$: impossible by (a)3.
6. P4 Step 3 raw: $\exp M(I)\ge\exp Z(I)$ and $|\operatorname{Aut}I|\,|\operatorname{Aut}Z|<2^9|\operatorname{Hom}(M(I),Z)|$. The strict inequality is valid because the zero map is never good (P4 Step 3).
7. P4 Step 3 exact: $|\operatorname{Aut}I|\,|\operatorname{Aut}Z|\le2^9R$, with $R$ the good-map count computed by P4's Möbius formula (`g15/P4_core.g`, `CoverData`/`GoodCount`).

Results (sections below):
* $m=7$, ids $1091..2328$: 1232 nonabelian groups and 68 pairs pass conditions 1–4. All 68 fail condition 6, leaving 0 survivors.
* $m=8$, ids $333..28046$: 27701 nonabelian groups and 4742 pairs pass conditions 1–4.
  * Condition 5 kills 2495 of them.
  * Condition 6 kills 2242.
  * The 5 remaining pairs all have $Z=C_4$: $I=(256,i)$ for $i\in\{1984,2198,3922,14369,14843\}$.
  * Each has $R=0$, so it fails condition 7.
  * This leaves 0 survivors.

Combined with P4 (ids $1..1090$ for $m=7$; ids $1..332$ and $28047..56092$ for $m=8$; all of $m\le6$), the consequence follows. $\square$

## Computational checks

All runs use GAP 4.16.1 (packages: SmallGroups, autpgrp). Each was invoked as
`bash --login -c "timeout -s KILL <T> /opt/gap-4.16.1/gap -q -b -o 8g <file>.g < /dev/null > <file>.out 2>&1"`.
All files are in `research/mo-27861/aletheia/g16/`.

* `P6_scan.g` contains `CheapScan(m,range)`, which implements conditions 1–4 and prints `CHEAP` lines.
  * Drivers: `P6_run7.g`, `P6_run8a.g`, `P6_run8b.g`.
  * Outputs: `P6_run7.out`, `P6_run8a.out`, `P6_run8b.out`.
  * Summaries:
    * `SUMMARY m=7 range 1091..2328 nonabelian 1232 cheap-survivors 33` (33 groups, 68 pairs).
    * `SUMMARY m=8 range 333..14000 nonabelian 13658 cheap-survivors 3323`.
    * `SUMMARY m=8 range 14001..28046 nonabelian 14043 cheap-survivors 1074`.
* **`P6_check1.g`** contains `P6Filter(m,range)`, which implements conditions 1–6. The flag `P6USE_NEW` (default `true`) switches condition 5 on or off.
  * Drivers: `P6_run1a.g` (m=7 1091..2328 and m=8 333..2500), `P6_run1b.g` (2501..6500), `P6_run1c.g` (6501..12000), `P6_run1d.g` (12001..28046).
  * Outputs `P6_run1a..d.out`:
    ```
    SUMMARY m=7 ids 1091..2328 nonabelian 1232 cheap-pairs 68 killed-new 0 killed-raw 68 survivors 0
    RAWSURV [ 8, 1984, [ 4 ], [ 4, 2, 2 ], [ 2, 4 ], 3, 4, [ 2, 2, 4 ], 2048, 16 ]
    RAWSURV [ 8, 2198, [ 4 ], [ 4, 2, 2 ], [ 2, 4 ], 3, 4, [ 2, 2, 4 ], 2048, 16 ]
    SUMMARY m=8 ids 333..2500 nonabelian 2165 cheap-pairs 1182 killed-new 683 killed-raw 497 survivors 2
    RAWSURV [ 8, 3922, [ 4 ], [ 4, 4, 2 ], [ 2, 2, 4 ], 4, 5, [ 2, 2, 2, 2, 4 ], 8192, 64 ]
    SUMMARY m=8 ids 2501..6500 nonabelian 3998 cheap-pairs 1215 killed-new 572 killed-raw 642 survivors 1
    SUMMARY m=8 ids 6501..12000 nonabelian 5496 cheap-pairs 1040 killed-new 940 killed-raw 100 survivors 0
    RAWSURV [ 8, 14369, [ 4 ], [ 4, 2, 2, 2 ], [ 2, 2, 4 ], 4, 5, [ 2, 2, 2, 2, 4 ], 8192, 64 ]
    RAWSURV [ 8, 14843, [ 4 ], [ 4, 2, 2, 2 ], [ 2, 2, 4 ], 4, 5, [ 2, 2, 2, 2, 4 ], 8192, 64 ]
    SUMMARY m=8 ids 12001..28046 nonabelian 16042 cheap-pairs 1305 killed-new 300 killed-raw 1003 survivors 2
    ```
    The `RAWSURV` fields are $[m,i,Z,W,Z(I),u,h,M(I),|\operatorname{Aut}I|,|\operatorname{Hom}(M(I),Z)|]$.
* **`P6_exact.g`** contains `P6Exact(m,list)`, which implements condition 7. It reuses `CoverData`/`GoodCount` from `g15/P4_core.g`, with the coset limit raised and `CALL_WITH_CATCH` so that a failed cover would be reported `UNDECIDED` rather than silently dropped.
  * Drivers: `P6_ex0.g`, `P6_ex1.g`.
  * Outputs `P6_ex0.out` and `P6_ex1.out`:
    ```
    EXACT [ 8, 3922, [ 4 ], [ 2, 2, 2, 2, 4 ], 8192, 16384, 0, false ]
    EXACT [ 8, 14369, [ 4 ], [ 2, 2, 2, 2, 4 ], 8192, 16384, 0, false ]
    EXACT [ 8, 14843, [ 4 ], [ 2, 2, 2, 2, 4 ], 8192, 16384, 0, false ]
    EXACTSUMMARY m=8 tested 3 survivors 0 undecided 0
    EXACT [ 8, 1984, [ 4 ], [ 2, 2, 4 ], 2048, 4096, 0, false ]
    EXACT [ 8, 2198, [ 4 ], [ 2, 2, 4 ], 2048, 4096, 0, false ]
    EXACTSUMMARY m=8 tested 2 survivors 0 undecided 0
    ```
    The fields are $[m,i,Z,M(I),|\operatorname{Aut}I|,|\operatorname{Aut}I||\operatorname{Aut}Z|,R,\text{passes}]$.
* **Robustness (`P6_run2a..d`, `P6USE_NEW:=false`).** The same pipeline was run without condition 5 to measure what the new theory contributes. These runs are informational only; the proof uses the `P6_run1*` results.
  * `SUMMARY m=8 ids 2501..6500 ... killed-raw 1212 survivors 3`. The survivors are 3922, plus **3983** and **4075**: both have $Z=C_4$, $W=(4,2,2)$, elementary $Z(I)$, $h=u+1$, and are killed by (N2a).
  * `SUMMARY m=8 ids 6501..12000 ... killed-raw 1040 survivors 0`.
  * `SUMMARY m=8 ids 12001..28046 ... killed-raw 1303 survivors 2`, namely the same two pairs as with the new filters.
  * Range 333..2500: id **333** passes the raw filter ($Z=C_4$, $W=(8,2)$, $Z(I)=C_2^2$, $h=3=u+1$). It is killed by (N2a) because $\exp(Z(I)\cap\Phi(I))\le2<4$. Without (N2a), GAP then aborted on a later id with "coset enumeration has defined more than 4096000 cosets", the same failure that left id 333 undecided in P4.

  So (N1)/(N2) are what make the range $333..2500$ decidable, and they remove several raw survivors that would otherwise need Schur covers. The $m=7$ range needs no new theory.

## Relevance

P4 left the order-$2^9$ minimum open on two large id ranges (about 29 000 central quotients) plus 21 explicit pairs. Part (a) is new structure at $|P:Z(P)|=2^8$. There $|A:\operatorname{Inn}P|=2$, so Webb forces all automorphisms to fix $Z$, which identifies $T$ exactly with $\operatorname{Hom}(W,Z)$. P3's exponent rigidity, applied to the *next* member $A$, then controls $Z(I)\cap\Phi(I)$. These conditions are cheap invariant tests. Together with P4's Schur-cover inequality they close both ranges completely: there is no residue beyond P4's list. Hence "every nonconstant $2$-group Aut-orbit has minimum order $\ge2^{10}$" is now equivalent to excluding the 21 explicit pairs $(I,Z)$ of P4. Those pairs are a finite and concrete target: each determines $|P|\in\{512,1024\}$ and $|A|=512$, so it is amenable to direct construction of the extensions $P$.
