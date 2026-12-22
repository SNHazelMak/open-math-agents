# mo-163306 · Aletheia round 2 · Track YES (construction) · draft 1

**Status: no witness found. Nothing here settles the MathOverflow question.**

This round contributes three things:
1. **A complete parametrisation of Case 2** (Lemma 1). Every Case-2 configuration is an *amalgam*
   $P=(Y\ltimes_\varphi Y)/\Delta$ built from one abstract group $Y\cong M\cong N$ and finite data
   $(D_a,D_b,\theta,\varphi)$. The construction builds $M\cong N$ in, so the search only has to test
   $G_1\cong G_2\cong G_3$. At $|P|=512$ the $G_i$ have order 256, so `IdGroup` certifies the test.
2. **An enumerator** (`amalgam.g`), validated against brute force. At $|P|=64$ and $|P|=128$ it produces exactly the
   same set of SmallGroups $P$ (1 and 49 groups) as a direct search over all $P$ (Lemma 5, `validate*.out`).
3. **A partial order-512 sweep** over $Y=\mathrm{SmallGroup}(128,i)$ (§4). Roughly 8,900 non-isomorphic-data
   Case-2 configurations were built. None has $G_1,G_2,G_3$ with equal invariant vectors, so none is a witness.
   The sweep covers $i\le 486$ only (with a short list of capped $i$), so it is **not** a complete order-512 result.

Notation: as in `CONTEXT.md`. In Case 2, $D=M\cap N$, $P/D\cong C_4\times C_2^2$, $N/D\cong C_4$, $M/D\cong C_2^2$.
Conjugation is a right action: $x^g=g^{-1}xg$, and $\iota_g:x\mapsto x^g$. Maps compose left to right
($\alpha\beta$ means first $\alpha$, then $\beta$), as in GAP.

## 1. The amalgam parametrisation

**Data.** Let $Y$ be a finite group with normal subgroups $D_a,D_b$, where $Y/D_a\cong C_4$ and $Y/D_b\cong C_2^2$.
Let $\theta:D_b\to D_a$ be an isomorphism and $\varphi:Y\to\operatorname{Aut}(Y)$ a homomorphism such that

* (A1) $\varphi(d)=\iota_{\theta(d)}$ for all $d\in D_b$;
* (A2) $\theta(d)^{\varphi(m)}=\theta(d^m)$ for all $m\in Y$ and $d\in D_b$, i.e. $\varphi(m)|_{D_a}=\theta^{-1}\iota_m\theta$
  (in particular $\varphi(m)(D_a)=D_a$);
* (A3) $\varphi(m)$ induces the identity on $Y/D_a$, for all $m\in Y$.

Let $S=Y_M\ltimes_\varphi Y_N$. Here $Y_M,Y_N$ are two copies of $Y$, every element of $S$ is uniquely $mn$, and
$n^m=n^{\varphi(m)}$. Put $\delta(d)=d\,\theta(d)^{-1}$ for $d\in D_b\le Y_M$, and $\Delta=\delta(D_b)$.

**Lemma 1 (amalgam lemma).**
(a) $\delta$ is an injective homomorphism and $\Delta\trianglelefteq S$. Put $P=S/\Delta$, and let $\bar M,\bar N$ be the
images of $Y_M,Y_N$. Then $\bar M\cong Y\cong\bar N$, both are normal in $P$, $P=\bar M\bar N$, and
$\bar M\cap\bar N$ is the image $\bar D$ of $D_b$, which equals the image of $D_a$. Also $P/\bar N\cong C_2^2$,
$P/\bar M\cong C_4$, and $|P|=4|Y|$. So $(P,\bar M,\bar N)$ is a Case-2 configuration with $\bar M\cong\bar N$.
(b) Conversely, let $(P,M,N)$ be any Case-2 configuration with $M\cong N$. Fix a group $Y$ and isomorphisms
$\mu:Y\to M$, $\nu:Y\to N$. Put $D_a=\nu^{-1}(D)$, $D_b=\mu^{-1}(D)$, $\theta=\mu\nu^{-1}|_{D_b}$ (first $\mu$, then
$\nu^{-1}$), and $\varphi(m)=\nu\,\iota_{\mu(m)}\,\nu^{-1}$. These data satisfy (A1)–(A3), and
$mn\mapsto\mu(m)\nu(n)$ induces an isomorphism $S/\Delta\to P$ carrying $\bar M,\bar N$ to $M,N$.

*Proof.* (a) *Homomorphism.* By (A1), $x^{d'}=x^{\theta(d')}$ for $x\in Y_N$ and $d'\in D_b$. Hence
$$\delta(d)\delta(d')=d\,\theta(d)^{-1}d'\theta(d')^{-1}=dd'\,(\theta(d)^{-1})^{d'}\theta(d')^{-1}
=dd'\,\theta(d')^{-1}\theta(d)^{-1}\theta(d')\theta(d')^{-1}=dd'\,\theta(dd')^{-1}.$$
It is injective because $S=Y_MY_N$ with $Y_M\cap Y_N=1$.
*Normality.* For $n\in Y_N$: $n^{\delta(d)}=(n^{d})^{\theta(d)^{-1}}=(n^{\theta(d)})^{\theta(d)^{-1}}=n$, by (A1). So
$Y_N$ centralises $\Delta$. For $m\in Y_M$: $\delta(d)^m=d^m\,(\theta(d)^{-1})^{\varphi(m)}=d^m\theta(d^m)^{-1}=\delta(d^m)$,
by (A2). Since $S=\langle Y_M,Y_N\rangle$, $\Delta\trianglelefteq S$.
*Embeddings.* $\Delta\cap Y_M=\Delta\cap Y_N=1$ (the $Y_N$-component of $\delta(d)$ is $\theta(d)^{-1}$, trivial only if
$d=1$), so $Y_M,Y_N$ embed in $P$.
*Normality of $\bar M,\bar N$.* $Y_N\trianglelefteq S$, hence $\bar N\trianglelefteq P$. For $m\in Y_M$ and $n\in Y_N$,
$m^n=m\,[m,n]$ with $[m,n]=m^{-1}n^{-1}mn=(n^{-1})^{\varphi(m)}n$. This lies in $D_a$ by (A3).
Modulo $\Delta$, every $a\in D_a\le Y_N$ equals $\theta^{-1}(a)\in D_b\le Y_M$, so $m^n\in\bar M$.
*Intersection.* If $m\equiv n\pmod\Delta$, then $mn^{-1}=d\theta(d)^{-1}$ for some $d\in D_b$. So
$d^{-1}m=\theta(d)^{-1}n\in Y_M\cap Y_N=1$, which gives $m=d\in D_b$. Conversely $D_b\equiv D_a$ modulo $\Delta$.
*Quotients.* $P/\bar N\cong S/Y_N\Delta=S/Y_ND_b\cong Y/D_b\cong C_2^2$. Likewise
$P/\bar M\cong S/Y_MD_a\cong Y/D_a\cong C_4$. Finally $|P|=|Y|^2/|D_b|=4|Y|$.

(b) $M,N\trianglelefteq P$, so $N$ is normalised by $M$, and the semidirect product $M\ltimes N$ (with $M$ acting by
conjugation) maps onto $MN=P$ by $(m,n)\mapsto mn$. This is a homomorphism because
$(m n)(m'n')=mm'\,n^{m'}n'$ in both groups. Its kernel is $\{(d,d^{-1}):d\in D\}$. Transporting along $\mu,\nu$
turns $M\ltimes N$ into $S$ and the kernel into $\Delta$.
(A1): for $d\in D_b$, $\varphi(d)=\nu\iota_{\mu(d)}\nu^{-1}=\iota_{\nu^{-1}\mu(d)}=\iota_{\theta(d)}$, because
$\mu(d)\in D\le N$.
(A2): for $d\in D_b$, $\theta(d)^{\varphi(m)}=\nu^{-1}\bigl(\mu(d)^{\mu(m)}\bigr)=\nu^{-1}\mu(d^m)=\theta(d^m)$.
(A3): $[N,M]\le D$ because $P/D$ is abelian, so conjugation by $\mu(m)$ is trivial on $N/D$. Hence $\varphi(m)$ is
trivial on $Y/D_a$. $\square$

**Lemma 2 (the kernel recurses).** In any Case-2 configuration with $M\cong N\cong Y$, the group $Y$ has normal
subgroups $D_a\cong D_b$ with $Y/D_a\cong C_4$ and $Y/D_b\cong C_2^2$. So $(Y,D_a,D_b)$ is again an instance of the
problem's hypotheses, *without* the condition on the $G_i$.
*Proof.* Immediate from Lemma 1(b): $D_a\cong D\cong D_b$. $\square$

*Remark.* Iterating Lemma 2 gives a chain $P=Y_0>Y_1=N>Y_2>\cdots$ with $|Y_{k+1}|=|Y_k|/4$, as long as each level is
in Case 2. Each level needs only the kernel isomorphism. Lemma 2 is therefore a strong filter on $Y$: $Y$ must have
a $C_4$-kernel isomorphic to one of its $C_2^2$-kernels. It is not an obstruction by itself, since
$C_4\times C_2^2$ satisfies it.

**Lemma 3 (equivalences used by the enumerator).**
(a) Replacing $\nu$ by $\alpha\nu$ with $\alpha\in\operatorname{Aut}Y$ (and likewise $\mu$) replaces $D_a$ by
$\alpha^{-1}(D_a)$ and does not change $P,M,N$. So $D_a$ and $D_b$ may be chosen independently up to
$\operatorname{Aut}Y$-orbits.
(b) With $D_a,D_b$ fixed, let $R_a$ be the image of $\operatorname{Stab}_{\operatorname{Aut}Y}(D_a)$ in
$\operatorname{Aut}D_a$, and define $R_b$ likewise. Relabelling by stabilising automorphisms replaces $\theta$ by
$\rho_b\theta\rho_a$ ($\rho_\ast\in R_\ast$) and $\varphi$ by a conjugate, and again does not change $P,M,N$. So for
every Case-2 configuration, some data set has $\theta$ equal to a fixed representative of its double coset in
$R_b\backslash\operatorname{Iso}(D_b,D_a)/R_a$. Writing $\theta=\gamma\theta_0$ with $\gamma\in\operatorname{Aut}D_b$,
these are the double cosets $R_b\backslash\operatorname{Aut}D_b/\theta_0R_a\theta_0^{-1}$.
(c) Fix $\theta$ and lifts $m_1,m_2$ of a basis of $Y/D_b$. Then $\varphi$ is determined by
$\beta_j=\varphi(m_j)$, $j=1,2$. Each $\beta_j$ lies in the coset $\{\beta\in T:\beta|_{D_a}=\theta^{-1}\iota_{m_j}\theta\}$
of $C=\{\beta\in T:\beta|_{D_a}=\mathrm{id}\}$, where $T=\{\beta\in\operatorname{Stab}(D_a):\beta\equiv\mathrm{id}
\text{ on }Y/D_a\}$. Necessary conditions:
$\beta_j^2=\iota_{\theta(m_j^2)}$ and $[\beta_1,\beta_2]=\iota_{\theta([m_1,m_2])}$.
*Proof.* (a), (b): substitute $\alpha\nu$ in the formulas of Lemma 1(b); the group $P$ and the subgroups $M,N$ are
untouched. (c): (A2) and (A3) for $m=m_j$; the conditions are $\varphi$ applied to $m_j^2\in D_b$ and
$[m_1,m_2]\in D_b$, combined with (A1). $\square$

`amalgam.g` implements exactly this. It takes $D_a$ and $D_b$ as orbit representatives, then the $\theta$ double-coset
representatives, then all $(\beta_1,\beta_2)\in(\beta_1^0C)\times(\beta_2^0C)$ satisfying (c). Every candidate
$\varphi$ is passed to `GroupHomomorphismByImages`, which returns `fail` unless the map is a homomorphism (the full
check of (A1)–(A3) on all of $Y$). The construction then checks $|\Delta|=|D_b|$ explicitly. The script then applies
the proved filters Theorem B ($|P'|=|Y'|$, i.e. $M'=P'$) and Theorem C ($D\le Z(P)$). For the survivors it
compares the invariant vector [abelian invariants, $|G'|$, $|Z(G)|$, exponent, class-size/order multiset] of
$G_1,G_2,G_3$, and calls `IdGroup` if all three agree and $|G_i|\le256$.

The enumeration is complete for a given $Y$ **only** if neither cap (at most 40 $\theta$-representatives per
$(D_a,D_b)$, at most 40 valid $\varphi$ per $\theta$) is hit and $|C|\le4096$. Capped $Y$ are logged.

## 2. Validation against brute force (Lemma 5)

**Lemma 5 (computational).** For $n\in\{32,64,128\}$, the set of $i$ for which some data set over some nonabelian
$Y$ of order $n/4$ builds $P\cong\mathrm{SmallGroup}(n,i)$ equals the set of $i$ for which
$\mathrm{SmallGroup}(n,i)$ has a Case-2 pair $(M,N)$ with nonabelian $M\cong N$ (`IdGroup` test, direct
enumeration of $N\supseteq\Phi(P)$ and of $C_4$-kernels $M$).

| $n$ | amalgam $P$ | brute-force $P$ | equal |
|---|---|---|---|
| 32 | $\emptyset$ | $\emptyset$ | yes |
| 64 | {111} | {111} | yes |
| 128 | 49 ids: 302–306, 462, 463, 465, 466, 468–471, 473–475, 486, 489, 531, 543, 545, 551, 555, 556, 559, 560, 630, 631, 696, 841, 842, 1000, 1001, 1005, 1006, 1018, 1020, 1021, 1023, 1044, 1045, 1047, 1048, 1074, 1076, 1077, 1603, 1605, 1647 | the same 49 | yes |

(`validate.g` → `validate.out`, `validate128.g` → `validate128.out`. No caps were hit. The 43 ids of the round-1
"residual" list all appear.) This is an end-to-end check of Lemma 1, Lemma 3 and the code.

## 3. The YES design principle, and why the sweep is the right search

By Lemma 1, the YES question is equivalent to the following. *Find a group $Y$, data $(D_a,D_b,\theta,\varphi)$
satisfying (A1)–(A3), and the three index-2 subgroups $G_v=\langle\bar N,\bar m_v\rangle$ ($v\in Y/D_b\setminus0$)
pairwise isomorphic.* Earlier families (F1–F4, pullbacks, central products) first impose a symmetry and then hope
for $M\cong N$. Those attempts failed at $M\cong N$, through abelianization, exponent or centre (r1 drafts). The
amalgam reverses the priorities: $M\cong N$ is automatic, and the remaining test is cheap at $|P|=512$.

A symmetric sub-family follows from Lemma 1. Suppose an automorphism $\sigma$ of $Y$ normalises $D_a$, permutes
cyclically the three lines of $Y/D_b$ (so $\sigma(D_b)=D_b$), and satisfies $\sigma\theta=\theta\sigma$ and
$\varphi(\sigma(m))=\sigma^{-1}\varphi(m)\sigma$. Then $(m,n)\mapsto(\sigma m,\sigma n)$ preserves $\Delta$ and
induces an automorphism of $P$ that cycles $G_1,G_2,G_3$ (Lemma 1 of r1_yes/draft_2). But this $\sigma$ stabilises
$\bar M$ and $\bar N$. Draft-1 Corollary 5 (verified in r1_yes/review_2) then forces $M'\neq N'$ inside $P$, and
Theorem B forces $|M'|<|P'|$. Neither is ruled out, so the symmetric sub-family remains open. It needs $3\mid|\operatorname{Aut}Y|$
with $\sigma$ acting irreducibly on $Y/D_b\cong C_2^2$. I did not reach a separate search of this sub-family
within the time budget.

## 4. Order-512 sweep (partial)

Runs `run128_0.g`, `run128_1.g`, `run128_2.g` (ids $\equiv1,2,0\pmod3$), logs `run128_*.out`, 580 s wall-clock each,
on a machine at 100 % load from other jobs.

| chunk (ids mod 3) | last id reached | Case-2 data built | killed by Thm B | killed by Thm C | $G_i$ invariants all equal | capped ids (incomplete) |
|---|---|---|---|---|---|---|
| 1 | 517 | 3540 | 76 | 0 | 0 | 295, 457, 460, 466, 481, 499, 511, 517 |
| 2 | 962 | 3868 | 206 | 0 | 0 | 296, 299, 461, 476, 539, 563, 890 |
| 0 | 498 | 4944 | 112 | 0 | 0 | 12, 165, 459, 477, 480, 498 |

(Snapshot of the logs at writing time; the logs are authoritative.) Total: 12,352 data sets built, 394 excluded by
Theorem B, none by Theorem C. No data set was skipped for $|C|>4096$; no `INVEQ` or `WITNESS` line occurs.
The evaluator gives `cand_amalgam_128_129.g` the score **20** ("class $\le2$ with $d(P)=3$", obstruction (C)).

**Observed (not proved):** for every one of the 11,958 surviving Case-2 data sets built with $Y=\mathrm{SmallGroup}(128,i)$
(all $i\le498$, and $i\equiv2\pmod 3$ up to 962),
at least one of the five invariants separates two of the $G_i$. In particular there is no witness
among them. Combined with Theorem 4 (Case 1 impossible), this would exhaust order 512 **only** after (i) the sweep
reaches $i=2328$ and (ii) the capped $Y$ are rerun without caps. Neither has been done.

**Candidate file.** `cand_amalgam_128_129.g` defines `Candidate()` returning the first amalgam built from
$Y=\mathrm{SmallGroup}(128,129)$ ($|P|=512$, $M\cong N$ by Lemma 1). It was submitted to `evaluate.ps1` with output
in `cand_amalgam_128_129.eval`. It is not a witness: the sweep found unequal $G_i$ invariants for every data set of
this $Y$.

## 5. What is proved, what is missing, what would close the gap

**Proved:** Lemma 1 (every Case-2 configuration is an amalgam, and conversely), Lemma 2 (the kernel group itself
satisfies the $M\cong N$ hypotheses), Lemma 3 (the reductions used by the enumerator are lossless).
**Verified computationally:** Lemma 5 (agreement with brute force at orders 32, 64, 128); the partial order-512
sweep of §4, with no witness and no configuration with three equal $G_i$ invariant vectors.
**Missing:** a witness; completion of the order-512 sweep ($i>486$ in chunk 0, and so on, plus the capped ids);
any order $\ge1024$ search. For $|P|=1024$ the amalgam needs $Y$ of order 256 (56,092 groups). Lemma 2 prunes them:
keep only $Y$ having a $C_4$-kernel isomorphic to a $C_2^2$-kernel. `IdGroup` no longer certifies $G_i$ of order 512,
so `IsomorphismGroups` must run under a timeout.
**What would close the gap (YES):** an amalgam with equal $G_i$. The cheapest next step is to finish the order-512
sweep. It parallelises trivially by id (the runner `runcont_body.g` takes a list `AmIDS`). After that, run the
symmetric sub-family of §3 at $|Y|=256$, which is the natural place for $G_1\cong G_2\cong G_3$ to be forced.
