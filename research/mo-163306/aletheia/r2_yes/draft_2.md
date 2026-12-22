# mo-163306 · Aletheia round 2 · Track YES (construction) · draft 2

**Status: no witness found. Nothing here settles the MathOverflow question.**

Contributions of this round:
1. **A complete parametrisation of Case 2** (Lemma 1). Every Case-2 configuration is an *amalgam*
   $P=(Y\ltimes_\varphi Y)/\Delta$, built from one abstract group $Y\cong M\cong N$ and finite data
   $(D_a,D_b,\theta,\varphi)$. Conversely, every such amalgam is a Case-2 configuration with $M\cong N$. A search
   therefore only has to test $G_1\cong G_2\cong G_3$.
2. **An enumerator** (`amalgam.g`), validated against brute force at the level of ambient isomorphism types
   (Lemma 5).
3. **An obstruction to the symmetric constructions** (Theorem 6). It retracts the "symmetric sub-family" that draft 1
   proposed as open. No automorphism of 3-power order of a witness can stabilise both $M$ and $N$, cycle $G_1,G_2,G_3$,
   and be intertwined by some isomorphism $M\to N$. A cycling automorphism that stabilises $M$ and $N$ forces
   $9\mid|\operatorname{Aut}N|$ and $d(N)\ge4$.
4. **An order-512 sweep over every id** $1\le i\le2328$ of $Y=\mathrm{SmallGroup}(128,i)$, pruned by the lossless
   Lemma-2 filter: 47,836 built data sets, none of which gives three overgroups with equal invariant vectors (§4). The
   sweep is **complete except for 88 capped bases**, so it is not yet a proof that there is no witness of order 512.

## Changes from draft 1 (response to review_1)

| review item | action |
|---|---|
| 1. "symmetric sub-family remains open" is false | **Retracted.** Replaced by Theorem 6, which proves the reviewer's obstruction and the further restrictions, re-derived in full. |
| 2. "non-isomorphic data", completeness scope | Now reported as *built data sets*. The enumerator does not take orbits of $\varphi$ under relabellings that fix $\theta$, so distinct built data sets can give isomorphic triples. At $|P|=64$ there are 4 built data sets but 3 marked-triple orbits. Completeness is stated for nonabelian $Y$ only; abelian $Y$ are excluded by Theorem C (§1). |
| 3. inconsistent scope numbers | §4 gives one authoritative snapshot per log, with the exact last id, totals and cap list. The separate $\lvert C\rvert>4096$ cutoff was never triggered (§4). |
| 4. overstated prior failure mode | Corrected in §3: the order-2048 dihedral pullback of r1 has $M\cong N$ and fails only on fourth-power counts. |
| 5. Lemma 3(b) formulas, role of `GroupHomomorphismByImages` | Exact transformation formulas are given in Lemma 3(b). The role of the homomorphism test is stated precisely. |

Notation: as in `CONTEXT.md`. In Case 2, $D=M\cap N$, $P/D\cong C_4\times C_2^2$, $N/D\cong C_4$, $M/D\cong C_2^2$.
Conjugation is a right action, $x^g=g^{-1}xg$, and $\iota_g:x\mapsto x^g$. Maps compose left to right
($\alpha\beta$ means first $\alpha$, then $\beta$), as in GAP. For an automorphism $\alpha$ I write $m^\alpha=\alpha(m)$.

## 1. The amalgam parametrisation

**Data.** Let $Y$ be a finite 2-group with normal subgroups $D_a,D_b$ such that $Y/D_a\cong C_4$ and $Y/D_b\cong C_2^2$.
Let $\theta:D_b\to D_a$ be an isomorphism and $\varphi:Y\to\operatorname{Aut}(Y)$ a homomorphism such that

* (A1) $\varphi(d)=\iota_{\theta(d)}$ for all $d\in D_b$;
* (A2) $\theta(d)^{\varphi(m)}=\theta(d^m)$ for all $m\in Y$ and $d\in D_b$; equivalently $\varphi(m)(D_a)=D_a$ and
  $\varphi(m)|_{D_a}=\theta^{-1}\iota_m\theta$;
* (A3) $\varphi(m)$ induces the identity on $Y/D_a$, for all $m\in Y$.

Let $S=Y_M\ltimes_\varphi Y_N$. Here $Y_M,Y_N$ are two copies of $Y$, every element of $S$ is uniquely $mn$, and
$nm=m\,n^{\varphi(m)}$. Put $\delta(d)=d\,\theta(d)^{-1}$ for $d\in D_b\le Y_M$, and $\Delta=\delta(D_b)$.

**Lemma 1 (amalgam lemma).**
(a) $\delta$ is an injective homomorphism and $\Delta\trianglelefteq S$. Put $P=S/\Delta$, and let $\bar M,\bar N$ be the
images of $Y_M,Y_N$. Then $\bar M\cong Y\cong\bar N$, both are normal in $P$, and $P=\bar M\bar N$. Also
$\bar M\cap\bar N=\bar D$, the image of $D_b$, which equals the image of $D_a$. Finally $P/\bar N\cong C_2^2$,
$P/\bar M\cong C_4$, and $|P|=4|Y|$. So $(P,\bar M,\bar N)$ is a Case-2 configuration with $\bar M\cong\bar N$.
(b) Conversely, let $(P,M,N)$ be any Case-2 configuration with $M\cong N$. Fix a group $Y$ and isomorphisms
$\mu:Y\to M$, $\nu:Y\to N$. Put $D_a=\nu^{-1}(D)$, $D_b=\mu^{-1}(D)$, $\theta=\mu\nu^{-1}|_{D_b}$, and
$\varphi(m)=\nu\,\iota_{\mu(m)}\,\nu^{-1}$. These data satisfy (A1)–(A3), and $mn\mapsto\mu(m)\nu(n)$ induces an
isomorphism $S/\Delta\to P$ that carries $\bar M,\bar N$ to $M,N$.

*Proof.* (a) *Homomorphism.* By (A1), $x^{d'}=x^{\theta(d')}$ for $x\in Y_N$ and $d'\in D_b$. Hence
$$\delta(d)\delta(d')=d\,\theta(d)^{-1}d'\theta(d')^{-1}=dd'\,(\theta(d)^{-1})^{d'}\theta(d')^{-1}
=dd'\,\theta(d')^{-1}\theta(d)^{-1}\theta(d')\theta(d')^{-1}=dd'\,\theta(dd')^{-1}.$$
$\delta$ is injective because $S=Y_MY_N$ with $Y_M\cap Y_N=1$.
*Normality.* For $n\in Y_N$: $n^{\delta(d)}=(n^{d})^{\theta(d)^{-1}}=(n^{\theta(d)})^{\theta(d)^{-1}}=n$, by (A1). So
$Y_N$ centralises $\Delta$. For $m\in Y_M$: $\delta(d)^m=d^m\,(\theta(d)^{-1})^{\varphi(m)}=d^m\theta(d^m)^{-1}=\delta(d^m)$,
by (A2). Since $S=\langle Y_M,Y_N\rangle$, $\Delta\trianglelefteq S$.
*Embeddings.* $\Delta\cap Y_M=\Delta\cap Y_N=1$, because the $Y_N$-component of $\delta(d)$ is $\theta(d)^{-1}$, which
is trivial only if $d=1$. So $Y_M,Y_N$ embed in $P$.
*Normality of $\bar M,\bar N$.* $Y_N\trianglelefteq S$, hence $\bar N\trianglelefteq P$. For $m\in Y_M$ and $n\in Y_N$,
$m^n=m\,[m,n]$ with $[m,n]=(n^{-1})^{\varphi(m)}n$, which lies in $D_a$ by (A3). Modulo $\Delta$, every $a\in D_a\le Y_N$
equals $\theta^{-1}(a)\in D_b\le Y_M$. So $m^n\in\bar M$.
*Intersection.* If $m\equiv n\pmod\Delta$, then $mn^{-1}=d\theta(d)^{-1}$ for some $d\in D_b$. So
$d^{-1}m=\theta(d)^{-1}n\in Y_M\cap Y_N=1$, which gives $m=d\in D_b$. Conversely $D_b\equiv D_a$ modulo $\Delta$.
*Quotients.* $P/\bar N\cong S/Y_N\Delta=S/Y_ND_b\cong Y/D_b\cong C_2^2$. Likewise
$P/\bar M\cong S/Y_MD_a\cong Y/D_a\cong C_4$. Finally $|P|=|Y|^2/|D_b|=4|Y|$.

(b) $M,N\trianglelefteq P$. The semidirect product $M\ltimes N$, with $M$ acting by conjugation, maps onto $MN=P$ by
$(m,n)\mapsto mn$. This is a homomorphism because $(mn)(m'n')=mm'\,n^{m'}n'$ in both groups. Its kernel is
$\{(d,d^{-1}):d\in D\}$. Transporting along $\mu,\nu$ turns $M\ltimes N$ into $S$ and the kernel into $\Delta$.
(A1): for $d\in D_b$, $\varphi(d)=\nu\iota_{\mu(d)}\nu^{-1}=\iota_{\nu^{-1}\mu(d)}=\iota_{\theta(d)}$, because
$\mu(d)\in D\le N$.
(A2): for $d\in D_b$, $\theta(d)^{\varphi(m)}=\nu^{-1}\bigl(\mu(d)^{\mu(m)}\bigr)=\nu^{-1}\mu(d^m)=\theta(d^m)$.
(A3): $[N,M]\le D$ because $P/D$ is abelian, so conjugation by $\mu(m)$ is trivial on $N/D$. Hence $\varphi(m)$ is
trivial on $Y/D_a$. $\square$

**Lemma 2 (the kernel recurses).** In any Case-2 configuration with $M\cong N\cong Y$, the group $Y$ has normal
subgroups $D_a\cong D_b$ with $Y/D_a\cong C_4$ and $Y/D_b\cong C_2^2$.
*Proof.* Immediate from Lemma 1(b): $D_a\cong D\cong D_b$. $\square$

*Remark.* $(Y,D_a,D_b)$ again satisfies the kernel hypotheses of the problem, but there is no descended hypothesis
on the overgroups. If the induced pair is in Case 2 for $Y$, Lemma 2 can be iterated. Lemma 2 alone is not an
obstruction, since $C_4\times C_2^2$ satisfies it. It is, however, a cheap and **lossless** filter on $Y$, used in §4.

**Lemma 3 (equivalences used by the enumerator).**
(a) Replacing $(\mu,\nu)$ by $(\alpha\mu,\beta\nu)$ with $\alpha,\beta\in\operatorname{Aut}Y$ does not change
$(P,M,N)$. It replaces $D_b$ by $\alpha^{-1}(D_b)$ and $D_a$ by $\beta^{-1}(D_a)$. So $D_a$ and $D_b$ may be chosen
independently, each up to its $\operatorname{Aut}Y$-orbit.
(b) The new data are $\theta'=\alpha\theta\beta^{-1}$ and $\varphi'(m)=\beta\,\varphi(m^\alpha)\,\beta^{-1}$. Indeed
$\theta'=\alpha\mu\,\nu^{-1}\beta^{-1}$ and $\varphi'(m)=\beta\nu\,\iota_{\mu(\alpha(m))}\,\nu^{-1}\beta^{-1}$. Suppose $D_a,D_b$
are fixed, so $\alpha\in\operatorname{Stab}(D_b)$ and $\beta\in\operatorname{Stab}(D_a)$. Let $R_b$ and $R_a$ be the images
of these stabilisers in $\operatorname{Aut}D_b$ and $\operatorname{Aut}D_a$. Then $\theta$ may be replaced by any element of
$R_b\,\theta\,R_a$. Writing $\theta=\gamma\theta_0$ for a fixed isomorphism $\theta_0$ and $\gamma\in\operatorname{Aut}D_b$, it
suffices to take one $\gamma$ from each double coset in $R_b\backslash\operatorname{Aut}D_b/\theta_0R_a\theta_0^{-1}$.
(c) Fix $\theta$ and lifts $m_1,m_2\in Y$ of a basis of $Y/D_b$. Then $Y=\langle D_b,m_1,m_2\rangle$, so (A1)
determines $\varphi$ from $\beta_j=\varphi(m_j)$. By (A2) and (A3), $\beta_j$ lies in
$\{\beta\in T:\beta|_{D_a}=\theta^{-1}\iota_{m_j}\theta\}$, a coset of $C=\{\beta\in T:\beta|_{D_a}=\mathrm{id}\}$. Here
$T=\{\beta\in\operatorname{Stab}(D_a):\beta\equiv\mathrm{id}\text{ on }Y/D_a\}$. Also necessarily
$\beta_j^2=\iota_{\theta(m_j^2)}$ and $[\beta_1,\beta_2]=\iota_{\theta([m_1,m_2])}$, since $m_j^2,[m_1,m_2]\in D_b$.
*Proof.* (a), (b): substitute into the formulas of Lemma 1(b). (c): as stated. $\square$

**What the code checks.** `amalgam.g` takes $D_a$ and $D_b$ as orbit representatives, then the $\theta$ double-coset
representatives, then all pairs $(\beta_1,\beta_2)$ in the two cosets of $C$ that satisfy the square and commutator
conditions of (c). For each candidate pair, `GroupHomomorphismByImages` is applied to the generator assignment
$d\mapsto\iota_{\theta(d)}$ (for generators $d$ of $D_b$) and $m_j\mapsto\beta_j$. It returns `fail` unless this
assignment extends to a homomorphism $\varphi$. Once it extends, (A1) holds on generators of $D_b$ and hence on $D_b$.
(A2) and (A3) hold on the generating set by the choice of the cosets ($\varphi(d)=\iota_{\theta(d)}$ satisfies them
because $\iota_d$ is trivial on the abelian quotient $Y/D_a$), and hence on all of $Y$, since both conditions are
closed under products. So (A1)–(A3) follow from the homomorphism test **together with** the constraints imposed on
the images. As a further independent check, the code verifies $|\Delta|=|D_b|$ for the normal closure of $\delta(D_b)$.

The script then discards built data sets excluded by Theorem B ($|P'|=|Y'|$, i.e. $M'=P'$) or Theorem C
($D\le Z(P)$). For the survivors it compares the invariant vector [abelian invariants, $|G'|$, $|Z(G)|$, exponent,
multiset of (element order, class size)] of $G_1,G_2,G_3$. It calls `IdGroup` if all three agree and $|G_i|\le256$.

**Scope.** The enumeration loses no witness for a given $Y$ provided that (i) $Y$ is nonabelian, (ii) neither cap is
hit (at most 40 $\theta$-representatives per $(D_a,D_b)$, at most 40 valid $\varphi$ per $\theta$), and (iii) $|C|\le4096$.
Condition (i) is harmless: if $Y$ is abelian then $M$ and $N$ are abelian, which Theorem C excludes in a witness.
Built data sets are *not* reduced modulo the relabellings in Lemma 3(b) that fix $\theta$, so distinct built data
sets can give isomorphic marked triples. For example, at $|P|=64$ the code builds 4 data sets, and the only ambient
group $\mathrm{SmallGroup}(64,111)$ has exactly 3 automorphism orbits of eligible ordered pairs (sizes 8, 4, 4;
`verify_r2_symmetry.out`).

## 2. Validation against brute force (Lemma 5, computational)

**Lemma 5.** For $n\in\{32,64,128\}$, take the set of $i$ such that some data set over some nonabelian $Y$ of order
$n/4$ builds $P\cong\mathrm{SmallGroup}(n,i)$. It equals the set of $i$ such that $\mathrm{SmallGroup}(n,i)$ has a
Case-2 pair $(M,N)$ with $M\cong N$ nonabelian. The second set comes from direct enumeration of $N\supseteq\Phi(P)$
and of the $C_4$-kernels $M$, with an `IdGroup` test.

| $n$ | amalgam $P$ | brute-force $P$ | equal |
|---|---|---|---|
| 32 | $\emptyset$ | $\emptyset$ | yes |
| 64 | {111} | {111} | yes |
| 128 | 49 ids: 302–306, 462, 463, 465, 466, 468–471, 473–475, 486, 489, 531, 543, 545, 551, 555, 556, 559, 560, 630, 631, 696, 841, 842, 1000, 1001, 1005, 1006, 1018, 1020, 1021, 1023, 1044, 1045, 1047, 1048, 1074, 1076, 1077, 1603, 1605, 1647 | the same 49 | yes |

The scripts are `validate.g` → `validate.out` and `validate128.g` → `validate128.out`. No cap was hit. The reviewer's
independent `verify_r2_yes.g` re-derived the order-$\le64$ pair sets by direct normal-subgroup enumeration. For one
marked pair in each of the 49 positive order-128 groups, it reconstructed the amalgam from actual conjugation, both
before and after relabelling, and checked all IDs. The comparison is at the granularity of **ambient isomorphism
types**, not of marked-triple orbits.

## 3. Symmetric constructions: an obstruction (retracting draft 1 §3)

Draft 1 proposed a "symmetric sub-family": one automorphism $\sigma$ of $Y$, applied to both copies, that commutes
with $\theta$, normalises $D_a,D_b$ and cycles the three lines of $Y/D_b$. Such a $\sigma$ induces an automorphism of
$P$ that cycles $G_1,G_2,G_3$. Draft 1 called this family open. **That was wrong.** The family is empty (Theorem 6(a)).

Draft 1 also said that earlier families "failed at $M\cong N$". That was overstated. The order-2048 pullback with a
dihedral factor in `r1_yes/review_2.md` has $M\cong N$. It fails because of fourth-power counts $[512,256,256]$,
despite equal involution counts.

**Lemma 6.0 (fixed points of 3-automorphisms).** Let $X$ be a finite 2-group, $\tau\in\operatorname{Aut}X$ of 3-power
order, and $E\trianglelefteq X$ with $\tau(E)=E$. Then $|C_X(\tau)|=f\cdot|C_E(\tau)|$, where $f$ is the number of
cosets of $E$ fixed (as sets) by $\tau$.
*Proof.* If a coset $xE$ is not $\tau$-stable, it contains no fixed point. If it is $\tau$-stable, $\langle\tau\rangle$
permutes its $|E|$ elements. Every non-trivial orbit has length divisible by 3, and $3\nmid|E|$, so there is a fixed
point $y$. Then $ye$ is fixed iff $e^\tau=e$, so the fixed points in $xE$ form $y\,C_E(\tau)$. $\square$

**Theorem 6.** Let $(P,M,N)$ be a Case-2 configuration with $M\cong N$, and let $\tau\in\operatorname{Aut}P$ have 3-power
order, with $\tau(M)=M$, $\tau(N)=N$, and $\tau$ permuting $G_1,G_2,G_3$ cyclically.

(a) $C_M(\tau)=C_D(\tau)$ and $|C_N(\tau)|=4|C_D(\tau)|$. In particular there is no isomorphism $\psi:M\to N$ with
$\psi\circ\tau|_M=\tau|_N\circ\psi$. Hence the diagonal symmetric sub-family of draft 1 is empty.

(b) If $P$ is a witness (so $G_1\cong G_2\cong G_3$), then $\tau|_N\ne\mathrm{id}$ and $\tau|_D\ne\mathrm{id}$.

(c) If $P$ is a witness, the Sylow 3-subgroup of $\operatorname{Aut}N$ has order at least 9. Consequently $d(N)\ge4$.

*Proof.* $\tau$ acts on $P/N\cong C_2^2$ as an element of $\mathrm{GL}_2(2)\cong S_3$ that cycles the three lines, so it
has order 3 there and fixes only $0$. $\tau$ acts on $P/M\cong C_4$ trivially, because $|\operatorname{Aut}C_4|=2$ and
$\tau$ has 3-power order. $D=M\cap N$ is $\tau$-stable. The isomorphisms $M/D\cong MN/N=P/N$ and $N/D\cong P/M$ are
$\tau$-equivariant.

(a) Apply Lemma 6.0 with $E=D$. In $M/D$ only the trivial coset is fixed, so $|C_M(\tau)|=|C_D(\tau)|$, and
$C_D(\tau)\le C_M(\tau)$ gives equality. In $N/D$ all 4 cosets are fixed, so $|C_N(\tau)|=4|C_D(\tau)|$. An
intertwining $\psi$ would map $C_M(\tau)$ onto $C_N(\tau)$, which is impossible.
In the diagonal construction, $\sigma$ on both copies preserves $\Delta$ (it commutes with $\theta$ and intertwines
$\varphi$), so it induces an automorphism $\hat\sigma$ of $P$ that stabilises $\bar M,\bar N$ and cycles the $G_i$.
Write $|\hat\sigma|=3^su$ with $3\nmid u$, and put $\tau=\hat\sigma^u$. Then $\tau$ has 3-power order and still cycles the
$G_i$, since a 3-cycle raised to a power prime to 3 is again a 3-cycle. Under the identifications
$Y\cong\bar M$ and $Y\cong\bar N$, $\tau$ restricts to the same automorphism $\sigma^u$ on both, so the identity of $Y$
intertwines the two restrictions. That contradicts the first part.

(b) Suppose $\tau$ fixes $N$ pointwise. Then $\tau^3$ is trivial on $P/N$ and fixes $N$ pointwise. By Lemma 6.0 with
$E=N$, every coset of $N$ is $\tau^3$-stable and the fixed points in it form a coset of $C_N(\tau^3)=N$. So
$\tau^3=1$. Take $a\in P\setminus N$, and put $x=a^{-1}a^\tau$ and $y=x^\tau$. For $n\in N$ we have $n^a\in N$, so
$n^a=(n^a)^\tau=(n^\tau)^{a^\tau}=n^{a^\tau}$. Hence $x$ centralises $N$, and so does $y$. In $P/N$ (written
additively) $\bar x=(\tau-1)\bar a\ne0$, since $\tau$ has no non-zero fixed vector, and $\bar y=\tau\bar x\ne\bar x$.
So $P=N\langle x,y\rangle$. Telescoping gives $x\,x^\tau x^{\tau^2}=a^{-1}a^{\tau^3}=1$, so $x^{\tau^2}=(xy)^{-1}$.
Let $s=x^2$. Then $s\in N$ (as $P/N$ is elementary abelian) and $s$ centralises $N$, so $s\in Z(N)$. Since $\tau$
fixes $N$, $y^2=s^\tau=s$, and $s$ commutes with $x$ and $y$. Also $(xy)^2=\bigl((x^2)^{\tau^2}\bigr)^{-1}=s^{-1}$.
The commutator $c=[y,x]$ lies in $N$, because $P/N$ is abelian, and it commutes with $x,y$. From $yx=xyc$ we get
$(xy)^2=x^2y^2c$, so $c=s^{-3}$. Further $c^2=[y,x]^2=[y,x^2]=[y,s]=1$, using that $c$ commutes with $x$. So $s^6=1$,
hence $s^2=1$ and $c=s$.
* If $s=1$, then $\langle x,y\rangle\cong C_2^2$ meets $N$ trivially and centralises it, so $P=N\times C_2^2$ and
  $P'=N'$. This contradicts Theorem B ($|N'|<|P'|$).
* If $s\ne1$, then $\langle x,y\rangle\cong Q_8$ (with $x^2=y^2=[y,x]=s$ of order 2), meets $N$ in $\langle s\rangle$
  and centralises $N$. So $P\cong(Q_8\times N)/\langle(z_{Q},s)\rangle$ is the central product, with designated kernel
  $N$. `r1_yes/review_2.md` ("Additional construction: a quaternion central factor") proves that in this group no
  surjection $P\to C_4$ has kernel isomorphic to $N$. This contradicts $M\cong N$. (Note that this case also gives
  $P'=N'\langle s\rangle$, so Theorem B alone already kills it when $s\in N'$.)

Now suppose $\tau$ fixes $D$ pointwise. $\tau$ fixes every coset of $D$ in $N$, since it is trivial on $N/D$. By
Lemma 6.0 the fixed points in each coset form a coset of $C_D(\tau)=D$. So $\tau$ fixes $N$ pointwise, which was just
excluded.

(c) Fix isomorphisms $\mu:Y\to M$ and $\nu:Y\to N$, and transport: $a=\mu\,\tau|_M\,\mu^{-1}$ and
$b=\nu\,\tau|_N\,\nu^{-1}$ in $\operatorname{Aut}Y$, both of 3-power order. $b\ne1$ by (b), and $a\ne1$ because $\tau$
acts non-trivially on $M/D$. If $|\operatorname{Aut}Y|_3=1$ this is already impossible. If $|\operatorname{Aut}Y|_3=3$, then
$\langle a\rangle$ and $\langle b\rangle$ are Sylow 3-subgroups, so $\langle b\rangle=\gamma^{-1}\langle a\rangle\gamma$ for some
$\gamma\in\operatorname{Aut}Y$ (Sylow's theorem). Thus $b=\gamma^{-1}a^{\pm1}\gamma$ and $|C_Y(b)|=|C_Y(a)|$, which means
$|C_N(\tau)|=|C_M(\tau)|$. This contradicts (a). Hence $9\mid|\operatorname{Aut}Y|$.

For the rank bound, let $d=d(Y)$ and let $K_0$ be the kernel of $\operatorname{Aut}Y\to\operatorname{Aut}(Y/\Phi(Y))
\cong\mathrm{GL}_d(2)$. By Burnside's theorem (D. Gorenstein, *Finite Groups*, Harper & Row 1968, Theorem 5.1.4), an
automorphism of odd order of a 2-group that acts trivially on $Y/\Phi(Y)$ is trivial. So $K_0$ has no element of odd
prime order, and by Cauchy $K_0$ is a 2-group. Hence $|\operatorname{Aut}Y|_3$ divides $|\mathrm{GL}_d(2)|_3$. Since
$|\mathrm{GL}_1(2)|=1$, $|\mathrm{GL}_2(2)|=6$ and $|\mathrm{GL}_3(2)|=168$, the bound $9\mid|\operatorname{Aut}Y|$ forces
$d\ge4$. $\square$

**Scope of Theorem 6.** It covers every construction in which one automorphism of $P$ stabilises both kernels and
cycles the overgroups. This includes amalgams in which *different* automorphisms $\sigma_M,\sigma_N$ of $Y$ act on the
two copies (as long as they respect $\Delta$). Such constructions are not excluded, but they need $Y$ with
$d(Y)\ge4$, $9\mid|\operatorname{Aut}Y|$, and restrictions $\tau|_M,\tau|_N$ in different conjugacy classes of
$\operatorname{Aut}Y$, with fixed-subgroup orders in ratio $1:4$. Theorem 6 says nothing about witnesses whose
overgroups are abstractly isomorphic without any cycling automorphism of $P$, or whose cycling automorphisms move
$M$.

The verifications of the reviewer (`verify_r2_symmetry.g` → `verify_r2_symmetry.out`) confirm the pointwise
classification on six product controls of orders 16–256, and the diagonal fixed-point ratio 4 on the quotient axes
of $C_4\times C_2^2$.

## 4. Order-512 sweep (partial, no witness)

**Round-1 runs** (`run128_0.g`, `run128_1.g`, `run128_2.g`; note that `run128_0` handles $i\equiv1$, `run128_1`
handles $i\equiv2$, and `run128_2` handles $i\equiv0\pmod3$). Final log state (the logs stopped growing at 16:55):

| log | ids | processed through | built | Thm B | Thm C | equal invariants | capped $Y$ |
|---|---|---|---|---|---|---|---|
| `run128_0.out` | $\equiv1$ | 544 | 5468 | 76 | 0 | 0 | 295, 457, 460, 466, 481, 499, 511, 517, 529 |
| `run128_1.out` | $\equiv2$ | 1001 | 4540 | 216 | 0 | 0 | 296, 299, 461, 476, 539, 563, 890, 998, 1001 |
| `run128_2.out` | $\equiv0$ | 531 | 5192 | 112 | 0 | 0 | 12, 165, 459, 477, 480, 498, 513, 516, 531 |

"Processed through" is the last id with a logged build. Ids after it, up to the restart point, were rerun in
round 2, so no id is lost.

**Round-2 continuation** (`cont512_*.g` → `cont512_*.out`). These runs add the Lemma-2 prefilter: a nonabelian $Y$
is skipped iff no $C_4$-kernel of $Y$ has the same `IdGroup` (order 32) as a $C_2^2$-kernel. By Lemma 2 this loses
nothing. Each run stops starting new $Y$ after 470 s of wall-clock time (`cont512_a`, `_b`, `_c`, `_a2`, `_c2`) or 400 s
(`_b2`, `_a3`, `_b3`, `_b4`, `_c3`). One run
(`cont512_b`) overran to about 12.5 min, because its last base $Y=\mathrm{SmallGroup}(128,1649)$ alone produced
3432 builds.

| log | ids (all in the stated residue class) | Lemma-2 skipped | built | Thm B | Thm C | equal invariants | capped $Y$ |
|---|---|---|---|---|---|---|---|
| `cont512_a` | $\equiv1$, 547–1042 | 128 | 4720 | 178 | 0 | 0 | 571, 574, 838, 889, 1000, 1009, 1012, 1015, 1018, 1021, 1024, 1042 |
| `cont512_a2` | $\equiv1$, 1045–2038 | 305 | 3736 | 208 | 0 | 0 | 1603, 1609, 1639 |
| `cont512_a3` | $\equiv1$, 2041–2326 | 91 | 792 | 20 | 0 | 0 | 2137, 2152, 2155, 2158, 2302 |
| `cont512_b` | $\equiv2$, 1004–1649 | 193 | 6416 | 162 | 0 | 0 | 1010, 1013, 1016, 1019, 1040, 1604, 1613, 1619, 1622, 1625, 1634, 1640, 1646, 1649 |
| `cont512_b2` | $\equiv2$, 1652 only | 0 | 7168 | 616 | 0 | 0 | 1652 |
| `cont512_b3` | $\equiv2$, 1655–1988 | 101 | 196 | 160 | 0 | 0 | — |
| `cont512_b4` | $\equiv2$, 1991–2327 | 107 | 388 | 16 | 0 | 0 | 2153 |
| `cont512_c` | $\equiv0$, 534–1635 | 318 | 4972 | 206 | 0 | 0 | 540, 549, 843, 888, 999, 1002, 1011, 1014, 1017, 1020, 1023, 1026, 1041, 1047, 1602, 1608, 1614, 1623, 1626, 1635 |
| `cont512_c2` | $\equiv0$, 1638–2151 | 153 | 4048 | 138 | 0 | 0 | 1641, 1650, 2151 |
| `cont512_c3` | $\equiv0$, 2154–2328 | 52 | 200 | 18 | 0 | 0 | 2154, 2157 |
| **round 2 total** | | 1448 | 32636 | 1722 | 0 | 0 | 61 ids |

Each range ends at its `lastDone`. The successor run starts at the next id of the class, so together with the round-1
runs **every id $1\le i\le2328$ was processed**: abelian $Y$ are skipped, Lemma-2-failing $Y$ are skipped, and all
other $Y$ are searched. `cont512_b2` hit its time guard right after $Y=1652$, which alone took about 15 minutes and
exceeded the 10-minute budget; `cont512_b3` therefore restarts at 1655, and it records `CHECK1652 lemma2pass=true`,
confirming that 1652 was the base being processed.

**Totals, both rounds.** 47,836 built data sets over $Y$ of order 128 ($|P|=512$), 2,126 excluded by Theorem B,
0 by Theorem C, 0 with three equal invariant vectors, 0 witnesses. Capped (hence incompletely searched) bases: 27 in
round 1 and 61 in round 2, so 88 ids in total.

**$|C|$ cutoff.** The code prints `#  |C| too big` whenever it skips a pair for $|C|>4096$. No log contains that line,
and every summary record has `bigC := 0`. No `build fail`, `INVEQ` or `WITNESS` line occurs in any log.

**Observed (not proved).** For every built data set that survives Theorems B and C, at least one of the five
invariants separates two of the $G_i$. No built data set has $D\le Z(P)$, so the Theorem C filter never fired.

**Coverage that remains for a complete order-512 result.** Only the uncapped rerun of the 88 capped $Y$ listed in
the two tables. By Theorem 4, Case 1 needs no search.
The independent exhaustive SmallGroups search at order 512 (CONTEXT: about half done) is a separate, complementary
check.

**Candidates.** `cand_amalgam_128_129.g` (first build over $Y=\mathrm{SmallGroup}(128,129)$) gets evaluator score
**20**, because it has class 2 and $d(P)=3$, which obstruction (C) excludes. The overgroups are
$\mathrm{SmallGroup}(256,320)$, $(256,6628)$ and $(256,318)$, with involution-or-identity counts $(4,8,4)$
(reviewer's `verify_r2_candidate.out`). The reviewer's `cand_review_amalgam_128_1647.g` (class 3, rank 5, $D$
non-central, $|M'|=|N'|=4<|P'|=8$) gets score $340/7\approx48.57$. It fails because the $P/N$-action on $N^{ab}$ has
kernel of index 2 rather than being faithful, and because its involution counts are $(16,32,16)$. Its overgroups are
$(256,14172)$, $(256,53099)$ and $(256,14172)$: two of them are isomorphic, the third is not.

## 5. Summary: proved, verified, missing

**Proved.** Lemma 1 (Case 2 ⟺ amalgam data), Lemma 2 (the kernel condition on $Y$; lossless filter), Lemma 3 (the
enumerator's reductions are lossless, with exact transformation formulas), and Theorem 6 (no 3-power-order
automorphism that stabilises $M,N$ and cycles the $G_i$ can be intertwined by an isomorphism $M\cong N$; in a
witness such an automorphism is non-trivial on $D$, and it needs $9\mid|\operatorname{Aut}N|$ and $d(N)\ge4$).
Theorem 6(b) uses the quaternion-central-product exclusion of `r1_yes/review_2.md`.

**Verified computationally.** Lemma 5 (amalgam and brute force agree at orders 32, 64, 128 at ambient-type
granularity), and the partial order-512 sweep of §4 (no witness, and no built data set with three equal invariant
vectors).

**Missing.** A witness. Completion of the order-512 sweep (an uncapped rerun of the 88 capped $Y$; every other id is
done). Any search at
order 1024 or more: the amalgam then needs $Y$ of order 256, prefiltered by Lemma 2, and `IdGroup` no longer
certifies $G_i$ of order 512, so `IsomorphismGroups` must run under a timeout.

**What would close the gap (YES).** An amalgam with $G_1\cong G_2\cong G_3$. Theorem 6 says where *not* to look for
a symmetric one. A cycling construction needs asymmetric restrictions with fixed-subgroup ratio $1:4$ and
$d(N)\ge4$. A non-cycling construction would need an "accidental" isomorphism of the three overgroups.
