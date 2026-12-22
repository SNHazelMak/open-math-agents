# O8: 3-group Aut-cycles whose minimum order is 3^8. Small central quotients are excluded and the rest reduced to a finite list

## Claim

Let $G_0,G_1,\dots$ with $G_{i+1}\cong\operatorname{Aut}(G_i)$ be a
**nonconstant periodic** sequence of finite 3-groups. Suppose some
member has order $3^8$. By P3 this is then the minimum order on the
orbit. Then there is a member $P$ with the following properties.
Write $Z=Z(P)$, $I=P/Z\cong\operatorname{Inn}P$, $|I|=3^m$,
$|Z|=3^n$ and $W=I/I'$.

1. $|\operatorname{Aut}P|=3^8$ and $\exp Z\ge 9$.
2. $m\in\{6,7\}$. Equivalently, **no member $P$ of the orbit with
   $|\operatorname{Aut}P|=3^8$ has $|P:Z(P)|\le 3^5$**.
3. If $m=6$, then $I\cong\mathrm{SmallGroup}(729,i)$ with $i\ge 178$,
   and $(i,Z)$ is one of the explicitly listed residual pairs
   (file `O8_residual.txt`; see "Computational checks").
4. If $m=7$, then $\operatorname{Out}P\cong C_3$ and every
   automorphism of $P$ fixes $Z$ pointwise. Put
   $u=\log_3|Z(I)|$ and $h=\log_3|\operatorname{Hom}(W,Z)|$. Then:
   - $\exp W\ge\exp Z$;
   - $h\in\{u,u+1\}$;
   - if $h=u$, then $Z(I)\cong\operatorname{Hom}(W,Z)$;
   - if $h=u+1$, then $\exp(Z(I)\cap\Phi(I))\ge\exp Z$.

   Moreover $(I,Z)$ is one of the 488 pairs listed as `CAND` in
   `O8_cheap7.out`, minus those excluded in `O8_s2_7*.out`. The
   remaining ones are listed in `O8_residual.txt`.

In particular the three equality/near-equality configurations that
survive the counting inequality at $m\le6$, id $\le177$ are
impossible. These are

* $(I,Z)=(\mathrm{SmallGroup}(243,26),C_{27})$,
* $(\mathrm{SmallGroup}(243,28),C_{27})$,
* $(\mathrm{SmallGroup}(729,87),C_9)$.

**Status: partial.** Items 1, 2 and 4 (structural part) are fully
proved, as is item 3 for $i\le177$. The finite residual lists in items
3 and 4 were not exhausted within the computing budget. Every listed
residual pair must still be killed by the same mechanical test
(F5)–(F7) plus the pushout test. Doing so would prove the $3^9$ bound.

## Proof

Logarithms are to base 3. We use the setting and notation of
P3 (`../g14/P3_gen.md`, §1–§2), P2 (`../g13/P2_gen.md`) and
P4 (`../g15/P4_rev.md`).

**Choice of $P$.** By P3 every member has order $\ge3^8$. So $3^8$ is
the minimum order on the orbit. Following P3 §1:

* If orders vary, take an edge $P\to A=\operatorname{Aut}P$ entering
  the minimum from above. Then $|A|=3^8<|P|$ and $o<n$.
* If orders are constant, take $P$ with the largest centre. Then
  $|A|=|P|=3^8$ and $o=n$.

Here $o=\log|A:\operatorname{Inn}P|$. In both cases P3 §1 and
P2 part C give class $\ge3$, so $I$ is nonabelian and $m\ge3$. The
centre exponent is $3^e$ with $e$ constant on the orbit. If $e=1$,
P3 gives every member order $\ge3^{11}$, which is impossible. So
$e\ge2$, which is item 1.

The centre-fixing Gaschütz theorem (Webb; Fernández-Alcober–
Thillaisundaram, Thm 3.3) gives $o\ge1$. Moreover, if $o=1$ every
automorphism fixes $Z$ pointwise. Hence

$$m=8-o\le7,\qquad m+n\ge8 .$$

$P$ has no nontrivial abelian direct factor: inverting a cyclic direct
factor would give an automorphism of order 2 (P3 §2).

**Filters.** Let $v=m-u$. Let $T$ be the group of automorphisms
inducing the identity on $I$, with $t=\log|T|$, and let
$X\le T$ be the subgroup that also fixes $Z$.

* **(F0)** $3\le m\le7$, $n\ge 8-m$, $\exp Z\ge9$, and $n\le6$.
  The last follows from $v\ge2$ and $v+t\le8$, $t\ge n$.
* **(F1)** $v+t_0\le 8$. Here $t_0=\log|\operatorname{Hom}(U',Z)|$
  and $U'$ is $W$ with its largest cyclic factor raised to $\exp Z$.
  Justification: $|\operatorname{Inn}P\cdot T|=3^{v+t}$ because
  $T\cap\operatorname{Inn}P=Z(I)$ (P3 (2)). Also
  $t=\log|\operatorname{Hom}(U,Z)|$ with $U=P/P'$, and $U$ maps onto
  $W$ with $\exp U\ge\exp Z$ (P3 (1)). Hence $t\ge t_0$, as in
  P4 Step 1.
* **(F2)** The map $b\mapsto(g\mapsto[\tilde b,g])$ embeds
  $Z(I)=Z_2(P)/Z$ in $\operatorname{Hom}(W,Z)$ (P2 (A)). So the
  invariants of $Z(I)$ embed termwise in those of
  $\operatorname{Hom}(W,Z)=\bigoplus C_{\gcd(w_i,z_j)}$.
* **(F3)** $h<n+u$ (P2 (A1), as used in P4).
* **(F4)–(F8)** for $m=7$ (so $o=1$) are proved below.
* **(F5)** $\exp M(I)\ge\exp Z(I)$, where $M(I)$ is the Schur
  multiplier.
* **(F6)** $|\operatorname{Aut}I|\,|\operatorname{Aut}Z|<3^8\,|\operatorname{Hom}(M(I),Z)|$.
* **(F7)** $|\operatorname{Aut}I|\,|\operatorname{Aut}Z|\le3^8R$.

In (F7), $R$ is the number of good $\chi:M(I)\to Z$. Fix a Schur cover
$C\to I$ with kernel $K\cong M(I)$ and a generating set of $C$. Then
$\chi$ is good if $b\mapsto(\chi([\tilde b,g]))_g$ is injective on
$\Omega_1Z(I)$.

(F5)–(F7) are P3 §5 verbatim with 2 replaced by $p=3$. The proof of
inequality (3) there is prime-independent: Hopf's formula, the count
of relation maps, and the orbit of markings, whose kernel is $X$ by
P2. "Order-two $b$" becomes "order-$p$ $b$". Testing on $\Omega_1Z(I)$
is equivalent to testing every order-$p$ element, since
$b\mapsto(\chi[\tilde b,g])_g$ is a homomorphism. The zero map is not
good, which gives (F6).

$R$ is computed exactly by Möbius inversion over the subspace lattice
of $\Omega_1Z(I)\cong\mathbb F_3^k$. For a subspace $E$, the $\chi$
killing all $[\tilde b,g]$ with $b\in E$ are
$\operatorname{Hom}(K/K_E,Z)$, and
$\mu(0,E)=(-1)^j3^{\binom j2}$ with $j=\dim E$. The code is
`GoodCountP` in `O8_core.g`. A brute-force cross-check
(`GoodBruteP`) was used in earlier rounds on the same formula.

**Proof of (F4)–(F8) when $m=7$.** Here $o=1$, so $T=X$, and by P2
$X\cong\operatorname{Hom}(W,Z)$ is abelian. P3 §2 then gives
$\exp W\ge\exp Z$ (F4).

Next, $X$ centralises $\operatorname{Inn}P$. For $\alpha\in X$ write
$\alpha(g)=gf(g)$ with $f(g)\in Z$. Then
$\alpha\iota_g\alpha^{-1}=\iota_{\alpha(g)}=\iota_{gf(g)}=\iota_g$.
Since $X\cap\operatorname{Inn}P\cong Z(I)$, we get
$|\operatorname{Inn}P\cdot X|=3^{7+h-u}\le3^8$. By (F2), $h\ge u$.
So $h\in\{u,u+1\}$ (F8a). If $h=u$, the embedding of (F2) is between
groups of equal order, so $Z(I)\cong\operatorname{Hom}(W,Z)$ (N2b).

If $h=u+1$, then $A=\operatorname{Inn}P\cdot X$ is a product of two
normal subgroups that centralise each other. So
$\Phi(A)=A^3A'=\Phi(\operatorname{Inn}P)\,X^3$, by the Burnside basis
theorem applied modulo $\Phi(\operatorname{Inn}P)X^3$, where the
image of $A$ is elementary abelian.

Every $\zeta\in Z(A)$ commutes with $\operatorname{Inn}P$, so it acts
trivially on $I$. It fixes $Z$ pointwise since $o=1$, so $Z(A)\le X$.
Write $\zeta=\iota_y\xi^3\in Z(A)\cap\Phi(A)$ with
$\iota_y\in\Phi(\operatorname{Inn}P)$ and $\xi\in X$. Then
$\iota_y\in X\cap\operatorname{Inn}P\cap\Phi(\operatorname{Inn}P)$,
which corresponds to $Z(I)\cap\Phi(I)$. Also
$\exp X^3\le\exp Z/3$. P3 gives $\exp(Z(A)\cap\Phi(A))=3^e=\exp Z$,
since $A$ is a member of the orbit. Therefore
$\exp(Z(I)\cap\Phi(I))\ge\exp Z$ (N2a). This proves the structural
part of item 4. $\square$

**Lemma E (equality case).** Suppose that for a pair $(I,Z)$ equality
$|\operatorname{Aut}I||\operatorname{Aut}Z|=3^8R$ holds in (F7). Then
for every good $\chi$, the pushout
$E_\chi=(C\times Z)/\{(k,\chi(k)^{-1}):k\in K\}$ is isomorphic to $P$.
In particular $|\operatorname{Aut}E_\chi|=3^8$.

*Proof.* In the proof of P3 (3), the marked central extensions of
$I$ by $Z$ with $Z$ equal to the whole centre form at most
$R\,|\operatorname{Hom}(W,Z)|$ classes, all with good restriction.
The orbit of $P$'s markings has exactly
$|\operatorname{Aut}I||\operatorname{Aut}Z||X|/|A|=R|X|$ elements.
So under equality the orbit of $P$ contains every marked extension
whose relation map restricts to a good $\chi$ on $K$.

$E_\chi$ is a central extension of $I$ by $Z$ (marked), and its
restricted relation map is $\chi$. Also $Z(E_\chi)=Z$: a central
element outside $Z$ would map to $b\in Z(I)$, and some power of it
of order $p$ would contradict goodness. Hence $E_\chi\cong P$.
$\square$

**Exclusion of the three survivors.**

* $(243,26)$ with $C_{27}$ ($R=24$, equality $157464=3^8\cdot24$).
  The 24 pushouts have $|\operatorname{Aut}|\in\{78732,354294,708588\}$.
  None of these is $3^8$, which contradicts Lemma E.
* $(729,87)$ with $C_9$ ($R=12$, equality $78732=3^8\cdot12$).
  The 12 pushouts have $|\operatorname{Aut}|\in\{3^{11},3^{12},1062882\}$,
  again contradicting Lemma E.
* $(243,28)$ with $C_{27}$ ($R=6$, $s=26244<3^8\cdot6$). Here $Z$ is
  cyclic, $p$ is odd and $|P:Z|=3^5$. Ban–Zhang–Yu, Thm 1 (cited in
  P3) gives $3|P|$ or $2|P|$ dividing $|A|$. Since $|P|\ge3^8$ and
  $|A|=3^8$, this is impossible.

This proves item 2 ($m\le5$ leaves nothing) and item 3 for
$i\le177$. Items 3 and 4 then hold by construction of the residual
list: every pair not listed was killed by one of (F0)–(F7), each proved
above. $\square$

## Computational checks

All runs use GAP 4.16.1 with SmallGroups. The scripts are in this
directory and the core library is `O8_core.g`.

* `O8_check1.g` → `O8_check1.out`: full pipeline (F0)–(F7) for
  $m=3,4,5$ (all ids) and $m=6$, ids 1–116.
  - m=3: 0 survivors.
  - m=4: 15 cheap pairs, 0 survivors.
  - m=5: 91 cheap pairs, 2 survivors ((243,26),(243,28) with $C_{27}$).
  - m=6 (partial run): survivor (729,87) with $C_9$.
* `O8_check6b.g` → `O8_check6b.out`: m=6, ids 117–178. No survivors.
  For id 178 only $Z=C_9$ was finished before the time limit, so 178
  stays in the residual list for other $Z$.
* `O8_push1.g` (uses `O8_pushout.g`) → `O8_push1.out`: the pushouts of
  Lemma E. Results are as quoted above.
* `O8_cheap.g`, `O8_cheap7.g` → `O8_cheap7.out`: filters (F0)–(F4),
  (F8a), (N2a), (N2b) for m=7, all 9310 ids. 9295 are nonabelian and
  488 candidate pairs remain.
* `O8_cheap6.g` → `O8_cheap6.out`: cheap filters for m=6, ids 179–504.
  320 are nonabelian and 240 candidate pairs remain.
* `O8_stage2.g`, drivers `O8_s2_6.g`, `O8_s2_70.g`, `O8_s2_71.g`,
  `O8_s2_72.g` → `.out`: (F5)–(F7) on the candidate pairs, one `S2`
  line per pair. Runs were killed at 15 min each, on a heavily shared
  machine at roughly 10–25 s per multiplier.
* `O8_residual.txt`: the untested or surviving pairs (see summary
  below).
* `O8_check7a/b/c.*`: superseded and too slow; ignore them.

**Stage-2 summary (as run):**

* 52 of the 728 cheap candidate pairs were decided, and all 52 were
  killed: 39 by (F5) and 13 by (F6).
* Breakdown: m=7, 51 of 488 decided; m=6, 1 of 240 decided. The m=6
  job stalled on $\operatorname{Aut}(\mathrm{SmallGroup}(729,180))$
  in the shared-load conditions.
* No stage-2 survivor and no UNDECIDED pair occurred.
* `O8_residual.txt` therefore lists 676 pairs (239 with $m=6$, 437
  with $m=7$), plus $\mathrm{SmallGroup}(729,178)$ with $Z\ne C_9$.

## Relevance

By S1 (`../g15/S1_gen.md`), below order 18432 every member of a
nonconstant periodic orbit is a 2-group or a 3-group of order
$3^8=6561$. This claim cuts the 3-group frontier at $3^8$ down to:

* source configurations with $|P:Z(P)|\in\{3^6,3^7\}$;
* the explicit finite residual list for those, in which every pair
  satisfies strong structural constraints (item 4).

There is no candidate with a small central quotient, and the only
counting-equality survivors were refuted by explicit pushouts.
Finishing the residual list is a mechanical computation of the same
kind: (F5)–(F7), plus Lemma E for any equality survivor. That would
give the bound $3^9$ for 3-group cycles. With S1, members below 18432
would then all be 2-groups.
