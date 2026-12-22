# O3 — Prime-centre 2-cycles

## Claim

**Theorem.** Let \(K\) and \(L\) be finite groups with \(\operatorname{Aut}(K)\cong L\), \(\operatorname{Aut}(L)\cong K\) and \(K\not\cong L\), and suppose \(|Z(K)|\) and \(|Z(L)|\) are prime. Then there is a single prime \(p\) such that
\[
|Z(K)|=|Z(L)|=p,\qquad |\operatorname{Out}(K)|\cdot|\operatorname{Out}(L)|=p^2,
\]
every automorphism of \(K\) fixes \(Z(K)\) pointwise and every automorphism of \(L\) fixes \(Z(L)\) pointwise, and neither centre is a direct factor. Up to swapping the two groups, either \(|\operatorname{Out}(K)|=|\operatorname{Out}(L)|=p\) (hence \(|K|=|L|\)), or \(|\operatorname{Out}(K)|=1\) and \(|\operatorname{Out}(L)|=p^2\). In the second case \(L\cong K/Z(K)\), \(K\) is non-nilpotent of class at least \(3\), \(\operatorname{Hom}(L,C_p)\cong C_p\) (so \(L\) has a unique normal subgroup of index \(p\), and that subgroup contains \(Z(L)\)), and the group of central automorphisms of \(L\) which fix \(Z(L)\) pointwise has order \(p\).

No such pair exists in which either group has order at most \(511\).

## Proof

### Standard facts used

**(F1) Order formula.** Conjugation is a homomorphism \(G\to\operatorname{Aut}(G)\) with kernel \(Z(G)\) and image \(\operatorname{Inn}(G)\), so \(\operatorname{Inn}(G)\cong G/Z(G)\) and
\[
|\operatorname{Aut}(G)|=\frac{|G|}{|Z(G)|}\cdot|\operatorname{Out}(G)|.
\]

**(F2) Central automorphisms.** Write \(\operatorname{Aut}_c(G)\) for the central automorphisms, those \(\alpha\) with \(\alpha(g)g^{-1}\in Z(G)\) for every \(g\). If \(\alpha\) commutes with every inner automorphism, then \(c_{\alpha(g)}=\alpha c_g\alpha^{-1}=c_g\), so \(\alpha(g)g^{-1}\in Z(G)\). Thus \(Z(\operatorname{Aut}(G))\le\operatorname{Aut}_c(G)\). Equivalently, \(\operatorname{Aut}_c(G)=C_{\operatorname{Aut}(G)}(\operatorname{Inn}(G))\).

**(F3) Pointwise-central automorphisms.** Let \(\operatorname{Aut}_{c,Z}(G)\) be the central automorphisms which fix \(Z(G)\) pointwise. These are precisely the maps \(g\mapsto g\,f(g)\) for \(f\in\operatorname{Hom}(G/G'Z(G),Z(G))\), and the correspondence is an isomorphism
\[
\operatorname{Aut}_{c,Z}(G)\;\cong\;\operatorname{Hom}\bigl(G/G'Z(G),\,Z(G)\bigr).
\]
Indeed, if \(\alpha\) fixes \(Z(G)\) pointwise and \(\alpha(g)=g\,f(g)\) with \(f(g)\in Z(G)\), then \(f\) is a homomorphism (the values are central) and \(f\) vanishes on \(G'\) and on \(Z(G)\). Conversely, if \(f\) vanishes on \(G'Z(G)\), then \(g\mapsto g\,f(g)\) is a homomorphism, fixes \(Z(G)\) pointwise, and is bijective because its restriction to \(Z(G)\) is the identity. If \(|Z(G)|=p\), the target has exponent \(p\), so the Hom-group is an elementary abelian \(p\)-group.

**(F4) Restriction to the centre.** Every automorphism preserves \(Z(G)\). A central automorphism restricts to an automorphism of \(Z(G)\), and the kernel of \(\operatorname{Aut}_c(G)\to\operatorname{Aut}(Z(G))\) is exactly \(\operatorname{Aut}_{c,Z}(G)\). Inner automorphisms fix \(Z(G)\) pointwise, so \(\operatorname{Aut}(G)\to\operatorname{Aut}(Z(G))\) factors through \(\operatorname{Out}(G)\).

**(F5) Gaschütz.** A nonabelian finite \(p\)-group has an outer automorphism (in fact an outer automorphism of \(p\)-power order): W. Gaschütz, *Nichtabelsche \(p\)-Gruppen besitzen äußere \(p\)-Automorphismen*, J. Algebra 4 (1966), 1–2.

**(F6) Abelian and cyclic \(p\)-groups.** If \(P\) is cyclic of order \(p^k\) with \(k\ge 2\), then \(\operatorname{Inn}(P)=1\) and \(|\operatorname{Aut}(P)|=p^{k-1}(p-1)>1\). If \(P\) is abelian and noncyclic, then again \(\operatorname{Inn}(P)=1\) and \(\operatorname{Aut}(P)\ne 1\). If \(|P|=p\), then \(|\operatorname{Out}(P)|=p-1\), which equals \(1\) if and only if \(p=2\).

**(F7) Certified radius.** The Aut-graph in `research/mo-27861/search/out`, as summarised in `LEARNINGS.md`, processes every group of order at most \(511\). There is no cycle of length at least \(2\) in which every member has order at most \(511\).

### 1. The two centres have the same prime order

By (F1) and \(|\operatorname{Aut}(K)|=|L|\), \(|\operatorname{Aut}(L)|=|K|\),
\[
|\operatorname{Out}(K)|\cdot|\operatorname{Out}(L)|=|Z(K)|\cdot|Z(L)|.
\]
Write \(|Z(K)|=q\) and \(|Z(L)|=r\), both prime, and set \(A=\operatorname{Aut}(K)\), so \(Z(A)\cong Z(L)\) has order \(r\).

By (F2), \(Z(A)\le\operatorname{Aut}_c(K)\). By (F3) and (F4), \(\operatorname{Aut}_c(K)\) is an extension of an elementary abelian \(q\)-group by a subgroup of \(\operatorname{Aut}(Z(K))\cong C_{q-1}\). A subgroup of prime order \(r\) in that extension is therefore either a \(q\)-group, hence \(r=q\), or maps isomorphically into \(C_{q-1}\), hence \(r\) divides \(q-1\). By symmetry, \(q=r\) or \(q\) divides \(r-1\).

If \(q\ne r\), then \(r\mid(q-1)\) and \(q\mid(r-1)\), so \(q\le r-1\le q-2\), which is impossible. Thus \(q=r=p\) and \(|\operatorname{Out}(K)|\cdot|\operatorname{Out}(L)|=p^2\). The positive divisors of \(p^2\) are \(1,p,p^2\), so up to order the pair of outer orders is \((1,p^2)\), \((p,p)\) or \((p^2,1)\).

### 2. Every automorphism fixes the centre pointwise

Keep \(A=\operatorname{Aut}(K)\). The subgroup \(Z(A)\) has order \(p\) and lies in \(\operatorname{Aut}_c(K)\). Its image in \(\operatorname{Aut}(Z(K))\cong C_{p-1}\) has order dividing \(\gcd(p,p-1)=1\), so \(Z(A)\) fixes \(Z(K)\) pointwise. By (F3), \(Z(A)\) is a subgroup of order \(p\) in \(\operatorname{Hom}(K/K'Z(K),C_p)\). In particular that Hom-group is nontrivial: \(p\) divides \(|K/K'|\).

The same conclusion for the whole of \(\operatorname{Aut}(K)\), not just its centre, uses the outer order. By (F4) the map \(\operatorname{Aut}(K)\to\operatorname{Aut}(Z(K))\cong C_{p-1}\) factors through \(\operatorname{Out}(K)\). But \(|\operatorname{Out}(K)|\) is \(1\), \(p\) or \(p^2\), so the image is a \(p\)-group inside \(C_{p-1}\), hence trivial. Every automorphism of \(K\) fixes \(Z(K)\) pointwise. The symmetric argument applies to \(L\).

Consequently \(\operatorname{Aut}_c(K)=\operatorname{Aut}_{c,Z}(K)\), and this group is the kernel of the restriction map \(\operatorname{Aut}(K)\to\operatorname{Aut}(K/Z(K))\). It is therefore normal in \(\operatorname{Aut}(K)\). The same holds for \(L\).

### 3. The centre is not a direct factor

Suppose \(K=H\times C_p\) with \(Z(H)=1\). (Any direct decomposition of the centre has this form, because \(|Z(K)|=p\).) The centre \(1\times C_p\) is characteristic. An automorphism is given by independent data \(\beta\in\operatorname{Aut}(H)\), \(f\in\operatorname{Hom}(H,C_p)\) and \(\lambda\in\operatorname{Aut}(C_p)\cong C_{p-1}\), via
\[
(h,z)\;\longmapsto\;\bigl(\beta(h),\,f(h)\,\lambda(z)\bigr).
\]
This is a homomorphism, and it is bijective: \(\beta\) is bijective, \(\lambda\) is bijective, and a preimage of \((h_1,z_1)\) is \((\beta^{-1}(h_1),\,\lambda^{-1}(z_1 f(\beta^{-1}(h_1))^{-1}))\). Thus
\[
|\operatorname{Aut}(K)|=|\operatorname{Aut}(H)|\cdot|\operatorname{Hom}(H,C_p)|\cdot(p-1),
\]
and, since \(\operatorname{Inn}(K)\cong H\),
\[
|\operatorname{Out}(K)|=|\operatorname{Out}(H)|\cdot|\operatorname{Hom}(H,C_p)|\cdot(p-1).
\]
Also \(K'Z(K)=H'\times C_p\), so
\[
\operatorname{Aut}_{c,Z}(K)\;\cong\;\operatorname{Hom}(H,C_p).
\]
Section 2 forces \(Z(\operatorname{Aut}(K))\) to be a subgroup of order \(p\) of this Hom-group, so \(|\operatorname{Hom}(H,C_p)|\ge p\).

Then \(p(p-1)\) divides \(|\operatorname{Out}(K)|\). But \(|\operatorname{Out}(K)|\in\{1,p,p^2\}\).

- If \(p\) is odd, then \(p-1\ge 2\) and \(p-1\) divides \(p^2\), hence divides \(p\), which is impossible.
- If \(p=2\), then \(|\operatorname{Out}(K)|=|\operatorname{Out}(H)|\cdot|\operatorname{Hom}(H,C_2)|\) equals \(2\) or \(4\), and the Hom-group has order at least \(2\).

The case \(|\operatorname{Out}(K)|=2\) forces \(\operatorname{Hom}(H,C_2)\cong C_2\) and \(\operatorname{Out}(H)=1\), so \(H\) is complete. Automorphisms of \(K=H\times C_2\) are then \((h,z)\mapsto(\beta(h),f(h)z)\) with \(\beta\) inner and \(f\in\operatorname{Hom}(H,C_2)\). The nontrivial shear \(\sigma(h,z)=(h,f_0(h)z)\) has order \(2\), changes no \(H\)-component, and is therefore not inner. It commutes with conjugation by \((h,1)\): both \(f_0\) and the abelianisation are conjugation-invariant, so \(f_0(hh'h^{-1})=f_0(h')\). Thus \(\operatorname{Aut}(K)=\operatorname{Inn}(K)\times\langle\sigma\rangle\cong H\times C_2\cong K\), and the partner is isomorphic to \(K\), contrary to \(K\not\cong L\).

The case \(|\operatorname{Out}(K)|=4\) is the shape of Section 4, with this \(K\) as the member of outer order \(p^2\). The argument of Section 4 does not use the present paragraph, and it gives \(\operatorname{Hom}(K,C_2)\cong C_2\). But \(\operatorname{Hom}(H\times C_2,C_2)\cong\operatorname{Hom}(H,C_2)\times C_2\) has order at least \(4\), a contradiction.

The symmetric argument shows that \(Z(L)\) is not a direct factor of \(L\). (The same computation, applied to the member of outer order \(1\), gives a second and shorter contradiction: \(|\operatorname{Out}|=1\) forces \(p=2\), \(\operatorname{Hom}(H,C_2)=1\) and \(\operatorname{Out}(H)=1\), hence \(\operatorname{Aut}(K)\cong H\), whose centre is trivial.)

### 4. The shape \(|\operatorname{Out}(K)|=1\), \(|\operatorname{Out}(L)|=p^2\)

Here \(|\operatorname{Aut}(K)|=|K|/p\). But \(\operatorname{Aut}(K)=\operatorname{Inn}(K)\cong K/Z(K)\), so \(L\cong K/Z(K)\) and \(|L|=|K|/p\). Then \(|\operatorname{Aut}(L)|=|K|=p|L|\), which is the relation \(|\operatorname{Out}(L)|=p^2\).

Since \(\operatorname{Out}(K)=1\), the conjugation action of \(\operatorname{Out}(K)\) on \(V_K=\operatorname{Hom}(K/K'Z(K),C_p)\) is trivial. Section 2 identifies \(Z(\operatorname{Aut}(K))=Z(L)\) with the subspace fixed by that action, so
\[
V_K\;\cong\;Z(L)\;\cong\;C_p.
\]
The isomorphism \(K/Z(K)\cong L\) identifies \(K'Z(K)/Z(K)\) with \(L'\), and therefore
\[
\operatorname{Hom}(K/K'Z(K),C_p)\;\cong\;\operatorname{Hom}(L/L',C_p)\;\cong\;\operatorname{Hom}(L,C_p).
\]
Hence \(\operatorname{Hom}(L,C_p)\cong C_p\). In particular \(L\) has a unique normal subgroup \(N\) of index \(p\), namely the kernel of the unique nontrivial homomorphism \(L\to C_p\), and \(N\) is characteristic.

The group \(V_L=\operatorname{Hom}(L/L'Z(L),C_p)\) is the subgroup of \(\operatorname{Hom}(L,C_p)\) consisting of the homomorphisms which vanish on \(Z(L)\), so \(|V_L|\) is \(1\) or \(p\). Section 2 realises \(Z(\operatorname{Aut}(L))\cong C_p\) as a subgroup of \(V_L\), so \(V_L\cong C_p\). Thus every homomorphism \(L\to C_p\) vanishes on \(Z(L)\), and therefore \(Z(L)\le N\). Equivalently, the central automorphisms of \(L\) which fix the centre pointwise form a group of order \(p\), and it equals \(Z(\operatorname{Aut}(L))\).

**Class.** The isomorphism \(L\cong K/Z(K)\) gives \(|Z(K/Z(K))|=|Z(L)|=p\), so the class of \(K\) is at least \(2\). If the class were exactly \(2\), then \(Z_2(K)=K\) and \(K/Z(K)\) would have order \(p\), hence \(|K|=p^2\). Every group of order \(p^2\) is abelian, so the class would be \(1\). Thus the class of \(K\) is at least \(3\).

**Not nilpotent.** Suppose \(K\) is nilpotent. Its Sylow subgroups are characteristic, so \(\operatorname{Aut}(K)\) is the direct product of their automorphism groups and \(\operatorname{Out}(K)\) is the product of their outer automorphism groups. Each factor is therefore trivial. Let \(P\) be a Sylow subgroup.

- If \(P\) is a \(q\)-group of order greater than \(q\), then \(\operatorname{Out}(P)\ne 1\): (F5) if \(P\) is nonabelian, and (F6) if \(P\) is abelian.
- If \(|P|=q\) is prime, then \(|\operatorname{Out}(P)|=q-1\), so \(q=2\) and \(P\cong C_2\).

The only nontrivial nilpotent group with trivial outer automorphism group is therefore \(C_2\). But \(\operatorname{Aut}(C_2)=1\), which is not a group of prime centre, and the class of \(C_2\) is \(1\). This contradicts the previous paragraph. So \(K\) is not nilpotent.

(The same nilpotence argument shows that the member of outer order \(1\) cannot be a \(p\)-group of order greater than \(p\).)

### 5. The shape \(|\operatorname{Out}(K)|=|\operatorname{Out}(L)|=p\)

By (F1), \(|K|=|\operatorname{Aut}(L)|=|L|\cdot p/p=|L|\). Sections 1–3 still apply: both centres have order \(p\), neither splits off, and every automorphism fixes the centre pointwise. The subgroup \(Z(\operatorname{Aut}(K))\cong C_p\) is the subspace of \(V_K=\operatorname{Hom}(K/K'Z(K),C_p)\) fixed by \(\operatorname{Out}(K)\), so that Hom-group has order at least \(p\), and likewise for \(L\). No further identification \(L\cong K/Z(K)\) is available, because \(\operatorname{Inn}(K)\) now has index \(p\) rather than \(1\).

### 6. No example of order at most \(511\)

Let \(G\) be either member of such a pair, and suppose some member has order at most \(511\). There are three order relations.

- If \(|\operatorname{Out}(G)|=p=|Z(G)|\), then \(|\operatorname{Aut}(G)|=|G|\). Both members have the same order, so both have order at most \(511\). (F7) excludes the cycle.
- If \(|\operatorname{Out}(G)|=1\), then the partner is isomorphic to \(G/Z(G)\) and has smaller order. Both members have order at most \(511\), and (F7) again excludes the cycle.
- If \(|\operatorname{Out}(G)|=p^2\), then \(|\operatorname{Aut}(G)|=p|G|\). If \(p|G|\le 511\), both members have order at most \(511\) and (F7) applies. The remaining gap is \(p|G|>511\) with \(|G|\le 511\).

That gap is empty, by the computation in the next section. For every non-cyclic group of order at most \(511\) with nontrivial centre, the Aut-graph records \(|\operatorname{Aut}|\), including the rows flagged `big` (automorphism order above the identification cutoff, or an order at which `IdGroup` is unavailable). Cyclic and centreless groups are not candidates, as recorded in the next section. Extracting every remaining group with \(|\operatorname{Aut}(G)|=p|G|>511\) for a prime \(p\), retaining those with \(|Z(G)|=p\), and imposing the constraints proved above — \(|Z(\operatorname{Aut}(G))|=p\), because the partner has centre of order \(p\), and exactly one homomorphism onto \(C_p\), by Section 4 — leaves \(27\) groups. For each of them \(|\operatorname{Aut}(\operatorname{Aut}(G))|\ne|G|\), so the tower does not return.

Combining the three bullets, neither member can have order at most \(511\).

## Computational checks

Scripts and outputs live in this directory. GAP 4.16.1 was run time-limited through the Cygwin wrapper. No `IdGroup` call is used on an order where the library is unavailable; the decisive test in `O3_check3.g` compares orders.

**Census.** `research/mo-27861/search/out/ag_*.txt` records \(|\operatorname{Aut}|\) for every non-cyclic group of order at most \(511\) with nontrivial centre (the `ok` and `big` rows). Cyclic groups are outside the hypothesis unless they have prime order, and the only prime-order group with \(|\operatorname{Aut}|\in\{|G|/p,|G|,p|G|\}\) is \(C_2\), whose automorphism group is trivial. Centreless groups do not have prime centre. Exactly one recorded group of order at most \(511\) has \(|G|/|\operatorname{Aut}|\) prime:
\[
\operatorname{SmallGroup}(336,210),\qquad |\operatorname{Aut}|=168=|G|/2.
\]
`O3_check4.g` computes \(|Z|=2\) and \(|Z(\operatorname{Aut})|=1\). It is a genuine example of outer order \(1\) and prime centre, so that combination is not absurd, but the partner is centreless. Section 4 forbids that in a \(2\)-cycle, and both orders are at most \(511\) in any case. The same script checks \(\operatorname{Aut}(C_2)=1\) and \(|\operatorname{Out}(Q_8)|=6>1\).

**Gap list.** Groups in the Aut-graph with \(|\operatorname{Aut}|=p|G|>511\) were written to `O3_gap_ids.txt` (\(841\) rows, of which \(81\) were flagged `big`). `O3_check1.g` retains those with centre of order \(p\): \(223\) hits, \(159\) of them of order at most \(511\) (`O3_check1.out`).

**Partner-centre screen.** `O3_check2.g` computes, for each of those \(159\) groups, \(|Z(G/Z(G))|\), the number of quotients \(C_p\), and \(|Z(\operatorname{Aut}(G))|\). The output `O3_check2.out` ends with
```
DONE screened=159 passZAut=46
```
Of the \(46\) groups with \(|Z(\operatorname{Aut})|=p\), exactly \(27\) have a unique quotient \(C_p\). The other \(19\) are excluded by Section 4 before any second automorphism group is built. One survivor of both filters, \(\operatorname{SmallGroup}(384,569)\), was rechecked in `O3_check4.g`: \(p=2\), one quotient \(C_2\), the centre lies in that kernel, and \(|Z(G/Z(G))|=2\).

**Return test.** `O3_check3.g` builds \(\operatorname{Aut}(\operatorname{Aut}(G))\) for each of the \(27\) groups. Every order disagrees with \(|G|\):
```
REJECT 272 28 |Aut2|=544 != 272
REJECT 320 1581 |Aut2|=640 != 320
REJECT 320 1582 |Aut2|=640 != 320
REJECT 342 1 |Aut2|=2052 != 342
REJECT 384 569 |Aut2|=6144 != 384
REJECT 384 570 |Aut2|=6144 != 384
REJECT 384 574 |Aut2|=1536 != 384
REJECT 384 575 |Aut2|=1536 != 384
REJECT 384 576 |Aut2|=1536 != 384
REJECT 384 577 |Aut2|=1536 != 384
REJECT 384 578 |Aut2|=1536 != 384
REJECT 384 579 |Aut2|=1536 != 384
REJECT 384 613 |Aut2|=6144 != 384
REJECT 384 614 |Aut2|=6144 != 384
REJECT 432 233 |Aut2|=1728 != 432
REJECT 432 247 |Aut2|=1728 != 432
REJECT 432 248 |Aut2|=1728 != 432
REJECT 432 251 |Aut2|=1728 != 432
REJECT 480 961 |Aut2|=1920 != 480
REJECT 480 962 |Aut2|=1920 != 480
REJECT 480 963 |Aut2|=1920 != 480
REJECT 480 964 |Aut2|=1920 != 480
REJECT 480 965 |Aut2|=1920 != 480
REJECT 480 966 |Aut2|=1920 != 480
REJECT 486 15 |Aut2|=2916 != 486
REJECT 500 9 |Aut2|=1000 != 500
REJECT 504 58 |Aut2|=18144 != 504
DONE cycles=0
```
Several of these automorphism groups have order \(512\), \(768\), \(1024\) or \(1536\), where `IdGroup` is unavailable. The order comparison does not need it. A \(2\)-cycle would require the second automorphism group to have order \(|G|\), so none of these \(27\) groups closes.

## Relevance

A search for a prime-centre \(2\)-cycle may assume a single prime \(p\), pointwise-fixed centres, and no direct factor \(C_p\). It then splits into two rigid families:

- equal order, with both outer groups of order \(p\), and with \(\operatorname{Hom}(G/G'Z(G),C_p)\) admitting an outer-fixed subspace of order \(p\);
- outer orders \(1\) and \(p^2\), with the outer-trivial member non-nilpotent of class at least \(3\), and with the other member having a unique normal subgroup of index \(p\) which contains its centre.

Both families are empty when either member has order at most \(511\). The second family is the one not settled by the existing radius alone: the partner of a group of order \(m\le 511\) with \(|\operatorname{Aut}|=p m\) can exceed \(511\), and those \(27\) candidates were checked directly. Above order \(511\) it is enough to search these two families; every other prime-centre configuration is excluded by the order and fixed-point constraints, independently of any census.
