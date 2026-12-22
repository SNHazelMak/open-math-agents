# O3 — Prime-centre 2-cycles

## Claim

**Theorem.** Suppose $K,L$ are finite groups with $\operatorname{Aut}(K)\cong L$,
$\operatorname{Aut}(L)\cong K$, $K\not\cong L$, and both centres of prime order.
Then for a single prime $p$,

$$
|Z(K)|=|Z(L)|=p,\qquad
|\operatorname{Out}(K)|\,|\operatorname{Out}(L)|=p^2.
$$

Every automorphism of either group fixes its centre pointwise, and neither
centre splits off as a direct factor. Up to interchanging the groups, the
outer orders are either $(p,p)$, in which case $|K|=|L|$, or $(1,p^2)$.
In the second case:

- $L\cong K/Z(K)$, $K$ is not nilpotent, and $Z_2(K)/Z(K)\cong C_p$,
  where $Z_2(K)$ is the inverse image of $Z(K/Z(K))$.
- $\operatorname{Hom}(L,C_p)\cong C_p$. There is a unique normal subgroup
  $N$ of index $p$ in $L$, and $Z(L)\le N$.
- The central automorphisms of $L$ fixing $Z(L)$ pointwise form precisely
  $Z(\operatorname{Aut}(L))$, of order $p$.

**Computational corollary.** No such pair has even one member of order at
most $511$.

## Proof

### Standard facts used

**(F1) Orders.** Conjugation has kernel $Z(G)$ and image
$\operatorname{Inn}(G)\cong G/Z(G)$. Therefore

$$
|\operatorname{Aut}(G)|=|G|\,|\operatorname{Out}(G)|/|Z(G)|.
$$

**(F2) Central automorphisms.** Let $\operatorname{Aut}_c(G)$ consist of
automorphisms $\alpha$ satisfying $\alpha(g)g^{-1}\in Z(G)$ for all $g$.
Writing $c_g$ for conjugation by $g$, the identity
$\alpha c_g\alpha^{-1}=c_{\alpha(g)}$ shows that

$$
\operatorname{Aut}_c(G)
=C_{\operatorname{Aut}(G)}(\operatorname{Inn}(G))
\ \supseteq\ Z(\operatorname{Aut}(G)).
$$

**(F3) Central automorphisms fixing the centre.** Write $G'$ for the
derived subgroup. There is an isomorphism

$$
V_G:=\operatorname{Hom}\bigl(G/(G'Z(G)),Z(G)\bigr)
\ \longrightarrow\ \operatorname{Aut}_{c,Z}(G),\qquad
f\longmapsto\alpha_f,\quad \alpha_f(g)=g f(g),
$$

where on the right are the central automorphisms fixing $Z(G)$ pointwise,
and $f$ is evaluated via the quotient map. Indeed,
$g\mapsto g^{-1}\alpha(g)$ for such an $\alpha$ is a homomorphism by
centrality of its values, and kills both $G'$ and $Z(G)$. Conversely,
$\alpha_f$ is a homomorphism fixing $Z(G)$; if $g f(g)=1$ then
$g\in Z(G)$, hence $f(g)=1$ and $g=1$. Thus $\alpha_f$ is injective,
hence bijective by finiteness. As $\alpha_f$ fixes the values of $h\in V_G$,
$\alpha_f\alpha_h=\alpha_{fh}$ for pointwise multiplication. When
$|Z(G)|=p$ is prime, $V_G$ is an elementary abelian $p$-group, possibly trivial.

**(F4) Restriction.** The centre is characteristic. The restriction map
$\operatorname{Aut}_c(G)\to\operatorname{Aut}(Z(G))$ has kernel
$\operatorname{Aut}_{c,Z}(G)$. On all of $\operatorname{Aut}(G)$, restriction
factors through $\operatorname{Out}(G)$ because inner automorphisms fix
the centre pointwise.

**(F5) Gaschütz.** Every nonabelian finite $p$-group has a non-inner
automorphism (W. Gaschütz, *Nichtabelsche p-Gruppen besitzen äußere
p-Automorphismen*, J. Algebra 4 (1966), 1–2).

**(F6) Nilpotence.** A finite nilpotent group is the direct product of
its Sylow subgroups. Each nontrivial Sylow subgroup has nontrivial centre,
so a finite nilpotent group with centre of order $p$ must be a $p$-group.

**(F7) Certified radius.** The Aut-graph census in `research/mo-27861/search/out`
excludes nontrivial cycles **all** of whose members have order at most
$511$. The checks below also test its internal edges directly for 2-cycles.

### 1. The two centres have the same prime order

Set $|Z(K)|=q$ and $|Z(L)|=r$. Multiplication of (F1) for the two groups gives
$|\operatorname{Out}(K)|\,|\operatorname{Out}(L)|=qr$.
The group $Z(\operatorname{Aut}(K))$ has order $r$ and lies in
$\operatorname{Aut}_c(K)$ by (F2). Its restriction to $Z(K)$ is either
trivial, putting it in the elementary abelian $q$-group of (F3), or injective
into $\operatorname{Aut}(C_q)$ of order $q-1$. Hence $r=q$ or $r\mid q-1$.
Similarly $q=r$ or $q\mid r-1$. Distinct primes would satisfy both $r<q$
and $q<r$. Thus $q=r=p$. The product of the outer orders is $p^2$, leaving
only the two unordered possibilities in the claim.

### 2. Every automorphism fixes the centre pointwise

Take $G=K$ or $L$. By (F4) the image of restriction to $Z(G)$ has order
dividing both $|\operatorname{Out}(G)|$, a power of $p$, and $p-1$. It is
trivial. In particular $\operatorname{Aut}_c(G)=\operatorname{Aut}_{c,Z}(G)$.
This is also the kernel of the action on $G/Z(G)$.

Identify $Z(G)$ with $C_p$. For every $\gamma\in\operatorname{Aut}(G)$,

$$
(\gamma\alpha_f\gamma^{-1})(g)
=g\,\gamma\bigl(f(\gamma^{-1}(g))\bigr)
=g\,f(\gamma^{-1}(g)).
$$

Thus conjugation corresponds on $V_G$ to precomposition by $\gamma^{-1}$
on the quotient. Inner automorphisms act trivially since $f$ kills $G'$.
By (F2) every element of $Z(\operatorname{Aut}(G))$ is already in
$\operatorname{Aut}_c(G)$, and within this subgroup centrality means
precisely invariance under all conjugations. Therefore

$$
Z(\operatorname{Aut}(G))\cong V_G^{\operatorname{Out}(G)},\qquad
|V_G^{\operatorname{Out}(G)}|=p.
$$

In particular $V_G$ is nontrivial. This also excludes a cyclic $G$, since
then $G=Z(G)$ and $V_G$ is trivial.

### 3. The centre is not a direct factor

Suppose $G=H\times C_p$ with $G$ either member and $Z(G)=1\times C_p$;
then $Z(H)=1$. Every automorphism preserves $Z(G)$, so it sends $(1,z)$
to $(1,\lambda(z))$ for $\lambda\in\operatorname{Aut}(C_p)$. On
$G/Z(G)=H$ it induces some $\beta\in\operatorname{Aut}(H)$, so $(h,1)$
maps to $(\beta(h),f(h))$, where $f:H\to C_p$ is a homomorphism by
projection. Multiplying gives the unique expression

$$
(h,z)\longmapsto(\beta(h),f(h)\lambda(z)).
$$

Conversely every such triple defines a homomorphism, and its kernel is
trivial by injectivity first of $\beta$ and then of $\lambda$. This proves
the parametrisation in both directions. Because $|\operatorname{Inn}(G)|=|H|$
and $H$ is centreless,

$$
|\operatorname{Out}(G)|=
|\operatorname{Out}(H)|\,|\operatorname{Hom}(H,C_p)|\,(p-1).
$$

Here $G'Z(G)=H'\times C_p$, so $V_G\cong\operatorname{Hom}(H,C_p)$ has
order divisible by $p$ by §2. Thus $p(p-1)$ divides a divisor of $p^2$,
forcing $p=2$ and outer order $2$ or $4$.

- For outer order $2$, $H$ is complete and $\operatorname{Hom}(H,C_2)$
  has order $2$. Its nontrivial map $f$ gives the involution
  $\sigma(h,z)=(h,f(h)z)$, which is not inner since inner automorphisms
  leave the second coordinate unchanged. It commutes with them since
  $f$ is conjugation-invariant. As the inner group has index $2$,
  $\operatorname{Aut}(G)=\operatorname{Inn}(G)\times\langle\sigma\rangle
  \cong H\times C_2\cong G$, contrary to $K\not\cong L$.
- For outer order $4$, §4 below (which uses only §§1–2 and the standard
  facts) gives $|\operatorname{Hom}(G,C_2)|=2$ for the member of outer
  order $4$. But $\operatorname{Hom}(H\times C_2,C_2)\cong
  \operatorname{Hom}(H,C_2)\times C_2$ has order at least $4$.

Both alternatives are impossible, for either member.

### 4. The shape $|\operatorname{Out}(K)|=1$, $|\operatorname{Out}(L)|=p^2$

We have $L\cong\operatorname{Aut}(K)=\operatorname{Inn}(K)\cong K/Z(K)$.
In particular $|K|=p|L|$ and $Z_2(K)/Z(K)\cong Z(L)\cong C_p$.
If $K$ were nilpotent, (F6) would make it a $p$-group. It is nonabelian
since $K/Z(K)\cong L\ne 1$, contradicting (F5) and triviality of
$\operatorname{Out}(K)$.

As the outer action on $V_K$ is trivial, §2 gives $V_K\cong C_p$.
Under $K/Z(K)\cong L$, the image of $K'$ is $L'$, so

$$
\operatorname{Hom}(L,C_p)\cong\operatorname{Hom}(L/L',C_p)
\cong V_K\cong C_p.
$$

There are **$p-1$ surjections**, not necessarily just one: they differ
by automorphisms of the target and have the same kernel $N$. Conversely
every normal subgroup of index $p$ is such a kernel. Thus $N$ is unique
and characteristic. The subgroup $V_L$ of $\operatorname{Hom}(L,C_p)$
consists of the maps killing $Z(L)$. Its fixed subspace already has order
$p$ by §2, so $V_L=V_L^{\operatorname{Out}(L)}=\operatorname{Hom}(L,C_p)$
under the natural identifications. Hence $Z(L)\le N$ and
$\operatorname{Aut}_{c,Z}(L)=Z(\operatorname{Aut}(L))$ has order $p$.

### 5. The shape $|\operatorname{Out}(K)|=|\operatorname{Out}(L)|=p$

By (F1), $|L|=|\operatorname{Aut}(K)|=|K|$. For both groups §2 gives
an outer-fixed subspace of order $p$ in $V_G$, and §3 rules out split
centres. Unlike §4, the inner group now has index $p$ in the partner.

### 6. No example with a member of order at most $511$

Let $G$ be a member of order $n\le511$. Its partner has order
$n/p$, $n$ or $pn$ by (F1) and §1. If this order is at most $511$, (F7)
applies. Otherwise $|\operatorname{Aut}(G)|=pn>511$, so $G$ plays the
role of $L$ in §4. Necessary conditions are $|Z(G)|=p$,
$|Z(\operatorname{Aut}(G))|=p$ and a unique normal subgroup of index $p$.
The computation below finds $27$ groups meeting these tests. None even
has $|\operatorname{Aut}(\operatorname{Aut}(G))|=n$. In fact the order
test fails for all $164$ groups meeting just the first centre test in this
range. This closes the case where the partner lies outside the census.

## Computational checks

**Reproduction.** In this directory run `py -B O3_rev_extract.py`, then
run `O3_rev_check.g` with GAP 4.16.1 from the same directory. For the
Windows installation used here, the second command in PowerShell is:

```powershell
$d = '/cygdrive/c/' + ($PWD.Path.Substring(3) -replace '\\','/')
& "$env:LOCALAPPDATA\GAP-4.16.1\runtime\bin\bash.exe" --login -c "cd '$d' && timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g '$d/O3_rev_check.g' < /dev/null"
```

Require the final `DONE` in `O3_rev_check.out`. The corollary relies on the
SmallGroups library, GAP and the recorded census, not on a Lean certificate.

**Census.** The extractor checks coverage of all $92{,}804$ IDs in
`search/out/nr_*.txt` for orders $1$ through $511$ against `ag_*.txt`.
It skips only `cyc` (excluded by §2) and `zl` (centreless). Both `ok` and
`big` supply automorphism orders. Every image of order at most $511$ has an
identified edge, and no two distinct vertices in that range point to one
another. A separate rerun of `search/analyze.py` gives $R=511$ and no
nontrivial cycles. The sole recorded prime drop $|G|/|\operatorname{Aut}(G)|$
in this range is `SmallGroup(336,210)`, of centre order $2$, with
automorphism order $168$ and centreless image.

**Gap list.** `O3_rev_gap.txt` has columns `n i |Aut| p zAut`. It includes
**all 555** rows with $n\le511$ and $|\operatorname{Aut}(G)|=pn>511$ for
a prime $p$, regardless of the census flag `zAut` ($0$ trivial centre of
the image, $1$ nontrivial, $-1$ not computed). The earlier `O3_gap_ids.txt`
had only $539$ rows in this range: it had omitted $16$ with `zAut=0`.
Five of these have $|Z(G)|=p$, explaining the earlier $159$ instead of
$164$. The revised run recomputes the image centre for all $164$.

**Partner-centre and kernel screens.** The script recomputes each of the
$164$ first automorphism orders and checks it against the census. It
represents the image as a pc group when soluble, otherwise as a permutation
group. Exactly $46$ images have centre of order $p$. Of those, $27$ have
$\dim_{\mathbf F_p}\operatorname{Hom}(G,C_p)=1$, the number of entries
divisible by $p$ in `AbelianInvariants(G)` being this dimension by the
cyclic decomposition of $G/G'$. This is the unique-kernel test of §4.

**Return test.** The script computes the second automorphism order on
all $164$ rows without using either screen to skip computations. It never
needs `IdGroup` for a partner. The summary in `O3_rev_check.out` is:

```text
gap=555 primeZ=164 primeZ_flag0=5 partnerZ=46 both=27 orderReturns=0
```

Here are the $27$ groups passing both screens, grouped by source order
and second automorphism order. The indices are SmallGroups indices.

| Source order | Indices | Order of $\operatorname{Aut}^2(G)$ |
|---:|:---|---:|
| 272 | 28 | 544 |
| 320 | 1581, 1582 | 640 |
| 342 | 1 | 2052 |
| 384 | 569, 570, 613, 614 | 6144 |
| 384 | 574–579 | 1536 |
| 432 | 233, 247, 248, 251 | 1728 |
| 480 | 961–966 | 1920 |
| 486 | 15 | 2916 |
| 500 | 9 | 1000 |
| 504 | 58 | 18144 |

**Sanity checks.** `O3_rev_check.g` calculates outer orders by dividing
automorphism orders by inner orders, giving $1$ for $C_2$ and $6$ for
$Q_8$. For `SmallGroup(384,569)` it checks that the sole index-two kernel
contains the centre and $|Z(G/Z(G))|=2$. The rerun of the verifier's
lemma checks (`O3_rev_lemmas.out`) covers noncyclic groups with prime
centre of orders through $150$ except $64,128$. There were no failures
in $352$ tests of (F3), $191$ tests of the prime divisibility alternative
in §1, or $284$ tests of the fixed-space identity in §2. The §3 order
formula also agreed on all $14$ product examples.

## Relevance

The two outer-order cases reduce the prime-centre 2-cycle search to
equal-order pairs and pairs with a non-nilpotent outer-trivial member
whose central quotient has exactly one normal subgroup of index $p$.
The radius alone ruled out only pairs lying entirely within the census;
the additional order tests rule out even one member there. This does not
settle larger pairs, composite centres, or longer periods in MO 27861.
