# N1 — The cover recursion over a complete base, the lifting group, and rigidity of the centreless quotient

Revision of `N1_gen.md` after `N1_ver1.md`. The recursion, lifting monotonicity, preimage rigidity, conditional transfer, and ten-base shortlist are unchanged in substance. The unconditional reduction now includes a realization lemma. The equivalence in (c), the off-cycle prime splitting, the closing coordinates in (d), and the census numbers are corrected. The reduction does **not** eliminate ordinary $p$-group cycles or direct components.

Notation as in g11/O5. For a finite periodic tower $G_{i+1}=\operatorname{Aut}G_i$ with non-nilpotent members, $K=G_i/Z_\infty(G_i)$ is centreless and invariant, $Q=K/\gamma_\infty(K)$, and $G_i=K\times_Q P_i$, where $\pi_i:P_i\to Q$ is a nilpotent cover with kernel $N_i\cong Z_\infty(G_i)$ (O5, §§1–2). For a surjection $\pi:P\to Q$ put

$$
T_Q(P)=\{(q,\beta)\in Q\times\operatorname{Aut}P:\ \pi\beta=c_q\pi\}\xrightarrow{(q,\beta)\mapsto q}Q,
\qquad
\Lambda(P)=\{\lambda\in\operatorname{Aut}Q:\ \exists\beta\in\operatorname{Aut}P,\ \pi\beta=\lambda\pi\}.
$$

Write $r_K:\operatorname{Aut}K\to\operatorname{Aut}Q$ for the map induced by $\rho:K\to Q$, and $I_K=r_K(\operatorname{Aut}K)$. Two covers $\pi:P\to Q$ and $\pi':P'\to Q$ are **isomorphic over $Q$** if $\pi'\theta=\pi$ for some isomorphism $\theta:P\to P'$. The **twist** of $(P,\pi)$ by $\lambda\in\operatorname{Aut}Q$ is $(P,\lambda\pi)$. A component at $p$ is **direct** if $P_p\cong Q_p\times N_p$ over $Q_p$ (O5 §4).

## Claim

**Theorem N1 (revised).**

**(a) Exact recursion for an arbitrary complete base.** Let $K$ be any complete group (centreless, $\operatorname{Aut}K=\operatorname{Inn}K$), $\rho:K\to Q=K/\gamma_\infty(K)$, and $\pi:P\to Q$ **any** nilpotent cover. Then

$$
\operatorname{Aut}(K\times_Q P)\ \cong\ K\times_Q T_Q(P).
$$

No cycle hypothesis and no nilpotence of $T_Q(P)$ are needed. For nilpotent covers $P,P'$,

$$
K\times_Q P\cong K\times_Q P'\quad\text{if and only if}\quad P\cong P'\ \text{over }Q.
$$

If every iterate $T_Q^{\,i}(P)$ is nilpotent, the tower is $K\times_Q T_Q^{\,i}(P)$. For such a fibre product the tower is periodic and nonconstant if and only if those iterates stay nilpotent, the orbit returns to $P$ up to isomorphism over $Q$, and $T_Q(P)\not\cong P$ over $Q$. The forward direction is (a) alone. The converse applies O5 §§1–2 to the presumed cycle: the intrinsic quotients are $K$ and the nilpotent covers, and O5 (1) identifies the next cover with $T_Q(P)$ over the base transported in (d). For $K=1$ the same identification is $\operatorname{Aut}P\cong T_1(P)$, or use O1.

On a nilpotent input the defining equation splits, so $T_Q(P)\cong\prod_p T_{Q_p}(P_p)$ as a product of functors. A factor need not be a group of its input prime: $T_1(C_3)\cong C_2$. Genuine prime separation — each component stays a $p$-group, with no leakage — holds on cycles by O5 §3, not for arbitrary orbits.

**(b) Lifting monotonicity.** $\operatorname{Inn}Q\le\Lambda(P)\le\Lambda(T_Q(P))$, and $\Lambda(P,\lambda\pi)=\lambda\Lambda(P,\pi)\lambda^{-1}$. After the transport in (d), these subgroups coincide around a cycle, not merely in order. Also $\Lambda=\prod_p\Lambda_p$, and $\Lambda_p=\operatorname{Aut}Q_p$ for every direct component.

**(c) Rigidity of $K$.** On every periodic tower with non-nilpotent members,

$$
r_K^{-1}\bigl(\Lambda(P_i)\bigr)=\operatorname{Inn}K.
$$

Consequently **both** $\Lambda(P_i)\cap I_K=\operatorname{Inn}Q$ and $\ker r_K\le\operatorname{Inn}K$. The intersection alone is weaker: for $K=D_{10}$, $Q=C_2$ and the identity cover, $\operatorname{Inn}Q\le\Lambda$ makes the intersection automatic, but $|\operatorname{Out}K|=2$. That is a counterexample to equivalence as a test, not to the cycle theorem. In particular $\operatorname{Out}K\to\operatorname{Out}Q$ is injective, and **$K$ is complete unless some component is nondirect**. A nondirect component has $Q_p$ nonabelian and $|N_p|\ge p^{d(Q_p)+1}\ge p^3$, by O5 §4.

**(d) Realization and transfer.** Every finite nilpotent group $Q$ occurs as $K/\gamma_\infty(K)$ for some nontrivial finite complete $K$ (Lemma R). If a nonconstant periodic tower has centreless quotient with nilpotent residual quotient $Q$, transport coordinates as in the proof so that $P_{i+1}\cong T_Q(P_i)$ over one fixed $Q$, up to a closing twist of some $\lambda\in\operatorname{Aut}Q$. If $m$ is the order of $\lambda$, then $T_Q^{\,nm}(P_0)\cong P_0$ over $Q$. For **every** complete $K'$ with $K'/\gamma_\infty(K')\cong Q$, the groups $K'\times_Q P_i$ built from these transported iterates form a nonconstant periodic tower of period dividing $nm$, not necessarily $n$.

Thus a nonconstant periodic orbit of nilpotent covers of any nilpotent $Q$, with iterates remaining nilpotent, produces a non-nilpotent witness. Conversely every non-nilpotent cycle has at least one nonconstant prime component (O5 §3). This equivalence does **not** reduce the problem to nondirect covers. The remaining local problems include:

* ordinary noncyclic $p$-group cycles ($Q_p=1$); a nilpotent witness yields a non-nilpotent witness by Lemma R at $Q=1$, as a direct product with a nontrivial perfect complete group;
* direct shared components, including abelian $Q_p\ne1$, with the twisted direct-product dynamics of O5 §§3–5;
* nondirect components over nonabelian $Q_p$.

A size obstruction only for nondirect covers would not close the non-nilpotent case. A non-strict size inequality in any family still needs an equality analysis.

**(e) Computation, all centreless $K$ with $|K|\le120$.** Of the 90 nontrivial centreless groups of order $\le120$, (c) and O5 §4 eliminate 80. The only possible centreless quotients of a nonconstant cycle in this range are the following ten.

* The 8 complete groups $S_3$, $F_{20}$, $S_4$, $F_{42}$, $(54,6)$, $F_{110}$, $S_5=(120,34)$ and $(120,36)$. All have abelian $Q$. The unique Sylow type $[8,2]$ is $C_4\times C_2$, not $C_2^3$, and it occurs for $(120,36)$. There is no $C_2^3$ in the census. By O5 every component is direct and $G_i=K\times H_i$.
* $(72,40)=(S_3\times S_3)\rtimes C_2$ with $Q=D_8$, and $(72,41)=C_3^2\rtimes Q_8$ with $Q=Q_8$. For both, $r_K$ is onto. So (c) forces $\Lambda(P_i)=\operatorname{Inn}Q$ (order 4): **no outer automorphism of $Q$ lifts to any $P_{i,2}$**.

$S_3=D_6$ is complete, so it is not among the dihedral groups excluded by failure of $\operatorname{Out}K\to\operatorname{Out}Q$.

For covers $P_2\to Q\in\{D_8,Q_8\}$ with $|P_2|=64$, forward iteration leaves 121 normal kernels undecided (not 121 isomorphism classes over a marked $Q$). The tests are invariant under twisting the marking, so exclusion by kernels is legitimate. In the 30 classes containing those kernels, the superset of 142 covers has $|\Lambda|=8$ for all 27 quaternion covers and for 44 of 115 dihedral covers. Among the actual 121 big kernels there are 26 quaternion and 95 dihedral rows. For any base forcing $\Lambda=\operatorname{Inn}Q$ — in particular $(72,41)$ and $(72,40)$, not an arbitrary larger base with the same $Q$ — the lift test excludes all 26 quaternion rows and 32 of the 95 dihedral rows. Of the 63 dihedral rows with $|\Lambda|=4$, two fail the O5 §2 requirement that $Z(P)\to Z(Q)$ **split**. Of the remaining 61, 29 fail $|\Lambda|=4$ on the first successor. This leaves **32 kernels in four automorphism orbits**, over $(64,60)$, $(64,62)$, $(64,202)$, $(64,205)$ with multiplicities $12,4,12,4$, all with successor of order $2048$, $|\Lambda|=4$ and noncentral kernel, for the exceptional base $(72,40)$. No claim that these orbits are periodic or that they diverge.

In particular $A_5$, $A_4$, $D_{10}$, $S_3\times S_3$, $A_4\times S_3$ and $C_3^2\rtimes C_8$ are **not** the centreless quotient of any cycle.

## Proof

Conventions: $c_q(y)=qyq^{-1}$. All groups are finite. Write $H(X)=Z_\infty(X)$ and $D(X)=\gamma_\infty(X)$.

### (a)

Let $G=K\times_QP=\{(k,x):\rho(k)=\pi(x)\}$ and $N=\ker\pi$. Both projections $G\to K$ and $G\to P$ are onto, because $\rho$ and $\pi$ are.

*Hypercentre.* $(k,x)(1,n)(k,x)^{-1}=(1,xnx^{-1})$, so $G$ acts on $1\times N$ through its surjection onto $P$. Since $P$ is nilpotent, the upper central series of $P$ intersected with $N$ gives a $G$-central series of $1\times N$. Hence $1\times N\le H(G)$. Conversely, the image of $H(G)$ in $K$ is a hypercentral normal subgroup, so it lies in $H(K)=1$. Thus $H(G)=1\times N$ and $G/H(G)\cong K$.

*Residual.* $D(K)\times1\le G$ is the kernel of $G\to P$, so $D(G)\le D(K)\times1$. The image of $D(G)$ in $K$ is $D(K)$. Hence $D(G)=D(K)\times1$ and $G/D(G)\cong P$.

*Automorphisms.* Characteristic subgroups force $\varphi\in\operatorname{Aut}G$ to have the form $\varphi(k,x)=(\alpha k,\beta x)$. Completeness gives $\alpha=c_k$ for a unique $k\in K$, and the fibre condition is $\pi\beta=c_{\rho(k)}\pi$. Conversely every such pair defines an automorphism of $G$. Therefore

$$
\operatorname{Aut}G\cong\{(k,\beta):\pi\beta=c_{\rho(k)}\pi\}=K\times_QT_Q(P).
$$

The projection $T_Q(P)\to Q$ is onto via $x\mapsto(\pi(x),c_x)$. If $T_Q(P)$ is nilpotent the same argument iterates.

*Isomorphism criterion.* This uses nilpotence, through the identifications of $H(G)$ and $D(G)$. If $\pi'\theta=\pi$, then $(k,x)\mapsto(k,\theta x)$ is an isomorphism. Conversely an isomorphism has the form $(\alpha,\theta)$ with $r_K(\alpha)\,\pi=\pi'\theta$. Completeness gives $\alpha=c_{k_0}$ and $r_K(\alpha)=c_{q_0}$ with $q_0=\rho(k_0)=\pi(x_0)$. Then $\theta'=\theta c_{x_0}^{-1}$ satisfies $\pi'\theta'=\pi$.

*Periodicity.* If the iterates stay nilpotent, return to $P$ over $Q$, and $T_Q(P)\not\cong P$ over $Q$, then (a) and the criterion give a nonconstant periodic tower. Conversely, if the tower of $G=K\times_QP$ is periodic, O5 §§1–2 applied to that cycle show that every member is a fibre product of the same centreless quotient by a nilpotent cover, and O5 (1), read over the transported base of (d), identifies the successor cover with $T_Q(P)$. Induct. For $K=1$ this is the ordinary automorphism tower, and O1 applies.

*Prime functors, not prime groups.* Sylow subgroups of a nilpotent group are characteristic, so $\operatorname{Aut}P=\prod_p\operatorname{Aut}P_p$ and both $\pi$ and $c_q$ split. Hence $T_Q(P)\cong\prod_p T_{Q_p}(P_p)$. The factor $T_1(C_3)$ is $\operatorname{Aut}(C_3)\cong C_2$, a different prime. On a cycle, O5 §3 proves that each local successor is a $p$-group and that no foreign prime recurs, which is the separation used in (d).

### (b)

For $x\in P$, $\beta=c_x$ covers $c_{\pi x}$, so $\operatorname{Inn}Q\le\Lambda(P)$. If $\pi\tilde\beta=\lambda\pi$, then $(q,\beta)\mapsto(\lambda q,\tilde\beta\beta\tilde\beta^{-1})$ is an automorphism of $T_Q(P)$ covering $\lambda$, with inverse built from $\lambda^{-1}$ and $\tilde\beta^{-1}$. Twisting conjugates the lifting group. Thus $|\Lambda|$ is nondecreasing along any orbit of nilpotent covers, and constant on a cycle.

After the transport in (d), $P_{i+1}=T_Q(P_i)$ over one fixed copy of $Q$, so the inclusions are inclusions of subgroups of that $\operatorname{Aut}Q$. Equal finite order forces equality of subgroups. The closing twist normalizes $\Lambda$. Prime splitting of $\Lambda$ is the same product decomposition as in (a). A direct component $P_p=Q_p\times N_p$ admits the lift $\lambda\times\mathrm{id}$.

### (c)

O5 §1 shows that every automorphism of $G_i$ acts on $K$ by an inner automorphism. The hypercentre computation in (a) identifies $H(G_i)$ with $1\times N_i$ using only centrelessness of $K$.

If $r_K(\alpha)\in\Lambda(P_i)$, choose $\beta$ with $\pi_i\beta=r_K(\alpha)\pi_i$. Then $(k,x)\mapsto(\alpha k,\beta x)$ is an automorphism of the fibre product inducing $\alpha$ on $K$, so $\alpha$ is inner. Inner automorphisms of $K$ induce inner automorphisms of $Q$, which lie in $\Lambda$ by (b). This is the displayed preimage equality.

Since $r_K(\operatorname{Inn}K)=\operatorname{Inn}Q$, the preimage equality implies both $\Lambda\cap I_K=\operatorname{Inn}Q$ and $\ker r_K\le\operatorname{Inn}K$. The second is injectivity of $\operatorname{Out}K\to\operatorname{Out}Q$. The first alone does not imply the preimage equality: $D_{10}$ has $Q=C_2$, $\operatorname{Aut}Q=\operatorname{Inn}Q$ of order $1$, and $|\operatorname{Out}D_{10}|=2$, so the intersection condition holds for $\Lambda=\operatorname{Inn}Q$ while the kernel of $r_K$ is not inner. The re-run below records $|\operatorname{Out}D_{10}|=2$ and image order $1$.

If every component is direct, then $\Lambda=\operatorname{Aut}Q$ by (b), so $\operatorname{Aut}K=\operatorname{Inn}K$. A nondirect component has nonabelian $Q_p$ and $C_p=Z(P_p)\cap N_p<N_p$, with $\operatorname{rank}\Omega_1(C_p)\ge d(Q_p)$ (O5 §4). Thus $|N_p|\ge p^{d(Q_p)+1}$. A nonabelian $p$-group has $d\ge2$, so the bound is at least $p^3$.

### (d)

**Lemma R.** Every finite nilpotent $Q$ is $K/\gamma_\infty(K)$ for some nontrivial finite complete $K$.

On the set $Q$, encode each arc $u\to ug$, $g\ne1$, by a fresh path $u-a-b-ug$ with a leaf at $a$ and a pendant path of length $\ell(g)\ge5$ at $b$, the lengths $\ell(g)$ pairwise distinct. Attach four pendant paths of lengths $1,2,3,4$ to each original vertex. Only the original vertices have degree at least four: that degree is $4+2(|Q|-1)$. The two degree-three vertices of an arc are distinguished by the leaf at $a$, which recovers orientation, and by $\ell(g)$, which recovers the label. Pendant paths have no symmetry fixing their attachment. Hence $\operatorname{Aut}X$ is the left regular action of $Q$, including the case $Q=1$, where $X$ is a point with four asymmetric pendants. In particular $X$ is a finite simple graph with no isolated vertex.

Put $L=\prod_{v\in X}L_v$ with each $L_v=\mathrm{GL}_3(2)=\mathrm{PSL}_3(2)$ and $U_v$ its natural module over $\mathbf F_2$. Put

$$
V=\bigoplus_{\{v,w\}\in E(X)} U_v\otimes U_w,\qquad S=V\rtimes L.
$$

The $\mathbf F_2$-algebra generated by $\mathrm{GL}_3(2)$ is all of $M_3(\mathbf F_2)$: transvections give the off-diagonal matrix units after subtracting the identity, and $E_{ij}E_{ji}=E_{ii}$. Tensoring, $L_v\times L_w$ acts on each edge summand with full matrix algebra, so the summand is irreducible with endomorphism ring $\mathbf F_2$. Distinct supports give $V^L=0$ and $[V,L]=V$. Thus $S$ is perfect. An element of $Z(S)$ maps into $Z(L)=1$ and then lies in $V^L$, so $S$ is centreless. The soluble radical is $V$, because $S/V\cong L$ has no nontrivial soluble normal subgroup.

An automorphism of $S$ permutes the simple factors of $L$ and intertwines $V$. Supports force the permutation to be a graph automorphism. Every graph automorphism lifts by transporting factors and tensor coordinates. After removing it, each factor is preserved, and so is each incident summand. The induced automorphism $\alpha$ of $L_v$ therefore preserves the isomorphism type of $U_v$, since the restriction of an incident summand is $U_v^{\,3}$. An intertwiner $t$ then satisfies $\alpha(g)=tgt^{-1}$, so $\alpha$ is inner. After removing these inner automorphisms, the induced map on each edge summand is an $L$-endomorphism, hence scalar. Over $\mathbf F_2$ the only scalar automorphism is the identity, so the action on $V$ is trivial.

The remainder is a change of complement, equivalently a derivation $f:L\to V$. Project to one edge $\{v,w\}$. The group $L_w$ contains an element $b$ of order $7$ acting on $U_w$ without fixed vectors, hence $b-1$ is invertible on the edge summand. Subtract a principal derivation to kill $f(b)$. For $x\in L_v$, commutation with $b$ gives $f(x)=bf(x)$, so $f(x)=0$. The same computation kills $f$ on $L_w$. Any other factor commutes with $L_v$, so its values on this edge are $L_v$-fixed and vanish. Sum over edges. Thus every derivation is principal, and $\operatorname{Out}S\cong\operatorname{Aut}X\cong Q$. A nontrivial graph permutation is not inner, because inner automorphisms of $L$ preserve each factor.

Now $K=\operatorname{Aut}S$ satisfies $K/\operatorname{Inn}S\cong Q$, which is nilpotent, and $\operatorname{Inn}S\cong S$ is perfect. For finite groups, $\gamma_\infty(K)$ is the smallest normal subgroup with nilpotent quotient, so $\gamma_\infty(K)\le\operatorname{Inn}S$. The quotient $\operatorname{Inn}S/\gamma_\infty(K)$ is nilpotent and, as a quotient of a perfect group, perfect, hence trivial. Thus $\gamma_\infty(K)=\operatorname{Inn}S$ and $K/\gamma_\infty(K)\cong Q$.

This subgroup is characteristic. Its centralizer in $K$ is trivial: an automorphism commuting with every inner automorphism is the identity, because $S$ is centreless. Hence $K$ is centreless. Conjugation gives an injection $K\to\operatorname{Aut}(\operatorname{Inn}S)\cong\operatorname{Aut}S=K$, therefore an isomorphism. Any $\varphi\in\operatorname{Aut}K$ restricts on $\operatorname{Inn}S$ to conjugation by some $k\in K$. Then $\varphi c_k^{-1}$ fixes $\operatorname{Inn}S$ pointwise, hence fixes $K$ pointwise by the same centralizer computation. So $K$ is complete. This proves Lemma R.

In particular $Q=1$ is realized by a nontrivial perfect complete group. A nonconstant nilpotent automorphism cycle $P$ then yields the non-nilpotent witness given by the direct product of that group with $P$.

**Transfer.** Choose the identification $K_{i+1}\cong K_i$ to be the inverse of the canonical isomorphism $G_i/H(G_i)\to\operatorname{Aut}(G_i)/H(\operatorname{Aut}G_i)$ of O5 §1, and transport $Q$ along it before closing the cycle. Over that fixed $Q$, O5 (1) gives $P_{i+1}\cong T_Q(P_i)$. An isomorphism $\theta$ over $Q$ induces $(q,\beta)\mapsto(q,\theta\beta\theta^{-1})$ on successors, still over the identity of $Q$. Use these transported iterates, not independently chosen coordinates.

The closing isomorphism $G_n\cong G_0$, read through the accumulated identifications, induces $\alpha\in\operatorname{Aut}K$ and $\theta:P_n\to P_0$ with $r_K(\alpha)\,\pi_n=\pi_0\theta$. Thus $P_n$ is isomorphic over $Q$ to the twist of $P_0$ by $\lambda=r_K(\alpha)^{-1}$. The map $(q,\beta)\mapsto(\lambda^{-1}q,\beta)$ is a group isomorphism $T_Q(P,\lambda\pi)\to T_Q(P,\pi)$ carrying the domain projection to $\lambda^{-1}$ times itself, hence an isomorphism of covers from $T_Q(\tau_\lambda P)$ onto the $\lambda$-twist of $T_Q(P)$. Each period therefore multiplies the closing twist by $\lambda$. If $m$ is the order of $\lambda$, then $T_Q^{\,nm}(P_0)\cong P_0$ over $Q$.

All $P_i$ are nilpotent by O5. A one-step return over $Q$ gives $(k,x)\mapsto(k,\theta x)$, an isomorphism of the original fibre products, with no completeness hypothesis. Thus $T_Q(P_0)\not\cong P_0$ over $Q$, and the same non-return holds for every complete $K'$ with the same $Q$. Part (a) supplies the tower of $K'\times_Q P_i$, of period dividing $nm$.

The three families listed in the claim are exactly the alternatives of O5 §§3–5. Lemma R removes the realizability gap, and nothing else.

### (e)

Apply (c) to the census below. With $Q$ abelian every component is direct, so $K$ is complete. The excluded examples fail the preimage condition, or have abelian $Q$ and are incomplete:

* $A_5$: $Q=1$ and $\operatorname{Out}=C_2$.
* $D_{10}$: $Q=C_2$ and $\operatorname{Out}\to\operatorname{Out}Q$ is not injective.
* $A_4$, $S_3\times S_3$, $A_4\times S_3$ and $C_3^2\rtimes C_8$: injective on outer groups, but $Q$ is abelian, so completeness would be forced.

$S_3$ is complete, so the dihedral exclusion starts at order $10$.

$\square$

## Computational checks

GAP 4.16.1. Scripts in this directory were run with `timeout -s KILL`. Outputs end in `DONE`. The revision re-ran the corrected numerical checks in `N1_rev_check.g` (output `N1_rev_check.out`) and recounted `N1_check_cover64.out` by `N1_rev_hist.py`.

1. **`N1_check_K.g`, confirmed by `N1_ver1_edges.out` and `N1_rev_check.out`.** There are 90 nontrivial centreless groups of order at most $120$. Sylow types of $Q$:

   | Sylow type | Id | Count |
   |---|---|---|
   | $C_2$ | $[2,1]$ | 53 |
   | $C_3$ | $[3,1]$ | 20 |
   | $C_4$ | $[4,1]$ | 11 |
   | $C_2^2$ | $[4,2]$ | 8 |
   | $C_5$ | $[5,1]$ | 3 |
   | $C_7$ | $[7,1]$ | 1 |
   | $C_8$ | $[8,1]$ | 1 |
   | $C_4\times C_2$ | $[8,2]$ | 1 |
   | $D_8$ | $[8,3]$ | 1 |
   | $Q_8$ | $[8,4]$ | 1 |

   The row $[8,2]$ is $C_4\times C_2=\operatorname{SmallGroup}(8,2)$, for the complete group $(120,36)$. It is not $C_2^3=\operatorname{SmallGroup}(8,5)$. Only $(72,40)$ and $(72,41)$ have a nonabelian Sylow subgroup in $Q$.

2. **`N1_check_recursion.g`, with the 15 missing identifications re-run in `N1_rev_check.g`.** Orders agree for every tested nilpotent cover. `IdGroupsAvailable` fails for 15 covers, all of automorphism order $8064$ over $S_3$. The comparison is therefore 138 `IdGroup` checks and 15 order checks, not 153 identification checks.

   | $K$ | Cover orders | Tested | Id unavailable |
   |---|---|---|---|
   | $S_3$ | 4, 8, 16 | 89 | 15, all order 8064 |
   | $S_4$ | 4, 8 | 21 | 0 |
   | $F_{20}$ | 8, 16 | 22 | 0 |
   | $F_{42}$ | 12, 24 | 21 | 0 |

   For each of the 15, the re-run generates a subgroup of $\operatorname{Aut}G$ of order $|\operatorname{Aut}G|$ by the conjugation action of $K$ on the first coordinate and the action of $R=\ker(T_Q(P)\to Q)$ on the second. Here $Q$ is abelian, so $T_Q(P)=Q\times R$ and $K\times_Q T_Q(P)\cong K\times R$. The two actions commute, and each is faithful by surjectivity of the projections and centrelessness of $K$. Order comparison upgrades the 15 checks from orders to isomorphisms. No mismatch.

   Census over all 90 groups: 8 complete, namely $(6,1)$, $(20,3)$, $(24,12)$, $(42,1)$, $(54,6)$, $(110,1)$, $(120,34)$, $(120,36)$; 9 incomplete with $\operatorname{Out}K\to\operatorname{Out}Q$ injective, of which only $(72,40)$ and $(72,41)$ have nonabelian $Q$; 73 fail injectivity. The last class contains the dihedral groups of order $10$ through $118$ in the census, not $S_3$.

3. **`N1_check_lambda.g`.** For $(72,40)$, $\operatorname{Out}K=C_2$, $Q=D_8$ and $I_K=\operatorname{Aut}Q$ has order $8$. For $(72,41)$, $\operatorname{Out}K=S_3$, $Q=Q_8$ and $I_K=\operatorname{Aut}Q$ has order $24$. Hence (c) forces $\Lambda(P_i)=\operatorname{Inn}Q$, of order $4$, for these two bases only. `N1_rev_check.out` records the contrasting $D_{10}$ failure and $T_1(C_3)\cong C_2$.

4. **`N1_check_cover64.out`, recounted by `N1_rev_hist.py`.** Forward iteration of all 408 covers $P\to Q\in\{D_8,Q_8\}$ with $|P|=64$ in the 96 groups passing the centre prefilter, cap $|P|\le4096$, depth $6$. Fates: 209 dead, 78 node, 121 big. Of the 121 big kernels, the first successor has order $512,1024,2048,4096$ in $4,8,80,29$ cases. The second successor has order $2^{18},2^{21},2^{28}$ in $4,101,16$ cases. These are counts of normal kernels, one per catalogue group and subgroup. No orbit repeated. The 121 split as 95 covers of $D_8$ and 26 covers of $Q_8$.

5. **Lift shortlist.** `N1_check_lambda64.out` examines 142 covers in the 30 classes containing the big kernels: all 27 quaternion covers have $|\Lambda|=8$, and of 115 dihedral covers, 71 have $|\Lambda|=4$ and 44 have $|\Lambda|=8$. The per-kernel join in `N1_ver1_covers.out` is consistent with the recount above: among the 121, all 26 quaternion rows and 32 of 95 dihedral rows have $|\Lambda|=8$, and 2 of the remaining 63 fail the split $Z(P)\twoheadrightarrow Z(Q)$. The revision re-ran the successor test on the resulting 61 kernels (`N1_rev_check.out`, agreeing with `N1_ver1_next.out`). Twenty-nine have successor lift order $8$. The other 32 lie in four $\operatorname{Aut}P$-orbits:

   | Group | Multiplicity | Successor | $\|\Lambda\|$ of successor |
   |---|---|---|---|
   | $(64,60)$ | 12 | 2048 | 4 |
   | $(64,62)$ | 4 | 2048 | 4 |
   | $(64,202)$ | 12 | 2048 | 4 |
   | $(64,205)$ | 4 | 2048 | 4 |

   The successor kernel is not central in any of these orbits. This is a finite filter, not a proof of periodicity or divergence. The quaternion exclusion applies only when the base forces $\Lambda=\operatorname{Inn}Q$.

## Relevance

* Part (a) converts a complete-base tower into a statement about nilpotent covers. The isomorphism criterion and the converse periodicity statement require the covers to stay nilpotent, which on a cycle is O5 §§1–2 together with the transport in (d). Off a cycle, $T_Q$ splits as a product of functors but need not preserve primes.
* Lemma R supplies a complete base for every finite nilpotent $Q$. A nonconstant periodic nilpotent $T_Q$-orbit therefore yields a non-nilpotent witness, and a nilpotent witness yields one as well. The converse still leaves three families: ordinary $p$-group cycles, direct shared components, and nondirect components.
* Part (c) is a preimage statement, not an intersection statement. The lifting group is constant on a transported cycle and meets $I_K$ in $\operatorname{Inn}Q$, with trivial extra kernel.
* For $|K|\le120$, ten centreless quotients survive. The two incomplete ones need covers of $D_8$ or $Q_8$ to which no outer automorphism of $Q$ lifts. At order $64$, that constraint leaves 32 kernels in four orbits over $(72,40)$, and excludes every quaternion kernel of that order for $(72,41)$. Larger covers, and the direct and trivial-base families, remain open.
