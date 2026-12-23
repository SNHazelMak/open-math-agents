# Lnd4a (reviser): positive-length no-return by a max-free lap, with the zero-step product and the lap count corrected

Role: REVISER. Repairs `Lnd4a_gen.md` against `Lnd4a_ver1.md` (verdict fixable).
**Status: revised.** The positive-length no-return theorem is sound and is kept.
It is the max-free form of Lnd3b, not a new exclusion. Three gaps are repaired:

1. The chain bound is the single product $|E_k|\ge p\prod_{0\le j<k}|V_j|^{d-1}$, valid for every $k\ge 0$. The draft's split-off factor $p\cdot|V_0|^{d-1}$ is false at $k=0$.
2. The lap count is an integer. $\log_p|N_0|$ need not be an integer.
3. Central $p$-divisibility does not propagate. $C_3^3\twoheadrightarrow C_3^2$ has $|V_0|=3$ and $|V_1|=1$.

Lnd3a(C) is not inverted, and (H) is not replaced by (H\*).

## Claim (self-contained)

**Notation.** A *cover* is a surjective homomorphism $\pi:P\to Q$ of finite groups. Write $N=\ker\pi$ and $c_q(y)=qyq^{-1}$. Composition of maps is left composition.

- The *successor* of $\pi$ is $T_Q(P)=\{(q,f)\in Q\times\operatorname{Aut}(P):\pi\circ f=c_q\circ\pi\}$, with projection $\rho(q,f)=q$.
- Two covers $\pi:P\to Q$ and $\pi':P'\to Q$ are *isomorphic up to base twist* if there exist an isomorphism $\theta:P\to P'$ and an $\alpha\in\operatorname{Aut}(Q)$ with $\pi'\circ\theta=\alpha\circ\pi$.
- For a prime $p$, $d_p(Q)=\dim_{\mathbb F_p}\operatorname{Hom}(Q,C_p)$. Equivalently, $d_p(Q)\ge 2$ if and only if there is a surjection $Q\twoheadrightarrow C_p\times C_p$.
- $V(\pi)=\Omega_1((N\cap Z(P))_p)$ is the set of elements of order dividing $p$ in $N\cap Z(P)$. It is an elementary abelian $p$-group, possibly trivial. Write $V_j=V(\pi_j)$ and $N_j=\ker\pi_j$.
- A subgroup $E\le N$ is *admissible* for $\pi$ if $E$ is elementary abelian of exponent dividing $p$ and $\pi(C_P(E))=Q$.
- An *NDL* in the sense of U2 is a chain $\pi_0,\ldots,\pi_L$ with $L\ge 1$ of covers of one nonabelian $p$-group $Q$ by finite $p$-groups, each $\pi_{j+1}$ isomorphic up to base twist to the successor of $\pi_j$, $\pi_L$ isomorphic up to base twist to $\pi_0$, and no $\pi_j$ direct. Direct means $P\cong Q\times N$ over $Q$. An isomorphism ($N=1$) is direct. This is narrower than an arbitrary periodic orbit of nondirect finite covers.

**Theorem (Lnd4a).** Let $p$ be a prime and let $Q$ be a finite group with $d:=d_p(Q)\ge 2$.

**(A) One-step count.** Let $\pi:P\to Q$ be a cover, $V=V(\pi)$, and $E$ admissible for $\pi$. Let $\Delta:P\to T_Q(P)$ be $x\mapsto(\pi(x),c_x)$, and let $S=\{(1,\tau_u):u\in\operatorname{Hom}(Q,V)\}$ where $\tau_u(x)=x\cdot u(\pi(x))$. Set $E^+=\Delta(E)\cdot S$. Then $E^+$ is admissible for $\rho$, $\Delta(E)\cap S=1$, and
$$
|E^+|\cdot|E\cap V|=|E|\cdot|V|^d.
$$
Hence $|E^+|\ge|E|\cdot|V|^{d-1}$. If $V\ne 1$, then $|E^+|\ge p|E|$.

**(B) Chain bound, including length zero.** Let $k\ge 0$ and let $\pi_0,\ldots,\pi_k$ be covers of the same $Q$ such that each $\pi_{j+1}$ is isomorphic up to base twist to the successor of $\pi_j$, and $V(\pi_0)\ne 1$. Then $\ker\pi_k$ contains an admissible subgroup $E_k$ with
$$
|E_k|\ \ge\ p\prod_{0\le j<k}|V_j|^{d-1}\ \ge\ p^{1+(d-1)\cdot\#\{j<k:V_j\ne 1\}}.
$$
The $k=0$ case is $|E_0|\ge p$, and the empty product is $1$. If $V_j\ne 1$ for every $j<k$, then $|E_k|\ge p^{1+k(d-1)}$. A sufficient condition for that is: each $P_j$ with $j<k$ is a $p$-group with nontrivial kernel. This does not require $P_k$ to be a $p$-group, and it does not assert $V_k\ne 1$.

The split-off expression $p\cdot|V_0|^{d-1}\cdot\prod_{0<j<k}|V_j|^{d-1}$ agrees with the single product for $k\ge 1$, and is not a lower bound at $k=0$. Counterexample: the coordinate projection $C_2^3\twoheadrightarrow C_2^2$ has $|N_0|=|V_0|=2$ and $d=2$, so the split-off factor is $4>|N_0|$, while the single product is $2$.

**(C) Positive-length return.** Let $L\ge 1$ and let $\pi_0,\ldots,\pi_L$ be covers of $Q$ such that each $\pi_{j+1}$ is isomorphic up to base twist to the successor of $\pi_j$, and $\pi_L$ is isomorphic up to base twist to $\pi_0$. If $p$ divides $|N_0\cap Z(P_0)|$, then these hypotheses are impossible.

The iteration count is an integer. Two legal choices, starting from an admissible subgroup of order $p$ in $V_0$, are $m=|N_0|$ and $m=\lfloor\log_p|N_0|\rfloor$. In the first, the $m$-fold lap has order at least $p^{m+1}>m$. In the second, $p^m\le|N_0|<p^{m+1}$. The real number $\log_p|N_0|$ is not a legal count: the cover $C_2^2\times C_6\twoheadrightarrow C_2^2$ has kernel order $6$.

**(D) Non-propagation.** Central $p$-divisibility does not pass to successors. For the coordinate projection $C_3^3\twoheadrightarrow C_3^2$, $|V_0|=3$, but the group of automorphisms inducing the identity on the quotient has order $18$ and trivial centre. Since the base is abelian, the successor is the direct product of the base with that group, so $V_1=1$. Only admissibility and the inequality of (A) pass to the successor. One strict factor on a whole lap is a property of the lap, not a pointwise property of later kernels.

**(E) U2-NDLs.** No NDL exists, over a nonabelian $p$-group of any nilpotency class, including a constant nondirect orbit ($L=1$). Indeed $d\ge 2$ by the Burnside basis theorem, and a nontrivial normal subgroup of a $p$-group meets the centre, so (C) applies at level $0$.

This does not exclude a periodic orbit of nondirect finite covers that fails the U2 hypotheses. In particular it does not exclude an orbit in which $p$ divides $|N\cap Z(P)|$ at no level. If some level $k$ of a cycle of length $L\ge 1$ does satisfy the divisibility hypothesis, relabel so that level is $0$: follow the given successor isomorphisms from $k$ to $L$, apply the return isomorphism $P_L\to P_0$, then follow successor isomorphisms from $0$ to $k$. Each step is an isomorphism up to a base automorphism, and the composite base automorphism lies in $\operatorname{Aut}(Q)$, so the relabelled chain satisfies (C). Thus $p$ divides $|N\cap Z(P)|$ at no level of such a cycle. Lnd3b §3 already records this every-level form via $m_p$. The Lean statement (G) does not use the relabelling: it keeps the divisibility hypothesis at index $0$ and requires $L\ge 1$.

**(F) (H) and (H\*) are incomparable. Lnd3a(C) is not inverted.** Write (H\*) for "$p$ divides $|N\cap Z(P)|$". Write (H) for Lnd3a's section condition: a homomorphic section $s$ with $[s(Q'),N]=1$ and $[s(Q),Z(N)]=1$.

- The identity cover of $D_8=\operatorname{SmallGroup}(8,3)$ has (H) via the identity section, and has trivial kernel, so it does not have (H\*). Thus (H\*) is not weaker than (H).
- The central quotient $D_{16}\twoheadrightarrow D_8=\operatorname{SmallGroup}(8,3)$ has kernel equal to the centre, so it has (H\*). It has no homomorphic section: it has three subgroups of index $2$, each contains the centre, and there is no complement. Thus (H\*) does not imply (H).
- Lnd3a(C) says that an NDL has **no** (H)-level. It does not say that every NDL has an (H)-level. The open residue of Lnd3a was whether a class $\ge 3$ NDL must have an (H)-level. For U2-NDLs that question is vacuous, because (E) says no such orbit exists. Vacuity of the residue does not rewrite Lnd3a(C), and (H) is not replaced by (H\*) inside Lnd3a's argument.

**(G) Lean-ready form of (C).** Fix a prime $p$, an integer $L\ge 1$, a finite group $Q$ admitting a surjective homomorphism onto $C_p\times C_p$, finite groups $P_0,\ldots,P_L$, and surjective homomorphisms $\pi_j:P_j\to Q$. Suppose that for each $j<L$ there exist an isomorphism $\theta_j:T_Q(P_j)\xrightarrow{\sim}P_{j+1}$ and $\alpha_j\in\operatorname{Aut}(Q)$ with $\pi_{j+1}\circ\theta_j=\alpha_j\circ\rho_j$; that there exist an isomorphism $\theta:P_L\xrightarrow{\sim}P_0$ and $\alpha\in\operatorname{Aut}(Q)$ with $\pi_0\circ\theta=\alpha\circ\pi_L$; and that $p$ divides the cardinality of $\ker\pi_0\cap Z(P_0)$. Then False.

At $L=0$ the successor quantifiers are empty. The identity isomorphism of a cover with $p$ dividing $|\ker\pi\cap Z(P)|$ satisfies every remaining condition and is not a contradiction. The hypothesis $L\ge 1$ is essential. So are surjectivity of each $\pi_j$ and the requirement that $\theta$ be an isomorphism.

No maximum, no transfer, and no invariant $m_p$ is used in (A)–(C) or (G). The same $E^+$ and the same exact count are already in Lnd3b §2 before that paper maximises. The global assertion of `L_nondirect` is Lnd3b §4; it is not part of (G).

## Proof

Throughout, $\pi:P\to Q$ is a cover with kernel $N$, $V=V(\pi)$, $T=T_Q(P)$, and $\rho:T\to Q$.

**Step 0.** $T$ is a subgroup of the direct product $Q\times\operatorname{Aut}(P)$: if $\pi\circ f=c_q\circ\pi$ and $\pi\circ g=c_{q'}\circ\pi$, then $\pi\circ(f\circ g)=c_q\circ c_{q'}\circ\pi=c_{qq'}\circ\pi$, and $\pi\circ f^{-1}=c_{q^{-1}}\circ\pi$. The kernel of $\rho$ is $R=\{(1,f):\pi\circ f=\pi\}$. The diagonal $\Delta(x)=(\pi(x),c_x)$ is a homomorphism into $T$, because $\pi\circ c_x=c_{\pi(x)}\circ\pi$, and $\rho\circ\Delta=\pi$, so $\rho$ is surjective. Its kernel is $\{x:\pi(x)=1,\ c_x=\mathrm{id}\}=N\cap Z(P)$.

**Step 1: shears.** Let $U=\operatorname{Hom}(Q,V)$. If $r=\log_p|V|$, then $V\cong C_p^r$ and $U\cong\operatorname{Hom}(Q,C_p)^r$, so $|U|=(p^d)^r=|V|^d$. This count uses only the definition of $d$ and does not need $Q$ abelian. For $u\in U$ set $\tau_u(x)=x\cdot u(\pi(x))$.

$\tau_u$ is an endomorphism because $u(\pi(x))$ is central. It is injective: $\tau_u(x)=1$ forces $x=u(\pi(x))^{-1}\in V\le N$, hence $\pi(x)=1$ and $x=1$. Finiteness gives an automorphism, and $\pi\circ\tau_u=\pi$. The inverse automorphism is $\tau_{u^{-1}}$. The map $u\mapsto\tau_u$ is a homomorphism for pointwise multiplication in $U$, and it is injective because $\pi$ is surjective. Thus $S=\{(1,\tau_u):u\in U\}$ is elementary abelian of order $|V|^d$ inside $R$.

$S$ centralises $\Delta(P)$. For $x,y\in P$ and $u\in U$, centrality of $u(\pi(y))$ gives $c_x(\tau_u(y))=c_x(y)\cdot u(\pi(y))$. The same centrality, together with $u(\pi(xyx^{-1}))=u(\pi(y))$, gives $\tau_u(c_x(y))=c_x(y)\cdot u(\pi(y))$. Thus $\tau_u c_x=c_x\tau_u$, so $(1,\tau_u)$ commutes with $\Delta(x)$.

**Step 2: one-step lemma.** Let $E$ be admissible and $H=C_P(E)$, so $\pi(H)=Q$. Set $E^+=\Delta(E)\cdot S$.

- $\Delta(E)\le\ker\rho$, because $E\le N$.
- $\Delta(E)\cap S=1$. If $\Delta(e)=(1,\tau_u)$ with $e\in E$, then $c_e$ fixes $H$ pointwise, so $\tau_u$ fixes $H$ pointwise, so $u$ vanishes on $\pi(H)=Q$, so $u=1$ and $\Delta(e)=1$.
- $E^+$ is elementary abelian: $\Delta(E)$ and $S$ are elementary abelian, $S$ centralises $\Delta(E)$, and $(ab)^p=a^pb^p$ when $a$ and $b$ commute.
- $\Delta(H)$ centralises $E^+$, because $H$ centralises $E$ and $S$ centralises $\Delta(P)$. Also $\rho(\Delta(H))=\pi(H)=Q$. Thus $E^+$ is admissible for $\rho$.
- $E\cap\ker\Delta=E\cap Z(P)$. Since $E\le N$ has exponent dividing $p$, this equals $E\cap V$. Therefore $|\Delta(E)|=|E|/|E\cap V|$ and, with the trivial intersection,
$$
|E^+|=|\Delta(E)|\cdot|S|=|E|\cdot|V|^d/|E\cap V|.
$$
- $|E\cap V|\le|V|$, so $|E^+|\ge|E|\cdot|V|^{d-1}$. If $V\ne 1$ and $d\ge 2$, then $|V|^{d-1}\ge p$, so $|E^+|\ge p|E|$.

**Step 3: base twist.** If $\theta:P\to P'$ is an isomorphism and $\alpha\in\operatorname{Aut}(Q)$ satisfies $\pi'\circ\theta=\alpha\circ\pi$, and $E$ is admissible for $\pi$, then $\theta(E)$ is admissible for $\pi'$. Indeed $\theta(E)\le\ker\pi'$, $\theta(E)$ is elementary abelian, $C_{P'}(\theta(E))=\theta(C_P(E))$, and $\pi'(\theta(C_P(E)))=\alpha(Q)=Q$. Orders are preserved. In particular $|V(\pi')|=|V(\pi)|$.

**Step 4: the chain bound.** Assume $V_0\ne 1$. Choose $v\in V_0$ of order $p$ and set $E_0=\langle v\rangle$. Then $E_0$ is admissible: it lies in $N_0$, has order $p$, and $C_{P_0}(E_0)=P_0$ because $v$ is central. This is the $k=0$ case, $|E_0|=p$.

Let $E_{j+1}$ be the image of $E_j^+$ under a chosen isomorphism, up to base twist, from the successor of $\pi_j$ onto $P_{j+1}$. Steps 2 and 3 give admissibility of $E_{j+1}$. For the first step, $E_0\le V_0$ and $|E_0\cap V_0|=p$, so the exact formula yields $|E_1|=|V_0|^d\ge p\cdot|V_0|^{d-1}$. For $j\ge 1$, Step 2 gives $|E_{j+1}|\ge|E_j|\cdot|V_j|^{d-1}$. Therefore, for every $k\ge 0$,
$$
|E_k|\ge p\prod_{0\le j<k}|V_j|^{d-1}.
$$
Each factor $|V_j|^{d-1}$ is an integer, equal to $1$ if $V_j=1$, and at least $p^{d-1}$ if $V_j\ne 1$. That is the second inequality of (B).

If $P_j$ is a $p$-group and $N_j\ne 1$, the class equation gives $N_j\cap Z(P_j)\ne 1$, so $V_j\ne 1$. Applied for all $j<k$, this yields $|N_k|\ge|E_k|\ge p^{1+k(d-1)}$. The same lower bound holds whenever $V_j\ne 1$ for all $j<k$, whether or not those groups are $p$-groups.

**Step 5: positive-length return.** Assume the hypotheses of (C), and write $N_0=\ker\pi_0$. Cauchy's theorem supplies $v\in N_0\cap Z(P_0)$ of order $p$, so $V_0\ne 1$ and $|N_0|\ge p$. Let $\theta:P_L\to P_0$ be an isomorphism with $\pi_0\circ\theta=\alpha\circ\pi_L$. Define $\Phi$ on admissible subgroups of $\pi_0$ by running Steps 2 and 3 from level $0$ to level $L$ and transporting back by $\theta$. Then $\Phi(E)$ is admissible for $\pi_0$, hence $\Phi(E)\le N_0$, and
$$
|\Phi(E)|\ge|E|\prod_{j<L}|V_j|^{d-1}\ge|E|\cdot|V_0|^{d-1}\ge p|E|.
$$
The product contains the $j=0$ factor because $L\ge 1$. Every later factor is an integer at least $1$, so no hypothesis on $V_j$ for $j\ge 1$ is used. This is not a claim that those $V_j$ are nontrivial.

Start with $E_0=\langle v\rangle$, of order $p$. Each application of $\Phi$ multiplies the order by an integer at least $p$, and the image remains an admissible subgroup of the same cover $\pi_0$. Thus $|\Phi^m(E_0)|\ge p^{m+1}$.

Take the integer $m=|N_0|$. Then $p^{m+1}>m$. Indeed $p\ge 2$ and $m\ge p\ge 2$, and $2^{n}\ge n+1$ for every integer $n\ge 1$ by induction (base $n=1$; if $2^n\ge n+1$ then $2^{n+1}\ge 2n+2\ge n+2$). Applied at $n=m+1$ this is $2^{m+1}\ge m+2>m$, so $p^{m+1}\ge 2^{m+1}>m$. But $\Phi^m(E_0)\le N_0$, so its order cannot exceed $|N_0|$. This contradiction proves (C).

The same contradiction is reached with the integer $m=\lfloor\log_p|N_0|\rfloor$: that integer satisfies $p^m\le|N_0|<p^{m+1}$, so $|\Phi^m(E_0)|\ge p^{m+1}>|N_0|$. For $|N_0|=6$ and $p=2$, this $m$ equals $2$ and $p^{m+1}=8$. The draft's unsubstituted $\log_2 6$ is not an iteration count.

**Proof of (D).** Let $Q=C_3^2$, $P=Q\times C_3$, and let $\pi$ be projection onto $Q$. Then $N=C_3=V_0$. An automorphism inducing the identity on $P/N$ has, in a basis with last vector spanning $N$, the shape $(x,n)\mapsto(x,\lambda n+v\cdot x)$ with $\lambda\in\mathbb F_3^\times$ and $v\in\mathbb F_3^2$. There are $2\cdot 9=18$ such maps; GAP records that the group $R$ they form has order $18$ and trivial centre. Since $Q$ is abelian, $c_q=\mathrm{id}$ for every $q$, so $T_Q(P)=Q\times R$ and $\ker\rho\cap Z(T)=Z(R)=1$. Hence $V_1=1$.

**Proof of (E).** Let the chain be an NDL. Then $Q$ is a nonabelian $p$-group, so $Q/\Phi(Q)$ is elementary abelian of rank at least $2$, and $d_p(Q)\ge 2$. Each $P_j$ is a $p$-group. Nondirectness at level $0$ forces $N_0\ne 1$, because $N_0=1$ means $\pi_0$ is an isomorphism, hence direct. A nontrivial normal subgroup of a $p$-group meets the centre, so $p$ divides $|N_0\cap Z(P_0)|$. Part (C) applies. The nilpotency class of $Q$ is not used.

**Proof of (F), group-theoretic half.** For the identity cover of $D_8$, $N=1$ and the identity section satisfies (H) vacuously on $N$, while no prime divides $|N\cap Z(P)|$. For $D_{16}$, the centre has order $2$ and the quotient is $D_8$. A homomorphic section would be a subgroup of order $8$ meeting the centre trivially. There is none. Equivalently, each of the three index-$2$ subgroups contains the centre, so none maps isomorphically onto the quotient.

## Relation to Lnd3a / Lnd3b / Lnp2

- **Lnd3b (verified, round 22) already proves the return theorem.** Lnd3b §2 constructs this same $E^+$, proves $\Delta(E)\cap S=1$, and proves the exact count $|E^+|\cdot|E\cap V|=|E|\cdot|V|^d$ for an arbitrary admissible subgroup, before maximising. Its inequality $|V|\,m_p(\pi^+)\ge|V|^d\,m_p(\pi)$ makes $m_p$ strictly increase on any edge with $V\ne 1$ and $d\ge 2$. Periodicity forbids even one such edge, including for non-$p$-group intermediate covers and for base twists. Parts (A)–(C) are the constructive, maximum-free iteration of that argument: from a single central element of order $p$, rather than from a subgroup of maximal order. They are recorded because the iteration uses only successor, centraliser, and cardinality, which is the shape wanted in Lean. They are not a new exclusion.
- **Lnd3a (verified).** Lnd3a proves propagation of (H), a strict local inequality under a central-section hypothesis, and (C): a periodic orbit with one (H)-level is direct, so an NDL has no (H)-level. The existence of an (H)-level for class $\ge 3$ was left open. For U2-NDLs that existence question is now vacuous by (E), equivalently by Lnd3b. The vacuity statement in the draft inverted Lnd3a(C); (F) corrects it. (H) still does not propagate from (H\*), and (H\*) does not propagate along $T_Q$.
- **Lnp2 (verified).** Lnp2 excludes NDLs over class-two bases by producing an (H)-level. Part (E) subsumes that NDL statement for every class, by the Lnd3b route rather than by producing (H).
- **Global `L_nondirect`.** U2(C) is conditional on the other leaves. The unconditional mathematical reduction is Lnd3b §4: apply the return theorem to the nilpotent covers supplied by N1f/S1, then use N1f(a4),(c),(d). That transfer is not reproved here and is not formalised by (G). (G) is only the local positive-length statement.

## Computational checks (actually run)

Re-run in this revision under GAP 4.16.1, from `g23`, with `timeout -s KILL` inside the GAP runtime shell. Author scripts: `timeout -s KILL 900` and `-o 8g`. Boundary script: `timeout -s KILL 120` and `-o 1g`. Outputs: `Lnd4a_rev_check2.out`, `Lnd4a_rev_check3.out`, `Lnd4a_rev_check.out`.

**Author chains, re-run.** `Lnd4a_check2.g` and `Lnd4a_check3.g` call `ScreenSelfTest`, build the successor, the diagonal, and the shears, and check admissibility, $\Delta(E)\cap S=1$, the exact formula, and $|E_k|\ge p^{1+k(d-1)}$ when every $V_j\ne 1$. That last bound is the second inequality of (B) under the extra hypothesis $V_j\ne 1$; at $k=0$ it asks only for order $p$, so these scripts do not see the false split-off factor. They remain valid checks of (A) and of (B) on positive-length chains with every $V_j\ne 1$.

`Lnd4a_check3.g`, verbatim rerun:

```
SELFTEST OK
[ "Q[ 81, 7 ]", [ 243, 3 ], [ 81, 7 ], 3, 2, [ 0, 243, 3, 3, 3, 3, 3, 729, 9, 9 ], [ 1, 729, 9, 9, 9, true ], true ]
[ "Q[ 81, 8 ]", [ 243, 4 ], [ 81, 8 ], 3, 2, [ 0, 243, 3, 3, 3, 3, 3, 729, 9, 9 ], [ 1, 729, 9, 9, 9, true ], true ]
[ "Q[ 81, 9 ]", [ 243, 3 ], [ 81, 9 ], 3, 2, [ 0, 243, 3, 3, 3, 3, 3, 729, 9, 9 ], [ 1, 729, 9, 9, 9, true ], true ]
[ "Q[ 81, 10 ]", [ 243, 5 ], [ 81, 10 ], 3, 2, [ 0, 243, 3, 3, 3, 3, 3, 729, 9, 9 ], [ 1, 729, 9, 9, 9, true ], true ]
chains tested: 4  all bounds hold: true
d=1 control:
[ "ctrl[27,2]", [ 27, 2 ], [ 9, 1 ], 1, 1, [ 0, 27, 3, 3, 3, 3, 3, 54, 3, 3 ], [ 1, 54, 6, 1, 3, 3, 3, 54, 3, 3 ], [ 2, 54, 6, 3, 3, false ], true ]
DONE
```

On each class-3 base of order $81$, $|E|$ goes from $3$ to $9=|V_0|^d$, matching Step 2, and the exhaustive $m_p$ equals the explicit $|E^+|$. The $d=1$ control $C_9\times C_3\twoheadrightarrow C_9$ has $V_1=1$ and no growth. So $d\ge 2$ is necessary for the strict step.

`Lnd4a_check2.g`, rerun: all $11$ rows match `Lnd4a_check2.out` and end in `true` (`chains tested: 11  all bounds hold: true`). Six two-step chains over $D_{16}$, $SD_{16}$, $Q_{16}$ give $|E|$ equal to $2$, then $4$, then $16$, against the bound $2$, $4$, $8$. The level-$2$ kernels have order $96$ and are not $p$-groups; the bound still holds because it never required those kernels to be $p$-groups. Four further class-3 chains of orders $32$ and the $d=3$ bases $(32,43)$, $(32,44)$ give $|E_1|=|V_0|^d\in\{4,8\}$. The $d=1$ controls $C_8\twoheadrightarrow C_4$ and $C_4\times C_2\twoheadrightarrow C_4$ stay at $|E|=2$. The same benign unbound-global warning at `Lnd4a_check2.g:86` is printed; it does not affect the rows.

**Boundary script `Lnd4a_rev_check.g`, verbatim rerun** (the three repaired points, plus (F)):

```
k0 C2^3->C2^2 |N|=2 |V|=2 d=2 old=4 corrected=2
prop C3^3->C3^2 |V0|=3 |R|=18 |Z(R)|=1
nonint |N|=6 floor(log2 |N|)=2 p^(m+1)=8 p^(|N|+1)=128
id D8 order 8 Id [ 8, 3 ]
D16/cen Id [ 8, 3 ] |cen|=2 complements 0 index2 3 all contain cen true
REV BOUNDARY PASS
```

Read as follows. The draft factor $4$ does not fit in the kernel of $C_2^3\twoheadrightarrow C_2^2$; the corrected $k=0$ bound is $2$. The successor of $C_3^3\twoheadrightarrow C_3^2$ has relative automorphism group of order $18$ and trivial centre, so $V_1=1$. For kernel order $6$, $\lfloor\log_2 6\rfloor=2$ and both integer counts $8$ and $128$ exceed $6$. The identity cover of $(8,3)$ is the (H)-without-(H\*) example. The central quotient of $D_{16}$ is $(8,3)$, has no complement, and all three index-$2$ subgroups contain the centre: (H\*) without (H).

**Independent screen already on disk.** `Lnd4a_ver1.out` ends in `VERIFIER PASS`: $7607$ admissible subgroups of covers of orders $8,12,16,18,24,27,32$, including $396$ noncentral ones, satisfy the exact formula and the one-step lower bound. That screen tests (A), which this revision does not change. It was not re-executed here. The chain scripts and the boundary script were.

## Relevance

- The local statement that can be formalised without a maximum is (G): a return of length at least $1$, up to base twist, with one central element of order $p$ in the kernel of level $0$ and with $d_p(Q)\ge 2$, is impossible. The quantitative companion is the single product in (B), including length zero.
- The draft's claim that central divisibility propagates is withdrawn. The lap uses one strict factor at the starting level. Later factors contribute at least $1$ and may equal $1$, as in (D).
- U2-NDLs are excluded in every class. Arbitrary periodic nondirect covers that never meet the central $p$-divisibility hypothesis are not excluded by this note.
- (H) and (H\*) stay incomparable. Lnd3a(C) still says that an NDL has no (H)-level. The only vacuous question is whether a class $\ge 3$ U2-NDL must have such a level.
- Nothing here discharges N1f/S1 or formalises `L_nondirect`. That global conclusion remains the one written in Lnd3b §4.
