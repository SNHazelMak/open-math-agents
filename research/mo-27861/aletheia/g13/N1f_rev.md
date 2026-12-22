# N1f — Revised cover recursion, with a two-step bound for nondirect components

This is the final version of the round-12 theorem N1, based on `g12/N1_rev.md`.

* **ver1 repairs, carried over from N1_rev and re-checked:**
  * realisation Lemma R;
  * nilpotence of the iterates on a cycle;
  * transported coordinates and the closing twist;
  * the preimage form of (c);
  * the corrected census numbers.
* **ver2 repairs, made here:**
  * the word **nonconstant** is now in the converse of (d), with a proof;
  * the histogram regex is now whitespace-tolerant (`N1f_hist.py`);
  * the direction of the O5 citation and the meaning of "functor" are stated explicitly;
  * the census is stated as **nontrivial centreless groups of order $\le120$**.
* **Reviser corrections:** the completeness hypothesis is explicit in (a2)–(a3), and the converse in (d) is explicitly about a nonconstant non-nilpotent cycle.
* **New parts (f) and (g):** applying the shear argument at two successive levels proves
  \[
  |N_{i,p}|\ge p^{\,2d(Q_p)^2-d(Q_p)+1}.
  \]
  Thus every member of a periodic tower having a nondirect component has order at least $9216$, not merely $2304$. This also kills the four residual orbits of N1(e).

## Notation

The notation follows g11/O5.

**Setting.** Consider a finite periodic tower $G_{i+1}=\operatorname{Aut}G_i$ with non-nilpotent members.
* $K=G_i/Z_\infty(G_i)$ is centreless and invariant.
* $Q=K/\gamma_\infty(K)$, and $G_i=K\times_Q P_i$.
* $\pi_i:P_i\to Q$ is a nilpotent cover with kernel $N_i\cong Z_\infty(G_i)$ (O5 §§1–2).

**The successor group and the lifting group.** For a surjection $\pi:P\to Q$ put

$$
T_Q(P)=\{(q,\beta)\in Q\times\operatorname{Aut}P:\ \pi\beta=c_q\pi\}\xrightarrow{(q,\beta)\mapsto q}Q,
\qquad
\Lambda(P)=\{\lambda\in\operatorname{Aut}Q:\ \exists\beta\in\operatorname{Aut}P,\ \pi\beta=\lambda\pi\}.
$$

**Subgroups attached to a cover.**
* $R=R(P)=\{\beta\in\operatorname{Aut}P:\pi\beta=\pi\}$, identified with $\ker(T_Q(P)\to Q)$.
* $\Delta(P)=\{(\pi x,c_x):x\in P\}$.
* $C=Z(P)\cap N$.
* $M=\{n\in Z(N):[P,n]\le C\}$.
* $d(X)$ is the minimal number of generators.

**Maps.** $r_K:\operatorname{Aut}K\to\operatorname{Aut}Q$ is induced by $\rho:K\to Q$, and $I_K=r_K(\operatorname{Aut}K)$.

**Isomorphism and twist.**
* Covers $\pi,\pi'$ are *isomorphic over $Q$* if $\pi'\theta=\pi$ for some isomorphism $\theta$.
* The *twist* of $(P,\pi)$ by $\lambda$ is $(P,\lambda\pi)$.

**Components.** A component at $p$ is **direct** if $P_p\cong Q_p\times N_p$ over $Q_p$ (O5 §4).

**Shears.** For $u\in\operatorname{Hom}(Q,C)$ put $\tau_u(x)=x\,u(\pi x)$, and let $S=\{\tau_u\}$.

**Conventions.** $c_q(y)=qyq^{-1}$, $H(X)=Z_\infty(X)$ and $D(X)=\gamma_\infty(X)$. All groups are finite.

## Claim

**Theorem N1f.**

**(a) Recursion.**

**(a0) Any centreless base.** Let $K$ be any centreless group, $\rho:K\to Q=K/\gamma_\infty(K)$, and $\pi:P\to Q$ any nilpotent cover. Then

$$
\operatorname{Aut}(K\times_QP)\cong\{(\alpha,\beta)\in\operatorname{Aut}K\times\operatorname{Aut}P:\ r_K(\alpha)\pi=\pi\beta\},
\qquad
|\operatorname{Aut}(K\times_QP)|=|\ker r_K|\cdot|I_K\cap\Lambda(P)|\cdot|R(P)|.
$$

**(a1) Complete base.** If $K$ is complete, then

$$
\operatorname{Aut}(K\times_QP)\cong K\times_QT_Q(P),
$$

with no cycle hypothesis and no nilpotence of $T_Q(P)$ needed.

**(a2) Isomorphism criterion (complete $K$ only).** Keep the completeness hypothesis of (a1). For nilpotent $P$ and $P'$,

$$
K\times_QP\cong K\times_QP'\iff P\cong P'\text{ over }Q.
$$

**(a3) Periodicity (complete $K$ only).** If all iterates $T_Q^{\,i}(P)$ are nilpotent, the tower is $K\times_QT_Q^{\,i}(P)$. It is periodic and nonconstant if and only if all three of the following hold:
* the iterates stay nilpotent;
* the orbit returns to $P$ over $Q$;
* $T_Q(P)\not\cong P$ over $Q$.

**(a4) Functoriality and prime splitting.**
* $T_Q$ is a functor on the groupoid of covers of $Q$ and their isomorphisms over $Q$.
* On nilpotent input, $T_Q(P)\cong\prod_pT_{Q_p}(P_p)$ as functors.
* A factor need not be a $p$-group: $T_1(C_3)\cong C_2$.
* Each local successor is a $p$-group *on a cycle* (O5 §3).

**(b) Lifting monotonicity.**
* $\operatorname{Inn}Q\le\Lambda(P)\le\Lambda(T_Q(P))$.
* $\Lambda(P,\lambda\pi)=\lambda\Lambda(P,\pi)\lambda^{-1}$.
* In the transported coordinates of (d), the subgroups $\Lambda(P_i)$ coincide around a cycle.
* $\Lambda=\prod_p\Lambda_p$, and $\Lambda_p=\operatorname{Aut}Q_p$ for every direct component.

**(c) Rigidity of $K$.** On every periodic tower with non-nilpotent members,

$$
r_K^{-1}(\Lambda(P_i))=\operatorname{Inn}K.
$$

This is equivalent to the conjunction of $\Lambda(P_i)\cap I_K=\operatorname{Inn}Q$ and $\ker r_K\le\operatorname{Inn}K$. The intersection condition alone is weaker; $D_{10}$ shows this.

Consequences:
* $K$ is complete unless some component is nondirect.
* A nondirect component satisfies the two-step bound of (f): $|N_p|\ge p^{2d(Q_p)^2-d(Q_p)+1}$ at every level.

**(d) Realisation and transfer.**
* **Lemma R.** Every finite nilpotent $Q$ is $K/\gamma_\infty(K)$ for a nontrivial complete $K$.
* **Transfer.** On a nonconstant periodic tower of period $n$, transported coordinates give $P_{i+1}\cong T_Q(P_i)$ over a fixed $Q$. The cycle closes up to a twist $\lambda\in\operatorname{Aut}Q$ of order $m$, and $T_Q^{\,nm}(P_0)\cong P_0$ over $Q$.
* **Other bases.** For every complete $K'$ with $K'/\gamma_\infty K'\cong Q$, the groups $K'\times_QP_i$ form a nonconstant periodic tower of period dividing $nm$.
* **Converse.** Every **nonconstant non-nilpotent** cycle has at least one nonconstant prime component: some $p$ with $T_{Q_p}(P_{0,p})\not\cong P_{0,p}$ over $Q_p$.

The remaining local problems are:
1. ordinary $p$-group cycles ($Q_p=1$);
2. direct shared components;
3. nondirect components.

**(e) Census, nontrivial centreless $K$ of order $\le120$.** There are 90 such groups. Only ten survive (c) and O5 §4.

* **Eight complete groups with abelian $Q$:** $S_3$, $F_{20}$, $S_4$, $F_{42}$, $(54,6)$, $F_{110}$, $(120,34)$ and $(120,36)$. Every component is direct.
* **Two incomplete groups:** $(72,40)$ with $Q=D_8$, and $(72,41)$ with $Q=Q_8$. For both, $r_K$ is onto $\operatorname{Aut}Q$.

The census extends to 104 centreless $K$ of non-prime-power order $\le143$. In that range, $(72,40)$ and $(72,41)$ are still the only ones with a nonabelian Sylow subgroup in $Q$.

**(f) Shear bound for nondirect components.** Let $\pi:P\to Q$ be any cover of $p$-groups. Then:
1. $u\mapsto\tau_u$ is an injective homomorphism $\operatorname{Hom}(Q,C)\to R$, so $S\cong\operatorname{Hom}(Q,C)$ is abelian.
2. $S$ centralises $\operatorname{Inn}P$ and $\Delta(P)$, and is normal in $T_Q(P)$.
3. $I_N=\{c_n:n\in N\}\le R$ has $I_N\cong N/C$, centralises $S$, and $S\cap I_N\cong M/C$. Hence $|S\,I_N|=|S|\,|N:M|$.
4. If $R=S$, then $R\le Z(T_Q(P))$, so the successor cover has **central** kernel.

Now take a nondirect $p$-component of a periodic tower, with $d=d(Q_p)\ge2$. At **every** level $i$,

$$
|N_{i+1,p}|=|R_i|\ \ge\ |\operatorname{Hom}(Q_p,C_i)|\cdot\max\bigl(p,\ |N_{i,p}:M_i|\bigr)\ \ge\ p^{d^2+1}.
$$

In particular $R_i\ne S_i$. In addition, $N_{i+1,p}$ contains the abelian normal subgroup $S_i\cong\operatorname{Hom}(Q_p,C_i)$ of order $\ge p^{d^2}$, and that subgroup centralises $\Delta(P_{i,p})\cong P_{i,p}/C_i$, which maps onto $Q_p$.

Moreover the bound can be iterated once. If $r_i=\dim_{\mathbf F_p}\Omega_1(C_i)$, then, at every level,

$$
|N_{i,p}|\ge p^{\,1+d r_{i-2}+(d-1)r_{i-1}}
\ge p^{\,2d^2-d+1}.
$$

For $p=2$ and $d\ge2$ this gives $|N_{i,p}|\ge2^7$.

**(g) Size and structure obstruction for nondirect components.** Suppose a periodic tower, constant or not, has a nondirect component.
1. Every member has order $\ge9216=72\cdot2^7$. In particular, **no member has order $\le9215$**.
2. A member $G_i$ of order $<18432$ has order exactly $9216$, with $K\in\{(72,40),(72,41)\}$, $p=2$, $Q=Q_2\in\{D_8,Q_8\}$, $N_i=N_{i,2}$ of order $128$ and $|P_i|=1024$. Equality forces $r_{i-2}=r_{i-1}=2$ and $|S_{i-1}|=16$. If every member stays below $18432$, equality also gives $|N_i:M_i|=8$ at every level.
3. Conversely, over $K=(72,40)$ or $(72,41)$, every periodic tower has a nondirect $2$-component. Hence $|N_{i,2}|\ge128$ at **every** level, and no level has a cover $P$ of order $\le512$.

   This rules out all of N1(e)'s 32 residual kernels in the four orbits over $(64,60)$, $(64,62)$, $(64,202)$ and $(64,205)$: none of them lies on a cycle.

**What remains open (precisely).**
1. **Nondirect components with $|N_p|\ge p^{\,2d^2-d+1}$.** The smallest permitted numerical case is $|P|=1024$ over $D_8$ or $Q_8$ with $|N|=128$, over $(72,40)$ or $(72,41)$, giving members of order $9216$.
   * No contradiction to equality is known.
   * Bases $K$ of order $\ge144$ are not classified.
2. **Direct shared components**, including the twisted dynamics of O5 §§3–5.
3. **Ordinary $p$-group cycles** ($Q=1$).
4. **No monotonicity bound $|R|\ge|N|$ is proved.** $|\operatorname{Hom}(Q,C)|$ can be smaller than $|C|$ when $\exp C>\exp Q^{\rm ab}$.

## Proof

### (a)

Let $G=K\times_QP=\{(k,x):\rho k=\pi x\}$, with $N=\ker\pi$. Both projections are onto.

**Hypercentre and residual (centreless $K$ suffices).**
* $(k,x)(1,n)(k,x)^{-1}=(1,xnx^{-1})$, so $G$ acts on $1\times N$ through $P$.
* $N\cap Z_j(P)$ gives a $G$-central series of $1\times N$, so $1\times N\le H(G)$.
* The image of $H(G)$ in $K$ is hypercentral normal, so it lies in $H(K)=Z(K)=1$. Thus $H(G)=1\times N$.
* $D(K)\times1$ is the kernel of $G\to P$, and $P$ is nilpotent, so $D(G)\le D(K)\times1$. The image of $D(G)$ in $K$ is $D(K)$, so $D(G)=D(K)\times1$.
* Both are characteristic, and $G\hookrightarrow G/H(G)\times G/D(G)=K\times P$.

**(a0).** By the above, every $\varphi\in\operatorname{Aut}G$ has the form $(k,x)\mapsto(\alpha k,\beta x)$ with $\alpha\in\operatorname{Aut}K$ and $\beta\in\operatorname{Aut}P$. Preserving $G$ means $\rho\alpha k=\pi\beta x$ whenever $\rho k=\pi x$, that is, $r_K(\alpha)\pi=\pi\beta$. Conversely, every such pair defines an automorphism of $G$.

Count the pairs by fibres over $\lambda=r_K(\alpha)$:
* $\lambda$ must lie in $I_K\cap\Lambda(P)$;
* there are $|\ker r_K|$ choices of $\alpha$ and $|R|$ choices of $\beta$ over each such $\lambda$.

**(a1).** If $K$ is complete, then $\alpha=c_k$ for a unique $k$ and $r_K(c_k)=c_{\rho k}$. The pairs are therefore $K\times_QT_Q(P)$. The projection $T_Q(P)\to Q$ is onto via $x\mapsto(\pi x,c_x)$.

**(a2).**
* If $\pi'\theta=\pi$, then $(k,x)\mapsto(k,\theta x)$ is an isomorphism.
* Conversely, an isomorphism has the form $(\alpha,\theta)$ with $r_K(\alpha)\pi=\pi'\theta$, using the characteristic subgroups above. Here $P$ and $P'$ must be nilpotent.
* Then $\alpha=c_{k_0}$, $q_0=\rho k_0=\pi x_0$, and $\theta c_{x_0}^{-1}$ is an isomorphism over $Q$.

**(a3).**
* **Forward direction.** Use (a1) and (a2).
* **Converse.** This direction passes from groups to covers, and it is the one that uses O5. Assume the tower of $G=K\times_QP$ is periodic. O5 §§1–2 show that every member is a fibre product of the invariant centreless $K$ with a nilpotent cover. O5 (1), read in the transported coordinates of (d), identifies the successor cover with $T_Q$ of the previous one. In particular all iterates are nilpotent.

**(a4).**
* An isomorphism $\theta$ over $Q$ induces $(q,\beta)\mapsto(q,\theta\beta\theta^{-1})$, which is an isomorphism $T_Q(P)\to T_Q(P')$ over $Q$. Composition is respected, so $T_Q$ is a functor on the groupoid of covers of $Q$.
* Sylow subgroups of a nilpotent $P$ are characteristic, so $\operatorname{Aut}P=\prod\operatorname{Aut}P_p$. The defining equation also splits by primes.
* $T_1(C_3)=\operatorname{Aut}C_3\cong C_2$.
* O5 §3 gives prime separation on cycles.

### (b)

* $c_x$ covers $c_{\pi x}$, so $\operatorname{Inn}Q\le\Lambda(P)$.
* If $\pi\tilde\beta=\lambda\pi$, then $(q,\beta)\mapsto(\lambda q,\tilde\beta\beta\tilde\beta^{-1})$ is an automorphism of $T_Q(P)$ covering $\lambda$. Hence $\Lambda(P)\le\Lambda(T_QP)$.
* Twisting conjugates $\Lambda$.
* In the transported coordinates of (d), the groups $\Lambda(P_i)$ form an increasing chain of subgroups of one fixed $\operatorname{Aut}Q$. The chain is periodic up to conjugation by the closing twist, which preserves order. Equal orders force equality.
* For a direct component, $\lambda\times\mathrm{id}$ lifts $\lambda$.

### (c)

* By O5 §1, every automorphism of $G_i$ induces an inner automorphism of $K\cong G_i/H(G_i)$.
* If $r_K(\alpha)\in\Lambda(P_i)$, pick $\beta$ with $\pi_i\beta=r_K(\alpha)\pi_i$. By (a0), $(\alpha,\beta)\in\operatorname{Aut}G_i$, so $\alpha\in\operatorname{Inn}K$.
* Conversely, $r_K(\operatorname{Inn}K)=\operatorname{Inn}Q\le\Lambda$.

**Equivalence.**
* "$\Rightarrow$": $r_K(\operatorname{Inn}K)=\operatorname{Inn}Q$ gives $\Lambda\cap I_K=\operatorname{Inn}Q$. Also $\ker r_K\subseteq r_K^{-1}(\Lambda)=\operatorname{Inn}K$.
* "$\Leftarrow$": if $r_K(\alpha)\in\Lambda$, then $r_K(\alpha)\in\Lambda\cap I_K=\operatorname{Inn}Q=r_K(\operatorname{Inn}K)$. So $\alpha\in\operatorname{Inn}K\cdot\ker r_K=\operatorname{Inn}K$.

**$D_{10}$.** Here $Q=C_2$ and $\operatorname{Aut}Q=1$, so the intersection condition holds. But $|\operatorname{Out}D_{10}|=2$ and $\ker r_K\not\le\operatorname{Inn}K$.

**Completeness.** If all components are direct, then $\Lambda=\operatorname{Aut}Q$ by (b). Hence $r_K^{-1}(\Lambda)=\operatorname{Aut}K=\operatorname{Inn}K$. The bound for nondirect components is proved in (f).

### (d)

**Lemma R.** The proof is that of `g12/N1_rev.md` §(d), unchanged.
* $X$ is an asymmetric-decorated Cayley graph with $\operatorname{Aut}X\cong Q$.
* $S=V\rtimes L$ with $L=\prod_v\mathrm{GL}_3(2)$ and $V=\bigoplus_{\{v,w\}}U_v\otimes U_w$.
* $S$ is perfect and centreless, with $\operatorname{Out}S\cong\operatorname{Aut}X\cong Q$. This uses: automorphisms permute the factors as graph automorphisms; factor automorphisms are inner because $U_v$ is preserved; edge summands are absolutely irreducible over $\mathbf F_2$; every derivation is principal, using an element of order $7$ acting fixed-point-freely.
* $K=\operatorname{Aut}S$ is complete, and $\gamma_\infty(K)=\operatorname{Inn}S$ because $\operatorname{Inn}S$ is perfect and $K/\operatorname{Inn}S\cong Q$ is nilpotent.

**Transfer.**
* Identify $K_{i+1}\cong K_i$ by the inverse of the canonical $G_i/H(G_i)\to\operatorname{Aut}G_i/H(\operatorname{Aut}G_i)$ of O5 §1, and transport $Q$ along it.
* Over this fixed $Q$, O5 (1) gives $P_{i+1}\cong T_Q(P_i)$. All $P_i$ are nilpotent by O5 §2.
* The closing isomorphism $G_n\cong G_0$ induces $\alpha\in\operatorname{Aut}K$ and $\theta$ with $r_K(\alpha)\pi_n=\pi_0\theta$. So $P_n$ is the $\lambda$-twist of $P_0$, with $\lambda=r_K(\alpha)^{-1}$.
* The map $(q,\beta)\mapsto(\lambda^{-1}q,\beta)$ is an isomorphism of covers $T_Q(\lambda\text{-twist of }P)\to\lambda\text{-twist of }T_Q(P)$. Hence each period multiplies the twist by $\lambda$, and $T_Q^{\,nm}(P_0)\cong P_0$ over $Q$.
* **Non-return.** A one-step return $T_Q(P_0)\cong P_0$ over $Q$ would give $G_1\cong G_0$ via $(k,x)\mapsto(k,\theta x)$. The tower is nonconstant, so this is impossible, and the same holds for every complete $K'$.
* (a1) supplies the tower for $K'$.

**Converse, with "nonconstant" (ver2 fix).** Suppose that $T_{Q_p}(P_{0,p})\cong P_{0,p}$ over $Q_p$ for every $p$. By (a4), $T_Q(P_0)\cong\prod_pT_{Q_p}(P_{0,p})\cong P_0$ over $Q$, which contradicts the non-return. So some prime component is nonconstant. By O5 §§3–5, each such component is of type 1, 2 or 3 in the list after (d).

### (e)

The census is unchanged from N1_rev; see Checks 1 and 3.
* For abelian $Q$, every component is direct, so $K$ is complete.
* The 80 excluded groups either fail injectivity of $\operatorname{Out}K\to\operatorname{Out}Q$, or have abelian $Q$ and are incomplete. Examples:
  * $A_5$, $D_{10}$, $A_4$, $S_3\times S_3$, $A_4\times S_3$;
  * $C_3^2\rtimes C_8$.

### (f)

Let $P$ be a $p$-group, $\pi:P\to Q$ onto, $N=\ker\pi$ and $C=Z(P)\cap N$.

**Part 1: shears form an abelian subgroup of $R$.**
* $\tau_u(xy)=xy\,u(\pi x)u(\pi y)=x\,u(\pi x)\,y\,u(\pi y)$, because $u(\pi x)\in C\le Z(P)$.
* If $\tau_u(x)=1$, then $x\in C\le N$, so $\pi x=1$ and $x=1$. Thus $\tau_u\in\operatorname{Aut}P$.
* $\pi\tau_u=\pi$ because $u$ takes values in $N$, so $\tau_u\in R$.
* $\tau_u\tau_v(x)=x\,v(\pi x)\,u(\pi x)=\tau_{uv}(x)$, using $\pi v=1$. So $u\mapsto\tau_u$ is a homomorphism.
* It is injective, since $\tau_u=1$ forces $u\circ\pi=1$, hence $u=1$ because $\pi$ is onto.
* Therefore $S\cong\operatorname{Hom}(Q,C)$, which is abelian.

**Part 2: $S$ centralises $\operatorname{Inn}P$ and $\Delta(P)$, and is normal in $T_Q(P)$.**
* $\tau_uc_x(y)=xyx^{-1}u(\pi(xyx^{-1}))=xyx^{-1}u(\pi y)=c_x\tau_u(y)$. Here $u$ is a homomorphism into an abelian group, and $u(\pi y)$ is central.
* So $S$ centralises $\operatorname{Inn}P$, and therefore centralises $\Delta(P)$ inside $T$.
* For $(q,\beta)\in T$: $\beta\tau_u\beta^{-1}(x)=x\cdot\beta\bigl(u(c_q^{-1}\pi x)\bigr)$. Here $\beta(C)=C$, because $\beta$ preserves $N=\ker\pi$ (as $\pi\beta=c_q\pi$) and $Z(P)$.
* Hence $\beta\tau_u\beta^{-1}=\tau_{\beta\circ u\circ c_q^{-1}}\in S$.

**Part 3: inner automorphisms by $N$.**
* $\pi c_n=c_{\pi n}\pi=\pi$, so $I_N\le R$. The kernel of $n\mapsto c_n$ on $N$ is $C$, so $I_N\cong N/C$.
* $I_N$ centralises $S$ by Part 2.
* Suppose $c_n=\tau_u$. Then $[n,x]:=nxn^{-1}x^{-1}=u(\pi x)\in C$ for all $x$, and $[n,y]=u(1)=1$ for $y\in N$. So $n\in Z(N)$ and $[P,n]\le C$, that is, $n\in M$.
* Conversely, for $n\in M$, $x\mapsto[n,x]$ is a homomorphism $P\to C$: $[n,xy]=[n,x]\,x[n,y]x^{-1}=[n,x][n,y]$, since the values are central. It kills $N$ because $n\in Z(N)$, so it factors through $Q$, and $c_n$ is a shear.
* Hence $S\cap I_N\cong M/C$ and $|SI_N|=|S||N:C|/|M:C|=|S||N:M|$.

**Part 4: $R=S$ forces a central successor kernel.**
* $T=\Delta(P)\,R$, because $(q,\beta)=(\pi x,c_x)(1,c_x^{-1}\beta)$ with $\pi x=q$.
* If $R=S$, then $R$ is abelian and centralises $\Delta(P)$, so $R\le Z(T)$.

**The bound at every level.** Fix a nondirect $p$-component of a periodic tower. On a cycle, the local successor is a $p$-group (O5 §3), and $P_{i+1,p}\cong T_{Q_p}(P_{i,p})$ over $Q_p$ ((d), (a4)). So $N_{i+1,p}\cong R_i$. By O5 §4, a nondirect component is nondirect at every level.
1. **$R_i\ne S_i$.** Otherwise $N_{i+1,p}$ is central in $P_{i+1,p}$ by Part 4. Then by O5 §4 (the case $N\le Z(P)$), the component is direct at level $i+2$. By O5 §4 propagation and periodicity, it is direct throughout, which is a contradiction. Hence $|R_i|\ge p\,|S_i|$, and by Part 3 also $|R_i|\ge|S_iI_N|=|S_i||N_{i,p}:M_i|$.
2. **$|S_i|\ge p^{d^2}$.** By O5 (2), $r=\operatorname{rank}\Omega_1(C_i)\ge d$. Then $|S_i|=|\operatorname{Hom}(Q_p,C_i)|\ge|\operatorname{Hom}(Q_p/\Phi(Q_p),\Omega_1C_i)|=p^{dr}\ge p^{d^2}$, by the Burnside basis theorem. Here $d\ge2$ because $Q_p$ is nonabelian (O5 §4).
3. **Every level.** Every level is the successor of the previous one on the cycle, so the inequality holds at every level.
4. **Structure.** $S_i\trianglelefteq T$ is abelian and centralises $\Delta(P_{i,p})\cong P_{i,p}/C_i$, which projects onto $Q_p$.

**Two-step bound.** Put $r_i=\dim_{\mathbf F_p}\Omega_1(C_i)$. Let

$$
A=\Omega_1(S_{i-1})\le R_{i-1}=N_i.
$$

Then $|A|=p^{d r_{i-1}}$, and Part 2 says that $A$ centralises $\Delta(P_{i-1})$. Since $R_{i-1}$ and $\Delta(P_{i-1})$ generate $P_i$, an element of $A$ centralises $P_i$ exactly when it centralises $N_i$. Thus

$$
A\cap Z(N_i)=A\cap C_i.
$$

As $C_i\le M_i\le Z(N_i)$, this also gives $A\cap M_i=A\cap C_i$. Since $A$ is elementary abelian and

$$
|A\cap C_i|\le|\Omega_1(C_i)|=p^{r_i},
$$

we have $|A:A\cap M_i|\ge p^{d r_{i-1}-r_i}$.

If $N_i$ is nonabelian, then $AM_i$ is an abelian proper subgroup of $N_i$, so

$$
|N_i:M_i|\ge p\,|A:A\cap M_i|.
$$

If $N_i$ is abelian, then $A\le Z(N_i)=N_i$, and the preceding centralisation statement gives $A\le C_i$, so $|A:A\cap M_i|=1$. Therefore in both cases

$$
\max\bigl(p,|N_i:M_i|\bigr)
\ge p\,|A:A\cap M_i|
\ge p^{1+d r_{i-1}-r_i}.
$$

Apply the one-step product bound to level $i$. It follows that

$$
|N_{i+1,p}|
\ge |S_i|\,\max\bigl(p,|N_i:M_i|\bigr)
\ge p^{1+d r_{i-1}+(d-1)r_i}.
$$

Finally $r_{i-1},r_i\ge d$ by O5 §4, hence

$$
|N_{i+1,p}|\ge p^{2d^2-d+1}.
$$

Reindexing gives the claimed bound at every level.

### (g)

Write $|G_i|=|K|\cdot|N_i|$, where $N_i=\prod_pN_{i,p}$. Let the nondirect component be at $p$, with $d\ge2$. Then $K$ is centreless and nontrivial, hence non-nilpotent, so $|K|$ is not a prime power. Also $p^3\le|Q_p|$, and $|Q_p|$ divides $|K|$.

**Part 1: $|G_i|\ge9216$.** Split into cases.

| Case | Bound on $\|K\|$ | Bound on $\|N_{i,p}\|$ | Resulting bound on $\|G_i\|$ |
|---|---|---|---|
| $p$ odd | $\ge2p^3\ge54$ | $\ge p^7\ge2187$ by (f) | $\ge118098$ |
| $p=2$, $d\ge3$ | $\ge3\cdot16$ ($\|Q_2\|\ge16$) | $\ge2^{16}$ | $\ge3145728$ |
| $p=2$, $d=2$ | $\ge72$ (Check 1) | $\ge2^7$ | $\ge72\cdot128=9216$ |

In the case $p=2$, $d=2$: $8\mid|K|$ and $|K|$ is not a power of $2$. Check 1 lists every centreless group of non-prime-power order $\le143$, and the only ones with a nonabelian Sylow subgroup in $Q$ are $(72,40)$ and $(72,41)$.

**Part 2: members of order below $18432$.**
* If $|G_i|<18432=2\cdot9216$, then $|K|<144$. So $K\in\{(72,40),(72,41)\}$ by Check 1, with $Q\in\{D_8,Q_8\}$.
* Since $128\le|N_i|<256$, necessarily $|N_i|=|N_{i,2}|=128$ and $|P_i|=1024$.
* Equality in the two-step bound for $N_i$ forces $r_{i-2}=r_{i-1}=2$. For $Q^{\rm ab}\cong C_2^2$, equality also gives $|S_{i-1}|=16$.
* If every member is $<18432$, the same equality argument at the next level gives $|N_i:M_i|=8$ at every level.

**Part 3: bases $(72,40)$ and $(72,41)$.**
* $r_K$ is onto $\operatorname{Aut}Q$ (Check 1: $|I_K|=8$, respectively $24$).
* So (c) forces $\Lambda(P_i)=\operatorname{Inn}Q$, of order $4<|\operatorname{Aut}Q|$.
* A direct $2$-component would have $\Lambda_2=\operatorname{Aut}Q$ by (b). So the $2$-component is nondirect, and $|N_{i,2}|\ge2^{2\cdot2^2-2+1}=128$ at every level by (f). Hence $|P_i|\ge8\cdot128=1024$.
* N1(e)'s residual kernels have $|N|=8$, so they lie on no cycle.

$\square$

## Computational checks

GAP 4.16.1, every run under `timeout -s KILL`. All files are in this directory, and all outputs end in `DONE` or the screen line.

1. **`N1f_check1.g` → `N1f_check1.out`.** All centreless $K$ of non-prime-power order $\le143$.
   * There are 104 such groups.
   * Those with a nonabelian Sylow subgroup in $Q=K/\gamma_\infty K$ are exactly:

     | $K$ | $Q$ | $d$ | $\|\operatorname{Out}K\|$ | $\|\operatorname{Aut}Q\|$ | $\|I_K\|$ | $\|\operatorname{Inn}Q\|$ |
     |---|---|---|---|---|---|---|
     | $(72,40)$ | $D_8$ | 2 | 2 | 8 | 8 | 4 |
     | $(72,41)$ | $Q_8$ | 2 | 6 | 24 | 24 | 4 |

   * $\min|K|\,2^{2d^2-d+1}=9216$.
2. **`N1f_lib.g` and `N1f_check2.g`: the shear lemma (f), Parts 1–4, on every cover $P\to P/N$ of $p$-groups with nonabelian quotient.**
   * For every cover, the script asserts:
     * shears are automorphisms in $R$, and $|S|=|\operatorname{Hom}(Q,C)|$;
     * $S$ is abelian, centralises $\operatorname{Inn}P$, and is normal in $R$;
     * $|I_N|=|N:C|$ and $I_N\le R$;
     * $|SI_N|=|S||N:M|$, and it divides $|R|$;
     * $|S|\ge p^{dr}$;
     * $R=S\Rightarrow R$ abelian.
   * Results:

     | Order | Output file | Covers | Violations | Noncentral $N$ | $R=S$ (noncentral $N$) | $\|R:S\|$ histogram (noncentral $N$) | $\min\|R\|/\|N\|$ |
     |---|---|---|---|---|---|---|---|
     | 16 | `N1f_check2_small.out` | 11 | 0 | — | — | — | — |
     | 32 | `N1f_check2_small.out` | 198 | 0 | 55 | 0 | $\{2:9,\ 4:33,\ 8:13\}$ | 2 |
     | 81 | `N1f_check2_small.out` | 16 | 0 | — | — | — | — |
     | 64 | `N1f_check2_64.out` | 3214 | 0 | 1555 | 2 | $\{1:2,\ 2:143,\ 4:629,\ 8:437,\ 16:255,\ 24:27,\ 32:62\}$ | 2 |
     | 243 | `N1f_check2_243.out` | 398 | 0 | 113 | 0 | $\{3:14,\ 6:12,\ 9:25,\ 18:24,\ 27:26,\ 54:12\}$ | 3 |

   * $R=S$ does occur off cycles (twice at order 64). In both cases $R$ is abelian, as Part 4 predicts. (f) rules such covers out only *on* a nondirect cycle.
3. **`N1f_hist.py` → `N1f_hist.out`.** This is the ver2-corrected recount of `g12/N1_check_cover64.out`, with a whitespace-tolerant regex and asserts.
   * Fates: big 121, dead 209, node 78.
   * First-successor orders $512,1024,2048,4096$ occur $4,8,80,29$ times.
   * Second-successor orders $2^{18},2^{21},2^{28}$ occur $4,101,16$ times.
   * The 121 kernels split as $95$ covers of $D_8$ and $26$ of $Q_8$.
   * Lambda rows: 30 rows from 25 sources. The superset counts are $(D_8,4){:}71$, $(D_8,8){:}44$, $(Q_8,8){:}27$, total 142.
   * The script prints `ASSERTS OK`.
   * These figures agree with N1_rev. By (g)(3) they are now moot for cycles.
4. **`N1f_screen.g` → `N1f_screen.out`.** Self-contained, about 100 s; it prints `SCREEN PASS`.
   This is a screen of local identities and their arithmetic consequences, not a search for periodicity.
   * The shear lemma on all covers of orders 16, 32 and 81.
   * The census to order 143, with the two-step bound $9216$ and $Q\in\{D_8,Q_8\}$.
   * The exponent arithmetic for the two-step inequality, including the strict branch $N/M$ and the $N$-abelian branch.
   * Direct covers $Q\times N$, for $Q\in\{D_8,Q_8\}$ and $|N|\le8$, have $\Lambda=\operatorname{Aut}Q$.
   * The count (a0) $|\operatorname{Aut}(K\times_QP)|=|\ker r_K||I_K\cap\Lambda||R|$, by direct `AutomorphismGroup` computations on 53 fibre products. The bases are:
     * the incomplete $(72,40)$ and $(72,41)$ with covers of order 16;
     * the complete $S_3$ and $S_4$ with covers of orders 4 and 8, where the count reduces to (a1).
   * An earlier screen draft wrongly tested $|K||R|$ for the *incomplete* bases. It failed 8 times, which is consistent with (a0) versus (a1), and was corrected to (a0).
5. **Inherited, unchanged:** `g12/N1_check_K.g`, `N1_check_recursion.g`, `N1_check_lambda.g` and `N1_rev_check.g`. These cover the census to 120, the recursion over $S_3$, $S_4$, $F_{20}$ and $F_{42}$ (153 covers), and $D_{10}$ and $T_1(C_3)$.

## Relevance

* **N1 is revised.** Every reported gap is closed. (a0) gives the exact automorphism group of $K\times_QP$ for *any* centreless base. Parts (a2)–(a3) explicitly retain the completeness hypothesis, and (d) applies to nonconstant non-nilpotent cycles.
* **Answer to the round question.** No periodic tower with a nondirect component has a member of order below $9216$. A member below $18432$ must sit over $(72,40)$ or $(72,41)$, with $|P|=1024$ and $|N|=128$.
* **Exceptional bases.** Over these two bases the bound holds at every level. So all of N1's order-64 residue is excluded, not merely filtered.
* **Remaining open cases.** Non-nilpotent cycles now need one of:
  1. a direct shared component;
  2. an ordinary $p$-group cycle;
  3. a nondirect component with members of order $\ge9216$.

  The former order-$2304$ search target is eliminated. The first numerical nondirect target is now the equality case of order $9216$.
