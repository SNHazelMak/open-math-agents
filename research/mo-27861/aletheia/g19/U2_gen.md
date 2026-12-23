# U2: central automorphisms lift to every successor, and an exact reduction of `L_nondirect`

Role: generator (obstruct), round 19. Target leaf: `L_nondirect` in `lean/Skeleton.lean`.

## Claim

**Notation.** All groups are finite. For a surjective homomorphism ("cover") $\pi:P\to Q$:

* $c_q(y)=qyq^{-1}$;
* $R(P)=\{\beta\in\operatorname{Aut}P:\pi\beta=\pi\}$;
* $\Lambda(P)=\{\lambda\in\operatorname{Aut}Q:\exists\beta\in\operatorname{Aut}P,\ \pi\beta=\lambda\pi\}$, the automorphisms of $Q$ that lift;
* the **successor** is $T_Q(P)=\{(q,\beta)\in Q\times\operatorname{Aut}P:\pi\beta=c_q\pi\}$, with $\pi_T(q,\beta)=q$;
* $\operatorname{Aut}_c(Q)=\{\lambda\in\operatorname{Aut}Q:\ q^{-1}\lambda(q)\in Z(Q)\ \forall q\}$, the central automorphisms.

Two covers $\pi:P\to Q$ and $\pi':P'\to Q$ are **isomorphic over $Q$** if there is an isomorphism $\theta:P\to P'$ with $\pi'\theta=\pi$. A cover is **direct** if it is isomorphic over $Q$ to $\mathrm{pr}_1:Q\times N\to Q$ for some $N$. A group $G$ is **on a cycle** (`OnCycle`) if $\operatorname{Aut}G\not\cong G$ and $\operatorname{Aut}^n G\cong G$ for some $n\ge2$.

A **nondirect local orbit (NDL)** is a tuple $(p,Q,\pi_0:P_0\to Q,L)$ satisfying all of the following:

* $p$ is a prime and $Q$ is a **nonabelian** $p$-group;
* $P_0$ is a $p$-group, $\pi_0$ is onto, and $L\ge2$;
* the iterates $(P_{j+1},\pi_{j+1})=(T_Q(P_j),\pi_T)$ are $p$-groups for $0\le j<L$;
* $P_L\cong P_0$ over $Q$, but $P_1\not\cong P_0$ over $Q$;
* no $P_j$ is direct over $Q$.

**Theorem U2.**

**(A) Unconditional successor lemma.** Let $\pi:P\to Q$ be any surjection of finite groups and $T=T_Q(P)$. Then:

* **(A1)** $\pi_T$ is onto with kernel $1\times R(P)$, so $|T|=|Q|\,|R(P)|$.
* **(A2)** $z\mapsto(z,\mathrm{id})$ is an injective homomorphism $Z(Q)\to Z(T)$ with $\pi_T(z,\mathrm{id})=z$. Thus $Z(Q)$ lifts to a central subgroup of $T$ that maps isomorphically onto $Z(Q)$.
* **(A3)** $\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)\le\Lambda(T)$. Explicitly, if $\lambda(q)=qf(q)$ with $f(Q)\le Z(Q)$, then $\Phi_f(q,\beta)=(qf(q),\beta)$ is an automorphism of $T$ with $\pi_T\Phi_f=\lambda\pi_T$.

Neither (A2) nor (A3) holds for arbitrary covers. For example, some cover of $Q=$ `SmallGroup(16,3)` by a group of order 32 has $\operatorname{Aut}_c(Q)\not\le\Lambda(P)$, and some cover of $D_8$ by a group of order 16 does not lift $Z(D_8)$ centrally.

**(B) New necessary condition on the base.** Let $G$ be a non-nilpotent group on a cycle. Put $K=G/Z_\infty(G)$, $Q=K/\gamma_\infty(K)$, and let $r_K:\operatorname{Aut}K\to\operatorname{Aut}Q$ be the induced map. Then every $\alpha\in\operatorname{Aut}K$ with $r_K(\alpha)\in\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)$ is inner. Equivalently, $\ker r_K\le\operatorname{Inn}K$ and $r_K(\operatorname{Aut}K)\cap\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)=\operatorname{Inn}(Q)$. In particular, if $\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)=\operatorname{Aut}(Q)$ (for example if $Q$ is abelian), then $K$ is complete.

**(C) Exact reduction of `L_nondirect`.**

* **(C1)** Let $G$ be a non-nilpotent group on a cycle. Then at least one of the following holds:
  * (i) some $p$-group $H$ is on a cycle;
  * (ii) some $K'\times X$ is on a cycle, where $K'$ is complete with $|K'^{\rm ab}|$ even and $X$ is a 2-group;
  * (iii) an NDL $(p,Q,P_0,L)$ exists, with $Q$ the Sylow $p$-subgroup of $K/\gamma_\infty(K)$ for $K=G/Z_\infty(G)$.
* **(C2)** Conversely, let $(p,Q,P_0,L)$ be any NDL and let $K$ be complete with $K/\gamma_\infty(K)\cong Q$; such a $K$ exists by N1f Lemma R. Then $G=K\times_QP_0$ is non-nilpotent and on a cycle, and $G\not\cong K''\times N$ for every complete $K''$ and nilpotent $N$.

Consequently, with the Skeleton leaves `L_two`, `L_odd` and `L_twist` as hypotheses, `L_nondirect` holds if and only if no NDL exists, for any prime.

**(D) Structure of every NDL.** At every level $j$:

* $\ker\pi_j$ is not central in $P_j$;
* $Z(Q)$ lifts to a central subgroup of $P_j$ mapped isomorphically onto $Z(Q)$;
* $\Lambda(P_j)=\Lambda$ is independent of $j$, and $\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)\le\Lambda$.

Lean-shaped form, stated relative to the Skeleton definitions:

```lean
-- (A3), unconditional
theorem central_lifts_to_successor {P Q : Type} [Group P] [Group Q] [Finite P]
    (π : P →* Q) (hπ : Function.Surjective π) (l : MulAut Q)
    (hc : ∀ q, q⁻¹ * l q ∈ Subgroup.center Q) :
    ∃ Φ : MulAut (Succ π), (succProj π).comp Φ.toMonoidHom = l.toMonoidHom.comp (succProj π)
-- (C) the reduction; NDL p is the Prop "a nondirect local orbit at p exists"
theorem nondirect_iff
    (two : ∀ (G : Type) [Group G], OnCycle G → ¬ IsPGroup 2 G)
    (odd : ∀ (p : ℕ) (G : Type) [Group G], p.Prime → p ≠ 2 → OnCycle G → ¬ IsPGroup p G)
    (twist : ∀ (G K N : Type) [Group G] [Group K] [Group N], OnCycle G → DirectShape G K N →
        Even (Nat.card (Abelianization K)) → False) :
    (∀ (G : Type) [Group G], OnCycle G → ¬ Group.IsNilpotent G →
        (∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) → False)
      ↔ ∀ p, p.Prime → ¬ NDL p
```

Here `Succ π` is the subgroup $\{(q,\beta)\mid \forall x,\ \pi(\beta x)=q\,\pi(x)\,q^{-1}\}$ of `Q × MulAut P`, and `succProj` is the first projection.

## Proof

Sources (all verified, round 13–18 files):

* S1 = `g15/S1_gen.md` §1 eqs. (2)–(4) and §2;
* N1f = `g13/N1f_rev.md` (a0)–(a4), (b)–(d);
* O5 (3), §§3–5, as summarised and cited in S1 §§1–2;
* D1(a),(b), as cited in S1 §2.

### (A)

**(A1).** $T$ is a subgroup: if $\pi\beta=c_q\pi$ and $\pi\beta'=c_{q'}\pi$, then $\pi\beta\beta'=c_q\pi\beta'=c_qc_{q'}\pi=c_{qq'}\pi$. Closure under inverses holds similarly.

$\pi_T$ is a homomorphism by definition. It is onto because $\Delta(x)=(\pi x,c_x)\in T$, since $\pi c_x=c_{\pi x}\pi$.

Its kernel is $\{(1,\beta):\pi\beta=\pi\}=1\times R(P)$. This gives the order formula.

**(A2).** For $z\in Z(Q)$ we have $c_z=\mathrm{id}$, so $(z,\mathrm{id})\in T$. The map is an injective homomorphism. Also
$$(z,\mathrm{id})(q,\beta)=(zq,\beta)=(qz,\beta)=(q,\beta)(z,\mathrm{id}),$$
so its image is central and maps onto $Z(Q)$ under $\pi_T$. S1 §1 already notes this section.

**(A3).** Inner automorphisms lift: conjugation by any $t\in T$ with $\pi_T(t)=q$ covers $c_q$ (by A1, such $t$ exists); this is also N1f(b).

Now let $\lambda\in\operatorname{Aut}_c(Q)$ and set $f(q)=q^{-1}\lambda(q)\in Z(Q)$. Then $f$ is a homomorphism, because $f(Q)$ is central:
$$qq'f(qq')=\lambda(qq')=qf(q)q'f(q')=qq'f(q)f(q').$$

Define $\Phi_f(q,\beta)=(qf(q),\beta)$.

* **Well defined.** $c_{qf(q)}=c_qc_{f(q)}=c_q$, so $\pi\beta=c_{qf(q)}\pi$, hence $\Phi_f(T)\subseteq T$.
* **Homomorphism.**
  $$\Phi_f\big((q,\beta)(q',\beta')\big)=(qq'f(q)f(q'),\beta\beta')=(qf(q)\,q'f(q'),\beta\beta')=\Phi_f(q,\beta)\Phi_f(q',\beta').$$
* **Injective.** Suppose $\Phi_f(q,\beta)=(1,\mathrm{id})$. Then $\beta=\mathrm{id}$, so $\lambda(q)=qf(q)=1$, and $q=1$ because $\lambda$ is injective.

Since $T$ is finite, $\Phi_f$ is an automorphism. By construction $\pi_T\Phi_f=\lambda\pi_T$, so $\lambda\in\Lambda(T)$. Finally, $\Lambda(T)$ is a subgroup, so it contains $\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)$.

**Invariance.** $\Lambda$ is invariant under isomorphism over $Q$: if $\pi'\theta=\pi$ and $\pi\beta=\lambda\pi$, then $\pi'(\theta\beta\theta^{-1})=\lambda\pi'$. Under a twist $\pi\mapsto\mu\pi$, $\Lambda$ is conjugated by $\mu$ (N1f(b)). The subgroup $\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)$ is normal in $\operatorname{Aut}Q$, since $\mu c_q\mu^{-1}=c_{\mu q}$ and $\mu(\cdot)$ preserves $Z(Q)$. So (A3) holds for every cover isomorphic to a successor over $Q$, even up to a twist.

The two "fails for arbitrary covers" statements in (A) are exhibited by explicit GAP counterexamples (counts `autcPfalse` and `liftPfalse` below).

### (B)

By S1 §1 (O5 §§1–2) and N1f(d) (Transfer):

* $G=G_0\cong K\times_QP_0$, where $K=G/Z_\infty(G)$ is centreless and $\pi_0:P_0\to Q$ is a nilpotent cover;
* in transported coordinates, $P_1\cong T_Q(P_0)$ over $Q$.

By (A3) and invariance, $\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)\le\Lambda(P_1)$. By N1f(b) (third bullet, = S1 (4)), $\Lambda(P_1)=\Lambda(P_0)$. By N1f(c) (= S1 (4)), $r_K^{-1}(\Lambda(P_0))=\operatorname{Inn}K$. Hence $r_K^{-1}(\operatorname{Inn}(Q)\operatorname{Aut}_c(Q))\le\operatorname{Inn}K$.

The two formulations are equivalent because $r_K(\operatorname{Inn}K)=\operatorname{Inn}Q$, as $K\to Q$ is onto. Indeed, suppose $r_K(\alpha)\in\operatorname{Inn}Q$. Then $\alpha\in\operatorname{Inn}K\cdot\ker r_K$, so $\alpha$ is inner exactly when $\ker r_K\le\operatorname{Inn}K$.

If $\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)=\operatorname{Aut}Q$, then $\operatorname{Aut}K=r_K^{-1}(\operatorname{Aut}Q)=\operatorname{Inn}K$. Since $K$ is centreless, $K$ is complete. For abelian $Q$ this recovers N1f(e) ("abelian $Q$ ⇒ $K$ complete") by a one-line argument, with no census.

### (C1)

Let $G$ be on a cycle and non-nilpotent. By S1 §1 and N1f(d), with $K$, $Q$, $\pi_0$ as in (B):

* $P_{i+1}\cong T_Q(P_i)$ over $Q$, where all $P_i$ are nilpotent;
* there is $M\ge1$ (period times order of the closing twist) with $T_Q^M(P_0)\cong P_0$ over $Q$;
* $T_Q(P_0)\not\cong P_0$ over $Q$ ("non-return"). Hence $M\ge2$.

By N1f(a4), $T_Q(P)\cong\prod_pT_{Q_p}(P_p)$ functorially. On a cycle each local successor is a $p$-group (O5 §3, reproved in S1 §1).

Since $T_Q$ preserves isomorphism over $Q$ (functoriality, N1f(a4)), so does each local factor. Thus for every $p$ the local orbit $P_{i,p}:=T_{Q_p}^i(P_{0,p})$ consists of $p$-groups and satisfies $P_{M,p}\cong P_{0,p}$ over $Q_p$.

If $P_{1,p}\cong P_{0,p}$ over $Q_p$ for all $p$, then $P_1\cong P_0$ over $Q$, contradicting non-return (N1f(d) Converse). Fix $p$ with $P_{1,p}\not\cong P_{0,p}$ over $Q_p$. Then $P_{0,p}\cong T_{Q_p}(P_{M-1,p})$ is itself a successor.

*Case $Q_p=1$.* Here $T_1(X)=\operatorname{Aut}X$. So $H=P_{0,p}$ is a $p$-group with $\operatorname{Aut}^MH\cong H$ and $\operatorname{Aut}H\not\cong H$. This gives (i).

*Case $Q_p\ne1$ and $P_{0,p}$ direct*, say $P_{0,p}\cong Q_p\times X_0$.

* A direct cover has direct successor: $T_Q(Q\times X)\cong Q\times F_{Q^{\rm ab}}(X)$ over $Q$, where $F_A(X)=\operatorname{Hom}(A,Z(X))\rtimes\operatorname{Aut}X$ (O5 (3), S1 §2). So $P_{i,p}\cong Q_p\times X_i$ with $X_{i+1}\cong F_{Q_p^{\rm ab}}(X_i)$.
* Direct covers $Q\times X$ and $Q\times X'$ are isomorphic over $Q$ iff $X\cong X'$. In one direction take $\mathrm{id}\times\iota$; in the other, compare the kernels. Hence $X_M\cong X_0$ and $X_1\not\cong X_0$.
* $X_0\ne1$, since $F_A(1)=1$ would give $X_1\cong X_0$. Hence the kernel is nontrivial, and $p$ odd is impossible (S1 §2, O5 §5: for a nontrivial kernel, inverting the Hom-part gives a non-$p$ automorphism of the next local successor). So $p=2$.
* Write $A:=Q_2^{\rm ab}\cong\prod_jC_{2^{a_j}}$, which is nontrivial. By Dirichlet choose distinct primes $q_j$ with $v_2(q_j-1)=a_j$ and put $K'=\prod_j\operatorname{Hol}(C_{q_j})$. This $K'$ is complete and centreless (D1(b), S1 §2), and $|K'^{\rm ab}|=\prod_j(q_j-1)$ is even.
* By D1(a), $\operatorname{Aut}(K'\times X)\cong K'\times F_{K'^{\rm ab}}(X)$ for nilpotent $X$. Moreover $\operatorname{Hom}(K'^{\rm ab},Z(X))=\operatorname{Hom}(A,Z(X))$ for a 2-group $X$, since the 2-part of $K'^{\rm ab}$ is $A$. Hence $\operatorname{Aut}^i(K'\times X_0)\cong K'\times X_i$.
* $Z_\infty(K'\times X)=1\times X$, so $K'\times X_1\cong K'\times X_0$ would force $X_1\cong X_0$. Therefore $K'\times X_0$ is on a cycle, with $n=M$. This gives (ii).

*Case $Q_p\ne1$ and $P_{0,p}$ nondirect.* Three standard facts apply:

* An abelian base makes every successor direct. If $Q$ is abelian, $c_q=\mathrm{id}$, so $T=Q\times R(P)$ literally, with $\pi_T=\mathrm{pr}_1$.
* A direct cover has a direct successor (previous case).
* A central kernel makes the successor direct. If $N=\ker\pi\le Z(P)$, then $\Delta(P)\cong P/(N\cap Z(P))=P/N\cong Q$, so $\pi_T|_{\Delta(P)}$ is an isomorphism. For $\beta\in R(P)$ we have $\beta(x)x^{-1}\in N\le Z(P)$, so $c_x\beta=\beta c_x$. Thus $R$ centralizes $\Delta(P)$, $\Delta(P)\trianglelefteq T=\Delta(P)R$ and $\Delta(P)\cap R=1$. Hence $T=\Delta(P)\times R\cong Q\times R$ over $Q$.

Since $P_{0,p}$ is a successor and nondirect, $Q_p$ is nonabelian. If some $P_{j,p}$ were direct, then so would be every later one, including $P_{kM,p}\cong P_{0,p}$ for $kM\ge j$, a contradiction. So $(p,Q_p,P_{0,p},M)$ is an NDL. This gives (iii).

### (C2)

Let $(p,Q,P_0,L)$ be an NDL and let $K$ be complete with $K/\gamma_\infty K\cong Q$ (Lemma R, N1f(d)). Since $P_L\cong P_0$ over $Q$ and $T_Q$ is functorial, $T_Q^{j+L}(P_0)\cong T_Q^j(P_0)$ over $Q$. So all iterates are $p$-groups, hence nilpotent.

By N1f(a1)/(a3), $\operatorname{Aut}^j(K\times_QP_0)\cong K\times_QP_j$. By N1f(a2) (complete $K$),
$$K\times_QP\cong K\times_QP'\iff P\cong P'\text{ over }Q.$$
Hence $G=K\times_QP_0$ satisfies $\operatorname{Aut}^LG\cong G$ with $L\ge2$, and $\operatorname{Aut}G\not\cong G$. So $G$ is on a cycle.

**Hypercentre and residual.** Since $K$ is centreless and $P_0$ nilpotent:

* $Z_\infty(G)=1\times N_0$, where $N_0=\ker\pi_0$. The projection of $Z_\infty(G)$ lies in $Z_\infty(K)=1$; conversely, $(1,n)\in Z_i(G)$ whenever $n\in Z_i(P_0)$.
* $\gamma_\infty(G)=\gamma_\infty(K)\times1$. Its second coordinate lies in $\gamma_\infty(P_0)=1$, it projects onto $\gamma_\infty(K)$, and $G/(\gamma_\infty K\times1)\cong P_0$ is nilpotent.

Hence $G/Z_\infty(G)\cong K\ne1$, so $G$ is not nilpotent. The canonical map $G/\gamma_\infty(G)\to G/\gamma_\infty(G)Z_\infty(G)$ is identified with $\pi_0:P_0\to Q$.

**Not of direct shape.** Suppose $\psi:G\cong K''\times N$ with $K''$ complete and $N$ nilpotent. For $K''\times N$, the same computation gives the canonical map $\mathrm{pr}_1:Q''\times N\to Q''$, where $Q''=K''/\gamma_\infty K''$. Now $\psi$ maps $\gamma_\infty$ and $Z_\infty$ onto $\gamma_\infty$ and $Z_\infty$, so it induces $\theta:P_0\cong Q''\times N$ and $\sigma:Q\cong Q''$ with $\mathrm{pr}_1\theta=\sigma\pi_0$. Then $(\sigma^{-1}\times\mathrm{id})\theta$ is an isomorphism $P_0\to Q\times N$ over $Q$, so $P_0$ is direct, which contradicts the NDL hypothesis.

### The equivalence

* (⇒) If an NDL exists, (C2) produces a counterexample to `L_nondirect`.
* (⇐) Let $G$ satisfy the hypotheses of `L_nondirect`. Apply (C1):
  * in case (i), `L_two` or `L_odd` refutes it;
  * in case (ii), `L_twist` refutes it, since $K'\times X$ has `DirectShape` with $|K'^{\rm ab}|$ even;
  * in case (iii), an NDL exists.

So, given the three leaves, `L_nondirect` ⟺ no NDL exists, for any prime. (C1) does not use the hypothesis "$G$ not of direct shape". That hypothesis is only needed for the converse, to make the leaves match exactly.

### (D)

Let $(p,Q,P_0,L)$ be an NDL, extended periodically, so every $P_j$ is isomorphic over $Q$ to a successor ($P_0\cong T_Q(P_{L-1})$).

* **Central lift of $Z(Q)$.** This follows from (A2) and invariance under isomorphism over $Q$.
* **Kernel.** If $\ker\pi_j$ were central, $P_{j+1}$ would be direct by the central-kernel fact in (C1). So the kernel is noncentral.
* **$\Lambda$ is constant.** $\Lambda(P_j)\le\Lambda(P_{j+1})$ (N1f(b) first bullet: a lift $\beta$ of $\lambda$ gives the automorphism $(q,\gamma)\mapsto(\lambda q,\beta\gamma\beta^{-1})$ of $T$). Also $\Lambda(P_L)=\Lambda(P_0)$ by invariance. So the chain is constant.
* **Lower bound on $\Lambda$.** By (A3), $\Lambda\ge\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)$.

The structure part of (D) is also covered by S1 (10): $|\ker\pi_j|\ge p^{2d^2-d+1}$ with $d=d(Q)$. ∎

**Remarks.**

* For $D_8$, $Q_8$ and the extraspecial groups of order 27, $\operatorname{Aut}_c(Q)=\operatorname{Inn}(Q)$, so (A3) adds nothing there. Every one of the nine nonabelian groups of order 16 has $\operatorname{Inn}\operatorname{Aut}_c$ strictly larger than $\operatorname{Inn}$ (orders 8–32 against 4 or 8; see the table). For such $Q$, (B) and (D) are real new restrictions: an incomplete base $K$ must not realise any non-inner central automorphism of $Q$, and $\Lambda\ge\operatorname{Inn}\operatorname{Aut}_c>\operatorname{Inn}$ at every level of an NDL over $Q$.
* (B) is consistent with N1f(g): for the exceptional bases $(72,40)$ and $(72,41)$, $r_K$ is onto and $\operatorname{Inn}\operatorname{Aut}_c=\operatorname{Inn}$.
* What remains open is exactly the local statement "no NDL exists". Lemma (A) and (D) are uniform necessary conditions on it. The equality case $\Lambda_i=\Lambda_{i+1}$ produces **no** contradiction when $K$ is complete; (C2) shows that complete $K$ is always available. So the N1f-equality obstruction cannot be made uniform through $K$ alone. Any proof of `L_nondirect` must be a statement about $p$-group covers of nonabelian $p$-groups.

## Computational checks

All scripts are in `g19/` and were run with GAP 4.16.1 (`timeout -s KILL 900`, `-o 8g`).

* `U2_lib.g`: explicit $T_Q(P)$ as a subgroup of $Q\times\operatorname{Perm}(A^0)$, where $A^0=\rho^{-1}(\operatorname{Inn}Q)$ and $\rho:\operatorname{Stab}_{\operatorname{Aut}P}(N)\to\operatorname{Aut}Q$. It also computes $\Lambda$, $R$, directness and the central-lift test. Automorphism groups come from `AutomorphismGroup`; `AutomorphismGroupPGroup` is never used. GAP's right-action convention is handled by the isomorphism $(q,a)\mapsto(q,a^{-1})$ (comment in the file).
* `U2_driver.g`: runs a self-test and then, for every normal subgroup $N\trianglelefteq P$ with $P/N\cong Q$ over all SmallGroups of the given order, records:

| Counter | Meaning |
|---|---|
| `orderFail` | A1: $\lvert T\rvert\ne\lvert Q\rvert\lvert R\rvert$ |
| `A1fail` | A2: $Z(Q)\times1$ is not central, or not mapped isomorphically |
| `A1liftFail` | the central-lift test fails for $T$ |
| `A2fail` | A3: $\operatorname{Inn}\operatorname{Aut}_c\not\le\Lambda(T)$ |
| `monoFail` | $\Lambda(P)\not\le\Lambda(T)$ |
| `liftPfalse`, `autcPfalse` | the same properties fail for the input $P$ itself (mutants: properties are not automatic) |
| `centralNnotDirectT` | central kernel with nondirect successor |
| `directPnotDirectT` | direct input with nondirect successor |

  The self-test checks two known values: identity cover $|T|=8$; $D_8\times C_2$ gives $|T|=32$, direct. It printed `SELFTEST OK`.

Results (`U2_check1.out`, `U2_check2.out`, `U2_check3.out`):

| $Q$ | $\lvert P\rvert$ | covers | $\lvert\operatorname{Inn}\operatorname{Aut}_c\rvert$ | fails (order/A1/A1lift/A2/mono/centralN/directP) | mutants liftPfalse / autcPfalse | max $\lvert T\rvert$ |
|---|---|---|---|---|---|---|
| $D_8$ (8,3) | 16 | 8 | 4 | 0/0/0/0/0/0/0 | 3 / 0 | 32 |
| $D_8$ | 32 | 72 | 4 | 0/0/0/0/0/0/0 | 25 / 0 | 768 |
| $Q_8$ (8,4) | 16 | 3 | 4 | 0/0/0/0/0/0/0 | 0 / 0 | 32 |
| $Q_8$ | 32 | 21 | 4 | 0/0/0/0/0/0/0 | 1 / 0 | 768 |
| (16,3) | 32 | 14 | 16 | 0/0/0/0/0/0/0 | 7 / 3 | 64 |
| (16,4) $C_4\rtimes C_4$ | 32 | 11 | 16 | 0/0/0/0/0/0/0 | 4 / 2 | 64 |
| (16,6) $M_{16}$ | 32 | 6 | 8 | 0/0/0/0/0/0/0 | 0 / 0 | 64 |
| (16,7) $D_{16}$ | 32 | 7 | 16 ($\lvert\mathrm{Inn}\rvert=8$) | 0/0/0/0/0/0/0 | 3 / 0 | 64 |
| (16,8) $SD_{16}$ | 32 | 6 | 16 ($\lvert\mathrm{Inn}\rvert=8$) | 0/0/0/0/0/0/0 | 0 / 0 | 64 |
| (16,9) $Q_{16}$ | 32 | 4 | 16 ($\lvert\mathrm{Inn}\rvert=8$) | 0/0/0/0/0/0/0 | 0 / 0 | 64 |
| (16,11) $C_2\times D_8$ | 32 | 28 | 32 | 0/0/0/0/0/0/0 | 19 / 14 | 128 |
| (16,12) $C_2\times Q_8$ | 32 | 12 | 32 | 0/0/0/0/0/0/0 | 5 / 5 | 128 |
| (16,13) $C_4\circ D_8$ | 32 | 17 | 8 | 0/0/0/0/0/0/0 | 11 / 0 | 128 |
| (27,3) $3^{1+2}_+$ | 81 | 8 | 9 | 0/0/0/0/0/0/0 | 4 / 0 | 486 |
| (27,4) $3^{1+2}_-$ | 81 | 8 | 9 | 0/0/0/0/0/0/0 | 0 / 0 | 486 |

`A2skip = 0` in every row, i.e. $\Lambda(T)$ was actually computed for every cover, so (A3) and $\Lambda(P)\le\Lambda(T)$ were tested on all 225 covers. (`U2_check2.out` was cut by the 900 s limit inside $Q=(16,13)$; `U2_check2b.g` reran $(16,13),(16,7),(16,8),(16,9),(16,12)$ to completion, and the two $(16,12)$ runs agree.) The nonzero `autcPfalse` counts for $(16,3),(16,4),(16,11),(16,12)$ show that (A3) is a genuine property of successors: for those inputs $P$ some central automorphism of $Q$ does not lift to $P$, but it always lifts to $T_Q(P)$. Likewise the nonzero `liftPfalse` counts show that the central lift (A2) fails for many inputs but never for a successor.

**Order-64 screen (partial), `U2_check5a.g`, `U2_check5b.g` (with `U2_check5lib.g`, `U2_driver_progress.g`) → `.out`.** Covers by groups of order 64 are enumerated with `GQuotients` (one cover per kernel; abelian $P$ skipped, as they have no nonabelian quotient). The runs are cut by the time limit (660 s) and print cumulative counters every 10 covers; the last complete counters are:

| $Q$ | covers enumerated | covers tested | fails (order/A1/A1lift/A2/mono/centralN/directP) | $\Lambda(T)$ skipped ($\lvert T\rvert>1024$) | mutants liftPfalse / autcPfalse | max $\lvert T\rvert$ |
|---|---|---|---|---|---|---|
| (16,3), $\lvert\operatorname{Inn}\operatorname{Aut}_c\rvert=16>4$ | 181 | 20 | 0/0/0/0/0/0/0 | 0 | 18 / 8 | 256 |
| $Q_8$ | 175 | 30 | 0/0/0/0/0/0/0 | 9 | 9 / 0 | 2048 |

For $(16,3)$, 8 of the 20 inputs fail to lift some central automorphism of $Q$, while all 20 successors lift all of $\operatorname{Inn}\operatorname{Aut}_c$, as (A3) predicts. (Earlier attempts that enumerated all normal subgroups of all 267 groups of order 64 did not finish the enumeration within the limit and are not reported.)

For $D_8$ at order 32, 29 of the 66 nondirect inputs have nondirect successors. These are the starting points for (iii). Inputs with a central kernel (28 for $D_8$, 10 for $Q_8$ at order 32) all have direct successors, as proved.

**Group level, `U2_check4.g` → `U2_check4.out`.** Bases $K=(72,40)=(S_3\times S_3)\rtimes C_2$ ($Q=D_8$) and $K=(72,41)=C_3^2\rtimes Q_8$ ($Q=Q_8$); both are centreless and incomplete ($\lvert\operatorname{Aut}\rvert=144,432$). For each cover $P$ of order 16 and 32, form $G=K\times_QP$ and verify:

1. $\lvert Z_\infty(G)\rvert=\lvert N\rvert$, $G/Z_\infty(G)\cong K$ and $G/\gamma_\infty(G)\cong P$.
2. The subgroup $B\le\operatorname{Aut}G$ inducing inner automorphisms on $G/Z_\infty(G)$ has $\lvert B\rvert=\lvert K\rvert\,\lvert R(P)\rvert$, and $B/\gamma_\infty(B)\cong T_Q(P)$. This is the transfer N1f(a0) with $B=K\times_QT_Q(P)$; it is only checked when $T$ is nilpotent.
3. The group-level central lift of $Z(Q_B)$ in $B/\gamma_\infty(B)$.

A first run had a script bug: GAP's `UpperCentralSeries` is listed top-down, so `Last(...)` is the trivial group. Every case failed test 1 harmlessly. This was fixed to `UpperCentralSeries(G)[1]` and rerun.

Output after the fix (`U2_check4.out`):

```
K = [ 72, 40 ] |P| = 16 covers tested 8 (T non-nilpotent, skipped: 0) failures 0
K = [ 72, 40 ] |P| = 32 covers tested 72 (T non-nilpotent, skipped: 4) failures 0
K = [ 72, 41 ] |P| = 16 covers tested 3 (T non-nilpotent, skipped: 0) failures 0
K = [ 72, 41 ] |P| = 32 covers tested 21 (T non-nilpotent, skipped: 4) failures 0
DONE
```

All 96 fibre products with nilpotent $T$ pass tests 1–3. The 8 with non-nilpotent $T_Q(P)$ (order-3 automorphisms in $R(P)$) are skipped entirely, because $B/\gamma_\infty(B)$ is then not a cover of the form tested. Test 2 confirms on actual automorphism groups of non-nilpotent, incomplete-base groups that the successor recursion and (A2) hold at the group level, with no cycle hypothesis needed.

## Relevance

* **Exact reduction.** (C) turns `L_nondirect` into an equivalent purely local leaf $\neg\mathrm{NDL}$, given the other leaves. It is a statement about periodic $T_Q$-orbits of nondirect $p$-group covers of a nonabelian $p$-group, with no centreless base left in it. The skeleton could replace `L_nondirect` by `L_ndl : ∀ p, ¬ NDL p` plus a formalisation node `R_nondirect` (= (C1)/(C2)).
* **New uniform necessary conditions** (lemma A3, part (B), part (D)):
  * central automorphisms always lift to successors, so $\Lambda\ge\operatorname{Inn}\operatorname{Aut}_c$ on every cycle;
  * every base $K$ of a non-nilpotent cycle has no non-inner automorphism inducing an element of $\operatorname{Inn}(Q)\operatorname{Aut}_c(Q)$;
  * $Z(Q)$ lifts centrally at every level;
  * all kernels are noncentral.

  All of these are elementary and Lean-friendly. (A3) is a three-line computation on the subgroup `Succ π`.
* **Negative finding.** The equality conditions $\Lambda_i=\Lambda_{i+1}$ and $r_K^{-1}(\Lambda)=\operatorname{Inn}K$ cannot by themselves give a uniform contradiction. By (C2) every NDL is realised over a complete $K$, where the second condition is vacuous. A proof of `L_nondirect` must therefore exploit $p$-group structure of nondirect covers (e.g. S1 (10)-type growth of $|R(P)|$ beyond $|N|$), not properties of $K$.
