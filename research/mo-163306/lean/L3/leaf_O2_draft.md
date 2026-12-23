# L3 — leaf_O2, cycle 2: clean split, two transport lemmas, and a new closure

**Status: `leaf_O2` remains OPEN. This is a partial result.**

What is new in this cycle:
1. The two review gaps are filled: $a\ne2$, and the arithmetic for $a\ge4$.
2. The 8 accepted closures and the 3 remainders are stated as predicates that can be encoded. They use one fixed isomorphism $\alpha:=$ `w.iso.some`.
3. **Lemma T** (verbal-commutator transport) is a family of constraints that holds on all of O2. It uses only the *strong* `descent` of `Skeleton.lean` (line 261), so it can be encoded directly.
4. **Lemma S** (an $f$-stable normal subgroup of $Q$ plus a common rule gives descent). This generalizes §2 of L2 from characteristic to $f$-stable subgroups. With $\alpha(J)=J$ it also fits the strong `descent`; see the remark after its proof.
5. **Proposition E** concerns $Q$ elementary with $\xi\notin Q_0$. In general it gives $C=C^\xi+C^{Q_0}$, that $Q_0$ is $f$-stable, and that $[C,Q_1]=L$ for every other complement $Q_1$ of $\langle\xi\rangle$. It then **closes the case $n=2$, $\xi\notin Q_0$, $c(y)\ge3$, for both $q=2$ and $q=4$**.
6. A partial analysis of $n=2$, $\xi\in Q_0$.
7. A refined open list.

Notation is that of L2 `leaf_O2_draft.md` §1–2, which the review accepted. Below, $X:=\xi-1$, $Y:=y-1$, and so on, act on $C$ (written additively). For $S\le Q$:
- $c(S)=\operatorname{codim}_C C^S$;
- $[C,S]=\sum_{s\in S}(s-1)C$;
- $[C,S;j]$ is the $j$-fold iterate.

The action of $P$ on $C$ factors through $Q=P/H$, because $C=Z(H)$. The action of $N$ on $V_0=K_N$ factors through $N/F=Q$, because $K_N=Z(F)$.

---

## 0. Gap fills requested by the review

**(G1) $a\ne2$.** $(A,T)=(H_D,K_D)$ is the CD pair of $D$, so $T=Z(A)$ (CD bottom $=$ centre of CD top), and $a=[A:Z(A)]$. If $A/Z(A)$ were cyclic, $A$ would be abelian and $a=1$. So $a\ne2$ (indeed $a$ is never prime). Therefore $a=1$ or $a\ge4$.

**(G2) Arithmetic in bullet 2 of L2 §5 (O2-R2).** We have $|P|=2^{u+c+n}(4q)^2a$ with $q=2$, $n\ge2$ and $c\ge4$.
- $a=1$: $u\ge3$, so the exponent is at least $3+4+2+6=15$.
- $a\ge4$: $u\ge2$ and $\log_2 a\ge2$, so the exponent is at least $2+4+2+6+2=16$.

Every remainder bullet therefore has $|P|\ge2^{15}$. This is a size bound only, not a closure.

---

## 1. Encodable split of O2

Fix $\alpha:=$ `w.iso.some` $:M\to N$. Then $T_N:=\alpha(T)$, $\xi:=\alpha(x)F$ and $f$ all depend on this $\alpha$; any fixed choice works. Recall:
- $q=[B:A]\in\{2,4\}$;
- $Q_0=K/H=f(Q)$ has index 2;
- $\ker f=\langle\xi\rangle$;
- $n=\log_2|Q|$, $u=\dim R$, $a=[A:T]$, $E=[K_M,x]$.

Closed sub-branches (accepted in the L2 review):

| id | predicate | source |
|---|---|---|
| C1 | there is $S\ne1$ characteristic in $Q$ with $f(S)=S$ | L2 §2, bullet 1 (now subsumed by Lemma S) |
| C2 | there is a fully invariant cyclic $S\le Q$ with $\lvert S\rvert\ge4$ | L2 §2, bullet 3 |
| C3 | $q=2$, $[T,T_N]\ne1$, $\xi\notin Q_0$ | L2 §3a |
| C4 | $q=2$, $A=T$, $u=2$ | L2 §3b |
| C5 | $q=2$, $n=1$, $[T,T_N]=1$, $a\in\{1,2,4,8\}$ | L2 §3c/3d + G1 |
| C6 | $q=4$, $A=T$, $Q$ non-elementary | L2 §4 |
| C7 | $q=4$, $A=T$, $n=1$, $E\not\le R$ | L2 §4 |
| C8 | $q=4$, $A=T$, $n=1$, $E\le R$, $u\le3$ | L2 §4a |
| **C9** | $Q$ elementary, $n=2$, $\xi\notin Q_0$, $c(Q_0)\ge3$ | **§4 below (new)** |

Exhaustive remainder (O2 minus C1–C9), refined by $n$ and by $\xi\in Q_0$:

| id | predicate | known constraints |
|---|---|---|
| R1.1 | $q=2$, $[T,T_N]=1$, $n=1$ | $a\ge16$, $J_M\ne J_N$ |
| R1.2a | $q=2$, $[T,T_N]=1$, $n=2$, $\xi\notin Q_0$, $c(Q_0)=2$ | §4.3 |
| R1.2b | $q=2$, $[T,T_N]=1$, $n=2$, $\xi\in Q_0$ | §5 |
| R1.3 | $q=2$, $[T,T_N]=1$, $n\ge3$ | Lemma T, Prop. E(i–iii) |
| R2.2 | $q=2$, $[T,T_N]\ne1$, $\xi\in Q_0$, $n=2$ | §5; $c=4$ |
| R2.3 | $q=2$, $[T,T_N]\ne1$, $\xi\in Q_0$, $n\ge3$ | Lemma T |
| R3.1 | $q=4$, $n=1$, not C7/C8 | $E\le R$, $u\ge4$ if $A=T$ |
| R3.2a | $q=4$, $n=2$, $\xi\notin Q_0$, $c(Q_0)=2$ | §4.3 |
| R3.2b | $q=4$, $n=2$, $\xi\in Q_0$ | §5 |
| R3.3 | $q=4$, $n\ge3$, not C1/C2/C6 | Lemma T (for every verbal $\omega$) |

Exhaustiveness:
- For $q=2$, $Q$ is elementary (L2 §2, bullet 2).
- For $n=2$, $Q$ is elementary, because $C_4$ is excluded by C2. Then either $\xi\notin Q_0$, which is C9 or R·2a, or $\xi\in Q_0$, which is R·2b.
- C3 removes $q=2$, $[T,T_N]\ne1$, $\xi\notin Q_0$ for all $n$.
- For $n=1$, $Q_0=1$ and $\xi\notin Q_0$. So for $q=2$ and $n=1$, C3 forces $[T,T_N]=1$, giving C5 or R1.1. In particular there is no "R2.1".
- C4 cuts $q=2$, $A=T$, $u=2$ out of R1 and R2. This is harmless, because the remainders are stated "not C*".

---

## 2. Lemma T (verbal-commutator transport)

Let $\omega$ be a verbal functor: $\omega(X)$ is the verbal subgroup of a fixed set of words (for example $X$, $\Phi(X)$, $\mho_k(X)$, $\gamma_k(X)$, $X^{(k)}$). Fix $j\ge1$. Define the rule

$$
\rho(X)=[K_X,\omega(X);j]=[\dots[[K_X,\omega(X)],\omega(X)],\dots,\omega(X)]\quad (j\text{ terms}),
$$

where $K_X$ is the CD bottom of $X$. This is a `Rule`: $K_X$ is defined isomorphism-invariantly (it is the least optimal second entry), and verbal subgroups are mapped onto each other by isomorphisms.

**Lemma T.** On O2, put $L_{\omega,j}:=[C,\widetilde{\omega(Q)};j]$, where the tilde denotes the preimage in $P$. Then:
1. $\rho(N)=\rho(G)=L_{\omega,j}$ for every intermediate $G$.
2. $\rho(M)\supseteq[C,\widetilde{\omega(Q_0)};j]$.
3. Consequently, if $L_{\omega,j}\ne1$, then
$$[C,\omega(Q_0);j]\subsetneq[C,\omega(Q);j],$$
or equivalently $[V_0^\xi,\omega(Q);j]\subsetneq[V_0,\omega(Q);j]$.

*Proof.*

(a) **$N$.** $K_N=CW$, where $W=\Omega_1Z(N)$ is central in $N$ and $K_N$ is abelian. For $c\in C$, $w\in W$ and $g\in N$,
$$[cw,g]=[c,g]^w[w,g]=[c,g].$$
So $[K_N,\omega(N)]=[C,\omega(N)]\le C$. Since $C\trianglelefteq P$, every further commutator stays in $C$. Since $H$ centralizes $C$, $[C,Z]=[C,ZH]$ for every $Z\le P$. Because $NH=P$, the map $N\to P/H$ is onto. Verbal subgroups commute with surjections, so $\omega(N)H/H=\omega(Q)$. Hence $\rho(N)=[C,\widetilde{\omega(Q)};j]$.

(b) **$G$ intermediate.** By L2 §2, $K_G=C(W\cap K_G)$ with $W\cap K_G\le Z(G)$, and $GH\supseteq NH=P$. The same computation gives $\rho(G)=L_{\omega,j}$.

(c) **$M$.** $C\le K_M$, and commutator subgroups are monotone in each argument. So $\rho(M)\supseteq[C,\omega(M);j]$. Also $MH=K$, so $\omega(M)H/H=\omega(K/H)=\omega(Q_0)$.

(d) **Conclusion.** $\alpha$ is an isomorphism $M\to N$ and $\rho$ is a rule, so $|\rho(M)|=|\rho(N)|=|L_{\omega,j}|$. Suppose $[C,\omega(Q_0);j]=L_{\omega,j}$. Then by (c), $\rho(M)\supseteq L_{\omega,j}$, and the orders are equal, so $\rho(M)=L_{\omega,j}=\rho(N)=\rho(G)$ for all $G$. Moreover $L_{\omega,j}\ne1$. The skeleton `descent` with $A=C=\rho$ and $J=L_{\omega,j}$ then gives `False`. Hence the inclusion $[C,\omega(Q_0);j]\subseteq[C,\omega(Q);j]$ is proper.

(e) **Equivalent form.** Apply $\alpha$: $\alpha(C)=V_0^\xi$, and $\alpha(\omega(M))=\omega(N)$ acts through $\omega(Q)$. Also $[V_0,\cdot]=[C,\cdot]$ because $W_0$ is trivial. $\square$

**Lean remark.** Every input to Lemma T is already in the skeleton or among the L2 facts: $C\le K_M$, $K_N=CW$, $K_G=C(W\cap K_G)$, $HN=P$, $HM=K$, and $H$ centralizing $C$. The proof uses only `descent` and `Rule.card_inside`, applied to one rule. Instances used below:
- $(\omega,j)=(\mathrm{id},1)$: $[C,Q_0]\subsetneq L$. This is the old "$[K_M,M]\ne L$", now in quotient form.
- $(\mathrm{id},j)$: $[C,Q_0;j]\subsetneq[C,Q;j]$ whenever the latter is $\ne0$. In particular, the nilpotency length of $Q$ on $C$ is strictly larger than that of $Q_0$.
- $(\Phi,1)$ and $(\gamma_2,1)$ in R3.3 when $Q$ is non-elementary: $[C,\Phi(Q_0)]\subsetneq[C,\Phi(Q)]$ when the latter is $\ne0$, and the same for $Q'$.

---

## 3. Lemma S (descent from an $f$-stable normal subgroup)

**Lemma S.** Let $1\ne S\trianglelefteq Q$ with $f(S)=S$. Then:
1. $S\le Q_0$, $\xi\notin S$ and $f^{-1}(S)=S\langle\xi\rangle$.
2. $J:=[C,\widetilde S]$ satisfies $1\ne J\le C\le D$, $J\trianglelefteq P$, and $\alpha(J)=J$.
3. Suppose there is a `Rule` $\sigma$ such that, for $X\in\{N\}\cup\{G\text{ intermediate}\}$, $\sigma(X)=[K_X,\widetilde S_X]$, where $\widetilde S_X$ is the preimage of $S$ under $X\to X/H_X\cong Q$. Then there is descent, so this case is excluded.

*Proof.*

1. $S=f(S)\le f(Q)=Q_0$. If $\xi\in S$, then $|f(S)|<|S|$. Since $S\le\operatorname{im}f$, we get $|f^{-1}(S)|=2|S|$, and $f^{-1}(S)\supseteq S\langle\xi\rangle$, which also has order $2|S|$.
2. $J\ne1$ because $c(S)>\log_2|S|\ge1$. $C\le K_M\cap K_N\le D$, and $J$ is normal because $C$ and $\widetilde S$ are.

   Pick lifts $m_s\in M$ of $s\in S\le Q_0=MH/H$. Then $J=\sum_s(m_s-1)C$ and
   $$\alpha(J)=\sum_s(\alpha(m_s)-1)V_0^\xi,$$
   with $\alpha(m_s)F\in f^{-1}(s)\subseteq s\langle\xi\rangle$. On $V_0^\xi$, $s\xi$ and $s$ act identically, since $(s\xi-1)v=(s-1)\xi v+(\xi-1)v=(s-1)v$. So
   $$\alpha(J)=[V_0^\xi,S]\subseteq[V_0,S]=[C,S]=J.$$
   The orders are equal, so $\alpha(J)=J$.
3. As in Lemma T, (a)–(b): $[K_N,\widetilde S]=[C,\widetilde S]=J$, and $[K_G,\widetilde S]=J$. So $\sigma(N)=\sigma(G)=J$. Since $\sigma$ is a rule, $\sigma(M)=\alpha^{-1}(\sigma(N))=\alpha^{-1}(J)=J$. The **strong** skeleton `descent` with $A=C=\sigma$ gives `False`. $\square$

**Remark.** L2 §2 bullet 1 is the special case where $S$ is characteristic and $\sigma$ is "the characteristic subgroup $S$ of $X/H_X$". The $f$-stable $S$ are exactly the $f$-invariant subgroups of the Fitting part $Q_{\rm inv}$ on which $f$ is bijective; when $Q$ is elementary, $Q=Q_{\rm nil}\oplus Q_{\rm inv}$. When $f$ is nilpotent, for instance when $\xi\in Q_0$ and $n=2$, there are none.

---

## 4. Proposition E: $Q$ elementary, $\xi\notin Q_0$

Assume $Q$ is elementary and $\xi\notin Q_0$. Then $Q=\langle\xi\rangle\oplus Q_0$.

**(i)** $f|_{Q_0}$ is an automorphism of $Q_0$. *Proof:* $f(Q_0)=f(Q_0\langle\xi\rangle)=f(Q)=Q_0$. So $Q_0$ is $f$-stable, and Lemma S part 2 gives $\alpha(J)=J$ for $J:=[C,Q_0]$.

**(ii)** $c(Q)=c(Q_0)+2$, so $C=C^\xi+C^{Q_0}$. *Proof:* $c(f(Q_0))=c(Q_0\langle\xi\rangle)-2$ gives $c(Q_0)=c-2$, and $c(\xi)=c(\ker f)=2$. Then
$$\operatorname{codim}(C^\xi\cap C^{Q_0})=\operatorname{codim}C^\xi+\operatorname{codim}C^{Q_0},$$
which forces $C^\xi+C^{Q_0}=C$.

Consequently:
- $[C,Q_0]=[C^\xi,Q_0]$ and $[C,\xi]=[C^{Q_0},\xi]$;
- $L=[C,Q]=XC+[C,Q_0]$.

**(iii)** For every complement $Q_1\ne Q_0$ of $\langle\xi\rangle$ in $Q$, $[C,Q_1]=L$. *Proof:* write $Q_1=\{q\xi^{\lambda(q)}:q\in Q_0\}$ with $\lambda:Q_0\to\mathbb F_2$ a nonzero linear map. For $v\in C^\xi$, $(q\xi^\lambda-1)v=(q-1)v$. For $v\in C^{Q_0}$, $(q\xi^\lambda-1)v=(\xi^\lambda-1)v$. By (ii),
$$[C,Q_1]=[C^\xi,Q_0]+[C^{Q_0},\xi]=[C,Q_0]+[C,\xi]=L.$$

**(iv)** $J=[C,Q_0]\ne L$, by Lemma T with $(\mathrm{id},1)$. Here $L\ne1$ because $c\ge2$.

So within each $G_i/B_i\cong Q$, the subgroup $Q_0$ is the *unique* complement of $\langle\xi\rangle$ whose commutator with $K_G$ is not all of $L$. What is missing for general $n$ is a rule that identifies $\langle\xi\rangle$, or $Q_0$ directly, intrinsically.

### 4.1 Closure C9: $n=2$, $\xi\notin Q_0$, $c(Q_0)\ge3$

Let $n=2$. Then $Q_0=\langle y\rangle$, $f(y)=y$, $f(\xi y)=y$. On $C$, let $X=\xi-1$, $Y=y-1$, $Z=\xi y-1$. Put $e:=c(y)=\dim YC$ and $e':=c(\xi y)=\dim ZC$.

**Claim.** $ZC=XC+YC=L$, so $e'=\dim L>e$. Also $c(\xi)=2$.

*Proof.* Use $C=C^\xi+C^y$ from (ii). On $C^\xi$, $Z=Y$. On $C^y$, $Z=X$. So
$$ZC=YC^\xi+XC^y=YC+XC=L$$
(using (ii) once more). Also $L\ne YC=J$ by (iv). $\square$

The three lines of $Q$ therefore have fixed-space codimensions $2$, $e$ and $e'$ on $C$, with $e<e'$.

**Closure when $e\ge3$.** In that case $2<e<e'$, and $\langle y\rangle=Q_0$ is the unique line with the *median* codimension. Define the rule $\sigma$ as follows.
- If $X/H_X\cong C_2^2$ and the three index-two subgroups $Y_1,Y_2,Y_3$ of $X$ containing $H_X$ have pairwise distinct values $\operatorname{codim}_{K_X}C_{K_X}(Y_k)$, then $\sigma(X):=[K_X,Y_{\rm med}]$, where $Y_{\rm med}$ has the median value.
- Otherwise $\sigma(X):=1$.

This is isomorphism-invariant, because $H_X$ and $K_X$ are. Codimensions on $K_N=C\oplus W_0$ and on $K_G=C\oplus(W\cap K_G)$ equal those on $C$, because the extra summands are central. Moreover $N/F$ and $G/B_G$ map isomorphically to $Q$ compatibly with the action on $C$. Hence $\sigma(N)=\sigma(G)=[C,\widetilde{\langle y\rangle}]=J$, and Lemma S part 3 applies. **This closes C9 for $q=2$ and $q=4$.**

### 4.2 Lean encodability of C9

The proof needs:
- $C=C^\xi+C^y$, i.e. the codimension additivity (ii), which comes from the intertwining $\alpha(f(q)c)=q\,\alpha(c)$ already used in L2;
- the median rule $\sigma$;
- Lemma S part 2;
- the strong `descent`.

No order bounds or GAP searches are used.

### 4.3 The open sub-case $e=2$ (R1.2a, R3.2a)

Here $c=4$, $\dim C=u+4$, $\dim XC=\dim YC=2$ and $\dim L=e'\in\{3,4\}$. The three lines have codimensions $(2,2,e')$, so $\langle\xi y\rangle$ is intrinsic. However:
- its commutator is $L$, which gives nothing new;
- $\langle\xi\rangle$ and $\langle y\rangle$ are not separated by codimension.

Further facts:
- $\alpha(E)=[K_N,\alpha(x)]=XV_0=XC$.
- $N/D$ is cyclic of order 4 (L2 §1: $P/D=C_4\times V$). $N\cap K$ is the index-two subgroup of $N$ containing $D$. Since $\xi\notin Q_0$, $\alpha(x)\notin K$, so $\alpha(x)$ maps to a generator of $N/D$ and can serve as $t$ in L2 §2. With $U=C^{Q_0}=C^y$, (ii) gives $XC=XU=(t-1)U$, which is the plane in $R$ from L2 §2. So $XC\le R$.
- Then $XYC=YXC=0$, so $YC\le C^Q=R$, and therefore $L\le R$.

**Candidate rule.** $X\mapsto[K_X,\ell_1]\cap[K_X,\ell_2]$, where $\ell_1,\ell_2$ are the two minimal-codimension lines. It gives $XC\cap YC$ in $N$ and in every $G$, but $E\cap YC$ in $M$. So it closes the case when $E\cap YC=XC\cap YC$. That equality is not proved.

**Open.**

---

## 5. Partial analysis: $n=2$, $\xi\in Q_0$ (R1.2b, R2.2, R3.2b)

$Q$ is elementary, since $C_4$ is excluded by C2. $Q_0=\langle\xi\rangle$, and $f(y)=f(\xi y)=\xi$, so $f$ is nilpotent and $f^2=0$. Hence $Q_{\rm inv}=0$ and Lemma S does not apply.

Facts:
- $c(\xi)=2$ and $c=c(\ker f^2)=4$, so $\dim C=u+4$.
- **Intertwining:** $\alpha(\xi c)=y\,\alpha(c)$ for $c\in C$, so $\alpha(XC)=YV_0^\xi=YC^\xi$.
- $t$ (a lift of a generator of the cyclic group $N/D$) lies outside $N\cap K$, so it maps to $y$ or $\xi y$. So $YU=(t-1)U$ is a plane in $R$, where $U=C^{Q_0}=C^\xi$ and $\alpha(U)=W$. Hence $\alpha(XC)=YU\le R$ and $\dim XC=2$.
- **Lemma T** with $(\mathrm{id},1)$: $XC\subsetneq L$, i.e. $YC\not\subseteq XC$.
- **Sufficient condition for closure.** Suppose $c(y),c(\xi y)\ge3$. Then $\langle\xi\rangle$ is the unique codimension-2 line. The rule "commutator of $K_X$ with the unique minimal-codimension line" gives $XC$ in $N$ and in every $G$, and $E$ in $M$. Descent would follow from $\alpha(XC)=XC$, i.e. $YU=XC$. That equality is not proved.

**Open.**

---

## 6. Refined open list

**Closed this cycle:** C9.

Constraint families valid on every open branch:
- Lemma T (strong form, encodable);
- Lemma S (excludes any $f$-stable $S$ that has a common rule).

Open:
- R1.1 ($q=2$, commuting, $n=1$, $a\ge16$). Not attacked this cycle.
- R3.1 ($q=4$, $n=1$, $E\le R$, $u\ge4$ when $A=T$; also $A\ne T$). Not attacked this cycle.
- R1.2a, R3.2a ($n=2$, $\xi\notin Q_0$, $c(y)=2$). §4.3: $c=4$, $XC,YC\le R$, $\dim L\in\{3,4\}$.
- R1.2b, R2.2, R3.2b ($n=2$, $\xi\in Q_0$). §5: $c=4$, $\alpha(XC)=YU\le R$, $YC\not\subseteq XC$.
- R1.3, R2.3, R3.3 ($n\ge3$). Lemma T and Proposition E(i–iv) apply. When $\xi\notin Q_0$ and $Q$ is elementary, the missing step is an intrinsic rule for $Q_0$; generalizing the median rule needs the codimension profile over the hyperplanes of $Q$.

## 7. Checks

`L3/leaf_O2_linalg.g`, run in GAP 4.16.1 in under 1 minute. It uses 1500 random pairs of commuting unitriangular involutions $\xi,y\in\mathrm{GL}_d(2)$, $3\le d\le6$.
- **Claim 1:** if $\operatorname{codim}(C^\xi\cap C^y)=c(\xi)+c(y)$, then $(\xi y-1)C=XC+YC$. This is §4.1. 491 cases met the hypothesis; 0 failures.
- **Claim 2:** if $(\xi y-1)C=YC$, then $XC\subseteq YC$. This was used in an earlier version of the $e<e'$ argument and also holds by hand, since $\xi y-1=Xy+Y$ and $y$ is invertible. 356 cases met the hypothesis; 0 failures.

The group-theoretic inputs, namely the L2 local models and their identities, were checked in GAP by the L2 review. Lemmas T and S and §4.1 are proved by hand above.
