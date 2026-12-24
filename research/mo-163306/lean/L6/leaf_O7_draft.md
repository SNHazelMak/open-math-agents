# leaf_O7 — L6 draft (independent attempt, uniform-proof direction)

**Status: PARTIAL. The leaf is NOT closed.** This round works only on the Case I residual
**O7.I.low**. It proves two new order-free lemmas there (Lemma 2: $[y,D]=[y,N]$; Lemma 3: a rank-profile
classification). These kill one sub-branch (I.low.B) and split the rest into **I.low.A** and **I.low.C**.
Lemma 5 gives a conditional descent closure. The other four residual cells (I.in, I.out, IIa.large, IIb-3)
were not advanced.

Notation is that of `L5/leaf_O7_draft.md` §§1–2, with the L5 review's Y = Z repair. The I.low hypotheses are:
Case I ($a=1$), full CD tops, $Z(M)=U=R\langle u\rangle$, $Z(N)=W=R\langle w\rangle$, $Z(G_v)=Z(P)=R$, all
elementary; $e=2$; $z\notin Z=[w,M]$; $E(G_v)=E(N)$ for all three $v$; $T_1\cap Z=1$; $y:=f(w)\notin D$.
Here $E(X)=\{g: g^2\in B(X),\,[g,X]\le B(X)\}$, $x=f^{-1}(u)\in D$, $\ell=[x,M]=[x,D]=\langle f^{-1}(z)\rangle\le R$,
$E(M)=S\langle x\rangle$, $E(N)=S\langle y\rangle$, $Y=[y,N]=f(Z)$ (a plane in $R$), $Y_0=[y,D]$, $T_1=Y\langle z\rangle$.
Also $N_2=D\langle t^2\rangle=C_P(S)$, $t\in N$ odd, and $k_v\in M$ lifts $v\in V$.

## 1. $y$ is a second-centre element of $P$ (Lemma 1)

**Lemma 1.** $[y,P]\le R$. The map $\psi:P\to R$, $\psi(g)=[y,g]$, is a homomorphism with $\Phi(P)\le\ker\psi$.
Moreover $y\in N_2\setminus D$.

*Proof.* $y\in E(N)=E(G_v)$ gives $[y,G_v]\le B(G_v)=R$ for each $v$, and $P=\bigcup_v G_v$. Since $R=Z(P)$
is elementary, $\psi$ is a homomorphism into an elementary abelian group, so it kills squares and commutators.
Thus $y\in Z_2(P)$, and c3 H8.3 gives $Z_2(P)\le M\Phi(P)\cap N=M\langle t^2\rangle\cap N=D\langle t^2\rangle=N_2$.
Finally $y\notin D$ by the I.low hypothesis. $\square$

In particular $\psi(t^2)=\psi(t)^2=1$, so $\psi(N_2)=\psi(D)=Y_0$.

## 2. The full-restriction lemma (Lemma 2, new)

**Lemma 2.** In I.low, $Y_0=[y,D]=Y$. Equivalently $\psi(t)\in\psi(D)$.

*Proof.* Compare the characteristic subgroups $C_X(E(X))$, which $f$ matches.

* In $M$: $u$ is central, $C_M(w)=D$ (because $[w,g]=z_{\nu(g)}$ and $v\mapsto z_v$ is injective), and
  $[x,D]=\ell$ has order 2. So $C_M(E(M))=C_D(x)$, of order $|D|/2$.
* In $N$: $w$ is central, $C_N(u)=N_2$ (because $[u,g]=z^{\pi(g)\bmod 2}$), and $\psi|_{N_2}$ has image $Y_0$.
  So $C_N(E(N))=C_{N_2}(y)$, of order $|N_2|/|Y_0|=2|D|/|Y_0|$.

Since $f(E(M))=E(N)$, these orders agree, so $|Y_0|=4=|Y|$. As $Y_0\le Y$, we get $Y_0=Y$. $\square$

This removes the "$Y_0$ of rank one, $z\in Y_0$" branch of L5 Claim I. The L5 statements remain true:
$Z\cap Y_0=Z\cap Y\le Z\cap T_1=1$.

*Corollary 2a.* $f$ induces $M/C_D(x)\cong N/C_{N_2}(y)\cong C_2^3$ (both elementary abelian). $f(D)$ is the
centralizer of the rank-2 classes of $E(N)/W$, and $f(C_M(x))=N_2$. This is a consistency check, not a
contradiction. In $N$ the only point (index-two centralizer of a class-size-2 element) is $N_2$ ($u$ has
rank 1, $y$ rank 2, $uy$ rank $\dim T_1\ge 2$). In $M$ the only point is $C_M(x)$. Hence $f(C_M(x))=N_2$
for **every** kernel isomorphism $f$.

## 3. Rank profile of the overgroups (Lemma 3, new)

By Lemma 2 the class $\bar b_v:=\psi(k_v)\bmod Y\in R/Y$ does not depend on the lift of $v$ in $G_v\setminus N$,
since lifts differ by $N$ and $\psi(N)=Y$. It is linear in $v$ because $\psi$ is a homomorphism on $P$. Put
$\bar z=z\bmod Y$ and $\bar z_v=z_v\bmod Y$. Since $T_1\cap Z=1$, $v\mapsto\bar z_v$ is injective and
$\bar z_v\notin\langle\bar z\rangle$.

$E(G_v)/R=\langle u,w,y\rangle$ is elementary of rank 3, and each $g\in E(G_v)$ gives the homomorphism
$[g,-]:G_v\to R$. With $G_v=D\langle t,k_v\rangle$, $\psi(t)\in Y$ (Lemma 2) and $\pi(k_v)=0$, the
**commutator ranks** $\operatorname{rk}(g)=\dim[g,G_v]$ are:

| $g$ | $[g,G_v]$ | rank |
|---|---|---|
| $u$ | $\langle z\rangle$ | 1 |
| $w$ | $\langle z_v\rangle$ | 1 |
| $uw$ | $\langle z,z_v\rangle$ | 2 |
| $y$ | $Y+\langle\psi(k_v)\rangle$ | $2+\dim\langle\bar b_v\rangle$ |
| $uy$ | $Y+\langle z,\psi(k_v)\rangle$ | $2+\dim\langle\bar z,\bar b_v\rangle$ |
| $wy$ | $Y+\langle z_v\psi(k_v)\rangle$ | $2+\dim\langle\bar z_v+\bar b_v\rangle$ |
| $uwy$ | $Y+\langle z,z_v\psi(k_v)\rangle$ | $2+\dim\langle\bar z,\bar z_v+\bar b_v\rangle$ |

The rank multiset of the seven nonzero vectors of $E(G_v)/Z(G_v)$ is an isomorphism invariant of $G_v$.

**Lemma 3.** The multiset is the same for all three $v$ if and only if exactly one of the following holds:

* **(A)** $\bar b\equiv0$ or $\bar b_v=\bar z_v$ for all $v$;
* **(C)** for every $v$: $\bar b_v\notin\langle\bar z\rangle$ and $\bar b_v\notin\bar z_v+\langle\bar z\rangle$.

The mixed sub-branch **(B)**, where every $\bar b_v\in\bar z+\langle\bar z_v\rangle$ with $\bar z\ne0$, is impossible.

*Proof.* Suppose first $\bar z\ne0$ ($z\notin Y$). The four bits give multisets $\{2,3,3,4\}$ for
$\bar b_v\in\{0,\bar z_v\}$, $\{3,3,3,4\}$ for $\bar b_v\in\{\bar z,\bar z+\bar z_v\}$, and $\{3,3,4,4\}$
otherwise, so all three $v$ fall in one class.

* Class $\{0,\bar z_v\}$: the zero set of $\bar b$ is a subspace. If it is a line $\langle v_0\rangle$, then
  linearity gives $\bar z_{v_0}=0$, which is impossible. Hence $\bar b\in\{0,\bar z_\bullet\}$.
* Class (B): $\bar b_v+\bar z\in\{0,\bar z_v\}$ for all three $v$. Adding the three relations
  ($\bar b$ and $\bar z_\bullet$ are linear, and $\sum_v\bar b_v=0$) gives $\bar z\in\bar Z$, which contradicts
  $T_1\cap Z=1$.

If $\bar z=0$ ($z\in Y$), the multisets are $\{2,2,3,3\}$ for $\bar b_v\in\{0,\bar z_v\}$ and $\{3,3,3,3\}$
otherwise. The same linearity argument gives (A) or (C). $\square$

*Mechanical screen.* `L6/leaf_O7_rank.g` checks the equivalence exhaustively over $R/Y=\mathbf F_2^n$,
$n=2,3,4$, every $\bar z$ (zero allowed), every admissible injective $\bar Z$ and every linear $\bar b$:
712,416 configurations, 306,120 invariant ones (5,892 of class A, 300,228 of class C), **0 failures**
(`leaf_O7_rank.out`).

**Normal form in (A).** If $\bar b_v=\bar z_v$, replace $y$ by $y^*=yw\in E(N)$. Then
$\psi^*(g)=[y^*,g]=\psi(g)z_{\nu(g)}$, $\psi^*|_N=\psi|_N$, and $\psi^*(k_v)\in Y$. So in (A) we may assume
$$[y^*,P]=[y^*,D]=Y,\qquad C_P(y^*)D=P,\qquad [P:C_P(y^*)]=4 .$$
Every lemma above holds for $y^*$ (it is a rank-2 element of $E(N)\setminus S$). For the record, in (A) the
rank-2 classes of $E(G_v)/R$ are $uw$ (commutator space $\langle z,z_v\rangle$) and $y^*$ (space $Y$), and these
spaces meet trivially.

## 4. Points of the overgroups and a conditional descent

**Lemma 4.** In I.low, the points of $G_v$ are exactly $N$ and $Q_v=C_{G_v}(u)=D\langle t^2,k_v\rangle$.
Their intersection is $N_2$ for all $v$. $N_2$ is also the unique point of $N$, and $C_M(x)$ is the unique point
of $M$.

*Proof.* Points are the centralizers of class-size-2 elements, which are the rank-1 elements of $E(X)$
(L5 §2 repairs). By the table only $u,w$ have rank 1 in $G_v$. For $N$ and $M$ see Corollary 2a. $\square$

Let $\Pi(X)$ be the intersection of the points of $X$. Then
$$\Pi(N)=\Pi(G_1)=\Pi(G_2)=\Pi(G_3)=N_2,\qquad \Pi(M)=C_M(x),\qquad f(C_M(x))=N_2 .$$

**Lemma 5 (conditional closure).** Suppose that for some isomorphism-invariant characteristic-subgroup functor
$\theta$ we have $1\ne\theta(N_2)=\theta(C_M(x))$ (equality as subgroups of $P$) and $\theta(N_2)\le D$. Then
I.low is impossible.

*Proof.* $J:=\theta(N_2)$ is characteristic in $N_2\lhd P$, so $J\lhd P$. It is computed by the rule
$X\mapsto\theta(\Pi(X))$ in $N$ and in every $G_v$, so every overgroup isomorphism preserves it. Also
$f(J)=f(\theta(C_M(x)))=\theta(N_2)=J$. Single-isomorphism descent (L2 review, r2 Lemma 10) then gives a
smaller witness. $\square$

Notes on applying Lemma 5:

* $\theta=$ derived subgroup: $N_2'\le D$ because $N_2/D$ is cyclic. Also $N_2'\ne1$: $N_2$ is a maximal
  subgroup of $N$, and no witness kernel has an abelian maximal subgroup (c1 H1.1). So I.low is closed
  **whenever $C_M(x)'=N_2'$**. Both contain $C_D(x)'$, and $C_M(x)\cap N_2=C_D(x)$, of index 4 in each.
* $\theta=Z$ fails: $Z(C_M(x))=U\langle x\rangle\ne S=Z(N_2)$. Neither $[Z(\Pi X),X]$ nor $Z(\Pi X)\cap Z(X)$
  is common to $N$ and the $G_v$.

## 5. Updated I.low table (both $\lambda$)

| Cell | Status |
|---|---|
| I.low with $[y,D]\ne[y,N]$ | CLOSED (Lemma 2) |
| I.low.B ($z\notin Y$, $\bar b_v\in\bar z+\langle\bar z_v\rangle$) | CLOSED (Lemma 3) |
| I.low with $C_M(x)'=N_2'$ (or any $\theta$ as in Lemma 5) | CLOSED (Lemma 5 + c1 H1.1) |
| **I.low.A** ($\bar b\in\{0,\bar z_\bullet\}$; normal form $[y^*,P]=[y^*,D]=Y$) | OPEN |
| **I.low.C** (generic $\bar b$, rank multiset $\{3,3,4,4\}$ or $\{3,3,3,3\}$) | OPEN |

Exact witness constraints in the open I.low cells, for the YES side: $y=f(w)\in Z_2(P)\cap(N_2\setminus D)$,
$[y,D]=[y,N]=f(Z)$ a plane in $R$ meeting $Z\langle z\rangle$ trivially, $\psi(t)\in Y$, $f(C_M(x))=N_2$, and
$C_M(x)'\ne N_2'$ (and likewise for every functor $\theta$ in Lemma 5). $M/C_D(x)\cong N/C_{N_2}(y)\cong C_2^3$.
In (A), $\dim R\ge4$ (or $\ge5$ when $z\notin Y$). In (C), $\dim R/Y\ge2$, plus one more dimension when $z\notin Y$.

**Not addressed this round:** O7.I.in, O7.I.out, O7.IIa.large, O7.IIb-3. Their L5 descriptions are unchanged.

## 6. Checks

* `L6/leaf_O7_rank.g` / `.out`: the Lemma 3 screen above, 0 failures, about 1 minute.
* Lemmas 1, 2 and 4 are short counting arguments from reviewed inputs: c3 H8.3, the L5 §2 point machinery,
  and Claim I's $x\in D$, $[x,D]=\ell$. They have no small-group controls, because their hypotheses require a
  witness, which has order at least 8192.
