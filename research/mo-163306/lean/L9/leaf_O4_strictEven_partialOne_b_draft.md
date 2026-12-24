# L9b — `leaf_O4_strictEven_partialOne` (uniform-proof attempt, CLOSER round)

**Verdict: the whole leaf is NOT closed. Do not remove the `sorry` at `Skeleton.lean` (theorem
`leaf_O4_strictEven_partialOne`).** I looked for one uniform argument covering all five L7 residual
cells and did not find one. This note gives three new lemmas that hold in every residual cell or in
named cells. They refine two residual cells into smaller sub-branches, but they close none. The final
table maps each L7 residual cell to its status.

Notation, standing facts and the descent convention are exactly those of
`L7/leaf_O4_strictEven_partialOne_b_draft.md` §1, as accepted in `_b_review.md`. In brief:
$D=M\cap N$; $B=H_M$, $C=H_N$ are abelian, normal and self-centralizing; $T=B\cap D$, $C_0=C\cap D$,
$I=B\cap C$; $R,U,W$ are the elementary centres; $f:M\to N$ is an isomorphism with $f(B)=C$;
$Q=P/BC$; $n=e/(2a)$; the lines are $G_i=NB_i$; $[B,P]\le T$; $z_i=[b_i,w]$ span the plane $\Pi\le R$.
**Descent** means a common intrinsic rule $J\le D$ with $J(M)=J(N)=J(G_i)=J$ as subgroups of $P$, which
forces $J=1$. An isomorphic copy alone is never used. No item on the do-not-cite list of
`aletheia/CONTEXT.md` is used, nor Lemma FF (c5L8 H5, refuted).

## 1. Uniform lemma valid in every residual cell

**Lemma T.** $[B,M]\le T\cap f^{-1}(C_0)$ and $[C,N]\le C_0\cap f(T)$.

*Proof.* First, $[B,M]\le[B,P]\le T$ (L7 §1). Next, $C_0=C\cap D$ is normal in $P$ and $[C:C_0]=2$,
so $N$ acts trivially on $C/C_0$; hence $[C,N]\le C_0$. Apply $f$, using $f([B,M])=[f(B),f(M)]=[C,N]$. $\square$

At $a=1$ this reads $[C,N]\le C_0\cap f(I)$, because $T=I$. It also gives $C/f(I)$ trivial as an $N/C$-module.
So every $q\in Q$ satisfies $(q-1)C\le f(I)$ and $(q-1)C\le C_0$. On its own the lemma separates nothing,
but it underlies the two cell-specific lemmas below.

## 2. The elementary alpha1 cell (`aOne_alpha_eps1_elem`)

Here $a=1$, $B$ and $C$ are elementary, alpha1 holds ($c^x\equiv cw^{\epsilon(x)}\bmod I$ with
$\epsilon\neq0$), and by L7 §7 also $\epsilon|_{Q_0}\neq0$ and $\xi\in Q'$. Each $b_i$ acts on $C$ as
$1+\delta_i$, where $\delta_i:C\to I$ kills $I$ and $\delta_3=\delta_1+\delta_2$. Since $[B,N]\le I$ and $I$
acts trivially on $C$, every $\delta_i$ is $N$-equivariant. Also $P_i=\delta_i(C)=\langle z_i,y_i\rangle$ is
a plane (L7 §1, $C_C(B_i)=I$).

**Lemma S (shear separation).** For $i\ne j$, $P_i\cap P_j=0$. Hence $[B,C]=P_1\oplus P_2$ has order 16.
For every $x\in N$ with $\epsilon(x)=1$, the fixed space of $x$ on $[B,C]$ is exactly $\Pi$.

*Proof.* Equivariance gives $y_i^x=\delta_i(c^x)=\delta_i(cw\,u)=y_i+z_i$ for some $u\in I$, and
$z_i^x=z_i$ since $z_i\in R$. So $x$ acts on $P_i$ as a nontrivial shear whose fixed line is
$\langle z_i\rangle$. The group $P_i\cap P_j$ is $x$-invariant. If it is nonzero, the unipotent $x$
fixes a nonzero vector in it, and that vector lies in $\langle z_i\rangle\cap\langle z_j\rangle=0$,
since the $z_i$ are the three distinct nonzero vectors of $\Pi$. Finally,
$[B,C]=\sum_i P_i=P_1+P_2$ because $B=I\langle b_1,b_2\rangle$. $\square$

(This is the §5 argument of L7 with $F=1$. Here no intersection lower bound is available, because
$b_i^2=1$ and $D_*=I$.) GAP screen `leaf_O4_strictEven_partialOne_b_shear.g`: 384 ordered pairs of
equivariant injections of the uniserial plane into random $x$-modules of dimension 3 to 5 gave 0 failures.

**Corollary S2 (two line rules).** Let $\kappa=\dim([C,N]\cap P_i)$ and $\Psi=[C,N,N]$. Then:

1. $\kappa$ does not depend on $i$, and $[C,N]\cap P_i\in\{0,\langle z_i\rangle,P_i\}$.
2. $[C,G_i,G_i]=\Psi+\langle z_i\rangle$. Hence either $\Pi\le\Psi$ (call this **Ψ-in**) or $\Pi\cap\Psi=0$ (**Ψ-out**).

*Proof.* $C$ is the unique CD member of every $G_i$ (L7 §1), so $[C,G_i]=[C,N]+P_i$ is intrinsic, and
the line isomorphisms give its order independently of $i$. The intersection is normal in $N$, hence
invariant under the shear $x$, and the only shear-invariant subspaces of $P_i$ are $0$, $\langle z_i\rangle$
and $P_i$. That proves (1).

For (2), write $X_i=[C,N]+P_i$. In module terms,
$[X_i,G_i]=(N-1)X_i+(b_i-1)X_i$. For $n\in N$, $(n-1)y_i=\epsilon(n)z_i$, so
$(N-1)P_i=\langle z_i\rangle$. By Lemma T, $[C,N]\le C_0=I\langle w\rangle$, and $[C,N]\not\le I$
because $(x-1)c\in wI$. So $\delta_i([C,N])=\langle\delta_i(w)\rangle=\langle z_i\rangle$, while
$\delta_i(P_i)=0$. Combining, $[C,G_i,G_i]=\Psi+\langle z_i\rangle$, and equal orders give the dichotomy. $\square$

**Status.** In Ψ-in, $\Psi=[C,G_i,G_i]$ is a common rule for $N$ and all three lines. Descent would also
need $[B,M,M]=\Psi$ as subgroups. Only $f([B,M,M])=\Psi$ and $[B,M,M]\le[I,Q_0]$ are proved, so Ψ-in
is **open**. Ψ-out is **open**. So the cell is refined to
`aOne_alpha_eps1_elem_{Psi_in, Psi_out}` × $\kappa\in\{0,1,2\}$, but nothing is closed.

**Why the m>2 machinery does not transfer (recorded so it is not retried).** At $m=2$, $E_C=C\neq IZ(N)$
in alpha, so the stable test of L7 §2 does not apply to $E(C)=C$. Then $S=C_Q(I)=1$ and $H=C$, so the
rank-one isolation and the $\Phi(H)$ quotient of L7 §§4–5 degenerate. The same obstruction applies to
`aOne_alpha_eps0_elem`. There $\epsilon=0$, so Lemma S has no shear and the planes $P_i$ all lie in $R$
(by equivariance, as in L7 §6). I obtained nothing new in that cell beyond Lemma T.

## 3. `aLarge_n2_derived2`: the three-way split at $l=1$

Here $n=2$, $a=2^m\ge4$, $Q=\langle\bar d,\bar t\rangle$ is Klein, $I$ is elementary, $[I:U]=2$,
$[I,d]=\langle p\rangle\le R$ and $[I,Q]\le R$ (L7 §10). Also $S=N/C\simeq M/B$ is nonabelian with
$|S'|=2$. In the notation of L7 §10c, $X=CT/C$ and $Y=f(BC_0)/C$, with $l=1$.

L7 §10c handled $X\le Y$ only under $l\ge2$, because it used that $Y$ is the unique abelian maximal subgroup
of $S$. So at $l=1$ the cell splits exhaustively into three sub-branches:

* **(α) $X\not\le Y$;**
* **(β) $X\le Y$ with $Y/X$ mapping onto an odd involution $q$ of $Q$;**
* **(γ) $X\le Y$ with $Y/X\mapsto\bar d$, i.e. $f(BC_0)=CD$.**

Sub-branch (γ) is not excluded at $l=1$. L7's exclusion of $q=\bar d$ used that $\bar d$ has rank at least
2 on $C_0/I$, which is the hypothesis $l\ge2$.

**Lemma P (the fixed line in (β)).** In (β), $f(I)=I^qW$, $[I:I^q]=2$, $I^q\ne U$, and
$f(\langle p\rangle)=\langle p\rangle$.

*Proof.* The strict bound gives $C_B(C_0)=I$. Hence
$f(I)=C_C(f(BC_0))=C_C(\widetilde Y)$, where $\widetilde Y=CT\langle\tilde q\rangle$ is the preimage of $Y$.
Since $C_C(T)=IW$ for $a>1$ and $w$ is central in $N$, $f(I)=I^qW$. Comparing orders, using $w\notin I$,
gives $[I:I^q]=2$. An odd element moves $U$ (L7 §1), so $I^q\neq U$. Since $C_0$ and $B$ centralize $I$,
$[I,M]=[I,d]=\langle p\rangle$. As $I^q\not\le U=\ker(d-1)$, also
$[I^qW,N]=[I^q,\langle q,\bar d\rangle]=[I^q,d]=\langle p\rangle$. Therefore
$f(\langle p\rangle)=f([I,M])=[f(I),N]=\langle p\rangle$. $\square$

This is L7 (10.3) without the hypothesis $l\ge2$. It closes (β) as soon as $\langle p\rangle$ is recognized
by one rule in $M$, $N$ and all three lines. The natural candidate is $J(X)=[Z_2(X)\cap A_X,X]$, which
contains $\langle p\rangle$ in $M$ and in $N$ because $I\le Z_2(M)$ and $f(I)\le Z_2(N)$. Its equality with
$\langle p\rangle$ in the lines is **not proved**. (α) and (γ) are **open**.

## 4. `aLarge_nMore_tight`, `aLarge_nMore_slack`

Nothing new. Lemma T holds, and the L7 §9 inequality $[I:U]\ge n$ still makes the two rows exhaustive.
I found no uniform argument. The half-weight and odd cuts (L7 §§8–9) need either $a\ge n$, or
$a\lambda_0^2>n$, or a cyclic $Q_0$, and none of these holds in these rows.

## 5. Table: L7 residual cells → status

| L7 residual cell | L9b status | where |
|---|---|---|
| `aOne_alpha_eps0_elem` | **open** (Lemma T only) | §1, §2 last paragraph |
| `aOne_alpha_eps1_elem` | **open**; refined by Lemma S and Corollary S2 into Ψ-in / Ψ-out (× κ) | §2 |
| `aLarge_n2_derived2` | **open**; refined into (α), (β), (γ); in (β), Lemma P gives $f\langle p\rangle=\langle p\rangle$ but line recognition is missing | §3 |
| `aLarge_nMore_tight` | **open** | §4 |
| `aLarge_nMore_slack` | **open** | §4 |

Closed this round: **none**. All L7 closures stand unchanged (see `L7/..._b_review.md`).

## 6. Verification

* `leaf_O4_strictEven_partialOne_b_shear.g` (GAP 4.16.1, under 1 minute): 384 pairs, 0 failures for
  Lemma S's linear core. This is a local algebra control, not a witness search.
* Rigor levels:
  * Lemma T and Lemma S: complete proofs.
  * Corollary S2: a sketch. The $i$-independence of $|[C,G_i]|$ assumes the three lines are isomorphic
    (via $P$-conjugacy or $f$-images), which a referee must check against L7 §1.
  * Lemma P: a sketch. It uses $C_B(C_0)=I$ and $C_C(T)=IW$ at $a>1$, taken from L7 §10c, and those
    must be checked at $l=1$.
  * None of these closes a cell, so a gap in S2 or P affects only the refinement, not the verdict.
