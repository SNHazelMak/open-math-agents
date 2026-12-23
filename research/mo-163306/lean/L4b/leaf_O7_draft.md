# leaf_O7 — L4b draft (uniform-proof direction)

**Status: partial.** This round closes one new encodable sub-cell of Case I (`O7.I.zIn-allz`). It also corrects a false lemma in the L4 draft (I.1(d)). It proves four order-free lemmas (S1–S3, T) about index-two Chermak–Delgado members of a group that is the top of its own CD lattice, and these lemmas transfer to sibling leaves. The leaf is **not closed**. The open cells are listed in §7.

Target: `Skeleton.lean`, `theorem leaf_O7 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2) (common : w.Common) (hs : w.s = 1) : False`.

Notation is as in `L2/leaf_O7_draft.md` (Case I structure, lines 1–130) and `L4/leaf_O7_draft.md` (decision list, §3).

## 1. Inherited split (unchanged from L4 §3)

| # | Cell | Condition | Status |
|---|---|---|---|
| 1 | O7.I.λ2 | `aOne ∧ lam2` | OPEN, refined in §5 |
| 2 | O7.I.λ4 | `aOne ∧ ¬lam2` | OPEN, refined in §5 |
| 3 | O7.II.n2 | `n = 2` | closed (L3) |
| 4 | O7.II.c1 | `b0 = 2 ∧ p = 1` | closed (L3) |
| 5 | O7.II.c2 | `b0 = 2 ∧ p = 2 ∧ n = 4` | closed (L3) |
| 6 | O7.II.c3 | `p = 1 ∧ q0 = 4 ∧ DFcyc` | closed (L3) |
| 7 | O7.II.c4 | `p = 1 ∧ q0 = 4 ∧ n = 1 ∧ ¬DFcyc` | closed (L3) |
| 8 | O7.II.c5 | `p = 1 ∧ q0 = 8 ∧ n = 1 ∧ b0 = 4 ∧ R8` | closed (L3) |
| 9 | O7.IIa | `p = 1` | OPEN (not attacked this round) |
| 10 | O7.IIb-1 | `p = 2 ∧ b0 = 2` | OPEN (not attacked) |
| 11 | O7.IIb-2 | `b0 = 2` | OPEN (not attacked) |
| 12 | O7.IIb-3 | true | OPEN (not attacked) |

## 2. Correction: L4 Lemma I.1(d) is false

L4 claimed that $N\notin\mathcal C(G_v)$, which is wrong. In Case I we have $H_{G_v}=G_v$, $Z(G_v)=R$, $Z(N)=W=R\langle w\rangle$ and $C_P(N)=W$. Therefore $C_{G_v}(N)=W$, and

$$|N|\,|C_{G_v}(N)| = \tfrac12|G_v|\cdot 2|R| = |G_v||Z(G_v)| = m(G_v).$$

So $N\in\mathcal C(G_v)$, and $N$ is an index-two CD member of $G_v$ with representative $w$. The L4 argument confused "$w\notin Z(G_v)$" with "$w\notin C_{G_v}(N)$".

**Corollary I.1′ (corrected).** The CD interval $[N_2,G_v]$ always contains $N$ and $K\cap G_v$. It contains $J_v$ iff $z_v=z$. Any L4 step that used I.1(d) must be re-derived. No closed cell (rows 3–8) used it; it entered only the L4 sketch for I.λ2/I.λ4.

## 3. General lemmas (order-free)

**Standing hypothesis.** $X$ is a finite 2-group with $m(X)=|X||Z(X)|$, that is, $X$ is the top of its own CD lattice. Write $Z=Z(X)$ and

$$\Sigma(X)=\{\,Y\le X:\ |X:Y|=2,\ |C_X(Y)|=2|Z|\,\}.$$

These are exactly the index-two members of $\mathcal C(X)$, because the weight of $Y$ is $|Y||C_X(Y)|$.

**Lemma S1 (representative and value).** Let $Y\in\Sigma(X)$. Then:
- $C_X(Y)=Z\langle a\rangle$ with $a\in Y\setminus Z$ and $a^2\in Z$;
- $C_X(a)=Y$;
- $g\mapsto[a,g]$ is a homomorphism $X\to Z$ with kernel $Y$ and image $\{1,c_Y\}$, where $c_Y$ is a central involution;
- $c_Y$ does not depend on the choice of $a\in C_X(Y)\setminus Z$.

*Proof.*
1. $C:=C_X(Y)\supseteq Z$ with $|C:Z|=2$, so $C=Z\langle a\rangle$ is abelian and $a^2\in Z$.
2. If $C\not\le Y$, take $c\in C\setminus Y$. Then $X=Y\langle c\rangle$ and $c$ centralises both $Y$ and $c$, so $c\in Z$. This is a contradiction, hence $C\le Y$.
3. $C_X(a)\supseteq Y$ and $a\notin Z$, so $C_X(a)=Y$.
4. $Y\trianglelefteq X$, so $a^g\in C_X(Y^g)=C$. Also $a^g\notin Z$, so $a^g\in aZ$ and $[a,g]\in Z$.
5. Because the commutators are central, $[a,gh]=[a,h][a,g]^h=[a,g][a,h]$, so $g\mapsto[a,g]$ is a homomorphism. Its kernel is $C_X(a)=Y$ of index 2, so its image has order 2.
6. Any other representative is $a z_0$ with $z_0\in Z$, and $[az_0,g]=[a,g]$. ∎

**Lemma S2 (value rule).** Let $Y_1\ne Y_2$ in $\Sigma(X)$, with representatives $a_i$ and values $c_i$. Put $I=Y_1\cap Y_2$, and let $Y_3$ be the third maximal subgroup containing $I$. Then:
- $C_X(I)=Z\langle a_1,a_2\rangle$, of order $4|Z|$, so $I\in\mathcal C(X)$;
- $Y_3\in\Sigma(X)$ iff $c_1=c_2$, and in that case $a_1a_2$ is a representative and $c_3=c_1$.

*Proof.*
1. By S1, $a_2\notin Z\langle a_1\rangle$, since the two elements have different centralisers $Y_2\ne Y_1$. Also $a_i^2\in Z$ and $[a_1,a_2]\in Z$. So $Z\langle a_1,a_2\rangle/Z$ is a Klein four-group, and $Z\langle a_1,a_2\rangle\le C_X(I)$.
2. Then $|I||C_X(I)|\ge \frac{|X|}{4}\cdot4|Z|=m(X)$. Maximality of $m(X)$ forces equality.
3. Now $C_X(Y_3)\le C_X(I)$. Pick $y\in Y_3\setminus I$, so $y\notin Y_1\cup Y_2$.
   - For $i=1,2$, $[a_i,y]=c_i\ne1$, so neither $a_1Z$ nor $a_2Z$ centralises $Y_3$.
   - $[a_1a_2,y]=[a_1,y][a_2,y]=c_1c_2$, because the commutators are central.
4. Hence $|C_X(Y_3)|=2|Z|$ iff $c_1=c_2$, and otherwise $C_X(Y_3)=Z$.
5. For the value, take $g\in Y_1\setminus I$. Then $[a_1a_2,g]=[a_2,g]=c_2$. ∎

*Consequence.* For a central involution $c$, let $E_c$ consist of $Z$ together with the representatives of the points of value $c$. Then $E_c$ is a subgroup, $E_c/Z$ is elementary abelian of some rank $d_c$, and $Y\mapsto a_YZ$ is a bijection from the points of value $c$ onto $(E_c/Z)\setminus\{1\}$. It is injective because $Y=C_X(a_Y)$.

**Lemma S3.** If representatives $a,b$ of $Y_a\ne Y_b\in\Sigma(X)$ do not commute, then $c_{Y_a}=[a,b]=c_{Y_b}$. Equivalently, points with different values have commuting representatives.

*Proof.* From $[a,b]\ne1$ we get $b\notin C_X(a)=Y_a$, so $[a,b]=c_{Y_a}$. Symmetrically, $[b,a]=c_{Y_b}$. Both are involutions, so the two values agree. ∎

**Invariants.** An isomorphism $X\to X'$ carries $\Sigma(X)$ onto $\Sigma(X')$, representatives to representatives, and values to values. It therefore preserves:
- the number $n(X)$ of distinct values;
- the multiset of ranks $\{d_c\}$.

**Lemma T (transfer to an index-two member).** Let $Y\in\Sigma(X)$ with representative $a$. Then $Z(Y)=C_X(Y)=Z\langle a\rangle$ and $m(Y)=|Y||Z(Y)|$, so $\Sigma(Y)$ is defined. The points $Y'\ne Y$ of $\Sigma(X)$ split into two kinds:

- **(ii)** The representative lies in $Y$. These points are exactly the subgroups $C_X(b)$, where $b\in Y$ satisfies:
  - $C_Y(b)\in\Sigma(Y)$ with representative $b$;
  - $C_X(b)\not\le Y$, i.e. $b$ commutes with some element of $X\setminus Y$.

  Their values $c_b$ lie in $Z(X)$. The value $c_b$ equals the value of $C_Y(b)$ in $Y$.
- **(iii)** The representative lies outside $Y$. All such points have value $c_Y$.

*Proof.*
1. By S1, $C_X(Y)\le Y$, so $Z(Y)=C_X(Y)$. Then $m(X)\ge m(Y)\ge|Y||Z(Y)|=\frac{|X|}2\cdot2|Z|=m(X)$.
2. **(ii), forward direction.** Let $b\in Y$ be a representative of $Y'$. Then $C_Y(b)=Y\cap Y'$ has index 2 in $Y$, and by S2,
$$C_Y(C_Y(b))=Y\cap Z\langle a,b\rangle=Z\langle a,b\rangle=Z(Y)\langle b\rangle.$$
   Also $b\notin Z(Y)$, so $C_Y(b)\in\Sigma(Y)$. Finally $C_X(b)=Y'\not\le Y$.
3. **(ii), converse direction.** Let $b$ satisfy both conditions and put $Y_0=C_Y(b)$.
   - $C_X(b)\cap Y=Y_0$ and $C_X(b)\not\le Y$, so $Y':=C_X(b)$ has index 2 in $X$, and $Y'\ne Y$.
   - S1 in $Y$ gives $b^2\in Z(Y)=Z\langle a\rangle$, and $b\notin Z\langle a\rangle$. So $Z\langle a,b\rangle$ is abelian of order $4|Z|$, and it lies in $C_X(Y_0)$.
   - $Y_0$ has index 4, so the weight bound gives $C_X(Y_0)=Z\langle a,b\rangle$.
   - Now $Z\langle b\rangle\le C_X(Y')$, and $|Z\langle b\rangle|=2|Z|$ because $b\notin Z(Y)\supseteq Z$. The weight bound for $Y'$ gives $|C_X(Y')|\le2|Z|$. So $Y'\in\Sigma(X)$ with representative $b$.
   - The value claim follows from S1 by choosing $g\in Y\setminus C_Y(b)$.
4. **(iii).** If the representative $b\notin Y=C_X(a)$, then $a,b$ do not commute, and S3 gives $c_b=c_Y$. ∎

### GAP screen (`leaf_O7_sigma.g` → `leaf_O7_sigma.out`)

The screen covers all nonabelian groups of the given order with $m(X)=|X||Z(X)|$ ("top"). It checks:
- S1 for every point;
- S2 and S3 for every pair;
- the exact set equality of T(ii), and T(iii), for every point.

| Order | nonabelian groups | top | Σ-points | pairs | S2 merges | T checks | failures |
|---|---|---|---|---|---|---|---|
| 16 | 9 | 6 | 18 | 18 | 18 | 18 | 0 |
| 32 | 44 | 22 | 90 | 270 | 270 | 90 | 0 |
| 64 | 256 (all, no cap hit) | 146 | 473 | 1198 | 1032 | 473 | 0 |

At order 64 there are 166 non-merging pairs, so both directions of the S2 "iff" are exercised.

## 4. Application to Case I ($a=1$)

**Case I data (from L2, verified).**
- $H_X=X$ for $X=M,N,G_v$, so all three satisfy the standing hypothesis with the common $m$.
- $Z(N)=W=R\langle w\rangle$ and $Z(G_v)=R$.
- $[w,g]=z_{\nu(g)}$ and $[u,g]=z^{\pi(g)\bmod2}$.
- $u\in D\le N$, $C_P(u)=K$ (the index-two kernel of $\pi \bmod 2$), and $M\le K$, so $\nu(K)=V$.
- $N_2=N\cap K$ and $C_N(N_2)=S=W\langle u\rangle$.
- $G_v=\nu^{-1}\langle v\rangle\supset N$ with index 2.

**Proposition 4.1.**
1. $N\in\Sigma(G_v)$ with representative $w$ and value $z_v$. This is §2: for $g\in G_v\setminus N$ we have $\nu(g)=v$.
2. $N_2\in\Sigma(N)$ with representative $u$ and value $z=[u,t]$.
3. Applying Lemma T to $(X,Y)=(G_v,N)$, the value set of $G_v$ is
$$\mathrm{Val}(G_v)=\{z_v\}\cup C_v,\qquad C_v=\{c_b:\ C_N(b)\in\Sigma(N)\text{ with rep }b,\ v\in\nu(C_P(b))\}.$$
   Every element of $C_v$ lies in $R$.
4. $z\in C_v$ for every $v$. Take $b=u$: we have $C_P(u)=K$ and $\nu(K)=V$.
5. A point of $\Sigma(G_v)$ whose value is neither $z$ nor $z_v$ has its representative in $N_2$. By T(iii) the representative lies in $N$. By S3 it commutes with $u$, whose value in $G_v$ is $z$, so it lies in $K$.

**Refinement of I.λ2 and I.λ4 (encodable).**
- **zIn:** $z\in\{z_v\}$, i.e. $z=z_{v_0}$ for a unique $v_0$, since $v\mapsto z_v$ is injective. In Lean: `⁅w.U, ⊤⁆ ≤ ⁅w.W, w.M⁆`, or equivalently $[U,P]\le[W,P]$.
- **zOut:** the negation of zIn.

Inside zIn, split further on

> **allz:** every index-two CD member $Y$ of $N$ has value $z$. In Lean: `∀ Y : Subgroup N, Y.index = 2 → Y ∈ CD N → ⁅centralizer Y, ⊤⁆ ≤ ⁅w.U, ⊤⁆`, where the right side is $\langle z\rangle$.

**Theorem 4.2 (cell O7.I.zIn-allz closed).** Case I with zIn and allz is impossible.

*Proof.*
1. Under allz, $C_v\subseteq\{z\}$. Together with 4.1(4), $C_v=\{z\}$, so $\mathrm{Val}(G_v)=\{z,z_v\}$.
2. For $v_0$: $\mathrm{Val}(G_{v_0})=\{z\}$, so $n(G_{v_0})=1$.
3. For $v_1\ne v_0$: $z_{v_1}\ne z_{v_0}=z$ by injectivity, so $n(G_{v_1})=2$.
4. The $G_v$ are pairwise isomorphic by the witness overgroup isomorphisms, and $n$ is an isomorphism invariant (§3). Contradiction. ∎

Theorem 4.2 uses neither λ nor δ, so it closes the cell under both I.λ2 and I.λ4.

**Residual necessary conditions (not closures).**
- **zIn ∧ ¬allz:** $|C_{v_0}| = |C_v\cup\{z_v\}|$ for all $v\ne v_0$. The ranks $d_c$ of the value classes must also match across the three $G_v$.
- **zOut:** $|C_v\cup\{z_v\}|$ is independent of $v$, and is at least 2. Moreover:
  - $z$ is a value in every $G_v$;
  - its class contains $(K\cap G_v)$;
  - every other non-$z_v$ value is carried by representatives in $N_2$.

No contradiction was found for these residuals within the time budget. The natural next tool is the rank of the $z$-class. It is $d_z(G_v)=1+\#\{$Σ(N)-points of value $z$ visible from $v\}$, computed via the S2 rank, and it should be compared across $v$.

## 5. Case II

There was no new work on IIa, IIb-1, IIb-2 or IIb-3 this round. The L4 status stands.

## 6. Transfer to siblings

Lemmas S1–S3 and T use only $m(X)=|X||Z(X)|$. They therefore apply to any group that is the top of its own CD lattice: in every leaf, the kernels and overgroups once $H_X=X$ is established. The invariant $n(X)$ (the number of distinct index-two CD values), together with Lemma T, gives a cheap, isomorphism-invariant way to separate an overgroup $G_v$ from its siblings. This is the mechanism of Theorem 4.2. It is a candidate Lean helper:

> `index2_cd_value`: for $Y\in\mathcal C(X)$ with $|X:Y|=2$ and $m(X)=|X||Z(X)|$, $[C_X(Y),X]$ has order 2 and lies in $Z(X)$.

## 7. Summary of the decision list after L4b

| Cell | Status |
|---|---|
| O7.I.λ2 / O7.I.λ4 ∧ zIn ∧ allz | **closed** (Thm 4.2) |
| O7.I.λ2 / O7.I.λ4 ∧ zIn ∧ ¬allz | OPEN |
| O7.I.λ2 / O7.I.λ4 ∧ zOut | OPEN |
| O7.II.n2, c1–c5 | closed (L3) |
| O7.IIa, IIb-1, IIb-2, IIb-3 | OPEN |
