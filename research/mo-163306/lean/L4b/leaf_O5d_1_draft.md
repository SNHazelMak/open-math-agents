# O5d-1 — uniform proof by plane transport

**Proved informally.** In `Skeleton.lean`, `leaf_O5d_1` follows without
`h : O5.apart w`. The proof therefore closes `leaf_O5d_2` and indeed the
unsplit `leaf_O5`. No residual sub-branch remains.

This uses the synchronized chains of `L3/leaf_O1_draft.md` §§1–4 (reviewed
in `L3/leaf_O1_review.md`), the shifted indexing and subgroup count of
`L4/leaf_O5d_1_draft.md`, and the cumulative elementary subgroup idea of
`L4/leaf_O1.lean`. The **one-sided replacement** below makes the input
independent of both ranks. The proof is given in full; it does not rely on
the completeness of any Lean attempt or on a commutator-tower assertion.

## 1. Uniform hypotheses and CD facts

Let $D=M\cap N$, let $f:M\to N$ be the witness isomorphism, and let $G$
range over $N<G<P$. From `c.full` and the two witness quotients,

$$
M/D\simeq C_2^2,\qquad N/D\simeq C_4.
$$

For a finite group $X$ write $m(X)$ for the maximum of $|Y||Z|$ over
elementwise commuting subgroup pairs in $X$. Write $\mathcal C(X)$ for
the Chermak–Delgado lattice of first coordinates of maximizing pairs,
and $H_X,K_X$ for the greatest and least members. Put

$$
H=H_M,\quad J=H_N,\quad A=H_D,\quad C=K_D,\quad
S=\Omega_1 Z(D),\quad U=\Omega_1 Z(M).
$$

The other inputs are exactly:

* `hb`: $H_G\le J$ for every $G$. Indeed `w.b` is the maximum of
  $[H_G:H_G\cap J]$ (raw indices, not logarithms).
* `plane`: $HN=P$, so $HD=M$ and $[H:H\cap D]=4$.
* `hs`: $[S:S\cap U]\ge4$, by `w.s = Nat.log 2 (w.U.relIndex w.SD)`.
  This does not require a prior proof that $U\le D$.
* `middle`: $[JD:D]=2$.

We use only the following elementary CD facts (CASETREE F15).
Maximizing pairs are mutual centralizers, since enlarging either
coordinate to the full centralizer cannot improve the maximum.
Given maximizing pairs $(Y,Z),(Y',Z')$, the pairs
$(Y\vee Y',Z\cap Z')$ and $(Y\cap Y',Z\vee Z')$ commute. Their product
of weights is at least $m(X)^2$, by
$|Y\vee Y'||Y\cap Y'|\ge |Y||Y'|$ and the corresponding inequality for
$Z,Z'$. Thus both maximize, and both inequalities are equalities.
Consequently the lattice is closed under meets and joins, its joins
are products, and centralization is an order-reversing involution.
The extrema are characteristic, $K_X=C_X(H_X)\le H_X$, and isomorphisms
transport the whole lattice and the pairs. In particular $f(H)=J$ and
$f(K_M)=K_N$.

## 2. Getting the same two covers at rank one

Both coordinates of any maximizing pair in $G$ lie in $H_G\le J\le N$.
Hence $m(G)=m(N)=m(M)$, the last equality by $f$. This is where `hb`
replaces the strict gain on a line used at rank two: a rank-one gain of
two against a cost of two is not strict.

**One-sided replacement.** Put $A'=H\cap D$. Since $D$ centralizes $S$
and $HD=M$, we have

$$
S\cap K_M=C_S(H)=C_S(M)=S\cap U.
$$

The pair $(A',K_M\vee S)$ commutes in $M$: $A'$ centralizes $K_M$ as a
subgroup of $H$, and centralizes $S$ as a subgroup of $D$. Its weight is

$$
|A'||K_M\vee S|
\ \ge\ \frac{|H|}{4}\,|K_M|\,[S:S\cap U]\ \ge\ m(M).
$$

Thus it maximizes in $M$. In particular $K_M\le A'$ **because the least
CD member lies below every first coordinate**. Both coordinates are now
in $D$. It follows that $m(D)=m(M)$, and the pair maximizes also in
$D$. Conversely every maximizing pair of $D$ maximizes in both kernels
and thus has the same dual there. In particular $A\le H\cap D=A'$;
the reverse inclusion follows from optimality in $D$. We obtain

$$
A=H\cap D,\qquad C=K_M\vee S,\qquad
K_M,K_N\le C\le A\le H,J.
$$

The gain is exactly four. In particular no line of $M/D$ centralizes
$S$: lift the line in $H$, where centralizing $S$ would also centralize
$K_M\vee S$ and hence put the lift in $A$. This last observation is not
needed below.

Since $H,D$ are normal in $M$, $[D,H]\le A$ and $H/A\simeq C_2^2$.
Also $A$ is normal in both kernels, being characteristic in $D$.
By $|J|=|H|$ and `middle`,

$$
[H:A]=[J:A]=4,\qquad [J:J\cap D]=[J\cap D:A]=2. \tag{1}
$$

**Covers.** If $A<Y<H$ were a CD member of $M$, then $Y$ would project
to a line in $M/D$, and $C_M(Y)\le C_M(A)=C\le D$. Its maximizing pair
would therefore lie in $G=NY$ and maximize there too. But $Y\not\le N$,
contrary to $H_G\le N$. So $H$ covers $A$ in $\mathcal C(M)$.

For $X=M,N$, the interval $[C,A]$ in $\mathcal C(X)$ is precisely
$\mathcal C(D)$: both coordinates of any pair in the interval belong to
$D$ by duality, and the converse follows by equal weights. The maximum
number of strict steps in $\mathcal C(X)$ is

$$
\ell(\mathcal C(D))+2\ell([A,H_X]).
$$

Indeed cutting a lattice interval at any member $T$ adds the lengths of
the two resulting intervals. For the upper bound project a chain by
$Y\mapsto Y\cap T$ and $Y\mapsto Y\vee T$; each strict step is strict
in at least one projection by $|Y\cap T||Y\vee T|=|Y||T|$. For the
lower bound concatenate longest chains. Cut at $C,A$ and use duality
between $[K_X,C]$ and $[A,H_X]$. The two total lengths agree by $f$,
so **$J$ covers $A$ in $\mathcal C(N)$** as well.

## 3. Advancing the optimal pair without escape

Start $F_0=H$, $L_0=1$, and define

$$
F_{i+1}=A\cap f(F_i),\qquad L_{i+1}=S\vee f(L_i).
$$

We prove at every step that $(F_i,K_M\vee L_i)$ maximizes in $M$,
that $L_i\le D$ is elementary abelian, and that
$L_i\le S\vee f(L_i)$. These hold initially. Assume them at $i$,
write $L=L_i$, and put $E=f(L)$. Then $(f(F_i),K_N\vee E)$ maximizes
in $N$. Since $K_N\le A$, the join $A\vee E=A\vee(K_N\vee E)$ belongs
to $[A,J]$ in $\mathcal C(N)$, so is $A$ or $J$.

Suppose it is $J$. Since $A\trianglelefteq N$, $J=AE$, so by (1) there
are $e\in E\setminus D$ and $\ell\in(E\cap D)\setminus A$; indeed
$J\cap D=A(E\cap D)$. Define

$$
Q=\{x\in D:x^2=1,\ [x,L]=1\},\qquad Y=\langle Q\rangle .
$$

Any member of $D$ centralizing $E$ centralizes $L$, since $L\le S\vee E$
and $S\le Z(D)$. Thus $\ell\in Q$ as $E$ is elementary abelian. For
$x\in Q$, $f(x)$ squares to one and centralizes $E$. As $N/D$ is cyclic
of order four, either $f(x)$ or $f(x)e$ belongs to $D$. This choice
still squares to one and centralizes $E$, hence lies in $Q$. It follows
that $f(Y)\le YJ$ since $e\in J$ and $J\trianglelefteq N$. But

$$
[Y:Y\cap A]=[f(Y):f(Y)\cap J]
\le [YJ:J]=[Y:Y\cap J]<[Y:Y\cap A].
$$

The first equality uses $f^{-1}(J)\cap D=H\cap D=A$, and strictness
uses $\ell$. This contradiction excludes escape. We used a generated
subgroup $Y$, not a claim that the involutions in a centralizer form a
subgroup.

Thus $E\le A\le D$. Now $L_{i+1}=S\vee E$ is elementary abelian since
$S$ centralizes $D$, and $L_i\le L_{i+1}$ implies
$L_{i+1}\le S\vee f(L_{i+1})$. Combine $(A,C)$ with the transported
pair in $N$ by meet on the first coordinate and join on the second.
The result is

$$
(A\cap f(F_i),\ C\vee K_N\vee E)=(F_{i+1},K_M\vee L_{i+1}).
$$

Both coordinates are in $D$, so this pair maximizes in $M$ as well.
This completes the induction. Since $A\vee f(F_i)$ is also in the
two-member interval $[A,J]$, it follows that

$$
[F_i:F_{i+1}]=[A f(F_i):A]\in\{1,4\}. \tag{2}
$$

## 4. The synchronized chain and last strict step

Set $X_0=M$, $X_{i+1}=D\cap f(X_i)$. The chains $X_i,F_i$ are decreasing
by induction, with $X_1=D$, $F_1=A$. Let $n$ be the first index with
$F_{n+1}=F_n=:B_*$. Finiteness gives such an $n$, and $n\ge1$ by (1).
Then $B_*\le f(B_*)$, hence $B_*=f(B_*)$ by order.

Three useful invariants are:

1. $X_i\cap H=F_i$. This holds at zero. For the next step
   $X_{i+1}\cap H=A\cap f(X_i)=A\cap f(X_i\cap H)$ since
   $f^{-1}(A)\le H$.
2. $[X_i:X_{i+1}]\le[N:D]=4$. For $1\le i\le n$, (2) and the first
   invariant give

   $$
   |M|/4^i\le |X_i|=|F_i|[X_i A:A]\le (|H|/4^i)[D:A]=|M|/4^i .
   $$

   Thus every drop up to $n$ is full, and $X_i A=D$ for $1\le i\le n$.
3. $[X_{i+1},F_i]\le F_{i+1}$ and $z^2\in F_{i+1}$ for $z\in F_i$.
   At zero this is $[D,H]\le A$ and the exponent of $H/A$. At the
   next step the commutators and squares are in $A$ by $F_{i+1}\le A$
   and normality of $A$ in $D$. They are also in $f(F_{i+1})$ by
   transporting the current inclusions, since $X_{i+2}\le f(X_{i+1})$
   and $F_{i+1}\le f(F_i)$. Thus they are in $F_{i+2}$.

Consider $g:X_{n-1}\to N/A$, $x\mapsto f(x)A$. Its kernel is $B_*$:
indeed $f(X_{n-1})\cap A=X_n\cap A=F_n=B_*=f(B_*)$. It is onto since

$$
|X_{n-1}|/|F_n|=4[M:H]=4[D:A]=[N:A].
$$

The product $X_nF_{n-1}$ equals $X_{n-1}$ as a set, since the
intersection is $F_n$ and the two final drops have index four.
By invariant 3 the images of these factors under $g$ commute and the
second has exponent dividing two. Hence every square of $N/A$ is a
square in $g(X_n)$. But

$$
g(X_n)\simeq X_n/B_*=X_n/(X_n\cap A)\simeq D/A.
$$

Thus the **sets** of squares in $N/A$ and $D/A$ have equal cardinality.
This contradicts strict inclusion: for a generator lift $tD$ of
$N/D\simeq C_4$, $t^2A\notin D/A$. This also treats $n=1$ and uses
normality of $B_*$ only in $X_{n-1}$ as a kernel. $\square$

## 5. Scope and GAP screens

The common lemma needs only `w`, `c.full`, `hb`, `plane`, `hs`,
`middle`. It uses neither minimality, `c.safe`, the rank values, nor
`h`. In particular the rank-two O1 proof **does transfer**: §2 above
uses `hb` instead of strict gain and `hs` instead of the rank of $W$.
For O1 the old inputs suffice to supply these bounds. The proof also
handles O5d-2 without change. It does not assert a closure at $s=1$
(the one-sided gain may be too small) or at $b=2$ (a line optimum
is no longer excluded by `hb`). No order bound or result on the
do-not-cite lists is used.

GAP 4.16.1, `-q -b --quitonbreak`, all runs completed with no assertion
failures. These are local tests and controls, not witness enumerations.

* **`L4b/leaf_O5d_1_gain.g`** tests the one-sided replacement under
  $HD=M$ alone on nonabelian SmallGroups of orders 8, 16, 32 and 26
  selected IDs of order 64. The respective numbers of plane markings
  were 2, 24, 298, 300. Seven at order 32 and six at order 64 had gain
  four. All thirteen gave the claimed pair of $D$, $K_M\le H\cap D$,
  and nontrivial action on $S$ on all lines. There were two covers
  and 33 intermediate optima across the other markings; each intermediate
  pair attained the same weight in its corresponding line. A cyclic
  factor shift on one to three copies of `SmallGroup(64,242)` exercised
  the $L_i,F_i$ recurrence, duality, full drops and stabilization. These
  shift controls have $N=M$ and a Klein quotient, not the middle case.
* **`L4/leaf_O5d_1_tests.g`**, rerun: all nonabelian groups through
  order 32 and `SmallGroup(64,242)`. The CD tests checked 212 equal-weight
  intervals and the length identity, including 20 index-four covers.
  Prescribed delayed escapes at steps 2, 3, 4 used 4, 8, 16 corrections
  respectively and passed the generated-subgroup index comparison.
* **`L3/leaf_O1_tests.g`**, rerun: 32 and 264 full Case-2 markings with
  isomorphic kernels at orders 32 and 64. There were 256 escapes, 480
  corrections and 744 positive-length trial chains, 156 with at least
  two drops; none of those positive chains had all drops full. The
  separate elementary-quotient controls passed for lengths 0–5.
* **`L4/leaf_O5d_1_chain.g`**, rerun: direct-product controls with
  middle image but $N/D$ Klein passed the shifted invariants, terminal
  kernel, surjectivity and square-count equality at indices 1–5
  (two squares in every comparison).
