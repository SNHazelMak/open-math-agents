# O6 strict plane — L9 CLOSER attempt, uniform direction

**Outcome: the whole leaf `leaf_O6_plane_s1_strict` is NOT closed.**
No uniform argument covering all six L7 residual cells was found.
This document records (i) a uniform reformulation valid in every row,
(ii) one new exhaustive split of the two $j=2$ partial rows along
$a=1$ versus $a\ge2$, (iii) a rigid structure theorem for the new
$a=1$ slice (proved), and (iv) the residual table. All six L7 cells
remain open; nothing below is claimed to close any of them. The
decider verdict for this leaf is therefore **failed**.

## 1. Inputs

Hypotheses and notation are those of the Lean leaf and of the
accepted drafts `L5/leaf_O6_plane_s1_strict_draft.md` and
`L7/leaf_O6_plane_s1_strict_draft.md` (§1, equations (1)–(7) there,
cited below as L7 (1)–(7)). In particular

$$
 [C:I]=[B:I]=4a,\ [T:I]=a,\ [F:X]=a,\ [L:X]=4a/j,\
 [M:H_M]=[N:H]=4an/j,\ \frac{m(P)}{|P||R|}=\frac hn,
$$

$j/2\le k\le a$, $I\cap W=R$, $U\le I$ for $j=2$,
$W\le B\cap D$, $W\cap H_M=R$, and for $w\in W-R$:
$C_M(w)=D$, $[w,M]=Z$ is a plane in $R$.
Only accepted inputs are used; none of the S2-full do-not-cite items
($N=HF$, $[C,B]\le R$, $[C,P]\le T_0$, $[B,t]\le B_0$, $[B,P]\le B_0$,
$V_M<T_0$, $Z_N^0\le R$, $e_N=2e_M$, $Q_N\cong F/X$) is used, and the
invalid $R$-valued pairing count is not used.

## 2. Uniform reformulation (all rows)

**Lemma U1.** For each $X\in\{M,N,G_1,G_2,G_3\}$,

$$
 m(X)=\frac{2h}{n}\,|X|\,|Z(X)| .
$$

*Proof.* $m(X)=m(P)=|P||R|h/n$. For the kernels $|X||Z(X)|=
\tfrac14|P|\cdot2|R|$; for the lines $|X||Z(X)|=\tfrac12|P||R|$. $\square$

So **Ptop** ($h=n$; this includes both full rows, where $n=h=1$)
is exactly "$P\in CD(P)$", equivalently "each of the five groups
sits at CD-distance two: $m(X)=2|X||Z(X)|$". Pstrict is
"$P\notin CD(P)$".

**Lemma U2.** For each of the five groups, $CD(X)=CD(P)\cap
[K_X,H_X]$. Hence $C,B,B_i,H_M,H,H_i,I,CB,H_M\cap H,H_MH$
and $B_i\cap I,\ B_iI,\ CB_i,\ H_M\cap H_i$ all lie in $CD(P)$, and

$$
 K_P\ \le\ I\cap B_1\cap B_2\cap B_3,\qquad
 H_P\ \ge\ H_M H H_1H_2H_3 .
$$

*Proof.* If $A\in CD(X)$ then $|A||C_P(A)|\ge|A||C_X(A)|=m(X)=m(P)$,
so equality holds, $C_P(A)=C_X(A)$ and $A\in CD(P)$; conversely an
$A\in CD(P)$ with $K_X\le A\le H_X$ has $C_P(A)\le C_P(K_X)=H_X\le X$.
$CD(P)$ is a sublattice closed under $C_P$ with
$C_P(A\cap A')=C_P(A)C_P(A')$ (Chermak–Delgado). $\square$

In Ptop the displayed bounds are vacuous ($K_P=R$, $H_P=P$), and
in Pstrict $K_P,H_P$ are intrinsic to $P$ only, not to $M$ or $N$,
so neither gives descent by itself. This is the obstruction that a
uniform argument would have to overcome: every invariant produced
by the CD lattice of $P$ is $P$-intrinsic, while F13 descent needs
rules intrinsic to the kernels and to the lines separately.

**Barrier remark (not a theorem).** The weighted score of L7 §3
is the one-parameter family $|A|^{\alpha}|C_X(A)|$, $\alpha=1+\epsilon$,
restricted to overgroups of $H_X$. Its maximizers form a lattice
for every $\alpha\ge0$ (supermodularity), so each slice gives an
intrinsic subgroup. L7 Theorem 1 uses the two tight subgroups
$A_M$ and $S_N$ of orders $4a/j$ and $a$. When $a=1$, $S_N=1$ and
only one tight subgroup is available, so the slice argument is empty;
when $h=n$ the full quotient is never beaten by a proper slice
maximizer at the relevant $\epsilon$. This explains why the score
method cannot be extended verbatim to Ptop or to $a=1$, and it is
why the split in §3 is natural.

## 3. New exhaustive split and the rigid slice $a=1$

Since $j/2\le k\le a$, the two $j=4$ rows have $a\ge2$
automatically, and the two $j=2$ partial rows split exhaustively into

* **$a=1$** (forces $j=2$, $k=1$), and
* **$a\ge2$**.

The full rows have $a\ge k\ge8$, so they are untouched by $a=1$.
At $a=1$ one has $|Q_M|=4an/j=2n$, and $|Q_M|\ge8$ (L7 §4;
$\ge16$ in Ptop, L7 §2) gives $n\ge4$, resp. $n\ge8$ in Ptop
(consistent with L7 Theorem 3 at $k=1=j/2$).

**Theorem A (structure at $a=1$).** Assume $j=2$, $a=1$ (so $k=1$).
Then

1. $T=I$, $B_D=IW$, $L=FW$;
2. $H_M=CF$, $H=BF$, and $H_M\cap H=F=C_P(CB)$; $C_P(I)=H_MH$;
3. the commutator map $\beta:B/I\times C/I\to I$,
   $\beta(bI,cI)=[b,c]$, is well defined, bimultiplicative,
   nondegenerate (both radicals trivial), with values in
   $\Omega_1(I)$, and $B/I\cong C/I\cong C_2^2$;
4. $\beta(wI,\cdot)$ is an isomorphism $C/I\to Z$ onto the central
   plane $Z=[w,M]\le R$;
5. $[B,P]\le B_D=IW$, $[B_D,P]\le I$, and every $g\in P$ acts on
   $[B,C]=Z\,\beta(b_1I,C/I)$ with differences in $Z$, where
   $b_1\in B-B_D$; in particular $|[B,C]|\le16$ and
   $[B,C]\le Z_2(P)\cap\Omega_1(I)$;
6. $H_M$ acts on $B$ through $C/I$, $H$ acts on $C$ through $B/I$,
   both via $\beta$; $b_1D=t^2D$ for an odd $t\in N$.

*Proof.* (1) $[T:I]=a=1$. $W\le B\cap D$ and $W\cap I=R$
(L7 §1), so $[IW:I]=2=[B:I]/[B:B_D]=[B_D:I]$, using
$[B:I]=4$ and $[B:B_D]=2$; hence $B_D=IW$. Next $F\le L$ since
$[F:X]=1$, $[L:F]=[L:X]=4a/j=2$, $W\le L$ and $W\cap F=W\cap H_M\cap D=R$;
hence $L=FW$.

(2) $C\le H_M$ and $CD=M$ give $H_MD=M$, so $[H_M:F]=[M:D]=4$;
$C\cap F=C\cap D=T=I$ and $[C:I]=4$, so $H_M=CF$. Since $B\le H$
(abelian) and $B\not\le D$, $j=[H:L]=2$ gives $H=BL=BFW=BF$.
If $cf=bf'$ then $c\in C\cap BF\le C\cap H=T_0=I$ ($k=1$), so
$H_M\cap H=IF=F$ ($I=T\le D\cap H_M$). Finally
$C_P(CB)=H_M\cap H$ and $C_P(I)=H_MH$ is L7 (2)'s optimal pair.

(3) $C,B$ are normal in $P$, so $[B,C]\le B\cap C=I$. As $B,C$ are
abelian and $[B,C]\le I\le B\cap C$,
$[bb',c]=[b,c]^{b'}[b',c]=[b,c][b',c]$ and
$[b,cc']=[b,c'][b,c]^{c'}=[b,c][b,c']$. Elements of $I$ are in both
radicals. The left radical is $B\cap H_M=B_0=I$ and the right one is
$C\cap H=T_0=I$ ($k=1$). $C/I=C/T\cong M/D\cong C_2^2$, so
$\beta(b,c)^2=\beta(b,c^2)=1$; then $\beta(b^2,c)=1$ for all $c$,
so $b^2\in I$ and $B/I\cong C_2^2$ (order $4$).

(4) $w\in B_D-I$. $C_M(w)=D$, $M=DC$ gives
$[w,dc]=[w,c][w,d]^c=[w,c]$, so $[w,C]=[w,M]=Z$; and
$C_C(w)=C\cap D=I$ gives $|\beta(w,C/I)|=4$.

(5) $P/D$ is abelian, so $P'\le D$ and $[B,P]\le B\cap D=B_D$,
$[C,P]\le C\cap D=I$. For $g\in P$,
$\beta(b,c)^g=\beta(b[b,g],c[c,g])=\beta(b,c)\beta([b,g],c)$,
since $[c,g]\in I$ is in the right radical. For $b=w$ the left side
is central, so $\beta([w,g],c)=1$, i.e. $[w,g]\in I$ (in fact $\le Z$);
$[B_D,P]=[IW,P]\le I$ because $[I,P]\le[C,P]\le I$. For general $b$,
$[b,g]\in B_D=I\cup wI$, so $\beta([b,g],c)\in Z$. Since
$B=\langle I,w,b_1\rangle$, $[B,C]=Z\,\beta(b_1,C)$ has order at
most $4\cdot4$.

(6) $H_M=CF$ with $F\le L\le H$ centralizing $B$; $H=BF$ with $F$
centralizing $C$. $BD/D$ has order two in the cyclic $N/D$. $\square$

**Corollary A.** At $a=1$, $CB\in CD(P)$ with $C_P(CB)=F\le D$ normal
in $P$, and $C_P(F)\ge CB$. Indeed $|CB||F|=4|C||F|=|C||H_M|=m(P)$
by $[B:I]=[H_M:F]=4$. In Ptop with $a=1$ also $|I|^2\le|D||R|$
(L7 §1, applied with $T=I$).

The pairing $\beta$ is a genuine $I$-valued pairing (not the invalid
$R$-valued count): its values lie in $Z\,\beta(b_1,C)$, and
$\beta(b_1,C)$ is **not** shown to be central. The natural next step,
which we could not complete, is to decide whether $[b_1,D]\le I$.
Note $g\mapsto[b_1,g]I$ is a homomorphism $P\to B_D/I\cong C_2$
(as $[B_D,P]\le I$) whose kernel contains $CH=CBF$, and
$[P:CH]=|P||I|/m(P)=2n$ since $|I|=2h|R|$. If $[b_1,D]\le I$,
$D$ fixes $[B,C]$, so $[B,C]\le C_I(D)=U$, and the remaining
analysis is a 4×4 elementary pairing problem in which $D/FW$ acts on
$I$ with fixed group $U$ of index $h$. We did not find a contradiction
from this.

## 4. GAP screens

`L9/o6s1_a1_central.g` (GAP 4.16.1, SmallGroups of orders 16, 32, 64)
checks the two abstract ingredients of Theorem A: for abelian normal
$C$ and an element $l$ with $[C,P]\le C_C(l)$ and $[l,P]\le C_P(C)$,
the image $[C,l]$ is central; and for abelian normal $B,C$
(orders $\le32$) the commutator map is $I$-valued, bimultiplicative
with left radical $B\cap C_P(C)$. Result:
`centrality checked 72478 bad 0; pairing checked 9284 bad 0`.
These are local identity screens, not witness searches (any witness
has order $\ge2^{15}$).

## 5. Status of the uniform direction

The two genuinely different regimes are:

* **Ptop** ($P\in CD(P)$): four cells. Every CD-lattice invariant
  of $P$ is trivial at the ends; Lemma U2 places all kernel/line
  CD-coordinates in one modular self-dual lattice, but no common
  intrinsic subgroup in $D$ was extracted.
* **Pstrict**: two cells, constrained by L7 Theorems 1, 2, 4; the
  new $a=1$ slice adds Theorem A.

No argument treating these uniformly was found.

## 6. Residual table (L7 cell → L9 status)

| L7 residual cell | L9 closure | remaining open sub-branches |
|---|---|---|
| S2-full ($j=2,n=1,I=U,k\ge8,\lvert P\rvert\ge2^{21}$) | **open** | unchanged (Lemma U1/U2 apply; $a\ge8$) |
| S4b-full ($j=4,n=1,I=R,k\ge16,V_M<T_0,\lvert P\rvert\ge2^{23}$) | **open** | unchanged |
| S2-partial.Ptop ($j=2,h=n\ge2,an\ge8$; $k\ge2$ at $n=2$) | **open** | (i) $a=1$: $k=1$, $n\ge8$, structure Theorem A, $\lvert I\rvert^2\le\lvert D\rvert\lvert R\rvert$; (ii) $a\ge2$: unchanged |
| S4b-partial.Ptop ($j=4,h=n\ge2,an\ge16$; $k\ge4$ at $n=2$) | **open** | unchanged ($a\ge2$ automatic) |
| S2-partial.Pstrict ($j=2,n\ge4,h\ge2n,(h/n)^{\log_2a}\le n$; $a=n\Rightarrow h=2n,k>1$, split) | **open** | (i) $a=1$: $k=1$, $n\ge4$, $h\ge2n$, Theorem A; (ii) $2\le a<n$; (iii) $a=n$ (L7 Thm 4) |
| S4b-partial.Pstrict (same with $j=4$; $k>2$ at $a=n$) | **open** | (i) $2\le a<n$; (ii) $a=n$ (L7 Thm 4) |

No cell is closed. All L7 constraints (and L5/L6_b tests) are retained.
