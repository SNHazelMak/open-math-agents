# MO 163306, round 7, YES track: draft 1

**Status: no witness found. I do not claim the question is solved.**

## STEP 0 (mechanical screen, for the verifier)

| file | command | recorded output |
|---|---|---|
| `cand_m2_64_197_23.g` | `evolve\evaluate.ps1 aletheia\r7_yes\cand_m2_64_197_23.g 580` | `cand_m2_64_197_23.eval`: score **10**, `d(P)>5 too many N`, size 1024 |
| `moved.g` (split moved family) | `run_moved_{a,b,c,d,e}.g` | `moved_*.out`: 0 `INVMATCH`, 0 `WITNESS` |
| `moved2.g` (non-split moved family) | `run_m2_{a,b,c,d}.g` | `m2_*.out`: 0 `INVMATCH`, 0 `WITNESS`, 0 `BADSIZE`, 0 `NOTCENTRAL` |

The best evaluator score this round is 10, and it is outside the evaluator's scope: the evaluator stops when
$d(P)>5$. The best invariant agreement $M_1$ vs $N$ in the new families is 6 of 9 invariants (§4).

Notation is as in `CONTEXT.md`: Case 2, $D=M\cap N$, $P/D\cong C_4\times C_2^2$, $N/D\cong C_4$, $M/D\cong C_2^2$.
A *cycling automorphism* is $\tau\in\operatorname{Aut}P$ with $\tau(N)=N$ that induces an element of order 3 on
$P/N\cong C_2^2$. For $X\subseteq P$, $c_k(X)=\#\{x\in X: x^{2^k}=1\}$.

## 1. The idea: a cycling symmetry that *moves* the kernel

Round 6 (Theorem 8, Corollary 9) showed the following. If a cycling $\tau$ fixes $M$, then $N$ is a witness four
times smaller. So a minimal witness has no such $\tau$. The round-6 census of the split family
$D\rtimes(C_4\times A_4)$ tested **only** the $\tau$-fixed kernel $M_0=D\rtimes V$ (`r6_yes/split.g`, the line
`Mp := ClosureGroup(Dp, Image(Embedding(S, 1), VH))`). The same groups contain three further Case-2 kernels that
$\tau$ permutes. A witness could use one of them without contradicting minimality. This round tests them.

### Lemma 1 (a cycling automorphism makes the $G_i$ isomorphic)
If $\tau$ is cycling, then $G_1\cong G_2\cong G_3$. So $(P,M,N)$ is a witness iff $M\cong N$.

*Proof.* $\tau(N)=N$, so $\tau$ permutes the three maximal subgroups containing $N$ in the same way as it permutes the
three lines of $P/N$. An element of order 3 of $GL_2(2)$ permutes the three lines cyclically. $\square$

### Lemma 2 (the four Case-2 kernels over $D$)
Let $D\trianglelefteq P$ with $P/D\cong C_4\times C_2^2$ and $N/D$ cyclic of order 4. The normal subgroups $M\ge D$
with $P/M\cong C_4$ and $M\cap N=D$ are exactly the preimages of the four complements of $\langle\bar a^2\rangle$ in
$\Omega_1(P/D)\cong C_2^3$, where $N/D=\langle\bar a\rangle$. If a cycling $\tau$ fixes $D$, it fixes exactly one of
them, $M_0$, and permutes the other three, $M_1,M_2,M_3$, cyclically.

*Proof.* Let $M/D$ be such a kernel. It has order 4 and meets $\langle\bar a\rangle$ trivially. If $y\in M/D$ had order
4, then $y^2\in 2(P/D)=\langle\bar a^2\rangle$ would be a non-trivial element of $M/D\cap N/D$. So
$M/D\le\Omega_1(P/D)=\langle\bar a^2\rangle\times C_2^2$ and $\bar a^2\notin M/D$: $M/D$ is a complement of
$\langle\bar a^2\rangle$ in $\Omega_1$. Conversely, for such a complement $E$, $\bar a$ has order 4 modulo $E$ and
$|P/D:E|=4$, so $(P/D)/E\cong C_4$, and $E\cap\langle\bar a\rangle=1$. Every subgroup of an abelian group is normal.
There are $|\operatorname{Hom}(C_2^2,C_2)|=4$ complements.

Now let $\tau(D)=D$. Then $\tau$ fixes $N/D$, hence $\bar a^2$. The map $\Omega_1(P/D)\to P/N$ is onto with kernel
$\langle\bar a^2\rangle$ and is $\tau$-equivariant, so $\tau$ acts on $\Omega_1/\langle\bar a^2\rangle$ with order 3.
The complements of $\langle\bar a^2\rangle$ are the graphs of the maps $f\in\operatorname{Hom}(C_2^2,C_2)\cong
\mathbb F_2^2$, and $\tau$ acts on them by an affine map $f\mapsto Lf+t$ with $L$ of order 3. Since $L-1$ is
invertible ($L$ has no eigenvalue 1), there is exactly one fixed point, and the other three points form one orbit,
because $\tau$ has order 3 on this set of 4 points. $\square$

### Lemma 3 (where the witness kernel must be)
Let $(P,M,N)$ be a witness with a cycling $\tau$ fixing $D$. If $P$ has minimal order, then $M\in\{M_1,M_2,M_3\}$.
If $|P|<4096$, then $M\ne M_0$ in any case.

*Proof.* If $M=M_0$, then $\tau$ fixes $M$, and round 6 Corollary 9 (1)–(2) applies. $\square$

### Lemma 4 (coset form of $c_k(M_1)=c_k(N)$)
In Lemma 2, choose $\bar b,\bar c$ with $M_0/D=\langle\bar b,\bar c\rangle$ and
$M_1/D=\langle\bar b\bar a^2,\bar c\rangle$. Then for every $k$,
$$c_k(M_1)=c_k(N)\iff c_k(Db)+2c_k(Dba^2)=c_k(Da^2)+2c_k(Da).$$
In particular ($k=1$): the number of involutions or trivial elements satisfies
$c_1(Db)+2c_1(Dba^2)=c_1(Da^2)$.

*Proof.* $\tau$ fixes $M_0/D$ and acts on it with order 3 (it is $\tau$-isomorphic to $P/N$), so it permutes
$D b, Dc, Dbc$ cyclically. Since it fixes $\bar a^2$ (Lemma 2), it permutes $Dba^2, Dca^2, Dbca^2$ cyclically.
$\tau$ preserves $c_k$, so $c_k(Db)=c_k(Dc)=c_k(Dbc)$ and $c_k(Dba^2)=c_k(Dca^2)=c_k(Dbca^2)$. The cosets of $D$
in $M_1$ are $D,Dba^2,Dc,Dbca^2$, so $c_k(M_1)=c_k(D)+c_k(Db)+2c_k(Dba^2)$. The cosets in $N$ are $D,Da,Da^2,Da^3$,
and inversion maps $Da$ onto $Da^3$ and preserves $x^{2^k}=1$, so $c_k(N)=c_k(D)+c_k(Da^2)+2c_k(Da)$. Finally every
element of $Da$ has order $\ge4$ modulo $D$, so $c_1(Da)=0$. $\square$

In the split family below, $c_1(Dx)=\#\{d\in D:\xi_x(d)=d^{-1}\}=:I(\xi_x)$ for an involution $x$ acting by
$\xi_x$. So Lemma 4 with $k=1$ reads $I(\rho(b))+2I(\rho(b)\rho(z)^2)=I(\rho(z)^2)$, a necessary condition on the
action alone.

## 2. Family F1: split, moved kernel

$S=D\rtimes_\rho(\langle z\rangle\times A_4)$ with $|z|=4$ and $V=\langle b,c\rangle\trianglelefteq A_4$. Put
$P=D\rtimes(\langle z\rangle\times V)$, $N=D\rtimes\langle z\rangle$, $M_0=D\rtimes V$, $M_1=D\rtimes\langle bz^2,c\rangle$.
The element $t\in A_4$ of order 3 acts on $P$ by conjugation in $S$. It fixes $D$ and $N$ and is cycling, so by
Lemma 1 **$(P,M_1,N)$ is a witness iff $M_1\cong N$.**

### Lemma 5 (necessary restrictions on $\rho$)
In F1, a witness at $|P|<4096$ (in general, a witness not lifted from a smaller one) needs $\rho|_{A_4}$ faithful and
$|\rho(z)|=4$. Moreover $D$ must be nonabelian.

*Proof.* If $\rho(z)^2=1$, then $bz^2$ and $b$ act identically on $D$, and both $\langle bz^2,c\rangle$ and
$\langle b,c\rangle$ are complements $\cong C_2^2$ to $D$. So the map that is the identity on $D$ and sends
$bz^2\mapsto b$, $c\mapsto c$ is an isomorphism $M_1\to M_0$. A witness $M_1\cong N$ would then give $M_0\cong N$,
which Lemma 3 excludes (at $|P|<4096$; in general it is lifted from $N$ by round 6 Theorem 8).
The normal subgroups of $A_4$ are $1,V,A_4$. If $V\le\ker\rho$, then $V$ centralises $D$ and $z$, so
$P=N\times V$ and $P'=N'$. Also $M_1=(D\rtimes\langle bz^2\rangle)\times\langle c\rangle$ with $bz^2$ acting as $z^2$,
so $M_1'=D'[D,z^2]\le N'$. Then $|M_1'|=|N'|$ forces $M_1'=N'=P'$, which contradicts round 1 Theorem B
($|M'|<|P'|$). Finally $t$ is a cycling automorphism stabilising $D$, so $D$ abelian is excluded by round 5 (YES
track). $\square$

### Computation (`moved.g`, $|D|=64$, $|P|=1024$)
For every nonabelian $D=\mathrm{SG}(64,i)$ with $3\mid|\operatorname{Aut}D|\le10^7$: every class of injective
$\rho:A_4\to\operatorname{Aut}D$ (`AllHomomorphismClasses`), and every $\rho(z)$ of order 4 in
$C_{\operatorname{Aut}D}(\rho(A_4))$ up to conjugacy there. Ids 1–262 are complete (`moved_a–d.out`, and 262 in
`moved_e.out`: 42 actions, all separated, at most 4/9 matching, none with $|N'|\ge16$). Ids 263–266 had not
finished when this draft was written (**gap**).

* Up to id 262 there are **294 actions** in total (252 in ids $\le261$ and 42 for id 262). Order-4 elements
  centralising an $A_4$ are rare: most bases with an injective $A_4$ admit none.
* **No action has $M_1$ and $N$ with equal invariants.** Separation stage (first differing invariant): $|M_1'|\ne|N'|$
  in 57 of the first 77 actions printed, then $M^{ab}$, $(M')^{ab}$ and $Z$. At most 4 of the 9 invariants agree.
* In **every** action, $|N'|\le8$, so F1 at $|D|=64$ lies entirely in the excluded region $|N'|<16$ (round 6).

## 3. Family F2: non-split in the $C_4$ direction, moved kernel

Data: $D$, an injective $\rho:A_4\to\operatorname{Aut}D$, $\alpha\in C_{\operatorname{Aut}D}(\rho(A_4))$ with
$|\alpha|\mid 8$ and $\alpha^4$ inner, and $d\in D$ with $\alpha^4=\operatorname{inn}(d)$ that is fixed by $\alpha$
and by $\rho(A_4)$.

### Lemma 6 (the construction)
Let $o=|d|$, $H=\langle\hat z\rangle\times A_4$ with $|\hat z|=4o$, and $S=D\rtimes H$ with $\hat z\mapsto\alpha$. Let
$w=\hat z^4d^{-1}$ (or $\hat z^4d$, depending on the sign convention for $\operatorname{inn}$; the script takes the one
that is central). Then $w$ is central in $\langle D,\hat z,A_4\rangle$, $\langle w\rangle\cap D=1$, and
$P=\langle D,\hat z,V\rangle/\langle w\rangle$ has order $16|D|$, $\hat z^4\equiv d^{\pm1}\in D$,
$P/D\cong C_4\times C_2^2$, and $t$ induces a cycling automorphism of $P$ fixing $D$ and $N=\langle D,\hat z\rangle$.

*Proof.* $\hat z^4$ acts on $D$ as $\operatorname{inn}(d)$, so $w$ centralises $D$. It commutes with $\hat z$ because
$\alpha(d)=d$, and with $A_4$ because $\hat z$ is central in $H$ and $\rho(A_4)$ fixes $d$. If $w^j\in D$, then
$\hat z^{4j}\in D\cap H=1$, so $o\mid j$ and $w^j=d^{\mp j}=1$. Hence $\langle w\rangle\cap D=1$ and
$|\langle w\rangle|=o$. Then $|\langle D,\hat z,V\rangle|=|D|\cdot4o\cdot4$, and dividing by $o$ gives $16|D|$. In the
quotient, $\hat z$ has order 4 modulo $D$, so $P/D\cong C_4\times V$. The element $t$ normalises
$\langle D,\hat z,V\rangle$ and fixes $w$, so it induces an automorphism of $P$. It fixes $D$ and $\hat z$, and
permutes $V^\#$ cyclically. $\square$

Case $d=1$, $|\alpha|\le2$ is skipped: it is F1 with $\rho(z)^2=1$, covered by Lemma 5. The kernel tested is
$M_1=\langle D,b\hat z^2,c\rangle$; there $(b\hat z^2)^2=\hat z^4\in D$, so $M_1$ is in general non-split over $D$, and
**Lemma 5's isomorphism $M_1\cong M_0$ is no longer available**, even when $|\alpha|=2$.

### Computation (`moved2.g`, $|D|=64$, $|P|=1024$)
All $d$ in the admissible coset $d_0Z(D)$ are enumerated without reduction. So the runs are slow and **incomplete**:

| file | ids completed | actions built |
|---|---|---|
| `m2_a.out` | all 15 admissible bases in 1–150 (complete) | 2,816 |
| `m2_b.out` | 185, 193, 194 (complete for 151–195) | 1,176 |
| `m2_c.out` | 197, 198, 200, 201, 202, 209, 211 (complete for 196–215) | 1,992 |
| `m2_d.out` | 224–259 (18 bases); **timed out inside 261**, so 261–266 are missing | 1,908 |

There are 7,892 builds on completed bases, plus 76 on the partial base 261. None hit `BADSIZE` or `NOTCENTRAL`,
which confirms Lemma 6. **There is no invariant match.** Separation stages over all 7,968 printed lines:
$|M_1'|\ne|N'|$ (3,535), $M_1^{ab}\ne N^{ab}$ (4,393), $(M')^{ab}$ (20), $Z$ (8), exponent (12). The best agreement
is 6 of 9 ($D=\mathrm{SG}(64,197)$, actions 23, 24, 30, 31, $|\alpha|=2$, $|d|=2$), and only the exponent
separates them: $\exp M_1=4$ while $\exp N=8$, because $\hat z$ has order 8 in $N$ and $(b\hat z^2)^2=d$. These
four also have $|N'|=8$ (excluded region). Of the 40 builds with $|N'|\ge16$, **none** satisfies all five checked
necessary conditions ($|N'|\ge16$, $|N'|<|P'|$, $C_P(N)=Z(N)$, $\Omega_1Z(P)\le D$, $M_1'\cap N'\ne1$). None of them
matches more than 5 invariants.

**Evaluator.** `cand_m2_64_197_23.g` rebuilds action 23 and scores 10 (`d(P)>5 too many N`). It is outside the
evaluator's scope (the evaluator enumerates $N$ only for $d(P)\le5$). Its invariant mismatches against $N$ are
$\exp$ and $|N'|<16$, as above.

## 4. Summary of obstructions per family

| family | status | first obstruction observed |
|---|---|---|
| F1 split moved, $\lvert D\rvert=64$ | complete for ids $\le262$; 263–266 pending | $\lvert M_1'\rvert\ne\lvert N'\rvert$; always $\lvert N'\rvert\le8$ (excluded region) |
| F1 with $\rho(z)^2=1$ or $V\le\ker\rho$, any $D$ | **proved impossible** (Lemma 5, at $\lvert P\rvert<4096$) | $M_1\cong M_0$, or Theorem B |
| F2 non-split moved, $\lvert D\rvert=64$ | complete for ids $\le259$ (43 bases, 7,892 actions); 261–266 missing | $\lvert M_1'\rvert\ne\lvert N'\rvert$ or $M_1^{ab}\ne N^{ab}$; best 6/9 (exponent) |
| cycling $\tau$ fixing $D$, any $P$ | witness kernel must be moved (Lemma 3) | Lemma 4 gives the exact coset counting condition |

## 5. What is proved, what is missing

**Proved:** Lemmas 1–6. Lemma 3 uses round 6 Corollary 9 and the exhaustive order-512 search. New to this round:
the moved-kernel reduction (Lemmas 2–3), the coset criterion (Lemma 4), the F1 restrictions (Lemma 5), and the F2
construction (Lemma 6).

**Computational, finite:** no witness in F1 with $|D|=64$ (ids 263–266 pending), and none in F2 for ids $\le259$.

**Missing.** (a) F2 for the remaining bases 261–266 (and F1 for 263–266) and a reduction of the $d$-enumeration up to
equivalence. (b) $|D|=128$ ($|P|=2048$), the first size where the moved families can reach $|N'|\ge16$ with
$|N'|<|P'|$. (c) A conceptual reason for the persistent $|M_1'|\ne|N'|$ in F1. A proof would need to compare
$D'[D,z]$ with $D'[D,bz^2][D,c]$ for commuting actions of $z$ and $A_4$. (d) A witness with no cycling symmetry at
all. The question remains open.

