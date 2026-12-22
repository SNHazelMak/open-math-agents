# MO 163306, round 5, YES track (construction): draft 1

**Status: no witness found.** This draft gives (i) a new, fully proved obstruction for symmetric configurations in
which the cycling automorphism also fixes the $C_4$-kernel and $D=M\cap N$ is abelian (Lemmas 1–2, Corollary 3),
which in particular kills the projection kernel of the split $C_4\times A_4$ family whenever the base is abelian; and
(ii) a new, *partial* census of three symmetric families not covered by rounds 1–4 ($|P|\in\{1024,2048\}$), with the
first separating invariant recorded for every compared pair. No pair agreed even on $(|M'|,M^{ab},M'^{ab})$.

Notation as in `CONTEXT.md`: $(P,M,N)$ with $P/M\cong C_4$, $P/N\cong C_2^2$, $D=M\cap N$, Case 2 (Theorem 4), so
$P/D\cong C_4\times C_2^2$ with $N/D=\langle \bar a\rangle\cong C_4$, $M/D\cong C_2^2$. For $X\le P$ put
$c_k(X)=\#\{x\in X:x^{2^k}=1\}$. For a $D$-coset $Dq$ put $i_k(q)=\#\{x\in Dq:x^{2^k}=1\}$. A *cycling automorphism*
is $\tau\in\operatorname{Aut}P$ of 3-power order with $\tau(N)=N$ acting with order 3 on $P/N$ (r4_yes, Lemma 1 and
Remark 2a); it forces $G_1\cong G_2\cong G_3$.

---

## 1. An obstruction when $\tau$ fixes $M$ and $D$ is abelian

### Lemma 1 (coset power counts over an abelian normal subgroup)
Let $X$ be a finite group, $D\trianglelefteq X$ abelian, $s\in X$ and $n\ge1$ with $s^n\in D$. Then
$\#\{x\in Ds: x^n=1\}$ is either $0$ or $|\ker T|$ for the endomorphism $T:D\to D$, $T(d)=\prod_{i=0}^{n-1}s^{i}ds^{-i}$.
In particular, for a 2-group it is $0$ or a power of 2.

*Proof.* For $d\in D$, $(ds)^n=d\,(sds^{-1})\,(s^2ds^{-2})\cdots(s^{n-1}ds^{-(n-1)})\,s^n=T(d)\,s^n$, by moving each
$s$ to the right. Each map $d\mapsto s^ids^{-i}$ is an automorphism of the abelian group $D$, so $T$ is a
homomorphism. Hence $(ds)^n=1\iff T(d)=s^{-n}$, whose solution set is empty or a coset of $\ker T$. $\square$

*Check.* `v_lemma2.g` / `v_lemma2.out`: all groups of order 64, every abelian normal $D$ with quotient
$C_4\times C_2^2$, every coset, $k=1,2,3$: 21,696 counts, all $0$ or a power of 2. (For nonabelian $D$ the statement
fails: in $D_8\rtimes\langle s\rangle$ with $s$ acting as an inner reflection, the coset $D_8s$ contains 6 involutions.)

### Lemma 2 (synchronisation)
Let $(P,M,N)$ be a witness (Case 2) with a cycling automorphism $\tau$ such that $\tau(M)=M$, and suppose $D$ is
abelian. Let $v$ be any element of $M\setminus D$ and $a\in N$ with $N/D=\langle aD\rangle$. Then:

1. $i_1(v)=i_1(a^2)=0$; that is, every involution of $M$ and every involution of $N$ lies in $D$;
2. for every $k\ge2$: either $i_k(v)=i_k(a)=i_k(a^2)=0$, or $i_k(v)=2^g$ and
   $(i_k(a),i_k(a^2))\in\{(2^g,2^g),\ (2^{g-1},2^{g+1})\}$.

*Proof.* $\tau(M)=M$ and $\tau(N)=N$ give $\tau(D)=D$. The map $M/D\to P/N$ is a $\tau$-equivariant isomorphism
(Case 2: $MN=P$, $M\cap N=D$), so $\tau$ acts on $M/D\cong C_2^2$ with order 3 and permutes its three non-trivial
cosets $Dv_1,Dv_2,Dv_3$ transitively. Since $\tau$ is an automorphism fixing $D$, $i_k(v_1)=i_k(v_2)=i_k(v_3)=:x_k$.
In $N$, the cosets are $Da^j$, $j=0,\dots,3$. Inversion maps $Da$ onto $Da^{-1}=Da^3$, so $i_k(a)=i_k(a^3)=:z_k$;
put $y_k=i_k(a^2)$. Elements of $Da$ map to generators of $N/D\cong C_4$, so they have order $\ge4$ and $z_1=0$. Hence
$$c_k(M)=c_k(D)+3x_k,\qquad c_k(N)=c_k(D)+y_k+2z_k .$$
$M\cong N$ gives $c_k(M)=c_k(N)$, i.e. $3x_k=y_k+2z_k$. By Lemma 1 (each coset $Dq$ with $q^{2^k}\in D$; for
$k\ge1$ all of $v,a^2$ qualify, and $a$ qualifies for $k\ge2$) each of $x_k,y_k,z_k$ is $0$ or a power of 2.

* $k=1$: $3x_1=y_1$ with $y_1\in\{0\}\cup2^{\mathbb N}$ forces $x_1=y_1=0$, since $3\cdot2^g$ is not a power of 2.
* $k\ge2$: if $x_k=0$ then $y_k=z_k=0$. If $x_k=2^g$ then $y_k+2z_k=3\cdot2^g$ is not a power of 2, so both summands are
  non-zero powers of 2 with $\{y_k,2z_k\}=\{2^g,2^{g+1}\}$. $\square$

### Corollary 3 (split complements are impossible)
Under the hypotheses of Lemma 2, $M$ contains no involution outside $D$. In particular:

1. $M$ does not split over $D$ (no complement $V\cong C_2^2$), and $N\setminus D$ contains no involution;
2. **(split $C_4\times A_4$ family, abelian base).** Let $S=U\rtimes(\langle z\rangle\times(V\rtimes\langle c\rangle))$
   with $U$ an abelian 2-group, $|z|=4$, $V\cong C_2^2$, $c$ of order 3 centralising $z$ and acting non-trivially on $V$
   (the setting of r4_yes Lemma 7), $P=U\rtimes(\langle z\rangle\times V)$, $N=U\langle z\rangle$ and $M_0=U\rtimes V$
   the projection kernel. Then $(P,M_0,N)$ is never a witness.

*Proof.* (1) is Lemma 2(1) restated. (2) Here $D=M_0\cap N=U$ is abelian, $\tau=\iota_c|_P$ has order 3, fixes $N$ and
$M_0$, and cycles the $G_i$ (r4_yes Lemma 7). Any $v\in V^\#$ is an involution in $M_0\setminus D$, contradicting (1).
$\square$

This complements r4_yes Lemma 7 (which needed $z^2$ to act non-trivially on $U$, $9\mid|\operatorname{Aut}N|$, etc.)
with an unconditional exclusion for abelian $U$, and explains the "involutions in $M\setminus D$ versus
$N\setminus D$" separator (factor 3 against a power of 2) for every $\tau$-fixed kernel over an abelian $D$.
It says nothing about moved kernels ($\tau(M)\ne M$), where $\tau$ does not preserve $D$ and the coset counts of the
three cosets $Dv_i$ need not agree.

**Remark 4 (why moved kernels escape).** If $\tau(M)\ne M$, then $\tau$ maps $D$ to $D_1=\tau(M)\cap N$, which need
not equal $D$, and $\tau$ does not map $M$-cosets of $D$ to $M$-cosets of $D$ (r4_yes Lemma 8). So the proof of
Lemma 2 does not apply: the three counts $i_k(v_1),i_k(v_2),i_k(v_3)$ are no longer forced equal, and
$i_1(a^2)=\sum_j i_1(v_j)$ is solvable in powers of 2, e.g. $(2^g,2^g,2^{g+1})$. So with abelian $D$, a YES construction either uses a moved kernel or meets the constraints of Lemma 2 (in particular
$M$ non-split over $D$, no involutions outside $D$); this is consistent with the census below, where most compared
pairs are moved.

---

## 2. Census of three new symmetric families (partial)

Harness `census.g` (functions prefixed `R5`). For $S=U\rtimes_\rho H$, $\rho$ over
`AllHomomorphismClasses(H, Aut U)`, $P=\mathrm{Syl}_2(S)$, $\tau=\iota_c$: every $\tau$-invariant $N=X\cap X^c$
($X$ maximal, $X^c\ne X$) is taken; $N$ is discarded if abelian, $|N'|<4$ (Theorem 11) or $|N'|\ge|P'|$
(Theorem B); then every $C_4$-kernel $M$ with $MN=P$ (Theorem 4) is compared with $N$ by the invariants, in this
order:
1 $|X'|$, 2 $X^{ab}$, 3 $X'^{ab}$ (or a nonabelian tag), 4 $\exp X$, 5 $Z(X)^{ab}$, 6 class, 7 $c_1$, 8 $c_2$,
9 (order, class size) multiset; full agreement triggers `IdGroup` ($|M|\le256$) or `IsomorphismGroups`.
Runs `c1.g`, `c2.g`, `c3.g`, each stopped by `timeout 570`; logs `c1.out`, `c2.out`, `c3.out`.

| run | $H$ | $\lvert U\rvert$ | $\lvert P\rvert$ | $U$ rows done (ids) | $P$ | $N$ (discarded) | pairs (moved) | first separator 1 / 2 / 3 / $\ge4$ |
|---|---|---|---|---|---|---|---|---|
| c1 | SG(96,70) | 64 | 2048 | 2, 19, 55 (capped) | 148 | 564 (172) | 3120 (2904) | 3074 / 28 / 18 / 0 |
| c2 | SG(48,31) $=C_4\times A_4$ | 64 | 1024 | 2, 19, 55, 56, 57 (last 3 capped) | 385 | 1197 (964) | 6784 (6360) | 6496 / 288 / 0 / 0 |
| c3 | SG(24,3) $=\mathrm{SL}_2(3)$ | 128 | 1024 | 5, 36, 40, 41, 164, 169 | 203 | 991 (260) | 2200 (2106) | 1474 / 726 / 0 / 0 |

(Only $U$ with $3\mid|\operatorname{Aut}U|$ are processed; the rows listed are all such $U$ reached before the timeout.
c1 is the first sample of the 96_70 family at order 2048; previously only $|U|=32$, order 1024, was sampled.)

**Totals:** 12,104 pairs, 11,044 separated by $|M'|$ vs $|N'|$, 1,042 by $M^{ab}$, 18 by $M'^{ab}$ (all in c1,
$U=\mathrm{SG}(64,19)$, 15 of them moved), **0 reaching the exponent stage, 0 key matches, 0 hits.**
So at order 2048 the 96_70 family is *further* from a witness than at order 1024 (where r4 found 11 pairs agreeing
through $M'^{ab}$-type data and separated only by exponent). No new candidate file was produced, because no pair
got past stage 3; the best symmetric candidate remains r4_yes/`cand_near_96_70.g` (score 74.29).

---

## 3. What is proved, what is missing

**Proved:** Lemma 1 (with a 21,696-case check), Lemma 2, Corollary 3: a cycling automorphism that fixes $M$ over
abelian $D$ forces all involutions of $M$ and $N$ into $D$ and synchronises the higher coset counts; the split
$C_4\times A_4$ projection kernel over an abelian base is never a witness.

**Computational (partial sample, not a census):** 12,104 pairs in three new symmetric families of orders 1024/2048,
none agreeing on $(|M'|,M^{ab},M'^{ab})$.

**Missing:** a construction with both a cycling $\tau$ and $M\cong N$. Lemma 2 shows that for abelian $D$ a
$\tau$-fixed kernel must avoid all involutions outside $D$; moved kernels and nonabelian $D$ (where Lemma 1 fails) are
unconstrained by it. The census rows are capped or
unreached for most $U$; finishing them (and $H$ of order 192 with $|U|=32$) is the obvious next step. No claim is made
that the question is solved.
