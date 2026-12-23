# L4 — proper supports, $3\le k\le254$ (prover claudeopus55, round 2)

**Verdict: L4 is NOT proved here, and no counterexample was found.** There is therefore no
`counterexample_claudeopus55_r2.npy`. This round adds new, fully proved necessary conditions at $k=3$, two of which
are obtained from **odd integer dependencies among forced rectangles**, the mechanism suggested by the plan. They do
not exclude $k=3$. Nothing new is claimed for $4\le k\le254$, beyond one parity lemma valid for every $k\not\equiv0\pmod 4$.

| § | Result | Status |
|---|---|---|
| 2.1 | For $k\not\equiv0\pmod4$, every Fourier–ANOVA component $F^A$, $|A|\ge5$, of a four-balanced set is nowhere zero; $\|F^A\|^2\ge1/k^2$ | **proved** |
| 2.2 | $k=3$: exact identities for $\|F^A\|^2$, $|A|=5,6,7,8$, in terms of the distance-three pair counts $P_3(D)$ | **proved**; algebra re-checked by script (**computer-assisted exact**, not a premise) |
| 2.3 | $k=3$: $\sum_{D\ni i}P_3(D)\ge896$ for each site $i$, $\sum_{D\supset J}P_3(D)\le640$ for each pair $J$, and $2390\le P_3\le5972$ | **proved** (improves the round-1 window $[1536,6290]$) |
| 2.4 | $k=3$: the distance distribution from any word is $(1,0,0,N_3,140-5N_3,56+10N_3,308-10N_3,184+5N_3,79-N_3)$, so $N_3\le28$; zero-pair census $M_6(Z)=11-M_3(Z)$ | **proved** |
| 3.1 | $k=3$ root-block lemma: at every word and cut, exactly one of the two perfect matchings between the partners on the two sides is spliced into $C$ | **proved** |
| 3.2 | $k=3$ splice lemma (k=3 analogue of the $k=2$ "distinct diagonals"): two different splice decompositions of one word give an **odd three-term dependency** unless a size condition fails | **proved** (uses the character) |
| 3.3 | Consequences: a weight-6 word has at most one decomposition; weight 7: decompositions meet in 0 or 2 sites; weight 8: in 1 or 3 sites, at most 5 decompositions | **proved**; the bound 5 is **computer-assisted exact** (enumeration of 35 cuts) |
| 4.1 | $k=3$ triangle lemma: triple contexts are independent in each transport graph and are pairwise totally different; a triangle with triple intersection 3 and an overlap of size 8 has its triple contexts on one side of that overlap | **proved** (uses the character) |
| 5 | Residual obligations for L4 | open |

Scripts: `k3_checks_claudeopus55_r2.py`, output `k3_checks_claudeopus55_r2_output.txt` (this directory). No
numerical result is used anywhere, and no SAT/LP was run in this round.

## 0. Setting, sources and what is assumed

The target is `def H1` of the [published Lean reduction](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean),
as matched to the step `OpenQuantumProblem35.ame_8_4_open.R2.H1` of the
[problem API](https://lefttosolve.com/api/problems/OpenQuantumProblem35.ame_8_4_open) in
[`a212cd40` draft §1](../../../aletheia/a212cd40-b55d-46fd-b0db-b5fc386a23cc/draft_1.md). There is one subgroup $L$
and one character $g:L\to\mathbb Z/2$ for all cuts and row pairs. I write $Q=\{0,1,2,3\}$, $n=8$ and $[8]$ for the sites.

Assumed, as permitted: **L1** and **L2** of [`plan.md`](../plan.md). At $k=3$, L1 gives that every cut graph of $C$ is a
disjoint union of blocks $K_{4,4}$ minus a perfect matching, that the minimum distance is at least 3, and the
transport structure at $d=3$ ("additional $k=3$ filter"). I also use statements of the round-1 notes that their
reviews checked:

* [`proof_gpt63astra_r1.md`](proof_gpt63astra_r1.md) §1: the minimum distance is exactly 3, and §3: every word has at least four distance-3 neighbours;
* [`proof_claudeopus55_r1.md`](proof_claudeopus55_r1.md): Proposition 1, the equivalence with flat AME(8,4) states with $2$-power-root phases, and Theorem 3, block rigidity.

Throughout §§2–4, $C$ is a hypothetical H1 support of multiplicity $k=3$ ($|C|=768$), unless stated otherwise.

**The forced-rectangle principle at $k=3$ (proved).** If two distinct rows $\rho\neq\rho'$ of a cut share a column
$\kappa$, they lie in one $K_{4,4}$-minus-matching block. There they share exactly two columns $\kappa,\kappa'$. The H1 column
permutation $\sigma$ for $(\rho,\rho')$ preserves $\{\kappa,\kappa'\}$, by the biconditional. A fixed point would give the zero rectangle with
$g(0)=1$, which is impossible. Hence $\sigma$ swaps them, and
$$R=e_{(\rho,\kappa)}-e_{(\rho',\kappa)}-e_{(\rho,\kappa')}+e_{(\rho',\kappa')}\in L,\qquad g(R)=1 .$$
I call $R$ the forced rectangle of $(\rho,\rho')$; its negative has the same $g$-value. Consequently, an integer
relation $\sum_t c_tR_t=0$ among forced rectangles with $\sum_tc_t$ odd is impossible: applying $g$ gives $0=1$.
This is the only way the character is used below.

**Notation relative to a root.** For a word $x$ put $\operatorname{supp}_x(y)=\{i:y_i\ne x_i\}$ and
$\operatorname{wt}_x(y)=|\operatorname{supp}_x(y)|=d(x,y)$. If $\operatorname{supp}_x(a)\cap\operatorname{supp}_x(c)=\varnothing$,
the **splice** $a\sqcup_xc$ is the word equal to $a$ on $\operatorname{supp}_x(a)$, to $c$ on $\operatorname{supp}_x(c)$, and to $x$
elsewhere. No group structure on $Q$ and no relabelling is used.

## 1. Changes in response to the round-1 reviews

* [`review_claudeopus55_r1.md`](review_claudeopus55_r1.md) item 4: the round-1 sentence saying a proof "must also use
  the transport/triple-fibre structure and the character" was too strong. It is withdrawn. The rooted SAT model shows only that
  its own local constraints are consistent.
* The same review notes that two round-1 docstrings say "16" completions instead of 256 (the code was correct).
  I left the round-1 files unchanged as a record. The round-2 script has no such statement.
* [`review_gpt63astra_r1.md`](review_gpt63astra_r1.md): no errors were found. The interval $[1536,6290]$ for the
  number of distance-3 pairs is sharpened in §2.3, by a different method.
* Both reviews ask for an odd dependency or an exclusion of $k=3$. The lemmas of §§3–4 are odd-dependency
  arguments, but they apply only to configurations they constrain. They do not exclude $k=3$; see §5.

## 2. Fourier identities

### 2.1 Notation and a parity lemma for $k\not\equiv0\pmod4$ (proved)

Let $C\subseteq Q^8$ be four-balanced of multiplicity $k$ (every four-site assignment has $k$ completions), with
$|C|=256k$. Use the uniform probability measure on $Q^8$, and put $F=4^8\mathbf 1_C/|C|$. For $B\subseteq[8]$, let
$n_B(u)=\#\{y\in C:y_B=u\}$ and $F_B=\mathbb E[F\mid x_B]=4^{|B|}n_B(x_B)/|C|$. Define the components
$$F^A=\sum_{B\subseteq A}(-1)^{|A\setminus B|}F_B .$$
This is the Efron–Stein (Hoeffding/ANOVA) decomposition for a product probability space: $F_B=\sum_{A\subseteq B}F^A$,
the $F^A$ are pairwise orthogonal, and $\mathbb E[F^A\mid x_{B}]=0$ unless $A\subseteq B$. See B. Efron and
C. Stein, *Ann. Statist.* **9** (1981) 586–596, or R. O'Donnell, *Analysis of Boolean Functions* (CUP 2014),
§8.3, Theorem 8.35. Consequently
$$\mathbb E[F_B^2]=\sum_{A\subseteq B}\|F^A\|^2,\qquad \|F^A\|^2=\sum_{B\subseteq A}(-1)^{|A\setminus B|}\mathbb E[F_B^2],
\qquad \mathbb E[F_B^2]=\frac{4^{|B|}}{|C|^2}\,\#\{(x,y)\in C^2:x_B=y_B\}. \tag{2.1}$$
The last formula is $4^{-|B|}\sum_u(4^{|B|}n_B(u)/|C|)^2$. Section E of the script re-checks these three facts in exact
rationals on a random subset of $Q^4$.

For $|B|\le4$ balance gives $n_B\equiv k4^{4-|B|}$, so $F_B\equiv1$. Hence $F^\varnothing=1$ and $F^A=0$ for $1\le|A|\le4$.

**Lemma 2.1.** If $k\not\equiv0\pmod 4$ and $|A|\ge5$, then $kF^A(x)$ is an odd integer for every $x\in Q^8$ when $k$ is odd, and is
$\equiv2\pmod4$ when $k\equiv2\pmod4$. In particular $F^A$ vanishes nowhere and $\|F^A\|^2\ge1/k^2$.

*Proof.* $kF_B=4^{|B|-4}n_B$. This equals $k$ if $|B|\le4$, and is a multiple of $4$ if $|B|\ge5$. Thus
$$kF^A\equiv k\sum_{r=0}^{4}(-1)^{|A|-r}\binom{|A|}r=(-1)^{|A|}k\binom{|A|-1}{4}\pmod 4,$$
by the identity $\sum_{r=0}^m(-1)^r\binom Nr=(-1)^m\binom{N-1}m$. The coefficients $\binom{|A|-1}4$ for $|A|=5,6,7,8$ are $1,5,15,35$, all odd. $\square$

This is generic to four-balanced sets and decides nothing by itself. At $k=3$ it supplies the integrality used next.

### 2.2 Exact identities at $k=3$ (proved)

Now $k=3$, $|C|=768$, and the minimum distance is at least 3. For a triple $D$ let $P_3(D)$ be the number of unordered pairs of
words of $C$ that differ exactly on $D$, and $P_3=\sum_DP_3(D)$, the number of distance-3 pairs.

In (2.1), two distinct words agreeing on a five-set $B$ differ exactly on the triple $B^c$, by the distance bound. Two
distinct words cannot agree on six or more sites. Hence
$$\mathbb E[F_B^2]=1\ (|B|\le4),\quad \tfrac43+\tfrac{P_3(B^c)}{288}\ (|B|=5),\quad \tfrac{16}3,\ \tfrac{64}3,\ \tfrac{256}3\ (|B|=6,7,8).$$
For instance $|B|=5$ gives $\frac{1024}{768^2}(768+2P_3(B^c))$. Möbius inversion (2.1) then gives the following.
Here $\sum_{r\le4}(-1)^{|A|-r}\binom{|A|}{r}$ equals $-1,5,-15,35$ for $|A|=5,\dots,8$.

* $|A|=5$: $\|F^A\|^2=\frac13+\frac{P_3(A^c)}{288}$.
* $|A|=6$, $J=A^c$: $\|F^A\|^2=\frac{16}3-6\cdot\frac43-\sum_{D\supset J}\frac{P_3(D)}{288}+5=\frac73-\frac1{288}\sum_{D\supset J}P_3(D)$.
* $|A|=7$, $\{i\}=A^c$: $\|F^A\|^2=\frac{64}3-7\cdot\frac{16}3+21\cdot\frac43+\sum_{D\ni i}\frac{P_3(D)}{288}-15=-3+\frac1{288}\sum_{D\ni i}P_3(D)$.
  Here the five-subsets $T\subset A$ correspond bijectively to the triples $T^c\ni i$.
* $|A|=8$: $\|F^{[8]}\|^2=\frac{256}3-8\cdot\frac{64}3+28\cdot\frac{16}3-56\cdot\frac43-\frac{P_3}{288}+35=\frac{73}3-\frac{P_3}{288}$.

Section A of the script re-derives all four with symbolic $P_3(D)$, for every $A$ (**computer-assisted exact** check of
the algebra only).

### 2.3 Consequences (proved)

By Lemma 2.1, every $\|F^A\|^2\ge\frac19$. Hence:

1. for every site $i$, $\sum_{D\ni i}P_3(D)\ge288\cdot(3+\tfrac19)=896$;
2. for every pair $J$, $\sum_{D\supset J}P_3(D)\le288\cdot(\tfrac73-\tfrac19)=640$;
3. $P_3\le288(\tfrac{73}3-\tfrac19)=6976$.

Summing (1) over the eight sites counts each triple three times: $3P_3\ge7168$. Summing (2) over the 28 pairs:
$3P_3\le17920$. Each $P_3(D)$ is even: it is a sum of overlap sizes $|W_{pq}|\in\{6,8\}$ (L1, additional filter). Therefore
$$2390\le P_3\le5972 .$$
The average number of distance-3 neighbours per word, $2P_3/768$, is therefore between $6.22$ and $15.56$.
Item 2 also sharpens the per-pair bound 674 of [`proof_gpt63astra_r1.md`](proof_gpt63astra_r1.md) §4 to 640.

These conditions use only balance and the distance bound. They are per-subset dual-distribution (Delsarte-type)
constraints, so by themselves they cannot be expected to exclude $k=3$.

### 2.4 Distance distribution from a root (proved)

Fix $x\in C$ and let $N_i$ be the number of $y\in C$ with $d(x,y)=i$, so $N_0=1$ and $N_1=N_2=0$. For $j\le4$,
summing over $j$-sets $J$ the number of words agreeing with $x$ on $J$ gives
$\sum_iN_i\binom{8-i}{j}=\binom8j\,3\cdot4^{4-j}$. The unique solution of these five equations is
$$N_4=140-5N_3,\quad N_5=56+10N_3,\quad N_6=308-10N_3,\quad N_7=184+5N_3,\quad N_8=79-N_3 ,$$
so $4\le N_3\le28$ for every word; the lower bound is from gpt §3. Similarly, fix a pair $Z$ of sites and
count only the 48 words agreeing with $x$ on $Z$, with $M_i(Z)$ of them at distance $i$. The same argument on the
six sites outside $Z$, for $j\le2$, gives
$$M_4=30-3M_3,\qquad M_5=6+3M_3,\qquad M_6(Z)=11-M_3(Z).$$
Here $M_6(Z)$ counts the words differing from $x$ exactly off $Z$, and $M_3(Z)$ the distance-3 neighbours of $x$
avoiding $Z$. Script section C solves both systems.

## 3. Root blocks and the splice lemma ($k=3$; uses the character)

Fix $x\in C$. For a four-set $M$, the **partners** of $x$ on $M$ are the words $y\in C\setminus\{x\}$ with
$\operatorname{supp}_x(y)\subseteq M$. There are exactly two: the fibre of $x_{M^c}$ has three words. Each has
$\operatorname{wt}_x\in\{3,4\}$ by the distance bound. Write $\mathcal P_M$ for this pair.

**Lemma 3.1 (root block).** Let $S$ be a four-set, $\mathcal P_S=\{a,a'\}$ and $\mathcal P_{S^c}=\{c,c'\}$. Then, after possibly
swapping $c$ and $c'$:

* $a\sqcup_xc'\in C$ and $a'\sqcup_xc\in C$, while $a\sqcup_xc\notin C$ and $a'\sqcup_xc'\notin C$;
* there is a row $r\in Q^S$ and a column $s\in Q^{S^c}$ such that the completions are
  * of column $c_{S^c}$: $\{x_S,a'_S,r\}$, and of column $c'_{S^c}$: $\{x_S,a_S,r\}$;
  * of row $a_S$: $\{x_{S^c},c'_{S^c},s\}$, and of row $a'_S$: $\{x_{S^c},c_{S^c},s\}$.

*Proof.* In cut $S$, the column $x_{S^c}$ has completions $x_S,a_S,a'_S$, and the row $x_S$ has completions
$x_{S^c},c_{S^c},c'_{S^c}$. These lie in one $K_{4,4}$-minus-matching block. Call its fourth row $r$ and fourth column $s$. Each row
misses exactly one column, bijectively. Row $x_S$ misses $s$ and row $r$ misses $x_{S^c}$, so $\{a_S,a'_S\}$ misses $\{c_{S^c},c'_{S^c}\}$
bijectively. Label so that $a_S$ misses $c_{S^c}$. The word in row $a_S$ and column $c'_{S^c}$ is
$a\sqcup_xc'$, since $a$ agrees with $x$ off $S$ and $c'$ agrees with $x$ on $S$. The remaining incidences are read off
from the block. $\square$

For $k=2$ the analogous statement is the complementary-partner square of
[`a212cd40` §3](../../../aletheia/a212cd40-b55d-46fd-b0db-b5fc386a23cc/draft_1.md). At $k=3$ there are two
partners on each side, and the lemma says which two of the four splices occur.

Call $(a,c)$ a **matched pair at $x$** if, for some four-set $S$, $a\in\mathcal P_S$, $c\in\mathcal P_{S^c}$ and $y=a\sqcup_xc\in C$.
Then rows $x_S$ and $a_S$ share the columns $x_{S^c},c_{S^c}$. By the forced-rectangle principle,
$$\mathrm{Sq}_x(a,c)=e_x-e_a-e_c+e_y\in L,\qquad g(\mathrm{Sq}_x(a,c))=1. \tag{3.1}$$
The vector depends only on the unordered pair $\{a,c\}$ (and $x$), not on $S$.

**Lemma 3.2 (splice lemma).** Let $y\in C$ have two matched decompositions $y=a\sqcup_xc=b\sqcup_xd$ with
$\{a,c\}\ne\{b,d\}$. Put $A=\operatorname{supp}_x a$, $A'=\operatorname{supp}_xc$, $B=\operatorname{supp}_xb$, $B'=\operatorname{supp}_xd$
(so $Y=\operatorname{supp}_xy=A\sqcup A'=B\sqcup B'$), and
$$E=(A\cap B)\cup(A'\cap B'),\qquad F=(A\cap B')\cup(A'\cap B).$$
If $|E|\le4$ and $|F|\le4$, then this is impossible.

*Proof.* At each site of $Y$, exactly one of $a,c$ differs from $x$, where it equals $y$; likewise for $b,d$.
Hence

* on $E$: $a=b$ and $c=d$;
* on $F$: $a=d$ and $c=b$;
* off $Y$: all four equal $x$.

$E$ and $F$ partition $Y$. If $F=\varnothing$ then $a=b$. If $E=\varnothing$ then $a=d$. Either contradicts
$\{a,c\}\ne\{b,d\}$, so both are nonempty.

Choose a four-set $U$ with $E\subseteq U$ and $F\cap U=\varnothing$. It exists because $|E|\le4\le8-|F|$. In cut $U$ put
$\rho=a_U=b_U$, $\rho'=c_U=d_U$, $\kappa=a_{U^c}=d_{U^c}$ and $\kappa'=c_{U^c}=b_{U^c}$. Then
$$a=(\rho,\kappa),\quad b=(\rho,\kappa'),\quad d=(\rho',\kappa),\quad c=(\rho',\kappa'),$$
all in $C$. The rows differ: at a site of $E$, one of $a,c$ equals $y\ne x$ and the other $x$. The columns differ by the same
argument at a site of $F$. By the forced-rectangle principle $R=e_a-e_d-e_b+e_c\in L$ and $g(R)=1$. Now
$$\mathrm{Sq}_x(a,c)-\mathrm{Sq}_x(b,d)+R=(-e_a-e_c+e_b+e_d)+(e_a-e_d-e_b+e_c)=0,$$
an integer dependency among forced rectangles with coefficient sum $1-1+1=1$, which is odd. Applying $g$ gives $1=0$. $\square$

**Corollary 3.3 (proved; last clause computer-assisted exact).** Let $y\in C$ and let $Y=\operatorname{supp}_x y$. Each part of a matched
decomposition has size 3 or 4, so $|Y|\in\{6,7,8\}$. Orient two distinct decompositions so that $A,B$ are the smaller parts
(any part if $|Y|=8$), and let $t=|A\cap B|$.

* $|Y|=6$: $|E|=2t$ and $|F|=6-2t$ with $t\in\{1,2\}$; the case $t\in\{0,3\}$ is the same decomposition. Always excluded:
  **a weight-6 word has at most one matched decomposition.**
* $|Y|=7$: $|E|=2t+1$ and $|F|=6-2t$, $t\in\{0,1,2\}$. Excluded iff $t=1$: **two decompositions have 3-parts meeting in 0 or 2 sites.**
* $|Y|=8$: $|E|=2t$ and $|F|=8-2t$, $t\in\{1,2,3\}$. Excluded iff $t=2$: **two decompositions (four-sets up to complement) meet in an odd
  number of sites.** Enumerating the 35 cuts, a family of cuts pairwise meeting in an odd number of sites has at most 5
  members, e.g. all four-sets containing a fixed triple. So **a weight-8 word has at most 5 matched decompositions.**

Swapping $b$ and $d$ exchanges $E$ and $F$, so the orientation is harmless. Script section D tabulates every case.

**What this does and does not give.** At each root, the 35 cuts produce exactly 70 matched incidences (Lemma 3.1:
two per cut). A $(3,3)$ pair is matched in the two cuts $A\cup\{z\}$, $z\notin Y$; others are matched in one.
Corollary 3.3 forbids many coincidences between them. I have not found a counting argument that turns these exclusions,
§2 and the zero-pair census into a contradiction. In particular the count of $(3,3)$ pairs with union
$Z^c$ is at most $M_6(Z)=11-M_3(Z)$, with no matching lower bound.

## 4. Triangles in a triple fibre ($k=3$; uses the character)

Fix a triple $D$. For $p\in Q^D$, let $B_p\subseteq Q^{D^c}$ be its twelve contexts, and $W_{pq}=B_p\cap B_q$. By L1 (additional
$k=3$ filter), a nonempty $W_{pq}$ has size 6 or 8. Its transport graph $G_{pq}$ joins two contexts with equal symbols at a
site $j$. It is a union of five perfect matchings. Each edge $ww'$ at site $j$ is the forced rectangle
$\beta_w-\beta_{w'}$ of rows $(p,w_j),(q,w_j)$ in cut $D\cup\{j\}$, where $\beta_w=e_{(p,w)}-e_{(q,w)}$.
$G_{pq}$ is bipartite, and every component has at least six vertices; hence $G_{pq}$ is connected. Let $\pi_{pq}(u,v)\in\mathbb Z/2$ be the parity of
the $G_{pq}$-distance, i.e. whether $u,v$ lie on opposite sides.

**Lemma 4.1.** Let $p,q,r\in Q^D$ have common contexts $T=B_p\cap B_q\cap B_r\neq\varnothing$.

1. Distinct $u,v\in T$ differ at every site of $D^c$, and no edge of $G_{pq}$ joins two members of $T$.
2. For $u,v\in T$: $\pi_{pq}(u,v)+\pi_{qr}(u,v)+\pi_{rp}(u,v)=0$.
3. If $|W_{pq}|=2|T|$, then $T$ is one side of $G_{pq}$. If $|T|=3$ and $|W_{pq}|=8$, then by (2) $T$ lies inside one side of $G_{pq}$.
   This uses gpt §2: then the other two overlaps have size 6.

*Proof.* (1) Let $u\in T$, $j\in D^c$ and $s=u_j$. In cut $D\cup\{j\}$ the rows $(p,s),(q,s),(r,s)$ all contain column $u_{-j}$.
Suppose another $v\in T$ had $v_j=s$, or the $j$-neighbour $v$ of $u$ in $G_{pq}$ lay in $B_r$. Then column $v_{-j}\ne u_{-j}$
would contain the same three rows. But two distinct columns of a $K_{4,4}$-minus-matching block share exactly two rows.

(2) A path $u=w_0,\dots,w_m=v$ in $G_{pq}$ gives $\beta^{pq}_u-\beta^{pq}_v=\sum_{t}(\beta_{w_{t-1}}-\beta_{w_t})$, a sum of $m$ forced
rectangles. Here $m\equiv\pi_{pq}(u,v)$. Adding the three such expressions for $pq,qr,rp$ gives
$$(\beta^{pq}+\beta^{qr}+\beta^{rp})_u-(\beta^{pq}+\beta^{qr}+\beta^{rp})_v=0-0=0,$$
since $\beta^{pq}_w+\beta^{qr}_w+\beta^{rp}_w=0$ for $w\in T$. This is an integer dependency with coefficient sum
$\equiv\sum\pi$, which must be even by the forced-rectangle principle.

(3) At each site, $T$ uses $|T|$ distinct symbols by (1), and $W_{pq}$ uses $|W_{pq}|/2$ symbols twice each. If $|W_{pq}|=2|T|$, every
matching edge joins $T$ to $W_{pq}\setminus T$. By connectivity, $T$ is then a side, so all $\pi_{pq}$ vanish on $T$.
For $|T|=3$ the other two overlaps have size 6 (gpt §2, item 2), so $\pi_{qr},\pi_{rp}$ vanish on $T$. Then (2) forces
$\pi_{pq}\equiv0$ on $T$. $\square$

Lemma 4.1(2) is a genuine cocycle condition, but in every configuration I could analyse it is satisfiable. It is
recorded as a constraint for future searches, not as progress toward a contradiction.

## 5. Status of L4 and residual obligations

**$k=3$.** A witness would be a balanced, distance-3 support satisfying all of the following:

* L1's cut, transport and overlap filters;
* gpt §§1–4;
* §2: the window $2390\le P_3\le5972$, the per-site and per-pair bounds, and $N_3(x)\in[4,28]$ at every word;
* the root-block structure of Lemma 3.1 at **every** word and cut;
* the splice exclusions of Corollary 3.3;
* the triangle cocycle of Lemma 4.1;
* finally the torsor condition of round-1 Corollary 4(3).

None of these, alone or as far as I combined them, is contradictory. **No exclusion of $k=3$ is claimed.** The natural next step is an
exact search. A suitable model is the global membership model with balance and distance, plus a root at $x=0$ and
the clause families of Lemma 3.1 and Lemma 3.2. Each is a short implication on splice words.
Any UNSAT answer must come with a DRAT/RUP certificate checked by `drat-trim`, as in `a212cd40`. Round 1's global model
without the root families did not finish in an hour, so this is a substantial computation and was not attempted here.

**$4\le k\le252$.** No local rigidity exists: common-column sets can have any even size, and the column permutations are not forced.
By round-1 Proposition 1, L4 on this range is equivalent to the nonexistence of flat-modulus AME(8,4) states with
$2$-power-root phases on proper supports, filtered by L1. This class contains all qubit-pair stabilizer states, which are excluded only by the
computer-assisted theorem of Ball, Moreno and Simoens (arXiv:2401.06618). It also contains any $\mathbb Z_4$-type stabilizer
states, which have flat modulus and fourth-root phases. I know of no refereed exclusion of them; the 2026 preprint cited in round 1 is not refereed. Lemma 2.1 applies
for $k\not\equiv0\pmod4$, but it only gives $\|F^A\|^2\ge1/k^2$, which is far from a contradiction.

**$k=253,254$.** L1 constrains the holes, which have multiplicity 3 or 2 and even complement overlaps, but the character lives on $C$.
Lemmas 3.1–3.2 and 4.1 rely on forced rectangles and do not transfer to holes. §2 needs minimum distance 3, which is not known for holes.

**Conclusion.** L4 remains open. This note supplies proved constraints for $k=3$, including two odd-dependency
exclusions in the form the plan anticipated, and a sharpened distance-3 count. It supplies neither a refutation of $k=3$ nor any treatment of
$4\le k\le254$ beyond the generic parity lemma.

## Files

| File | Role | Output |
|---|---|---|
| `k3_checks_claudeopus55_r2.py` | exact re-check of the algebra in §§2.1–2.4, the case table and the bound 5 of Corollary 3.3, and an exact sanity test of (2.1) | `k3_checks_claudeopus55_r2_output.txt` (ends `ALL CHECKS PASSED`) |

Reproduce from this directory with
`C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe k3_checks_claudeopus55_r2.py`
(SymPy; the run takes a few minutes because of the brute-force 6-subset check).
