# The 512-word branch of AME(8,4): distance exclusions, minimum local phase obstructions, and a support-only twin-class completion test

## Response to `review_1.md` (authoritative)

| Review item | Change in this draft |
|---|---|
| 1. Distinct blocks vs. cut realizations | All block counts now report both numbers. On E1, E2, E3 there are **31, 74, 100 distinct blocks** and **35, 95, 125 cut-marked realizations**. The old `blocks=` diagnostic of `check_extensions.py` counts cut-marked rows. Every phase-feasibility statement is unchanged by deduplication. |
| 2. Theorem 3(2d) gap | The diagonal mate of an arbitrary weight-four word may have weight eight. The proof now first selects a diagonal pair with both endpoints of weight four (§2, (2d)). |
| 3. Scope of attainments and SAT conclusions | The minima $B=5$ and $B=7$ are attained by **local** fibre-compatible, three-corner-closed configurations. No full (S) support containing them is exhibited. **Retracted:** the claim that E2 and E3 are partial extensions "toward" an (S) support. They extend the abstract $(8,4)$ direction pattern only, and **none of E1, E2, E3 lies in any (S) support** (§3.4). The E1 argument is now support-only. **Retracted:** the claim that a $K=8$ / 118-slot decision would eliminate the $(8,4)$ shape, and the parallel claim for the $(0,0)$ CNFs. No completeness argument is available for those encodings. Calculated, unbuilt CNF sizes are separated from built SAT bases, and SAT constraints from the exact phase checks run afterwards. |

**New in this draft (§3.3).** Lemma 5 and Proposition 5 give an exact twin-class completion test that uses **(S) alone**. It applies to any partial patch containing a word whose 70 partner slots are all filled. It reproduces the referee's E1 certificate as a special case and independently excludes each of E1, E2, E3 at two or three twin classes. We also checked that all 840 labelled $r=8$ direction packings form a single $S_8$-orbit, so the named $(8,4)$ packing used by the encoder is WLOG up to site permutation. The other completeness issues noted by the referee remain.

## Conventions, inputs, and scope

Sources: `notes/prior_work_board.md`, `notes/board_prior_notes_2026-12-10.txt`, `notes/findings.md`, and the reviewed drafts in `8b1a2379-587b-4fb2-99ec-b67fcb4221b4` and `0d0db4b6-2c18-437e-844c-aee8bab74e86`, with their reviews authoritative. Board notes are treated as leads, not proofs.

- **(S):** $C\subseteq\{0,1,2,3\}^8$, $|C|=512$, is an index-2 $\mathrm{OA}(512,8,4,4)$, and on each of the 35 balanced cuts the row/column bipartite graph is a disjoint union of 128 copies of $K_{2,2}$. Under (S), three corners of a rectangle force the fourth. The **fibre cap** alone means at most two words per four-site fibre.
- **(P):** there is $\phi:C\to\mathbb R/\mathbb Z$ with $\phi(a)+\phi(d)-\phi(b)-\phi(c)\equiv\tfrac12$ on every block with diagonals $\{a,d\},\{b,c\}$. By the reviewed reduction, (S)+(P) on $C$ is equivalent to an AME(8,4) state with support exactly $C$.
- A **block** is identified by its four words. By Lemma 2(1) the diagonal pairing is then determined. One block may be realized on several cuts. "Distinct blocks" counts four-word sets; "cut-marked realizations" counts (block, cut) pairs.
- **(H_d3):** $d_{\min}(C)\ge3$. Theorem 1 proves it under (S)+(P). **Under (S) alone it remains an explicit extra hypothesis** and is marked wherever used.
- Support feasibility (S) and phase realizability (P) are kept separate throughout. No SDP is used. No nonexistence is inferred from a timeout or from a restricted SAT instance.
- $\tau_7,\tau_8$ are the two fibre-compatible six-word diagonal-triangle obstructions of the corrected 11/9 census. The **ten-word seed** is the one in `0d0db4b6/draft_1.md`, Proposition 2.

## Summary of claims (with hypotheses)

1. **Distance (§1).** Under the fibre cap alone, $(a_1,a_2)\in\{(0,0),(1,0),(0,1)\}$ at each word (Proposition 1). Under (S) together with bipartiteness of the ordered partner-transport graph $\Lambda(C)$, and in particular under (S)+(P), $a_1=a_2=0$ (Theorem 1). Hence under (S)+(P) the seven-shape twin-direction list and the four-shape alternative of `avoidance_residual.md` hold without the earlier unverified board dependency.
2. **Minimum local phase obstructions (§2).**
   - Every minimal phase obstruction on at most four distinct blocks is detected by $\mathcal D$ or $\Lambda$ (Theorem 2(1)).
   - Five blocks are attained by two **local** ten-word configurations $\kappa_{10},\sigma_{10}$ with six-word seeds.
   - Under (S) + $d_{\min}\ge4$ + $\tau_8$-avoidance, at least seven blocks are needed (Theorem 3).
   - Seven blocks are attained by two **local** 14-word configurations with eight-word seeds.
   - The seed exclusions are valid in every (S)+(P) support. The attaining configurations are not exhibited inside any full (S) support.
3. **Partial patches (§3).**
   - Theorem 4 is the untwinned weight-four trichotomy under (S).
   - Proposition 4 gives the twinned star geometry under (S)+(P).
   - Lemma 5 and Proposition 5 are the new support-only twin-class completion test.
   - Three literal $(8,4)$ patches E1, E2, E3 satisfy every local filter used in their construction. **Each is excluded from every (S) support:**
     - by the referee's two forced-corner / fibre certificates;
     - independently, by Proposition 5 at three, three and two twin classes respectively.
4. **Gap (§4).** No full (S) support avoiding $\tau_7$, $\tau_8$ and the ten-word seed is known. There is also no proof that every full (S) support contains one of them.

---

## 1. Distance exclusions

### Proposition 1 (fibre cap alone; no $K_{2,2}$, no (P), no (H_d3))

Let $C$ satisfy the four-site fibre cap. Fix $x\in C$, and let $a_d(x)$ count neighbours at distance $d$.

1. For distinct $y,z\in C\setminus\{x\}$ with $d(x,y),d(x,z)\le3$: $|\Delta(x,y)\cup\Delta(x,z)|\ge5$.
2. $(a_1(x),a_2(x))\in\{(0,0),(1,0),(0,1)\}$.
3. If $a_1(x)=1$ then $a_2(x)=a_3(x)=0$. Under (S): $B_x=35$, $T_x=0$, $\rho_x=0$, and $a_8(x)=26$ unused full-distance neighbours.
4. If $a_2(x)=1$ with difference pair $D_2$:
   - $a_1(x)=0$;
   - every distance-3 difference set is disjoint from $D_2$, and any two of them meet in at most one site;
   - $a_3(x)\le4$;
   - under (S), $B_x=15+5a_3(x)$ and $T_x=3a_3(x)+2q_x$.

*Proof.* (1) $x,y,z$ agree off $\Delta(x,y)\cup\Delta(x,z)$, so by the cap that union has at least five sites. (2)–(3) A distance-1 neighbour and any other short neighbour give a union of at most four sites. So do two distance-2 neighbours. Under (S), every cut puts the unique distance-1 site on one side, giving $B_x=35$ and $T_x=0$. The formula $a_8=41-15a_1-5a_2-a_3$ of `avoidance_residual.md` then gives 26.

(4) Union at least five forces $D_3\cap D_2=\emptyset$. The triples in the six-set $D_2^c$ pairwise meet in at most one site, so each site lies in at most two of them, giving $a_3\le4$. Each $D_3$ gives three cuts with $D_2$ and $D_3$ on opposite short sides. Each disjoint pair $D_3,D_3'$ gives two cuts separating the two sites of $D_2$. No short side contains two short difference sets, so these $3a_3+2q$ cuts are distinct and exhaustive. `check_distance_and_minblocks.py` enumerates the 271 local packings. $\square$

### Theorem 1 ((S) + $\Lambda$ bipartite $\Rightarrow$ (H_d3); hence (S)+(P) $\Rightarrow$ (H_d3))

Let $C$ satisfy (S) with $\Lambda(C)$ bipartite; this holds in particular when (P) is solvable. Then $a_1=a_2=0$ at every word.

*Proof.* **Case $a_1$.** Suppose $(a,u),(b,u)\in C$ differ only at site 0. Let $C_{ab}=\{w:(a,w),(b,w)\in C\}$. For $w\in C_{ab}$ and a 3-set $R\subset\{1,\dots,7\}$, the cut $S=\{0\}\cup R$ gives an involution $w\mapsto w'_R$ on $C_{ab}$. It preserves $w|_R$ and is a $\Lambda$-edge. The component $H$ of $u$ splits as $X\sqcup Y$ with $|X|=|Y|=m$.

Two distinct words of $X$ agree on at most two sites, since agreement on a 3-set $R$ would put $w_2=(w_1)'_R$ in $Y$. Hence $m\le64$. A word of $X$ and a word of $Y$ agree on at most three sites; otherwise $(a,w),(b,w),(a,w')$ lie in one 4-fibre. Each $w\in X$ has 35 distinct mates $w'_R$, each agreeing with it on exactly $R$. Double counting 2-set agreements then gives
$$105m\le\sum_{|P|=2}\sum_t c_{P,t}^2\le m(m-1)+21m,$$
so $m\ge85$, a contradiction.

**Case $a_2$.** Suppose $(p,u),(q,u)$ differ exactly on $D=\{0,1\}$. The 15 cuts $D\cup R$, with $|R|=2$, give involutions and $\Lambda$-edges as before, and $X\sqcup Y$ with $|X|=|Y|=m$. Two words of $X$ agree on at most one site. Each $w\in X$ has a unique mate in $Y$ agreeing on each 2-set. Cross agreements are at most 3, and $\binom t2\le t$ for $t\le3$. This gives
$$15m\le\sum_{i,s}c_{i,s}^2\le m^2+5m,$$
so $m\ge10$. At $m=10$, $\sum_s c_{i,s}^2\ge26$, so $156\le150$. For $m\ge11$, convexity gives $\tfrac32m^2\le m^2+5m$. Both are contradictions.

The full computation is as in draft 1 and was confirmed by the referee. On the reviewed $(6,4)$ witness the analogous inequality is tight at $m=16$ (`check_distance_and_minblocks.py`). $\square$

**Corollary 1 ((S)+(P)).** Assume (S)+(P). Then (H_d3) holds, and $\tau_7,\tau_8$ are absent (they are phase obstructions). Every word has twin-direction packing $(r,q)\in\{(0,0),(2,1),(3,2),(4,2),(5,3),(6,3),(8,4)\}$, with unused full-distance degree $6+4r-2q$ and symbol counts $2+4a_3(i,b)+F_x(i,b)$ (`avoidance_residual.md`). Since $\bar r\le14/3$, some word has $(r,q)\in\{(0,0),(2,1),(3,2),(4,2)\}$. **Under (S) alone none of this is claimed**; (H_d3) and the shape list remain conditional.

---

## 2. Minimum block counts of local phase obstructions beyond $\mathcal D$ and $\Lambda$

A minimal phase obstruction is a set of $B$ distinct blocks with signed rows $R_i$ and an integer relation $\sum c_iR_i=0$, all $c_i\ne0$, $\sum c_i$ odd, such that every proper subset is phase-solvable.

**Scope.** The lower bounds below hold in any (S) support satisfying the stated hypotheses. The witnesses are **local**: fibre-compatible, three-corner-closed word sets whose internal blocks have no phase solution. Each seed exclusion is valid in every (S)+(P) support. Three-corner closure forces the remaining words by (S) alone; their blocks are then blocks of $C$, and (P) fails. **No witness is exhibited inside a full (S) support.** Minimality refers to the induced equations of proper subsets, not to closure inside a prospective extension.

### Lemma 2 (fibre cap)

1. The diagonal pairing of a block is the unique pairing of maximal Hamming distance. Hence distinct block equations have distinct four-word supports.
2. Two distinct blocks cannot share three words $x,y,z$ with $\{x,y\}$ a diagonal of both.

*Proof.* (1) The diagonals have distance $|\Delta|$, and the sides have distances $|\Delta\cap S|$ and $|\Delta\cap S^c|$, both nonzero and smaller. (2) In the box of $x,y$, the fourth corner is fixed sitewise. $\square$

### Theorem 2 (general regime)

1. **(Lower bound.)** Every minimal phase obstruction with $B\le4$ distinct blocks is detected by $\mathcal D$ or $\Lambda$.
2. **(Local attainment at $B=5$.)** The ten-word configurations $\kappa_{10}$ and $\sigma_{10}$ below each have:
   - $d_{\min}=3$, the fibre cap on all 70 four-sets, and closure on all 35 cuts;
   - exactly five distinct blocks, with $6$ and $8$ cut-marked realizations respectively;
   - no phase solution, while every proper subset of blocks is solvable;
   - acyclic $\mathcal D$ and $\Lambda$.

   Consequently **no (S)+(P) support contains a site/local-symbol image of either bold six-word seed.**

*Proof of (1).* This is unchanged from draft 1 and confirmed by the referee. Reduce mod 2: an odd number of the $c_i$ are odd. $B\le2$ is impossible. At $B=3$ the three supports cover six words of degree two with $|c_i|$ equal. Every shared pair then has opposite signs in its two blocks, giving a $\mathcal D$-triangle or an ordered $\Lambda$-triangle. At $B=4$ exact integer elimination over the 432 Lemma-2-admissible systems finds 96 infeasible, each with an infeasible triple. $\square$

#### Witness $\kappa_{10}$ ($K_5$-tournament linear hypergraph; 10 words, 5 distinct blocks, 6-word seed; $\mathcal D$ and $\Lambda$ both matchings)

| ID | word | ID | word | ID | word | ID | word | ID | word |
|---:|:---|---:|:---|---:|:---|---:|:---|---:|:---|
|**0**|`00000000`|**2**|`11102101`|**4**|`00001111`|6|`21010010`|8|`11110000`|
|**1**|`00202201`|**3**|`21002111`|**5**|`11111111`|7|`00211211`|9|`21212211`|

| row | realizing cut side(s) | positive diagonal | negative diagonal |
|---:|:---:|:---:|:---:|
|1|1234|4, 8|0, 5|
|2|1236|1, 5|7, 2|
|3|1237|2, 6|8, 3|
|4|1247|0, 9|1, 6|
|5|1257, 1258|3, 7|9, 4|

Starting from the bold IDs, rows 1–4 force 8, 7, 6, 9, and row 5 closes. Each ID occurs once with each sign, so the sum gives $0\equiv\tfrac52\equiv\tfrac12$. There are 5 distinct blocks and 6 cut-marked realizations (row 5 on two cuts). There are 125 six-word seeds and none of size five.

#### Witness $\sigma_{10}$ (twin-transport commutator; 10 words, 5 distinct blocks, 6-word seed; $\mathcal D$ matching, $\Lambda$ forest)

| ID | word | ID | word | ID | word | ID | word | ID | word |
|---:|:---|---:|:---|---:|:---|---:|:---|---:|:---|
|**0**|`00000000`|**2**|`01000011`|4|`11110101`|**6**|`30220100`|8|`31113111`|
|**1**|`00010101`|**3**|`11100000`|**5**|`30113100`|7|`31103010`|9|`31220111`|

| row | realizing cut side(s) | positive diagonal | negative diagonal |
|---:|:---:|:---:|:---:|
|1|1235, 1237|0, 4|1, 3|
|2|1257, 1357|3, 8|4, 7|
|3|1278, 1345|5, 9|6, 8|
|4|1346|2, 6|0, 9|
|5|1358|1, 7|2, 5|

The bold seed forces 4, 9, 8, 7 via rows 1, 4, 3, 2. There are 5 distinct blocks and 8 cut-marked realizations, with 105 six-word seeds and none of size five. The source of this configuration is irrelevant to its validity; it is verified from the literal table.

### Theorem 3 (twin-free regime)

Assume (S), $d_{\min}(C)\ge4$ and $\tau_8$-avoidance. ($\tau_7$ is then automatically absent.)

1. **Linearity.** Distinct blocks share at most one word.
2. **Lower bound.** Every minimal phase obstruction has $B\ge7$.
3. **Local attainment.** The 14-word configurations $\tau^{\mathrm{tf}}_{14,1},\tau^{\mathrm{tf}}_{14,2}$ below each have:
   - $d_{\min}=4$, the fibre cap, and closure on all cuts;
   - exactly 7 distinct blocks, each realized on one cut;
   - no phase solution, while every 6-block subset is solvable;
   - $\mathcal D$ and $\Lambda$ both matchings.

   **No (S)+(P) support contains a site/local-symbol image of either bold eight-word seed.** This exclusion uses (S)+(P) only, not the twin-free hypotheses.

*Proof.* (1) Under the hypotheses $\mathcal D$ and $\Lambda$ are matchings. Partner pairs have distance 4 and diagonal pairs distance 8, so a pair cannot play both roles.

(2a) $B\le4$: the four words of one block need four further distinct blocks.

(2b) $B=5$: the blocks are the five stars of $K_5$, with all $|c_i|=1$. Orient the edges into the regular tournament $T_5$. At each coordinate the constant-symbol continuations partition $E(T_5)$ into simple cycles of type $5+5$ or $4+3+3$, with switch sums $0$ or $3$. Balanced $4+4$ cuts give a total of $5\cdot4=20$ switches over all coordinates, and $20\not\equiv0\pmod3$. The cycle analysis is checked exhaustively over all $4^{10}$ column colourings.

(2c) $B=6$: five odd coefficients form the stars of $K_5$. Then $R_6$ would be a 4-matching of $K_5$, which is impossible.

**(2d) Remark: the 13-word $K_{4,3}+w$ configuration (corrected).** This case is not needed for (2); the corrected argument is recorded for completeness. Suppose the seven blocks are:

- four "stars" $R_0,\dots,R_3$ through a common word $w=0^8$;
- three "columns" $R_4,R_5,R_6$, each containing exactly one non-central word of each star.

The 12 non-central words are distinct. Under $d_{\min}\ge4$, each side of a block has distance exactly 4 and each diagonal distance exactly 8. Thus each star contains two weight-four partners of $w$, one vanishing on each side of its cut, and one weight-eight opposite. The 12 non-central words therefore comprise eight of weight four and four of weight eight.

The three columns partition the 12 words, and their six diagonal pairs form a perfect matching of them. At most four pairs contain a weight-eight word, so **at least two pairs have both endpoints of weight four**. Choose such a pair $\{p,p'\}$ with $p\in R_i$, and let $L|R$ be the cut of $R_i$. Exchanging the names $L,R$ if necessary, $p$ vanishes on $L$ and $R_i$'s other partner $p_*$ vanishes on $R$. Since $d(p,p')=8$, $p'$ is nonzero on all of $L$. Having weight four, $p'$ vanishes exactly on $R$. The word $p'$ lies in a star $R_k$ with $k\ne i$, so $w,p_*,p'$ are three distinct words in the fibre $0_R$. This violates the cap. $\square$

#### Witness $\tau^{\mathrm{tf}}_{14,1}$ (twin-free $K_7\setminus C_7$; 14 words, 7 blocks, 8-word seed; $\mathcal D$ and $\Lambda$ matchings)

| ID | word | ID | word | ID | word | ID | word | ID | word |
|---:|:---|---:|:---|---:|:---|---:|:---|---:|:---|
|**0**|`00000000`|**3**|`03121121`|**6**|`02310233`|9|`10002310`|12|`13122320`|
|**1**|`03320323`|**4**|`02232232`|**7**|`11111111`|10|`11310313`|13|`11232312`|
|**2**|`01230002`|**5**|`00001111`|8|`12112230`|11|`11110000`|||

| row | cut side | positive diagonal | negative diagonal |
|---:|:---:|:---:|:---:|
|1|1234|5, 11|0, 7|
|2|1247|1, 7|3, 10|
|3|1267|4, 10|6, 13|
|4|1348|2, 8|4, 11|
|5|1358|6, 12|1, 8|
|6|1567|0, 13|2, 9|
|7|1568|3, 9|5, 12|

#### Witness $\tau^{\mathrm{tf}}_{14,2}$ (twin-free $K_7\setminus(C_3\cup C_4)$; 14 words, 7 blocks, 8-word seed; $\mathcal D$ and $\Lambda$ matchings)

| ID | word | ID | word | ID | word | ID | word | ID | word |
|---:|:---|---:|:---|---:|:---|---:|:---|---:|:---|
|**0**|`00000000`|3|`11110000`|**6**|`20100033`|**9**|`01230100`|12|`22132333`|
|**1**|`11111111`|**4**|`23200022`|7|`03231122`|10|`02032300`|13|`13111022`|
|**2**|`00001111`|**5**|`00131133`|**8**|`22002311`|11|`21200111`|||

| row | cut side | positive diagonal | negative diagonal |
|---:|:---:|:---:|:---:|
|1|1234|0, 1|2, 3|
|2|1256|2, 12|5, 8|
|3|1345|13, 11|1, 4|
|4|1346|3, 7|13, 9|
|5|1378|10, 6|0, 12|
|6|1456|4, 5|6, 7|
|7|1478|8, 9|11, 10|

The bold seeds force the remaining six words of each table (`check_obstructions.py`). Each ID occurs once with each sign, so the sum gives $0\equiv\tfrac72\equiv\tfrac12$. There are 1,183 and 1,200 eight-word seeds respectively, and none of size seven.

---

## 3. Local stars and partial patches

### 3.1 Theorem 4 (untwinned weight-four blocks; (S) alone)

Let $x=0^8$ with $a_1=a_2=a_3=0$, and let $P_4(x)$ be its 70 weight-four partners.

1. Three words of $P_4(x)$ in three corners of a rectangle force a fourth weight-four corner.
2. An internal block of $P_4(x)$ falls into exactly one of three cases:
   - it forces a distance-2 pair;
   - it forces a distance-$\le3$ pair;
   - it forms $\{x,\omega,p_{T_1},p_{T_1^c},p_{T_2},p_{T_2^c}\}$, a $\tau_8$.
3. Under (S) + $d_{\min}\ge4$ + $\tau_8$-avoidance, $P_4(x)$ has no internal block. Each 2-set $A$ then carries at least six disjoint monochromatic pairs. On each of the 315 four-pair partition cuts at most one side carries an active pair.

The proof is as in draft 1; the referee checked it.

### 3.2 Proposition 4 (twinned star; (S)+(P), using Theorem 1)

At a word with $(r,q)$ in the seven-shape list:

- the 35-cut star has $106-4r-q$ words;
- the context halves $B_D$ are fixed as stated in draft 1;
- the 3-site twin-class exclusions hold.

These use the reviewed phase-dependent twin cascade. **They are not support-only.** The support-only facts actually needed below are isolated in §3.3.

### 3.3 A support-only twin-class completion test (new)

**Lemma 5 (star saturation; (S) alone).** Let $W\subseteq C$ with $C$ satisfying (S), and let $x\in W$. Suppose that for each of the 70 four-sets $S$, $W$ contains a word $\ne x$ agreeing with $x$ on $S$ (all **partner slots** of $x$ filled). Then every $z\in C\setminus W$ satisfies $d(x,z)\ge5$.

*Proof.* If $z$ agrees with $x$ on a four-set $S$, then $z$ lies in the $S$-fibre of $x$. That fibre has exactly two words, $x$ and the partner already in $W$. $\square$

**Lemma 6 (twin classes; (S) alone).** Let $x=0^8\in C$ and let $y\in C$ have support exactly a 3-set $D$, with $q=y|_D$. Write $D^c$ for the five other sites, and
$$U_0=\{a\in\mathbb Z_4^{D^c}:(0_D,a)\in C\},\qquad U_q=\{a:(q,a)\in C\}.$$

- **(F1)** $|U_0|=|U_q|=8$, and in each column $e\in D^c$ each symbol of $\mathbb Z_4$ occurs exactly twice in $U_0$, and likewise in $U_q$.
- **(F2)** Under the hypothesis of Lemma 5 at $x$, every $a\in U_0$ with $(0_D,a)\notin W$ is zero-free. Every $a\in U_q$ with $(q,a)\notin W$ has at most three zeros.
- **(F3) Transport.** Let $a\in U_0\cap U_q$ and $b\ne a$ with $a_e=b_e$ for some $e\in D^c$. If $b\in U_0$ then $b\in U_q$; if $b\in U_q$ then $b\in U_0$.

*Proof.* (F1) Strength four applied to the four-sets $D\cup\{e\}$ gives exactly $512/4^4=2$ words per pattern. (F2) This is Lemma 5: $d(x,(0_D,a))=\mathrm{wt}(a)$ and $d(x,(q,a))=3+\mathrm{wt}(a)$.

(F3) Take the cut $S=D\cup\{e\}$. The words $(0_D,a)$ and $(q,a)$ agree on $S^c\subset D^c$. The words $(0_D,a)$ and $(0_D,b)$ agree on $S$. Moreover $a|_{S^c}\ne b|_{S^c}$, because $a\ne b$ and $a_e=b_e$. So the three words occupy three distinct corners of a rectangle, and by (S) the fourth corner $(q,b)$ is in $C$. The other direction is symmetric. $\square$

**Proposition 5 (exact completion test; (S) alone).** Let $W$ be a finite word set containing $x=0^8$ with all partner slots of $x$ filled, and let $y\in W$ have support a 3-set $D$. Let $K_0,K_q$ be the contexts of $W$-words with $D$-pattern $0_D$, respectively $q$. Call a set $N_0$ of contexts **admissible** if it satisfies all of the following:

- $N_0$ consists of zero-free contexts not in $K_0$, and $|K_0|+|N_0|=8$;
- $K_0\cup N_0$ has exactly two of each symbol in every column;
- let $U_q^*\supseteq K_q$ be the closure of $K_q$ under (F3) relative to $U_0:=K_0\cup N_0$. No (F3) step leaves $U_0$, $|U_q^*|\le8$, and no symbol occurs more than twice in a column of $U_q^*$;
- $W$ together with the new words $\{(0_D,a):a\in N_0\}\cup\{(q,a):a\in U_q^*\setminus K_q\}$ satisfies the fibre cap.

If no admissible $N_0$ exists, then **$W$ is contained in no (S) support.**

*Proof.* Suppose $W\subseteq C$ with $C$ satisfying (S), and set $N_0=U_0\setminus K_0$. Then (F1) and (F2) give the first two conditions. (F3) shows $U_q^*\subseteq U_q$, and (F1) for $U_q$ gives the size and column bounds. The new words lie in $C$, so the cap holds. Thus $N_0$ is admissible. $\square$

The test is finite. When the missing column multisets are all $\{1,2,3\}$ it has $6^5/3!=1296$ candidates for $N_0$. Its only inputs are four-fibre exactness, three-corner closure and the cap. **No phase, (H_d3), Latin-half or $\tau$-avoidance hypothesis enters.** In a full (S) support the test is vacuous at every twinned word. It is a filter for partial patches containing a saturated star. `check_draft2.py` also reports survivor counts after adding the separate filter $d_{\min}\ge3$, labelled as (H_d3)-conditional. Those counts are not used for any exclusion.

**Remark (the named $(8,4)$ packing).** Up to labelling, an $(8,4)$ word has eight 3-site difference sets with pairwise intersection at most one. `check_draft2.py` enumerates all such labelled packings on 8 sites. There are 840, they form **one $S_8$-orbit**, and the orbit contains the encoder's named packing `DS_84` with $q=4$. Fixing that packing is therefore WLOG up to site permutation. This addresses only one of the referee's completeness points. The `add_sym` equality restrictions and the possible coincidence of physical words in different slots (`same_w8`) remain unjustified for any negative conclusion.

### 3.4 The three $(8,4)$ patches and their exclusion from (S)

**What was built.** Three SAT bases were built, measured before solving, and solved. Two further CNF sizes were only **calculated** (`measure_untwinned_and_shapes`), never built or solved.

| encoding | built? | vars | clauses | outcome |
|---|---|---:|---:|---|
| $(0,0)$ untwinned 106-slot star, (H_d3), eager weight-4 rectangles | **calculated only** | 5,600 | 242,760 | not built, not solved |
| $(0,0)$ twin-free 106-slot star, $d\ge4$, Theorem 4 clauses | **calculated only** | 6,860 | 89,740 | not built, not solved |
| $(8,4)$ star, $K=0$, `add_sym=False` | built | 1,656 | 62,056 | SAT; 162 lazy rounds of open-rectangle blocking clauses → E1 |
| $(8,4)$ star + $K=4$ classes, `add_sym=True`, eager weight-$\le4$ closure | built | 3,210 | 445,426 | SAT at round 1 → E2 |
| $(8,4)$ star + $K=6$ classes, `add_sym=True` | built | 4,203 | 552,647 | SAT at round 1 → E3 |

The built bases impose the following:

- the named packing;
- the phase-derived Latin-half and 3-site exclusions of Proposition 4;
- (H_d3);
- the fibre cap;
- for $K\ge1$, the `add_sym` equality patterns, which are not shown WLOG.

For E1 the lazy clauses block open rectangles, which restricts the search to self-closed patches. That is a design choice, not a consequence of (S). For E2 and E3, **after** each SAT model, the exact phase system on the model's distinct blocks was solved by integer elimination. This check is separate from the CNF; a phase-infeasible model would have been cut and re-solved, but none was needed. These encodings were used **only to find candidate word lists**. Every property below is re-verified from the literal words in `witnesses_partial.json` by `check_extensions.py`, `review_1_checks.py` and `check_draft2.py`. No negative conclusion is drawn from any encoding.

**Verified local properties (literal words).**

| patch | words | distinct blocks | cut-marked realizations | open rectangles (weight $\le4$ corner) | complete twin classes |
|---|---:|---:|---:|---:|---:|
| E1 | 70 | 31 | 35 | 0 (0) | 0/8 |
| E2 | 94 | 74 | 95 | 55 (0) | 4/8 |
| E3 | 106 | 100 | 125 | 99 (12) | 6/8 |

All three patches have the following properties:

- each contains the full $(8,4)$ star at $0^8$ (8 twins, 30 weight-4 partners, all 70 partner slots filled);
- $d_{\min}=3$ and the cap on all 70 four-sets;
- the exact collision multiplicities at $0^8$: four distance-6 opposites of multiplicity two, and 24 distance-7 and 3 distance-8 opposites of multiplicity one. These four double opposites account for E1's $35-31$ excess;
- all 24 unused-neighbour symbol bounds;
- an exact rational phase solution of their internal distinct blocks.

The cut-marked counts are those printed as `blocks=` in draft 1; the distinct counts are new. E1 is closed and phase-solvable. Hence no closed phase-infeasible subconfiguration lies inside E1: it contains no image of $\tau_7$, $\tau_8$, the ten-word seed, or the four seeds of §2. **For E2 and E3 no seed-avoidance claim is made**, since they are not closed.

**None of the three lies in an (S) support.** The arguments below use (S) only, with no phases and no (H_d3).

- **E1 (referee's certificate; special case of Proposition 5).**
  1. All partner slots of $0^8$ are filled, so every new word has weight at least 5.
  2. Take $D=(2,4,7)$ with twin `00302001`, so $q=$ `321`. The known contexts on sites $(0,1,3,5,6)$ are `00000`, `02113`, `13320`, `21201`, `30032`. At site 3 the symbol 2 occurs only once, in `21020010`. Since `21322011` is also present, its context is in $U_0\cap U_q$.
  3. By (F1) a new context $a$ with $a_3=2$ is required. By (F2) it is zero-free, and by (F3) both $(0_D,a)$ and $(q,a)$ must lie in $C$.
  4. Of the 243 zero-free contexts, only 14 make the pair cap-compatible with E1, and none of them has $a_3=2$.
- **E2.** The side $(0,3,5,6)$ has present corners `12220113`, `02200323`, `13123111`, forcing `03103321`. The fibre of $(0,1,2,3)$ through it already contains `03100111` and `03100302`.
- **E3.** The side $(0,2,3,6)$ has present corners `30103200`, `00033230`, `30100303`, forcing `00030333`. The fibre of $(0,1,2,3)$ through it already contains `00032211` and `00033230`.
- **Independent confirmation by Proposition 5** (`check_draft2.py`; counts of admissible $N_0$ among the candidates):

| patch | twin classes with **zero** admissible completions | other classes (admissible / candidates) |
|---|---|---|
| E1 | $(1,4,5)$, $(2,3,6)$, $(2,4,7)$ | $(0,1,2)$: 5/1296; $(0,3,4)$: 8/1296; $(0,5,6)$: 6/1296; $(1,6,7)$: 3/1296; $(3,5,7)$: 2/1296 |
| E2 | $(0,5,6)$, $(2,3,6)$, $(2,4,7)$ | $(1,4,5)$: 2/1296; four complete classes consistent (1/1) |
| E3 | $(1,4,5)$, $(2,3,6)$ | six complete classes consistent (1/1) |

**Retractions.** The following draft-1 statements are withdrawn:

- "E1 is provably non-extendable to (S)+(P)" as derived from the 243-context Latin-triple enumeration. That enumeration assumed Proposition 4's phase-dependent Latin halves. Its zero count at $D_5$ does reproduce under those hypotheses. The exclusion is now **support-only** and therefore stronger.
- E2 and E3 as "phase-solvable extensions passing all tests" in any sense suggesting extendability. They are excluded from (S) outright.
- The statement that passing every local one-star test is "strictly weaker than extendability". This is true but uninformative as stated; the precise lesson is that the star-level filters omitted Lemma 6.
- None of these failures eliminates the $(8,4)$ shape. Each concerns one specific symbol assignment.

---

## 4. Status, reproduction, and exact remaining case

| statement | hypotheses | status |
|---|---|---|
| Prop. 1 | fibre cap ((S) for $T_x$) | proved |
| Thm. 1: $a_1=a_2=0$ | (S) + $\Lambda$ bipartite, hence (S)+(P) | proved |
| Cor. 1: seven shapes, four-shape alternative | (S)+(P) | proved; **conditional on (H_d3) under (S) alone** |
| Thm. 2(1): $B\le4$ detected by $\mathcal D,\Lambda$ | (S) | proved |
| $\kappa_{10},\sigma_{10}$ seed exclusions; local attainment of $B=5$ | (S)+(P) | proved (literal certificates); **local only** |
| Thm. 3: $B\ge7$ | (S) + $d_{\min}\ge4$ + $\neg\tau_8$ | proved, (2d) repaired |
| $\tau^{\mathrm{tf}}_{14,1},\tau^{\mathrm{tf}}_{14,2}$ seed exclusions; local attainment of $B=7$ | (S)+(P) | proved; **local only** |
| Thm. 4 | (S) / (S)+$d\ge4$+$\neg\tau_8$ | proved |
| Prop. 4 | (S)+(P) | as in reviewed twin cascade |
| Lemmas 5–6, Prop. 5 | **(S) alone** | proved |
| E1, E2, E3 lie in no (S) support | (S) alone | proved (two certificate types) |
| r=8 packings form one $S_8$-orbit (840 labelled) | combinatorial | verified exhaustively |
| full 512-word (S) support avoiding $\tau_7,\tau_8$ and the ten-word seed | — | **open** |
| every full (S) support contains one of them | — | **open** |

### Reproduction

From this directory, with the supplied interpreter. The first two scripts and `check_draft2.py` use only exact arithmetic and the standard library, with no solver. `check_extensions.py` rebuilds the three SAT bases with `pysat` (sizes printed before solving) and **overwrites** `witnesses_partial.json`. Run it only to reproduce discovery; the saved file is what the other scripts audit. Output of `check_draft2.py` is saved in `checks_draft2.out`.

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\check_distance_and_minblocks.py
& $py -B .\check_obstructions.py
& $py -B .\review_1_checks.py
& $py -B .\check_draft2.py
```

`check_draft2.py` does the following:

- verifies that every witness and certificate table line here is identical to the reviewed draft 1;
- recounts distinct versus cut-marked blocks;
- checks star saturation;
- runs Proposition 5 on every twin class of E1, E2, E3;
- re-verifies the two forced-corner certificates;
- enumerates the 840 $r=8$ packings.

It runs in about 10 s.

### Exact remaining case

**Support question ((S) alone).** Does a full 512-word set exist that satisfies (S), passes the two collision tests of `avoidance_residual.md` (equivalently, avoids $\tau_7,\tau_8$), and contains no image of the ten-word seed? Neither an example nor an impossibility proof is known. Any such set must satisfy:

- the unused-graph degree and per-symbol counts of `avoidance_residual.md`, valid without (H_d3);
- Proposition 1;
- Lemma 6 at every pair of words at distance 3.

Lemma 6 is vacuous in a full support, but it is a sound filter for every partial patch with a saturated star. **With (H_d3) as an explicit extra hypothesis,** the direction tables of `avoidance_residual.md` also apply. The seven-shape restriction is **not** available from (S)+(H_d3) alone, since it uses (P).

**Phase question.** A survivor must also satisfy (P). Then:

- by Theorem 1 it satisfies (H_d3) unconditionally;
- it has the seven local shapes, and some word has one of the four shapes $(0,0),(2,1),(3,2),(4,2)$;
- it avoids all forbidden seeds ($\tau_7$, $\tau_8$, the ten-word seed, and the $\kappa_{10}$, $\sigma_{10}$ and $\tau^{\mathrm{tf}}_{14,i}$ seeds);
- it must still solve all 4,480 block equations.

No implication from support avoidance to phase realizability is claimed.

**Smallest concrete next target.** Is there a 70-word $(8,4)$ star, with any symbol assignment and the named packing WLOG, that passes Proposition 5 **jointly** for all eight twin classes? This means its 24 new zero-free contexts and the forced $q$-side words must be simultaneously cap-compatible. A negative answer would eliminate the $(8,4)$ shape under (S)+(H_d3), and hence under (S)+(P). It would need an exhaustive search with:

- no `add_sym` restrictions, unless they are proved WLOG;
- explicit word distinctness;
- no Proposition 4 constraints, which are phase-dependent; if they are imposed, the conclusion holds only under (S)+(P);
- a checked certificate.

A positive answer would supply the next partial patch, to be tested by one-round forced corners as for E2 and E3. Neither has been attempted here. The per-class counts above concern only the three samples.
