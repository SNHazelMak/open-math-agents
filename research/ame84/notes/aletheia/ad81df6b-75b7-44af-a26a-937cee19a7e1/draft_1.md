# The 512-word branch of AME(8,4): self-contained distance exclusions, exact minimum parity-invisible phase obstructions, and partial extensions

## Corrections and inputs carried forward

From `notes/prior_work_board.md`, `notes/board_prior_notes_2026-12-10.txt`, `notes/findings.md`, and the reviewed drafts in `8b1a2379-587b-4fb2-99ec-b67fcb4221b4` and `0d0db4b6-2c18-437e-844c-aee8bab74e86` (with `review_2.md` and `review_1.md` authoritative):

- **Fixed-support equivalence (unconditional within the 512-word branch).** An AME(8,4) state has $|\mathrm{supp}\,\psi|=512$ on support $C\subseteq\{0,1,2,3\}^8$ iff $C$ satisfies **(S)** (exact index-2 $\mathrm{OA}(512,8,4,4)$ and every one of the 35 balanced cuts is a disjoint union of 128 copies of $K_{2,2}$) and **(P)** (there exists $\phi:C\to\mathbb R/\mathbb Z$ satisfying $\phi(a)+\phi(d)-\phi(b)-\phi(c)\equiv\tfrac12\pmod1$ on every $K_{2,2}$ block with diagonals $\{a,d\},\{b,c\}$). Equal nonzero moduli are WLOG for existence on that support.
- **Diagonal-triangle census.** Up to site and local symbol permutations there are 11 unmarked six-word diagonal-triangle types; nine violate the four-site fibre cap ($\le2$). Only $\tau_7$ (six internal distance-3 pairs) and $\tau_8$ (no internal distance-3 pairs) survive. By `0d0db4b6/draft_1.md` Prop. 1, avoiding $\tau_7,\tau_8$ makes the diagonal graph $\mathcal D(C)$ bipartite (removing all longer diagonal odd cycles as well).
- **Board notes are leads, not proof.** Previously, the minimum-distance hypothesis **(H_d3)** ($d_{\min}(C)\ge3$, i.e. $a_1=a_2=0$) was cited only via an unverified board note describing a Lean proof that uses phase identities. We eliminate that unverified dependency for **(S)+(P)** in §1 below while keeping **(H_d3)** explicitly conditional under **(S)** alone.
- **Scope.** Support feasibility (S) and phase realizability (P) are kept strictly separate. Nothing here duplicates the separate SDP work, and no nonexistence claim is inferred from any timeout or restricted SAT run.

## Main claim and summary of results

1. **Self-contained distance exclusions (§1).**
   - Under the **four-site fibre cap alone** (no $K_{2,2}$, no (P), no (H_d3)), every word $x\in C$ satisfies $(a_1(x),a_2(x))\in\{(0,0),(1,0),(0,1)\}$; if $a_1(x)=1$ then $a_2(x)=a_3(x)=0$, and if $a_2(x)=1$ then $a_1(x)=0$, $a_3(x)\le4$, and under (S) the two-short cut count is $T_x=3a_3(x)+2q_x$ (Proposition 1).
   - Under **(S) + $\Lambda(C)$ bipartite** — in particular unconditionally under **(S)+(P)** — **$a_1=a_2=0$, so (H_d3) holds** by a 15-line elementary double-counting proof ($85\le m\le64$ for $a_1$, $10\le m\le9$ for $a_2$; Theorem 1). The same inequality is tight at $m=16$ in $(6,4)$, matching the reviewed AME(6,4) witness. Consequently, every **(S)+(P)** support unconditionally satisfies the twin-class structure, $\bar r\le14/3<5$, the 7-shape local twin-direction list $(r,q)\in\{(0,0),(2,1),(3,2),(4,2),(5,3),(6,3),(8,4)\}$, and contains at least one word with $(r,q)\in\{(0,0),(2,1),(3,2),(4,2)\}$.
2. **Exact minimum block count for phase obstructions invisible to both $\mathcal D$ and $\Lambda$ (§2).**
   The predecessor `0d0db4b6` exhibited an 18-word, 9-block, 10-word-seed ($d_{\min}=4$) phase obstruction escaping both $\mathcal D$ and $\Lambda$. We determine the exact minimum number of distinct blocks $B$ in both regimes:
   - **General (S)+(P) regime (Theorem 2):** Every minimal phase obstruction with $B\le4$ distinct blocks is already detected by $\mathcal D$ or $\Lambda$ (ruling out $B\le2$, forcing a $\mathcal D$- or $\Lambda$-triangle at $B=3$, and ruling out $B=4$ via Lemma 2). At **$B=5$**, we exhibit two explicit, 3-corner-closed, strictly minimal **10-word, 5-block, 6-word-seed** obstructions ($d_{\min}=3$, 4-fibre cap $\le2$, matching the 6-word seed size of $\tau_7,\tau_8$): $\kappa_{10}$ (a $K_5$-tournament linear hypergraph where both $\mathcal D$ and $\Lambda$ are matchings; 125 six-word seeds) and $\sigma_{10}$ (a twin-transport commutator where $\mathcal D$ is a matching and $\Lambda$ is a forest with four $P_3$ paths; 105 six-word seeds).
   - **Twin-free ($d_{\min}\ge4$), $\tau_8$-free regime (Theorem 3):** Distinct blocks share at most one word (a linear 4-uniform hypergraph). We prove by hand that **$B\ge7$**: $B\le4$ fails by linearity; $B=5$ forces the unique regular tournament $T_5$ on $K_5$, where every single coordinate decomposes $E(T_5)$ into cycles ($5+5$ or $4+3+3$) with switch-sum in $\{0,3\}\equiv0\pmod3$ (for any alphabet size $q\ge2$), contradicting $5m=20\not\equiv0\pmod3$ at $m=4$; and $B=6$ forces a matching of size 4 in $K_5$, contradicting $\nu(K_5)=2$. We also rule out the 13-word 7-block $K_{4,3}+w$ candidate in three lines via the 4-fibre cap. At **$B=7$**, we exhibit two explicit, 3-corner-closed, strictly minimal **14-word, 7-block, 8-word-seed** twin-free ($d_{\min}=4$) obstructions $\tau^{\mathrm{tf}}_{14,1}$ ($K_7\setminus C_7$, 1,183 eight-word seeds) and $\tau^{\mathrm{tf}}_{14,2}$ ($K_7\setminus(C_3\cup C_4)$, 1,200 eight-word seeds), both with $\mathcal D$ and $\Lambda$ matchings.
3. **Local star structure, partial extensions, and a non-extendability obstruction (§3).**
   - At any untwinned word ($a_1=a_2=a_3=0$) under (S) alone, internal blocks among the 70 weight-4 partners $P_4(x)$ either force distance 2, force a distance-3 twin pair, or force **$\tau_8$** (Theorem 4). Under $d_{\min}\ge4$ and $\tau_8$-avoidance, $P_4(x)$ has zero internal blocks, collapsing weight-4 rectangle closure to 1,260 binary clauses across the 315 four-pair partition cuts.
   - At any twinned word in the 6 nonempty $(r,q)$ shapes under (S)+(P), the 35-cut star has $106-4r-q$ words, uniquely determines every degree-1 opposite Latin half $B_D$ (and the missing weight-5 word of degree-2 halves), and enforces 3-site twin-class exclusions (Proposition 4).
   - We construct and independently verify three partial extensions of the $(r,q)=(8,4)$ configuration satisfying exact collision tests, 4-fibre cap $\le2$, $d_{\min}=3$, exact rational phase solvability, and all 24 unused-neighbour symbol bounds of `avoidance_residual.md`:
     - **E1 (70 words, 35 blocks):** **100% 3-corner closed (`0` open rectangles)** and phase-solvable — hence provably avoiding **every** site/symbol image of $\tau_7$, $\tau_8$, the 10-word seed, $\kappa_{10}$, $\sigma_{10}$, $\tau^{\mathrm{tf}}_{14,1}$, and $\tau^{\mathrm{tf}}_{14,2}$. Yet exhaustive enumeration over all $3^5=243$ candidate weight-5 contexts per twin class proves that twin class $D_5=\{2,4,7\}$ has **0** compatible connected Latin halves $A_5\setminus\{0\}$, so E1 is **provably non-extendable** to any full (S)+(P) support.
     - **E2 (94 words, 95 blocks, $K=4$ complete connected bipartite Latin 16-word twin classes, `0` open weight-$\le4$ rectangles)** and **E3 (106 words, 125 blocks, $K=6$ complete twin classes)**: phase-solvable extensions passing all collision tests and all 24 unused-neighbour symbol bounds (not 3-corner closed, so open closure remains untested).
   - **Open core:** Existence of a full 512-word support satisfying (S), and of one satisfying (S)+(P) (avoiding all obstructions above), remain open.

---

## 1. Self-contained distance exclusions

### Proposition 1 (4-fibre cap alone; no $K_{2,2}$, no (P), no (H_d3))

Let $C\subseteq\{0,1,2,3\}^8$ satisfy the four-site fibre cap (at most two words agree on any 4-set). Fix $x\in C$, and let $a_d(x)$ count neighbours at Hamming distance $d$.

1. For any two distinct short neighbours $y,z\in C\setminus\{x\}$ with $d(x,y),d(x,z)\le3$, their difference sets from $x$ satisfy $|\Delta(x,y)\cup\Delta(x,z)|\ge5$.
2. Consequently $(a_1(x),a_2(x))\in\{(0,0),(1,0),(0,1)\}$.
3. If $a_1(x)=1$, then $a_2(x)=a_3(x)=0$. Under (S), all 35 cuts at $x$ have one short side ($B_x=35,T_x=0,\rho_x=0$), and all $a_8(x)=41-15=26$ full-distance neighbours of $x$ are unused.
4. If $a_2(x)=1$ with difference pair $D_2$, then $a_1(x)=0$, every distance-3 difference set at $x$ is disjoint from $D_2$ (with pairwise intersection $\le1$), and $a_3(x)\le4$. Under (S), $B_x=15+5a_3(x)$ and $T_x=3a_3(x)+2q_x$, where $q_x$ counts unordered disjoint pairs of distance-3 difference sets at $x$.

*Proof.* (1) The three distinct words $x,y,z$ agree on $\{0,\dots,7\}\setminus(\Delta(x,y)\cup\Delta(x,z))$, whose size must be $\le3$ by the 4-fibre cap; hence $|\Delta(x,y)\cup\Delta(x,z)|\ge5$. (2)–(3) If $a_1\ge1$, adding any second short neighbour of distance $\le3$ yields union size $\le1+3=4<5$, impossible; under (S), every cut places the unique distance-1 site on one side, so $B_x=35,T_x=0$, no cut gives a full-distance opposite ($\rho_x=0$), and `avoidance_residual.md` gives $a_8=41-15=26$. Similarly two distance-2 sets have union $\le4$, so $a_2\le1$. (4) When $a_2=1$, $|D_2\cup D_3|\ge5$ forces $D_3\cap D_2=\emptyset$, so all distance-3 sets are triples in the 6-set $D_2^c$ with pairwise intersection $\le1$. The maximum packing size $A(6,4,3)=4$ (each of the 6 sites lies in at most $\lfloor5/2\rfloor=2$ triples, so $3a_3\le12$, $a_3\le4$). Each $D_3\subset D_2^c$ yields $\binom{3}{2}=3$ cuts with $D_2\subset S$ and $D_3\subset S^c$ (choose 2 of the 3 sites in $D_2^c\setminus D_3$ for $S$), and each disjoint pair $\{D_3,D_3'\}$ in $D_2^c$ yields 2 cuts placing the 2 sites of $D_2$ on opposite sides. Since no short side contains two distinct short difference sets (union $\ge5$), these $3a_3+2q$ two-short cuts are distinct and exhaustive. (`check_distance_and_minblocks.py` independently enumerates all 271 local packings for $a_2=1$ and verifies $a_3\le4$, $B_x=15+5a_3$, and $T_x=3a_3+2q$.) $\square$

### Theorem 1 ((S) + $\Lambda$-bipartiteness $\implies$ (H_d3); in particular (S) + (P) $\implies$ (H_d3))

Let $C\subseteq\{0,1,2,3\}^8$ satisfy (S). If the ordered partner-transport graph $\Lambda(C)$ is bipartite — in particular, if (P) is solvable on $C$ — then $C$ has minimum Hamming distance at least $3$ ($a_1=a_2=0$).

*Proof.*

**Case 1: No distance-1 pairs ($a_1=0$).** Suppose $(a,u),(b,u)\in C$ differ only at site $0$ ($a\ne b$, $u\in\mathbb Z_4^7$). Let $C_{ab}=\{w\in\mathbb Z_4^7:(a,w),(b,w)\in C\}$. For any $w\in C_{ab}$ and any 3-set $R\subset\{1,\dots,7\}$, let $S=\{0\}\cup R$ and $S^c=\{1,\dots,7\}\setminus R$ (both of size 4). On cut $\{S,S^c\}$, $(a,w)$ and $(b,w)$ agree on $S^c$, so $\sigma_S(a,w)=(b,w)$. Setting $(a,w'_R):=\sigma_{S^c}(a,w)$ (matching $(a,w)$ on $\{0\}\cup R$), the $K_{2,2}$ condition forces $\sigma_S(a,w'_R)=\sigma_{S^c}(b,w)=(b,w'_R)\in C$, so $w'_R\in C_{ab}$ and $((a,w),(b,w))$–$((a,w'_R),(b,w'_R))$ is an edge in $\Lambda(C)$.

Let $H$ be the connected component of $u$ under these 35 involutions $w\mapsto w'_R$. Since $\Lambda(C)$ is bipartite, $H=X\sqcup Y$ with $X,Y\ne\emptyset$. Each 3-set $R$ gives a bijection $X\to Y$ preserving the restriction to $R$; hence $|X|=|Y|=:m\ge1$, and for every 2-set $P\subset\{1,\dots,7\}$ and pattern $t\in\mathbb Z_4^P$, $X$ and $Y$ have the same multiplicity $c_{P,t}$ of words with restriction $t$ on $P$.

- For distinct $w_1,w_2\in X$, $\mathrm{agr}(w_1,w_2)\le2$: agreement on a 3-set $R$ would make $(a,w_1),(a,w_2)$ match on the 4-set $\{0\}\cup R$, forcing $w_2=(w_1)'_R\in Y$, contradiction. On any fixed 3-set all $m$ words of $X$ are therefore distinct, giving $m\le4^3=64$.
- For $w\in X$ and $w'\in Y$, $\mathrm{agr}(w,w')\le3$: agreement on a 4-set $T\subset\{1,\dots,7\}$ would put the three distinct words $(a,w),(b,w),(a,w')$ in one 4-fibre on $T$ (since $a\ne b$ and $X\cap Y=\emptyset$), contradicting index 2.
- For each $w\in X$ and each of the $\binom{7}{3}=35$ 3-sets $R$, the partner $w'_R\in Y$ agrees with $w$ on $R$ and hence on *exactly* $R$, so all 35 neighbours $w'_R$ are distinct and each contributes $\binom{3}{2}=3$ to $\sum_{w'\in Y}\binom{\mathrm{agr}(w,w')}{2}$. Double-counting 2-set agreements between $X$ and $Y$, and then within $X$, gives:
  $$105m = 35\cdot 3m \;\le\; \sum_{w\in X,\,w'\in Y}\binom{\mathrm{agr}(w,w')}{2} = \sum_{|P|=2}\sum_{t\in\mathbb Z_4^P} c_{P,t}^2,$$
  $$\sum_{|P|=2}\sum_{t\in\mathbb Z_4^P} c_{P,t}(c_{P,t}-1) = \sum_{\substack{w_1,w_2\in X\\ w_1\ne w_2}}\binom{\mathrm{agr}(w_1,w_2)}{2} \;\le\; m(m-1).$$
  Since $\sum_{|P|=2}\sum_t c_{P,t}=\binom{7}{2}m=21m$, we obtain $105m\le m(m-1)+21m=m^2+20m$, so $m\ge85$, contradicting $m\le64$.

**Case 2: No distance-2 pairs ($a_2=0$).** Suppose $(p,u),(q,u)\in C$ differ on $D=\{0,1\}$ ($p_0\ne q_0$, $p_1\ne q_1$, $u\in\mathbb Z_4^6$). Let $C_{pq}=\{w\in\mathbb Z_4^6:(p,w),(q,w)\in C\}$. For each of the $\binom{6}{2}=15$ 2-sets $R\subset\{2,\dots,7\}$, taking $S=D\cup R$ and $S^c=\{2,\dots,7\}\setminus R$ gives $\sigma_S(p,w)=(q,w)$ and forces $(q,w'_R)=\sigma_S(p,w'_R)\in C$ where $(p,w'_R)=\sigma_{S^c}(p,w)$, producing a $\Lambda(C)$-edge $((p,w),(q,w))$–$((p,w'_R),(q,w'_R))$.

By $\Lambda$-bipartiteness, the connected component $H$ of $u$ splits as $X\sqcup Y$ with $|X|=|Y|=:m\ge1$, and each coordinate $i\in\{2,\dots,7\}$ has equal symbol counts $c_{i,s}$ in $X$ and $Y$ (preserved by the bijection for any $R\ni i$).

- For distinct $w_1,w_2\in X$, $\mathrm{agr}(w_1,w_2)\le1$ (agreement on a 2-set $R$ would force $w_2=(w_1)'_R\in Y$).
- For $w\in X$ and $w'\in Y$, $t=\mathrm{agr}(w,w')\in\{0,1,2,3\}$ (agreement on a 4-set in $\{2,\dots,7\}$ puts $(p,w),(q,w),(p,w')$ in one 4-fibre). For every $t\in\{0,1,2,3\}$, $\binom{t}{2}\le t$.
- For each $w\in X$ and each 2-set $R$, $w'_R$ is the unique element of $Y$ agreeing with $w$ on $R$ (by index 2 on $D\cup R$), so $\sum_{w\in X,\,w'\in Y}\binom{\mathrm{agr}(w,w')}{2}=15m$. Combining with the within-$X$ bound $\sum_{i,s} c_{i,s}(c_{i,s}-1)=\sum_{w_1\ne w_2\in X}\mathrm{agr}(w_1,w_2)\le m(m-1)$ and $\sum_{i,s}c_{i,s}=6m$:
  $$15m = \sum_{w\in X,\,w'\in Y}\binom{\mathrm{agr}(w,w')}{2} \;\le\; \sum_{w\in X,\,w'\in Y}\mathrm{agr}(w,w') = \sum_{i=2}^7\sum_{s=0}^3 c_{i,s}^2 \;\le\; m(m-1)+6m = m^2+5m.$$
  Thus $m\ge10$. On the other hand, minimizing $\sum_{s=0}^3 c_{i,s}^2$ over integers summing to $m$ gives:
  - for $m=10$: $\sum_{s=0}^3 c_{i,s}^2\ge3^2+3^2+2^2+2^2=26$, hence $6\cdot26=156\le\sum_{i,s}c_{i,s}^2\le10^2+50=150$, contradiction;
  - for $m\ge11$: $\sum_{s=0}^3 c_{i,s}^2\ge m^2/4$, hence $\tfrac32m^2\le m^2+5m$, so $m\le10$, contradiction. $\square$

**Calibration on $(6,4)$.** Applying Case 1 verbatim to $(6,4)$ ($m_{\mathrm{cut}}=3$, $\binom{5}{2}=10$ 2-sets in $5$ sites, $\mathrm{agr}(w,w')\le2$) gives $20m\le\sum_{i,s}c_{i,s}^2\le m^2+4m\Rightarrow m\ge16$, while convexity gives $\tfrac54m^2\le m^2+4m\Rightarrow m\le16$ — **tight at $m=16$**. Indeed, `check_distance_and_minblocks.py` confirms that the reviewed AME(6,4) witness in `8b1a2379/witnesses.json` has $a_1=1$ with $C_{ab}$ a single connected bipartite component of sizes $|X|=|Y|=16$.

**Corollary 1 (Unconditional local-type dichotomy under (S)+(P)).** In every 512-word support satisfying (S)+(P), without appealing to any external board claim: (H_d3) holds; every word has twin-direction packing $(r_x,q_x)\in\{(0,0),(2,1),(3,2),(4,2),(5,3),(6,3),(8,4)\}$ with exact unused full-distance degree $6+4r_x-2q_x$ and symbol counts $2+4a_3(i,b)+F_x(i,b)$; and since MacWilliams gives $\bar r\le14/3<5$, **at least one word satisfies $(r_x,q_x)\in\{(0,0),(2,1),(3,2),(4,2)\}$**. Under **(S) alone**, (H_d3) remains an explicit extra hypothesis.

---

## 2. Exact minimum block count beyond $\mathcal D$ and $\Lambda$

A minimal phase obstruction is a set of $B$ distinct 4-word $K_{2,2}$ blocks $R_1,\dots,R_B$ (represented as $\{0,\pm1\}$-row vectors with two $+1$s and two $-1$s) admitting an integer relation $\sum_{i=1}^B c_i R_i=0$ with $\sum c_i$ odd, all $c_i\ne0$, and no proper subset of blocks phase-infeasible.

### Lemma 2 (Block uniqueness; (S) / 4-fibre cap alone)

1. The diagonal pairing of any 4-word $K_{2,2}$ block $\{a,b,c,d\}$ is uniquely determined by the four words alone (it is the unique pairing of maximal Hamming distance). Thus two distinct block equations always have distinct 4-word supports.
2. No two distinct 4-word blocks can share three words $\{x,y,z\}$ with $\{x,y\}$ a diagonal pair in both.

*Proof.* (1) If $\{a,d\},\{b,c\}$ are diagonals on cut $\{S,S^c\}$ with active site set $\Delta=\Delta(a,d)$, then $d(a,d)=d(b,c)=|\Delta|$, whereas $d(a,b)=d(c,d)=|\Delta\cap S^c|<|\Delta|$ and $d(a,c)=d(b,d)=|\Delta\cap S|<|\Delta|$ (both sides are nonempty as the four words are distinct). (2) In the binary box $B(x,y)$, at every site $i$: if $x_i=y_i$ then the fourth corner $w$ satisfies $w_i=x_i$; if $x_i\ne y_i$ then $\{z_i,w_i\}=\{x_i,y_i\}$, which uniquely fixes $w_i$. $\square$

### Theorem 2 (General regime: exact minimum $B=5$, achieved on 10 words from a 6-word seed)

1. **Lower bound ($B\ge5$).** Every minimal phase obstruction on $B\le4$ distinct blocks is detected by $\mathcal D$ or $\Lambda$: $B\le2$ is impossible; $B=3$ forces a 6-word $\mathcal D$-triangle or $\Lambda$-triangle; and no minimal 4-block obstruction exists consistent with Lemma 2.
2. **Achievability at $B=5$.** No support satisfying (S)+(P) contains any site/local-symbol image of either 6-word seed (**bold IDs**) in the two 10-word, 5-block configurations $\kappa_{10}$ and $\sigma_{10}$ below. Both have $d_{\min}=3$, pass the 4-fibre cap on all 70 four-sets, are 3-corner closed across all 35 cuts (`0` open rectangles), are strictly minimal (no proper subset of $\le9$ words is phase-infeasible), and have **acyclic** (hence bipartite) $\mathcal D$ and $\Lambda$.

*Proof of (1).* Reduce $\sum_{i=1}^B c_i R_i=0$ modulo 2: since $\sum c_i$ is odd, an odd number of $c_i$ are odd. One odd coefficient gives $R_1\equiv0\pmod2$, impossible (ruling out $B\le2$). For $B=3$, all three $c_i$ are odd, so $R_1+R_2+R_3\equiv0\pmod2$. By Lemma 2(a) their 4-word supports are distinct, forcing 6 words of degree 2 each: $R_1=\{0,1,2,3\}, R_2=\{0,1,4,5\}, R_3=\{2,3,4,5\}$. Degree 2 forces $|c_1|=|c_2|=|c_3|$ (WLOG $1$), so each shared pair has opposite signs in its two blocks; either all three shared pairs are diagonals ($\mathcal D$-triangle) or all three are partner pairs ($\Lambda$-triangle). For $B=4$, three coefficients (say $c_1,c_2,c_3$) are odd and $c_4\ne0$ is even. Again $R_1+R_2+R_3\equiv0\pmod2$ forces the 6-word supports $\{0,1,2,3\},\{0,1,4,5\},\{2,3,4,5\}$, and $\mathrm{supp}(R_4)\subseteq\{0,\dots,5\}$ (any outside word forces $c_4=0$). `check_distance_and_minblocks.py` tests all 432 combinations of $(R_1,R_2,R_3,R_4)$ permitted by Lemma 2 via exact integer echelon elimination (`ame512_core.decide_phases`): 96 are phase-infeasible and all 96 already contain a 3-block sub-obstruction, leaving **0** minimal 4-block obstructions. $\square$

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

*Verification (`check_obstructions.py`).* Starting from the 6 bold IDs $\{0,1,2,3,4,5\}$, rows $1,2,3,4$ force respectively words $8,7,6,9$; row 5 closes on $\{3,7,9,4\}$. In the sum of all five rows, every ID $0,\dots,9$ appears once positively and once negatively, giving $0\equiv5/2\equiv1/2\pmod1$. Distance histogram: $\{3:8,4:15,5:4,6:8,7:6,8:4\}$. On the 5 distinct blocks, **$\mathcal D$ is a 5-edge matching** (10 vertices, max degree 1) and **$\Lambda$ is a 20-edge matching** (40 ordered-transport vertices, max degree 1) — any two distinct blocks intersect in exactly one word (the 5 stars of $K_5$). Unsigned $\mathbb F_2$-rank is $4$, so no 5-word subset generates all 10 words; all $5^3=125$ spanning-tree complements of $K_5$ are valid 6-word seeds.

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

*Mechanism and verification (`check_obstructions.py`).* Discovered organically inside a 5-twin-class $(8,4)$ partial extension. Rows 1–2 form an even length-2 transport path $(0,1)-(3,4)-(7,8)$ on twin direction $\{4,6,8\}$ (1-indexed), giving $\phi(1)-\phi(0)\equiv\phi(8)-\phi(7)\pmod1$; rows 4 and 3 form an even length-2 transport path $(0,2)-(6,9)-(5,8)$ on twin direction $\{2,7,8\}$, giving $\phi(2)-\phi(0)\equiv\phi(8)-\phi(5)\pmod1$; row 5 closes on $\{1,7,2,5\}$ with $\phi(1)+\phi(7)-\phi(2)-\phi(5)\equiv\tfrac12\pmod1$, contradicting the difference of the two transport identities. Starting from $\{0,1,2,3,5,6\}$, rows $1,4,3,2$ force $4,9,8,7$. Distance histogram: $\{3:12,4:10,5:10,6:8,7:2,8:3\}$. $\mathcal D$ is a 5-edge matching; $\Lambda$ is an acyclic forest of 12 edges and four $P_3$ paths (36 vertices, max degree 2). Unsigned $\mathbb F_2$-rank is 4, with 105 valid 6-word seeds and 0 five-word seeds.

### Theorem 3 (Twin-free, $\tau_8$-free regime: exact minimum $B=7$, achieved on 14 words from an 8-word seed)

Assume **(S)**, **$d_{\min}(C)\ge4$** (twin-free), and **$\tau_8$-avoidance**.

1. **Linearity.** Every pair of distinct 4-word blocks shares at most one word.
2. **Lower bound ($B\ge7$).** Every minimal phase obstruction has at least **7** distinct blocks. (In addition, the 13-word 7-block $K_{4,3}+w$ linear-hypergraph candidate violates the 4-fibre cap.)
3. **Achievability at $B=7$.** No support satisfying (S)+(P) with $d_{\min}\ge4$ contains any site/local-symbol image of either 8-word seed (**bold IDs**) in the two 14-word, 7-block twin-free configurations $\tau^{\mathrm{tf}}_{14,1}$ and $\tau^{\mathrm{tf}}_{14,2}$ below. Both have $d_{\min}=4$, pass the 4-fibre cap on all 70 four-sets, are 3-corner closed across all 35 cuts (`0` open rectangles), are strictly minimal (every 6-block subset is phase-solvable), and have $\mathcal D$ and $\Lambda$ both matchings.

*Proof of (1)–(2).*

**(1) Linearity.** Since $d_{\min}\ge4$ and $\tau_8$ is absent, $\mathcal D(C)$ is a matching (Prop. 1 of `0d0db4b6`) and $\Lambda(C)$ is a matching (a distance-4 partner pair fixes its unique cut). Moreover every partner pair has distance $4$ while every diagonal pair has distance $4+4=8\ne4$, so no pair of words can be a diagonal in one block and a partner pair in another. Hence distinct blocks intersect in $\le1$ word.

**(2a) $B\le4$.** By linearity, the 4 words of block $R_1$ require 4 distinct cancelling blocks $R_2,\dots,R_5$, so $B\ge5$.

**(2b) $B=5$ (mod-3 tournament-cycle obstruction; valid for any alphabet size $q\ge2$ and any even length $n=2m$ with $3\nmid m$).** If $B=5$, every pair of the 5 blocks shares 1 word, forming the 5 stars on the 10 edges of $K_5$. Every word has degree 2, forcing $|c_1|=\dots=|c_5|$ (WLOG $c_i=1$, sum 5 odd). Orient each edge $e_{ij}$ from $i$ to $j$ if $e_{ij}$ has sign $+1$ in $R_i$ and $-1$ in $R_j$; each vertex has out-degree 2 and in-degree 2, yielding the unique regular tournament $T_5$ on $\mathbb Z_5$ with directed edges $(i,i+1)$ (step 1) and $(i,i+2)$ (step 2).

Fix a single coordinate $j\in\{0,\dots,2m-1\}$. Because every block has distance-8 diagonals and distance-4 sides, at every vertex $i\in\mathbb Z_5$ the two outgoing symbols $x_{(i,i+1)},x_{(i,i+2)}$ are distinct and equal as a set to the two incoming symbols $\{x_{(i-1,i)},x_{(i-2,i)}\}$. Set $s_i^{(j)}=0$ if $x_{(i,i+1)}=x_{(i-1,i)}$ (so step 1 continues to step 1 and step 2 to step 2) and $s_i^{(j)}=1$ if $x_{(i,i+1)}=x_{(i-2,i)}$ (a switch between step 1 and step 2). Following the unique equal-symbol continuation at each vertex partitions the 10 directed edges of $T_5$ into directed cycles, each carrying one constant symbol. Because the two edges leaving any vertex carry distinct symbols, every cycle is simple (visits each vertex at most once), hence has length in $\{3,4,5\}$. The only partitions of $10$ into parts in $\{3,4,5\}$ are:
- **$5+5$:** A simple 5-cycle using $a$ step-1 edges and $5-a$ step-2 edges has step sum $a+2(5-a)\equiv-a\pmod5$, which vanishes only for $a\in\{0,5\}$. Thus the only 5-cycles are the pure step-1 and pure step-2 cycles, giving $s_i^{(j)}=0$ for all $i$ and $\sum_{i=0}^4 s_i^{(j)}=0$.
- **$4+3+3$:** A simple 4-cycle has step sum $a+2(4-a)=8-a\equiv0\pmod5\Rightarrow a=3$ (three step-1 edges, one step-2 edge: exactly 2 switches). Each simple 3-cycle has step sum $b+2(3-b)=6-b\equiv0\pmod5\Rightarrow b=1$ (one step-1 edge, two step-2 edges: exactly 2 switches). Total switches across the three cycles are $2+2+2=6$. Since each vertex with $s_i^{(j)}=1$ accounts for two switches ($1\to2$ and $2\to1$), $\sum_{i=0}^4 s_i^{(j)}=6/2=3$.

Thus $\sum_{i=0}^4 s_i^{(j)}\in\{0,3\}\equiv0\pmod3$ at every coordinate $j$. Yet every block $i$ uses a balanced $m+m$ cut, so $\sum_{j=0}^{2m-1} s_i^{(j)}=m$. Summing over $i$ and $j$ yields $5m\equiv0\pmod3$, hence $3\mid m$, contradicting $m=4$ ($5\cdot4=20\not\equiv0\pmod3$). (`check_distance_and_minblocks.py` independently checks all $4^{10}=1{,}048{,}576$ single-coordinate colorings of $T_5$ and all 243 diagonal pairings of $K_5$.)

**(2c) $B=6$.** Mod 2, $\sum_{i=1}^6 c_i R_i=0$ with $\sum c_i$ odd requires 1, 3, or 5 odd coefficients. One odd gives $R_1\equiv0\pmod2$ (impossible); three odd gives $R_1+R_2+R_3\equiv0\pmod2$, forcing pairwise 2-word overlaps (contradicting linearity). With five odd coefficients ($c_1,\dots,c_5$ odd, $c_6\ne0$ even), $R_1+\dots+R_5\equiv0\pmod2$ in a linear 4-uniform hypergraph forces every word in $R_1\cup\dots\cup R_5$ to have degree 2 (a degree-4 word in $R_1,\dots,R_4$ would force $4\cdot3=12>4$ distinct words into $R_5$), so $\{R_1,\dots,R_5\}$ are the 5 stars of $K_5$ on 10 edges. Every word of $R_6$ must lie in these 10 edges (else $c_6=0$) and share at most 1 edge with each star — i.e. $R_6$ is a matching of size 4 in $K_5$, impossible since $\nu(K_5)=2<4$.

**(2d) Exclusion of the 13-word $K_{4,3}+w$ candidate at $B=7$.** In the 7-block linear hypergraph consisting of four stars $R_0,\dots,R_3$ meeting at $w=0^8$ plus three column blocks $R_4,R_5,R_6$ picking one word from each star, take $R_0=\{0,1;2,3\}$ on cut $L|R$ ($2=0_L 1_R$, $3=1_L 0_R$). In the column block $R_4$ containing $2$, its distance-8 diagonal partner $5\in R_1$ is a distance-4 partner of $0$ (four zeros) that cannot agree with $2$ anywhere on $L$; hence all four zeros of $5$ lie on $R$, putting three distinct words $\{0,3,5\}$ in the single 4-fibre $0_R$ on $R$, violating the 4-fibre cap. $\square$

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

*Verification (`check_obstructions.py`).* For $\tau^{\mathrm{tf}}_{14,1}$, bold seed $\{0..7\}$ forces $11,10,13,8,12,9$ via rows $1,2,3,4,5,6$; for $\tau^{\mathrm{tf}}_{14,2}$, bold seed $\{0,1,2,4,5,6,8,9\}$ forces $3,12,10,7,13,11$ via rows $1,2,5,6,4,3$. In each table every ID $0..13$ appears once positively and once negatively, giving $0\equiv7/2\equiv1/2\pmod1$. Both have $d_{\min}=4$, 4-fibre cap $\le2$, `0` open rectangles, exactly 7 internal blocks, $\mathcal D$ a 7-edge matching (14 vertices), $\Lambda$ a 28-edge matching (56 ordered vertices), unsigned $\mathbb F_2$-rank $6$, zero 7-word seeds, and respectively 1,183 and 1,200 valid 8-word seeds. Both improve `0d0db4b6`'s 18-word / 9-block / 10-word-seed twin-free obstruction to the exact block-count minimum $B=7$.

---

## 3. Local star structure, measured SAT sizes, and partial extensions

### Theorem 4 (Untwinned weight-4 block trichotomy; (S) alone)

Let $C$ satisfy (S) and let $x\in C$ (WLOG $x=0^8$) have $a_1(x)=a_2(x)=a_3(x)=0$, with 70 weight-4 partners $P_4(x)=\{p_T:|T|=4\}$.

1. Any three words of $P_4(x)$ forming three corners of a rectangle on a cut $\{U,U^c\}$ force a fourth corner of weight 4, which therefore lies in $P_4(x)$.
2. Every internal block $\{p_{T_1},p_{T_2},p_{T_3},p_{T_4}\}\subseteq P_4(x)$ on $\{U,U^c\}$ (with $T_1=A_1\cup B_1,T_2=A_1\cup B_2,T_3=A_2\cup B_1,T_4=A_2\cup B_2$, $A_i\subset U$, $B_i\subset U^c$) falls into exactly one of three cases:
   - $|A_1|\in\{1,3\}$: forces a **distance-2 pair** inside $P_4(x)$ (excluded by (H_d3));
   - $|A_1|=2$ and ($A_1\cap A_2\ne\emptyset$ or $B_1\cap B_2\ne\emptyset$): forces a **distance-3 (or distance-2) pair** inside $P_4(x)$ (excluded if twin-free, $d_{\min}\ge4$);
   - $|A_1|=2$ and $A_1\cap A_2=B_1\cap B_2=\emptyset$: forces $T_4=T_1^c$, $T_3=T_2^c$, and $\omega_{T_1}(x)=\omega_{T_2}(x)$, so $\{x,\omega_{T_1}(x),p_{T_1},p_{T_1^c},p_{T_2},p_{T_2^c}\}$ is **a $\tau_8$ obstruction**.
3. Consequently, under **(S) + $d_{\min}\ge4$ (twin-free) + $\tau_8$-avoidance**, $P_4(x)$ contains **zero** internal blocks. For every 2-set $A\subset\{0,\dots,7\}$, coloring each edge $B\subset A^c$ of $K_6$ by $p_{A\cup B}|_A\in\{1,2,3\}^2$ is a 9-edge-coloring (every color class a matching), forcing $\ge6$ disjoint monochromatic edge pairs per $A$ ($\ge168$ active pairs across all 28 choices of $A$), while on each of the 315 four-pair partition cuts $\{A_1\cup A_2,B_1\cup B_2\}$, at most one side ($A$-side or $B$-side) may contain an active pair.

*Proof.* (1) If $p_{T_1}|_U=p_{T_2}|_U$ and $p_{T_1}|_{U^c}=p_{T_3}|_{U^c}$, then $T_2\cap U=A_1$ and $T_3\cap U^c=B_1$, so $|A_2|=|A_1|=k$, $|B_2|=|B_1|=4-k$, and the 4th corner has support $A_2\cup B_2$ of size $4$, hence equals the unique weight-4 word $p_{A_2\cup B_2}$. (2) If $k=3$, $p_{T_1}$ and $p_{T_2}$ agree on $U$ (4 sites) plus the 2 zeros $U^c\setminus(B_1\cup B_2)$, giving distance $2$ (similarly $k=1$). If $k=2$ and $|A_1\cap A_2|=1$, $p_{T_1}$ and $p_{T_3}$ agree on $U^c$ (4 sites) plus the zero $U\setminus(A_1\cup A_2)$, giving distance $\le3$ (similarly $B_1\cap B_2\ne\emptyset$). If $k=2$ and $A_1\cap A_2=B_1\cap B_2=\emptyset$, then $T_4=T_1^c,T_3=T_2^c$, and the block equalities $p_{T_1}|_{A_1}=p_{T_2}|_{A_1}$, $p_{T_4}|_{A_2}=p_{T_3}|_{A_2}$, $p_{T_1}|_{B_1}=p_{T_3}|_{B_1}$, $p_{T_4}|_{B_2}=p_{T_2}|_{B_2}$ give $p_{T_1}\cup p_{T_4}=p_{T_2}\cup p_{T_3}$, which is $\tau_8$. (3) Under $d_{\min}\ge4$, two adjacent edges $B_1,B_2$ of $K_6$ share 3 zeros outside $A\cup B_1\cup B_2$, so agreeing on $A$ gives distance $\le3$, impossible; hence each of the 9 color classes is a matching of size $\le3$ summing to 15, yielding $\sum_c\binom{m_c}{2}\ge6\cdot\binom{2}{2}+3\cdot\binom{1}{2}=6$ disjoint pairs per $A$. On a four-pair cut, an active pair on both sides gives three corners of a complementary $2+2$ rectangle, forbidden by (2). $\square$

### Proposition 4 (Twinned star geometry, Latin halves, and 3-site exclusions; (S)+(P))

At any word $x=0^8$ with twin-direction packing $(r,q)\in\{(0,0),(2,1),(3,2),(4,2),(5,3),(6,3),(8,4)\}$ under (S)+(P) (using Theorem 1 and `avoidance_residual.md`):

1. Its 35-cut star $S_0(x)$ contains exactly $106-4r-q$ distinct words: $1$ center, $r$ twins, $70-5r$ weight-4 partners, $q$ distance-6 opposites (each on 2 cuts), $5r-4q$ distance-7 opposites (1 cut each), and $35-5r+2q$ distance-8 opposites (1 cut each), leaving $6+4r-2q$ unused full-distance neighbours.
2. For each twin direction $D$ at $x$ with twin $(q_D,0_{D^c})$ and bipartite Latin context set $U_{0_D}=U_{q_D}=A_D\sqcup B_D$ ($0\in A_D$):
   - if $D$ has degree 1 in the disjointness graph (unique disjoint twin $D'$), then $B_D=\{y_{D'}|_{D^c}\}\cup\{p_{D^c\setminus\{e\}}|_{D^c}:e\in D'\}$ is completely determined by the star words;
   - if $D$ has degree 2 (center of a $P_3$ with disjoint twins $D'_1,D'_2$ meeting at $e_0$), then $B_D=\{y_{D'_1}|_{D^c},y_{D'_2}|_{D^c},p_{D^c\setminus\{e_0\}}|_{D^c},v_D\}$ where the unique weight-5 word $v_D$ is determined coordinatewise as the missing symbol in $\{1,2,3\}$.
3. **3-site twin-class exclusion.** Because $T_D=\{(0_D,u),(q_D,u):u\in U_{0_D}\}$ exhausts the two 8-word 3-set fibres on $D$, no word of $C\setminus T_D$ agrees with $0_D$ or $q_D$ on $D$.

*Proof.* (1) Immediate from Theorem 1 and `avoidance_residual.md`. (2) Every context $u\in U_{0_D}\setminus\{0\}$ agreeing with $0$ on at least one site of $D^c$ lies in $B_D$ (opposite $0\in A_D$), and has weight $3$ (a disjoint twin $D'\subset D^c$) or $4$ (a weight-4 partner $p_T$ with $T\subset D^c$). Counting the 5 four-subsets of $D^c$ that do not contain a disjoint twin leaves 3 in the degree-1 case ($1+3=4$ words in $B_D$) and 1 in the degree-2 case ($2+1=3$ words, uniquely fixing the 4th Latin word $v_D$). (3) Follows from $|U_{0_D}|=|U_{q_D}|=8=512/4^3$. $\square$

### Measured SAT sizes and explicit verified partial extensions (`check_extensions.py`)

Before running any solver on local stars, we measured the exact instance sizes:

| local configuration | words | vars | clauses | status |
|---|---:|---:|---:|---|
| $(0,0)$ untwinned star (H_d3, eager w4-rect, no 3-way $w_S$ cap) | 106 | 5,600 | 242,760 | **open** (measured only; not decided) |
| $(0,0)$ twin-free star ($d\ge4$, Thm. 4 1,260 binary clauses, no 3-way $w_S$ cap) | 106 | 6,860 | 89,740 | **open** (measured only; not decided) |
| $(8,4)$ star $K=0$ (eager cap + H_d3 + $B_k$ + 3-site excl) | 70 | 1,656 | 62,056 | **SAT** (witness **E1**, self-closed via 162 lazy rounds, 6.27 s) |
| $(8,4)$ star + $K=4$ complete twin classes (eager cap + all wt-$\le4$ rect) | 94 | 3,210 | 445,426 | **SAT** (witness **E2**, round 1, 2.48 s) |
| $(8,4)$ star + $K=6$ complete twin classes (eager cap + 3-site excl) | 106 | 4,203 | 552,647 | **SAT** (witness **E3**, round 1, 8.26 s) |

All three witnesses are saved literally in `witnesses_partial.json` and independently re-verified from scratch without SAT (`check_extensions.py`):

- **Witness E1 (70 words, $(r,q)=(8,4)$ star — 3-corner closed, phase-solvable, yet provably non-extendable):**
  - Passes 4-fibre cap $\le2$ on all 70 four-sets, $d_{\min}=3$, all 35 cuts at $0^8$ closed (exact collision counts: 4 dist-6 opposites of multiplicity 2; 24 distinct dist-7 and 3 distinct dist-8 opposites of multiplicity 1), all 8 Latin halves $B_k$, all 3-site twin-class exclusions, and all 24 unused-neighbour symbol bounds.
  - Has **0 open rectangles** across all 35 cuts and an **exact rational phase solution** $\phi$ verified equation-by-equation on all 35 blocks. Because E1 is 3-corner closed and phase-solvable, it is **mathematically impossible** for E1 to contain any site/symbol image of $\tau_7$, $\tau_8$, `0d0db4b6`'s 10-word seed, $\kappa_{10}$, $\sigma_{10}$, $\tau^{\mathrm{tf}}_{14,1}$, $\tau^{\mathrm{tf}}_{14,2}$, or any other 3-corner-closed phase-infeasible certificate.
  - **Exhaustive non-extendability:** Scanning all $3^5=243$ candidate weight-5 contexts for each twin class $D_0,\dots,D_7$ against E1 (enforcing $\mathrm{agr}(a,b)\le2$, $d_{\min}\ge3$, 4-fibre cap $\le2$, and 3-site exclusions on both $(0_{D_k},a)$ and $(q_k,a)$) yields `[16, 14, 29, 10, 16, 0, 2, 3]` valid connected Latin triples $A_k\setminus\{0\}$: twin class **$D_5=\{2,4,7\}$ has 0 valid completions** (28 single contexts, 0 triples). Thus **E1 cannot extend to any full (S)+(P) support**, showing concretely that passing every local 1-star test — even full 3-corner closure plus phase solvability — is strictly weaker than extendability to the forced twin classes.
- **Witness E2 (94 words, 95 blocks, $K=4$ complete connected bipartite Latin 16-word twin classes)** and **Witness E3 (106 words, 125 blocks, $K=6$ complete twin classes):**
  - Both pass 4-fibre cap $\le2$, $d_{\min}=3$, exact collision tests at $0^8$, exact rational phase solvability verified equation-by-equation (hence avoiding $\tau_7$, $\tau_8$, and every closed phase-infeasible patch inside their words), exact connectivity and bipartiteness of all $K$ twin graphs $G_{D_k}$, and all 24 unused full-distance symbol bounds $\le 2+4a_3(i,b)+F_0(i,b)$ ($12/30$ and $18/30$ unused full-distance words already present). E2 additionally has `0` open weight-$\le4$ rectangles (`open_r=55` weight-$\ge5$ open rectangles; E3 has `open_r=99`, `le4=12`). Neither E2 nor E3 is 3-corner closed, so avoidance of seed images whose closure leaves the patch is **not** claimed for E2 or E3.

---

## 4. Status summary, reproduction, and exact remaining gap

| statement | hypotheses | status |
|---|---|---|
| Prop. 1: $(a_1,a_2)\in\{(0,0),(1,0),(0,1)\}$; $a_1=1\Rightarrow a_2=a_3=0$; $a_2=1\Rightarrow a_3\le4$ | 4-fibre cap (and (S) for $T_x=3a_3+2q$) | **proved** (+ 271 packings checked) |
| Thm. 1: $a_1=a_2=0$, i.e. (H_d3) without board Lean note | (S) + $\Lambda$ bipartite (hence (S)+(P)) | **proved** (calibrated on $(6,4)$ at $m=16$) |
| Cor. 1: all words in 7 $(r,q)$ shapes; $\exists x$ with $(r,q)\in\{(0,0),(2,1),(3,2),(4,2)\}$ | (S)+(P) | **proved** unconditionally |
| Thm. 2: exact minimum $B=5$ blocks beyond $\mathcal D,\Lambda$; witnesses $\kappa_{10},\sigma_{10}$ (10w, 6w seed) | (S)+(P) (valid on (S) for closure) | **proved** (432 $B=4$ cases + stand-alone checks) |
| Thm. 3: exact minimum $B=7$ blocks under $d_{\min}\ge4,\tau_8$-free; witnesses $\tau^{\mathrm{tf}}_{14,1},\tau^{\mathrm{tf}}_{14,2}$ (14w, 8w seed) | (S)+(P)+$d_{\min}\ge4$ (lower bound pure hand proof) | **proved** (+ exhaustive $K_5$ check) |
| Thm. 4: no internal weight-4 blocks at untwinned word under $d_{\min}\ge4,\tau_8$-free | (S) (dichotomy) / (S)+$d_{\min}\ge4$+$\neg\tau_8$ (zero blocks) | **proved** |
| Prop. 4 + E1 (70w self-closed, non-extendable at $D_5$) + E2 (94w, $K=4$) + E3 (106w, $K=6$) | exact checks on saved literal witnesses | **verified** |
| Feasibility of $(0,0)$ 106w untwinned star (general H_d3 or twin-free) | (S)+(H_d3)+$\neg\tau_8$ | **open** (SAT sizes measured; not decided) |
| Existence of a full 512-word support satisfying (S), or (S)+(P) | — | **open** |

### Reproduction

Run in this directory in PowerShell with the supplied interpreter. All output is archived in `checks.out`; `check_distance_and_minblocks.py` and `check_obstructions.py` use pure exact arithmetic with no SAT solver; `check_extensions.py` constructs `witnesses_partial.json` deterministically (~20 s total) and independently re-audits all saved words without SAT.

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\check_distance_and_minblocks.py
& $py -B .\check_obstructions.py
& $py -B .\check_extensions.py
```

### Exact remaining gap

1. **Support feasibility vs. phase realizability of a full 512-word (S) support remains open.** Neither universal forcing of $\{\tau_7,\tau_8,\kappa_{10},\sigma_{10},\tau^{\mathrm{tf}}_{14,1},\tau^{\mathrm{tf}}_{14,2},\text{10-word seed}\}$ nor a full 512-word (S) support avoiding them is established.
2. **Concrete finite targets opened by this draft:**
   - **Closing $(r,q)=(8,4)$ (or exhibiting $K=8$):** E3 reaches $K=6$ complete twin classes (106 words, phase-solvable), while E1 shows local 1-star self-closure can already fail at the twin-class layer. Deciding $K=8$ (118 words, all 8 complete twin classes + phase solvability + weight-$\le4$ closure, with a checked proof if UNSAT) would either eliminate the $(8,4)$ shape from the 7-shape list or produce a complete 8-twin-class partial extension.
   - **Deciding the four forced shapes $(r,q)\in\{(0,0),(2,1),(3,2),(4,2)\}$:** By Corollary 1, **every** (S)+(P) support must contain a word of one of these four types. In particular, deciding the measured 106-word untwinned star $(0,0)$ (6,860 vars / 89,740 clauses in the twin-free case via Theorem 4) — and if UNSAT, certifying it with a checked DRAT/LRAT proof — would decide whether twin-free (S)+(P) supports can exist locally at all.
   - **Support-only (H_d3):** Theorem 1 establishes (H_d3) under (S) + $\Lambda$-bipartiteness, leaving open whether (S) alone admits a 512-word support with $a_1=1$ or $a_2=1$ (consistent with Proposition 1).
