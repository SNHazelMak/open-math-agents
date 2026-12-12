# Residual full-distance graph after the six-word exclusions

This is a follow-up to `draft_1.md`, not a proof of existence or nonexistence. The corrected census used throughout is **11 unmarked six-word diagonal-triangle types, nine violating the fibre cap**. The seven-active-site obstruction has six internal distance-three pairs. As in the draft, (S) specifies exact four-fibres and square blocks, (P) is the phase system, and (H_d3) is a separate minimum-distance hypothesis.

## An exact local criterion and count using (S) alone

Fix a word $x$. Write $a_d$ for its number of neighbours at distance $d$, and $a_d(i,b)$ for the subset with $i$-symbol $b\ne x_i$. On a cut, call a side *short* if the partner obtained by varying that side differs from $x$ in fewer than four sites. Let $B_x$ count short sides (out of 70), and $T_x$ count cuts with two short sides (out of 35). Then

$$B_x=35a_1+15a_2+5a_3,\qquad a_8=41-15a_1-5a_2-a_3.$$

Indeed, the partner of $x$ varying a four-set $V$ is unique, and a neighbour with difference set $D$ is that partner exactly when $D\subseteq V$. For the second equality, truncated inclusion–exclusion on at most four agreements has value
$512(1-8/4+28/4^2-56/4^3+70/4^4)=76$ by the OA property. For a word with $j>0$ agreements with $x$, its contribution was $\binom{j-1}{4}$, by the alternating binomial identity (zero if $1\le j\le4$). Subtracting these terms, including $35$ for $x$ itself, gives $a_8$.

For each full-distance word $y$, let $m_x(y)$ count the cuts with opposite $y$ at $x$. Then:

- A seven-distance opposite always comes from a split of its active sites into sizes three and four. Each split fixes its unique cut, so a repeated opposite at distance seven is equivalent to a $\tau_7$ witness on that pair.
- For a full-distance opposite, each incident edge in the diagonal graph fixes its cut. If $m_x(y)\ge3$, the pair $\{x,y\}$ and three neighbours in its full-box parity class produce a $\tau_8$: the neighbours cannot be mutually nonadjacent, since a full-box parity class is a complete graph minus a matching (`draft_1.md`, Prop. 1).
- If $m_x(y)=2$, it gives a $\tau_8$ **on that pair** exactly when the two other diagonal pairs are adjacent. This can be tested without locating their opposite corners anew: choose a four-set $V$ and $W$ on the two cuts and take the partner of $x$ varying $V$ and $W$. They differ on $V\triangle W$ as they both use the $x,y$ box symbols. The two other diagonal pairs are adjacent exactly when $|V\cap W|=2$; otherwise the two pairs yield internal distance two. These tests over all $x,y$ are equivalent to the absence of both types, with no distance hypothesis.

A full-distance word $y$ is *unused* at $x$ if $m_x(y)=0$. The pairs $\{x,y\}$ so defined form an undirected graph: if $y$ is opposite $x$ on a cut, then $x$ is opposite $y$ on that cut. Set $\rho_x=\sum_y\max(m_x(y)-1,0)$ over full-distance words. If both configurations are absent, this simply counts the full-distance words with $m_x(y)=2$. Of the 35 cut slots at $x$, $35-B_x+T_x$ are full-distance, and $\rho_x$ of them repeat an already-counted opposite. The unused graph has degree

$$6+20a_1+10a_2+4a_3-T_x+\rho_x.$$

There is also a symbol-by-symbol count. Let $F_x(i,b)$ count distance-four partners with symbol $b$ at $i$ whose opposite side on their unique cut is short. Let $\rho_x(i,b)$ be the part of $\rho_x$ from full-distance opposites with symbol $b$ at $i$. Then the unused graph contains exactly

$$2+20a_1(i,b)+10a_2(i,b)+4a_3(i,b)+F_x(i,b)+\rho_x(i,b)$$

such neighbours. To see this, truncate inclusion–exclusion at order three on the seven other sites, with the $i$-symbol fixed to $b$. The OA contribution is $128-7\cdot32+21\cdot8-35\cdot2=2$. A word with $j>0$ agreements on the other sites contributes $-\binom{j-1}{3}$ instead of zero. Here $j=8-d$; the correction is $20,10,4,1$ for $d=1,2,3,4$. From this full-distance count subtract the actual distinct opposites with symbol $b$ at $i$. The number of slots with that symbol is $a_4(i,b)-F_x(i,b)$, since on a full-distance cut exactly one side varies $i$. Duplications among the slots account for the final $\rho_x(i,b)$ term. Thus the baseline of two unused neighbours per differing symbol holds **at every word** under (S) alone.

## Exact residual directions conditional on (H_d3)

Let $r=a_3$ and $q$ be the number of unordered disjoint pairs of three-site difference sets at $x$. Distinct distance-three neighbours give distinct sets, and two such sets intersect in at most one site: otherwise all three words agree on a four-set. Each short side contains exactly one of the $r$ directions, with five containing sides per direction. Two disjoint directions give two cuts with two short sides, assigning the two unused sites oppositely; no other cut has two short sides. Those two cuts force the *same* distance-six opposite and the same block. A second pair of disjoint directions giving that same opposite would put three intact pairs in its six-active-site box, contradicting the fibre cap. At distance seven or eight, avoidance and (H_d3) give no repeats, so $\rho_x=0$. The distinct opposites in the three distances and the unused full-distance degree are thus

| Quantity | Count |
|---|---:|
| Distance-six opposites | $q$ |
| Distance-seven opposites | $5r-4q$ |
| Distance-eight opposites | $35-5r+2q$ |
| Unused full-distance neighbours | $6+4r-2q$ |

This is support-only **after imposing** (H_d3). It specializes to the six balanced unused neighbours of `draft_1.md` at an untwinned word.

### Extra restriction if (P) holds as well

On the three-site directions at $x$, join two if disjoint. The reviewed twin cascade shows there are no isolated vertices (unless there are no twins) under (S)+(P)+(H_d3). The only possible nonempty shapes are:

- a matching with one to four edges;
- a three-vertex path, with or without one separate edge.

To prove this, observe that a direction's neighbours lie inside its five-site complement. Three triples there, with pairwise intersection at most one, would have union of size at least six. Thus the graph has maximum degree two. Three disjoint triples cannot fit on eight sites, so triangles are impossible. A four-vertex path $A-B-C-D$ is also impossible: $A$ and $C$ meet in one site and fill $B^c$. The only positions outside $B\cup C$ are the two sites of $A\setminus C$. Since $D$ avoids $C$ and takes at most one from $B$, it must take both, contradicting $|A\cap D|\le1$. It remains to consider a three-vertex path. Let the middle direction be $B$ and the leaves share site $p$; the rest of their sites are disjoint pairs $L,R$. Any additional direction avoids $p$ and takes exactly one site each from $B,L,R$. It can be disjoint from at most one further such direction: two candidates disjoint from it would have the same two sites in $L,R$, against the packing constraint. Moreover two separate extra edges would have to occupy the two complementary pairs of the binary choices in $L\times R$. Any vertex of one edge then shares exactly one $L$ or $R$ site with every vertex of the other, so they must use disjoint symbol choices in $B$. Each edge needs two choices in $B$, which has only three sites. This proves the list; $r\le8$ since each site belongs to at most three directions by the intersection bound.

The resulting local pairs $(r,q)$ are $(0,0),(2,1),(3,2),(4,2),(5,3),(6,3),(8,4)$. In particular one or seven twins at a word is impossible **under these phase and distance hypotheses**, not under (S) alone. `review_1_checks.py` independently enumerates all 231,577 labelled direction packings and confirms the list after discarding packings with isolated vertices. This counts abstract direction sets, not support extensions.

**Remaining case.** The exact support-only residual is a full set satisfying (S) and the two collision tests above. It must have the unused graph and the symbol counts shown here; no incompatibility with the OA conditions has been proved. A phase-feasible survivor must additionally avoid the ten-word seed and pass the complete phase system; under the separate (H_d3) hypothesis its local twin directions obey the displayed restriction. Neither a full support avoiding both types nor a proof that none exists is supplied. No SAT instance was built or solved and no SDP was used.
