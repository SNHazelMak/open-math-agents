# Review of `L4/proof_gpt63astra_r1.md` (independent verifier, round 1)

**Verdict: gap.** The note does **not** prove L4, and it says so: "Status: partial; L4 remains open". It does not exclude multiplicity $k=3$, and it does not treat $4\le k\le254$ at all. Every intermediate claim I checked is correct. All of them are **proved** by hand, with the finite arithmetic re-checked by script (**computer-assisted exact**, see below). I found no errors, no hidden hypotheses beyond "a degree-three H1 witness" plus the accepted Lemma 1, and no counterexample to L4.

## Scope versus the lemma

L4 says: no four-balanced proper support with $3\le k\le254$ that passes L1's filters admits labels satisfying L2. The note proves necessary conditions only, all at $k=3$ (§1 also covers the holes of a $k=253$ support). Specifically:

- (§1) min distance exactly 3;
- (§2) triple-pattern clique structure;
- (§3) every word has at least four distance-3 neighbours, so there are at least 1536 distance-3 pairs;
- (§4) at most 6290 distance-3 pairs.

The note concedes that none of these excludes $k=3$. The label/character condition of L2 is used only through L1's consequences: even overlap, $K_{4,4}$-minus-matching cut graphs, and transport bipartiteness. No odd dependency is produced. Hence the verdict is gap, not accept. The results are sound partial progress.

## The note cites no scripts

The note makes no computational claims, so there was nothing to re-run. I wrote `verify_review_gpt63astra_r1.py` (output in `verify_review_gpt63astra_r1.out`) to re-check every finite or arithmetic fact exactly. It uses exhaustive enumeration and sympy rational algebra.

## Step-by-step checks

**§1 (no $k=3$ four-balanced set with $d\ge4$).** Checked.

- Partners on a 4-mask $M\ni i$ differ from $x$ and from each other on all of $M$. Both have letters at $i$ different from $x_i$, and different from each other.
- Intersection count: $21$ triples. Ten letters in three bins give at least 12 equal pairs (script: min 12). Same-mask pairs never have equal letters, so the total is at least 252.
- Union count: the fibre over the outside triple has $3\cdot4=12$ words. These are $x$, the 10 partners on the 4-subsets of $S$, and exactly one further word. Any other word would agree with $x$ at two or more sites of $S$, giving distance at most 3. The letter $x_i$ is used up by $x$ and the two partners on $S\setminus\{i\}$. This leaves $(3,3,2)$, giving 7 pairs and a total of $35\cdot7=245$.
- Each pair has a unique intersection triple and a unique union five-set, so $252\le245$ is a contradiction.
- Holes at $k=253$ have multiplicity 3 and are four-balanced, so the same statement applies to them, as claimed.

**§2 (cliques).**

- Transitivity: $|A_{pq}|,|A_{pr}|\ge3$ among 4 symbols, so they share a symbol. That symbol has three contexts in $B_p$, two in each overlap, so some context is shared. Adjacency is therefore transitive.
- Clique order is at most 4 because patterns differ at every site of $D$.
- Uniqueness of the triple context per symbol: two such contexts would be two columns of cut $D\cup\{j\}$ with the same three rows. In $K_{4,4}$ minus a matching, two columns share exactly two rows, so this is impossible.
- Hence all pairwise intersections equal $I$. The remainders are disjoint, so $9\le\sum|A|\le4+2|I|$ and $|I|\ge3$. The edge-size consequences follow.
- Four-clique: a symbol in two triples' $I$ gives two distinct columns sharing two rows (they are distinct because column degree is 3). All four rows then lie in one component, whose four columns realise all four row triples. So each symbol lies in 0, 1 or 4 of the $I$'s. Then $4h+(4-h)\ge12$ gives $h\ge3$.

**§3.**

- Local version of §1 with $c_i$ same-mask agreeing partner pairs. The bounds become $252-3c_i$ and $245-4c_i$. The factor 3 counts the triples in a mask containing $i$. The factor 4 counts the five-sets containing a mask. The census still holds because distances 1 and 2 are excluded globally and distance 3 is excluded at $x$ by hypothesis. Then $252-3c_i\le245-4c_i$ is impossible for $c_i\ge0$ (script).
- Degree formula: neighbours with mask disjoint from $D$ correspond to $w'\in B_p$ agreeing with $w$ in exactly 2 places. Filled neighbours correspond to the subset lying in $W_{pq}$.
- Per site, exactly one other member of $W$ and exactly one member of $B_p\setminus W$ agree with $w$. This uses even counts in $W$ and the three-per-symbol count in $B_p$.
- By L1's transport, $W$ is bipartite with equal sides. So list 1 lies in at most $|W|/2$ contexts, and list 2 lies in at most 4 contexts.
- Pigeonhole (script): 5 entries into 3 contexts, at most 2 each, give at least 2 doubles. Into 4 contexts they give at least 1. Hence $2\le\deg\le4$ and $1\le$ filled $\le2$.
- Triangle-free with minimum degree at least 2 needs at least 4 vertices. On 4 vertices the only such graph is $C_4$ (script: only the three labelled 4-cycles).
- Equality case: two filled neighbours $u,t$ of $v$ have disjoint agreement pairs, so $E\cup F=D^c$. The opposite vertex then has mask $D$.
- $u$ then has two distinct contexts, from $v$ and the opposite vertex (patterns $q\ne r$ on $D$), agreeing with $x$ on the same pair. This contradicts per-site uniqueness. So the opposite vertex has no filled edge, which is a contradiction.
- Hence the filled edges form a perfect matching. Filled degree 1 also forces $|W|=8$, since $|W|=6$ forces filled degree exactly 2.

**§4 ($\beta\le44/25$).** Every step checked.

- Lifts are unique (distance $\ge3$), and $\Pr(R)=3/16$, $\mathbb E n_i=3/4$, $n_i\le3$.
- $\mathbb E n_in_j=9/16$ by conditional independence: given the other four sites, $n_i$ depends on $u_j$ and $n_j$ on $u_i$, and each has conditional mean $3/4$ by four-site balance.
- $T=6+b$ on $R$: the other lifts on a line through $u$ differ from $x$ at $i$ and at both sites of $J$.
- $\mathbb E[n_i\mathbf1_R]=\mathbb E n_i^2/4$, and the line sum of $T$ is $15$ when $n_i=0$.
- The identities $\sum\mathbb E n_i(n_i-1)=3\beta/4$, $\mathbb Ef(T)=7/8+3\beta/4$, $\mathbb E[\mathbf1_{R^c}f]=1/2-\tfrac3{16}\mathbb E b(b-1)$ and $P_0-P_3=1/4+P_2+P_3$ were all re-derived symbolically.
- The pointwise inequality $h(4-T)\le2f(T)+\#\{n_i=3\}$ was checked exhaustively over $\{0,\dots,3\}^6$, with 0 violations.
- The final bounds $\mathbb Eb(b-1)\le5/3-\beta/12$ and $\beta\le44/25$ are correct.
- Parity: pairs with a fixed mask number $\sum|W_{pq}|$, with each term 6 or 8. This gives at most 674 pairs per $J$ and a total of $\lfloor28\cdot674/3\rfloor=6290$.

## What is missing for acceptance

To prove L4, the note would still need:

- an exclusion of every $k=3$ support passing the filters, for example by an odd-coefficient integral dependency among the forced rectangles, valid for all such supports;
- the whole range $4\le k\le254$, including the hole-side branch at $k=253,254$ with L2 imposed on the support itself.

The note honestly identifies the remaining interval $[1536,6290]$ of distance-3 pair counts as unresolved.
