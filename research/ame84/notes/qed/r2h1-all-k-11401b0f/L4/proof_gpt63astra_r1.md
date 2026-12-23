# L4, round 1: the distance-three branch at multiplicity three

**Status: partial; L4 remains open.** The results below are **proved** (pure counting, no numerical or computer-assisted claims). I use Lemmas 1 and 2 of [the plan](../plan.md) only where explicitly indicated. The target is `def H1` in the [published Lean reduction](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean), not general AME existence.

## 1. A distance-four obstruction from balance alone (proved)

There is **no** four-balanced subset of $Q^8$, $|Q|=4$, of multiplicity three and minimum distance at least four. Consequently an H1 support of degree three would have minimum distance **exactly** three by Lemma 1. The balance obstruction also applies to the holes at degree 253, without any character on the holes.

Suppose otherwise. Fix a root word $x$ and a site $i$. For each four-set $M$ containing $i$, fixing the complement of $M$ to $x$ gives exactly two other words. Call them the partners on $M$. They differ from $x$ on all of $M$, and from one another on all of $M$, by the distance assumption. In particular their two letters at $i$ are distinct and both differ from $x_i$.

Count unordered pairs of partners with equal letters at $i$ whose masks intersect in exactly three sites.

* By intersection: for each of the $\binom72=21$ triples containing $i$, the five extending masks give ten partner letters in three bins. The number of equal pairs is at least $\binom42+2\binom32=12$, attained at $(4,3,3)$ (moving a unit from a bin at least two larger than another decreases the sum of binomial coefficients). No such pair comes from a single mask. Total at least $252$.
* By union: for each of the $\binom74=35$ five-sets $S$ containing $i$, fixing the outside triple to $x$ gives twelve words, by summing four-balance. Besides $x$ and the ten partners on four-subsets of $S$, there is just one word left. It must differ everywhere on $S$, since all words with at least one further agreement have already been listed. Each letter at $i$ occurs three times in the fibre. Removing $x$, the two partners on $S\setminus\{i\}$ and the last word leaves counts $(3,3,2)$ on the three non-root letters. This gives exactly $2\binom32+\binom22=7$ pairs. Total $245$.

Each counted pair has a unique intersection and union, giving a contradiction. This is the multiplicity-three analogue of the intersection/union count in the [first degree-two notebook](../../../../teams/eac9d50a-ca2e-46cc-8cc7-a0aea05ea898/k2-eight/notebook.md); the degree-two split and special-site conclusions are not used.

## 2. Triple-pattern components (proved)

In the rest of the note assume a degree-three witness. For a fixed triple $D$ of sites write $B_p$ for the twelve five-site contexts of the words with pattern $p\in Q^D$. Each letter at each context site occurs three times in $B_p$. Put $W_{pq}=B_p\cap B_q$, and join distinct patterns if this is nonempty. The following statements apply separately to each of the 56 choices of $D$.

1. The pattern graph is a union of cliques of orders at most four. In each clique, distinct patterns differ on all three sites.
2. In a triangle $p,q,r$ the triple intersection has size three or four, and its members are pairwise different in every coordinate. If it has size four all three edges have overlap eight. If it has size three at most one edge has overlap eight, and the other edges have overlap six.
3. A four-clique contains a common core of at least three symbols **at each context site**: for every such symbol all four triples of patterns have a triple-intersection context with that symbol. No single context itself belongs to four patterns.

Here are the details. By the distance bound, patterns with a common context differ everywhere on $D$. For an edge $pq$, Lemma 1 gives $|W_{pq}|=6$ or $8$, with each symbol used either zero or twice at each site (the nonzero common-column counts for rows $(p,a),(q,a)$ are two). Fix a context site $j$ and let $A_{pq}$ denote the set of symbols used there by $W_{pq}$; its size is three or four. If $pq,pr$ are edges then each symbol in $A_{pq}\cap A_{pr}$ has two occurrences in each overlap inside the three available words of $B_p$. Thus at least one context is common to $p,q,r$, proving transitivity of adjacency on distinct vertices. This proves 1, including the order bound by injectivity at any site of $D$.

In fact for each such symbol there is exactly one common context: two would give two columns of the cut $D\cup\{j\}$ with the same three incident rows, impossible by the cut graph of Lemma 1. Thus the three pairwise intersections among $A_{pq},A_{pr},A_{qr}$ are all the same set $I$ of symbols of triple contexts. The three remainders outside $I$ are disjoint, so

$$
9\le |A_{pq}|+|A_{pr}|+|A_{qr}|\le 4+2|I|.
$$

This proves 2 because $|I|$ is exactly the number of triple contexts and $j$ was arbitrary.

For a four-clique, fix $j$ again. A symbol belonging to two different triples' sets $I$ puts all four corresponding rows in the same cut component: the two columns have two common rows. The component is $K_{4,4}$ minus a matching, so each of the four row triples has its own column, all at that same symbol of $j$. If $h$ symbols occur in every triple's $I$, the four sets therefore have total size at most $4h+(4-h)$ and at least twelve, giving $h\ge3$. Four patterns cannot share a context since a column has degree three. This proves 3.

## 3. Every word has at least four distance-three neighbours (proved)

First, the counting argument of §1 actually prevents **any individual root** $x$ from having no distance-three neighbour when the global minimum distance is at least three. Under that local hypothesis the same partner masks and the same five-set census hold. The two partners on $M$ may now agree at $i$. Write $c_i$ for the number of such masks containing $i$. Subtracting the pairs from the same mask changes the intersection lower bound to $252-3c_i$ (three triples containing $i$ per mask), and the union count to $245-4c_i$ (four five-sets per mask). Thus $252-3c_i\le245-4c_i$, impossible.

Now let $G_x$ have as vertices the distance-three neighbours of $x$, with their three-site difference masks as labels. Two vertices are adjacent when their masks are disjoint. This is a simple triangle-free graph since nine sites are unavailable. Call an edge **filled** if the word obtained by making both changes to $x$ also lies in the support; membership is independent of the order of the two disjoint changes.

Fix a vertex $v$ with mask $D$. Write $x=(p,w)$, $v=(q,w)$ on $D$ and its complement, and $W=W_{pq}$. The degree of $v$ in $G_x$ is exactly the number of contexts in $B_p\setminus\{w\}$ agreeing with $w$ on two sites, and its filled degree counts just those in $W$. Indeed, a neighbour of $x$ with mask disjoint from $D$ retains $p$ and differs from $w$ in exactly three places. Distinct contexts in $B_p$ agree at most twice. For each of the five context sites there is exactly one other member of $W$ agreeing with $w$ there, and exactly one member of $B_p\setminus W$ agreeing there. Each of these two lists of five therefore contributes at most two double agreements.

By the transport argument of Lemma 1, the graph on $W$ joining contexts agreeing in any coordinate is bipartite with equal sides. To recall why, the two contexts using a given symbol are the unique common columns of a row pair, so their signed pattern differences have difference of character value one. Summing around a closed walk forces even length, and each coordinate's perfect matching balances the sides. Thus the first list uses at most $|W|/2$ distinct contexts. If $|W|=6$ it gives exactly two double agreements. If $|W|=8$ it gives at least one, and the second list also gives at least one since $|B_p\setminus W|=4$. In particular

$$
2\le \deg_{G_x}(v)\le4,\qquad
1\le \deg_{\rm filled}(v)\le2.
$$

The nonempty triangle-free graph $G_x$ must have at least four vertices: with fewer, minimum degree two could only give a triangle. Thus the degree-three support would have at least $768\cdot4/2=1536$ unordered distance-three pairs.

**Equality case.** If $G_x$ has four vertices, it must be a four-cycle (the two neighbours of any vertex are nonadjacent and both must be joined to the remaining vertex). In fact the filled edges are a perfect matching, and all four overlaps at $x$ have size eight. To see this, suppose a vertex $v$ has two filled neighbours $u,t$. Their masks $E,F$ differ: the two associated contexts in $W$ each agree twice with $w$, and the two agreement pairs are disjoint by uniqueness at each site. Thus $E\cup F$ is the entire five-site complement of $D$. The vertex opposite $v$ in the cycle has to have mask $D$ as well. Neither $u$ nor $t$ can have two filled edges, since that would give two distinct agreeing contexts in its own overlap with *the same* pair of agreement sites (the complement of its mask and $D$). Hence the opposite vertex has no filled edge, a contradiction. Each vertex therefore has exactly one filled edge and cannot have overlap six.

## 4. A six-site upper bound (proved)

This section uses **only** four-balance of multiplicity three and minimum distance at least three. Fix a pair $J$ of sites and let $U$ be the other six. For a word $x$ let $b(x)$ count its distance-three neighbours whose difference masks contain $J$. Write $\beta$ for the mean of $b$ over support words. Then $\beta\le 44/25$ for every $J$.

Take a uniformly random six-tuple $u$ on $U$. Let $R$ be the event that it lifts to a support word; this lift is unique by distance, so $\Pr(R)=768/4096=3/16$. For $i\in U$, let $n_i$ count lifts of the five-face obtained by omitting $i$. It is also the number of occupied points on the four-point line through $u$ in direction $i$. Write $T=\sum_i n_i$, $h=\#\{i:n_i=0\}$ and $P_{i,r}=\Pr(n_i=r)$. The $n_i$ are at most three by balance and have mean $3/4$. For distinct $i,j$, conditional on the other four sites, $n_i,n_j$ depend on different independent letters and each still has mean $3/4$. Hence $\mathbb E(n_i n_j)=9/16$.

On $R$ we have $T=6+b(x)$, since every other lift on a line differs in the full three available sites. Also $\mathbb E[n_i\mathbf1_R]=\mathbb E[n_i^2]/4$ by averaging along each line, whence

$$
\sum_i\mathbb E[n_i(n_i-1)]=\tfrac34\beta.
$$

For $f(t)=(t-4)(t-5)$ this gives

$$
\mathbb E f(T)=\tfrac78+\tfrac34\beta,\qquad
\mathbb E[\mathbf1_{R^c} f(T)]
=\tfrac12-\tfrac3{16}\mathbb E_x[b(x)(b(x)-1)].
$$

Indeed the mixed terms of $T^2$ contribute $30\cdot9/16$; to remove $R$ subtract $3/16$ times the support mean of $f(6+b)=2+4b+b(b-1)$.

On a line with $n_i=0$ the sum of $T$ is $15$: each of the other five face counts sums to three by four-balance. It follows that $\mathbb E[h(4-T)]=\frac14\sum_i P_{i,0}$. Moreover $h=0$ on $R$. On $R^c$ the pointwise inequality

$$
h(4-T)\le 2 f(T)+\#\{i:n_i=3\}
$$

holds: for $T\ge4$ the left side is nonpositive and $f(T)\ge0$ by integrality; for $T\le2$ use $h\le6\le2(5-T)$; for $T=3$ only $h\ge5$ needs the extra term, and then the sole positive count is three. A line with $n_i=3$ has exactly one absent point. Taking expectations therefore yields

$$
\mathbb E[\mathbf1_{R^c} f(T)]
\ge \tfrac18\sum_i(P_{i,0}-P_{i,3})
=\tfrac18\sum_i(\tfrac14+P_{i,2}+P_{i,3})
\ge \tfrac3{16}+\tfrac{\beta}{64},
$$

using $\mathbb E n_i=3/4$ and $\sum_i(2P_{i,2}+6P_{i,3})=3\beta/4$. Combining with the previous identity gives $\mathbb E_x[b(b-1)]\le5/3-\beta/12$. The integer inequality $b(b-1)\ge2b-2$ now gives the claim.

For a witness, the number of unordered distance-three pairs involving $J$ is $384\beta\le675.84$ and is even, since each fixed mask contributes a sum of overlap sizes six and eight. Hence it is at most $674$. Each distance-three pair involves three choices of $J$, so the total is at most $\lfloor28\cdot674/3\rfloor=6290$.

**Residual gap.** These necessary conditions put the number of distance-three pairs at degree three in $[1536,6290]$, with local clique, disjointness and matching restrictions. They do not exclude that interval. In particular, I have not derived an odd integer dependency for every such support, and the arguments do not transfer a common character to the complement. The degree-three case and the general obligation in L4 are unresolved here.

