# Review of `L1/proof_gpt63astra_r1.md` (verifier, round 1)

**Verdict: accept.** The note proves exactly the stated lemma L1. It uses one
external input: the refereed **computer-assisted exact** exclusion of $k=2$
(`a212cd40`, draft_1 and review_1, verdict accept). Everything else is
**proved** by hand. I found no hidden extra hypotheses, and no step failed
when I tried to break it.

## Statement checked against the source

I re-fetched `reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean`. Its SHA-256,
`5f47f68b…1940`, matches the hash recorded in `a212cd40`, so the target is the
same `def H1`. The note relies on these features of the statement:

- $\pi$ ranges over all of $\mathrm{Perm}(\mathrm{Fin}\,8)$, so both orientations of each cut are covered.
- $k\le256$ because every row has $k$ out of 256 columns.
- A single pair $(L,g)$ is quantified before $\forall\pi\,a\,a'$, so the same character applies across cuts.
- $\sigma$ preserves the set of common columns because of the biconditional and finiteness.
- A fixed point of $\sigma$ on a common column would give the relation $0$ with $g=1$, which is impossible. This is consistent with the cycle argument, where a cycle of length 1 is odd.

## Step-by-step check

1. **Even overlap (proved).** On each $\sigma$-cycle of common columns, the relations $B_b-B_{\sigma b}\in L$ sum to $0\in L$. Applying $g$ gives (cycle length) $\equiv 0 \pmod 2$. For the complement, the two complement rows have $256-|N(a)\cup N(a')| = 256-2k+t$ common columns, and this is even. The note correctly does not claim that a character exists for $\bar C$. Correct.
2. **$k=1,255$ (proved).** Two-site multiplicity is 16, so there are 15 companions, and each agrees with $x$ at most once more. Three-site multiplicity is 4, so the six other sites need $6\cdot 3=18$ agreements. Since $18>15$, this is a contradiction (equivalently, the Bush bound for index-1 orthogonal arrays). Applying the same argument to $\bar C$, which has multiplicity 1, excludes $k=255$. With $k=2$ excluded by the cited result and $k=256\Rightarrow C=Q^8$, this gives assertion 1. Correct.
3. **Degree 2 and degree 3 cut components (proved).** I re-derived both arguments.
   - At degree 3, the rows $a_{12},a_{13},a_{23}$ are distinct and avoid the opposite $b$ by the odd-overlap exclusion. Each pair shares exactly one original column, which forces a common fourth column. All degrees are then used up, and the missing edges form a perfect matching. Dividing 256 by 4 gives 64 copies; at degree 2, dividing by 2 gives 128.
   - The arguments use only regularity and even overlap on both sides, so they transfer to $\bar C$ at $k=253$ and $254$.
   - A brute-force sanity check (below) confirms that a connected cubic bipartite graph with 0/2 overlaps on both sides exists on $n+n$ vertices for $n=4$ but not for $n=3$ or $5$.
4. **Distance $\ge3$ at $k=3$ (proved).**
   - $W$ is nonempty, and distinct contexts agree on at most 3 sites, because otherwise four distinct words would lie in a four-site fibre of size 3.
   - For $|R|=r$, the fibre of $W$ over $R$ is exactly the set of common columns of rows $(p,s)$ and $(q,s)$ on $D\cup R$. It is therefore even and at most 3, hence of size 2, and $\sigma$ swaps the two columns. This gives $B_w-B_{w'}\in L$ with $g=1$, using the same $(L,g)$ for every $R$.
   - Telescoping makes every closed walk even, so the graph is bipartite. Each labelled matching is a perfect matching on $W$ and restricts to a bijection $X\to Y$ that preserves letters on $R$. That gives equal marginals on any $S$ with $|S|\le r$, and agreements within one part are at most $r-1$.
   - Shortening: there are $(8-d)-(r-1)=5$ free sites, and each partner serves at most $d$ of them. For $d=1$, five elements of $X$ share a two-site restriction and must have pairwise distinct letters at another site, but there are only 4 letters. For $d=2$, $m\ge13$, while $\tfrac32m^2\le 6m+m(m-1)$ gives $m\le10$ (the script confirms that the feasible range is $m\in\{1,\dots,10\}$).
   - Both cases are contradictions. Correct.
5. **Extra $d=3$ filter (proved; not part of L1).** Contexts agree at most twice, by distance $\ge3$, so each vertex has at least 3 opposite neighbours and each component has at least 6 vertices. Each symbol fibre has size 0 or 2, so $|W|\in\{6,8\}$. Correct. This is harmless surplus.

## Remarks (non-blocking)

- §3 says the fibre has size two "by §1 and the degree bound". The argument also needs the fibre to be nonempty, which holds because it contains $w$. The note implies this but does not say it.
- The plan's summary of L1 uses a different $d=1,2$ argument, based on $X\times Y$ sums. The proof file's argument is the one I checked, and it is self-contained.
- The note claims no new computation. My checks are sanity checks only: `verify_review_gpt63astra_r1.py`, with output in `verify_review_gpt63astra_r1.out`, covers the statement hash, the counting constants, the $m\le10$ range, and brute-force classification of small cubic 0/2-overlap graphs. All of these use exact integer arithmetic.
