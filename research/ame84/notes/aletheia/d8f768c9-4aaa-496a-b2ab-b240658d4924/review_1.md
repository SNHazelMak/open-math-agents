# Independent referee report on `draft_1.md`

**Verdict: accept as stated.** The proof excludes $k=1$ and, at $k=2$,
excludes every support with at least six independent binary periods.
The six-period exclusion uses balance alone and is computer-assisted
exact. The general $k=2$ case and higher multiplicities remain open
in this work.

## Hypotheses and handwritten arguments

- **Lean scope.** I fetched the API statement and reduction file and
  checked the verbatim match and the draft's SHA-256. The number $k$ is
  existential and positive; the API's step metadata named `k` is not
  that multiplicity. The row counts run over all permutations, so both
  orientations of each of the 35 cuts are covered. The subgroup and
  character are outside the universally quantified row pairs and cuts,
  while the column permutation is chosen for each pair. Thus the
  parity equations used across cuts really do share one homomorphism.
  A common-column fixed point would give $g(0)=1$. At degree two that
  forces exactly two common columns when the intersection is nonempty,
  and the complementary row count then gives the disjoint rectangles.
  Nothing in this reasoning requires extending the character or assuming
  that the chosen column permutation is globally an involution.
- **Shortening.** For $k=1$, the total of 18 agreements by the 15
  other shortened words is a contradiction since each contributes
  at most one. At $k=2$ the three moments are $31,42,15$; their
  alternating sum has coefficients $1,0,0,1,3,6$ on the possible
  agreement counts. Distance one would contribute 6 to a budget of 4.
  Two distance-two neighbours would leave at least four jointly fixed
  sites and overfill a fibre. These arguments do not use matching.
- **Distance two.** The edge relations are differences of two
  context-indexed integral vectors, so the telescoping sum on a
  closed walk lies in $L$ even if the individual vectors do not.
  This gives bipartiteness; each labelled matching preserves its
  defining coordinates and gives a bijection between the two sides.
  Two contexts on the same side cannot share two sites, and two
  distinct contexts on opposite sides cannot share four sites:
  the latter would put three distinct support words in a single
  four-fibre. Counting pairs with agreement multiplicity gives
  $15m\le\sum c_{is}^2\le6m+m(m-1)$ and
  $\sum c_{is}^2\ge6m^2/4$. Only $m=10$ could survive; at that
  integer size, the per-site minimum of 26 contradicts the upper
  bound 150. This rules out distance two under the actual H1 conditions.
- **Distance three.** The five single-site matches give each context
  at least three distinct neighbours, since otherwise two partners
  would account for at most four of the five coordinates. Any nonempty
  bipartite component therefore has six or eight contexts. A component
  of size six uses even multiplicities at every site, so its two
  omitted contexts would coincide, contrary to their being different
  elements of the same fibre. Consequently the shared fibre has all
  eight contexts. This proves propagation, not absence of distance-three
  pairs.
- **Dimension and periods.** I checked Kurz's definition of
  $n_k(s)$ and the $n_{3.5}(3)=7$ exception in Theorem 4.1.
  An eight-site binary seven-space of distance greater than five
  could inject into three sites, so the cited result excludes
  *all* such spaces of minimum site weight at least five. For the
  affine-span argument, every nontrivial representative of the
  annihilator, and every lift of a nonzero active frequency, has
  site weight at least five. Distinct active frequencies and their
  active sum would make four cosets whose union is the forbidden
  seven-space. In the idempotence convolution at a nonzero active
  frequency, this leaves only the zero-frequency terms with total
  factor $2\cdot(1/4)$, a contradiction. The affine lower bound is
  therefore 12; any seven independent periods would put the support
  in four cosets and give affine dimension at most 10.
- **Six-period reduction.** The seven-mask map measures character
  imbalance on the eight distinct quotient points, so the weight
  test applies to *every* preimage of the specified masks. The
  quotient rank is 6 or 7. For rank 7 the kernel has dimension
  three and the singleton span raises the chosen preimage to
  dimension four. For rank 6, distinctness excludes a dependence
  of size two and the affine dependence has size 4, 6 or 8.
  In the first two cases there are at least two points outside
  the dependence, so the asserted choice of the origin and seventh
  point is possible. In all four mask cases I verified separately
  that the seven shifts are distinct nonzero cosets and that every
  demanded mask (including the toggles in rank 7) avoids bit weight
  four. Thus the necessary seven-clique does not depend on any local
  matching or parity assumption.

## Exhaustion and replay

The code equivalence is local $\mathrm{GL}(2,2)$ and site permutation,
with a simultaneous $\mathrm{GL}(4,2)$ row basis change on generator
blocks. I checked that this handles ranks zero and one, as well as
rank two, and preserves the good-coset graph. Hyperplane incidence
counts multiplicities. In the distinguished-pair argument, the
three-plane case violates the capacity of hyperplanes through any
one of the five one-spaces. In the pairwise-intersecting case, either
all planes lie in a hyperplane, or all contain a common line of vector
dimension one. Both alternatives exceed a cap. Therefore selecting
the two complementary distinguished sites cannot lose an orbit.

I checked the prefix pruning when a changed distinguished pair uses
sites in the old prefix: the same pair and map are still available
in the full multiset. Adding omitted images to the mapped prefix
and sorting cannot increase its first prefix-length entries. Thus a
strictly smaller normalized prefix would really contradict minimality
of the full tail, including when site types repeat. The first four
bits of the generated code supply a bijection onto all four-bit
values, so fixing them to zero indexes every coset once. The clique
extension recursion counts increasing vertex sequences and a
seven-vertex complete graph gives the correct positive control.

I reran all three draft scripts successfully. The prefix counts
were **1, 7, 53, 241, 872, 2484, 5114**. The seven clique totals
were **2,186,965; 11,124,873; 7,243,339; 0; 0; 0; 0**. The rank
profile counts, canonical digest and full histogram matched the
draft's captured output. In `review_checks.py` I also compared the
actual two sets of orbits, not just graph invariants: I reconstructed
the sites from the team's logged generator rows and independently
minimized the sorted site multisets over all 20,160 basis changes.
The draft's 5,114 frames and the team's 5,114 logged frames represent
exactly the same 5,114 orbits.

For the two auxiliary restricted CNFs, I checked the syndrome-fibre
calculation and that every partition has the same total quota.
Equality in the first partition makes upper bounds sufficient in
every later partition. The unit clauses restrict to a translated
support containing zero and impose the proved minimum distance as
a necessary condition. The ordered clause comparisons against the
original encoder reproduced **329,945** and **627,137** identical
clauses respectively. Both of the draft's root conflicts reproduced,
at additions **27,623** and **24,744**. Independently, `review_checks.py`
parsed both full streams, including deletion syntax, and used
MiniSat's unit propagation, with no search, to confirm the same RUP
prefixes and root conflicts. Retaining clauses is sound for this
entailment proof; the result is **not** a full RAT replay with the
original deletion schedules. These certificates concern just the
two named matrices, not all lower-period supports.

From `research\ame84`, the extra checks run sequentially with:

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d = 'notes\aletheia\d8f768c9-4aaa-496a-b2ab-b240658d4924'
& $py -B "$d\review_checks.py"
```

**Remaining gap.** The theorem leaves all unexcluded classes at
$k=2$ with zero to five periods, and does not address $k\ge3$.
The Lean reduction is an implication from its hypotheses, not an
equivalence or a small-$k$ restriction. No solver budget or numerical
state score contributes to the conclusion.
