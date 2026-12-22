# R2.H1 at multiplicity two: referee report on closing binary period frames

**Verdict.** The initial rectangle, quota and paired rules are sound necessary
tests for a *specified subgroup* of periods. The forced-fifth-period test
uses the previously refereed, computer-assisted rank bound. My independent
implementation confirmed **all 9,073 filter closures**, including the exact
terminal rule, mask and sweep in every case. No wrongly closed frame was
found. I also checked the preceding 24 referee deletions and replayed all
nine requested binary DRAT traces and two more in the newer ledger. The
requested nine-proof residual is **1, 2, 53, 1,132, 14,430** in dimensions
0–4. The supplied `counts.json` had advanced to **1, 2, 51, 1,132, 14,430**.
Both lists are saved. These are ledger residuals, **not** realizability
counts or an exclusion of index two.

| Claim | Evidence |
|---|---|
| Necessary rectangle, difference, quota, saturation and pair conditions; soundness of iteration | Proved below |
| A forced extra period at dimension four is impossible | Proved implication using the earlier computer-assisted exact theorem |
| Individual frame outcomes, recompiled DRAT checks and ledger reconciliation | Computer-assisted exact (ordinary executables, not Lean kernel checks) |
| Numerical results used | None |

## 1. Scope and hypotheses

I checked [`def H1` in the published R2 reduction](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean).
Specialize the existential positive natural $k$ to two. The finite set
$C\subseteq Q^8$, $Q=\{0,1,2,3\}$, has size $256k=512$. For every site
permutation and assignment of its first four positions exactly two assignments
of the last four give words in $C$. This is all 70 oriented four-sets, not
just one orientation per cut. By summation each fixed $j$-tuple, $j\le4$,
occurs $2\cdot4^{4-j}$ times.

There is **one** additive subgroup $L$ of the integral free module on
configurations and **one** homomorphism $g:L\to\mathbb Z/2$. For each
permutation and pair of distinct rows $a,a'$ there is a permutation
$\sigma$ of all columns preserving common membership in both directions.
For each common column $b$, the relation

$$
e_{(a,b)}-e_{(a',b)}-e_{(a,\sigma b)}+e_{(a',\sigma b)}
$$

in that cut's coordinates lies in $L$ and has image one. No common column
is fixed, because $g(0)=0$. Thus intersecting rows, each of degree two,
share exactly two columns, exchanged by $\sigma$. Column degrees are two
by the opposite orientation. Each cut therefore consists of disjoint
complete two-by-two squares, and each square gives the stated odd relation,
also valid with reversed sign. No global involution or extension of $g$ to
individual basis elements is needed.

Identify letters with two bits and write $V=(\mathbb F_2^2)^8$, with XOR
addition. Write $s(x)$ for the set of nonzero sites and $\mathrm{wt}(x)$
for its size. Translation and independent relabellings of letters preserve
the hypotheses by transporting rows, columns and the integral basis. All
letter permutations are affine on two bits: the affine group has
$4\cdot6=24$ distinct permutations. Relabellings fixing zero are linear.
The period space $P(C)=\{p:C+p=C\}$ is binary linear. A frame specifies
$P\le P(C)$ of dimension $d$, up to site permutations and local linear
changes of letters; equality is **not** assumed.

**Base results.** I read the saved board brief, prior-work board and
findings as leads, not hypotheses. For the two prior refereed results
below, paths are relative to `notes/aletheia`; both directories contain
`draft_1.md` and `review_1.md`.

* `d8f768c9-4aaa-496a-b2ab-b240658d4924` §2 and
  `67288686-1692-47aa-b62b-bfec5ca3de72` §2 give minimum distance four
  under precisely the above hypotheses. Here is the argument for clarity.
  Fix two coordinates to the values of a root. Among the other 31 words,
  the sums of $1,j,\binom j2$ for agreements $j$ on the other six sites
  are $31,42,15$. The sum of $1-j+\binom j2$ is four; its nonnegative
  terms would include six for a distance-one neighbour.

  If two words differ on exactly two sites, take their two distinct
  patterns $u,v$ there and all six-site contexts common to both patterns.
  Every pair of context sites labels a perfect matching on this nonempty
  set: fix those two sites, and the two rows with patterns $u,v$ share
  both columns. Along an edge $w,w'$ the difference of
  $e_{(u,w)}-e_{(v,w)}$ and its analogue at $w'$ has image one under
  $g$. Telescoping excludes odd closed walks. In one component the sides
  of the bipartition have equal size $m$ by any matching. At each site
  the counts $c_{is}$ for symbol $s$ on either side agree by a matching
  preserving that site. Same-side distinct contexts agree at most once,
  else they are matched. Opposite contexts agree at most three times,
  else three words fill one four-fibre. Thus counting agreements $t$
  across sides gives
  $15m=\sum\binom t2\le\sum t=\sum c_{is}^2\le6m+m(m-1)$,
  the last bound counting ordered same-side agreements. Also
  $\sum c_{is}^2\ge6m^2/4$. These force $m=10$, but then the most even
  site counts $(3,3,2,2)$ give at least $156>150$. This excludes distance two.

  For the last step write $n_S$ for the number of extensions of an
  assignment on $S$, and decompose $F_S=4^{|S|}n_S/512$ into orthogonal
  Walsh parts $f_T$ of exact supports $T\subseteq S$ under uniform measure.
  These are the same parts for all supersets since $F_S$ is the conditional
  average of $F_{[8]}$. Up to size four only the constant one remains.
  On a five-set $f_T=2n_T-1$ is odd everywhere. On a six-set $U$,
  $f_U=8n_U-1-\sum_{T\subset U,\ |T|=5}f_T$ is also odd. Projection
  to $U$ is injective by distance at least three, so $\mathbb E F_U^2=8$.
  The constant and seven odd parts each contribute at least one; hence
  all seven are pointwise $\pm1$. Every five-set therefore has
  $n_T\in\{0,1\}$, excluding distance three. Balance supplies distance four.
* `67288686-1692-47aa-b62b-bfec5ca3de72` §§3–5 and its review exclude
  every five-dimensional period subgroup, using also the four-clique
  computation of `d8f768c9…` §5. I use this **computer-assisted exact
  input** only to turn an extra forced period at dimension four into
  rejection. I did not repeat that classification. The starting census
  and previous exclusions outside the supplied residual files likewise
  belong to the earlier work.

## 2. Root and diagonal rules (proved)

Set $\Delta=C+C$. It contains $P$ and is invariant under addition by $P$:
translate either endpoint by a period. Start with an upper bound
$D\supseteq\Delta$, always a union of $P$-cosets. For any actual
$x\in\Delta$ choose $c,c+x\in C$. The translated support $C+c$
contains $P\cup(x+P)$ and lies in $\Delta$. For a mask $T$ write
$D_T=\{y\in D:s(y)=T\}$; these are **exact** supports.

At every root and every four-mask $T$, fixing the outside coordinates
leaves the root and exactly one other word. Its difference $y$ has
support exactly $T$ by minimum distance. The analogous difference $z$
for $T^c$ gives the other edge of the same square. Thus the diagonal
$y+z$ also belongs to the translated support.

**Uniqueness of a root diagonal.** Suppose two distinct unordered
complementary pairs of weight-four words at the root have
$a+b=p+q=t$. Both give squares with diagonal $\{0,t\}$ after translation.
The pairs are disjoint since sharing one endpoint would determine the other.
At each site $p$ equals exactly one of $a,b$, the two possible values
being zero and $t_i\ne0$. Thus $p+a,p+b$ have complementary supports
and both have weight at least four; each has weight four. Since
$q=a+b+p$, the four words $a,p,b,q$ form another balanced square with
diagonals $\{a,b\}$ and $\{p,q\}$. Writing $B_{uv}=e_u+e_v$, the relations

$$
B_{0t}-B_{ab},\qquad B_{ab}-B_{pq},\qquad B_{pq}-B_{0t}
$$

lie in the same $L$ and each has image one, yet sum to zero. Impossible.
This proves the earlier referee obstruction, including its use on
nonperiod differences.

**Initialization.** Discard a coset $x+P$ if $P\cup(x+P)$ contains
(i) a nonzero word below weight four, (ii) two distinct weight-four words
on the same mask, or (iii) two distinct unordered complementary weight-four
pairs with the same sum. These contradict respectively distance, uniqueness
in a four-fibre, and the preceding obstruction. Check $P$ once as a set,
not twice. These are global difference exclusions because the argument
used an arbitrary realization of $x$. The source visits only cosets meeting
weight four for (ii)–(iii); the remaining low-weight test is done explicitly
on candidate diagonals and before propagation. This gives the same initial
rectangle test as deleting all low cosets first: each side itself has
weight four and any low translate of either side is already checked.

**`initial:empty_rectangle`.** For each unordered cut require some
$y\in D_T,z\in D_{T^c}$ with $y+z\in D$. The square at any root supplies
all three. No such pair excludes the frame. This is not a claim that
an arbitrary passing pair extends to any support.

## 3. Propagation and terminal rules (proved)

For a five-set $T$, fixing the three outside coordinates leaves eight
words. After translation to the root they include zero and exactly the
five distinct four-mask partners supported within $T$. No lower positive
weight occurs; the remaining two have exact support $T$. Consequently
the quota $q_T$ is one for every four-mask and two for every five-mask.

**Quota deletion.** For each $x\in D$ and each such $T$ require

$$
A_T(x)=\{y\in D_T:x+y\in D\},\qquad |A_T(x)|\ge q_T.
$$

For an actual $x$, all partners at the same endpoint $c$ lie here, since
$x+y$ is the difference between $c+x$ and $c+y$. They are distinct
**words**, not necessarily separate cosets. Failure deletes $x+P$:
changing $x$ by a period leaves the test unchanged.

**Paired deletion.** Strengthen the quota by requiring:

* For $|T|=5$, distinct $y,z\in A_T(x)$ with $y+z\in D$. These are
  the two partners at $c$; their mutual difference is necessary.
  There is **no** requirement that $x+y+z$ be allowed here.
* For $|T|=4$, some $y\in A_T(x),z\in A_{T^c}(x)$ with both
  $y+z\in D$ and $x+y+z\in D$. The common diagonal $c+y+z$ is a
  support word by the square at $c$; subtract the two endpoints.

Again failure deletes $x+P$ by invariance. Requiring a **single** pair
meeting all listed tests avoids counting incompatible witnesses.

**Stopping and labels.** Each deletion preserves $\Delta\subseteq D$
by induction, even with in-place updates. A changing sweep removes at
least one coset, so iteration to a fixed point is finite. At a sweep
boundary or at $x=0$:

* `quota:empty_domain` or `paired:empty_domain` means some
  $|D_T|<q_T$ (a singleton already fails for a five-set). This is
  impossible at every root.
* `quota:fifth_period` or `paired:fifth_period` means $d=4$,
  $|D_T|=q_T$ and some $y\in D_T\setminus P$. **Every** root must then
  use all of $D_T$, so $C+y\subseteq C$ and hence $C+y=C$. The span of
  $P,y$ has dimension five, contradicting the cited bound. Saturation
  of a domain merely at a particular nonzero $x$ would not justify this.
* `paired:no_pair` means failure of one of the two pair tests at zero.
  Zero belongs to $\Delta$, so it cannot be deleted. At nonzero $x$
  pair failure alone is **not** a frame contradiction.

The later code first saturates quotas, then, at $d=3,4$, alternates
quota and pair checks in the same sweep until stable. The latter check
is applied only to masks with $|D_T|\le12$ at sweep start (the opposite
four-mask need not be small). This omits tests, not candidates. The
`paired` prefix includes downstream ordinary quota failures. The earlier
code uses only initialization below rank two and never enters the paired
stage. Neither version depends on phase search in `support.py`.

For reproducibility masks 1–70, then 71–126, are lexicographic combinations
of sites 0–7 of sizes four and five. The initial test uses masks 1–35
against their complements. Domain failures are checked in mask order;
then tests at each live representative use stable ascending domain size,
consulting current membership even when the domain list is stale. The
leading positions of nonzero vectors in $P$ are the pivot positions
of a descending echelon basis: a nonzero combination leads at its highest
participating pivot. Clearing these bits gives exactly one representative,
the least integer in each coset (adding any nonzero period first flips
a leading zero to one). This explains agreement with the independent
least-integer enumeration. The initial test is sweep zero; count also
the unchanged quota sweep before pairing.

## 4. Independent exact audit

Inputs are `teams/0a3cb651-7feb-41a5-8180-845361667a35/k2-close` and
`teams/60b1db30-7300-47e5-9b2c-e8fcac54d355/k2-close`, respectively
early and late. I compared their notebooks, encoders, support helpers,
C filters, counts and ledgers. A key `d-iiiii` denotes the **one-based
original line**, before deletions, in `67288686…/unresolved{d}.jsonl`.
Generators use bits $2i,2i+1$ at site $i$. The earlier referee's
`review_exclusions.jsonl` removes one rank-three and 23 rank-four entries.

`audit.cpp` independently partitions all 65,536 words by marking translates
of the first unassigned integer; stores one Boolean per representative;
buckets exact weight-four words by coset; and detects repeated masks and
diagonals by direct complementary lookup. It builds masks recursively,
uses no team code or DLL and follows the specified scheduling to test
the **exact** ledger label, not just eventual rejection. `audit.py`
checks frame keys and bases against the original catalogue, both counts
files against last complete records, and all 8,939 early filter outcomes
against the nonpaired late ones including mask numbers.

| Final reason | $d=0$ | $d=1$ | $d=2$ | $d=3$ | $d=4$ | Total confirmed |
|---|---:|---:|---:|---:|---:|---:|
| Initial empty rectangle | 0 | 0 | 1 | 12 | 575 | 588 |
| Quota shortage | 0 | 0 | 0 | 11 | 5,376 | 5,387 |
| Quota fifth period | 0 | 0 | 0 | 0 | 2,964 | 2,964 |
| Paired no pair | 0 | 0 | 0 | 0 | 7 | 7 |
| Paired shortage | 0 | 0 | 0 | 1 | 90 | 91 |
| Paired fifth period | 0 | 0 | 0 | 0 | 36 | 36 |
| **Filter total** | **0** | **0** | **1** | **24** | **9,048** | **9,073** |

`random.Random(589640)` draws without replacement from sorted keys per
rule in sorted label order: 300 each for the first three rows, **all**
7, 91 and 36 for the smaller strata where 300 distinct examples do not
exist. Including every filter closure below dimension four gives 1,051
distinct sampled keys. I also exhausted the rest. `confirmed.jsonl` stores
`[key,stage:rule_mask,sweep,in_sample]` plus the 24 prior `review` rows.
There were zero discrepancies. In particular `3-01044` fails at sweep 8
on mask 2; of seven terminal `no_pair` cases, six are five-site and one
(`4-22927`, mask 25) four-site.

## 5. What the DRAT replays certify

**Proved implication, not an equivalence.** For a named frame, any H1
witness with $P\le P(C)$ supplies a satisfying assignment of the specific
CNF after relabelling. This direction is essential: UNSAT in a more
restricted ansatz alone would not exclude even that frame.

1. Translate a support word to zero, preserving periods. Set a full-word
   variable per $P$-coset to membership. Select zero and forbid cosets
   outside the independently recomputed fixed-point $D$: all translated
   words are differences. On each four-mask exactly one partner is present.
   The positive clause and sequential at-most-one clauses admit these
   values: assign each auxiliary the OR of the corresponding initial
   segment. For lengths one and two no auxiliary is necessary. Each
   complementary pair of selected partners forces its diagonal by §2.
2. At a site, freely permute the symbols not attained by $P$ in order
   of first appearance among the chosen root partners in mask order,
   putting unused symbols last. This fixes zero and $P$ pointwise and
   is linear on the two bits. Each site can be treated independently.
   All actual differences of the relabelled witness are still covered
   by $D$, by the proved rules for the same $P$. The prefix variables
   record whether each preceding free letter has appeared; use of a
   later letter implies earlier use of its predecessor. These clauses
   are satisfied simultaneously. No assumption of alphabet symmetry
   **of the witness** is made.
3. On each subset of 7, 6 or 5 sites use occupancy of the projected
   tuple, constant on each projected $P$-orbit. The four one-letter
   extensions at the first missing site partition the fibre. It contains
   at most one word by distance four. The OR equivalence and pairwise
   exclusions therefore hold. For a four-tuple and **every** choice
   of one additional site exactly two of the four five-tuples are
   occupied, by balance and injectivity. All positive triples and all
   negative triples encode exactly this, retaining repeated literals
   if orbit variables coincide. It suffices to impose these necessary
   clauses at the listed representatives. There are no model-blocking
   clauses or unproved search restrictions.

**Computer-assisted exact.** `proofs.py` uses the independent difference
bitmap, enumerates partial assignments and explicitly marks their projected
orbits. It writes the counters and other clauses directly, without PySAT,
the team's encoder, solver or DLL. Each regenerated DIMACS and each original
gzip matched the ledger SHA-256. I compiled the supplied `drat-trim.c`
as a standalone Windows executable with its time header and unlocked I/O
aliases. All eleven binary traces passed `drat-trim input.cnf input.drat -i`
with exit zero and `s VERIFIED`. `proofs.jsonl` records keys, bases, both
hashes, input sizes and proof-core summaries. In ledger order:

| Key | Variables | Clauses | Snapshot |
|---|---:|---:|---|
| 1-00005 | 189,924 | 2,193,642 | requested |
| 1-00003 | 190,135 | 2,210,136 | requested |
| 1-00004 | 190,050 | 2,201,721 | requested |
| 2-00045 | 96,947 | 1,151,917 | requested |
| 2-00060 | 96,991 | 1,161,704 | requested |
| 2-00034 | 97,115 | 1,165,804 | requested |
| 2-00043 | 97,083 | 1,164,688 | requested |
| 2-00049 | 97,199 | 1,178,770 | requested |
| 2-00053 | 97,102 | 1,165,547 | requested |
| 2-00054 | 97,172 | 1,183,839 | later |
| 2-00058 | 97,162 | 1,174,357 | later |

## 6. Exact residual lists and gap

Use the last record for each key in the stated late-ledger prefix. Only
`filter` and `checked_UNSAT` close a row. Each output line is
`[key,[generator rows]]`; order follows the source catalogue.

| Snapshot | Ledger lines | $d=0$ | $d=1$ | $d=2$ | $d=3$ | $d=4$ | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Before filters | — | 1 | 5 | 60 | 1,156 | 23,478 | 24,700 |
| After filters | 24,700 | 1 | 5 | 59 | 1,132 | 14,430 | 15,627 |
| `open9.jsonl` | 24,712 | 1 | 2 | 53 | 1,132 | 14,430 | 15,618 |
| `open11.jsonl` | 24,715 | 1 | 2 | 51 | 1,132 | 14,430 | 15,616 |

The prefix SHA-256 digests (original bytes including line endings) are
`d3cba3bc829ef8a0bb7171afab79a2e6914fe33d902dcd03a42c66488122a6a5`
and `89cf5997ee6a1e9b012f0ad27e5cf1fa7e85b086339a2b08172031b4b4f87a4c`.
Only `2-00054` and `2-00058` disappear. The later deadline on `2-00015`
does not close it. The three budget rows also remain open.

### Separate corollary for scheduling (not a change to either ledger)

The lists above do **not** propagate subgroup containment. This matters:
**only eight frames need further consideration** if one uses the rank-one
certificates with the necessary-condition implication of §5. This is a
computer-assisted exact consequence for H1, not a claim about arbitrary
supports satisfying only a subset of its hypotheses.

Indeed the three checked rank-one bases `[85]`, `[341]`, `[1365]` have
weights 4, 5, 6 respectively. Every vector of one of these weights can
be sent to the corresponding basis by a site permutation and invertible
local letter maps. A witness with this period, even with other periods,
would then realize the relevant rank-one **subgroup** and hence satisfy
its CNF by §5. Therefore every nonzero period must have weight at least
seven. For any three-space of periods, projection onto each site has
rank at most two, so at least one nonzero vector vanishes there. This
would require at least eight zero incidences among seven nonzero vectors,
each allowed at most one. Thus dimension at most two suffices; no
rank-three or rank-four frame needs an additional solver call.

For dimension two, a zero site consumes the entire zero allowance of
all three nonzero parameters, forcing every other site to have rank two.
Otherwise there are zero to three rank-one sites with **distinct** kernel
lines. These are four types since invertible basis changes permute the
three lines arbitrarily. A site map is determined up to target basis
change by its kernel (identify the two images and extend to a basis).
This gives five types including the zero-site case. `containment.py`
checks both snapshots and the input catalogue, giving exactly these
remaining keys:

| Dimension | Keys after containment |
|---|---|
| 0 | `0-00001` |
| 1 | `1-00001`, `1-00002` |
| 2 | `2-00001`, `2-00002`, `2-00003`, `2-00005`, `2-00011` |

**Gap.** Nothing here forces a nontrivial period. The trivial frame remains open, so this
does not settle $k=2$, larger $k$, H1 or AME(8,4). No numerical metric,
solver timeout or unverified SAT status is evidence of impossibility.

## Reproduction

Run in this draft's directory with MSVC, Windows SDK and Python 3.12
(standard library, assertions on), with both original ledgers, counts,
traces and prior residual files present. The serial commands need no
background workers. Build products and transient CNF and DRAT files stay
in this directory; each trace's inputs are removed on completion.

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
.\build.ps1
& $py -B audit.py
& $py -B proofs.py
& $py -B containment.py
```

For a single proof append its key to `proofs.py`; after checking all
keys separately, `proofs.py collect` combines their `.result` records.
The MSVC format warnings in the supplied checker concern diagnostic
printing at lines 810 and 812, not the verification predicates.
