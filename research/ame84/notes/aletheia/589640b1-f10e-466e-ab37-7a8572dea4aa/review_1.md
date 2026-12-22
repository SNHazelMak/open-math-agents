# Independent referee report on `draft_1.md`

**Verdict: accept as stated.** The filter rules are necessary for an
R2.H1 witness at multiplicity two with the specified subgroup of periods.
The exclusions and residual lists replay exactly. No wrongly closed
frame was found. This is not an exclusion of multiplicity two: in
particular, the no-period case remains open.

## Proof and scope checks

- **Hypotheses (proved).** I compared the draft with `def H1` in the
  published Lean reduction. Balance covers both orientations of every
  cut. The common-column equivalence makes the shared set invariant
  under the column permutation, and a fixed shared column would
  prescribe image one for zero. With row and column degree two, the
  components are squares. The subgroup and homomorphism are quantified
  *before* the cuts and row pairs. Thus all signed square relations have
  odd image in the same group, without extending the homomorphism or
  using H2.
- **Distance and initialization (proved).** The shortening and
  distance-two proofs use only the stated balance and odd square
  relations. In the Walsh step the six-site projection is injective
  already at distance at least three; its normalized squared norm is
  eight. The constant, six odd five-site parts and odd six-site part
  exhaust that norm, forcing every five-site fibre to have at most one
  word. For the repeated-diagonal obstruction, the two splittings of
  the same full-weight diagonal use only its two endpoint symbols at
  each site. The second splitting agrees with exactly one member of
  the first at each site, so the two cross distances sum to eight.
  Each is at least four; this supplies the third balanced square whose
  relation telescopes with the first two. For *any* proposed actual
  difference, translation from one realizing endpoint gives a root
  containing both the period subgroup and that whole difference coset.
  Thus the initial exclusions are global difference exclusions, not
  exclusions just at one designated root. The remaining candidate
  square uses opposite weight-four supports and the same allowed
  diagonal. The producer's separate low-weight check on the diagonal
  is equivalent on this catalogue; both candidate sides are themselves
  in cosets visited by the weight-four scan.
- **Quotas and pairs (proved).** A five-site shortened fibre has eight
  words, precisely one root, five distinct four-mask partners and two
  exact five-mask partners. These quotas count words, not orbits.
  All of the partners for an actual difference can be taken from its
  *same* realizing endpoint. This proves the quota and the mutual
  five-site difference, but does not assert the five-site triple XOR.
  For complementary four-site partners the square gives an actual
  diagonal word, so its differences to *both* endpoints are required.
  The paired tests require a common witness pair. Replacing the tested
  difference by another representative of its coset does not change
  any membership check. Sequential deletions preserve the upper
  bound on actual differences; stale domain lists are only enumerators
  for the live bitmap. Skipping large pair domains weakens the test.
  A pair failure at a nonzero coset deletes only that coset, while a
  failure at zero is a contradiction.
- **Terminal cases (proved, with a computational rank input).** A short
  entire mask domain fails the quota, including a singleton for a
  five-mask. If the *whole* domain is saturated, its members occur at
  every root; finite inclusion under translation is equality. This
  argument would fail for saturation just in the compatibility list
  of a particular nonzero difference. A forced member outside a
  four-dimensional subgroup gives a five-dimensional subgroup,
  contradicting the earlier refereed computer-assisted bound. This
  does not presuppose that the frame equals the full period group. I
  checked the applicability of that earlier bound, not its original
  dimension-five exhaustion.

## Exact replay

I rebuilt and ran `audit.py` and compared its three output hashes before
and after. It replayed all **9,073** filter closures and **24** preceding
rectangle exclusions, including every recorded closure in dimensions
0–3. Every filter label, mask and terminal sweep agreed. There are
**588** initial rectangle, **5,387** quota shortage, **2,964** quota
fifth-period, **7** paired no-pair, **91** paired shortage and **36**
paired fifth-period closures. The seeded sample flags cover 1,051
distinct frames; the smaller strata have fewer than 300 cases and were
checked in full. The rest of the filter ledger was also checked in full.
`review_checks.py` independently scans the earlier catalogue for the
24 six-word obstructions, verifies the recorded witnesses, and gives
a direct certificate for the rank-two initial failure `2-00014`: each
of the 81 potential partners on the first four sites is within three of
a nonzero period. The replay does not treat the producer's phase search
or a solver status as evidence.

I audited the direction **H1 witness implies CNF model** against the
actual clause generator. With a translated root and one variable per
period coset, the units, root quotas and diagonal implications all
follow. The first-use order can be arranged simultaneously at the
sites by letter relabellings fixing the subgroup pointwise, *not* by
assuming symmetry of the support. After relabelling, the proved
difference filters still apply to the same subgroup. Occupancy is
well-defined on projected period orbits; the at-most-one constraints
in the larger fibres follow from five-site injectivity. Four-fibre
balance requires two occupied five-site extensions, counting
*symbols*, so repeated literals pose no problem. The CNF need not
encode every cut rectangle or parity constraint for UNSAT to suffice.
Conversely a SAT result for it would not supply an H1 witness.

**Computer-assisted exact.** `proofs.py` regenerated all eleven DIMACS
files, matched the recorded DIMACS and compressed-trace hashes, and
replayed the binary traces in `drat-trim -i`. Each requested certificate
returned exit zero and `s VERIFIED`, as did both later ones. These are
checker results, not Lean kernel checks. No numerical inference was
used.

| Ledger residual | d=0 | d=1 | d=2 | d=3 | d=4 |
| --- | ---: | ---: | ---: | ---: | ---: |
| After filters | 1 | 5 | 59 | 1,132 | 14,430 |
| Nine-certificate snapshot, `open9.jsonl` | 1 | 2 | 53 | 1,132 | 14,430 |
| Later counts file, `open11.jsonl` | 1 | 2 | 51 | 1,132 | 14,430 |

The two extra certificates close `2-00054` and `2-00058`. The latest
deadline (`2-00015`) and all budget records leave their frames open.
I compared the actual lists, not just their counts. The counts in the
request apply to the earlier ledger prefix, not the supplied latest
file.

**Containment and remaining gap.** Each of the three rank-one
certificates rules out a period of its weight (4, 5 or 6), even inside
a larger group: the CNF certificate concerns a subgroup, and local
relabellings and site permutations are transitive on a single vector
of a given weight. Any three-space then has too many zero incidences
among nonzero vectors: at least one per site, but at most one per
vector. The dimension-two kernel classification and direct catalogue
check agree on the five remaining types. After propagating containment,
both snapshots therefore leave the same eight frame keys:
`0-00001`, `1-00001`, `1-00002`, `2-00001`, `2-00002`, `2-00003`,
`2-00005`, `2-00011`. These are unresolved, not realizable supports.
In particular, nothing here forces a nontrivial period, addresses
higher multiplicities, or settles AME(8,4).

Reproduce from this directory, sequentially (no solver runs):

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$env:TMP = $env:TEMP = $PWD.Path
.\build.ps1
& $py -B .\audit.py
& $py -B .\proofs.py
& $py -B .\containment.py
& $py -B .\review_checks.py
```
