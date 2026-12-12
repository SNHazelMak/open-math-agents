# Independent referee report on `draft_1.md`

**Verdict: accept.** No gap found in the stated computer-assisted theorem. The
mixed/cyclic obstruction is already at the level of the support; the all-Klein
case requires the separately refereed, repaired phase obstruction.

## Scope and the reduction

For eight local orthonormal bases, label each four-symbol alphabet by any
abelian group of order four. No normalized pure AME(8,4) state is supported
inside any coset of an order-1,024 subgroup of the resulting product. The
labelings may vary by site and the amplitudes are unrestricted, including
zeros. Index four refers to four rows per tuple in each four-site projection
of an orthogonal array, not subgroup index.

The diagonal of a maximally mixed four-site marginal makes every four-symbol
tuple occur in the actual support. Thus any containing subgroup coset must
surject onto each four-set, and its fibers all have size four by the
homomorphism theorem. Translation changes only local labels. A proper image
on a four-set has a nontrivial quotient character, which pulls back to the
annihilator `B`; conversely a nontrivial element of `B` supported on that
four-set certifies a proper image. The annihilator of the subgroup has order
`4^8 / 1024 = 64`. Therefore the equivalent code condition is that `B` has
minimum site weight at least five. Projection of `B` onto any four sites is
injective, because its kernel would otherwise give a nonzero word supported
on the four omitted sites. This argument uses group characters, not a choice
of field structure or an inference from phases.

## Counting and rank checks

1. **Non-elementary duals.** The group of exponent at most four and order 64
   has type `Z4^r × F2^(6−2r)`. The doubled subgroup has `2^r` words.
   Klein sites kill it; at any cyclic site a nonzero map on it vanishes
   on exactly half its words. Thus the incidences of nonzero coordinates lie
   between `5(2^r−1)` and `z·2^(r−1)`.
   - `r=1`: This forces `z≥5`. Restrict four-site injectivity to the
     32 elements of `B[2]` on four cyclic sites. There are at most 16
     possible projected tuples, a contradiction.
   - `r=2`: This forces `z=8`. The 16 elements of `B[2]` have binary images
     on all eight sites. They need at least 75 incidences and supply at
     most 64. Trivial site maps can only lower that upper bound.
   - `r=3`: The required 35 incidences exceed `8·4=32`, even if all sites
     are cyclic. There is no larger `r` for order 64.
   The homomorphism counts in the rerun give the claimed maxima on both
   subgroups. The restriction to order 64 is essential for the assertion
   about order-four words: the single-generator cyclic example in the
   draft really has order four and distance five.
2. **Shortening.** For two sites with rank sum at most two, the joint image
   has at most four symbols regardless of correlations. Its zero fiber
   has `m≥16` elements; deleting just the forced zeros preserves the
   distances between retained words, so the shortening has distance at
   least five. In any of its
   coordinates the nonzero count is `m(1−1/q)` for some image size `q≤4`.
   Thus `5(m−1) ≤ 6·3m/4` would be necessary, but the difference between
   these bounds is `m/2−5>0`. This excludes both a pair of rank-one-or-lower
   sites and a rank-zero site paired with any other site. If there is a
   cyclic site and the dual is elementary, its image is in `{0,2}`. Hence
   only one cyclic site, of rank one, and seven rank-two Klein sites could
   survive this reduction.
3. **Rank-one embedding and frame.** The map `2p → (p,0)` is linear on the
   two-torsion image and preserves site weight. The primal bijection
   `t → (t mod 2, floor(t/2))` preserves the character values there because
   `i^((2p)t) = (−1)^(p(t mod 2))`; this does not identify the two full site
   groups. A rank-one site cannot enter a direct-sum frame: its columns and
   those from two other sites span at most five dimensions. In the mixed
   profile the asserted frame must exist: absent any frame, each of the 56
   triples needs a nonzero word vanishing there, and distance five makes
   its zero triple unique. The resulting upper bound on total weight is
   `56·5 + 7·8 = 336`, below the actual `32 + 7·48 = 368`. The separate
   MacWilliams check also replayed, rejecting the 120 spectra at first
   failing degrees 1, 2 and 3 in counts 114, 5 and 1.

## Enumeration and attempts to falsify it

`direct.py` replayed with the exact saved outputs. Its first four sites
are an injective seven-bit chart (one bit at the rank-one site; two at
each of three Klein sites). Every image is a hyperplane, and rank loss on
a block occurs exactly when the unique nonzero normal is wholly supported
there. Ten normals have that defect. The other 117 include projections
where the first three Klein sites are not a frame. For the rank-two sites
still to be assigned, the draft enumerates 651 distinct kernels; a
zero-pattern kernel is enough to test site weight. For a legal left pair
of new sites, a right pair is forbidden to hit any message already at
three zeros even once, or a message already at two zeros twice. The union
and intersection masks implement precisely those two restrictions. The
sorted-pair join covers every multiset, including self-pairs when legal.

I also implemented a separate search in `review_1_checks.py`. It builds the
prefix **column spans** in the quotient of the seven-bit space by the normal
and verifies the actual projected word image for each normal. It independently
constructs all 651 two-planes as spans of pairs of vectors; it uses neither
the draft's zero-count join nor the team's fixed-frame pruning. For each
prefix triple of sites with column span `S`, a new rank-two site `W` must
satisfy `S+W=F2^6`. If `dim S=4`, this requires a trivial intersection; if
`dim S=5`, it requires that `W` not be contained in `S`; if `dim S=6`, it
imposes no restriction; smaller ranks cannot pass. Each extension adds
exactly the new four-sets, so this DFS tests all and only the necessary
four-site injections. It allows repeats and discards only permutations of
the four remaining, identically typed sites. The counts by normal type
matched the draft exactly:

| Marked bit, active Klein blocks | Normals | Lengths 5, 6, 7, 8, per normal |
| --- | ---: | --- |
| 0, 2 | 27 | 108, 720, 240, 0 |
| 0, 3 | 27 | 214, 4,344, 5,688, 0 |
| 1, 1 | 9 | 72, 252, 192, 0 |
| 1, 2 | 27 | 144, 2,160, 1,536, 0 |
| 1, 3 | 27 | 284, 7,232, 10,760, 0 |
| Total across normals | 117 | 20,898; 392,580; 493,776; 0 |

The all-Klein quaternary-linear control gave `21, 152, 462, 610` in both
searches and the draft's scalar loop. This restriction applies **only** to
the control. In the exact team's frame method the line orbits are correctly
classified by one, two, or three nonzero plane components; only the
marked-bit-one rows are relevant there. The team's DFS and clique replay
matched `census.json` on all line orbits. The first failing smoke assertion
in `progress.log` was not a proof, and the zero in `summary.json` is only
a record. There are no mixed phase cases to replay.

## Archive and binary phase dependency

`archive.py` reproduced both input hashes. The fixed-width base-715
decoding gives the same 1,579 physical configurations as the JSON data,
with eight rank-two sites and minimum site weight five in each. All
51,335 distinct rooted keys also have only two-planes in the five
residual positions. A rank-one site would necessarily occur among those
positions, and the equivalences preserve rank.

I reran the refereed binary `check_census.py`: both the direct
first-rank-normalized leaf count and the sum of eligible rooted orbit
sizes are 1,367,820, with 51,335 rooted keys in 1,579 unrooted classes.
This supplies the independent completeness check needed for an inference
from a missing profile; the mixed DFS itself does not rely on that archive.

For eight Klein sites, the accepted binary theorem applies to exactly
the required cosets, up to translation and the stated local symbol maps.
It forces uniform probabilities on the entire subgroup and excludes
unrestricted complex phases. I used its reviewed phase proof, not the raw
SQLite verdicts, and did not rerun the binary phase suite in this review.
In particular, the legacy packing conflict on `85848042902006` is invalid;
the corrected physical-block argument including the final seven branches
is part of the theorem being invoked.

## Reproduction and remaining limits

From `research\ame84` in PowerShell, without `-O`:

```powershell
$p = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$o = 'notes\aletheia\ed2a015d-fec5-448b-83c5-8207eeb2955e'
$b = 'notes\aletheia\fde80ef3-27c7-4640-bbe5-bfc9c2ade798'
$env:OPENBLAS_NUM_THREADS = '1'; $env:OMP_NUM_THREADS = '1'
foreach ($s in 'direct', 'archive', 'review_1_checks') {
    & $p -B "$o\$s.py"; if ($LASTEXITCODE) { throw "$s failed" }
}
& $p -B "$o\review_1_checks.py" --team-replay
if ($LASTEXITCODE) { throw 'Team replay failed' }
& $p -B "$b\check_census.py"
if ($LASTEXITCODE) { throw 'Binary census replay failed' }
```

The team replay redirects logging to stdout so the evidence files are
not modified. No timeout, floating-point SDP, or restricted SAT instance
is used to infer nonexistence. The combined result is not a formal proof:
the binary phase half inherits the native lattice implementation and
solver calls without individual proof traces noted in its referee report.
The result says nothing about other supports unless contained in one of
the specified cosets, or about unrestricted AME(8,4) existence.
