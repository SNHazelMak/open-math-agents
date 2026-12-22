# Independent referee report on `draft_1.md`

**Verdict: gap.** The draft's claims as stated survive review: no $k=1$
witness, and every $k=2$ witness has minimum site distance four and at most
four binary translation periods. The frame counts are the exact residual
of the draft's tests, not counts of realizable supports. A further exact
rectangle test below removes 24 of those frames, but the full $k=2$
exclusion is still open.

## Proof and scope checks

- **Hypotheses and companion (proved).** Balance applies to both
  orientations of every cut. At $k=2$ a shared column cannot be matched
  to itself, since that would send zero to one. Thus intersecting rows
  have identical pairs of columns and every cut consists of rectangles.
  By the accepted transport lemma, the two triple profiles at a rooted
  distance-three pair have the same eight contexts. At each of the five
  remaining sites, the fibre counts pair the contexts by equality of
  that site's symbol. In the union of these matchings each edge is a
  difference of integral context-indexed vectors with image one under
  the *same* character. The edges telescope around a closed walk, so
  the union is bipartite. Each matching bijects the sides of its
  component, and there are at most four choices opposite the root.
  Two matchings therefore lead to the same nonzero context. It agrees
  on at least two sites, and cannot agree on three by the distance
  bound. It yields $b$ and the shared fibre yields $a+b$. If $a$ is a
  period, forbidding $b$ throughout its period coset suffices; for a
  general selected $a$, both $b$ and $a+b$ must be allowed. No extension
  of the lattice character to individual words is assumed.
- **Minimum distance (proved).** Independently checked normalization
  $F_S=4^{|S|}n_S/512$ and the orthogonal Fourier decomposition by exact
  site support. Six-site projection is injective already at minimum
  distance three: two lifts would differ on at most two sites. Its
  squared norm is therefore 8. The five-site components are odd
  integers; the six-site component is also pointwise odd since the
  sum subtracts six odd components from $8n_U-1$. Their squared norms
  are each at least 1, which uses the entire nonconstant norm budget.
  Thus $2n_T-1=\pm1$ everywhere on each five-set, not just on average.
  Four-fibre balance then makes the minimum exactly four. The seven-
  and eight-site norms are $32$ and $128$; subtraction gives the
  individual exact-support energies $1,1,3,19$. H1 matching is needed
  upstream to supply minimum distance three, not for this Fourier step.
- **Quotient polynomial and zero case (proved, using a prior exact
  obstruction).** Boolean inclusion-exclusion preserves the needed
  divisibility of the integral coefficients before reduction modulo
  two. On a fixed support set, the cap follows by summing the squares
  of the normalized character means; the lower bound $1/4$ applies in both
  final levels. In the zero case I checked the second moment for
  affine evaluations, the self-orthogonality at length 16 and the
  bound on blocks through a point at length 32. In the latter case all
  blocks are affine three-flats: their doubly even restrictions have
  dimension at most four and separate eight points. Through a fixed
  point, blocks meeting a given block in different planes must have
  their outer planes in the same coset, since their total intersection
  has size four but only two points lie inside the fixed block. With
  two or more intersection-plane types, the cross-type intersection
  condition puts *all* the exterior planes in a single eight-point
  coset. There are at most two disjoint planes per type. Thus the
  bound 15 holds, including the fixed block. At $h=10$ equality makes
  seven types available. For the chosen four blocks the triple XOR is
  nonconstant on the fixed block and supported on at most 16 points,
  so it cannot have weight zero or 16. This checks both halves of
  each asserted good coset of the four-space, not just a single lift.
  I reran the prior `frames.py`: 5,114 input frames, 7,243,339 triangles,
  and **zero four-cliques**.

## Exact computation and independent checks

- **Census.** The local alphabet symmetry induces $\mathrm{GL}(2,2)$
  on each site's block after translations are dropped; row changes
  act simultaneously. A rank-0 or rank-1 site is handled by the same
  span invariant. Prefix pruning cannot repair an excess of zero
  positions on extension. In canonicalization, an ordering witnessing
  a smaller mapped prefix also witnesses a smaller full tuple after
  the other mapped sites are added and sorted. For ties I checked the
  two choices for a line meeting the spanned space in a point and the
  six ordered bases for a disjoint line; the other extensions have
  unique induced maps on the newly spanned space. The direct referee
  script `review_checks.py` enumerates *all* eight-multisets in
  dimensions 0–3, applies explicit full linear groups, and compares
  the resulting **sets**, including the exported generators. This
  checks those ranks without the draft's prefix or tie logic. The
  dimension 4–5 orbit counts are from replay and code audit, not a
  second full implementation at those ranks.
- **Stage tests.** Projection onto the nonpivot bits is injective on
  $P^\perp$, so the elimination on every cut computes its full low
  subspace. If the low vectors did not span, their wedge pairs would
  lie in the strictly smaller exterior square of their span. The polar
  argument and recovery of the linear part by reduction against a low
  basis are thus sound. The graph step uses a genuinely bijective
  projection of the 16 quotient points by Fourier inversion. Every
  independent truth table is tried in the allowed domain; checking
  XOR tables is necessary, not an additional symmetry assumption.
  The floating score only changes branch order. A budget hit would
  retain the case. The cubic test back-substitutes from highest to
  lowest pivot, uses separate counters for each exact support
  mask, and retains all nullities above 20. Neither a passing
  polynomial nor a retained frame is claimed feasible.
- **Replay.** All stages ran to completion, including the draft's
  independent Python search of the final 65 quadratic candidates.
  Confirmed 3,091,010 initial rank-five orbits, 1,238,575 without
  triples, 60,754 survivors of both early rank-five tests, 51 graph
  frames and 65 exhausted charts with no skips (4,188 visits).
  The rank-four buckets were 6,957, 12,202, 23,348 and 153 as stated.
  Both published SHA-256 digests and all five residual JSONL files
  matched. No SAT status is used: the team's final log has 243 checked
  UNSAT statuses at dimension five and none at lower dimensions.
  I did not independently recheck those unused DRAT traces. No
  numerical feasibility result or timeout is counted as an exclusion.

## Additional rectangle obstruction and the exact remaining gap

**Proved.** No full-distance pair can be a rectangle diagonal for two
different balanced cuts in a minimum-distance-four H1 support. Translate
one endpoint to zero and write the other as $t$. The two rectangles
give diagonal pairs $\{a,b\}$ and $\{p,q\}$ with $a+b=p+q=t$ and
complementary four-site supports within each pair. All six words are
distinct. At each site $p$ agrees with exactly one of $a,b$; hence the
supports of $p+a$ and $p+b$ are complementary. Minimum distance four
makes both sets size four. On this balanced cut, the four words
$a,b,p,q$ themselves form a rectangle with diagonal pairs $\{a,b\}$
and $\{p,q\}$. Put $D_{uv}=e_u+e_v$. The three signed lattice vectors

$$
D_{0t}-D_{ab},\qquad D_{ab}-D_{pq},\qquad D_{pq}-D_{0t}
$$

sum to zero but each has character one. This is a contradiction.

**Computer-assisted exact.** A period frame is wholly contained in
the support after translation to zero. For each complementary
weight-four period pair, its XOR is the diagonal of the corresponding
root rectangle; repeating that XOR supplies the six-word obstruction.
`review_rectangles.py` checks every draft residual frame, removing
one in dimension three and 23 in dimension four. The exact remaining
sets are `unresolved0.jsonl` through `unresolved4.jsonl` with the
24 rows in `review_exclusions.jsonl` subtracted, by matching dimension
and generator list. Each exclusion row is `[dimension, generators,
[t, a, b, p, q]]`. The updated counts for dimensions 0–5 are
**1, 5, 60, 1,156, 23,478, 0**. These are the residuals of the
combined tests, not proven realizable exact period groups.

I also tested an exact cubic refinement: with $m_v=4\rho(v)\in\mathbb Z$,
$m_v\bmod2=q_3(v)$, and $m_v^2\bmod4=q_3(v)$. Thus on each support
mask the number of ones of $q_3$ is $0\bmod4$, since the sum of squares
is $16E_T$. `review_congruence.cpp` exhausts this additional condition
at nullity at most 20. All 23,348 previously passing frames still pass;
153 large spaces are still skipped. This refinement changes no count.

The trivial frame remains. Neither the stronger rectangle constraint
nor the replay proves a general index-two exclusion, and neither
addresses $k\ge3$ or settles AME(8,4).

## Reproduction

From this review's directory in PowerShell, with a fresh local replay
directory (all writes stay here):

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
New-Item -ItemType Directory .\referee_replay | Out-Null
Copy-Item -Path .\*.cpp,.\*.py,.\*.ps1 -Destination .\referee_replay
Push-Location .\referee_replay
.\reproduce.ps1
Get-FileHash .\rank5.bin,.\unresolved4.bin
$env:TMP = $env:TEMP = $PWD.Path
& $py -B ..\..\d8f768c9-4aaa-496a-b2ab-b240658d4924\frames.py
.\build.ps1 review_congruence.cpp
.\review_congruence.exe
Pop-Location
& $py -B .\review_checks.py
& $py -B .\review_rectangles.py
```
