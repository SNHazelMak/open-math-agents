## Session 1 — approach 9, round 3

**Plan.** Catalogue period subgroups of dimension 0–5 up to site permutations and affine alphabet changes. Use a translated root, distance and rectangle pruning, then CaDiCaL195 with sequential counters, global exclusion of distances one and two, root rectangles and disjoint triple companions. Check UNSAT traces in-process with drat-trim. Run the previous rooted and exact dyadic pipeline on SAT supports. A single SAT support does not exhaust a frame. No k=4 work. Only the two permitted states can initialize the incumbent. From `research\ame84`:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d='teams\bdeac5f1-b4c3-4fa7-836c-772887b8477d\r2-support'
& $py -B -X faulthandler "$d\run_supervised.py" --seconds 8990 --seed 249633
```

The job enables faulthandler itself. Python exceptions are supervised in process, not native failures. SQLite commits the catalogue by batches and the result of each attempt; a kill leaves an uncommitted attempt unknown. Production uses 1,000,000 conflicts, no decision cap. Frame generation gets up to 1,800 seconds; the dry run had a scheduling bug giving all leftover generation time to rank 5 instead of half (fixed). Higher-rank frames with many short periods are prioritized. A checked exclusion concerns **all** supports containing that subgroup; the subgroups are not disjoint cases of exact stabilizer rank.

**Verified (exact reduction, conditional on the previous distance and fibre lemmas).** The two binary generator columns per site specify a subspace of dimension 0, 1 or 2 in the dual of the parameter space. All generating pairs for that subspace are related by a local invertible two-bit transformation. Translations do not change periods. Thus it suffices to classify multisets of eight such subspaces up to invertible row changes. The colored graph on zero, nonzero points, and their three-point lines with point-line incidence has just this group: every automorphism preserves the third point x+y, hence addition, and conversely. Each node's multiplicity refines its color. Extend by orbit representatives; canonical BLISS ordering of points followed by greedy basis selection gives an invariant generating-coordinate key. Equal keys imply equivalence by the basis maps. This uses igraph 1.0.0's new-to-old permutation convention. At any prefix, even filling all remaining sites must give weight at least three for each nonzero parameter and union size at least five for any two independent parameters. Otherwise a single four-site fibre contains at least four words. These bounds are hereditary so prefix rejection cannot lose a valid completion.

**Verified (exact pruning).** At zero any side containing a nonzero period is saturated. Forbid every non-period word on those sides and every word of weight one or two, then close the forbidden set under the periods. Every pair of complementary sides must still admit nonzero x,y with x+y allowed, by the rectangle property. Each weight-three period needs an allowed weight-three partner on disjoint sites: in the identical eight-context fibre, the five matches at the root have at most four opposite-color targets, so one agrees on two coordinates, exactly two by distance. The SAT implication applies to arbitrary selected triples, not just periods. The dry proof frame below already fails this last direct test. The test and canonical counts can be reproduced with:

```powershell
& $py -B -c "import sys;sys.path.insert(0,r'$d');import round3 as r;print(r.prune([17887,21887,6143,21845,5802]));print([sum(1 for _ in r.frames.catalogue(d)) for d in range(4)])"
```

**Verified (finite counts and re-score).** Real supervised 60-second dry run (replace 8990 by 60, seed by 249632, clean database; dry-only cap 300 decisions) logged exit zero, normalized incumbent max_err 0.4641016151377555, 1, 6, 83, 1960 canonical frames in dimensions 0–3, and a partial 7155 frames in dimension 5. No dimension-4 count in that run. The low-rank counts were reproduced after compacting keys. No AME hit. These counts are not support exclusions.

**Verified (checked proofs).** Historical `proof-1797931494544916100.drat.gz` checked against regenerated original CNF (`check.historical`), 4,644 core lemmas, 2,859,866 resolution steps. New `proof-1797941130717188800.drat.gz` for period basis 17887,21887,6143,21845,5802 verified by unit propagation, 1,472 core clauses. See `checker.log` and `progress.jsonl`. Recheck both:

```powershell
& $py -B -c "import sys,time;sys.path.insert(0,r'$d');import round3 as r;s=r.s;s.start=time.monotonic();s.end=float('inf');s.logfile=s.OUT/'audit.jsonl';print(r.check.historical(s));b=r.dual([17887,21887,6143,21845,5802]);from pysat.formula import CNF;c=CNF();r.encode(b,s.syndrome(b),c);c.to_file(str(s.OUT/'input.cnf'));print(r.check.native(s,s.OUT/'proof-1797941130717188800.drat.gz'))"
```

**Numerical (scope).** Classification incomplete. `frames.db` stores generated rows with status, `frontier` records generation completion. Unknown counts in logs are **generated only**. The following is the exact lazy unresolved list, including any as-yet ungenerated suffix and SAT frames; full materialization may be very lengthy. A timeout, missing proof, or incomplete catalogue is never an exclusion.

```powershell
& $py -B -c "import sys,json;sys.path.insert(0,r'$d');import frames;f=open(frames.OUT/'unresolved.jsonl','w');[None for d in range(6) for b,t in frames.unresolved(d) if not f.write(json.dumps([d,b,t])+'\n')];f.close()"
```

For a fresh local setup, run `& $py -B -m pip install --only-binary=:all: --target vendor igraph==1.0.0` and `.\build.ps1` from the team directory. Upstream MIT `drat-trim.c` from https://raw.githubusercontent.com/marijnheule/drat-trim/master/drat-trim.c SHA256 D834B649F437E091597F5347F259B9F681087F89CA0844D0CEE250A1A1A0C2EE; `checker.c` only wraps it for MSVC and in-process logging. Python fallback checks RUP only; non-RUP is unknown.
