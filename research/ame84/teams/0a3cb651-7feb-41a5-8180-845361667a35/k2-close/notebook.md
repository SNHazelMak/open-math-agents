## Session 1 — residual k=2 H1 frames

**Plan.** Reproduce the 24 referee exclusions, then sweep the full residual in rank order for cheap exact necessary conditions before spending conflicts. Run CaDiCaL195 in rank order, prioritizing short periods within rank. The requested earlier `bdeac5f1…\k2-close` was absent. Adapted the authorized `r2-support` supervisor, scoring, matching, dyadic solver and MSVC drat-trim wrapper, and the referee's `review_rectangles.py`. No catalogue database, solver results or saved states are imported from prior teams.

From `research\ame84`, PowerShell:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d='teams\0a3cb651-7feb-41a5-8180-845361667a35\k2-close'
# Only on a fresh checkout without k2proof.dll, before starting Python:
Push-Location $d; .\build.ps1; Pop-Location
& $py -B -X faulthandler "$d\run_supervised.py" --seconds 10790
Get-Content "$d\counts.json"
& $py -B "$d\audit_filters.py"
& $py -B "$d\run_supervised.py" --recheck 2-00014
```

**Verified (exact, conditional on the reviewed H1 lemmas).** Frame IDs are rank and one-based original line in `67288686…\unresolved{d}.jsonl`, not positions after filtering. The referee witness set matches the 24 exclusion rows; residual counts 1,5,60,1156,23478,0. Every nonzero period has weight at least four, so the disjoint-triple implication is vacuous here. Translate any endpoint to zero. If a difference x occurs, the translated support contains P and x+P. Their union may have no nonzero word below weight four, no two different weight-four words with the same support (the zero fibre would overflow), and no repeated complementary diagonal (reviewed obstruction). Test all 81 possible partners per side. Complementary partners must also have a permitted XOR. Rejecting a coset as a difference is independent of the chosen root.

**Verified (exact computation).** In the real 60-second supervised dry start, the first filter alone excluded 588 further frames. `audit_filters.py` independently replayed every recorded cut in Python: in all 588 one side already has zero possible partners. For rank two `[341,682]` all three nonzero periods are distinct constant letters on five sites, zero elsewhere. A required partner supported on the first four uses some letter at least twice, hence has distance at most three from that constant period. This argument needs no phases.

|Rank|Filter|Checked UNSAT|Open after dry start|
|--:|--:|--:|--:|
|0|0|0|1|
|1|0|0|5|
|2|1|0|59|
|3|12|0|1144|
|4|575|0|22903|
|5|0|0|0|

**Verified (exact reduction, added after dry start).** Starting from the preceding difference superset D, also remove every nonzero weight below four and its entire P-coset. For each x in D, on each exact four-site mask require at least one y in D with x+y in D; on each five-site mask require at least two. Indeed at an endpoint of x, fixing the three outside letters leaves eight support words by balance. One is the root and exactly five more are the unique partners on the five four-subsets. The other two differ on all five sites. Every such partner differs from the other endpoint by x+y. Removal of x therefore preserves all actual differences. D is P-invariant so one representative per coset suffices: the leading positions of nonzero periods are the echelon pivots; clearing those gives a transversal. Iterate to stability at ranks 2–4. If a domain has exactly the required cardinality, every member translates **every** root into the support, so is a period. At rank four a forced member outside P contradicts the reviewed rank bound.

**Verified (exact sample, not added to the dry ledger).** Last 100 original rank-four lines: 3 already referee-excluded; of 97 residuals, 1 empty rectangle, 69 insufficient domains, 10 fifth periods, 17 still open. Reproduce (no assumption of representativeness):

```powershell
@'
import sys,collections
sys.path.insert(0,sys.argv[1]);import close_frames as c
z=collections.Counter()
for line in (c.NOTES/'unresolved4.jsonl').read_text().splitlines()[-100:]:
    b=c.json.loads(line)
    if not c.witness(c.s.span(b).tolist()):
        z[(c.prune(b)[0] or 'open').rsplit('_',1)[0]]+=1
print(z)
'@ | & $py -B - $d
```

**Verified (encoding argument).** Full words share a variable per P-coset. On 7, 6 and 5 sites take one occupancy variable per projected orbit. The four one-symbol extensions in a chosen larger projection partition each fibre, and at most one can occur by distance four. Encode OR and pairwise exclusion. On all four-site assignments require exactly two of the four five-site extensions, retaining multiplicities even if projected variables coincide. Root partners have sequential counters and complementary pairs imply their diagonal. At each site permutations of letters unused by P fix P pointwise and zero, allowing just the least unused letter if the first incident root partner uses any unused letter. The filters are invariant under these permutations. These are necessary conditions, not full H1. A SAT model is checked for all matching rectangles; an odd intersection immediately precludes matching. Otherwise run rooted colouring and exact power-of-two elimination, then `Problem(8,4).metrics` and save hits below 1e-12. SAT is always open in the ledger.

**Numerical / operational.** `--seconds 60` completed with exit zero on the initial filter, scoring the normalized incumbent at 0.46410161513775516. A separate 24-second deadline smoke of `c.attempt('0-00001',[],c.prune([])[1])` after setting `c.s.start=time.monotonic(); c.s.end=c.s.start+24; c.s.logfile=c.OUT/'progress.jsonl'` reached 4,003 conflicts and returned unknown; the shell was stopped after the result. No frame proof or hit claimed. The in-process checker verified the four binary clauses forbidding every assignment of two variables twice (plumbing test only). A wall deadline can leave substantial work open.

**Plan / replay.** One million cumulative conflicts per frame, sliced for logging; no subprocess, assumptions or SAT-blocking clauses. Stream binary DRAT into gzip and regenerate deterministic DIMACS for native drat-trim (`-i`, binary Windows file mode, reduced initial table, extra cleanup); require successful return and `s VERIFIED`. `--recheck <frame>` regenerates a filter result or checks a proof and its SHA-256 and DIMACS hash. PySAT 1.9.dev25. Only filter and checked_UNSAT close frames. Last complete ledger row wins; a torn tail is truncated, prior open passes are queued, and budget/unchecked/SAT rows are retried after fresh work. `counts.json` is refreshed periodically and after SAT attempts. Killed attempts remain open. Re-run the same command to resume; no claim of complete exclusion or of new AME states.
