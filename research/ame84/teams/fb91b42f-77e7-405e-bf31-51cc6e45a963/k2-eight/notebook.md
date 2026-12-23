# Session 1 — targeted multiplicity-two continuation

**Plan.** Replay the prior `0-00001` binary trace first, without changing a single DIMACS byte. Then perform independent subgroup checks in order `2-00001`, `2-00002`, `2-00011`, `2-00005`, `1-00002` (smaller live domains, then descending previous conflicts). Preserve `1-00001` and `2-00003` as inherited checker results, not new checks. One in-process CaDiCaL195, ten million conflict ceiling per attempt, up to 2440 s each, allocating remaining time dynamically with 600 s held for final checking. Timeouts are open, not a guarantee of reaching the conflict ceiling. Use remaining slack for focused mode, seed 73. No state search. On SAT, reconstruct, check all forced rectangles and rooted colours, solve phase congruences, then rescore; only engine error below `1e-12` is a hit. Atomic status and ledger distinguish pending traces from verified closures. Native checking requires return zero and `s VERIFIED`. Logs and hashes in `progress.jsonl`; checker logs, CNF, DLL and DRAT stay local.

**Verified (exact implication, conditional on the encoder and checker).** `0-00001` means the specified subgroup is trivial, **not** that the full period group must be trivial. With empty basis, `projection(65535,p)` assigns a distinct membership variable to every word. There is no negative period assumption. Any witness with additional periods may be translated and canonically relabelled without preserving those additional periods, since the trivial subgroup is preserved automatically. Thus a checked contradiction here would already exclude every multiplicity-two witness under the reviewed H1 hypotheses; the five other checks are independent corroboration. No claim of checker success yet.

**Verified (exact structural deductions).** Use the balance, minimum distance four and square consequences of H1 in `notes\aletheia\589640b1-f10e-466e-ab37-7a8572dea4aa\review_1.md`. Translate any word to zero. Each four-mask has a unique nonzero partner by fixing its complement. Write $n_T$ for extension counts. On six sites $U$, $8n_U$ has mean one and mean square eight by injectivity. Its orthogonal components below degree five are constant one and otherwise zero by balance. Each five-face component $2n_T-1$ has norm squared one and zero conditional average on every proper subset. They are mutually orthogonal by averaging over a coordinate absent in the other face. The residual $8n_U+5-2\sum_T n_T$ is odd with mean square one, hence pointwise $\pm1$. Therefore any absent six-tuple has two or three occupied faces.

For distinct $i,j,k$ omit $j,k$ and change the letter at $i$ to any nonzero value. This six-tuple is absent by distance. Dropping $i$ gives one occupied face, and dropping another site $l$ gives an occupied face exactly when the partner on $i,j,k,l$ uses that letter at $i$ (all four changes necessary). Thus the five partners split $2,2,1$ at $i$.

In a fixed triple fibre with remaining five sites $S$ there are eight words: zero, five partners missing one site apiece, and two words $u,v$ nonzero throughout $S$. Each letter occurs twice per site by four-balance. The four partners nonzero at site $i$ split $2,1,1$ unless $u_i=v_i$, when they split $2,2,0$; call the latter special. Distance allows at most one special site. For fixed $i$, count equal-letter pairs of partners whose masks intersect in a triple containing $i$: by intersection there are $21\cdot2=42$ from the previous paragraph; by union there are $35$ plus the number special at $i$. Hence seven special at each site, totaling 56, so exactly one per five-set. Both counts are already encoded in the predecessor; kept intact.

Re-root at each of the eight words. Each has two distance-five neighbours, and those neighbours agree in one site, so the simple graph is triangle-free and 2-regular: an eight-cycle or two four-cycles. Deleting the root and its two neighbours leaves a five-vertex path or a four-cycle plus isolate on the five partners. For each pair these partners differ at their two missing sites and can agree in at most one remaining site. The new clauses make the edge indicator and three equality indicators exactly-one. A selector requires the induced graph to be one of the four-edge, maximum-degree-two, triangle-free tables on five labelled vertices: 60 paths and 15 cycles with isolate. This applies to each zero-root fibre, not an assumption that all fibres share one type. The unmodified zero and inherited replays never use these extra clauses.

**Verified (symmetry and SAT scope).** Choose a least root partner letter list over the subgroup-preserving symmetry orbit. Ordering unused letters by first occurrence follows because any transposition of two such letters at one site fixes every period, and any permutation of the three nonzero letters is linear over two bits. The site swaps tested fix each generator, and the global letter permutations tested map the span onto itself, as do their inverses. Prefix ties thus impose compatible comparisons. No stronger symmetry was added. At multiplicity two each square gives a forced difference of two diagonal sums equal to half a turn. A rank-$r$ nonzero minor has magnitude at most $2^r$ by row norm two, bounding each Smith invariant's two-adic valuation by 512. In Smith coordinates a consistent half-turn system therefore has a solution modulo $2^{513}$ in units of the inverse modulus (odd factors invert). The solver tests this after small dyadic moduli. Failure on one model does not close a frame.

**Verified (reproduction, not UNSAT).** Supervised 60-second dry start exited zero after 24,092,619 clauses. Second bounded smoke regenerated 548,080 variables and 33,833,515 clauses; SHA-256 matched prior `input.cnf` `cdd718f9d4451a579ec5a88a39ca44d286201a109c50b43d8e5a728844256077`. Prior compressed proof SHA-256 `90b8829e08f515cb67d75dee2669374e0f74a4177378060642e43ee19b24baf2`. Synthetic four-clause checker passed. Strengthened `2-00001` loaded 196,840 variables and 8,257,151 solver clauses, open at 1,000 conflicts. Real replay is deferred to the unattended job because it cannot fit the smoke cap.

**Numerical (re-scored).** Normalized incumbent engine `max_err` 0.4641016151377568. No new candidate in smoke.

Reproduce from `research\ame84` (PowerShell). The prior team is the explicitly supplied source of the checker DLL and trace. The supervisor enables faulthandler into `faults.log` in-process even under the fixed `python -B` launcher. Dry run intentionally does not enter an uninterruptible checker. For independent replay use `--recheck` with a saved proof key.

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d='teams\fb91b42f-77e7-405e-bf31-51cc6e45a963\k2-eight'
$p='teams\eac9d50a-ca2e-46cc-8cc7-a0aea05ea898\k2-eight'
Copy-Item "$p\k2proof.dll","$p\proof-0-00001-1797988269306675600.drat.gz" $d
Get-FileHash "$p\input.cnf","$p\proof-0*.gz"
& $py -B -X faulthandler "$d\run_supervised.py" --seconds 60
@'
import time,sys,os,json
sys.path.insert(0,sys.argv[1]); import close_frames as c
s=c.s;s.start=time.monotonic();s.end=s.start+94;s.logfile=c.OUT/'progress.jsonl'
old=json.loads((c.OUT/'status.json').read_text())['0-00001']
c.verify([],c.prune([])[1],c.OUT/old['proof'],'0-00001',dry=True);c.CNF.unlink(missing_ok=True)
k=c.ORDER[0];s.end=s.start+109
s.log(dry_solver=c.attempt(k,c.FRAMES[k],c.prune(c.FRAMES[k])[1],s.end,c.BUDGET,None,{'stable':0,'seed':73}))
clauses=[[1,2],[1,-2],[-1,2],[-1,-2]]
c.CNF.write_text('p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n')
with s.Cadical195(with_proof=True) as sat:
 sat.append_formula(clauses);assert sat.solve() is False;c.pysolvers.flushpr(sat.prfp);sat.prfile.seek(0);c.TRACE.write_bytes(sat.prfile.read())
assert c.DLL.check(*map(os.fsencode,(c.CNF,c.TRACE,c.LOG)))==0 and b's VERIFIED' in c.LOG.read_bytes().splitlines()
s.log(synthetic_checker=True);c.CNF.unlink();c.TRACE.unlink();c.LOG.unlink();os._exit(0)
'@ | & $py -B -X faulthandler - $d
& $py -B -X faulthandler "$d\run_supervised.py" --seconds 14340
Get-Content "$d\status.json"
& $py -B -X faulthandler "$d\run_supervised.py" --recheck 0-00001
```
