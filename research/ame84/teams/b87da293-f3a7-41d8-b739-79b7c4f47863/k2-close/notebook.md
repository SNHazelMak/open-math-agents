## R2.H1 index two, continuation 3 — joint square propagation

**Plan.** Replay the catalogue and preceding `60b1db30…\k2-close` ledger, not any previous state. Test a new finite rooted relaxation on closed cases and every open frame; spend extra nodes on unresolved ranks three and four. Then use CaDiCaL195 in ascending dimension, requiring binary DRAT checked by drat-trim. No support search outside the proof problem. The reviewed input is `notes\aletheia\67288686-1692-47aa-b62b-bfec5ca3de72`, draft §§1–2,5 and review. Old rules in `filters.c` (rectangle, quota, paired, fifth period) are unchanged and separate; the new C filter uses their surviving difference superset on open frames. Thus these new computer-assisted exclusions are conditional on that superset being sound. `audit_joint.py` can independently prove small cases without those rules.

**Verified (exact deduction J1, six-site letter quota).** Fix a root $c$, distinct sites $i,j,k$, and a nonzero two-bit letter $a$. For each of five remaining sites $l$, let $y_l$ be the unique difference from $c$ with support exactly $\{i,j,k,l\}$. Then

$$1\leq \#\{l:(y_l)_i=a\}\leq 2.$$

Indeed four-site balance and distance four imply the asserted uniqueness. Project to the six sites $U$ omitting $j,k$, and change coordinate $i$ of the projected root by $a$. The resulting tuple $t$ is absent by distance. By the reviewed Fourier identity in §2, the exact-support six-site part is pointwise $\pm1$: at $t$ it equals $5-2\sum_{h\in U} n_{U\setminus\{h\}}(t)$, where $n$ counts matching words. Each summand is zero or one by injectivity on five sites. The sum is two or three, with the $i$ summand one from the root. Each remaining summand at $l$ is precisely the occurrence above: any match differs from the root only within $\{i,j,k,l\}$ and hence at all four. Thus the three nonzero letters split $2,2,1$. The C code enforces the upper bound at every selected root (the lower follows on completing five sides). New SAT encodings enforce both bounds at zero with 840 side-letter OR indicators and 504 lists of five indicators. One positive clause and all ten negative triples per list suffice, even if the same coset contributes to multiple sides.

**Verified (exact deduction J2, joint all-root closure).** Write $Q=V/P$, $Y=C/P$ after translation to contain zero. Mark a partial set $A\subseteq Y$, initially $\{0\}$. All tests below are necessary:

1. $|A|\le512/|P|$ and all differences of its members must remain in the allowed superset. Intersect the live cosets with every translate of this superset by a selected member.
2. For each $r\in A$, every weight-four word $y$ with $r+[y]\in A$ is a partner at **any** lift of $r$, since entire cosets belong to $C$. Record these actual words, including $[y]=0$. A second distinct word on the same side violates the fibre size two. Once a side is occupied, delete every other coset offering that side at $r$. Test J1 jointly on these incidences.
3. If two recorded words $y,z$ at $r$ have complementary supports, force $r+[y]+[z]$ into $A$. This is the opposite corner by H1's square condition. Repeat at every selected coset, not just zero, until stable. If a forced member was eliminated, reject the branch.
4. For any missing side at zero, branch over all live cosets represented by a word on that side. If the complementary partner is known, require its diagonal live too. A genuine completion follows at least one such branch. Finishing all 70 sides at zero returns **unknown**, as do budget stops. Only exhausting the entire finite tree excludes the frame. This uses no assumption that $P$ is the entire group of periods.

`joint.c` uses a heap-allocated iterative stack. Clearing the leading bits of the nonzero periods gives a linear transversal; listing it in increasing order compresses the remaining bits, preserving XOR. Coset differences index actual side incidences. Each insertion updates both incident roots and the new root's self incidence. Rollback removes only the recorded first incidence for each affected side. The queue holds distinct cosets: processed entries are already selected. Bounds are 512 selected cosets, 65,536 quotient points, 5,670 four-words, 81 choices per mask and 12 labels per four-word. A search node counts one attempted insertion including the initial zero; forced insertions are not additional nodes. `joint:square_six` denotes J1 and J2 together, not a claim that both are essential for a given exclusion.

**Verified (exact dry prefix).** Prior ledger SHA-256 `89cf5997ee6a1e9b012f0ad27e5cf1fa7e85b086339a2b08172031b4b4f87a4c` includes two more checked dimension-two UNSATs than the prompt snapshot. Prior open counts were **1, 2, 51, 1132, 14430**. No prior SAT row. In the real supervised 60-second run (exit 0), first 840 rows:

* All 11 inherited checked UNSATs remained unknown to the 512-node relaxation, which is compatible with UNSAT. Of nine previous filter closures replayed, six also exhausted using just low-weight exclusions plus J1/J2; three hit the cap. None of these tests makes a SAT claim. Remaining historical filters are scheduled for regression replay with their original reason and iteration asserted.
* All 54 open frames in dimensions zero through two hit 5,000 nodes. **766 of 766 previously open rank-four frames tested exhausted**, ending at `4-00868`. Combined with inherited results this leaves at most **13,664** open at rank four, not a census of the rest. `counts.json` reports only ledgered closures and therefore counts unprocessed inherited cases as open until replay. `4-00214` (basis `[34901,41002,21888,43520]`) exhausted in 57 nodes; independently in 61 nodes in pure Python using only distance, J1/J2 and no earlier filter.
* Separate bounded check: rank-three `[341,1578,21120]` remained unknown after 5,000 nodes. The original trial SAT prefix was slow building large sequential counters, so replaced it with the equivalent small indicator clauses above; generated all 1,451 prefix batches on each of `[]`, `[21845]`, `[21845,170]`. No new SAT proof or AME hit claimed.

**Numerical.** Normalized `evo\best_state.npy` scored `0.4641016151377568` using `Problem(8,4).metrics(state)["max_err"]`. Only this and optional `shared_best.npy` are loaded. `support.py` saves improvements atomically. SAT supports undergo intersection checks, rooted colouring and exact dyadic elimination up to modulus $2^{513}$; only an engine score below $10^{-12}$ yields `HIT-*`.

**Operation.** Initial 50,000 nodes per rank-four and rank-three open frame, then factor-five retries with a nominal 6,000 s reserved for SAT. Five worker threads plus main, single-thread BLAS; SAT sequential with 1,200,000 conflicts per frame, keeping interrupted attempts open. Proof verification regenerates matching DIMACS (legacy encoding for inherited proofs) and requires successful status and `s VERIFIED`. The supervisor enables faulthandler even under the fixed `python -B` launcher, retries Python exceptions, and after joined workers and closed logs skips interpreter teardown: the prior native crash followed an exit-zero log. No child processes; a native abort requires rerunning the job. Last complete ledger entry per frame wins. Rebuild the ignored DLL locally before a fresh checkout run; no build is performed by the job.

**Reproduce** from `research\ame84` in PowerShell:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d='teams\b87da293-f3a7-41d8-b739-79b7c4f47863\k2-close'
Push-Location $d; .\build.ps1; Pop-Location
& $py -B -X faulthandler "$d\run_supervised.py" --seconds 60
Get-Content "$d\ledger.jsonl" -First 840 | ConvertFrom-Json | Group-Object result,stage,joint
& $py -B "$d\audit_joint.py" 4-00214
& $py -B -X faulthandler "$d\run_supervised.py" --recheck 4-00214
@'
import sys,itertools
sys.path.insert(0,sys.argv[1]); import close_frames as c
for b in [[],[21845],[21845,170]]:
    reason,bad,*_=c.prune(b); assert not reason
    print(b,sum(1 for _ in itertools.islice(c.batches(b,bad),1451)))
print(c.screen(dict(result="open",basis=[341,1578,21120]),5000))
'@ | & $py -B - $d
& $py -B -X faulthandler "$d\run_supervised.py" --seconds 10730
Get-Content "$d\counts.json"
```
