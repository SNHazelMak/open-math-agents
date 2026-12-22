## R2.H1 / k=2 — continuation, session 1

**Plan.** Replay the reviewed catalogue from `notes\aletheia\67288686-1692-47aa-b62b-bfec5ca3de72`, including the original 588 empty-rectangle tests. Recompute every difference fixpoint, adding a paired refinement, and record each terminal sweep. Then run CaDiCaL195 in increasing dimension, with one million cumulative conflicts per frame, requiring a checked proof for UNSAT. No timeout or SAT result closes a frame. This tests period subgroups, not necessarily the full period group.

**Verified (exact deduction conditional on the refereed results).** Write addition as XOR of two-bit letters, and support as the nonzero site set. By the cited draft §§1–2 and referee report, each four-site assignment occurs twice in C, minimum distance is four, and each balanced cut consists of squares. For a proposed subgroup P of periods set Δ=C+C. It includes P and is P-invariant. Whenever x occurs as a difference, translating an endpoint to zero gives a support containing P and x+P. Thus a candidate superset D of Δ can initially exclude:

* any coset containing a nonzero word of weight below four;
* any coset for which P union that coset contains two distinct weight-four words with identical site support (the complementary zero fibre would have at least three words), or two different complementary pairs of weight-four words with equal XOR. In the latter case the square condition forces the same diagonal at zero for two cuts, forbidden by the referee's additional rectangle obstruction.

The latter test only needs cosets meeting weight four, since P itself passes. For each complementary pair of four-site masks a root must have partners y and z on the respective masks and their diagonal y+z, all in D. The initial `empty_rectangle` test uses a possibly weaker superset (low weights checked directly on the diagonal). It is sweep 0.

**Verified (exact iterated quota).** For exact mask T let D_T be those elements of D with that support. For every root c in C there is exactly one word in C+c on each exact four-mask: fix the four outside letters to those of c, remove c itself and use distance four. On a five-mask fix the three outside letters. Summing balance over one more letter gives eight words: the root, the five distinct four-mask partners, and exactly two remaining words of exact support T. Put q(T)=1 or 2 respectively. For every x in Δ choose c with c+x in C. All q(T) partners y in C+c belong to D_T and satisfy x+y in Δ, so necessarily

    |{y in D_T : x+y in D}| >= q(T).

If false for any T, delete x+P from D. The inequality is unchanged under x → x+p since D is P-invariant. Every deletion preserves Δ by induction, including sequential in-place deletions. At x=0 failure excludes the frame. If |D_T|=q(T), every root must use every y in D_T: C+y is contained in C and hence equals C. At dimension four a y outside P would supply a fifth independent period, contrary to the reviewed rank bound (draft §5). This `fifth_period` test does not assume that P was the full group.

**Verified (exact paired refinement).** Individual membership can overcount mutually inconsistent witnesses. After the ordinary fixpoint, for ranks three and four:

* For five-sites require **distinct** y,z in D_T with x+y, x+z and y+z all in D. The first two are differences to the other endpoint, the third is the difference between the two partners. Do **not** require x+y+z here.
* For a four-mask require y in D_T and z in D_complement with x+y, x+z, y+z and x+y+z in D. The two unique partners at c belong to one square, so c+y+z belongs to C, which proves both extra conditions.

Apply these tests only when |D_T| ≤ 12 at sweep start (skipping tests only weakens rejection). Alternate with basic quotas to stability, never adding back a word. `iteration` counts outer C sweeps starting at 1 including the first unchanged basic sweep before entering `paired`; the recorded stage distinguishes a basic quota failure downstream of a paired deletion. Masks 1–70 and 71–126 follow lexicographic combinations of sites 0–7 of sizes four and five respectively, site 0 the low bits. Each sweep rebuilds domains, sorts masks stably by length and visits x in ascending order with pivot bits clear. These are a transversal since the leading bits of all nonzero periods give precisely the distinct echelon pivots. Even within a sweep live tests consult the updated exclusions. The synchronous independent replay in `audit_pair.py` may therefore take a different number of rounds.

**Verified (exact provenance and dry run).** The authorized earlier `0a3cb651…\k2-close` ledger actually has a later completed quota sweep beyond its notebook's dry sample. It has 24,700 first-pass records and three solver attempts (two budget, one deadline). Recounting gives the following; no old ledger row was imported for closure.

|dimension|initial rectangle|quota shortage|fifth period|checked UNSAT|open before paired refinement|
|---:|---:|---:|---:|---:|---:|
|0|0|0|0|0|1|
|1|0|0|0|0|5|
|2|1|0|0|0|59|
|3|12|11|0|0|1133|
|4|575|5376|2964|0|14563|
|5|0|0|0|0|0|

**Verified (exact dry-prefix results).** The real supervised 60-second run exited zero after 6,300 records through `4-05090`. The following counts are local only; unprocessed rows count as open. All 19 paired exclusions were **open in the earlier ledger**. In particular `3-01044`, generators `[4549,5202,5288]`, fails on four-mask 2 at sweep 8. Independently replayed this and `4-00380`, `4-00387` in NumPy. This already lowers the combined open upper bounds at ranks three and four to 1,132 and 14,545 respectively.

|dimension|initial rectangle|basic shortage / fifth|paired shortage / fifth / no pair|checked UNSAT|local open|
|---:|---:|---:|---:|---:|---:|
|0|0|0 / 0|0 / 0 / 0|0|1|
|1|0|0 / 0|0 / 0 / 0|0|5|
|2|1|0 / 0|0 / 0 / 0|0|59|
|3|12|11 / 0|1 / 0 / 0|0|1132|
|4|94|485 / 94|14 / 2 / 2|0|22787|
|5|0|0 / 0|0 / 0 / 0|0|0|

**Verified (encoding rationale).** Adapted the authorized earlier team's supervisor, C filters, in-process drat-trim wrapper, certificate regeneration, solver and support code. Each P-coset has one membership literal. OR plus pairwise exclusion over one-symbol extensions encodes occupied projections down to five sites (injective by distance); exactly two extensions at four sites retain multiplicities. Root partners are unique and complementary partners imply their diagonal. At each site rename symbols not used by P in order of first appearance among the ordered root partners; prefix OR variables enforce this. These permutations fix 0, are binary linear on the four-letter alphabet, and fix P pointwise, so preserve the conditions. This breaks more symmetry than the previous first-incident test. A SAT model is checked for odd intersections, then rooted colouring at every root and modular elimination at powers of two up through 2^513. For index two there are no four-way choices. A hit needs `Problem(8,4).metrics` maximum error below 1e-12; save exact labels with modulus and state. UNSAT requires binary DRAT checked against regenerated DIMACS with successful drat-trim status and `s VERIFIED`. Proof and DIMACS hashes are recorded.

**Numerical / operational.** The sole dry incumbent scored 0.4641016151377568 after normalization. A separate short solver smoke reached 4,004 conflicts on rank zero (unknown); the shell was stopped after it returned the deadline outcome. The checker accepted the synthetic four binary clauses forbidding all assignments to two variables, not a frame proof. No AME hit or frame UNSAT claimed. Job time is 10,730 s including imports, with five native filter workers plus main, single-thread BLAS, then one SAT process in the same interpreter. A solver slice can overrun the internal deadline. Resume by rerunning: last complete ledger row wins, interrupted attempts stay open. `counts.json` is refreshed every 100 filters and after solver results.

**Reproduction** from `research\ame84` in PowerShell. The dry prefix can be inspected even after resume by taking the first 6,300 lines. The DLL has been built locally; rebuild before launch on a clean checkout.

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d='teams\60b1db30-7300-47e5-9b2c-e8fcac54d355\k2-close'
$old='teams\0a3cb651-7feb-41a5-8180-845361667a35\k2-close'
Push-Location $d; .\build.ps1; Pop-Location
& $py -B "$d\run_supervised.py" --seconds 60
& $py -B "$d\audit_pair.py" 3-01044 4-00380 4-00387
& $py -B "$d\run_supervised.py" --recheck 3-01044
@'
import sys,json,collections,itertools
old={r['frame']:r for r in map(json.loads,open(sys.argv[1]))}
dry=list(itertools.islice(map(json.loads,open(sys.argv[2])),6300))
for rows in (old.values(),dry):
    print(collections.Counter((len(r['basis']),r.get('stage'),r['method'].rsplit('_',1)[0] if r['result']=='filter' else r['result']) for r in rows))
print(collections.Counter((len(r['basis']),old[r['frame']]['result']) for r in dry if r['stage']=='paired' and r['result']=='filter'))
'@ | & $py -B - "$old\ledger.jsonl" "$d\ledger.jsonl"
& $py -B "$d\run_supervised.py" --seconds 10730
Get-Content "$d\counts.json"
```
