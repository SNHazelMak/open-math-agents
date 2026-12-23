
- Numerical: orbit00 open; {'restarts': 1320, 'conflicts': 25001, 'decisions': 176054, 'propagations': 101814708}. Reproduce: job command below with `--case 0`.

## Session 1: conditional exclusion by transport orbit

Plan: use one distance-three pair, not a period frame. Split by the *entire*
common-context set W of its two triple patterns. Run an independent rank-zero
membership CNF for each orbit, adding global cut constraints lazily. No state
warm starts. All 39 orbits remain open at submission; no exclusion is inferred
from conflicts. The specified older k3-exclude directory was absent.

Reproduce from `research\ame84` in PowerShell:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$script='teams\63c704de-cced-43d2-9af5-0790e8d97e12\k3-exclude\exclude.py'
& $py -X faulthandler -B $script --audit
& $py -X faulthandler -B $script --case 0 --seconds 60 --chunk 25000
& $py -X faulthandler -B $script --seconds 14280 --budget 10000000
```

Numerical: the second command was the smoke configuration. The 60 s deadline
is tested between solver chunks: building took 42.91 s and the initial chunk
returned at 134.23 s (1,131,018 variables, 9,402,156 clauses). Production
checks every 2,500 conflicts instead, divides remaining time among unstarted
orbits and caps each at ten million conflicts, not a guarantee of reaching
that many. See `run.log` for counts, case identities and errors. Unreached
cases, exceptions and failures of certificate replay count as OPEN.

### Verified (exact): 2 + 37 covering patterns, not exclusions

Inputs: `notes\qed\r2h1-all-k-11401b0f\plan.md` L1/L2 and
`L4\proof_gpt63astra_r1.md` §1 (the 252 vs 245 count rules out
minimum distance four). Therefore choose a distance-three pair, permute
sites to bring its differences first, and relabel letters independently to
make its patterns 000 and 111. These permutations preserve balance and
transport every rectangle and character by coordinate renaming. L1 gives
W size 6 or 8, one connected bipartite component with sides of size n=3
or 4. At each of the five remaining sites each used letter occurs once
per side: the site defines a matching from X to Y. Name letters according
to X so X consists of the n constant words. Then Y word i has letters
`p.index(i)` for the five bijections p. Distance at least three means no
X,Y pair can occur in more than two matchings. Same-side distances are five.

`patterns` enumerates sorted multisets of five permutations with one
identity (renaming Y makes any selected matching identity); it discards
only repeated pairs above two and already seen representations. For either
side order (inversion for reversal), any distinguished matching ref and
any new X order r, the new Y order must be ref composed with r. Therefore
the marked images, sorted to forget coordinate order, exhaust the possible
renamings including ties. The audit command gives two size-six and 37
size-eight representatives and checks distances of all 12 or 16 lifted
words. A global witness can occur under more than one case by choosing
different pairs. This is a cover, not a claim of disjoint support classes.

### Verified (exact implications): clause ledger

Words use the low two bits for site 0; variable x+1 means membership.
No subgroup, linearity, sign-only or period assumption. The k=2 rank-zero
reference is `notes\aletheia\a212cd40-b55d-46fd-b0db-b5fc386a23cc\encode.py`;
no degree-two letter split or unique-partner condition is imported.

* `build`: unit clauses for the normalized lifts and negatives at all
  distances one or two from them (L1). Outside W forbid the conjunction
  of the two lifts, by the definition of the full common-context set.
* `group`: OR equivalence (each child implies parent, parent implies
  disjunction) and pairwise negative clauses. First omit one site, then
  a second; all 28 omitted pairs occur. A six-site projection is injective
  by L1, and conversely two distinct words at distance ≤2 would collide
  on at least one such projection. Reusing first-level ORs is exact.
* `exact`: threshold j for a prefix is old threshold j OR (current literal
  AND old threshold j−1), with threshold 0 true, unattained thresholds
  false. Use both implications, forbid overflow and require final k.
  In each four-site fibre, choose two additional sites; exactly three
  of the 16 six-site projections must occur since lifts are unique. All
  70 orientations are included, hence the support size is 768.
* `overlap`: for distinct rows the joint-column bit is the AND of the two
  membership literals (all three clauses); dead endpoints are omitted.
  Require exactly two for known intersecting rows; otherwise append the
  same slack bit twice before requiring two, permitting zero or two.
  Enforce eagerly on every pair from fixed lifts sharing a column in each
  orientation. `inspect` adds every violated pair in both orientations on
  any model and solves again. This finite lazy CNF enforces the full L1
  block condition: degree three and overlap 0/2 in both directions imply
  precisely K4,4 minus matching components by L1. Odd overlaps already
  fail L2 for every labeling (antipodal bins have even total).
* Eager block completion: given fixed (p,w),(q,w), any third row r in
  column w, and any column u present at p but not q, force (r,u). Indeed
  u is in that component and q is its unique missing row. The clause is
  `not (p,u) OR (q,u) OR not (r,w) OR (r,u)`; also swap p,q. Cases with
  dead antecedents need no clause.
* On a globally regular model every common pair u,v forces the L2
  congruence `z(p,u)-z(q,u)-z(p,v)+z(q,v)=2^743 mod 2^744`. One
  orientation per cut suffices. `labels` normalizes the lowest 2-adic
  valuation coefficient (least index on ties) by an odd unit. Eliminate
  repeated pivots by subtracting multiples of the smaller power-of-two
  pivot row, exchanging stored and incoming rows if necessary. These
  operations preserve the solution set. Reject indivisible RHS or a
  nonzero RHS on the zero row. After dividing by each pivot, rows are
  upper triangular modulo two, so descending index solves each successive
  bit, ignoring exhausted precisions and fixing free bits zero. Recheck
  every equation exactly. Audit includes a telescoping inconsistent
  triple and consistent two-equation subsystem. A failed support is logged
  in `.rejects` and blocked by the disjunction of its 768 negated members
  (fixed size). A successful one is normalized and scored only by
  `Problem(8,4).metrics(state)["max_err"]`, with exact labels in hit JSON.
* UNSAT handling: record binary DRAT directly in this directory. Ignore
  deletions and replay every addition against the final CNF plus earlier
  additions by Glucose4 propagation under its negation. The final CNF
  includes any lazy clauses; strengthening preserves RUP. Require empty
  clause and emit DIMACS-style addition-only `.rup`; non-RUP traces are
  not accepted. CNF/DRAT/RUP are ignored by git. Run a specific orbit
  with `--case N` in a fresh copy to avoid overwriting certificates.

- Numerical: orbit00 open; {'restarts': 3805, 'conflicts': 80042, 'decisions': 468373, 'propagations': 360526851}. Reproduce: job command with `--case 0`.

- Numerical: orbit01 open; {'restarts': 3644, 'conflicts': 70039, 'decisions': 405717, 'propagations': 347522729}. Reproduce: job command with `--case 1`.

- Numerical: orbit02 open; {'restarts': 3659, 'conflicts': 67536, 'decisions': 420709, 'propagations': 338238545}. Reproduce: job command with `--case 2`.

- Numerical: orbit03 open; {'restarts': 2456, 'conflicts': 57521, 'decisions': 309633, 'propagations': 268170280}. Reproduce: job command with `--case 3`.

- Numerical: orbit04 open; {'restarts': 3570, 'conflicts': 62525, 'decisions': 394348, 'propagations': 302799309}. Reproduce: job command with `--case 4`.

- Numerical: orbit05 open; {'restarts': 2487, 'conflicts': 50021, 'decisions': 298285, 'propagations': 248372982}. Reproduce: job command with `--case 5`.

- Numerical: orbit06 open; {'restarts': 2022, 'conflicts': 42539, 'decisions': 246168, 'propagations': 210253287}. Reproduce: job command with `--case 6`.

- Numerical: orbit07 open; {'restarts': 2292, 'conflicts': 40014, 'decisions': 262129, 'propagations': 190671788}. Reproduce: job command with `--case 7`.

- Numerical: orbit08 open; {'restarts': 2689, 'conflicts': 50022, 'decisions': 310818, 'propagations': 239424306}. Reproduce: job command with `--case 8`.

- Numerical: orbit09 open; {'restarts': 3323, 'conflicts': 52517, 'decisions': 331922, 'propagations': 277163849}. Reproduce: job command with `--case 9`.

- Numerical: orbit10 open; {'restarts': 4353, 'conflicts': 72533, 'decisions': 471022, 'propagations': 340628135}. Reproduce: job command with `--case 10`.

- Numerical: orbit11 open; {'restarts': 3172, 'conflicts': 62518, 'decisions': 370971, 'propagations': 300965929}. Reproduce: job command with `--case 11`.

- Numerical: orbit12 open; {'restarts': 3731, 'conflicts': 77527, 'decisions': 463943, 'propagations': 300875557}. Reproduce: job command with `--case 12`.

- Numerical: orbit13 open; {'restarts': 3724, 'conflicts': 70041, 'decisions': 422410, 'propagations': 340879831}. Reproduce: job command with `--case 13`.

- Numerical: orbit14 open; {'restarts': 3448, 'conflicts': 92529, 'decisions': 454555, 'propagations': 413998226}. Reproduce: job command with `--case 14`.

- Numerical: orbit15 open; {'restarts': 4468, 'conflicts': 72523, 'decisions': 477552, 'propagations': 366317616}. Reproduce: job command with `--case 15`.

- Numerical: orbit16 open; {'restarts': 3960, 'conflicts': 92540, 'decisions': 524083, 'propagations': 382673390}. Reproduce: job command with `--case 16`.

- Numerical: orbit17 open; {'restarts': 4173, 'conflicts': 85027, 'decisions': 519206, 'propagations': 404269246}. Reproduce: job command with `--case 17`.

- Numerical: orbit18 open; {'restarts': 5244, 'conflicts': 90048, 'decisions': 542401, 'propagations': 420034149}. Reproduce: job command with `--case 18`.

- Numerical: orbit19 open; {'restarts': 3478, 'conflicts': 67529, 'decisions': 413410, 'propagations': 321824239}. Reproduce: job command with `--case 19`.

- Numerical: orbit20 open; {'restarts': 1739, 'conflicts': 52516, 'decisions': 243305, 'propagations': 222920231}. Reproduce: job command with `--case 20`.

- Numerical: orbit21 open; {'restarts': 2171, 'conflicts': 37522, 'decisions': 249321, 'propagations': 191710408}. Reproduce: job command with `--case 21`.

- Numerical: orbit22 open; {'restarts': 2255, 'conflicts': 40019, 'decisions': 244693, 'propagations': 201423176}. Reproduce: job command with `--case 22`.

- Numerical: orbit23 open; {'restarts': 2579, 'conflicts': 50018, 'decisions': 303178, 'propagations': 249741030}. Reproduce: job command with `--case 23`.

- Numerical: orbit24 open; {'restarts': 3027, 'conflicts': 67526, 'decisions': 381320, 'propagations': 304869116}. Reproduce: job command with `--case 24`.

- Numerical: orbit25 open; {'restarts': 4632, 'conflicts': 82535, 'decisions': 495286, 'propagations': 379418722}. Reproduce: job command with `--case 25`.

- Numerical: orbit26 open; {'restarts': 5459, 'conflicts': 110050, 'decisions': 610373, 'propagations': 489651618}. Reproduce: job command with `--case 26`.

- Numerical: orbit27 open; {'restarts': 5628, 'conflicts': 92552, 'decisions': 577706, 'propagations': 455665911}. Reproduce: job command with `--case 27`.

- Numerical: orbit28 open; {'restarts': 6291, 'conflicts': 110046, 'decisions': 711782, 'propagations': 546304953}. Reproduce: job command with `--case 28`.

- Numerical: orbit29 open; {'restarts': 7148, 'conflicts': 177564, 'decisions': 916423, 'propagations': 709357675}. Reproduce: job command with `--case 29`.

- Numerical: orbit30 open; {'restarts': 7513, 'conflicts': 137560, 'decisions': 913400, 'propagations': 634127553}. Reproduce: job command with `--case 30`.

- Numerical: orbit31 open; {'restarts': 5253, 'conflicts': 150061, 'decisions': 730160, 'propagations': 660286921}. Reproduce: job command with `--case 31`.

- Numerical: orbit32 open; {'restarts': 6819, 'conflicts': 145058, 'decisions': 765761, 'propagations': 591491465}. Reproduce: job command with `--case 32`.

- Numerical: orbit33 open; {'restarts': 4515, 'conflicts': 92542, 'decisions': 539952, 'propagations': 434928524}. Reproduce: job command with `--case 33`.

- Numerical: orbit34 open; {'restarts': 4115, 'conflicts': 75034, 'decisions': 469444, 'propagations': 373360134}. Reproduce: job command with `--case 34`.

- Numerical: orbit35 open; {'restarts': 5289, 'conflicts': 90036, 'decisions': 593672, 'propagations': 383817886}. Reproduce: job command with `--case 35`.

- Numerical: orbit36 open; {'restarts': 4668, 'conflicts': 85047, 'decisions': 528255, 'propagations': 392372425}. Reproduce: job command with `--case 36`.

- Numerical: orbit37 open; {'restarts': 5239, 'conflicts': 87533, 'decisions': 580272, 'propagations': 428538778}. Reproduce: job command with `--case 37`.

- Numerical: orbit38 open; {'restarts': 5582, 'conflicts': 112549, 'decisions': 678627, 'propagations': 477885631}. Reproduce: job command with `--case 38`.
