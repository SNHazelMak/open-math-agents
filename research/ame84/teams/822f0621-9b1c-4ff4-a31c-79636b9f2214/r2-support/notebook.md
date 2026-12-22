## Session 1 — R2.H1 / R2.H1.R1 rerun

**Plan.** From `research\ame84` in PowerShell:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d='teams\822f0621-9b1c-4ff4-a31c-79636b9f2214\r2-support'
& $py -B -X faulthandler $d\run_supervised.py --seed 935184 --seconds 8990
```

The specifically requested supervisor is the only process launcher: it runs one sequential worker under `-X faulthandler`, logs stderr to `faults.log`, and changes seed after abnormal exit. Worker and supervisor append to `progress.jsonl`; counters reset per seed. Only best-error metadata is recovered on restart. No state is loaded except the allowed incumbent(s). The worker scores exact matches with `Problem(8,4).metrics`, saves normalized improvements atomically, and writes HIT files only below 1e-12. The labelled support uses flat C-order indices and modulus 2^(n+1).

**Verified (construction).** Reused the permitted previous script. For k=2,4, start from random six-row distance-five frames, extend to d independent checks and choose whole kernel cosets. Every four-site fibre maps onto a syndrome coset with uniform multiplicity; reject if that multiplicity does not divide k. Each partition's quotas total k·2^d/256. Thus exact sequential-counter quotas on one partition and upper bounds on all the others force all quotas exactly. Auxiliary IDs start above the support and all previous counters. CaDiCaL195 handles plain clauses only. For rooted triples, the three positive pair clauses and one negative triple force exactly two true. See `Get-Content $d\search.py`. Nonlinear majority slices are tested separately. Odd intersections and impossible rooted colourings reject supports; surviving pairings use exact modular elimination through support-size-plus-one bits (Hadamard bound on minors, as in the prior team's notebook). Time/conflict/branch limits never count as exclusions.

**Verified (exact partial k=2 exclusion).** Using the prior team's span bound, no OA(512,8,4,4) has a binary translation period space of dimension at least seven. Restrict to any seven independent periods: the support consists of four translates of their span, so its affine dimension is at most 7+3=10. Recall why the lower bound is 12: five independent affine checks A would put the translated array inside A-perp with density 1/4. All active nonzero Walsh frequencies there have only representatives of site-weight >=5, by strength four. Two distinct such frequencies cannot have active sum, since their lifts together with A would give a seven-dimensional distance-five code, excluded in `notes\aletheia\nogo-index12\draft_2.md` §3. Hence at nonzero active frequencies the indicator's convolution square equals only 2·(1/4) times itself, contradicting idempotence. For six periods, the eight quotient points must therefore have affine dimension six or seven. Reproduce: `& $py -B -c "assert 7+512//128-1<12; assert 12-6==6 and 512//64-1==7"`. This excludes all d<=9 frames globally, not all k=2 supports.

**Verified (exact local k=2 restriction, no period assumption).** Fix a word and any two coordinates, shortening to 32 words on six sites. Among the other 31 let a_j count agreements on j remaining sites. Summing 1, j, binomial(j,2) gives 31, 42, 15 by balance. Hence a_0+a_3+3a_4+6a_5=4. Distance one is impossible, and each word has at most one distance-two neighbour globally: two would agree with the word on at least four common sites, so shortening on two of those gives a_4>=2. Reproduce: `& $py -B -c "from math import comb; print(31-6*7+15,[1-j+comb(j,2) for j in range(6)])"`.

**Numerical (execution).** A preliminary 60 s Glucose4 start (935183) reached the deadline with no completed frame, so switched to CaDiCaL195, smaller conflict budget, and d=10,11 for k=2. Final supervised dry run:

```powershell
& $py -B -X faulthandler $d\run_supervised.py --seed 935182 --seconds 60
Get-Content $d\progress.jsonl | ConvertFrom-Json | Where-Object k -eq 2
Get-Content $d\faults.log
```

**Verified (re-scored / finite solver results).** Incumbent 0.46410161513775516. Final run reached the intended wall deadline with no crash. The first three logged k=2 SAT instances for seed 935182 (all d=10) exhausted with no model; one other frame failed rank and the d=11 attempt hit budget. Of 32 nonlinear k=4 plane visits all passed even intersections, 30 failed rooted colouring and two failed the exact pairing/phase search. Nine linear visits skipped. These are visits, not inequivalent classes. No AME hit or global k=2 exclusion. Wall-clock truncation can vary.
