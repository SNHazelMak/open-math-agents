## Session 1 — H33

Plan: compare matched variable and frozen probabilities. Keep phases (zero at exact zeros); project the relative probability deviation onto Walsh weights 5–8 and contract only to a positive margin. Use a feasible projected L-BFGS line search, reducing the mean squared Walsh-basis four-site diagonal penalty to zero while increasing the smooth maximum inverse temperature. Finish with epigraph SLSQP in refreshed spans of the 35 cut normals, not a dense 131,073-variable Hessian. Reject nonpositive trial probabilities. Record engine scores at each stage and before/after polish, along with whether polish exhausted its slice. `progress.jsonl` records cumulative endpoint lists by seed and arm, including partial polish; stage-only records are not endpoints. Checkpoints preserve the best, not optimizer history.

**Verified (source inspection).** `LEARNINGS.md` lines 721–725 and `notes\cosci\0b78dd0f\tournament.md` identify five H11 census files as the intended seeds. `Get-ChildItem evo\*.npy` also shows 0.47711, 0.47713, 0.4894 and 0.5059 archives; a score alone does not establish their fingerprint. None are allowed warm starts. No other team's folder was read, the specified earlier same-team directory was absent, and `shared_best.npy` was absent at preparation. Instead generate independent H11 starts using `notes\aletheia\36426e0b-0034-4477-afa5-8711502fdc9b\model.py`'s exact encoder, six permutation images and conjugates, fitting random complex coefficients. Prioritize re-scored 0.48–0.50 endpoints with 56 nonflat triples, falling back only to other 56-nonflat samples; log actual scores and counts. Random local frames preserve the fingerprint but change the probability projection. Also generate both 34-flat graph constructions from the edge vectors in `strategies\r5s1.py` with a small phase kick.

**Verified (exact).** A mode meeting at least five sites sums to zero on every four-site complement. There are $4^8-\sum_{k=0}^4\binom8k3^k=58077$ such modes. The second-basis diagonal penalty weights a mode of support $k=1,\dots,4$ by $\binom{8-k}{4-k}/70$, its frequency among all four-site subsets (Parseval). Reproduce by counting supports and the subsets containing each support; see `WEIGHT`, `MULT`, `second` in `h33.py`.

Reproduce from `research\ame84` in PowerShell:

```powershell
$t='teams\2c1dc724-ce1b-4db9-bf14-2180394cdb6a\h33-fourwise-homotopy'
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B "$t\h33.py" --seconds 63
Get-Content "$t\dry.jsonl"
# Full unattended job, not run during preparation:
& $py -B "$t\h33.py" --seconds 5400
Get-Content "$t\progress.jsonl" | ConvertFrom-Json | Where-Object event -In 'fingerprint','distribution','end'
```

**Verified (re-scored).** The 63-second real dry start (52.7 seconds startup) scored the normalized incumbent at 0.46410161513775494 and its first chart projection at 1.922249833234759; the initial variable stage ended at 1.7621714404526998. No full endpoints were reached. No claims about SLSQP, generation yield or frozen comparisons yet. A separate bounded import/generator probe timed out before output. The graph constructor was subsequently made independent of strategy imports; compare both edge strings with `(Get-Content strategies\r5s1.py)[18..19] | % {$_ -replace '\D',''}`.

**Numerical.** In the incumbent's stored frame, maximum relative four-site diagonal deviation was 0.378518 before and $1.55\times10^{-15}$ after projection; positivity required scaling the high-mode part by 0.681836. See `dry.jsonl` for the same command.

**Conjecture.** Small raw diagonal deviations need not guarantee a small displacement: pointwise positivity contraction and redistribution onto nearly zero entries can dominate. Compare `projection`, `projected` and `generated` logs with different local frames before attributing a gain to the second basis.
