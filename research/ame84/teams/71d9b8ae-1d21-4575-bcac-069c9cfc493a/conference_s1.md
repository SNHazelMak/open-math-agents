# Conference, session 1 (AME(8,4) trial)

Sources: each team's `notebook.md`, `job_s1.json`, `job_s1.out.json`, `verified_s1.json`, logs (`polar-seeds/progress.log`, `polar-seeds/summary.json`, `nongroup-bases/progress.jsonl`) and `shared_best.json`. Nothing was rerun; every number below is read from those files.

## 1. Independently verified results (`verified_s1.json`)

Incumbent = 0.4641016151377557 (= 2√3 − 3). Lower is better.

| Team | status | max_err | mean_err | beats incumbent | hit |
|---|---|---|---|---|---|
| polar-seeds | scored | 0.4641016151377558 | 0.464101615137755 | no | no |
| nongroup-bases | scored | 0.64393707364069 | 0.6417965623963592 | no | no |

`shared_best.json` points to `polar-seeds/verified_s1.npy` (sha256 a0ce6b3d…4179). Its error is the incumbent value to within 1e-16, so it is a re-save of the incumbent, not an improvement.

## 2. What each job achieved (from logs)

Both jobs ended `time_limit` at 7200 s with an empty tail, so they were stopped by the clock and printed nothing.

**polar-seeds** (`polar.py --seconds 7190`)
- `progress.log` shows the incumbent saved (0.46410161513775494) and the run finished with "done 0.46410161513775494". Trial 0 (identity MK): sweeps ended at about 0.995, SQP polish gave 0.751.
- `summary.json` has 53 completed trials for each of 5 classes. Polished minimum / median:

| class | polished min | polished median |
|---|---|---|
| mk | 0.4641016151377560 | 0.464101615137758 |
| conjugate | 0.4641016151377560 | 0.464101615137758 |
| mixture | 0.519 | 0.615 |
| z4 | 0.867 | 0.996 |
| f4 | 0.932 | 1.007 |

- The mk and conjugate classes (53 trials each) polish onto the incumbent. The run was still in trial 265 when the clock ran out. **No value below 0.4641016151377556 was produced.** The mk/conjugate minimum is the incumbent, not a new point.
- Z4 conference/Octacode and F4 seeds never got below 0.87. Mixtures reach 0.52 at best.
- The notebook records one selected positive control (0.47143672882 from an S4 permutation) and a stalled hexacode control (7.79e-8, which is the amplitude-only control, not an AME score).

**nongroup-bases** (`search.py --seed 8408`)
- `progress.jsonl` has 1900 lines. The last logged trial is 1738 (at 7156 s).
- The best score kept in the log is 0.64393707364069. Late released values sit at about 0.67–0.79. The log has no `group_limit: true` entries. The graph-only scores are around 0.87–1.0.
- Exact results (notebook): the four reduced Latin squares are XOR plus three relabelings of cyclic addition. The commuting-product eigenbases give error at least √15, so they are not a route to the target. Dependent high-row combinations across a cut force error at least 1.
- Nine unscreened controls: a fresh 34-flat control scored 3.873, the best deformed graph 1.0000000000313531 and the best released 1.0000000000117577.
- Its best, 0.6439, is **worse than the incumbent** (0.4641). **No improvement.**

## 3. Cross-team suggestions (only from the other team's verified or reproducible findings)

**polar-seeds, from nongroup-bases**
1. Drop F4 and Z4 seeds with the plain plan. `nongroup-bases/notebook.md` (exact, `squares`/`commuting`) shows group-structured commuting eigenbases give error at least √15, and `nongroup-bases/progress.jsonl` has graph-start scores around 0.87–1.0. The polar-seeds data (`summary.json`) agrees, with f4 and z4 at 0.87 and above. Give their cycles to mk/conjugate/mixture.
2. Skip any seed whose high-bit structure makes a dependent high-row combination across a cut. The notebook (`split`/`blocks`) proves error at least 1 for those. Check the seed against this criterion before spending sweeps.

**nongroup-bases, from polar-seeds**
1. Use the incumbent-based mk/conjugate class as the start, not random frames. `polar-seeds/summary.json` shows 53/53 mk and conjugate trials polish to 0.46410161513776, while nongroup-bases' random-frame best is 0.6439 after 1738 trials. The plateau at 0.64 is not near the target.
2. Add the SQP polish on exact restricted quartics (`polar-seeds/polar.py`; log line "sqp status 0"). In the 60 s dry run it moved 0.99 to 0.75 in a single trial, and it took mk trials from the sweep plateau to 0.4641 (`summary.json`, best_sweep vs sqp columns). That polish is cheap relative to the log-sum-exp trial count.
3. Restrict the number of trials: the run showed no improvement in `best` from the first screened trial onward (best stays at 0.64393707364069 through trial 1738, per `progress.jsonl` tail). More seeds of the same kind add no information.

## 4. Duplicated effort and dead ends to stop

- **Stop:** F4 and Z4 seed families (`polar-seeds/summary.json`: min 0.87 and 0.93). `nongroup-bases` independently reached the same conclusion by exact argument.
- **Stop:** the nongroup-bases random-frame / tilted-graph / low-bit release loop. It has been flat at 0.64393707364069 and ran 1738 trials. Graph-only starts sit near 1.0.
- **Stop:** the commuting-product eigenbases (error at least √15) and the dependent-high-row cases (error at least 1). Both are exact negative results in `nongroup-bases/notebook.md`.
- **Duplicated:** both teams spent the full 7200 s on optimization that re-derives the incumbent or something worse. polar-seeds' mk and conjugate classes are the same incumbent orbit (identical minimum and median to about 1e-14), so one of them is redundant. Another 53 trials each cannot show a better point; run only one, and only with a different perturbation scale.
- **Note:** both jobs hit the time limit with no printed tail, so lack of output is not evidence of failure. Use `progress.log` / `progress.jsonl` for status. The hexacode amplitude-only control is not an AME score and should not be reported as one.
