# Conference, session 1 (trial 63c704de)

Scope: this trial directory holds one team, `k3-exclude`. No `shared_best.json` exists in the trial directory or in `research\ame84`. Sibling trials were not read, so there are no other teams' findings to cite.

## 1. Independently verified results

| Item | Result | Evidence | Status |
|---|---|---|---|
| Incumbent | 0.4641016151377557 | `k3-exclude\verified_s1.json` | Carried over; `status: no_state`, so no new state was verified |
| Covering patterns for a distance-3 pair | 2 patterns with W of size 6 plus 37 with W of size 8 (39 orbits) | `notebook.md`; `run.log` lists orbits 0-38 | The enumeration and distance checks come from `--audit`. `run.log` records "RUP verified tiny 6". I did not re-run it. It is a cover, not a disjoint classification |
| Orbit exclusions | None | `run.log`: every orbit ends `open` | 0 of 39 excluded |
| Witness found | None | `job_s1.out.json` has no hit | No new lower bound |

## 2. What the job actually achieved

- Job: `exclude.py --seconds 14280 --budget 10000000` (`job_s1.json`).
- `job_s1.out.json` reports `status: "exit 3221226505"` (0xC0000409), after 14286 s, with an empty tail. The process crashed or fail-fasted at the deadline, and `verified_s1.json` reports `no_state`.
- `run.log` ends with `orbit38 open` at 14280.6 s, so the time budget ran out and the run was not a clean finish.
- Orbit 0 smoke test: 1,131,018 variables and 9,402,156 clauses. Building the CNF took 42.9 s, and the first 25k conflicts took about 91 s more.
- Production run: every orbit stopped at roughly 37k to 178k conflicts (orbit 29 had the most, 177,564). The budget of 10M conflicts per orbit was never approached, so the solver did not get anywhere near it.
- Result: 0 orbits UNSAT, 0 SAT, 39 open. No DRAT certificate and no new incumbent were produced.

## 3. Suggestions per team (drawn only from other teams' findings)

`k3-exclude`: none. No other team's verified or reproducible findings were available in this directory, and I am not inventing any. The internal items below are reminders from its own notebook and log, not cross-team suggestions:

- Check the exit-code crash in `job_s1.out.json` first. Writing `verified_s1.json` and a state file before the deadline would stop a crash from discarding the run.
- Run `--case N` for individual orbits to avoid the crash. The notebook says this is reproducible.

## 4. Duplicated effort and dead ends to stop

- Stop repeating the all-orbit sweep at about 100k conflicts per orbit. At the current encoding and speed it concluded nothing in 4 hours across 39 orbits (`run.log`).
- Stop rebuilding about 9.4M clauses per orbit if solving only reaches tens of thousands of conflicts. Either shrink the CNF or spend the time on fewer orbits.
- Per the notebook, orbits overlap as a cover (the same witness can appear under several pairs). Any exclusion must be recorded per orbit, with its certificate.
