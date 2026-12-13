# Conference, session 2 (teams: census, code)

Paths are relative to `teams\427f0a7b-93f0-48e3-accb-b5caec2fdcb9\`. Only two teams exist. No computation was run; everything below is read from files.

## 1. Independently verified results

| Item | Value | Source | Status |
|---|---|---|---|
| Census `verified_s2` | max_err 0.4641016151377555, mean 0.464101615137755, scored, `beats_incumbent` false, `hit` false, sha256 `bf4139a1…d84bd061` | `census\verified_s2.json` | Engine-scored, equals the incumbent |
| Code `verified_s2` | identical numbers and identical sha256 | `code\verified_s2.json` | Engine-scored, equals the incumbent |
| `shared_best` | 0.4641016151377557, still from S1 (`census/verified_s1.npy`), `beats_incumbent` false | `shared_best.json` | No improvement; same sha256 as both S2 files |
| Census S1 exact inventory (carried over) | 297 representatives, 142 vetoed by rank caps, 123 unexcluded | `census\notebook.md`, `census\audit.jsonl` | Exact; audit ranks match |
| Census S2 code-projector test | 13 generators span 8192 labels, none of weight ≤ 4; only 48 of 40320 site permutations preserve the weight-multiplicity counts, so (7,1) and (5,1³) cannot preserve the code projector | `census\notebook.md` (S2) | Exact claim, stated by the team; not re-derived by me |

Neither team produced a new state. Both saved states are the unchanged incumbent.

## 2. What each job achieved (from logs)

**census** (`census\job_s2.out.json`: ok, 2219 s, empty tail; `s2_errors.log` empty)
- `census_s2.tsv` has 492 rows: 369 restricted and 123 release, covering the 123 unexcluded representatives. `census_s2.jsonl` has 493 lines (one is the pilot row).
- Lowest restricted endpoint: 0.7077 at (3,3,1,1), AAII, eigenvalue 1 (release 0.7001). Lowest released endpoint: 0.6963 at (2,2,2,2), AAAA (restricted 0.7324, drop 0.0361). Third: (3,3,1,1) AAAI, 0.7248 released.
- This improves on S1 (best released 0.7564) but is far above 0.4641. Fixed-budget upper bounds only. Triple defects are still nonmaximal (all values near 0.09 to 0.12).
- The notebook's "running best" lines quote restricted values 0.7425, 0.7393 and 0.7324. The table has a lower restricted row, 0.7077. The notebook is not the final minimum.

**code** (`code\job_s2.out.json`: ok, 2540 s; `code\progress_s2.log`, `code\summary_s2.json`)
- Searched index-2 super-codes of psi*'s stabilizer group (16 logical dimensions): 38 invariant classes, 55 codes evaluated including 17 index-4 (32-dimension) codes. `below_c` is 0.
- Endpoint histogram: 0.464102 ×417, 0.492168 ×141, plus a few 0.4742 to 0.5774 stragglers. Best logical 0.4641016151377402 (c to roundoff). Doubling or quadrupling the logical space opened no lower basin.
- `best_state_err` unchanged at 0.46410161513775494.

## 3. Suggestions drawn only from the other team's findings

**For census**
1. Code's 8-, 16- and 32-dimensional logical minimax always returns 0.464102 (`code\summary_s2.json`, `code\progress_s2.log`). The incumbent's code, not a twisted-eigenspace sector, carries the known value. Test whether any of census's 123 sectors can contain that code's state, or drop the claim that they might.
2. Code's exact screen: a stabilizer element of site weight ≤ 4 forces cut error ≥ 1 (`code\notebook.md`, plan item 2, session 1). Use it as a pre-filter on census seeds that are stabilizer-like. State the precondition, because it is a different obstruction from the rank caps.
3. Code recorded that the 0.492168 basin is a recurring second local minimum and that releases from it end near 0.4924 (`code\notebook.md` item 8). Add to `census_s2.tsv` a column giving the value of the endpoint relative to those two values, so close basins are recognisable.

**For code**
1. Census's exact oriented-cut rank caps (`census\sectors.tsv`, `census\audit.jsonl`) give a cheap exact veto. Apply them to any super-code that is also a twisted eigenspace, before the logical minimax.
2. Census found that the 13 published generators are preserved only by permutation types identity, (2³,1²), (3²,1²), (4²), (8), (6,2), (2⁴) (`census\notebook.md`, S2). Use these 48 permutations to cut the super-code classes further. Two functionals whose codes differ by one of them need not be separate classes.
3. Census's lowest values are all about 0.70 (`census\census_s2.tsv`). Do not seed a super-code from any census sector. They are worse than psi* by about 0.24.

## 4. Duplicated effort or dead ends to stop

- **Both teams re-confirm the incumbent.** Identical sha256 in all four verified files for two sessions, and `shared_best.json` has not changed. A third session of the same kind will do the same.
- **Code: sub- and super-code enumeration around psi*'s stabilizer group is exhausted.** Single-generator replacement (S1: 3279 fatal of 3513, rest ≥ 0.4922), index-2 and index-4 super-codes (S2: 0.464102 only) all return c. Stop.
- **Code and census both depend on exactly this 13-generator code.** Code uses it as the start. Census used it as a probe. Merge those two uses instead of a third independent probe.
- **Census: further budget on the 123 unexcluded sectors returns about 0.70 to 0.76.** Raising the budget moved the best from 0.756 to 0.696. Doing more of the same will not reach 0.4641 without a new construction. Stop the sector sweep unless a new start is used.
- **The 142 rank-vetoed sectors** are already excluded inside the eigenspace. Do not search them.
