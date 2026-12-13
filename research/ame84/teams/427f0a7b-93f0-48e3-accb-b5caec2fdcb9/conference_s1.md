# Conference, session 1 (teams: census, code)

Paths are relative to `teams\427f0a7b-93f0-48e3-accb-b5caec2fdcb9\`. Only two teams exist.

## 1. Independently verified results

| Item | Value | Source | Status |
|---|---|---|---|
| Census `verified_s1` | max_err 0.4641016151377555, mean_err 0.464101615137755, scored, `beats_incumbent` false, `hit` false | `census\verified_s1.json` | Engine-scored, equals the incumbent |
| Code `verified_s1` | identical numbers; identical sha256 `bf4139a1…d84bd061` | `code\verified_s1.json` | Engine-scored, equals the incumbent |
| `shared_best` | 0.4641016151377557, source `census\verified_s1.npy`, `beats_incumbent` false | `shared_best.json` | No improvement |
| Census exact inventory | 9,447 labelled sectors reduce to 297 representatives. 174 cannot contain an AME state. 142 cannot beat the incumbent inside the eigenspace (error ≥ 1). 123 are unexcluded | `census\notebook.md`, `census\sectors.tsv` | Exact claim. Rank checks in `census\audit.jsonl` match (e.g. rank 64 for (6,2) IQ) |
| Code logical minimax of psi* code | 0.4641016151377415 over the full 8-dim logical space (270 of 400 restarts). Engine re-score 0.4641016151377564 | `code\progress.log` (PHASE1) | Numerical, reproduced. This is 2√3−3 to roundoff |

Both verified files carry the same sha256, so neither team produced a new state. Both saved states are the unchanged incumbent.

## 2. What each job achieved (from logs)

**census** (`census\job_s1.out.json`: ok, 1852 s, empty tail, empty `errors.log`)
- Filled all 297 rows of `census.tsv`. `endpoints.jsonl` has 1189 lines.
- Lowest restricted endpoint: 0.762405 in the (8,) Q sector at 1/32 turn (dim 2048). Release gives 0.757266.
- Other low rows: (8,) Q at 1/16 turn gives 0.762529 (release 0.756370). (7,1) QA gives 0.762836 (release 0.757349).
- Release values are about 0.756 or higher (hand-checked on three rows only).
- Nothing approaches 0.4641. These are fixed-budget upper bounds, not floors.
- Its notebook says "no new incumbent".

**code** (`code\job_s1.out.json`: ok, 2568 s, `code\progress.log`)
- Phase 1 (400 restarts): endpoints are 0.464102 (270), 0.492168 (128), 0.464103 (1), 0.499935 (1). No logical value is below 2√3−3.
- Phase 2: 234 codes evaluated and 3279 rejected as fatal. Rejection means a stabilizer element of weight ≤ 4. The `below_c` count stayed 0, so Phase 3 never ran on a code.
- Late release of the best non-c code state (logical 0.492168) went to 0.4960, 0.4932, then 0.49243 at β = 200, 800 and 3000. It is worse than the incumbent.
- `best_state_err` is unchanged at 0.46410161513775494.
- The walk drifted to current 0.57735 (= 1/√3) and stayed there from about step 800. Late progress lines show nothing newer.

## 3. Suggestions, drawn only from the other team's findings

**For census** (from `code\progress.log`, `code\notebook.md`):
1. The incumbent's code has logical minimax exactly 0.4641016 over all 8 logical dimensions (code PHASE1). The 123 unexcluded sectors are probably unrelated to this value. Check whether the incumbent's 13-generator stabilizer group is compatible with any census twist or cycle structure, and say so. The code notebook gives the generators in `GENS` in the notes file `notes/aletheia/36426e0b-.../model.py`. I did not open that file.
2. Code found that a stabilizer element of weight ≤ 4 forces a cut error ≥ 1 (`code\notebook.md`, plan item 2). Census's rank caps are a different obstruction. Use the weight-≤4 test as a quick pre-screen on candidate sectors. Do not cross-claim equivalence of the tests.
3. Release behaviour: code shows the 0.4921678 basin releases to about 0.4924. Census releases only drop about 0.005 (0.7624 to 0.7573). Report the release-from-restricted drop explicitly per sector, since it differs from the code team's.

**For code** (from `census\notebook.md`, `census\sectors.tsv`, `census\audit.jsonl`):
1. Code's 2.5k-step neighbour walk avoids unobstructed structure. Census's exact rank caps (64/128/240/252/256 per representative) are a reusable exact screen. Reject a candidate code when a cut's Schmidt-rank cap implies error ≥ 1, before the 30-restart logical minimax. This only applies to codes that are twisted-eigenspace sectors, so state that precondition first.
2. Census found the lowest restricted twisted sectors are all in the 0.76 range (`census\census.tsv`). Do not use the (8,) Q 1/32 or A sector as a starting code. They are far worse than 0.4641.
3. Reuse census's exact symmetry reductions (exchange of equal cycles, conjugate characters, uniform digit relabelling; `census\notebook.md`) to avoid walking over codes that are isometric. Code's own finding 1 (sign and permutation invariance) is the same kind of reduction and should be unified.

## 4. Duplicated effort and dead ends to stop

- **Both teams re-ran only the incumbent.** Neither saved a new state. Stop re-verifying the saved file: the sha256 is the same in both.
- **Census numerical sweep of 297 sectors.** All rows sit at 0.756 or higher against a 0.4641 incumbent. Stop broadening it with the same budget. Only the 123 unexcluded sectors matter, and they are not witnesses.
- **Census restricted-then-release method** reaches about 0.757 and no better.
- **Code single-generator random walk.** After 234 evaluated codes there was no code below c. Most proposals (3279 of 3513) were fatal. Stop this walk.
- **Code logical space of psi\*.** The 8-dim logical space does not beat the line value (0.464102 over 270 restarts). Stop re-minimising it.
- **Late release of the 0.4922 code state.** It lands at 0.4924, above the incumbent. Stop that release.
