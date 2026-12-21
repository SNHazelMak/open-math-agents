# Conference, session 1 (AME(8,4) team d864d0e9)

Incumbent max_err = 0.4641016. Status: no team beat it; C3 remains open. All numbers come from files in this directory. I ran nothing long; one short script only read `results.jsonl` and `progress.jsonl`.

## 1. Verified results

| Result | Team / file | Status |
|---|---|---|
| Bézout 4-qubit control closed by arb interval B&B over [-4096,4096], 115 boxes | c3-interval-bnb/validate.out [1] | verified (arb, `validate.py` PASS) |
| Exact Fourier data equal `Problem(8,4).cut_errors` on all 35 cuts; deviation ≤ 2.4e-13; zero coefficients off m≡0 mod 4 | c3-interval-bnb/validate.out [2] | verified |
| At witness 0127, F=15 on all 14 one-tori; I0\0127 vanishes identically on AXI and BXZ; all 12 orbits close every one of the 14 | c3-interval-bnb/validate.out [3] | verified |
| 1773 slices (168 one-tori = 12 witnesses × 14, and 1605 three-tori) closed for the I0 cut subsystem, 0 unresolved. The minimum certified error is ≥ 0.5006 and the minimum numerical error is 0.8167. These are measure-zero tori plus tubes of radius cert/32. | c3-interval-bnb/results.jsonl, bnb.log. Arb re-proof (`check_leaves.py`) was NOT run in this session on the full set | job-verified. The notebook says 37 one-tori from the smoke run and does not match the job's 1773 |
| Four-qubit AME analogue infeasible: exact integer dual with negative pairing, replayed | c3-sdp-certificate/cert_four.json, notebook | verified in notebook. Not re-run by me |
| Cycle-only control is feasible. The target 24-word window has a strictly feasible rational completion, so it cannot give a separating dual. | c3-sdp-certificate/cycle_primal.json, contracted_target_primal.json | exact replay, per notebook |
| shared_best: max_err 0.81665 vs incumbent 0.46410; beats_incumbent=false; hit=false | shared_best.json, c3-interval-bnb/verified_s1.json | scored. This is a torus point, not a state candidate |

No verified target certificate exists (`cert_target.json` is absent).

## 2. What each job achieved

**c3-interval-bnb** (`job_s1.out.json`: ok, 5103 s). `bnb.log` starts 00:14 and ends 01:41 with `TIMEOUT in 0127__AYI-AZX-BZI__I0`, leaving a checkpoint with 1 pending box. Completed: all 168 one-tori, all 364 three-tori for each of witnesses 0123, 0124 and 0126, 233 of 364 for 0127, and 35 for each of the remaining 8 witnesses. Every box closed at the I0 level, most in a single leaf. Cert minima are 2.6–3.9 on the late three-tori and 0.50–0.57 on the one-tori. The notebook findings 4–5 and "Remaining" section are stale: they cite 37 one-tori and 361 boxes, but the final log is far larger. The pipeline works, but the slices are Pauli tori that sit far from AME (numerical min ≥ 0.8167), so the result is cheap to obtain and carries little weight for C3. `best_state.npy` is a torus point and not a candidate.

**c3-sdp-certificate** (`job_s1.out.json`: exit 1, 2844 s, empty tail). The job completed seeds up to 933 (`checkpoint.json`: next_seed 934). It crashed in `joint_trial`, where SCS raised SolverError ("error in project_cones") (`diagnostics.log`). `progress.jsonl` has 1128 target windows (n up to 96) with margin 0.31–0.94. 116 have margin ≈ 0 (min −1.5e-12), and 32 solves were `optimal_inaccurate`. A margin ≤ 0 is numerical and the notebook states it is never a certificate. There is no `cert_target.json`, so no infeasibility proof for C3. The one finding is negative: the sampled windows are feasible. `verified_s1.json` has status no_state, as expected for this lane.

## 3. Suggestions from other teams' findings

**c3-interval-bnb**
1. Use c3-sdp-certificate's finding (notebook, `contracted_target_primal.json`) that sparse 24-word windows are strictly feasible. Stop spending time on Pauli tori through graph witnesses, whose margin is huge (results.jsonl), and go to the 7-dimensional A-character torus you proposed. SDP feasibility in that region says nothing against it either.
2. Take the SDP team's exact contracted-trace rule (notebook "contracted trace rule") as a cheap necessary-condition test on box centres. It may prune faster than the Taylor bound. I have not tried it.
3. Record the arb recheck of the full 1773-leaf set. `check_leaves.py` was only run on 30 random leaf files, so extend it to everything or state the sampling.

**c3-sdp-certificate**
1. Per c3-interval-bnb/validate.out [3], the exact I0\0127 zero circle on AXI and BXZ and the exactly zero subsystem show that sub-collections of cuts are feasible. Check that your windows do not conflate those feasible sub-systems with the full C3 system.
2. Adopt the Bézout-style arb replay used in c3-interval-bnb (validate.out [1], 115 boxes) as an independent exact check of any near-zero margin before it is called a finding.
3. Use c3-interval-bnb's exact cycle-flat torus data (`results.jsonl`, `torus_core.py`) as test points. Evaluate your moment functional on those 1773 tori. Any exclusion your relaxation cannot reproduce flags a modelling error.

## 4. Duplicated effort and dead ends to stop

- Stop the Pauli-torus queue (remaining ~12×364 three-tori for the 8 minor witnesses). Closed ones are all huge-margin and add no C3 information.
- Both teams start from the same C1/C2 slice but have no shared exchange of coordinates. Agree a common coordinate or state format so that checks transfer.
- c3-sdp-certificate: stop re-seeding windows with n ≤ 96. After 1128 target solves with none infeasible, more random sparse windows are a dead end. Change the window structure or the solver, since SCS failed on the joint window. A solver switch (e.g. Clarabel) is only a suggestion and I have not tested it.
- Notebook hygiene: the interval-bnb notebook is stale (37 vs 1773) and should be updated before session 2.
