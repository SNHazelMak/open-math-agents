# c3-interval-bnb — team notebook (session 1)

## Plan (session 1)

Target: C3 of `notes/qed/l3-certified-53689d8c/plan.md`. A full interval cover of the 8,177-dimensional
shell is infeasible, so this session certifies **compact, low-dimensional slices of the literal C3
domain** with exact data, and thickens them to positive-measure tubes:

- **Slice.** Take each of the 12 exact graph witnesses (`L3/transport_verify_r1.py`, rebuilt in
  `torus_core.py`) in its graph frame. There the twist is `T' = (P_A)_0 (P_B)_1 Pi` with `T' phi = -i phi`, and
  `T'` is locally equivalent to the literal `T` (`witnesses_claudeopus55_r1.py`). Use the 14 commuting
  involutions `G = g^{(x)4}` on the A sites or the B sites, where `g` is a two-qubit Pauli commuting with
  `P_A` or `P_B`, respectively. The torus is `psi(theta) = prod_k exp(i theta_k G_k) phi/256`. It lies in
  `ker(T'+i)` and is cycle-flat, so it is a sub-torus of the C3 slice. Each cut error has period `pi/2`
  in every `theta_k` (because `iG` is an on-site unitary).
- **Exact data.** `F_C = e_C^2 = sum_m c_m e^{i m.theta}`, `m in {0,+-2,+-4}^d`, with dyadic `c_m`.
  These come from Gaussian-integer eigencomponents: every float64 partial sum is an integer below
  `2^53`, and integrality is asserted. Twelve orbit representatives suffice by `T'`-covariance, and
  `engine.core.Problem.cut_errors` re-checks this on all 35 cuts.
- **B&B.** Cover `[0,13/8]^d` (13/8 > pi/2) with dyadic boxes. The box test is the maximum over cuts
  of a rigorous lower bound on `e_C^2`: a Taylor bound with Fourier remainder, or a zeroth-order bound,
  minus a large float slack. First use only the 10 orbits of **I0**. If I0 does not close, also use all
  12 orbits. Leaves are stored exactly as (level, index). `check_leaves.py` independently checks
  dyadic-partition coverage and re-proves every leaf in python-flint arb ball arithmetic.
- **Queue.** First all 1-tori (12x14). Next, a greedy triple design per witness covering all generator
  pairs, round-robin over witnesses. Then all remaining 3-tori (12x364 in total). `partial.pkl` and
  `results.jsonl` checkpoint the queue, and session 2 resumes automatically.
- **Thickening.** Proved in `C3/review_claudeopus55_r2.md` §7: `|e_C(psi)-e_C(psi')| <= 32||psi-psi'||`.
  A slice with certified `min max_err >= delta` therefore excludes AME from every unit vector within
  distance `< delta/32` of the torus, or of any local-unitary image of it. This is a
  positive-measure exclusion around these tori, not a cover of the shell.

## Findings

1. **verified (interval, arb).** The four-qubit Bézout control closes: an arb interval B&B on
   `{h^3-h=0, h^4-6h^2+1=0}` over `[-4096,4096]` excludes everything with 115 boxes (`validate.out` [1]).
2. **verified (re-scored).** The exact Fourier data match `Problem(8,4).cut_errors` on all 35 cuts at random
   points of a 2-torus and a 3-torus through the 0127 witness. The maximum deviation is `2.4e-13`.
   Every coefficient with `m != 0 mod 4` is exactly 0, consistent with the proved `pi/2` period
   (`validate.out` [2]).
3. **verified (exact data; negative control passes).** At the 0127 witness, `F_0127 = 15` identically on
   all 14 one-tori. On the 1-tori `AXI` and `BXZ`, every orbit of `I0\{0127}` vanishes identically.
   This is an exact zero family of that proper subsystem, matching the circle in
   `proof_claudeopus55_r2.md` §4. The B&B on `I0\{0127}` leaves all 4096 depth-12 boxes unresolved,
   i.e. nothing is wrongly excluded. On every 1-torus the witness point stays unresolved for the 11
   orbits `TESTS\{0127}`, and the B&B closes with all 12 orbits (`validate.out` [3]).
4. **verified (B&B + arb checker on 30 random leaf files).** 37 one-tori from the smoke run, covering
   witnesses 0123 and 0124 fully and 0126 in part, are excluded for the **I0 subsystem**. Checkpoint
   resume was tested separately. Each is
   a dyadic partition, and the weakest verified leaf has `e^2 >= 0.32`. The certified minimum of the I0
   maximum error over these tori is `>= 0.566`, and the numerical minimum is 1.003.
5. **numerical.** The 3-torus `(AIY, AXI, BIX)` through the 0123 witness closes in 361 box evaluations
   (about 4 s, mostly coefficient setup). The certified `min_C`-max `e^2` is at least 0.29, and the
   numerical minimum max error on the torus is 0.8166.
6. **conjecture.** Pauli tori through graph witnesses stay far from AME (all numerical minima are at
   least 0.8, against the incumbent 0.464). They are therefore easy to exclude and carry little weight
   for C3. Their value is as certified anchors plus tubes. The decisive region is away from the
   stabilizer points. Session 2 should use the same exact pipeline on the 7-dimensional A-character phase
   torus. It has the same 8 eigencomponents as a 3-torus, so its coefficients cost the same, but the
   B&B is 7-dimensional.

## Job (session 1)

`job_s1.json`: `python -B teams/d864d0e9-fa93-4f0b-9511-88587025e4b4/c3-interval-bnb/bnb_job.py --budget 5100 --maxlevel 14 --maxd 3`
(run from `research/ame84`). It writes `bnb.log`, `results.jsonl`, `leaves/`, `coeffs/`, `partial.pkl` and
`best_state.npy`. The last is the best evaluated torus point; this lane does not expect a state output.

## Reproduce

```
cd research/ame84
python -B teams/d864d0e9-fa93-4f0b-9511-88587025e4b4/c3-interval-bnb/validate.py      # -> validate.out
python -B teams/d864d0e9-fa93-4f0b-9511-88587025e4b4/c3-interval-bnb/bnb_job.py --budget 5100
python -B teams/d864d0e9-fa93-4f0b-9511-88587025e4b4/c3-interval-bnb/check_leaves.py [--max-slices N]
```

## Exactly what is certified / what remains (end of smoke tests)

- **Certified excluded (I0 subsystem, hence full C3 system).** Every point of the 37 one-tori recorded in
  `results.jsonl` (`closed=true`), together with the tube of radius `cert_min_err/32` around each torus and
  around its local-unitary orbit.
- **Remaining.** All other 1-tori, all 4,368 three-tori (the job's queue), and everything off these
  tori. That is the whole shell except these measure-zero tori and their thin tubes. The C3 status is
  unchanged: open.

---

# Session 2

## Session-1 outcome (read from job_s1.out.json, bnb.log, results.jsonl, verified_s1.json, conference_s1.md)

Findings 4–5 and the "Remaining" section above are stale. They described the smoke run. Corrected record:

- **job-verified (float B&B with slack; not yet arb).** `job_s1.out.json` reports status ok after 5103 s. `results.jsonl` holds 1773 slices: all
  168 one-tori and 1605 three-tori. Every one closed for the I0 subsystem: 463,236 leaves, 0 unresolved.
  The minimum certified error is >= 0.5006 and the minimum numerical error is 0.8167.
  The job timed out inside `0127__AYI-AZX-BZI__I0`, and `partial.pkl` holds 1 pending box.
- **verified (re-scored).** `verified_s1.json` re-scores best_state.npy, a torus point, at max_err 0.81665. It is not a candidate.
- **Bug found and fixed in session 2.** The session-1 job excluded some boxes with its zeroth-order bound
  `F(t0) - sum|c_m| min(2, r|m|_1)`, but `check_leaves.py` did not implement that bound. The arb re-check therefore
  failed on `0235__AIY-BYZ-BZI__I0` leaf (level 1, [0,0,0]). This was a checker gap, not a wrong exclusion. I added bound (c) to
  `check_leaves.py`. The re-check then passed 42 randomly chosen (seed 2) session-1 slice files with every leaf in arb, in 12 s (smoke, recorded below).
  The job's phase 0 re-checks as many files as fit in 660 s and writes the result to `check_s1.out`.

## Plan (session 2): A-character phase 7-tori (`torus7.py`, `bnb7_job.py`, `check7.py`)

- **Slice.** For each of the 12 witnesses, the 7 A-side generators g^{(x)4} plus 1 form Z2^3. This is asserted. Their 8 joint
  eigencomponents phi_chi give psi(alpha) = sum e^{i alpha_chi} phi_chi/256 with alpha_0 = 0, a 7-torus in ker(T'+i).
  The torus is cycle-flat because f(G) acts on the A half only. It contains every session-1 Pauli 3-torus made of A generators.
- **Exact data.** F_C = c_0 + sum_h 2(a_h cos - b_h sin)(m_h.x) has 869 frequencies (434 pairs), with dyadic integer
  coefficients that are asserted exact. All components are real for all 12 witnesses, so b = 0 and F is even.
- **Exact symmetry reduction (16x).** The shift alpha -> alpha + (pi/2)chi_k is the on-site unitary iG_k. The reflection
  x -> -x composed with all three shifts maps D into itself. The reduced domain is
  D = [0,pi]^4 (alpha_1..alpha_4) x [0,2pi]^3, covered by [0,HI/2]^4 x [0,HI]^3 with HI = 1609/256 > 2pi.
- **B&B.** Boxes are split round-robin and stored exactly as (generation, int16 index). The test runs over all 12 cut orbits, i.e. the full C3
  system on the slice, which suffices: max_C max(lb0, lb1, lb2) - slack > 0. Here lb0 is zeroth order, lb1 is first-order Taylor with
  a quadratic remainder, and lb2 adds the Hessian with a cubic remainder. The search is breadth-first, with an equal time slice per witness. Leaves and the
  open boxes are saved in `leaves7/<w>.npz`. After each witness, `check7.py` checks the cover exactly: the volume is 1 exactly,
  and there is no overlap when there are at most 3e5 boxes. It also re-proves in arb 400 leaves, the lowest-lb half plus random ones.

## Session-2 smoke findings (about 2.5 min total, outputs deleted afterwards; commands below)

1. **verified (re-scored).** For 0123, the 7-torus exact Fourier data reproduce `Problem(8,4).metrics` max_err at random x to 2e-15.
   The three shifts and x -> -x leave all F_C invariant to 6e-16 numerically, and exactly by the argument above.
2. **verified (exact data).** On the A-character 7-torus, some cut orbits vanish **identically**. They are flat at every point:
   for 0123, cuts 0127 and 0235; for 0127, cuts 0134, 0235 and 0367. Each 7-torus therefore lies in a
   solution family of a larger proper subsystem, so those cuts cannot contribute to any exclusion on it.
3. **verified (negative control).** On the 0127 7-torus with the 11 orbits other than 0127, the origin box, which contains the
   exact zero of that subsystem, stays open through generation 22, and only 0.008% of the slice is excluded. With all orbits, the origin has F_0127 = 15.
4. **numerical.** The minimum of max_err found on the 0123 7-torus is 0.79739. This is `Problem.metrics` at a box centre, and
   best_state.npy now holds that point. It is lower than every session-1 Pauli-torus minimum (0.8167) but well above the incumbent 0.4641.
5. **job-verified + arb sample (smoke).** The I0-only run excluded 9.07% of the reduced 0127 7-torus by generation 24, in 24 s.
   That run produced 23,548 leaves, with an exact volume cover. 20 leaves were arb-verified, the weakest with lb e^2 >= 0.21. For 0123 at generation 22, 0.02% was excluded.
   The 7-tori are much harder than the 3-tori. Box widths of about pi/4 per dimension are needed before anything closes.
6. **conjecture.** The 90-min job will certify a partial exclusion. I estimate 10–50% of each reduced 7-torus at generations 25–27,
   leaving the low-F valleys around the witness and the flat-cut families open. A full close would need about 4 more generations,
   which is 16x the evaluations, or a sharper box test such as a Hessian-convex lower bound.

## Job (session 2)

`job_s2.json`: from `research/ame84` run
`python -B teams/d864d0e9-fa93-4f0b-9511-88587025e4b4/c3-interval-bnb/bnb7_job.py --budget 5150 --s1check 660 --checktime 30 --nsample 400 --cuts all`.
The job writes `bnb7.log`, `results7.jsonl` (per witness: excluded_fraction, open boxes, identically zero cuts, origin
values, arb summary), `leaves7/`, `coeffs7/` and `check_s1.out`. It updates `best_state.npy` only on a `Problem.metrics` improvement.

## Reproduce (session 2)

```
cd research/ame84
python -B teams/d864d0e9-fa93-4f0b-9511-88587025e4b4/c3-interval-bnb/bnb7_job.py --budget 22 --s1check 12 --checktime 5 --nsample 50 --witnesses 0127 --cuts not0127   # negative control
python -B teams/d864d0e9-fa93-4f0b-9511-88587025e4b4/c3-interval-bnb/bnb7_job.py --budget 70 --s1check 0 --witnesses 0123,0127 --cuts I0                             # smoke
```

## Exactly what is certified / what remains (before the session-2 job)

- **Certified excluded.** The 1773 session-1 Pauli tori for I0, with 42 files fully arb-re-proved so far. On top of that, nothing on the 7-tori yet,
  because the smoke outputs were deleted. The job's `results7.jsonl` gives the certified excluded fraction of each reduced 7-torus.
  Each certified region is the union of its saved leaves, together with its images under the exact symmetries and under local unitaries.
- **Remaining.** The open boxes of each 7-torus and everything off these slices. C3 stays **open**.
