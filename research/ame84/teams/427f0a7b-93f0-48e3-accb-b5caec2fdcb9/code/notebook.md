# Team code (run 427f0a7b) — encoded-slice search around psi* (2√3−3)

## Session 1 plan

Mechanism: the record psi* lives in a 16-qubit (8-ququart) stabilizer code with 13 signed generators and 3 logical
qubits (`notes/aletheia/36426e0b-.../model.py`, `GENS`). Inside a code, the squared cut error is
f_C(v) = Σ_P <P>², summed over nonidentity Hermitian Paulis P supported on C that commute with all generators,
and <P> = v†L_P v with L_P = E†PE (8×8). So the cut errors are cheap quartic functions of 8 logical amplitudes.

1. **Phase 1:** epigraph SLSQP minimax of max_C √f_C over the whole 8-dim logical space (not only the line or the
   4-dim twisted intersection), 400 random restarts.
2. **Phase 2:** Metropolis walk (T = 0.02) over neighbouring codes. A move replaces one generator (two with
   probability 0.3) by a random Pauli that commutes with the other twelve, is independent of them and lies outside the old
   group; its sign is random. Exact screen: a stabilizer element of site weight ≤ 4 forces some cut error ≥ 1, so such
   codes are skipped. Survivors get 30-restart logical minimax and are logged in `codes.jsonl`.
3. **Phase 3:** any code whose logical minimax is below 2√3−3 − 1e-7 is released to the full 4^8 space with L-BFGS on a
   log-sum-exp of the 35 squared errors, β = 200, 800, 3000; at most 6 releases of 7 min each. If none occurs by
   T − 10 min, the best non-c code state is released instead, to see which full-space basin it reaches.
   `best_state.npy` starts as `evo/best_state.npy` and is overwritten (tmp + os.replace) only when
   `engine.core.Problem(8,4).metrics` improves.

Twist signs and party permutations are not searched: they are trivial (see verified finding 1).

Job: `python -B teams/427f0a7b-93f0-48e3-accb-b5caec2fdcb9/code/code_slice.py --minutes 43.5 --seed 1 --restarts0 400 --restarts 30`
(run from `research/ame84`). Output files: `progress.log`, `codes.jsonl`, `summary.json`, `best_state.npy`.

## Findings (session 1, smoke tests only — about 1 minute of compute)

1. **Verified (exact, elementary).** Changing the signs of the generators of a stabilizer code, permuting parties, or
   applying local Cliffords does not change the code's logical minimax. A sign change is conjugation by a Pauli (a local
   unitary); a party permutation maps the set of 35 cuts to itself. "Neighbouring codes" therefore have to change the
   stabilizer group itself. The script does only that.
2. **Numerical.** Over the **whole 8-dim logical space** of psi*'s code, 30 SLSQP restarts end at only two values:
   0.464102 (17 of 30) and 0.492168 (13 of 30). Best logical value: 0.4641016151377415. The engine re-score of the encoded
   optimum is 0.4641016151377607, i.e. 2√3−3 to roundoff. So in this smoke test the 8-dim logical space does not beat the line value. The
   48 distinct logical operators (nonidentity normalizer Paulis on the 35 four-sets) were built numerically from a
   projector-derived code basis. The minimum stabilizer site weight is 5. Reproduce:
   `python -B teams/427f0a7b-93f0-48e3-accb-b5caec2fdcb9/code/code_slice.py --smoke --minutes 1` → `progress_smoke.log`.
3. **Numerical.** Three random neighbouring codes (one generator replaced) have logical minima 0.4921678 (twice, with
   69 and 72 logical ops) and 0.5000000. Five other proposals were fatal (a stabilizer element of weight ≤ 4). The
   value 0.492168 recurs as the second local-minimum value of code 0. Same command; see `codes_smoke.jsonl`.
4. **Verified (re-scored).** The full-space log-sum-exp gradient (`full_value_grad`) matches a central finite
   difference: −0.00445167272 vs −0.00445167347 at β = 50 on a random state. One evaluation takes 0.46 s with
   4 BLAS threads.
5. **Conjecture.** psi*'s code has logical minimax exactly 2√3−3 over all 8 logical dimensions, because random restarts
   find no lower point. The 45-minute job's 400 restarts test this; a proof would need a nonlinear argument (see draft §5).

## Session 1 outcome (read from job_s1.out.json, progress.log, summary.json, verified_s1.json, conference_s1.md)

6. **Verified (re-scored by the workflow).** Job ran 2568 s, status ok. `verified_s1.json`: max_err 0.4641016151377555,
   beats_incumbent false; sha256 identical to census's file, so the saved state is the unchanged incumbent.
7. **Numerical.** Phase 1, 400 SLSQP restarts over the whole 8-dim logical space of psi*'s code: endpoints 0.464102 (270),
   0.492168 (128), 0.464103 (1), 0.499935 (1). Best 0.46410161513774145 = 2√3−3 to roundoff. No value below c.
8. **Numerical.** Phase 2 walk: 234 codes evaluated, 3279 fatal (stabilizer element of site weight ≤ 4), below_c 0.
   The walk drifted to 1/√3 and stayed. Late release of the 0.492168 code state: 0.49603 → 0.49316 → 0.49243 (β 200/800/3000).
   Reproduce: job_s1.json command; see `codes.jsonl`, `progress.log`.
9. **Conjecture (strengthened).** psi*'s code has logical minimax exactly 2√3−3; random generator replacement is a dead end
   (≈93% fatal, rest ≥ 0.4922).

## Session 2 plan — super-codes (subgroups of psi*'s stabilizer group)

Replacing generators destroys the code (mostly fatal). Instead *remove* stabilizer constraints: for a nonzero functional f on
F2^13, ker f is an index-2 subgroup whose code (16 dims) is C0 ⊕ C0', C0' = C0 with the signs of generators {i : f_i = 1}
flipped. It contains psi*, has no new stabilizer elements (never fatal), and the cut errors are still quartic in 16 logical
amplitudes. 8191 functionals; cheap invariants (weight enumerator of ker f + sorted per-cut normalizer sizes) group them
into classes; one representative per class gets a 16-dim logical minimax (psi*'s logical point + 2 perturbations + 8 random
starts). Leftover time: random index-4 super-codes (32 dims). Any code below c − 1e-7 is logged "BELOW c", engine-scored,
saved if better and released to the full space (`code_slice.release`, β 200/800/3000).
Script `code_super.py`; outputs `progress_s2.log`, `supercodes_s2.jsonl`, `summary_s2.json`, `best_state.npy`.
Job: `python -B teams/427f0a7b-93f0-48e3-accb-b5caec2fdcb9/code/code_super.py --minutes 43.5 --seed 2 --restarts 8 --restarts4 6`

## Session 2 smoke findings (≈2 min compute)

10. **Numerical.** In a 20 s partial pass, 852 of the 8191 index-2 functionals fell into only 34 invariant classes (sizes 126, 114,
    111, 73, …). So the index-2 super-codes reduce to a few dozen candidate types (invariant classes are a proxy, not a proof of isomorphism).
11. **Numerical.** Two 16-dim super-codes (f = 3582, 229 logical ops; f = 5860, 258 ops), 7 starts each: endpoints only 0.464102 and 0.492168,
    the same two values as in the 8-dim code. Best 0.4641016151377481. Doubling the logical space did not open a lower basin here.
    Reproduce: `python -B teams/427f0a7b-93f0-48e3-accb-b5caec2fdcb9/code/code_super.py --smoke --minutes 2.5 --restarts 4 --restarts4 2` → `progress_smoke2.log`.
12. **Verified (exact check, numerical basis).** evo/best_state.npy is *not* inside the GENS0 code as written (|E†psi| = 0.017), so it is only
    LU-equivalent to the code state; the script therefore uses C0's own logical optimum as psi*. Index-4 super-basis is orthonormal
    (32 columns, error 1.4e-13).
