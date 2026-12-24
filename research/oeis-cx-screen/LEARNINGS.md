# OEIS counterexample screen (coordinator reassignment, 2026-12-22)

Assignment: find OEIS algebra/NT conjectures in the board pool that are likely FALSE with a small counterexample
Lean can check with decide/norm_num (no native_decide). Pool: sibling mo-386233's 3,947 filtered open OEIS entries
(obatch/b*.json in session ec73d0be).

## Result: NO counterexample found; recommend NO-GO for counterexample hunting in this pool
~115 conjectures were pushed far past their stated ranges (own searches + 9 agents), 0 failures, 0 new misstatements.
Agent reports: agent_reports/*.md (fsw* = finite-exceptional-set wave, atw* = all-terms wave).

## Why the pool is barren for this thesis
- "a(n)=1 only for listed n" / "a(n)>0" (Sun-style representation counts): counts grow like log n or n^c;
  minima keep rising past the last exception. Robust.
- Finite-set / "only solutions" claims: typically already checked to 1e10-1e14; heuristics decay.
- Prime-existence over k<n of b^n±b^k±c (A196778, A210650): expected count per n is a CONSTANT (~9), so
  the conjecture is heuristically false (A196778: sum P(zero) over n in [2356,4000] = 0.10; first zero
  expected near n~1.5e4), but the witness needs ~10^4 compositeness proofs of ~9000-digit numbers. Not Lean-feasible.
- Riesel/Sierpinski-type unbounded-k families (A133832, A229927, A247341, A213883): no covering set for
  n <= 3000 with L <= 360 (tool: research/_toolkit/covering.py).
- A113889 (7...7p prime): a covering is IMPOSSIBLE - for k = 0 mod L every q with ord_10(q) | L gives
  N_k = p (mod q). Same obstruction for any "repdigit prefix + fixed suffix" family.
- A304523 a(n)=0 by CRT: only mod 9 (period 8 in j) and mod 25 (period 20) kill a positive fraction of the
  k=3j candidates; after them residual candidates are squarefree w.p. ~0.95, so P ~ 0.05^22. Infeasible.
- A190786: odd-square reduction (m odd => 2m-1 square); no solution s <= 1e8.
- A326923: trajectories descend in O(log n) steps for random n up to 1e60.

## Most fragile (all weak) - top 3 reported
1. oeis-a213653 (least semiprime with digit sum n ends in 9): ~1e-3 per n heuristic failure rate, checked to
   n=654; witness 70-180 digits with minimality - Lean-infeasible. 1 open PR.
2. oeis-a304523 (a(n)=1 only for listed n): a(n)=2 recurs to 2e8; a(n)=1 or 0 would need luck far beyond 1e9.
   Lean-feasible witness shape (small square factors + one squarefree proof). 1 open PR.
3. oeis-a196778: heuristically FALSE (constant expected count) but first witness ~ n 1.5e4, Lean-infeasible.

## Lessons
- OEIS conjectures that survived publication are mostly robust; cheap "counterexamples" are misformalizations.
- Constant-expected-count families are the only reliably-false class, and their witnesses are huge.
- Check PR competition early: a123365 (provable-looking), a233386, a304523 all already have PRs (6/3/1 open).

Daily literature check: 2026-12-24 (no change; mo-278218 still open upstream).


