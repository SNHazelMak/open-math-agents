# Literature team, round 6

## Result
Best rigorously verified L = 1/13 (no improvement). No new rigorous claim.

## Computation (analysis/team_literature_r6_minima.py/.out)
1500 random L-BFGS starts (4 procs). Distinct local minima < 0.0790: exactly ONE value, 49/625 (109 hits, all within 1e-8).
Its q-profile (q = |c|^2/25): q(0)=1/25, q=1/625 on 600 points (u != 0), q=0 on the 24 points (u=0, v != 0).
i.e. the Alltop/MUB profile: the full Lagrangian {u=0} carries mass 1/25 while all other frames are flat.
Next minima: 0.081344, 0.082875, 0.082934, ... (a quasi-continuum of minima 0.0829-0.0844, none below 0.0813).
So there is a gap (49/625, 0.08134) with no local minima; near-minimizers (< 0.0790) are all in the Clifford orbit of Alltop.
Numerical only, not a proof.

## Literature (NOT verified this round)
Web/arXiv fetching was not done this round; no theorem numbers are claimed. Previously recorded statements in notes/literature.md stand.
To do: read Godsil-Roy Thm on Z_p^2 covariant SICs / Zhu's classification of group-covariant SICs for non-cyclic groups; none is known to me to exclude Z5xZ5 covariant SICs in D=25.

## Proof strategy candidate
Since the unique near-minimizer class has a Lagrangian L (u=0) with s_L = 1/25 (concentrated) while P >= g(s_L) is defeated on balanced states (dead end 2),
split: (A) states with some Lagrangian s_L >= t: bound P via g(s_L) and a refined (stabilizer-state-overlap) bound; (B) balanced states, all s_L < t, where
P is close to 1/13 only if q is nearly uniform i.e. nearly a covariant SIC; a stability/robustness statement for SIC non-existence
(e.g. via exact algebraic/Groebner obstruction: a Z5^2-covariant SIC needs |<psi|W_z|psi>|^2=1/26 for all 624 z with self-dual Fourier constraints) would give P >= 1/13 + delta.
Most promising next step: prove by exact algebra that equality 1/13 is impossible, then quantify with an interval-verified bound for the balanced region.
