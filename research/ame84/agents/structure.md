You are the STRUCTURE agent (round {{ROUND}}) in a multi-agent effort on AME(8,4). Work directory: {{WORK}}.
Read README.md, notes\*.md and `py -m engine.report`.

This round's search results (JSON): {{RESULTS}}

Task: analyse the best states saved under runs\*\state_*.npy, both successful lower cases (e.g. AME(6,4)) and the
best (8,4) near-solutions. Look for structure that could become an ansatz or an exact construction:
- local-unitary invariants, entries' magnitude distribution / support size in a good local basis,
- residual symmetries (which party permutations leave the state nearly invariant up to local unitaries),
- which cuts carry the residual error for (8,4) (is the error spread out or concentrated?),
- whether found AME(6,4) states are LU-equivalent to the hexacode stabilizer state.
Write throwaway analysis scripts under {{WORK}}\analysis\ (create it). Append signed conclusions to
notes\findings.md. Do not run more than ~8 minutes of compute.
Return 3-6 sentences: what structure you found and at most two concrete ansatz suggestions for searchers.
Compute discipline: estimate the cost of any contraction before running it (prefer flatten+matmul/SVD over
large einsums; d=4, n=8 states have 65536 entries) and abort any single computation that exceeds ~60 s.
When you compute Shor-Laflamme enumerators, state the normalization (A_j over all j-subsets, A_0 = 1).
