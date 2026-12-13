
- Numerical (smoke, seed 515203): {'cycles': (8,), 'twists': 'Q', 'mu_turns': '1/32', 'dim': 2048, 'round': 0}, best restricted endpoint 0.906065565149, engine re-score. Reproduce with `python -B teams\427f0a7b-93f0-48e3-accb-b5caec2fdcb9\census\census.py --smoke`.

- Numerical (smoke, seed 515203): {'cycles': (8,), 'twists': 'Q', 'mu_turns': '1/32', 'dim': 2048, 'round': 0}, best restricted endpoint 0.88788069034, engine re-score. Reproduce with `python -B teams\427f0a7b-93f0-48e3-accb-b5caec2fdcb9\census\census.py --smoke`.

- Numerical (pilot, seed 515203): {'cycles': (8,), 'twists': 'Q', 'mu_turns': '1/32', 'dim': 2048, 'round': 0}, best restricted endpoint 0.762405111397, engine re-score. Reproduce with `python -B teams\427f0a7b-93f0-48e3-accb-b5caec2fdcb9\census\census.py --pilot`.

- Numerical (smoke, seed 515203): {'cycles': (8,), 'twists': 'Q', 'mu_turns': '1/32', 'dim': 2048, 'round': 0}, best restricted endpoint 0.88788069034, engine re-score. Reproduce with `python -B teams\427f0a7b-93f0-48e3-accb-b5caec2fdcb9\census\census.py --smoke`.
## Session 1 — blind twisted eigenspaces

Plan: exhaustively inventory the spectrum before doing timed searches. Use one permutation on consecutive site labels for each requested cycle type; apply one twist at each first site. In `sectors.tsv`, A is diag(1,1,-1,-1), B is diag(1,-1,1,-1), Q is diag(1,i,-1,-i), I is identity. `mu_turns` means the exponent in turns, not radians. The previous census team directory specified in the brief was absent. No fitted states or frames were used.

Reproduction (PowerShell from `research\ame84`):

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d='teams\427f0a7b-93f0-48e3-accb-b5caec2fdcb9\census'
$env:OPENBLAS_NUM_THREADS='4'; $env:MKL_NUM_THREADS='4'
& $py -B "$d\census.py" --audit  # exact inventory and numerical cross-check
& $py -B "$d\census.py" --pilot  # one full-budget sector
& $py -B "$d\census.py"          # research job
```

- **Verified (exact, integer enumeration):** 9,447 nonempty labelled sectors reduce to 297 representatives under specified equivalences (not claimed minimal). For word-orbit length $l$ and holonomy $i^h$, the orbit contributes once exactly when $\mu^l=i^h$. For each twist tuple the dimensions sum to 65,536. Exchange equal cycles; a uniform alphabet permutation on one cycle identifies A and B. On each A or Q cycle a uniform digit relabelling shifts the twist by a scalar $-1$ or $i$ respectively. Complex conjugation plus digit negation on every Q cycle identifies conjugate characters without changing cut errors. These last maps are objective isometries, not necessarily LU equivalences of individual states.
- **Verified (exact, rank certificate):** 174 of 297 representatives cannot contain AME, and 142 cannot beat the incumbent **inside the eigenspace** (no obstruction after release). For each oriented 4-cut take the smallest $p>0$ preserving the cut. Then $T^p=U\otimes V$. In the local eigenbases a flattening connects only blocks with $\alpha\beta=\mu^p$. Its Schmidt rank is at most $\sum_\alpha\min(m_U(\alpha),m_V(\mu^p/\alpha))$. Exact monomial orbit multiplicities give best cut caps 64, 128, 240, 252, 256 for respectively 49, 93, 30, 2, 123 representatives. Purity implies squared cut error at least $256/r-1$ for rank at most $r$. Thus 142 sectors have worst error at least 1; the 123 unexcluded sectors are *not* existence witnesses. `sectors.tsv` provides caps and witness cuts in the canonical labelling. Reproduce via `--audit`.
- **Numerical:** `--audit` checks projected objective against the official scorer on two random states per geometry; eight witness cuts (see `audit.jsonl`) are also checked by SVD. In particular (6,2), IQ, character 1 has a measured rank 64 as predicted.
- **Numerical:** `--pilot` reaches 0.762405111397 restricted, 0.757265899558 after full release, in the 2,048-dimensional Q-twisted 8-cycle sector at 1/32 turn. Both endpoints have all 56 triples non-maximal (defect threshold $10^{-5}$). These are fixed-budget upper bounds, not stationary floors or lower bounds. No new incumbent. The first early `--smoke` entry used an earlier unbundled minimax step; subsequent entries use the final bundle and charge blocks.
- **Numerical table protocol:** three independent full-eigenspace Gaussian starts per visited sector; 28 restricted steps split between smooth-max temperatures 7 and 40 and a proximal max bundle (up to 8 cuts, exact-max backtracking); a normalized 0.012-amplitude unstructured perturbation precedes 16 unrestricted steps from the best. Subspaces are interleaved by geometry; rank-obstructed sectors come last within each type. `census.tsv` is an atomic live table; blank means not yet measured. `endpoints.jsonl` records each start/release and triple defects, scored in complex128 by `Problem.metrics`. The diagonal power $T^{\mathrm{lcm}}$ fixes total digit charge in each sector: this gives exact smaller matrix blocks, not an extra ansatz. Individual cut-orbit values are used only internally for the optimization. The incumbent is used only for the saving threshold and initial output, never for fitting or initialization. All timed numerical rows reproduce with the job command above; a timeout may leave some blank.

- Numerical (job, seed 515203): {'cycles': (8,), 'twists': 'Q', 'mu_turns': '1/32', 'dim': 2048, 'round': 0}, best restricted endpoint 0.762405111397, engine re-score. Reproduce with `python -B teams\427f0a7b-93f0-48e3-accb-b5caec2fdcb9\census\census.py`.

## Session 2 — structured starts, not fitted symmetries

- **Verified (S1 moderator re-score):** unchanged incumbent, 0.4641016151377555, `beats_incumbent=false`. Read `Get-Content "$d\job_s1.out.json","$d\verified_s1.json","$d\..\conference_s1.md"` with `$d` as above. The previous trial-ID directory was absent; the complete S1 outputs were in this team folder.
- **Numerical (S1):** all 297 representatives were searched. The best restricted endpoint was 0.762405111397 (8-cycle, Q, 1/32); the best *released* endpoint was 0.756370160273 (8-cycle, Q, 1/16, restricted 0.762529069346). These finite-budget results do not lower-bound sector optima. Reproduce with the S1 command; verify the release minimum by `Import-Csv "$d\census.tsv" -Delimiter ([char]9) | Sort-Object {[double]$_.release_floor} | Select-Object -First 1`.

**Plan:** target only the 123 S1 representatives not excluded by oriented cut ranks. Interleave geometries and increase the budget; do not fit any twist or local frame to a checkpoint. Per geometry generate 4096 blind, cycle-invariant binary quadratic graph phases. Rank them by the sum of $2^{8-r}-1$ over cuts, where $r$ is the binary cross-adjacency rank, keeping six distinct phases. Form randomized superpositions of 2, 6, or 12 graph-basis labels, project via the word-orbit adjoint, then add a small full-sector perturbation. Use 108 restricted smooth-max/bundle steps from each of three starts and 72 full-space steps from the best, perturbed to break symmetry. Official endpoint scores alone determine the table values. Save each table row immediately, including nonmaximal triple defects, and report the signed release drop. Unvisited rows mean no measurement, not exclusion. S2 table: `census_s2.tsv`; start scores and timings: `census_s2.jsonl`.

Reproduce from `research\ame84` with `$py`, `$d`, and four-thread settings as above:

```powershell
& $py -B "$d\census_s2.py" --smoke
& $py -B "$d\census_s2.py" --pilot
& $py -B "$d\census_s2.py"  # production
```

- **Verified (exact; `--pilot`, first JSONL row):** the 13 published code generators span 8192 signed-Pauli labels; none of the nonidentity elements has weight at most four. The multiplicities of group elements of each exact site support are invariants of the normalized code projector under product unitaries: each multiplicity is the squared Hilbert-Schmidt norm of its exact-support component, up to a common factor. Enumerating all 40320 site permutations, only 48 preserve these counts. Their types and multiplicities are identity: 1; $(2^3,1^2)$: 12; $(3^2,1^2)$: 8; $(4^2)$: 6; $(8)$: 12; $(6,2)$: 8; $(2^4)$: 1. **Thus $(7,1)$ and $(5,1^3)$ cannot preserve this code projector, even up to arbitrary product unitaries.** Passing the test for the other types does not prove a symmetry. This is a property of the whole code, not an exclusion for an individual state; the code was not used for initialization.
- **Verified (exact; same command):** testing nontrivial diagonal powers of each twist on at most four sites flags exactly the same 142 representatives with S1 caps 64 or 128 (49 and 93 respectively). Their local product eigenvalue has multiplicity at most half the Hilbert-space dimension, forcing marginal rank at most 128 on a containing four-cut. This independently explains those vetoes; it is not the same argument as the general oriented-cut bound. It yields no new veto among the 123.
- **Numerical (`--smoke`):** three-step smoke test in (8,) A, eigenvalue 1, dim 4096; best 0.877252018132, released 0.831350798033. **Numerical (`--pilot`):** with the production budget the same sector gave 0.742542061672 restricted and 0.739935241043 released, drop 0.002606820629. Both improve on the *S1 sector search*, not on the incumbent. The seed construction and iteration budget both changed; this comparison does not isolate either effect.

- **Numerical (S2 running best)**: {'cycles': '(8,)', 'twists': 'A', 'mu_turns': '0', 'dimension': 4096}; restricted 0.742542061672, released 0.739935241043, drop 0.0026068206. Reproduce with the S2 job command.

- **Numerical (S2 running best)**: {'cycles': '(3, 3, 1, 1)', 'twists': 'AAAA', 'mu_turns': '0', 'dimension': 11008}; restricted 0.739310149593, released 0.729932331319, drop 0.0093778183. Reproduce with the S2 job command.

- **Numerical (S2 running best)**: {'cycles': '(2, 2, 2, 2)', 'twists': 'AAAA', 'mu_turns': '0', 'dimension': 16384}; restricted 0.732396190879, released 0.696253894923, drop 0.036142296. Reproduce with the S2 job command.
