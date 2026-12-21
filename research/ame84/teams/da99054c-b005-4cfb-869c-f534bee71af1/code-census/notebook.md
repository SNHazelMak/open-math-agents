# Approach 6, round 2: structured stabilizer census

**Plan.** Target at least 5,000 distinct support fingerprints. Generate binary stabilizer states from both archived F4 edge lists, from perturbations of their binary graphs, and from random binary graphs. Kill low-site-weight words by taking the common kernel of nonlocal parity checks on the graph generator coefficients, rather than deleting a physical site. Choose successive checks that cover many remaining words; finish with an exact affine linear solve when possible. This is a bounded covering heuristic, not a certificate of minimum codimension. Take further random hyperplanes when a larger requested codimension is needed. A second generator walks from the reference and discovered codes in FIFO order: take a random hyperplane, then add a commuting generator outside the previous code only if its entire new coset has site weight at least five. Also take random subcodes and supercodes without pairing those two steps. The restriction concerns stabilizer elements, **not** normalizer distance.

Screen every new invariant fingerprint with two logical-state starts. After the first hundred, refine the current best ceiling(1%) by quick score, with 20 starts and epigraph SLSQP. Histograms report achieved values, not certified minima. The hash is invariant under site permutations and local Clifford transformations, not a complete equivalence test. Distinct-hash counts are conservative; no claim about arbitrary local unitaries. The job deliberately does not convert an odd-weight Z4 controlled phase to a binary Clifford generator. Archived F4 data are edge constants only; no archived state loads.

## Reproduction

From `research\ame84`, PowerShell:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$team='teams\da99054c-b005-4cfb-869c-f534bee71af1\code-census'
$job=Join-Path $team 'census.py'
& $py -B $job --seconds 65
& $py -B $job --seconds 61
Get-Content "$team\progress.log","$team\summary.json"
```

These are real production-loop commands, not a separate smoke-test path. The second resumes the first; running them again advances the checkpoint. Wall-clock boundaries depend on the machine. For production: `& $py -B $job --seconds 7140`. SQLite commits after each proposal/refinement; the JSON report and tensor are replaced atomically. `--seconds 0` re-runs controls and rebuilds the summary without new proposals. The first run preceded the addition of the audit of every tie; the second ran the final code. Reports include tie IDs, full hashes, equivalence results, engine re-scores, and the dimension of intersection with the reference stabilizer in the specified physical frame. Tie tolerance is $10^{-8}$; a record improvement requires $10^{-6}$.

## Dry-start findings

- **Verified (exact):** Each imported F4 binary graph has 30 nonidentity stabilizer words on at most four sites. The eligible graph subcode is the coefficient kernel: a word survives precisely when its coefficient vector has zero syndrome. Reproduce with the `known_graphs` assertion and `cover` in either command above. Nonzero affine syndrome on all remaining bad vectors eliminates them in a single check.
- **Verified (re-scored):** The analytic reference gave 0.4641016151377557 encoded, 0.4641016151377541 in `engine.core`, and 0.4641016151377827 after logical optimization from the reference. The first three nonreference logical vectors agreed with the engine within $5\times10^{-14}$. See `progress.log` from the commands above.
- **Numerical:** First 65 seconds: 686 distinct fingerprints from 835 attempts. Resumption added 813 in 61 seconds, for 1,499 distinct fingerprints, 1,829 attempts and 16 refinements. Generation totals: exact F4 graphs 104, perturbed F4 181, random graphs 147, subcodes 118, supercodes 115, replacements 834. Counts by $k=2,3,4,5$: **16, 260, 749, 474**. Corresponding best achieved encoded scores: **0.577350269190, 0.492167779929, 0.464101615138, 0.592349751745**. No improvement beyond roundoff. Reproduce counts after subsequent runs with `select k,method,count(*) from codes where id<=1499 group by k,method` in `checkpoint.sqlite`.
- **Numerical, then verified (engine re-score and exact code containment):** Only IDs **3** and **11** tied the reference, both $k=4$ and both from the subcode generator. Their full-state engine scores were **0.46410161513773573** and **0.4641016151377329**. Neither code is equivalent to the $k=3$ reference (different dimension). Each stabilizer is a rank-12 subspace of its rank-13 reference stabilizer: the exact intersection contains 4,096 words. Thus these are larger logical spaces containing the reference sector up to stabilizer signs, not evidence for a new record-state orbit. Code containment does not prove equivalence of the optimized vectors. Reproduce: `& $py -B $job --seconds 0` and inspect `tie_audit_id_encoded_engine_reference_intersection_dimension` and `record_ties_id_hash_k_value_equiv` in the summary.
- **Numerical (histogram snapshot):** Nonempty bins only; each entry gives counts for $k=2,3,4,5$. Record bin ($c\pm10^{-8}$): `0/0/2/0`; [0.48,0.50): `0/1/0/0`; [0.50,0.55): `0/2/1/0`; [0.55,0.60): `8/8/6/1`; [0.70,0.75): `1/0/0/2`; [0.75,0.80): `2/1/24/238`; [0.80,0.85): `3/58/565/233`; [0.85,0.90): `2/177/151/0`; [0.90,1.00): `0/13/0/0`. Use the two dry-start commands and `summary.json` for bin edges and future counts.
