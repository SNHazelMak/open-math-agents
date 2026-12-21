# Conference, session 1

Only one team exists in this trial: `code-census`. Cross-team suggestions are therefore impossible, and none are invented.
No computations were run. I only read files and compared SHA-256 hashes.

## 1. Verified results

| Item | Value | Source | Status |
|---|---|---|---|
| Verified score (max_err) | 0.4641016151377569 | `code-census/verified_s1.json` | scored by the verifier |
| Incumbent | 0.4641016151377557 | `verified_s1.json`, `shared_best.json` | `beats_incumbent: false`, `hit: false` |
| Hash of `verified_s1.npy` | 4947483691e0eb13… | `verified_s1.json` | matches my hash of `code-census/verified_s1.npy` and `shared_best.npy` |
| Gap to incumbent | +1.2e-15 | computed from the two values above | roundoff, no improvement |

`code-census/best_state.npy` has a different hash (408fd01b…). It is not the verified state, so ignore it for scoring.
I did not re-run the verifier. "Independently verified" here means the verifier's JSON and the matching file hashes.

## 2. What the job achieved

Source: `job_s1.json`, `job_s1.out.json`, `progress.log`, `summary.json`.

- The job ran `census.py --seconds 7140` and finished with status ok after 7158 s.
- It made 99,727 proposals, of which 81,599 had distinct fingerprints, and refined 820 of them.
- Best encoded score by k:

  | k | Codes | Best encoded score |
  |---|---|---|
  | 2 | 135 | 0.57735 |
  | 3 | 13,362 | 0.49217 |
  | 4 | 41,324 | 0.464101615137756 |
  | 5 | 26,778 | 0.464101615137765 |

- Best engine re-score: 0.4641016151377329 (the reference scores 0.4641016151377541).
- The record bin (0.4641016151377544 ± 1e-8) holds 2 codes at k=4 and 1 at k=5. The summary lists them as ids 3 and 11 (k=4) and 24080 (k=5).
- Tie audit (engine re-score and stabilizer-intersection dimension with the reference):

  | Id | k | Engine score | Intersection dimension |
  |---|---|---|---|
  | 3 | 4 | 0.46410161513773573 | 12 |
  | 11 | 4 | 0.4641016151377329 | 12 |
  | 24080 | 5 | 0.46410161513776205 | 11 |

- The notebook calls ties 3 and 11 sub-codes of the reference, meaning larger logical spaces that contain the reference sector. It does not say this about 24080, which was found later.
  - The k=5 tie 24080 appears only in `summary.json`.
  - The notebook's dry-start numbers (1,499 distinct) are stale against the final run.
- The F4 reference is the best thing found, and nothing improved on it.
- Every record-level score matches the reference to roundoff.

## 3. Suggestions per team

`code-census`: none. No other team's verified or reproducible findings exist to draw from.

## 4. Duplicated effort and dead ends to stop

- Stop random and perturbed-graph proposals, and the stabilizer walk, as a record search. About 99.7k proposals gave no score below the reference beyond roundoff.
  - `walk` produced 25,298 k=4 and 16,277 k=5 codes with no gain (`summary.json`, `by_method_k`).
- Stop counting ties as new orbits. All three record ties are subspace relatives of the reference (intersection dimension 11–12), and they have not been shown inequivalent as optimized vectors.
  - The notebook's own caveat applies: code containment is not equivalence.
- Stop pursuing k=2 and k=3 in this family. Their best scores are 0.577 and 0.492, clearly worse than the reference.
- Next session, finish the tie-equivalence audit for id 24080 before spending more compute. Also fix the stale notebook numbers.
