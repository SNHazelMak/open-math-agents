# Conference, session 1 (teams path-map, saddle-map)

## 1. Independently verified results

| Team | Source | max_err | mean_err | sha256 (prefix) | Beats incumbent 0.4641016151377557 | Hit |
|---|---|---|---|---|---|---|
| path-map | path-map/verified_s1.json | 0.4641016151377555 | 0.464101615137755 | bf4139a1 | no | no |
| saddle-map | saddle-map/verified_s1.json | 0.4641016151377555 | 0.464101615137755 | bf4139a1 | no | no |

Both teams' verified files, and shared_best.json (source path-map/verified_s1.npy), carry the same sha256. Both teams therefore ended with the unchanged incumbent psi* (2sqrt3-3). No improvement exists; the only verified result is a re-score of the incumbent.

## 2. What each job achieved (from its logs)

**path-map** (job_s1.out.json: status ok, 6856 s; run1/log.txt, paths.jsonl, descents.jsonl, minima.jsonl)
- Found 48 Mobius-Kantor automorphisms. The log reports 2 lifting permutations and 23 distinct non-lifting images. Its best conj+relabelling alignment is overlap 1.0000000000000075, i.e. lifting.
- 11 string paths from psi* to images, with overlaps 0.8006 (2), 0.7831 (7) and 0.7321 (2). Smooth-surrogate barriers (max image max_err minus 0.4641) are 0.0427-0.0473 (max image 0.4982-0.5114).
- 190 descents were run. Most returned to the psi* signature at 0.4659 (short descents) or 0.46437 (long descents). Short descents from some interior images stopped at 0.4796-0.5000 with same_as=None. These are non-converged descents, not verified minima.
- minima.jsonl holds only psi*, so no new minimum was found. This is the log's own "done. best 0.4641 pool [psi*]".

**saddle-map** (job_s1.out.json: status ok, 7145 s; progress.jsonl, 8587 lines)
- Ran 3 starts: 3753 launches, 3323 passes, 571 unconverged, 526 endpoints, 256 index audits and 142 transverse-branch follow-ups. A final budget_reached event is logged. Best stays at the incumbent.
- Per its notebook: the lowest non-gauge curvature is 0.2159 (syndromes 1876 and 6372). Trial 4 reached a smooth stationary point scoring 0.5195, with exits back to the incumbent. Trial 14 reached 0.5281, with one exit scoring 0.5000007.
- A restricted index-one point (0.5575) had at least two descending directions in the full-space audit. No full index-one saddle was verified.
- Check: I counted events by type in progress.jsonl and the counts above match. I did not recompute any score.

## 3. Cross-team suggestions (only from the other team's verified or reproducible findings)

**path-map**
1. Use saddle-map's stability filter on your path maxima and 0.4796-0.5000 descent end points. Its notebook shows a restricted index-one point can have at least two descending directions in the full space (saddle-map/notebook.md, `index_audit`). Test your string maxima with Hessian-vector audits before calling them saddles.
2. saddle-map found stationary points scoring 0.5195, 0.5281 and 0.5575, with annealed exits at about 0.5000 (saddle-map/notebook.md). Your short descents also plateau at 0.4999-0.5000 (path-map/run1/log.txt). Compare fingerprints to check whether these are the same family.
3. Use saddle-map's lowest non-gauge curvature, 0.2159 at syndromes 1876 and 6372, as a check on your barrier estimates (path-map/notebook.md vs saddle-map/notebook.md). The LSE beta 60 and beta 12 surrogates differ, so treat this as a consistency check only.

**saddle-map**
1. path-map's tabulated barriers (path-map/run1/paths.jsonl: 0.034-0.047 to symmetry-related images) can seed your charts. The 0.50 plateau sits between psi* and its images, which supports your 0.5000007 exit. Start from the image-side midpoints.
2. path-map's descents with same_as=psi* (0.4659 short, 0.46437 long, path-map/run1/descents.jsonl) show that your two "annealed exits returned to the incumbent fingerprint" are expected. Skip the exits that resemble those paths.
3. Use path-map's signature (sorted 35 cut errors plus 56 triple excesses, 4 decimals; path-map/notebook.md) and its 48 MK automorphisms. You can then quotient your 526 endpoints by symmetry and count distinct classes before further audits.

## 4. Duplicated effort and dead ends to stop

- Both teams spent about 2 hours on near-incumbent regions and returned the identical incumbent. Neither produced a new minimum. Stop pure restarts around psi*; they only re-find it.
- Both teams rely on a log-sum-exp surrogate with different temperatures (beta 60 vs 12, rising to 600000). Do not run both on the same neighbourhood. Fix one temperature schedule and share it.
- path-map's short descents from interior images give 0.4659 or about 0.5000. They are not converged minima. Stop short descents and use longer descents only if aimed at a new class.
- Equal fingerprints or near-equal scores do not prove LU equivalence, and neither team has established an exhaustive map (saddle-map/notebook.md). Stop making claims about completeness.
- Inconsistent conj-alignment evidence: path-map's dry run gives overlap sqrt3-1 = 0.7320508 for identity-relabelled conj(psi*), while run1 finds overlap 1 for a different relabelling (conj[4,7,6,3,0,5,2,1]). Resolve this once. Then stop re-running alignment.
- No tabulated gain from tests of the 11 images already run. Do not repeat those string paths.
