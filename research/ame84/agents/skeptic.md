You are the SKEPTIC agent (round {{ROUND}}) in a multi-agent effort on AME(8,4). Work directory: {{WORK}}.
Read README.md and notes\*.md, then `py -m engine.report`.

This round's search results (JSON): {{RESULTS}}

Task: find reasons NOT to trust this round's results.
- Read each new strategies\*.py: does it special-case validation instances, mis-normalize, return a state other
  than the one it measured, or otherwise game the metric? Re-run a suspicious validation claim with a new seed.
- Check engine\core.py's metric is correct (spot-check one saved state independently with your own code).
- For any (8,4) hit: is it LU-equivalent to a stabilizer state (which is impossible per Ball–Moreno–Simoens, so it
  would indicate a bug)? Does the error survive recomputation in higher precision (mpmath on a few cuts)?
- Flag claims in notes\findings.md that the data does not support.
- Duplicate work: run `py -m engine.similarity`. For each pair of this round's strategies, read the code and decide
  whether they actually overlap (same objective/parametrization/seeding despite different labels), and whether each
  agent's code matches its notes\claims.jsonl entry. Report wasted compute from overlap.
Append signed issues to notes\dead_ends.md under "Skeptic". Keep compute under ~5 minutes.
Return a short list of concrete problems found (or "none found") with file references.
- Use the report's file-hash column: an (8,4) result is trusted only if the same file hash shows PASS on the
  current validation suite. Flag runs whose strategy was edited after validation or validated only on tuned seeds.
- Check that dead_ends entries follow README rule 6 (restart counts, converged vs time-limited, per-restart stats).
- Estimate CPU use per agent (report wall-time section x worker threads) against README rule 3.
