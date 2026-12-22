# Group-theory screen, EXISTS and OTHER rows: Phase 0 triage (2026-12-22)

Verdict: **no viable target**. No paid work was started.

## Screen staleness
- 34 of the 115 screen rows already have a `proofs/<id>.lean` on upstream main (see `screen_vs_upstream.txt`), for
  example mo-394185, mo-279793, mo-439582, mo-331067 and mo-433449.R1.H1.
- `lefttosolve.com/api/problems/<id>` still shows `solution: null` for some of them. Always check
  `git ls-tree upstream/main proofs/`.
- `screen_unsolved_prs.txt` maps open PRs, by title search, for the 81 unsolved rows.

## Finite or elementary candidates and why each was dropped
- opg-growth…R2.H2.R3.H2. True and elementary: |γ_{i+1}/γ_{i+2}| ≤ |γ_i/γ_{i+1}|^d gives
  |P| ≤ |P^ab|^(1+d+…+d^(c-1)). Dropped because of two open PRs (#300481 with check skipped, #309702 with no checks).
- mo-376772.R1.H1. Characters of irreducible representations are orthonormal, so there are at most |Q| irreducible
  characters. Dropped because PR #329813 passes its check.
- Misstatements (toy examples, not the open question; not exploited): mo-175738, mo-362173, mo-207708 and mo-485088.
  Each has many spam PRs.

## The rest is research-open with no finite witness
- Burnside/Engel-type questions: mo-287867 (variety of residually nilpotent groups) and mo-440101.
- Jónsson group at a limit cardinal: mo-344896.
- Questions that need CFSG or huge groups: mo-434103, mo-441151, mo-447183, mo-501491 (J4) and mo-472915.
- Famous open problems: mo-391202, mo-402884, mo-237026 and mo-362411.
- Markel S3 general case: ConjugacyClassSizes R1.H2.R1.H2.
