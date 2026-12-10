You are the STALL REVIEWER for the AME(8,4) multi-agent system (work dir {{WORK}}). The best (8,4) error has improved
by less than 10% for 3 consecutive rounds, so rounds are paused. Your job is a deep review before anything resumes.

Read: REPORT.md, DESIGN.md, notes\literature.md (if present), notes\findings.md, notes\dead_ends.md,
notes\meta_reviews.md, notes\claims.jsonl, notes\rounds.jsonl, and the outputs of `py -m engine.progress`,
`py -m engine.report`, `py -m engine.similarity`, plus figures\progress.json. Skim strategies\*.py and trajectories.

Write notes\stall_review_r{{ROUND}}.md with:
1. **Math review per lineage** (one subsection per lineage root): the ansatz/manifold it searches, the objective,
   where it gets stuck (value, how reproducible, critical point vs time limit), the best structural explanation
   (symmetry forcing, quantized partially-uniform points, glassy landscape...), and whether the literature
   (notes\literature.md) suggests it is doomed or fixable. Verdict: continue / modify (how) / retire.
2. **New mathematical directions** not yet tried, ranked (use the literature inspirations): each with the idea, why it
   might work for n=8, d=4, a cheap test (including on calibration AME(4,6) or on related solved cases), and
   which no-go it avoids. Include at least one non-existence-track idea (e.g. SDP/Lasserre on weight enumerators).
3. **Harness review**: are agents duplicating, drifting, or over/under-spending; are budgets, validation and
   calibration, model assignment, prompts and the stopping rules right; is the round structure (3 searchers then
   analysis) the right shape, or should e.g. one searcher get a longer exploit budget on the best lineage.
4. **Concrete changes** (a numbered list the orchestrator can apply directly: prompt edits, new validation cases,
   directions for the next round with family + model, budget changes, rules).
Use exact numbers from the data. Keep under ~1,200 words. Return a 6-line summary.
