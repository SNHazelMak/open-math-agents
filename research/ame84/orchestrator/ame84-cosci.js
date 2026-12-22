// Register as ame84-cosci. Phases: Generate, Reflect, Rank.
// Co-Scientist-style hypothesis tournament (Google Co-Scientist, Tier A in the user's survey): generators from different model
// families propose concrete, testable constructions for AME(8,4); a reflection agent screens them against dead ends and prior
// work; a ranking agent runs pairwise comparisons (Elo-style) and returns the top-K as ready-to-run team briefs for ame84-teams.
// Args: {work, python, k? (default 2), per_generator? (default 3)}.
async (ctx) => {
  const { work, python } = ctx.args;
  const k = Number.isInteger(ctx.args.k) ? ctx.args.k : 2;
  const per = Number.isInteger(ctx.args.per_generator) ? ctx.args.per_generator : 3;
  const path = await import("node:path");
  const fs = await import("node:fs/promises");
  const dir = path.join(work, "notes", "cosci", ctx.runId.slice(0, 8));
  await fs.mkdir(dir, {recursive: true});
  const context = `Work in ${work}. Python: ${python}. Read first: LEARNINGS.md (especially section 7 and later), REPORT.md, notes/dead_ends.md, notes/literature_tricks.md (literature and what is redundant), notes/prior_work_board.md, orchestrator/automation_prompt.md (Approach history: approaches 1-9 all stalled), notes/aletheia/36426e0b-0034-4477-afa5-8711502fdc9b/draft_1.md (the exact 2*sqrt(3)-3 state and its code), notes/qed/twisted-44-nogo-96644ba6/plan.md, teams/8809551f-24fe-49b5-9ae9-39bc9b6ba2b5/conference_s1.md. The goal is an AME(8,4) state (all 35 four-party cuts maximally mixed); the current best maximum cut error is 2*sqrt(3)-3, a strict local minimum mod LU, with a Moebius-Kantor triple-defect fingerprint. Exhausted: blind random-start descent (about 0.73-0.78 floors); local moves, saddles and paths around the record; stabilizer/graph/Z4/CWS code censuses (consistent with the published no-stabilizer theorems); non-group-type error bases; Rather-style polar iteration; sparse/block ansatze; SAT for the board's R2.H1 matched-rectangle supports (k=1 and six-period k=2 refereed impossible). Prefer hypotheses that are genuinely outside all of these. No public posting, leases, nested agents or background processes; do not run long computations.`;
  const hypSchema = {type: "object", required: ["hypotheses"], properties: {hypotheses: {type: "array", items: {type: "object",
    required: ["title", "construction", "why_new", "test"], properties: {title: {type: "string"}, construction: {type: "string"},
    why_new: {type: "string"}, test: {type: "string"}}}}}};
  ctx.phase("Generate");
  const gens = [["claude-opus-5.5", "algebraic and coding-theoretic constructions (quantum codes, ((7,4,4))_4 / ((8,1,5))_4 structure, non-additive or CWS codes, group-circulant forms as in Bevins-Bidav arXiv:2608.05781)"],
                ["gpt-6.3-astra", "symmetry- and representation-theoretic ansatze (twisted or antiunitary symmetries, GL(2,3) or other groups acting on parties and locally, equivariant parametrisations seeded from known states)"],
                ["gpt-6.2-sol", "numerical-analytic and structural ideas (different objectives or homotopies, continuation from AME(8,5) or AME(8,4)-like mixed relaxations, perfect-tensor gluing, fingerprints other than Moebius-Kantor)"]];
  const proposals = await ctx.parallel(gens.map(([m, focus], i) => () => ctx.agent(
    `${context}\nYou are GENERATOR ${i + 1} in a Co-Scientist-style tournament. Focus: ${focus}. Propose ${per} distinct, concrete hypotheses: each a specific construction or search space that might contain an AME(8,4) state or beat 2*sqrt(3)-3, that has NOT been tried (check dead_ends.md and LEARNINGS.md), and that can be tested by one unattended 45-minute Python job seeded with structured starts. Give: title, the construction precisely, why it is new relative to what was tried, and the test (what the job computes, success criterion).`,
    {label: `generate-${i + 1}`, model: m, reasoningEffort: "high", schema: hypSchema})));
  const all = proposals.filter(p => p && Array.isArray(p.hypotheses)).flatMap((p, i) => p.hypotheses.map((h, j) => ({id: `H${i + 1}${j + 1}`, ...h})));
  if (all.length < 2) throw Error("too few hypotheses");
  await fs.writeFile(path.join(dir, "hypotheses.json"), JSON.stringify(all, null, 1));
  ctx.phase("Reflect");
  const reflected = await ctx.agent(`${context}\nYou are the REFLECTION agent. Review every hypothesis in ${path.join(dir, "hypotheses.json")}. For each: is it genuinely new (not a dead end or a repeat of a tried approach; cite the file if it repeats), is it mathematically sound (e.g. not excluded by a refereed theorem such as the coset-support no-gos, cycle-type exclusions, stabiliser exclusions), and is it testable in one 45-minute job? Write ${path.join(dir, "reflection.md")}. Return the ids that survive, with a short critique for each.`,
    {label: "reflect", model: "gpt-6.2-sol", reasoningEffort: "high", schema: {type: "object", required: ["survivors"], properties: {survivors: {type: "array", items: {type: "object", required: ["id", "critique"], properties: {id: {type: "string"}, critique: {type: "string"}}}}}}});
  const ids = new Set((reflected && reflected.survivors || []).map(s => s.id));
  const pool = all.filter(h => ids.has(h.id));
  if (!pool.length) return {dir, top: [], note: "no hypothesis survived reflection"};
  ctx.phase("Rank");
  const ranking = await ctx.agent(`${context}\nYou are the RANKING agent. Surviving hypotheses (full text in ${path.join(dir, "hypotheses.json")}, critiques in ${path.join(dir, "reflection.md")}): ${pool.map(h => h.id).join(", ")}. Run a pairwise tournament: compare hypotheses in pairs on (probability of beating 2*sqrt(3)-3 or yielding a decisive structural insight) x (testability in 45 minutes) x (novelty), keeping Elo-style scores, then output the top ${k}. For each winner write a complete, self-contained team brief for an unattended 45-minute job (what to build, how to seed starts, what to log, how to save any state below the incumbent), and choose a model for the team among claude-opus-5.5, gpt-6.3-astra, gpt-6.2-sol. Write ${path.join(dir, "tournament.md")} with the pairings and scores.`,
    {label: "rank", model: "claude-opus-5.5", reasoningEffort: "high", schema: {type: "object", required: ["top"], properties: {top: {type: "array", items: {type: "object", required: ["id", "name", "model", "brief"], properties: {id: {type: "string"}, name: {type: "string"}, model: {type: "string"}, brief: {type: "string"}}}}}}});
  const top = (ranking && ranking.top || []).slice(0, k).map((t, i) => ({...t, name: String(t.name || `h${i + 1}`).toLowerCase().replace(/[^a-z0-9-]/g, "-").slice(0, 32) || `h${i + 1}`}));
  await fs.writeFile(path.join(dir, "top.json"), JSON.stringify(top, null, 1));
  return {dir, top};
}
