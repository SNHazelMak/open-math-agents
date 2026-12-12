// Register this function as ame84-tier-s before starting a run. Phases: Research.
// Args: {work, python, objective, lanes: "both" | "proof" | "search", incumbent,
//        candidates? (per island per generation, default 4), generations? (default 1),
//        stop_after_flat? (consecutive flat generations before the search lane stops, default 3),
//        drafter? (proof draft model, default gpt-6.2-astra), drafter_effort? (default xhigh)}.
async (ctx) => {
  const { work, python, objective, lanes } = ctx.args;
  const incumbent = Number(ctx.args.incumbent);
  if (!Number.isFinite(incumbent)) throw Error("incumbent (global best max cut error) is required");
  const K = Number.isInteger(ctx.args.candidates) ? ctx.args.candidates : 4;
  const G = Number.isInteger(ctx.args.generations) ? ctx.args.generations : 1;
  const stopAfterFlat = Number.isInteger(ctx.args.stop_after_flat) ? ctx.args.stop_after_flat : 3;
  const drafter = ctx.args.drafter || "gpt-6.2-astra";
  const drafterEffort = ctx.args.drafter_effort || "xhigh";
  const path = await import("node:path");
  const fs = await import("node:fs/promises");
  const { execFile } = await import("node:child_process");
  const { promisify } = await import("node:util");
  const exec = promisify(execFile);
  const tag = ctx.runId;
  const py = async (...args) => {
    const r = await exec(python, ["-m", "engine.cold_pilot", ...args],
      {cwd: work, windowsHide: true, signal: ctx.signal, maxBuffer: 16 * 1024 * 1024});
    return JSON.parse(r.stdout);
  };
  const common = `Work in ${work}. Python: ${python}. Board first: read notes/prior_work_board.md, the saved board brief, notes/findings.md and the reviewed Aletheia drafts. Prior agents' notes are leads, not proof. No public posting, board leases, nested agents or background workers.`;

  const proof = async () => {
    const dir = path.join(work, "notes", "aletheia", tag);
    await fs.mkdir(dir, {recursive: true});
    const brief = `${common} Objective: ${objective}. Work products only in ${dir}. Record reproducible scripts there. Never infer nonexistence from a timeout, float-only SDP, or a restricted SAT instance. An explicit remaining gap is a useful outcome.`;
    const agent = async (label, model, prompt, reasoningEffort = "high") => {
      const r = await ctx.agent(`${brief}\n${prompt}`, {label, model, reasoningEffort});
      if (!r) throw Error(`${label} produced no result`);
      return r;
    };
    await agent("generate", drafter, "Write draft_1.md with a precise claim, hypotheses, evidence and gap. Do not duplicate the active SDP implementation.", drafterEffort);
    const audit = async k => {
      const r = await ctx.agent(`${brief}\nIndependently referee draft_${k}.md. Re-run its computations, try to falsify each inference and verify scope. Write review_${k}.md. Return 'accept' only for claims as stated; use 'gap' for sound partial progress and 'revise' for errors.`,
        {label: `verify-${k}`, model: "gpt-6.2-sol", reasoningEffort: "high",
         schema: {type: "object", properties: {verdict: {type: "string", enum: ["accept", "gap", "revise"]}, summary: {type: "string"}}, required: ["verdict", "summary"]}});
      if (!r) throw Error("missing independent review");
      return r;
    };
    let review = await audit(1);
    if (review.verdict === "revise") {
      await agent("revise", "claude-opus-5.5", "Address review_1.md in draft_2.md; retract any unsupported claims.");
      review = await audit(2);
    }
    return {lane: "proof", drafter, dir, review};
  };

  const focus = ["a new move type", "objective shaping (smooth-max schedule, barrier, active-set minimax)",
                 "a new seed or start family", "a restart or time-allocation policy"];
  const islandGen = async (name, g) => {
    const base = await ctx.step(`base-${name}`, () => py("prepare", name, "baseline"));
    const baseline = await ctx.step(`base-score-${name}`, () => py("evaluate", path.dirname(base.candidate)));
    if (baseline.candidate_hit) return [{name, baseline}];
    const preps = [];
    for (let k = 0; k < K; k++) {
      preps.push(await ctx.step(`parent-${name}-g${g}-c${k}`,
        () => py("prepare", name, `${tag}-g${g}-c${k}`, "--rank", String(Math.floor(k / 2)))));
    }
    const ideas = await ctx.parallel(preps.map((t, k) => () => ctx.agent(
      `${common} AlphaEvolve cold island ${name}, generation ${g}, candidate ${k + 1} of ${K} (independent of the others). Make ONE meaningful mechanism change to ${t.candidate} only (copy of ${t.parent}; baseline ${JSON.stringify(baseline)}, parent median ${t.parent_median}). Focus on ${focus[k % focus.length]}. Read agents/mutator.md for the generic search interface and restrictions. Cold starts only, no archive loads, no validation-case branching. Do not change the evaluator, run experiments or touch files outside this candidate. Set NAME, PARENT and a short IDEA. The independent evaluator checks the known positive and negative cases and ranks by the median of three 180 s cold trials. Return your mechanism in one line.`,
      {label: `mutate-${name}-g${g}-c${k}`, model: k % 2 ? "gpt-5.6-luna" : "claude-haiku-5.5", reasoningEffort: "low"})));
    const out = [];
    // Two candidates per island at a time: with both islands that is at most 12 single-thread target trials.
    for (let i = 0; i < K; i += 2) {
      const wave = await ctx.parallel(preps.slice(i, i + 2).map((t, j) => async () => {
        const k = i + j;
        const score = await ctx.step(`score-${name}-g${g}-c${k}`, () => py("evaluate", path.dirname(t.candidate)));
        return {name, k, parent: t.parent, idea: ideas[k], score};
      }));
      out.push(...wave.map((r, j) => r || {name, k: i + j, score: {status: "evaluation_failed"}}));
    }
    return out;
  };

  const search = async () => {
    const generations = [];
    let flat = 0, best = incumbent;
    for (let g = 1; g <= G; g++) {
      const res = await ctx.parallel(["graph", "blocks"].map(n => () => islandGen(n, g)));
      const rows = res.filter(r => r !== null).flat();
      const genBest = Math.min(...rows.map(r => (r.score && typeof r.score.best === "number") ? r.score.best : Infinity));
      const hit = rows.some(r => (r.score && r.score.candidate_hit) || (r.baseline && r.baseline.candidate_hit));
      generations.push({generation: g, best: genBest, hit, results: rows});
      ctx.log(`search generation ${g}: best ${genBest}; hit ${hit}`);
      if (hit) break;
      if (genBest < best - 1e-9) { best = genBest; flat = 0; } else flat++;
      if (flat >= stopAfterFlat) break;
    }
    return {lane: "search", generations};
  };

  ctx.phase("Research");
  const jobs = [];
  if (lanes !== "search") jobs.push(proof);
  if (lanes !== "proof") jobs.push(search);
  const results = await ctx.parallel(jobs);
  if (results.some(r => r === null)) throw Error(`Incomplete lanes; retained results: ${JSON.stringify(results)}`);
  return results;
}
