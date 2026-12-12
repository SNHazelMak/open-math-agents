// Register this function as ame84-tier-s before starting a run. Phases: Research.
// Args: {work, python, objective, lanes: "both" | "proof" | "search"}.
async (ctx) => {
  const { work, python, objective, lanes } = ctx.args;
  const path = await import("node:path");
  const fs = await import("node:fs/promises");
  const { execFile } = await import("node:child_process");
  const { promisify } = await import("node:util");
  const exec = promisify(execFile);
  const tag = ctx.runId;
  const py = async (...args) => {
    const r = await exec(python, ["-m", "engine.cold_pilot", ...args], {cwd: work, windowsHide: true, signal: ctx.signal});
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
    await agent("generate", "gpt-6.2-astra", "Write draft_1.md with a precise claim, hypotheses, evidence and gap. Do not duplicate the active SDP implementation.", "xhigh");
    const audit = async k => {
      const r = await ctx.agent(`${brief}\nIndependently referee draft_${k}.md. Re-run its computations, try to falsify each inference and verify scope. Write review_${k}.md. Return 'accept' only for claims as stated; use 'gap' for sound partial progress and 'revise' for errors.`, {label: `verify-${k}`, model: "gpt-6.2-sol", reasoningEffort: "high", schema: {type:"object",properties:{verdict:{type:"string",enum:["accept","gap","revise"]},summary:{type:"string"}},required:["verdict","summary"]}});
      if (!r) throw Error("missing independent review");
      return r;
    };
    let review = await audit(1);
    if (review.verdict === "revise") {
      await agent("revise", "claude-opus-5.5", "Address review_1.md in draft_2.md; retract any unsupported claims.");
      review = await audit(2);
    }
    return {dir, review};
  };
  const island = async name => {
    const base = await ctx.step(`base-${name}`, () => py("prepare", name, "baseline"));
    const baseline = await ctx.step(`base-score-${name}`, () => py("evaluate", path.dirname(base.candidate)));
    if (baseline.candidate_hit) return {name, baseline};
    const t = await ctx.step(`parent-${name}`, () => py("prepare", name, tag));
    const prompt = `${common} AlphaEvolve cold island ${name}. Make ONE meaningful mechanism change to ${t.candidate} only (copy of ${t.parent}; baseline ${JSON.stringify(baseline)}, parent median ${t.parent_median}). Read agents/mutator.md for the generic search interface and restrictions. Cold starts only, no archive loads, no validation-case branching. Do not change evaluator, run experiments or tools outside this worktree. Give NAME, PARENT and a short IDEA. The independent evaluator checks the known positives/negative and ranks by median of three 180s cold trials. Return your mechanism in one line.`;
    const idea = await ctx.agent(prompt, {label:`mutate-${name}`, model:name==="graph"?"claude-haiku-5.5":"gpt-5.6-luna", reasoningEffort:"low"});
    if (!idea) throw Error(`mutation failed: ${name}`);
    const score = await ctx.step(`score-${name}`, () => py("evaluate", path.dirname(t.candidate)));
    return {name, idea, score};
  };
  ctx.phase("Research");
  const jobs = [];
  if (lanes !== "search") jobs.push(proof);
  if (lanes !== "proof") jobs.push(() => island("graph"), () => island("blocks"));
  const results = await ctx.parallel(jobs);
  if (results.some(r => r === null)) throw Error(`Incomplete lanes; retained results: ${JSON.stringify(results)}`);
  return results;
}
