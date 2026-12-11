// Source of the `ame84-evolve` dynamic workflow (AlphaEvolve/FunSearch-style program evolution).
// Register in a new session with dynamic_workflows_manage operation "author" using:
// meta = {
//   name: "ame84-evolve",
//   description: "AlphaEvolve/FunSearch-style program evolution for AME(8,4). Each generation asks engine.evo for `batch` mutation tasks (island-based parent + inspirations), runs cheap single-shot mutator agents in parallel (models rotated, low effort), submits the edited programs to the CPU evaluation queue, and waits for the backlog to drop below max_pending. args: { work: string, generations: integer, batch: integer, max_pending?: integer (default 8), models?: string[] (default claude-haiku-5.5, gpt-5.6-luna), tag?: string }.",
//   phases: [{ title: "Evolve", detail: "Mutate programs and submit them for evaluation" }],
//   argsSchema: { type: "object", required: ["work", "generations", "batch"], properties: {
//     work: { type: "string" }, generations: { type: "integer" }, batch: { type: "integer" },
//     max_pending: { type: "integer" }, models: { type: "array", items: { type: "string" } }, tag: { type: "string" } } }
// }
// Typical run: args { work: "<abs path to research/ame84>", generations: 30, batch: 4, max_pending: 8,
//   models: ["claude-haiku-5.5","gpt-5.6-luna","claude-sonnet-5.5","gpt-6.2-sol"], tag: "pilot3" }, limits { maxAiCredits: 800 }.
// Requires CPU evaluators running: N x `py -m engine.evo evalworker --threads 2` (detached) in the work dir.
// Use a NEW tag per run: the mutator prompt is snapshotted under `${tag}-mutator-prompt`.
async (ctx) => {
  const fs = await import("node:fs");
  const path = await import("node:path");
  const { execFile } = await import("node:child_process");
  const { work, generations, batch } = ctx.args || {};
  if (typeof work !== "string" || !Number.isInteger(generations) || !Number.isInteger(batch)) {
    throw new Error("args must be { work, generations: integer, batch: integer }");
  }
  const maxPending = Number.isInteger(ctx.args.max_pending) ? ctx.args.max_pending : 8;
  const models = Array.isArray(ctx.args.models) && ctx.args.models.length ? ctx.args.models : ["claude-haiku-5.5", "gpt-5.6-luna"];
  const tag = ctx.args.tag || "evo";
  const py = (args) =>
    new Promise((resolve, reject) => {
      execFile("py", ["-m", "engine.evo", ...args], { cwd: work, maxBuffer: 64 * 1024 * 1024, windowsHide: true },
        (err, stdout, stderr) => (err ? reject(new Error(`${args.join(" ")}: ${stderr || err.message}`)) : resolve(stdout)));
    });
  const template = await ctx.step(`${tag}-mutator-prompt`, () => fs.readFileSync(path.join(work, "agents", "mutator.md"), "utf8"));
  const fill = (vars) => {
    let t = template;
    for (const [k, v] of Object.entries(vars)) t = t.split(`{{${k}}}`).join(String(v));
    return t;
  };
  const schema = {
    type: "object",
    required: ["cid", "changed", "idea"],
    properties: { cid: { type: "string" }, changed: { type: "boolean" }, idea: { type: "string" } },
  };
  ctx.phase("Evolve");
  let total = 0;
  for (let g = 0; g < generations; g++) {
    const tasks = await ctx.step(`${tag}-next-${g}`, async () => JSON.parse(await py(["next", "--n", String(batch)])));
    const results = await ctx.parallel(
      tasks.map((t, i) => async () => {
        const model = models[(g * batch + i) % models.length];
        const prompt = fill({
          WORK: work, PATH: t.path, CID: t.cid, ISLAND: t.island, PARENT_CID: t.parent.cid,
          PARENT: JSON.stringify(t.parent), INSPIRATIONS: JSON.stringify(t.inspirations), RECENT: JSON.stringify(t.recent_failures),
        });
        const r = await ctx.agent(prompt, { label: `mut:${t.cid}:${model}`, schema, model, reasoningEffort: "low" });
        await ctx.step(`${tag}-submit-${t.cid}`, async () => (await py(["submit", t.cid])).trim());
        return { cid: t.cid, island: t.island, model, idea: r ? r.idea : null, ok: !!r };
      })
    );
    total += tasks.length;
    ctx.log(`gen ${g}: ${JSON.stringify(results.map((r) => r && [r.cid, r.island, r.model, r.ok]))}`);
    await ctx.step(`${tag}-wait-${g}`, async () => JSON.parse(await py(["wait", "--max-pending", String(maxPending)])), { volatile: true });
  }
  const status = await ctx.step(`${tag}-status-final`, async () => await py(["status"]), { volatile: true });
  return { mutations: total, status };
}
