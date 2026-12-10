// Source of the `ame84-round` dynamic workflow (registered via dynamic_workflows_manage "author").
// meta: { name: "ame84-round", phases: Search, Analyze, Certify, Meta-review,
//         argsSchema: { round: integer, work: string, directions: string[], models?: string[] } }
// Invoke with limits { maxAiCredits: 3000 } per round. args.models: one model per searcher
// (default claude-opus-5.5, gpt-6.2-sol, gemini-4-neon). Role prompts are snapshotted in a journaled step
// at round start so that edits made mid-round cannot change journal keys on resume.
async (ctx) => {
  const fs = await import("node:fs");
  const path = await import("node:path");
  const { round, work, directions } = ctx.args || {};
  if (!Number.isInteger(round) || typeof work !== "string" || !Array.isArray(directions) || directions.length === 0) {
    throw new Error("args must be { round: integer, work: string, directions: non-empty string[] }");
  }
  const defaultModels = ["claude-opus-5.5", "gpt-6.2-sol", "gemini-4-neon"];
  const models = Array.isArray(ctx.args.models) && ctx.args.models.length > 0 ? ctx.args.models : defaultModels;
  const roles = await ctx.step(`roles-r${round}`, () => {
    const out = {};
    for (const name of ["searcher", "structure", "skeptic", "certifier", "meta"]) {
      out[name] = fs.readFileSync(path.join(work, "agents", `${name}.md`), "utf8");
    }
    return out;
  });
  const role = (name, vars) => {
    let t = roles[name];
    for (const [k, v] of Object.entries(vars)) t = t.split(`{{${k}}}`).join(String(v));
    return t;
  };
  const base = { WORK: work, ROUND: round };

  ctx.phase("Search");
  const searchSchema = {
    type: "object",
    required: ["strategy", "validation_passed", "best_84_max_err", "summary", "suggestion"],
    properties: {
      strategy: { type: "string" },
      validation_passed: { type: "boolean" },
      calibration_solved: { type: ["boolean", "null"] },
      best_84_max_err: { type: ["number", "null"] },
      summary: { type: "string" },
      suggestion: { type: "string" },
    },
  };
  const search = await ctx.parallel(
    directions.map((dir, i) => () => {
      const label = `r${round}s${i + 1}`;
      const model = models[i % models.length];
      return ctx.agent(role("searcher", { ...base, LABEL: label, DIRECTION: dir, MODEL: model }), {
        label: `searcher:${label}:${model}`,
        schema: searchSchema,
        model,
      });
    })
  );
  const results = search.map((r, i) => ({
    ...(r ?? { strategy: `r${round}s${i + 1}`, failed: true, direction: directions[i] }),
    model: models[i % models.length],
  }));
  ctx.log(`search done: ${JSON.stringify(results.map((r) => [r.strategy, r.model, r.validation_passed, r.best_84_max_err]))}`);
  const resultsJson = JSON.stringify(results);

  ctx.phase("Analyze");
  const [structure, skeptic] = await ctx.parallel([
    () => ctx.agent(role("structure", { ...base, RESULTS: resultsJson }), { label: `structure:r${round}`, reasoningEffort: "medium" }),
    () => ctx.agent(role("skeptic", { ...base, RESULTS: resultsJson }), { label: `skeptic:r${round}`, reasoningEffort: "medium" }),
  ]);

  let certifier = "no (8,4) hit this round; certifier not run";
  const hits = results.filter((r) => typeof r.best_84_max_err === "number" && r.best_84_max_err < 1e-9);
  if (hits.length > 0) {
    ctx.phase("Certify");
    ctx.log(`HIT reported by ${hits.map((h) => h.strategy).join(", ")}`);
    certifier =
      (await ctx.agent(role("certifier", { ...base, HITS: JSON.stringify(hits) }), { label: `certifier:r${round}` })) ??
      "certifier failed to return";
  }

  ctx.phase("Meta-review");
  const metaSchema = {
    type: "object",
    required: ["progress", "problems", "changes_made", "next_directions"],
    properties: {
      progress: { type: "string" },
      problems: { type: "array", items: { type: "string" } },
      changes_made: { type: "array", items: { type: "string" } },
      next_directions: { type: "array", items: { type: "string" } },
    },
  };
  const meta = await ctx.agent(
    role("meta", {
      ...base,
      RESULTS: resultsJson,
      STRUCTURE: structure ?? "structure agent failed",
      SKEPTIC: skeptic ?? "skeptic agent failed",
      CERTIFIER: certifier,
    }),
    { label: `meta:r${round}`, schema: metaSchema, reasoningEffort: "medium" }
  );
  return { round, models, search: results, structure, skeptic, certifier, meta, hit: hits.length > 0 };
}
