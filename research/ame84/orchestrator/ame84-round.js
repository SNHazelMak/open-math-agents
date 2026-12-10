// Source of the `ame84-round` dynamic workflow (registered via dynamic_workflows_manage "author").
// meta: { name: "ame84-round", phases: Search, Analyze, Certify, Meta-review,
//         argsSchema: { round: integer, work: string, directions: string[] } }
// Invoke with limits { maxAiCredits: 1500 } per round. Role prompts are read from <work>/agents/*.md at run time.
async (ctx) => {
  const fs = await import("node:fs");
  const path = await import("node:path");
  const { round, work, directions } = ctx.args || {};
  if (!Number.isInteger(round) || typeof work !== "string" || !Array.isArray(directions) || directions.length === 0) {
    throw new Error("args must be { round: integer, work: string, directions: non-empty string[] }");
  }
  const role = (name, vars) => {
    let t = fs.readFileSync(path.join(work, "agents", `${name}.md`), "utf8");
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
      best_84_max_err: { type: ["number", "null"] },
      summary: { type: "string" },
      suggestion: { type: "string" },
    },
  };
  const search = await ctx.parallel(
    directions.map((dir, i) => () => {
      const label = `r${round}s${i + 1}`;
      return ctx.agent(role("searcher", { ...base, LABEL: label, DIRECTION: dir }), {
        label: `searcher:${label}`,
        schema: searchSchema,
      });
    })
  );
  const results = search.map((r, i) => r ?? { strategy: `r${round}s${i + 1}`, failed: true, direction: directions[i] });
  ctx.log(`search done: ${JSON.stringify(results.map((r) => [r.strategy, r.validation_passed, r.best_84_max_err]))}`);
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
  return { round, search: results, structure, skeptic, certifier, meta, hit: hits.length > 0 };
}

