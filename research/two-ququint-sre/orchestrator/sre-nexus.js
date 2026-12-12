// Source of the `sre-nexus` dynamic workflow (architecture D: AlphaProof-Nexus-style formal prover loop).
// The Lean compiler is the ground-truth verifier; an independent checker audits axioms and statement faithfulness.
// Register with dynamic_workflows_manage "author":
// meta = {
//   name: "sre-nexus",
//   description: "AlphaProof-Nexus-style Lean prover -> compiler/axiom/faithfulness checker -> repair loop for the two-ququint stabilizer purity problem. Writes Lean files to <work>/lean/ and notes to <work>/notes/nexus/<slug>/. args: { work, slug, goal, context?, iterations? (default 2) }.",
//   phases: [{ title: "Prove" }, { title: "Check" }, { title: "Repair" }],
//   argsSchema: { type: "object", required: ["work", "slug", "goal"], properties: { work: { type: "string" },
//     slug: { type: "string" }, goal: { type: "string" }, context: { type: "string" }, iterations: { type: "integer" } } }
// }
// Per-run cap: <= 2,500 credits (proof-cycle ceiling).
async (ctx) => {
  const { work, slug, goal } = ctx.args || {};
  if (typeof work !== "string" || typeof slug !== "string" || typeof goal !== "string") {
    throw new Error("args must be { work, slug, goal }");
  }
  const iterations = Number.isInteger(ctx.args.iterations) ? ctx.args.iterations : 2;
  const context = ctx.args.context || "LEARNINGS.md, notes\\notebook.md, notes\\dead_ends.md";
  const lake = "C:\\Users\\hazelmak\\.oma-shared\\formal-conjectures";
  const file = `${work}\\lean\\${slug}.lean`;
  const dir = `${work}\\notes\\nexus\\${slug}`;
  const common =
    `Work dir: ${work}. Read for context: ${context}. Problem spec: content\\physics\\problems\\two-ququint-maximal-stabilizer-entropy.json ` +
    `(repo root is two levels above the work dir).\nGOAL:\n${goal}\n\nLean setup: a built Mathlib (Lean v4.33.1) lives in ${lake}. ` +
    `It is SHARED and READ-ONLY: never edit, build, update or clean anything there. Compile a file with ` +
    `\`cd ${lake}; lake env lean <absolute path>\` (PowerShell). Importing all of Mathlib can take over 10 minutes on this ` +
    `machine, so import only the specific Mathlib modules you need. The Lean file is ${file}; notes go to ${dir} (create it). ` +
    `Standards: no \`sorry\`, no new \`axiom\`, no \`native_decide\`; \`#print axioms\` on every main theorem may show only ` +
    `propext, Classical.choice, Quot.sound. The formal definitions must faithfully match the spec's statement (normalized ` +
    `psi : ZMod 5 x ZMod 5 -> C, omega = exp(2 pi i/5), Weyl action, P as the normalized sum of fourth powers). Honest ` +
    `partial progress is acceptable: prove sub-lemmas fully rather than leave sorries in the main chain; report exactly ` +
    `what compiles. Never claim P >= 49/625 unless the main theorem with that exact statement compiles sorry-free.`;
  const checkSchema = {
    type: "object",
    required: ["compiles", "axioms_ok", "faithful", "lean_L", "summary", "issues"],
    properties: {
      compiles: { type: "boolean" },
      axioms_ok: { type: "boolean" },
      faithful: { type: "boolean", description: "Formal definitions of psi, normalization, Weyl operators and P match the spec exactly." },
      lean_L: { type: "string", description: "Best global lower bound on P for all normalized states proven by a compiled, sorry-free, standard-axiom, faithful theorem, as an exact rational, or \"none\"." },
      summary: { type: "string" },
      issues: { type: "array", items: { type: "string" } },
    },
  };
  ctx.phase("Prove");
  let prover = await ctx.agent(
    `You are the PROVER in an AlphaProof-Nexus-style formal loop. Iterate with the real Lean compiler until your file ` +
      `compiles.\n${common}\nWrite ${file}, and a short ${dir}\\attempt_1.md (what is proved, what is not, compile time, ` +
      `#print axioms output). Return a 5-line summary.`,
    { label: `prove:${slug}:1`, model: "claude-opus-5.5", reasoningEffort: "high" }
  );
  let check = null;
  for (let k = 1; k <= iterations; k++) {
    ctx.phase("Check");
    check = await ctx.agent(
      `You are the CHECKER in an AlphaProof-Nexus-style formal loop. Be adversarial. Independently recompile ${file} ` +
        `yourself (do not trust reported output), confirm there is no sorry/admit/axiom/native_decide, add #print axioms in a ` +
        `scratch copy if absent, and audit line by line that the formal definitions faithfully encode the spec (normalization, ` +
        `index arithmetic mod 5, omega, conjugation, the 1/25 factor, fourth powers) and that the main theorem states exactly ` +
        `what is claimed. Do not edit ${file}.\n${common}\nWrite your audit to ${dir}\\check_${k}.md and report lean_L.`,
      { label: `check:${slug}:${k}`, model: "gpt-6.2-sol", reasoningEffort: "high", schema: checkSchema }
    );
    ctx.log(`iteration ${k}: ${check ? `compiles=${check.compiles} axioms=${check.axioms_ok} faithful=${check.faithful} L=${check.lean_L}` : "checker failed"}`);
    if (!check || (check.compiles && check.axioms_ok && check.faithful && (check.issues || []).length === 0) || k === iterations) break;
    ctx.phase("Repair");
    prover = await ctx.agent(
      `You are the PROVER repairing your Lean development.\n${common}\nAudit: ${dir}\\check_${k}.md. Fix every valid ` +
        `issue in ${file} (recompile until it passes), and write ${dir}\\attempt_${k + 1}.md. Return a 5-line summary.`,
      { label: `repair:${slug}:${k}`, model: "claude-opus-5.5", reasoningEffort: "medium" }
    );
  }
  return { slug, final_check: check, last_prover_summary: prover };
}
