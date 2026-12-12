// Source of the `sre-aletheia` dynamic workflow (architecture C: generator -> adversarial verifier -> reviser).
// Adapted from ame84-aletheia.js (read-only sibling worktree). Register with dynamic_workflows_manage "author":
// meta = {
//   name: "sre-aletheia",
//   description: "Aletheia-style generator -> verifier -> reviser loop for a claim about the two-ququint stabilizer purity bound P >= 49/625. Writes drafts/reviews to <work>/notes/aletheia/<slug>/. args: { work, slug, problem, context?, iterations? (default 2) }.",
//   phases: [{ title: "Generate" }, { title: "Verify" }, { title: "Revise" }],
//   argsSchema: { type: "object", required: ["work", "slug", "problem"], properties: { work: { type: "string" },
//     slug: { type: "string" }, problem: { type: "string" }, context: { type: "string" }, iterations: { type: "integer" } } }
// }
// Per-run cap: <= 2,500 credits (proof-cycle ceiling).
async (ctx) => {
  const { work, slug, problem } = ctx.args || {};
  if (typeof work !== "string" || typeof slug !== "string" || typeof problem !== "string") {
    throw new Error("args must be { work, slug, problem }");
  }
  const iterations = Number.isInteger(ctx.args.iterations) ? ctx.args.iterations : 2;
  const context = ctx.args.context ||
    "LEARNINGS.md, notes\\notebook.md, notes\\dead_ends.md, notes\\teams\\conference_8.md (and later conference_*.md)";
  const dir = `${work}\\notes\\aletheia\\${slug}`;
  const common = `Work dir: ${work} (run Python with \`py\`; numpy/scipy/sympy/mpmath available). Output dir: ${dir} ` +
    `(create it). Read for context: ${context}.\nPROBLEM:\n${problem}\n\nStandards: rigorous mathematics with every step ` +
    `justified; cite literature precisely; any computational step must be a saved script under ` +
    `analysis\\aletheia_${slug}_*.py with its output saved next to it, using exact (rational/algebraic) or interval ` +
    `arithmetic for anything claimed. Keep each script single-threaded and under 30 minutes of CPU. Honest failure is ` +
    `acceptable: if you cannot prove it, say exactly what is proved, what is missing, and what would close the gap. Never ` +
    `claim the global bound P >= 49/625 (or any global L > 1/13) without a complete proof; subclass results must be labelled.`;
  const verdictSchema = {
    type: "object",
    required: ["verdict", "summary", "issues", "proven_L"],
    properties: {
      verdict: { type: "string", enum: ["accept", "minor", "major", "wrong", "no_proof"] },
      summary: { type: "string" },
      issues: { type: "array", items: { type: "string" } },
      proven_L: { type: "string", description: "Best GLOBAL lower bound on P for all normalized states that this draft rigorously proves, as an exact rational (\"1/13\" if no global improvement)." },
    },
  };
  ctx.phase("Generate");
  let draft = await ctx.agent(
    `You are the GENERATOR in an Aletheia-style proof loop.\n${common}\nWrite your proof (or partial result + gap analysis) ` +
      `to ${dir}\\draft_1.md (Markdown with LaTeX). Return a 5-line summary of what you claim.`,
    { label: `gen:${slug}:1`, model: "claude-opus-5.5", reasoningEffort: "high" }
  );
  let review = null;
  for (let k = 1; k <= iterations; k++) {
    ctx.phase("Verify");
    review = await ctx.agent(
      `You are the VERIFIER in an Aletheia-style proof loop. Be adversarial: find errors, gaps, unjustified steps, ` +
        `misapplied theorems, wrong citations, overclaims, floating-point steps presented as exact. Re-run every cited ` +
        `script and check its output.\n${common}\nDraft to check: ${dir}\\draft_${k}.md. Write your review to ` +
        `${dir}\\review_${k}.md (numbered issues, each with severity and the exact step). Verdict: accept (correct as ` +
        `stated), minor, major, wrong (a claim is false), no_proof (draft does not claim a proof). Also report proven_L.`,
      { label: `ver:${slug}:${k}`, model: "gpt-6.2-sol", reasoningEffort: "high", schema: verdictSchema }
    );
    ctx.log(`iteration ${k}: ${review ? review.verdict + " L=" + review.proven_L : "verifier failed"}`);
    if (!review || review.verdict === "accept" || review.verdict === "no_proof" || k === iterations) break;
    ctx.phase("Revise");
    draft = await ctx.agent(
      `You are the REVISER in an Aletheia-style proof loop.\n${common}\nPrevious draft: ${dir}\\draft_${k}.md; review: ` +
        `${dir}\\review_${k}.md. Fix every valid issue (or retract the claim if it is false) and write ${dir}\\draft_${k + 1}.md. ` +
        `Return a 5-line summary of what changed and what is now claimed.`,
      { label: `rev:${slug}:${k}`, model: "claude-opus-5.5", reasoningEffort: "medium" }
    );
  }
  return { slug, final_review: review, last_draft_summary: draft };
}
