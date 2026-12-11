// Source of the `ame84-aletheia` dynamic workflow (generator -> adversarial verifier -> reviser proof loop).
// Register with dynamic_workflows_manage "author":
// meta = {
//   name: "ame84-aletheia",
//   description: "Aletheia-style generator -> verifier -> reviser loop for a mathematical claim about AME(8,4). Writes drafts and reviews to <work>/notes/aletheia/<slug>/. The generator may report failure instead of a proof; the verifier (different model) must re-run any cited scripts and grade each step. args: { work, slug, problem (statement + what counts as success), context? (files/notes to read), iterations? (default 2) }.",
//   phases: [{ title: "Generate" }, { title: "Verify" }, { title: "Revise" }],
//   argsSchema: { type: "object", required: ["work", "slug", "problem"], properties: { work: { type: "string" },
//     slug: { type: "string" }, problem: { type: "string" }, context: { type: "string" }, iterations: { type: "integer" } } }
// }
// Cost observed: 876 and 1,332 credits per run (generator alone can take ~1 h and ~900 credits); use cap >= 1,800.
async (ctx) => {
  const { work, slug, problem } = ctx.args || {};
  if (typeof work !== "string" || typeof slug !== "string" || typeof problem !== "string") {
    throw new Error("args must be { work, slug, problem }");
  }
  const iterations = Number.isInteger(ctx.args.iterations) ? ctx.args.iterations : 2;
  const context = ctx.args.context || "README.md, notes\\literature.md, notes\\findings.md, notes\\dead_ends.md, REPORT.md";
  const dir = `${work}\\notes\\aletheia\\${slug}`;
  const common = `Work dir: ${work} (run Python with \`py\`). Output dir: ${dir} (create it). Read for context: ${context}.\n` +
    `PROBLEM:\n${problem}\n\nStandards: rigorous mathematics with every step justified; cite literature precisely (add any new ` +
    `citation to notes\\literature.md); any computational step must be a saved script under analysis\\aletheia_${slug}_*.py ` +
    `with its output saved next to it. Honest failure is an acceptable outcome: if you cannot prove it, say exactly what is ` +
    `proved, what is missing, and what would close the gap. Never claim AME(8,4) existence or non-existence without proof.`;
  const verdictSchema = {
    type: "object",
    required: ["verdict", "summary", "issues"],
    properties: {
      verdict: { type: "string", enum: ["accept", "minor", "major", "wrong", "no_proof"] },
      summary: { type: "string" },
      issues: { type: "array", items: { type: "string" } },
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
        `misapplied theorems, wrong citations, overclaims. Re-run every cited script and check its output.\n${common}\n` +
        `Draft to check: ${dir}\\draft_${k}.md. Write your review to ${dir}\\review_${k}.md (numbered issues, each with ` +
        `severity and the exact step). Verdict: accept (correct as stated), minor, major, wrong (a claim is false), ` +
        `no_proof (draft does not claim a proof).`,
      { label: `ver:${slug}:${k}`, model: "gpt-6.2-sol", reasoningEffort: "high", schema: verdictSchema }
    );
    ctx.log(`iteration ${k}: ${review ? review.verdict : "verifier failed"}`);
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
