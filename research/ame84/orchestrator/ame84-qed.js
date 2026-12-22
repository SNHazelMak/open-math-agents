// Register as ame84-qed. Phases: Decompose, Prove (provers and verifiers run as a pipeline), Assemble.
// QED-style proof harness (An, Ye, Pan, Zhang, arXiv 2604.24021), rebuilt on ctx.agent: a decomposition agent splits the
// target into lemmas; provers from different model families attempt each open lemma in parallel; each proof is checked by a
// verifier from a DIFFERENT family; unproved lemmas get another round with the reviews; accepted lemmas are assembled and the
// assembly gets a final cross-family verification. A prover may instead refute a lemma with a saved counterexample.
// Args: {work, python, slug, target, context?, provers? (default ["claude-opus-5.5","gpt-6.3-astra"]), rounds? (2), max_lemmas? (4)}.
async (ctx) => {
  const { work, python, slug, target } = ctx.args;
  if (![work, python, slug, target].every(s => typeof s === "string" && s.length)) throw Error("args: work, python, slug, target");
  if (!/^[a-z0-9-]{1,48}$/.test(slug)) throw Error("slug: lowercase letters, digits, dashes");
  const provers = Array.isArray(ctx.args.provers) && ctx.args.provers.length ? ctx.args.provers : ["claude-opus-5.5", "gpt-6.3-astra"];
  const rounds = Number.isInteger(ctx.args.rounds) ? ctx.args.rounds : 2;
  const maxLemmas = Number.isInteger(ctx.args.max_lemmas) ? ctx.args.max_lemmas : 4;
  const verifierFor = m => (m.startsWith("claude") ? "gpt-6.2-sol" : "claude-opus-5.5");
  const path = await import("node:path");
  const fs = await import("node:fs/promises");
  const dir = path.join(work, "notes", "qed", `${slug}-${ctx.runId.slice(0, 8)}`);
  await fs.mkdir(dir, {recursive: true});
  const common = `Work in ${work}. Python: ${python}. All outputs go under ${dir}. Context to read first: ${ctx.args.context || "LEARNINGS.md, notes/prior_work_board.md, notes/dead_ends.md"}. Standards: rigorous mathematics, every step justified, label each claim proved / computer-assisted exact / numerical; any computation is a saved script under ${dir} with its output saved next to it; cite literature precisely. Honest failure is acceptable. No public posting, board leases, nested agents or background processes.\nTARGET:\n${target}`;
  const verdictSchema = {type: "object", required: ["verdict", "summary"], properties: {
    verdict: {type: "string", enum: ["accept", "gap", "wrong", "refuted"]}, summary: {type: "string"}}};

  ctx.phase("Decompose");
  const plan = await ctx.agent(`${common}\nYou are the DECOMPOSITION agent of a QED-style proof pipeline. Survey what is already proved (prior drafts and reviews in the context, notes/dead_ends.md, the board notes). Then split the target into at most ${maxLemmas} lemmas whose conjunction proves the target, ordered so later lemmas may assume earlier ones. Prefer lemmas that are each checkable in isolation, and state each precisely. Prefer the weakest statement that suffices for the main goal. Write ${dir}/plan.md (survey, lemmas, how they combine, the riskiest lemma) and return the lemmas.`,
    {label: "decompose", model: "gpt-6.2-sol", reasoningEffort: "high", schema: {type: "object", required: ["lemmas"], properties: {
      lemmas: {type: "array", items: {type: "object", required: ["id", "statement"], properties: {
        id: {type: "string"}, statement: {type: "string"}, depends: {type: "array", items: {type: "string"}}, hint: {type: "string"}}}}}}});
  if (!plan || !Array.isArray(plan.lemmas) || !plan.lemmas.length) throw Error("decomposition failed");
  const lemmas = plan.lemmas.slice(0, maxLemmas).map((l, i) => ({...l, id: String(l.id || `L${i + 1}`).replace(/[^A-Za-z0-9_-]/g, "") || `L${i + 1}`}));
  ctx.log(`lemmas: ${lemmas.map(l => l.id).join(", ")}`);
  const status = Object.fromEntries(lemmas.map(l => [l.id, {state: "open", accepted: null, reviews: []}]));

  for (let r = 1; r <= rounds; r++) {
    const open = lemmas.filter(l => status[l.id].state === "open");
    if (!open.length) break;
    ctx.phase("Prove");  // provers and their cross-family verifiers run as one pipeline
    const items = open.flatMap(l => provers.map(m => ({l, m})));
    const results = await ctx.pipeline(items,
      async (_, {l, m}) => {
        const ld = path.join(dir, l.id); await fs.mkdir(ld, {recursive: true});
        const prev = status[l.id].reviews.length ? ` Earlier attempts and their reviews are in ${ld} (files *_r${r - 1}.md); fix every valid point or take a different route.` : "";
        const deps = (l.depends || []).length ? ` You may assume lemmas ${l.depends.join(", ")} (see ${dir}/plan.md).` : "";
        const tag = m.replace(/[^a-z0-9]/gi, "");
        await ctx.agent(`${common}\nYou are a PROVER (round ${r}). Prove lemma ${l.id}: ${l.statement}${l.hint ? `\nHint from the plan: ${l.hint}` : ""}${deps}${prev}\nWrite ${ld}/proof_${tag}_r${r}.md. If the lemma is false, give a verified counterexample instead (save any state as ${ld}/counterexample_${tag}_r${r}.npy, normalised, shape (4,)*8 if it is a state) and say so at the top of the file.`,
          {label: `prove-${l.id}-${tag}-r${r}`, model: m, reasoningEffort: "high"});
        return {l, m, tag, file: path.join(ld, `proof_${tag}_r${r}.md`)};
      },
      async (p) => {
        const v = await ctx.agent(`${common}\nYou are an independent VERIFIER (a different model family from the prover). Check ${p.file}, a proof or refutation of lemma ${p.l.id}: ${p.l.statement}\nRe-run every script it cites, try to falsify each step, and check that it proves exactly this lemma (no hidden extra hypotheses). Write ${path.dirname(p.file)}/review_${p.tag}_r${r}.md. Verdict: accept (correct as stated), gap (incomplete but sound so far), wrong (an error), refuted (a valid counterexample shows the lemma is false).`,
          {label: `verify-${p.l.id}-${p.tag}-r${r}`, model: verifierFor(p.m), reasoningEffort: "high", schema: verdictSchema});
        return {...p, verdict: v ? v.verdict : "no_review", summary: v ? v.summary : ""};
      });
    for (const res of results.filter(x => x)) {
      const s = status[res.l.id];
      s.reviews.push({round: r, prover: res.m, verdict: res.verdict, summary: res.summary, file: res.file});
      if (res.verdict === "accept" && s.state === "open") { s.state = "proved"; s.accepted = res.file; }
      if (res.verdict === "refuted") s.state = "refuted";
    }
    ctx.log(`round ${r}: ${JSON.stringify(Object.fromEntries(lemmas.map(l => [l.id, status[l.id].state])))}`);
    if (lemmas.some(l => status[l.id].state === "refuted")) break;
  }

  let final = null;
  if (lemmas.every(l => status[l.id].state === "proved")) {
    ctx.phase("Assemble");
    await ctx.agent(`${common}\nAssemble the accepted lemma proofs (${lemmas.map(l => `${l.id}: ${status[l.id].accepted}`).join("; ")}) and ${dir}/plan.md into one self-contained proof of the target in ${dir}/proof.md, with exact scope and a list of computations it relies on.`,
      {label: "assemble", model: "gpt-6.3-astra", reasoningEffort: "high"});
    final = await ctx.agent(`${common}\nYou are the FINAL VERIFIER. Check ${dir}/proof.md as a whole: the lemmas fit together, scope is exactly the target, cited computations re-run. Write ${dir}/final_review.md.`,
      {label: "final-verify", model: "gpt-6.2-sol", reasoningEffort: "high", schema: verdictSchema});
  }
  await fs.writeFile(path.join(dir, "status.json"), JSON.stringify({lemmas, status, final}, null, 1));
  return {dir, lemmas: lemmas.map(l => ({id: l.id, state: status[l.id].state})), final};
}
