// Source of the `sre-teams` dynamic workflow: DeepMind "Quantum Algorithm Agents"-style independent research
// teams + shared verified notebook + periodic conference.  One call = one round (teams work in parallel, then a
// conference agent verifies their claims, updates notes\notebook.md and assigns next directions).
// args: { work, round: integer, teams?: [{ name, model, brief }], conference_model? }
async (ctx) => {
  const { work, round } = ctx.args || {};
  if (typeof work !== "string" || !Number.isInteger(round)) throw new Error("args must be { work, round }");
  const teams = ctx.args.teams || [];
  const confModel = ctx.args.conference_model || "gpt-6.2-sol";
  const problem =
    "PROBLEM: for normalized psi on (Z/5)^2 (25 amplitudes), P(psi) = (1/25) sum_{u,v in F_5^2} |sum_x conj(psi(x+u)) " +
    "omega^{v.x} psi(x)|^4, omega = e^{2 pi i/5}. Conjecture: P >= 49/625 for all psi (attained by Alltop/MUB fiducials). " +
    "Rigorously known: P >= 1/13 (= 2/(D+1), D = 25), equality iff a WH(Z5^2)-covariant SIC fiducial exists. " +
    "GOAL OF THE PROJECT: a rigorous, checkable improvement of the lower bound L above 1/13 (ideally to 49/625, i.e. a proof), " +
    "or a rigorous reduction of the problem to a finite/smaller verified computation. Metric = best rigorously VERIFIED L.";
  const ctxFiles = `LEARNINGS.md, notes\\literature.md, notes\\dead_ends.md, notes\\notebook.md, engine\\core.py (evaluator), ` +
    `analysis\\stab_moments.py (stabilizer states), analysis\\sym_level4.py, notes\\teams\\conference_${round - 1}.md (if present)`;
  const rules = `Work dir: ${work} (run Python with \`py\`; numpy/scipy/sympy/mpmath are installed; cvxpy may be pip-installed ` +
    `with \`py -m pip install --user cvxpy\` if you need an SDP solver). 16 CPUs are shared: use at most 4 threads and keep any ` +
    `single computation under 20 minutes. Read first: ${ctxFiles}. Do NOT repeat items in notes\\dead_ends.md. ` +
    `Every claim must be either a complete proof written out step by step, or a computation saved as analysis\\team_<name>_r${round}_*.py ` +
    `with its output saved next to it (*.out). Numerical (floating point) SDP values are NOT rigorous bounds: a rigorous bound needs an ` +
    `exactly/interval-verified certificate (e.g. rationalised dual with a verified PSD margin). Honest negative results are valuable: ` +
    `record what failed and why so the team does not repeat it.`;
  const reportSchema = {
    type: "object",
    required: ["team", "claimed_L", "rigorous", "summary", "report_path"],
    properties: {
      team: { type: "string" }, claimed_L: { type: "string" }, rigorous: { type: "boolean" },
      summary: { type: "string" }, report_path: { type: "string" },
    },
  };
  ctx.phase("Teams");
  const reports = await ctx.parallel(
    teams.map((t) => async () =>
      ctx.agent(
        `You are research TEAM "${t.name}" in a multi-team project (round ${round}). Teams work independently; verified ideas go ` +
          `into a shared notebook at conferences.\n${problem}\nYOUR TEAM'S DIRECTION: ${t.brief}\n${rules}\n` +
          `Write your round report to notes\\teams\\${t.name}\\round${round}.md: what you tried, exact results, which claims are ` +
          `rigorous (with proof or certificate) vs numerical, the best lower bound L you can RIGOROUSLY claim (1/13 if none), and ` +
          `the most promising next step. Return the JSON summary (claimed_L as an exact fraction or decimal string).`,
        { label: `team:${t.name}:r${round}`, model: t.model, reasoningEffort: t.effort || "medium", schema: reportSchema }
      )
    )
  );
  ctx.log(`round ${round} team reports: ${JSON.stringify(reports)}`);
  ctx.phase("Conference");
  const confSchema = {
    type: "object",
    required: ["verified_L", "accepted", "rejected", "next_directions"],
    properties: {
      verified_L: { type: "string" }, accepted: { type: "array", items: { type: "string" } },
      rejected: { type: "array", items: { type: "string" } },
      next_directions: { type: "array", items: { type: "object", required: ["name", "brief"],
        properties: { name: { type: "string" }, brief: { type: "string" } } } },
    },
  };
  const conf = await ctx.agent(
    `You chair the CONFERENCE after round ${round} of a multi-team research project.\n${problem}\n${rules}\n` +
      `Team reports: ${JSON.stringify(reports)} (files under notes\\teams\\*\\round${round}.md). Be adversarial: re-run every cited ` +
      `script, check every proof step, and reject anything not rigorous (floating-point SDP values, unproved lemmas, overclaims). ` +
      `Then: (1) append ONLY verified results to notes\\notebook.md (update the "Current rigorously proven lower bound" line only if ` +
      `a strictly better bound is fully verified); (2) append genuine negative results to notes\\dead_ends.md; (3) write ` +
      `notes\\teams\\conference_${round}.md with your verdict per team and 3 concrete next directions (one per team, may keep or ` +
      `change a team's direction; prefer directions most likely to give a verified L > 1/13). Return the JSON.`,
    { label: `conference:r${round}`, model: confModel, reasoningEffort: "high", schema: confSchema }
  );
  return { round, reports, conference: conf };
}
