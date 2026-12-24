# mo-128865: amenable groups with cyclic centralizers. Learnings

Status: **paused after triage (no-go)**. Last literature check: 2026-12-24.

## Phase 0 (2026-12-22)
- Freshness: `proofs/mo-128865.lean` returned 404 (open) and the control returned 200. The detail API shows `solution: null`.
  The coordinator's screen found 0 open PRs.
- Wiki: there are no failure reports. Reduction R1 is merged, with `localTests_iff : (H1 ∧ H2) ↔ main`. Both steps are open.
  - H1: a 3-generated periodic amenable group with cyclic centralizers is finite.
  - H2: in a 2-generated amenable group `⟨a, b⟩` with cyclic centralizers and `a` of infinite order, `a` commutes with `b a b⁻¹`.
- Faithfulness: OK. `Folner` is the standard left Følner condition. "Cyclic" includes the finite case, which matches the
  MO question. The target is the "must they be solvable?" sub-question.
- MO thread: there are no answers. In the comments, Misha Kapovich says the elementary amenable case is probably solvable.
  For the general case he "would bet on a counterexample", for example an amenable Tarski-monster-like group. He also
  says a full characterization is "well beyond the reach of the present technology".

## Barrier (why no-go)
- A Tarski monster of prime exponent p is infinite, simple and 2-generated. Each nontrivial centralizer is a proper
  subgroup, so it is cyclic of order p. Therefore:
  - an **amenable** Tarski monster would refute `main` and H1;
  - `main` (or H1) implies that **no Tarski monster of prime exponent is amenable**.
- Whether an amenable Tarski monster exists is a known **open** problem. Ol'shanskii's constructions are non-amenable,
  and recent work (2025–2026: non-sofic Tarski monsters, and first-order theory of torsion-free monsters) does not
  settle it.
- So both directions, proof and counterexample, need a breakthrough on a classical open problem. A finite search
  cannot help:
  - Every finite or locally finite group with cyclic centralizers is a (locally) Z-group, hence metabelian.
  - A non-solvable example would contain a finitely generated non-metabelian subgroup, because solvable groups with
    cyclic centralizers have derived length ≤ 2.
- Known amenable simple groups, namely Juschenko–Monod topological full groups and Nekrashevych's periodic groups,
  have large non-cyclic centralizers (disjoint supports), so they are not counterexamples.

## Reusable facts
- In a solvable group with cyclic centralizers: G' is cyclic, G is metabelian, and there is a cyclic normal subgroup of
  finite index (R1 `cyclic_normal_finiteIndex_of_solvable`).
- Locally finite case: `main` holds there. Every finite subgroup is a Z-group, and Z-groups are metabelian. This could
  be a future reduction leaf, but it is not a board step.

## Next
- Paid runs are paused. A daily automation re-checks upstream and the literature for "amenable Tarski monster".
  Resume only if that problem moves.

## GitHub Lean repo check (2026-12-24)
- Ran `lean_repo_check.ps1` with code terms: "cyclic centralizer", "IsCyclic (Subgroup.centralizer", "Tarski monster",
  Folner+centralizer+IsCyclic, and amenable+IsSolvable+centralizer. Repo terms: Tarski monster, amenable group, cyclic
  centralizer. 0 errors. Also checked the PerAlexandersson/lean-math-repos index.
- No prior proof found. The MO link appears only in our own repo.
- Leads I read:
  - leanprover/lean-eval OlshanskiiTarskiMonster.lean: a `sorry` statement of existence for p > 10^75 (non-amenable monsters).
  - google-deepmind/formal-papers-2026 MinAPExamples.lean: Tarski monsters are MinAP; unrelated to amenability.
  - SauersML/group-approximation: audit files only.
- Watch list: leanprover/lean-eval, matthias567/lean-amenable-release.
- 2026-12-24 daily: Lean repo check found 0 errors and no prior proof. New hits (agalatan Burnside, FrontierX-Lab WP geometry) are unrelated, and the lean-eval commits are unrelated problems.
