# DSP SUB-sketch brief: hard leaves of PGroupSketch (mo-27861)

Repo root: `C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861`.

## Context
`lean\pg\PGroupSketch.lean` (namespace `MO27861Skel.PG`) proves `pgroup_cycle_false` (no finite p-group lies on a
periodic automorphism-tower cycle) from 13 sorried **leaves** (section `Leaves`, ~lines 626-758). That theorem closes the
last 2 sorries of `lean\Skeleton.lean` = OMA.disproof for mo-27861. The informal proof (audited CLEAN by 6 auditors) is
`aletheia\g24\Lp5b_gen.md` (§0-§7; section starts §1 l.73, §2 l.178, §3 l.254, §4 l.312, §5 l.384, §6 l.447, §7 l.526)
patched by `aletheia\g24\Lp5b_rev1.md` (supersedes the §2 "h0=1" sentence), with rank monotonicity in
`aletheia\g23\L2p4_gen.md` and audit notes `aletheia\g24\audit\A1..A6.md`.

## Your task: sub-sketch ONE cluster of leaves (the CLUSTER section below)
Write ONE Lean file proving **each target leaf of your cluster with EXACTLY its PGroupSketch signature** (same name, same
binder/hypothesis types; copy them verbatim from section Leaves) from a set of **finer named sorried sub-leaf lemmas**,
with everything else sorry-free. File layout is that of `lean\pg\PG_LAYOUT.md` (import Mathlib; Skeleton DEFS block
verbatim; `namespace PG`; PGDEFS verbatim; your sub-leaves + assembly + targets; `end PG`; `end MO27861Skel`).
You may copy proved code from PGroupSketch (Proved_* sections, local facts) but NOT other sorried leaves (use only
the targets of your own cluster; if you need another leaf, re-state the needed fact as a sub-leaf of your own).

Gate (must pass for EACH target leaf T of your cluster):
`py -X utf8 tools\lcheck.py <yourfile> --sketch T lean\stubs\PG.T.lean` -> `SKETCH PASS sorries=N`.
(Warm Lean daemon answers in ~1-5 min. Do not run lake build on the project; never start/kill daemons or other processes.)
No axiom / native_decide / admit / implemented_by / unsafe; `sorry` only as the entire body of sub-leaves.

## Quality (decides which sub-sketch we keep)
1. **Sub-leaves must be TRUE, local, and SMALL**: each about one finite group (and at most its Aut / a subgroup / a
   quotient / a module), ideally a classical named fact (Burnside basis theorem, Frattini argument, Gaschütz, a cocycle
   count, dim of fixed space of a unipotent operator, H^1 bound, ...) or a single numbered step of Lp5b/L2p4.
   They will each be attacked by a Lean prover AND by a GAP counterexample screen on p-groups of order <= 2^7 / 3^6, so
   prefer statements whose hypotheses are instantiated by small groups (avoid sub-leaves that are vacuous on small data
   when an equivalent non-vacuous form exists). A false sub-leaf is the worst outcome — keep exactly the hypotheses
   the informal argument uses.
2. Prefer **5-12 sub-leaves per target**, each strictly easier than the target, and as much as possible of the
   combinatorial/order-counting glue PROVED in your assembly. If Mathlib already has a fact (e.g. `IsPGroup`,
   `frattini`, `Subgroup.centralizer`, `MulAut.conj`, `Sylow`, `IsPGroup.center_nontrivial`,
   `ZMod`-modules, `groupCohomology`), use it and do not make it a sub-leaf.
3. Header comment: list sub-leaves with a one-line informal statement, source (Lp5b § / L2p4 § / classical reference)
   and difficulty (easy / medium / hard). Docstring on each sub-leaf.
4. Restructuring is allowed if it keeps target signatures: e.g. for cluster A, a single stronger sub-leaf "a(P) is
   realised by an elementary abelian subgroup of Aut P acting trivially on P/Φ(P)" plus a proved decomposition argument.

Budget ~85 min. A compiling sketch with correct local sub-leaves beats a non-compiling one; if only one target of your
cluster gets a passing sub-sketch, deliver that.