# DSP sketch brief: the p-group leaf of mo-27861

Repo root for paths below: `C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-shiny-goggles\research\mo-27861`.

## Context
`lean\Skeleton.lean` (3500 lines, namespace `MO27861Skel`) is a Lean 4 + Mathlib proof of
`OMA.disproof` for Left-to-Solve problem mo-27861 ("is there a finite G with Aut G ≇ G but Aut^n G ≅ G, n ≥ 2?"),
complete except two sorried leaves `L_two` / `L_odd` (lines ~3449–3456): no finite p-group lies on such a cycle.
Both follow from one theorem

```lean
theorem pgroup_cycle_false (p : ℕ) (G : Type) [Group G] (hp : p.Prime) (hG : OnCycle G) (h : IsPGroup p G) : False
```

An informal proof of it has passed a 6-auditor, 4-model-family adversarial audit:
* main text `aletheia\g24\Lp5b_gen.md` (§0–§7) + patch `aletheia\g24\Lp5b_rev1.md` (the §2 "h₀ = 1" sentence is
  replaced: rank equality on the cycle forces h₀ ≤ 1 — read the patch, it supersedes the original sentence);
* inputs: `aletheia\g23\L2p4_gen.md` (rank monotonicity a(Aut P) ≥ a(P) for nonabelian P, strict with an abelian
  direct factor), `aletheia\g12\P1_gen.md` §1 (Z(Aut P) displacement / Müller's theorem: a p-group of class ≥ 3 …
  has a noninner automorphism trivial on P/Φ(P), Singh–Garg Arch. Math. 119 (2022) 563–567);
* audit reports `aletheia\g24\audit\A1.md … A6.md` (useful clarifications of each section).

## Your task: a Draft–Sketch–Prove *sketch*
Write ONE Lean file that typechecks and proves `MO27861Skel.pgroup_cycle_false` (exact statement above, inside
`namespace MO27861Skel`) from a set of **named sorried leaf lemmas**, with everything else sorry-free.

Hard requirements (checked mechanically):
1. File starts with `import Mathlib`, then the `-- BEGIN DEFS … -- END DEFS` block of `lean\Skeleton.lean`
   **verbatim** (copy lines 24–55 exactly; it leaves `namespace MO27861Skel` open with `open OMA.S_mo_27861`).
   You may copy any already-proved code from Skeleton.lean (e.g. `levelCycle`, `autCycle`, `autPrimary`,
   `nilBack`, `Level`, `levelShift`) into your file — it is proved, so it adds no sorry. Avoid name clashes
   (wrap copies / your work in sub-namespaces such as `MO27861Skel.PG`, but the final theorem must be
   `MO27861Skel.pgroup_cycle_false`).
2. No `axiom`, `native_decide`, `admit`, `implemented_by`, `unsafe`. `sorry` ONLY as the entire body of leaf lemmas.
3. Check with (from the repo root above, the warm Mathlib daemon answers in ~1–5 min):
   `py -X utf8 tools\lcheck.py <yourfile> --sketch pgroup_cycle_false lean\stubs\pgroup_cycle_false.lean`
   It must print `SKETCH PASS sorries=N` and list the leaves. Plain compile: `py -X utf8 tools\lcheck.py <file>`.
   Do NOT run `lake build` on the whole project; do not start or kill Lean/GAP daemons or other processes.

Quality requirements (these decide which sketch we keep):
4. **Leaves must be local and true.** Each leaf is a statement about ONE finite group P (and possibly
   `MulAut P`, i.e. one step of the tower), e.g. "if P is a finite nonabelian p-group then a(Aut P) ≥ a(P)".
   Leaves must NOT mention `OnCycle`, `tower`, periodicity or `False`-from-a-cycle. All cycle-level logic —
   the tower levels, "a nondecreasing ℕ-valued invariant along a periodic sequence is constant", propagating
   facts around the cycle, choosing a level where something happens, the final contradiction — must be
   PROVED (sorry-free) in your assembly. Every leaf must be a true mathematical statement (it will be
   attacked by both a prover and a counterexample search; a false leaf is the worst outcome). State
   hypotheses exactly as the informal proof uses them; if a leaf needs "P has a normal maximum", say so.
5. **Granularity:** one leaf per independent informal lemma (roughly: §0 primary/noncyclic propagation if not
   already proved in Skeleton; L2p4 rank monotonicity + strictness; equality consequences of §1 (class ≥ 3,
   S ≤ Φ, no abelian direct factor, (2)); splitting lemma; §2 realisation rule / normal-maximum construction
   with the patched h₀ ≤ 1; §3 q-monotonicity (1); §4 facts; §5 "C > M at every level impossible" in its local
   form; §6 no order drop (split by r = 1 / r ≥ 2, C = M / C > M); §7 Müller / Jordan bound). Typically
   10–25 leaves. Prefer more, smaller, provable leaves over few huge ones. Where a leaf is a classical theorem
   (Gaschütz, Müller, Burnside basis theorem, …) name it as such in its docstring.
6. Define the invariants you need (elementary-abelian rank `a`, maxima, `q`, `S = Z(P)[p]`, `r`, `d`, …) as
   honest Lean definitions (noncomputable is fine) in a `PG` namespace, and give each leaf a docstring citing
   the Lp5b section / equation it formalises.
7. Put a header comment listing the leaves with a one-line informal statement and expected difficulty
   (easy / medium / hard-needs-cohomology).

Budget: ~85 minutes. If time runs short, a compiling sketch with correct, local leaves beats a non-compiling one.
