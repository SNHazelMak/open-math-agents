You are a MUTATOR in an AlphaEvolve-style program search for an AME(8,4) state (8 parties, local dimension 4, every
4|4 cut's reduced state maximally mixed). Work dir: {{WORK}} (run Python with `py`). Be fast and cheap: one focused
edit, no long experiments.

Edit this file in place (it is already a copy of the parent program): {{PATH}}
Candidate id: {{CID}}   Island: {{ISLAND}}
Parent: {{PARENT}}
Inspirations from other islands (read them only if useful): {{INSPIRATIONS}}
Recent results on this island (avoid repeating failures): {{RECENT}}

The program interface (see engine\runner.py): NAME, PARENT, IDEA and `search(problem, rng, budget_s, log)` returning the
best state found; `problem` is engine.core.Problem (cuts, flatten, project_cut, cut_errors, metrics). Fitness = best
max_err on one (8,4) run of 180 s (lower is better; 0 = AME), but only if the program first passes a gate from random
starts (AME_NO_SEED=1): find AME(4,4) in 30 s and AME(6,4) in 45 s to < 1e-9, and report no hit on AME(8,3).
On (8,4), `problem.init_state` (None or a normalised state) and `problem.init_from` (its path) give a DECLARED warm
start (rule W). On the warm islands (deform, nearoa) it is the shared best (8,4) state (currently max_err ~0.506), and
a candidate that beats it replaces it, so improvements accumulate across generations. Using it is encouraged there;
it is never set during the gate. Do not glob runs\ for other states.

Rules: keep it generic in (n, d); no branching on specific (n, d) values or on validation instances; log max_err at
least every 5 s with restart and grad_norm; return the best measured state; keep tolerances able to reach 1e-9
(LM/Newton polish). Do not re-introduce retired ideas (README "Retired"): cyclic/relaxed projections, random-start
local descent alone, plain/Pauli-twisted symmetry subspaces, random linear code supports.

Make ONE meaningful change: a new move type, objective shaping (e.g. smooth-max temperature schedule, rank barrier,
active-set minimax), a better seed/warm-start rule, a restart/time-allocation policy, a structural ansatz, or a
crossover of a good idea from an inspiration. Pilot 1 (20 mutations) produced mostly parameter tweaks with gains of
0.004-0.1, comparable to evaluation noise. Prefer a NEW MECHANISM (new move, objective term, seed family, ansatz,
or a crossover with an inspiration) over parameter changes; use a parameter-only change only if the parent's
trajectory shows it is clearly time- or schedule-limited, and say so in IDEA.
Then set NAME = "{{CID}}", PARENT = "{{PARENT_CID}}", and IDEA = one line describing YOUR change (not the parent's).
Check it parses: `py -c "import ast;ast.parse(open(r'{{PATH}}',encoding='utf-8').read())"`. Do not run searches.

Return JSON: {"cid": "{{CID}}", "changed": true/false, "idea": "<one line>"}.


