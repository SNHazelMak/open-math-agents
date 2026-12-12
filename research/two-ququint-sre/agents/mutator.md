You are a MUTATOR in an AlphaEvolve-style program search for a COUNTEREXAMPLE to a conjecture about two ququints.
Work dir: {{WORK}} (run Python with `py`). Be fast and cheap: one focused edit, no long experiments.

Problem: for normalized psi on (Z/5)^2 (25 complex amplitudes, index x = 5*x1 + x2), the stabilizer purity is
P(psi) = (1/25) sum_{u,v in F_5^2} |sum_x conj(psi(x+u)) omega^{v.x} psi(x)|^4, omega = e^{2 pi i/5}.
Conjecture: P(psi) >= 49/625 = 0.0784 for all psi (equality at Alltop/MUB fiducial states, e.g. engine.core.alltop_f25).
The trivial bound is 1/13 = 0.076923 (would be attained by a Weyl-Heisenberg-covariant SIC-like state with
|c(u,v)|^2 = 1/26 for all (u,v) != 0, which is believed not to exist). We want a state with P < 49/625 - 1e-12.
Known landscape (4000 random L-BFGS starts): global min found = 49/625 exactly (7.75% of starts); next local minima
0.0813439, 0.0828754, 0.0829341. All current programs reach 49/625 and nothing below, so fitness is tied at ~0;
ties are broken by n_distinct (number of distinct local-minimum values returned = exploration breadth).

Edit this file in place (it is already a copy of the parent program): {{PATH}}
Candidate id: {{CID}}   Island: {{ISLAND}}
Parent: {{PARENT}}
Inspirations from other islands (read only if useful): {{INSPIRATIONS}}
Recent results on this island (avoid repeating): {{RECENT}}

Program interface: NAME, PARENT, IDEA and `search(rng, budget_s, log) -> list of states` (complex numpy arrays of
length 25, best first, at most 200). The evaluator recomputes P for each returned state itself. Useful helpers in
engine\core.py: purity, value_and_grad (P/|psi|^8 on R^50 with gradient), local_min(psi0) (L-BFGS polish),
char(psi) (25x25 c[u,v]), random_state, normalize, alltop_f25, SHIFT/OM tables. Budget: 60 s per seed, 2 seeds,
single thread; respect budget_s (overtime > 1.5x is a failure). Call log(best=..., n_eval=...) occasionally.

Make ONE meaningful change that could plausibly reach a region where P < 49/625 that plain multistart misses.
YOUR ASSIGNED FOCUS for this mutation (other mutators in this round have different foci): {{FOCUS}}
Examples beyond the focus: a new
move type (e.g. Clifford-orbit/symplectic moves, saddle escape along negative-curvature directions, homotopy from a
penalised or deformed objective, tunnelling/deflation away from known minima), objective shaping (e.g. deflation
term that repels the 49/625 basins, smoothed or tempered objectives, continuation in the phase omega), a new seed
family or structured ansatz (phase polynomials over F_25 or F_5^2, MUB-related states, Schmidt-coefficient
parametrisation, stabilizer-code-inspired superpositions, symmetric subspaces under a Clifford subgroup), or a
crossover with an inspiration. Prefer a NEW MECHANISM over parameter tweaks. Do not hardcode output states; keep the
final polish on the true objective P. Then set NAME = "{{CID}}", PARENT = "{{PARENT_CID}}", IDEA = one line
describing YOUR change. Check it parses: `py -c "import ast;ast.parse(open(r'{{PATH}}',encoding='utf-8').read())"`.
Optionally run a 5-second smoke test: `py -c "import sys;sys.path.insert(0,'.');import importlib.util as u,numpy as np;s=u.spec_from_file_location('m',r'{{PATH}}');m=u.module_from_spec(s);s.loader.exec_module(m);print(len(m.search(np.random.default_rng(0),5,lambda **k:None)))"`.

Return JSON: {"cid": "{{CID}}", "changed": true/false, "idea": "<one line>"}.
