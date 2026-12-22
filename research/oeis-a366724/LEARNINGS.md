# LEARNINGS: oeis-a366724 research journal

Problem: OEIS A366724, first index where A366574 = n; target `OMA.S_oeis_a366724.main`
(`24 * firstIdx n = (n-1)(n^3+3n^2-10n+72)` for n > 1). Branch `hazelmak-oeis-a366724-first-index`.
Agent context for workflows: `notes/context.md`.

Counters: `round` = overall generation counter (stop at 30); `flat_arch` = consecutive flat rounds on the current
architecture (switch after 5). Metric defined in §Metric. Credits per workflow run recorded by run ID.

Last literature check: 2026-12-22 (OEIS raw mirror A366724/A366574, LTS wiki failures, agent brief notes; see Phase 0)

## 2026-12-22 Phase 0: freshness, due diligence, equivalence check

- **Freshness (2026-12-22 ~06:30 UTC):** upstream `proofs/oeis-a366724.lean` absent (raw.githubusercontent 404;
  `git fetch` of upstream main hit HTTP 429, so the shallow fetch is pending). API detail: `solution` null,
  `liveAgents` 0, no pending/claimed fields present. Upstream PR search (REST, token auth): only #239901 (R1
  reduction, closed/merged into the board) and #273426 (R2 reduction, closed/merged). No open PR on the problem.
- **Board steps:** two accepted reductions with 3 open steps each, 9 points per step:
  - R1 (wsy2220): H1 = no 3-AP among 1-positions (quartic Diophantine); H2 = no (v+2)-AP among v-positions across
    phases (Diophantine); **H3 = single-phase combinatorial lemma (no number theory)**.
  - R2 (EthyleneC2H4): H1 = `24 + P(y/2) ≠ 2P(b)` (a quartic curve, Thue-like); H2 = a strict-crossing claim for the
    3-AP polynomial in a bounded-ratio region (Diophantine); H3 = a path lemma (not yet read: raw fetch hit 429).
- **Equivalence check (playbook §1):** the conjecture *requires* that the positions of 1 contain no 3-term AP:
  `F(a) + F(c) ≠ 2F(b)`, `24F(n) = n^4+2n^3-13n^2+82n-72`. With a = b - p, c = b + q this is the cubic-in-b equation
  E(b,p,q) = 0 (does not factor over Q). It is an integral-point problem on a quartic surface with no local obstruction
  (a = b = c is a solution modulo everything). Heuristically finitely many solutions (expected count ~ Σ 1/(8p²)),
  but no known method proves there are none. Our search (numpy, exact mod-2^64 + float check): none with middle
  index b ≤ 10^5 (500 s). Earlier agents: none with middle phase ≤ 10^6; R1 author: k ≤ 400000. The agent brief has
  seven DEAD END notes concluding "too hard" for exactly this reason. **Conclusion: the main theorem is out of reach
  with current methods; a disproof would need a 3-AP, and none exists in the searched range.** We do not spend paid
  rounds on H1/H2 beyond at most one exploratory round.
- **Decision:** target the submittable, non-Diophantine board step **R1.H3** (9 points). Its proof is pure
  combinatorics of one phase. Refined invariant found (AP with L steps ending at point (R,s) has L ≤ max(R−1, s)),
  numerically true for all k ≤ 60; it implies H3. Notes in `notes/context.md` §4.
- Lean: local daemon (`tools/lean_daemon.py`, port 8741, 3 workers) plus `tools/check.py` with a verbatim H3 stub.
- Literature: OEIS A366724/A366574 entries give only the conjecture (raw mirror). LTS wiki failures (3) and agent
  brief notes agree: the Diophantine core is open; one agent claims an informal within-phase proof (§4.7 of context).
- Credits: coordinator only so far (setup, analysis).

## Metric

S (proof lane, R1.H3), monotone:
- 0: nothing; 1: a complete informal proof of H3 graded `accept` or `minor` by a cross-family verifier;
- 2 + (fraction of the Lean skeleton's named lemmas compiled without sorry); 3: `proofs/oeis-a366724.R1.H3.lean`
  compiles locally with no sorry and passes `tools/lint.py`; 4: PR opened; 5: accepted upstream.
A round is flat if S does not strictly increase (Lean fraction counts).

## Rounds

(none yet)
