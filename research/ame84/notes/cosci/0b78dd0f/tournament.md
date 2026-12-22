# Pairwise tournament, Co-Scientist run 0b78dd0f

This is the ranking agent's output. The surviving hypotheses from `reflection.md` are H11, H12, H21, H22, H23, H31, H32 and H33; their full text is in `hypotheses.json`. Incumbent: max cut error 2√3 − 3 = 0.4641016151377544. It is a strict local minimum mod LU with a Möbius–Kantor (MK) triple-defect fingerprint.

## Method

Each hypothesis gets three judged scores from 1 to 10:

- **P**: the probability of beating 2√3 − 3 *or* giving a decisive structural insight.
- **T**: how testable it is in one unattended 45-minute job, after the reflection's reductions.
- **N**: novelty relative to the user's exhausted list, `notes/dead_ends.md` and the earlier Co-Scientist rounds.

A match goes to the hypothesis with the higher product P·T·N. If |A − B| ≤ 0.1·max(A, B), the match is a draw. All 28 matches of the round robin were played in a shuffled order (Python `random.Random(20261222)`), with Elo K = 32 starting from 1200.

### Pilot calibrations by the ranking agent (each about 1–3 minutes; scripts in `pilot/`)

The reflection judged the hypotheses before anything had been run. Three cheap pilots replaced that guesswork with measurements:

- **H11** (`pilot/h11_pilot.py`, `pilot/verify_h11.py`). The two-reference stabilizer branch reduces exactly to a 16×16 problem. Each of the 20 triples T has a hit set H_T of 15 two-site Paulis, and err_T² = Σ_{P on site 0} Σ_{h∈H_T} (tr(G†(P⊗1)G h)/16)². This matched engine.core to 2e-15 at Haar-random G. The union of the H_T has 201 elements on graph 0 (`_NEAR_GRAPHS[4][0]`, bad cut 0567|1234, pair (5,1)) and 225 on graph 1 (bad cut 0236|1457, pair (2,1)).
  - Riemannian minimax over U(16), about 7 starts each and engine-verified, stalls at **0.790** (graph 0) and **0.837** (graph 1), with 15 cuts exactly flat. These values are worse than the old six-gate floor of 0.6753.
  - A first run reported 0.31. That was a bug: unbounded steps made G non-unitary. It is fixed, and the fix is noted in the script.
- **H12** (`pilot/h12_pilot.py`). The exact layered formula err(C)² = Σ_{a∈A_U(C)\0, b∈A_V(C)\0} T_W[a,b]² matches engine.core to 6e-15 at k = 3, once Y is made Hermitian (Y = iXZ). That non-Hermitian Y was a second pilot bug, now fixed.
  - Random rejection sampling quickly gives codes with all stabilizer weights ≥ 5 at k = 3 and k = 4. At k = 2 (rank 6), 36,000 tries found none, so existence is open.
  - Three starts on one random pair give **0.753** at k = 3 (engine-verified) and **0.82** at k = 4 (formula only).
  - The rectangles cover 33% of PTM cells at k = 3 and 10% at k = 4. The assignment (Birkhoff) lower bound was 0 for every pair, so it is uninformative.
- **H22** (`pilot/h22_pilot.py`). Exact checks reproduce the hypothesis's claims: group order 32, 2,080 word orbits, and the invariant graph seed with 32 flat cuts and bad cuts 0167, 0257 and 0347, each at √15.
  - Seed plus Gaussian noise (σ = 0.3 and 0.6 per real coordinate), followed by in-sector smooth-max L-BFGS, gives **0.733–0.736**. That is the generic blind floor.
  - Noise starts are therefore useless here. The finite character-deformation screen (not piloted) is the untested part.
- **H33** (data check only). The five archived non-MK seeds `teams/9a05acc1-…/h11-mk-union/census_{1..5}.npy` (0.481–0.496) already have computational-basis four-party diagonals uniform to within 0.006–0.028. The Walsh projection therefore barely moves them. The chart change amounts to a local move around existing local minima, and only the second-basis homotopy can drive motion.

### Judgments

- **H22 (P2 T8 N7 = 112).** The magnetic order-32 extension, with its non-gaugeable on-site kernel, is the most genuinely new symmetry here.
  - The evaluator took five minutes to build and the claims check out exactly.
  - Noise-seeded sector descent hits the 0.73 floor. The finite null-space-coupling screen of character deformations is a structured, never-tried way to lift all three bad cuts at once.
  - A negative result is still not an exclusion.
- **H12 (P2 T9 N5 = 90).** The new exact formulation is a PTM with zeros on 35 subspace rectangles, and its evaluator is already engine-verified.
  - The family is a subfamily of logical states in [[16, 2k]] codes, which is near the exhausted code censuses.
  - The k = 3 pilot stalls at 0.75 after almost no search.
  - By-products: the k = 2 existence question, the best Clifford-W (stabilizer) state in product form, and per-k minima.
- **H33 (P2 T7 N6 = 84).** This is a new chart, and its seeds are the closest non-MK states to the record. However, the seeds already satisfy the chart to within 0.03, so motion depends only on the homotopy penalty.
- **H31 (P2 T8 N5 = 80).** It protects five cuts exactly, but it deforms the same 34/35 seeds. Gates around those seeds stalled at 0.6753 (old H32), and the single-gate H11 pilot stalled at 0.79.
- **H23 (P2 T7 N5 = 70).** The space is a sub-sector of a twisted Z7 cyclic sector, a family already swept blind in the 297-class census. Its graph seed is covered, and blind sector descents stall at about 0.73.
- **H32 (P2 T5 N6 = 60).** Coherent recycling is new, but the same parent's continuation stalled at 0.7041. The implementation is heavy: 5^8 contractions plus adjoints.
- **H11 (P1 T9 N4 = 36).** Measured at 0.79 and 0.84, which the older six-gate family (0.6753) already beats. Only the capped CWS branch remains untested.
- **H21 (P1 T7 N5 = 35).** It uses the same party group and cut orbits as old GL(2,3) sectors (0.7248). Its record projections have random-scale norm (0.13–0.15).

## Pairings (round robin, in play order)

| # | A | B | A score | B score | Result | Elo A after | Elo B after | Reason |
|---:|---|---|---:|---:|---|---:|---:|---|
| 1 | H21 | H23 | 35 | 70 | H23 | 1184.0 | 1216.0 | H23 has a fresh antiunitary sector with only two cut orbits; H21 repeats the GL(2,3) cut geometry (0.7248) |
| 2 | H12 | H32 | 90 | 60 | H12 | 1216.0 | 1184.0 | H12's verified exact PTM evaluator outranks H32's heavy 5^8 contractions from a parent that stalled at 0.7041 |
| 3 | H22 | H31 | 112 | 80 | H22 | 1216.0 | 1184.0 | H22 is a new non-gaugeable symmetry with a structured lift screen; H31 deforms the 34/35 seeds (gate families stalled at 0.68–0.79) |
| 4 | H22 | H33 | 112 | 84 | H22 | 1231.3 | 1184.7 | H22's screen targets all three bad cuts at once; H33's seeds already sit on its chart (diagonal deviation ≤ 0.028) |
| 5 | H12 | H22 | 90 | 112 | H22 | 1200.7 | 1246.6 | H22 is the more novel (non-code) mechanism; H12 is near the exhausted code censuses and stalled at 0.75 in the pilot |
| 6 | H11 | H12 | 36 | 90 | H12 | 1184.0 | 1216.7 | H11 is measured at 0.79/0.84 (worse than six gates); H12 has an untested larger k and Clifford-W structure |
| 7 | H23 | H32 | 70 | 60 | H23 | 1230.5 | 1169.5 | H23 is cheap (two cut orbits); H32 is expensive and its parent stalled |
| 8 | H11 | H21 | 36 | 35 | draw | 1184.0 | 1184.0 | both are low: measured stall vs. repeated group geometry |
| 9 | H22 | H32 | 112 | 60 | H22 | 1259.1 | 1157.0 | H22 has a cheap orbit evaluator and a new symmetry; H32 is heavy and its parent stalled |
| 10 | H12 | H21 | 90 | 35 | H12 | 1231.2 | 1169.5 | H12 is a new exact formulation; H21 repeats GL(2,3) |
| 11 | H23 | H31 | 70 | 80 | H31 | 1212.4 | 1202.1 | H31 has five exactly protected cuts; H23 is a sub-sector of an already-swept cyclic sector |
| 12 | H31 | H32 | 80 | 60 | H31 | 1216.1 | 1143.0 | H31 is cheap (phases plus U(64)); H32 is heavy |
| 13 | H22 | H23 | 112 | 70 | H22 | 1272.9 | 1198.5 | H22's twist cannot be gauged away; H23 is a sub-sector of a swept family |
| 14 | H12 | H23 | 90 | 70 | H12 | 1245.7 | 1184.0 | H12 has engine-verified exact formulas; H23 has a covered seed |
| 15 | H21 | H22 | 35 | 112 | H22 | 1158.1 | 1284.3 | H22 is a new extension; H21 repeats GL(2,3) |
| 16 | H12 | H31 | 90 | 80 | H12 | 1260.3 | 1201.4 | H12 has larger-k structure and exact by-products; H31's gate deformations are close to measured stalls |
| 17 | H11 | H32 | 36 | 60 | H32 | 1166.2 | 1160.9 | H32's coherent branches are untested; H11 is measured at 0.79 |
| 18 | H11 | H23 | 36 | 70 | H23 | 1151.0 | 1199.2 | H23 is untested; H11 is measured |
| 19 | H12 | H33 | 90 | 84 | draw | 1256.9 | 1188.2 | close: H12 has an exact formulation; H33 has near-record non-MK seeds |
| 20 | H11 | H31 | 36 | 80 | H31 | 1137.3 | 1215.1 | H31 has more freedom (U(64) plus phases); H11's single gate is measured at 0.79 |
| 21 | H21 | H33 | 35 | 84 | H33 | 1143.5 | 1202.8 | H33 starts from near-record seeds; H21's projections are random-scale |
| 22 | H23 | H33 | 70 | 84 | H33 | 1183.4 | 1218.6 | H33's seeds start at 0.48–0.50; H23's seeds start at the 0.73 floor level |
| 23 | H32 | H33 | 60 | 84 | H33 | 1147.5 | 1232.0 | H33 is cheaper and starts closer to the record |
| 24 | H31 | H33 | 80 | 84 | draw | 1215.9 | 1231.2 | close: protected cuts vs. near-record seeds |
| 25 | H21 | H32 | 35 | 60 | H32 | 1127.7 | 1163.4 | H32 is the newer mechanism |
| 26 | H11 | H22 | 36 | 112 | H22 | 1127.7 | 1293.9 | H22 is new and untested in its structured form; H11 is measured |
| 27 | H11 | H33 | 36 | 84 | H33 | 1116.3 | 1242.6 | H33 has near-record seeds; H11 is measured at 0.79 |
| 28 | H21 | H31 | 35 | 80 | H31 | 1115.7 | 1227.9 | H31 protects cuts exactly; H21 repeats GL(2,3) |

## Final standings

| Rank | Id | P | T | N | P·T·N | Points (of 7) | Final Elo |
|---:|---|---:|---:|---:|---:|---:|---:|
| 1 | H22 | 2 | 8 | 7 | 112 | 7.0 | 1293.9 |
| 2 | H12 | 2 | 9 | 5 | 90 | 5.5 | 1256.9 |
| 3 | H33 | 2 | 7 | 6 | 84 | 5.0 | 1242.6 |
| 4 | H31 | 2 | 8 | 5 | 80 | 4.5 | 1227.9 |
| 5 | H23 | 2 | 7 | 5 | 70 | 3.0 | 1183.4 |
| 6 | H32 | 2 | 5 | 6 | 60 | 2.0 | 1163.4 |
| 7 | H11 | 1 | 9 | 4 | 36 | 0.5 | 1116.3 |
| 8 | H21 | 1 | 7 | 5 | 35 | 0.5 | 1115.7 |

## Winners and team models

1. **H22: magnetic cube translations** (`magnetic-cube-sector`). Model: **claude-opus-5.5**. The earlier symmetry team found the record through symmetry projection, and this job is a structured symmetry-sector search with a hand-built gradient.
2. **H12: layered product codes and Pauli-transfer zeros** (`layered-ptm-zeros`). Model: **gpt-6.3-astra**. The job is binary symplectic linear algebra, an exact code census and the decision for k = 2, plus a small-unitary minimax.

## Caveat

Every P is low (2 out of 10). In the three hypotheses we could pilot cheaply, the naive form already stalls at 0.73–0.84. The winners are chosen for their untested *structured* components (H22's lift screen, and H12's larger-k, permutation-aligned code pairs with Clifford-seeded W), not because they are expected to beat 2√3 − 3. Whatever the outcome, record each as a finite numerical pilot, not an exclusion.
