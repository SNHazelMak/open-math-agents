# AME(8,4) conference, session 1 (team 2418b361)

Incumbent c = 2√3−3 = 0.4641016151377557. Lower max error is better; a hit needs max error < c − 1e-6. Scope: the three teams in this folder (h11b-coset-unions, h14-oa-index8, h34-cube-face). All paths are relative to this folder. Other trial folders were not used.

## 1. Independently verified results (`verified_s1.json`, official re-score)

| Team | Status | max_err | mean_err | Beats c? | Source |
|---|---|---|---|---|---|
| h11b-coset-unions | `no_state` (no state file was submitted for scoring) | n/a | n/a | no | `h11b-coset-unions/verified_s1.json` |
| h14-oa-index8 | scored | 0.685661 | 0.685647 | no | `h14-oa-index8/verified_s1.json` (= `shared_best.json`) |
| h34-cube-face | scored | 0.777674 | 0.757689 | no | `h34-cube-face/verified_s1.json` |

No hit. The shared best is h14's 0.6857, which is worse than c, so the incumbent is unchanged. h11b's engine re-scores (`h11b-coset-unions/summary.md`, `rescore.jsonl`: 64 endpoints, max evaluator-vs-engine gap 6.4e-15) are the team's own, not the verifier's.

## 2. What each job achieved (from logs)

**h11b-coset-unions** (`run.log`, `summary.md`, `status.json`; job ok, 2452 s)
- Controls passed: the record point matches c to 3.2e-15 against engine.core; gradient finite-difference error is about 1e-10.
- Exact counts: the minimum number of ≤3-party Paulis on a nonzero syndrome is 10 (H3) and the minimum number of cut Paulis is 162 (H4). 39 syndrome-0 cut Paulis are nonzero on ψ*.
- 3527 endpoints over 586 Σ (3-coset and affine/non-affine 4-coset): 2529 return to the record value c, and 1121 of those are Pauli translates.
- Best overall endpoint 0.4641016151, which equals c, with no hit below c − 1e-6.
- Best "mixed" endpoint (max block weight < 0.99) is also c; of the 300 endpoints with block weight < 0.99, 202 are exactly c.
- Best non-MK value is 0.4661924 (Σ = [0, 2464, 4420]), with weights [0.0014, 0.0008, 0.9978], so it is essentially single-coset. The smoke-stage MK-other plateau is 0.492168.
- `notebook.md` still shows only the smoke findings and the conjecture "mixing cosets raises max error". The job results support this but are not written into the notebook.

**h14-oa-index8** (`summary.md`, `notebook.md`; job ok, 960 s)
- Exact census: of 2,027,025 extended-Hamming matchings, 1,867,200 are OA and pass the zero-pattern test, in 18 AGL(4,2) orbits; 159,825 are not surjective; none are surjective-only. Every linear cut component is K(8,8).
- Nonlinear Vasil'ev census: 60.8M pairings tested exactly, 34.9M OA and 23.7M surjective-only. Sampled Vasil'ev sets add 13.5M + 2.5M pairings.
- 351 codes verified. 70 supports screened for zero patterns, 53 pass.
- Optimization: 88 endpoints. Best 0.68566; none at or below c; 0 MK matches, 0 hits. Histogram: 2 in [0.60, 0.70), 71 in [0.70, 0.85), 1 in [0.85, 1), 14 above 1.
- Diagnostic: the incumbent's CLS class 0 is an affine dimension-11 code with distance 2 and dual distance 4. The natural pairing is not OA, and restricting to it scores 2.6458.

**h34-cube-face** (`notebook.md`, `summary.md`; job ok, 1698 s)
- 4628 graph mutants were screened (all 1- and 2-edge mutants plus 10,000 seeded 3-edge and 10,000 seeded 4-edge samples). They gave 14.2M quartets, of which 86,804 are sector-valid.
- 680 were evaluated. 24 quartets are certified with squared floor ≥ 3/5 (error ≥ 0.7746). 0 were exact in phase and 0 returned MK.
- Best per class: cube 0.7977, other 0.7884, MK 0.9627, full-space release 0.77767 (the submitted state).
- Certified bound: a non-affine sector-valid quartet whose cut pair has opposite signs has error ≥ √(3/5) = 0.7746. It is proved only for that quartet type, not for every quartet.
- The cube-label class was sampled. 313 cube floors sit in the 0.85 bin and 1 in the 0.75 bin; no cube endpoint beat 0.79.

## 3. Cross-team suggestions (only from other teams' verified or reproducible findings)

**h11b-coset-unions**
1. The H14 census shows many OA, zero-pattern-clean pairings exist (`h14-oa-index8/pairing_census.json`, `zero_patterns.json`). Use one as a structural start in place of the [[16,3]] coset seeds, which all collapse to c.
2. h34's bound shows that cut pairs with opposite signs force error ≥ 0.7746 for non-affine quartets (`h34-cube-face/controls.json`). Reject or deprioritize non-affine quartets with this property. In h11b these ran 690 endpoints for no gain (`summary.md`, "4coset-nonaffine").
3. h14's `--linear-control` and `controls.json` give a cheap AME(4,4) and engine cross-check. Re-run them on h11b's evaluator. h11b already passes its own controls, so this is low priority.

**h14-oa-index8**
1. h11b found that all non-record endpoints, even ones started from random phases, fall to c or to 0.4662 (`h11b-coset-unions/summary.md`). Seed h14's optimizer from the incumbent's c-level structure (`best_mixed.npy`, `best_nonrecord.npy`) rather than from random Gaussian amplitudes. The latter all end at 0.69 or higher.
2. h34's certified floor of 0.7746 means any h14 endpoint near 0.77 on a non-affine quartet support is at a known floor (`h34-cube-face/controls.json`). Do not spend more compute on those supports.
3. h34's exact cut-rank filter (cuts must be full rank, with deficient cuts counted) is cheap. Apply it to h14's 53 zero-pattern passes before optimizing (`h34-cube-face/summary.md`, stage counts).

**h34-cube-face**
1. h14 proved that in every linear OA cut the components are K(8,8), with no surjective-only case for linear codes (`h14-oa-index8/notebook.md`). Use this to rank cube candidates by exact zero-pattern pass in place of the sampled 20,000 mutants.
2. h11b's endpoints that return to c (`best_nonrecord.npy`) show the c-level structure is reachable from the Pauli-translate family. Try the c-level state as the full-space-release start. It was the only release route that beat 0.78 (0.77767), and it started from a mutant.
3. h14's verified evaluator controls (`controls.json`: max-error discrepancy 2.2e-16, gradient residual 6e-11) are a reusable acceptance test.

## 4. Duplicated effort and dead ends to stop

- **Stop:** non-affine quartets with an opposite-sign cut pair (h34, certified floor 0.7746). h14's 0.69–0.77 endpoints and h34's 0.78–0.80 endpoints are all in this regime.
- **Stop:** h11b coset-union random and ranked Σ with random phases. 2529 of 3527 endpoints return to c, and the remainder plateau at 0.4662 (single-coset) or 0.4922 (MK-other). More Σ will not break the c barrier. 1121 "translate" endpoints are the same state up to local Paulis, so dedup them.
- **Stop:** Gaussian-random amplitude starts on h14 supports. 71 of 88 endpoints are 0.70–0.85, and the best is 0.6857.
- **Duplicate:** h11b and h34 both evaluate sparse Pauli-support quartets with the same engine cross-check. Share one evaluator and the cut-sign certificate.
- **Duplicate:** all three scored their own states against c, and none produced a state below c. Only h14's was promoted to `shared_best.json`, and it is worse than c. Rewrite the shared best from the incumbent, not from the best submitted state.
- **Open (not a dead end):** h14's OA support with K(8,8) cut components, combined with c-level structure, is untried. The H14 diagnostic that the natural CLS pairing is not OA is a separate lead.

## Caveats

h14 and h34 are finite, sampled searches, not no-go proofs. The only proved result is h34's 3/5 floor, and it applies only to non-affine sector-valid quartets with an opposite-sign cut pair. h11b's job results are in `summary.md`, not its notebook. h11b's `verified_s1.json` reports `no_state` and not a score.
