# Conference, session 1 (teams: floor, symmetry)

Incumbent: 0.4641016151377557. No team beat it. Both `job_s1.out.json` files say `status: ok` with empty tails; the details below come from each team's job log.

## 1. Independently verified results

| Item | Value | Source |
|---|---|---|
| floor re-scored checkpoint | max_err 0.4641016151377555 (mean 0.464101615137755), `beats_incumbent: false`, `hit: false`, sha256 bf4139a1… | floor/verified_s1.json; matches shared_best.json |
| shared best | = floor/verified_s1.npy, 0.46410161513775 (equal to the incumbent, not an improvement) | shared_best.json |
| symmetry verification | `status: no_state`; it saved no state because nothing improved. Its log best is 0.46410161513775494, the unchanged warm start | symmetry/verified_s1.json, symmetry/leave_log_1.jsonl (`end` record) |
| Warm start `evo/best_state.npy` | 0.46410161513775494 with an exact Möbius–Kantor (MK) fingerprint: 8 triples at excess 0.2153903 = (2√3−3)², all 70 four-sets in [0.21539030917347, 0.21539030917348], pairs 0. Both teams re-scored this independently. | floor/notebook.md; symmetry/notebook.md |
| MK is the unique 8_3 configuration | 840 labelled configurations form one S8 orbit with stabiliser 48. Exact enumeration by symmetry, **not re-run here** | symmetry/notebook.md |
| Excess identity | E(C) − E(T) = 256·‖ρ_C − ρ_T⊗I/4‖² for a triple T inside a 4-set C, so incident triples and cuts share first derivatives at saturation. An exact derivation, **not re-run here** | floor/notebook.md |
| Gate invariance | A unitary supported inside an MK triple preserves the five cut spectra containing it. It cannot lower the maximum alone. An exact derivation, **not re-run here** | floor/notebook.md |

## 2. What each job achieved (from its logs)

**floor** (2588 s, seed 814253; `session1.jsonl`, `notebook.md` "Queued run outcome"). It ran 24 trials in three routes, 8 each.

| Route | Best | Resolved improvements | Endpoints |
|---|---|---|---|
| triple_unitary | 0.46410161834619 | 0 | 1 changed support, 6 split but same support |
| pair_unitary | 0.46410161646327 | 0 | 0 changed support, 6 split but same support |
| biased | 0.46410161513820 | 0 | 0 changed support, 3 split but same support |

- The checkpoint stays at 0.46410161513775494, not below the 0.4641016151377546 threshold, not even literally.
- Every route re-descended to the equal-excess MK floor.
- The 3 biased trials that split came back with spreads of about 1e-8 or less, or the split was undone.
- The one changed-support endpoint came from the triple gate. Its max_err is above the incumbent. It does not show a second basin.

**symmetry** (2599 s; `leave_log_1.jsonl`, 144 records). It ran 11 variants.

| Variant | Final max_err | Fingerprint |
|---|---|---|
| hered_all_1.5 | 0.4641016151378 | MK, 8 bad triples |
| MK_half_2.0 | 0.4641016151378 | MK |
| two_blocks | 0.4641016151378 | MK |
| fano+pt | 0.4641016151378 | MK |
| one_block | 0.4641016151378 | MK |
| MK_all_1.5 | 0.4641016151378 | MK |
| MK_all_1.5_k0.1 (kicked repeat) | 0.4641016151378 | MK |
| hered_all_1.5_k0.1 (kicked repeat) | 0.4641016151381 | MK |
| two_blocks_sub | 0.7278 | non-MK, 56 bad triples, not converged |
| fano+pt_sub | 0.7275 | non-MK, 56 bad triples, not converged |
| MK_minus1_sub | 0.4798 | non-MK, 56 bad triples |

- Every full-space steer and release returned to the MK floor.
- Only the symmetric-subspace variants left the MK class, and they were worse.
- `best_so_far` never moved from 0.46410161513775494.

## 3. Suggestions drawn from the other team's findings

**floor** (from symmetry):
1. Skip further release-to-same-floor runs from the MK warm start. symmetry/leave_log_1.jsonl shows 8 full-space variants, including unequal-excess `MK_half_2.0`, all ending MK at 0.46410161513776–0.4641016151381.
2. If the team wants a non-MK pattern, treat the subspace descents as the only cold-start evidence. symmetry/leave_log_1.jsonl: `MK_minus1_sub` gave 0.4798 and the two-block and Fano cold starts gave about 0.73. These are unconverged and only useful as a baseline.
3. Use the MK uniqueness result (symmetry/notebook.md) to judge the 8 split excesses. Any other 8-triple defect set is non-linear or has unequal excess, so floor's same-support splits explore the same class.

**symmetry** (from floor):
1. Use floor's exact identity (floor/notebook.md) to check any candidate pattern. At saturation a triple's excess gradient equals its incident cuts' gradients, so a pattern with a different incidence count needs a different cut saturation set.
2. Stop at the gate result. floor/session1.jsonl shows triple and pair rotations, followed by re-descent, return to MK. This supports symmetry's own attractor conjecture, with 24 more trials.
3. If symmetry reruns, use floor's cap-feasible biased route (floor/split_excess.py, `biased`) as the steering stage, since it kept the off-MK excess at about 1e-17. This is a reproducible tool, not a verified gain.

## 4. Duplicated effort and dead ends to stop

- **Stop (both teams):** short or full-space perturbation of the MK warm start followed by an unbiased descent. floor ran 24 trials and symmetry 11 variants; all returned to the same floor.
- **Stop (symmetry):** `hered_all_1.5`, `MK_all_1.5` and their kicked repeats. They are near-duplicates, with 8 MK triples at 1.5 weight each, and spent about 800 s of the 2599 s.
- **Stop (floor):** more triple/pair gate trials. Both reach spreads of about 1e-3 that collapse in re-descent, and the gates cannot lower the maximum alone.
- **Duplicated:** both teams re-scored the same warm start and the same MK fingerprint (equivalent output).
- **Open (not a dead end):** the non-MK subspace variants of symmetry had short budgets and were not converged, so they remain open, though their current values are far above the incumbent.
