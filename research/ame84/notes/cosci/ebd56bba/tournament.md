# Ranking tournament: AME(8,4) co-scientist pass ebd56bba

Incumbent: max cut error $c = 2\sqrt3-3 = 0.4641016151377544$. It is a strict local minimum modulo LU and carries the Möbius–Kantor (MK) triple-defect fingerprint. Blind random-start descent stalls at 0.73–0.78, and local moves around the record are exhausted (conference_s1, dead_ends.md). Hypotheses that survived reflection: H11, H13, H21, H22, H23, H31, H32. H12 and H33 were rejected in `reflection.md`.

## Method

Each hypothesis receives three 1–10 scores, using the reflection critiques:

- **P**: the probability of beating $c$, or of giving a decisive structural insight. A clean negative over a well-defined family counts.
- **T**: testability in one unattended 45-minute job. This covers cost per evaluation, implementation risk and controls.
- **N**: novelty relative to the logs. Partial precedents lower the score: the 34-flat graph seeds, earlier crossovers, the AME(8,5) calibration, and the plain AGL/PSL sectors.

The composite is P·T·N. Every pair met once in a 7-round circle-method round robin. The higher composite wins each pairing; a tie goes to the higher N. Elo starts at 1200 with K = 32, updated sequentially.

| ID | Short name | P | T | N | P·T·N | Key judgement |
|---|---|---:|---:|---:|---:|---|
| H13 | Symmetric encoded-code census | 7 | 7 | 8 | 392 | Generalises the mechanism behind the record (a code plus a non-stabilizer logical state). The encoded minimax costs microseconds, so many codes fit. A negative result per (G, k) is a clean structural statement. Risk: F2 bookkeeping. |
| H11 | Union span of MK images of the record code | 6 | 8 | 6 | 288 | Contains ψ*, and the span has rank 96 (proved mod 1009). Evaluation is cheap, at 96 complex coordinates. Mixing the A/B colourings is the only untested way the record's own code family could interfere. Risk: endpoints fall back to ψ*'s strict minimum, or to the 0.73 floor. |
| H22 | GL(2,3) on parties and projective-line digits | 5 | 9 | 6 | 270 | Very cheap: 1,441 coordinates and 3 cut orbits. But ψ* is not in the sector, and fully symmetric plain-type sectors floored at 0.65–0.73 before. |
| H23 | Charge-split AME(4,16) perfect tensor | 3 | 8 | 7 | 168 | New and cheap, with 3 cuts exactly flat. The family has only about 260 real parameters and a fixed additive parent, so a full AME point is unlikely. |
| H32 | Six 2-unitary gates, 34/35 circuit seed | 4 | 7 | 6 | 168 | Low-dimensional and perfect by construction. Graph seeds with 34/35 flat cuts previously reached 0.52–0.64 in the full space, and this family is narrower. |
| H21 | Antiunitary half-swap Hermitian reflections | 4 | 6 | 6 | 144 | A real Grassmannian with 32,768 dimensions, seeded from a 34-flat graph. Effectively a constrained blind descent; likely to reach about 0.55 at most in 45 minutes. |
| H31 | Compress AME(8,5) and run a homotopy | 3 | 4 | 5 | 60 | The coordinate compression gives only 3 full-rank cuts, and continuation methods have failed before. Every step is a full-space solve, and there is no branch guarantee. |

## Pairings (round, pair with composites, winner, Elo of winner and loser before → after)

| Round | Pairing | Winner | Elo update | Reason |
|---|---|---|---|---|
| 1 | H13 (392) vs H32 (168) | H13 | 1200→1216, 1200→1184 | Encoded minimax screens thousands of codes; the circuit family is a narrow graph-seed relative |
| 1 | H21 (144) vs H31 (60) | H21 | 1200→1216, 1200→1184 | H31 start is rank-deficient and has no branch guarantee |
| 1 | H22 (270) vs H23 (168) | H22 | 1200→1216, 1200→1184 | 3 cut orbits make a near-exhaustive floor study possible; H23 family is tiny |
| 2 | H11 (288) vs H32 (168) | H11 | 1200→1215, 1184→1169 | H11 contains the record and has a new interference mechanism |
| 2 | H13 (392) vs H23 (168) | H13 | 1216→1231, 1184→1169 | Both fix an algebraic skeleton; H13 has a search space over many skeletons |
| 2 | H21 (144) vs H22 (270) | H22 | 1216→1232, 1216→1200 | H22 is cheaper and more decisive; H21 is close to blind descent |
| 3 | H11 (288) vs H31 (60) | H11 | 1215→1230, 1184→1169 | Record-seeded, cheap |
| 3 | H32 (168) vs H23 (168) | H23 | 1169→1185, 1169→1153 | Tie; H23 is more novel (no prior gluing or splitting run) |
| 3 | H13 (392) vs H21 (144) | H13 | 1231→1245, 1200→1185 | H13 generalises the record mechanism |
| 4 | H11 (288) vs H23 (168) | H11 | 1230→1244, 1185→1171 | H11 starts at the record level |
| 4 | H31 (60) vs H22 (270) | H22 | 1232→1245, 1169→1156 | Testability |
| 4 | H32 (168) vs H21 (144) | H32 | 1153→1170, 1185→1168 | Smaller family, faster and more controlled; same 34/35 seed quality |
| 5 | H11 (288) vs H22 (270) | H11 | 1244→1260, 1245→1229 | ψ* lies in W but not in the H22 sector, and fully symmetric sectors floored at 0.65–0.73 before |
| 5 | H23 (168) vs H21 (144) | H23 | 1171→1187, 1168→1152 | 3 exact cuts vs 1, cheaper |
| 5 | H31 (60) vs H13 (392) | H13 | 1245→1257, 1156→1144 | Testability and probability |
| 6 | H11 (288) vs H21 (144) | H11 | 1260→1271, 1152→1141 | Record-seeded vs graph-seeded |
| 6 | H22 (270) vs H13 (392) | H13 | 1257→1272, 1229→1214 | H13 can find new codes with lower F; H22 is one sector |
| 6 | H31 (60) vs H32 (168) | H32 | 1170→1185, 1144→1129 | H32 seed has 34 flat cuts; H31 compression has 3 full-rank cuts |
| 7 | H11 (288) vs H13 (392) | H13 | 1272→1288, 1271→1255 | Close. H13 explores many codes, the generalisation that produced 2√3−3; H11 stays in one 96-dim span around it |
| 7 | H22 (270) vs H32 (168) | H22 | 1214→1229, 1185→1170 | Testability |
| 7 | H23 (168) vs H31 (60) | H23 | 1187→1201, 1129→1116 | Testability |

## Final Elo

| Rank | ID | Elo | W–L |
|---:|---|---:|---|
| 1 | **H13** | 1288 | 6–0 |
| 2 | **H11** | 1255 | 5–1 |
| 3 | H22 | 1229 | 4–2 |
| 4 | H23 | 1201 | 3–3 |
| 5 | H32 | 1170 | 2–4 |
| 6 | H21 | 1141 | 1–5 |
| 7 | H31 | 1116 | 0–6 |

Sensitivity: H22 overtakes H11 only if H11's P drops to 5 or below, i.e. if ψ*'s strict minimum is judged to dominate the 96-dimensional span. H22 is the reserve if either winner's job fails its controls in the first 10 minutes.

**Top 2:** H13, team model **gpt-6.2-astra**: exact F2 symplectic machinery and group actions, the same profile as the earlier exact/census teams. H11, team model **claude-opus-5.5**: record-seeded numerical work in an LU/symmetry setting, which is where the Opus symmetry team found 0.4894 → 2√3−3.

---

## Brief 1: H13, symmetric 16-qubit stabilizer codes with an optimised logical state (model: gpt-6.2-astra)

TEAM BRIEF H13: Symmetric 16-qubit stabilizer codes carrying an optimised non-stabilizer logical state (encoded minimax pilot). Model: gpt-6.2-astra.

Rules. The hard wall is 45 minutes. Run a single foreground Python process with an internal deadline at minute 42. No nested agents, no background processes, no public posting, no leases.
- Python: C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe.
- R = C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\snhazelmak-ideal-waffle\research\ame84.
- Write only inside your team directory TD.
- Set OMP_NUM_THREADS = MKL_NUM_THREADS = 4.

1. Goal and incumbent.
- AME(8,4) asks for a unit ψ in (C^4)^{⊗8} with all 35 four-party cuts maximally mixed.
- Cut error: e_C = 16·||ρ_C − I/256||_F, so e_C² = 256·tr ρ_C² − 1.
- Incumbent: max_C e_C = c = 2√3−3 = 0.4641016151377544 (R\evo\best_state.npy).
- Exact form (R\notes\aletheia\36426e0b-0034-4477-afa5-8711502fdc9b\draft_1.md §2–3): ψ* = E(v0 + u*·v1)/norm, with u* = (√(1+2√3)−1)/2.
- E is the 8-column isometry of a 3-logical-qubit stabilizer code. Each party is two qubits; words are 16-bit, big-endian by party, in C order. The code has 13 signed generators GENS = (a,b,k) in model.py (same folder), meaning X^a Z^b|ψ⟩ = i^k|ψ⟩.
- ψ* is a strict local minimum modulo LU. Blind descent floors at 0.73–0.78.
- Do NOT repeat the earlier code team's work (R\teams\427f0a7b-93f0-48e3-accb-b5caec2fdcb9\code\notebook.md): ψ*'s own code, its 234 one-generator neighbours, and its 8,191 index-2 supercodes.
- Pauli-word CWS codes, small coset supports and stabilizer STATES are excluded by theorems. A non-stabilizer logical state of a stabilizer CODE is not excluded, and that is exactly how ψ* works.

2. The object you compute (encoded reduction).
- Let S ⊂ F2^32 be isotropic for the symplectic form, with dim S = 16−k. The site weight of a vector is the number of parties whose 4-bit (a,b) label is nonzero.
- Require that S has no nonzero element of site weight ≤ 4. Otherwise some cut sees a Pauli with expectation ±1.
- For each of the 35 cuts C, take the side containing party 0 and set N_C = {n ∈ N(S) : supp n ⊆ C}. Solve the 16-variable F2 system "commutes with every generator of S" on the 8 qubits of C.
- The distance condition forces dim N_C = k and N_C ∩ S = 0 for every cut. Assert both.
- Map each n to its logical Pauli ℓ(n) by symplectic products with a logical basis (X̄_j, Z̄_j) from symplectic Gram–Schmidt on N(S)/S. Use Hermitian Paulis with phase i^{x·z}.
- For a unit logical vector φ ∈ C^{2^k}: f_C(φ) = Σ_{0≠n∈N_C} ⟨φ|ℓ(n)|φ⟩², and F(S) = min_φ max_C f_C(φ). Signs and frames drop out, so only binary S matters.
- |N_C \ 0| = 2^k−1 for every code, so it cannot deduplicate. Use these heuristic invariants instead:
  - U = ∪_C ℓ(N_C) and |U|;
  - for each cut, the commutation rank of ℓ(N_C);
  - the site-weight enumerator of S;
  - the sorted multiset of pairwise |ℓ(N_C) ∩ ℓ(N_D)|.
  Hash these, and also store the reduced row-echelon (RREF) basis of S.

3. Build (minutes 0–8), with mandatory controls.
(a) An F2 toolkit on Python ints: rank, nullspace, symplectic complement, span enumeration (at most 2^13 elements), site weight.
(b) An encoded solver.
- Precompute the 2^k×2^k logical Pauli matrices.
- Minimise a smooth max (log-sum-exp, β = 50 → 400 → 3000) of the f_C with scipy L-BFGS over the 2·2^k real coordinates of φ/||φ||.
- Polish with an SLSQP epigraph: min t s.t. f_C(φ) ≤ t for all C, ||φ|| = 1.
- Starts: Haar-random states; |T⟩^{⊗k} under random logical Cliffords; for k = 3, also the line v0 + u·v1.
(c) A full-state builder.
- Signs: all generators +1 in the i^{a·b} Hermitian convention. Each g is a signed permutation of the 65,536 amplitudes.
- Apply Π = ∏(I+g)/2 to a random vector. Project onto Z̄_j = +1, then apply products of the X̄_j to get E_S with E_S·e_x = logical |x⟩.
- Score ψ = E_S φ with R\engine\core.py: Problem(8,4).cut_errors.
CONTROLS. Stop and fix if any of these fails.
- S* = span of the binary (a,b) parts of model.py GENS has dim 13, is isotropic and has site distance ≥ 5.
- The encoded solver reproduces the 19/16 cut split on the line and sqrt F(S*) = 0.46410161514 ± 1e-8, i.e. F(S*) = 21−12√3.
- E_{S*}φ rescored by engine.core matches the encoded f_C to 1e-10.
- Adding any site-weight-4 vector to S* is rejected.
If the full 8-dim logical optimisation on S* goes BELOW c, that is a win; save it as in step 6. You may import model.py (normalizer, logical, GENS) for the controls, but write your own general code.

4. Symmetry actions.
- Use the MK labelling: the eight non-maximal triples of ψ* are 016, 034, 057, 123, 145, 247, 256, 367. They are the affine lines of F3^2 missing 0; incidence.py has the coordinates.
- Compute GL(2,3) by brute force over S8 as the 48 permutations of {0..7} that preserve this triple set.
- Groups: D8 = ⟨π = (0 4 2 6)(1 3 7 5), r = (1 3)(4 6)(5 7)⟩ (the record's own lifts); a regular Q8 inside the SL(2,3) of GL(2,3), found by subgroup search; Z8, generated by an 8-cycle of GL(2,3); and GL(2,3) itself.
- Action on F2^32: g permutes the sites, then applies ρ(g) ∈ Sp(4,2) to every site's 4-bit label. ρ: G → Sp(4,2) is a homomorphism. Enumerate generator images among the 720 symplectic 4×4 matrices, keep those satisfying the group relations, and reduce up to Sp(4,2) conjugacy.
- Control: binary S* is invariant under bare π (its compensation D at sites 0, 1 is a Pauli). It is invariant under r for some ρ(r), the Clifford of lifts.py. Find and log that ρ.
- Per group use the trivial ρ plus at most 3 nontrivial conjugacy classes. For D8, always include the ρ that preserves S*.

5. Generation and search (minutes 8–38).
Cells: G ∈ {D8, Q8, Z8, GL(2,3)} × ρ × k ∈ {3, 4, 5}; add k = 6 only if time remains. Time-slice evenly and cap each cell at 150 distinct codes.
Random invariant generator:
- Start from S = 0. Repeat: pick a random v ∈ S^⊥ \ S and set O = span(S ∪ G·v).
- Accept O if it is isotropic, has dim O ≤ 16−k and has minimum site weight ≥ 5.
- Restart after 200 consecutive rejections; stop at dim 16−k.
D8 cells also get 'sub-S*' codes. These are G-invariant subgroups of S* of index 4 or 8 (k = 5, 6). Index 2 is the old supercode search; do not repeat it. Such codes contain ψ* as a logical state, so F ≤ c² is automatic and the search is for a lower value away from ψ*. Seed them with φ0 = E_S^†ψ* plus random starts, and log them separately.
Screening and refinement:
- Deduplicate by the invariant hash.
- Screen every new code with 3 starts at β = 400 (about 10 ms per start for k ≤ 5) and keep the top 15% per cell.
- Refine the kept codes with 20 starts plus SLSQP.

6. Logging and saving.
- TD\progress.jsonl, one line per code: cell, code hash, RREF basis (hex), |U|, commutation profile, screen sqrt F, refined sqrt F, elapsed time.
- TD\codes_good.jsonl: every code with sqrt F < 0.55, with its basis and best φ.
- TD\summary.md, updated every 5 minutes: per cell the number of codes, best and median sqrt F, min |U|, best code hash.
SAVE RULE.
- If any refined sqrt F(S) < 0.4641016151377544 − 1e-6, immediately build ψ = E_S φ and rescore it with engine.core.
- If confirmed, write TD\best_state.npy (complex128, length 65,536, unit norm), TD\best_code.npz (S basis, logical basis, φ) and a line in TD\HIT.md.
- F < 1e-12 is an AME candidate: save it the same way and flag it for exact certification.
- Never write to R\evo.
Minutes 42–45: rescore every saved state independently with engine.core and add a 10-line conclusion to summary.md.

7. Success or null.
- Success: a verified max error ≤ 0.4641016151 − 1e-6.
- Null: a table of the best sqrt F per (G, ρ, k), and the min |U| per k. It goes into dead_ends.md as "symmetric encoded codes in these cells (finite sample, not a theorem)".

## Brief 2: H11, the union span of the record code's GL(2,3) images (model: claude-opus-5.5)

TEAM BRIEF H11: A non-additive union of the record's code with its GL(2,3) Möbius–Kantor images. Model: claude-opus-5.5.

Rules. The hard wall is 45 minutes. Run a single foreground Python process with an internal deadline at minute 42. No nested agents, no background processes, no public posting, no leases.
- Python: C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe.
- R = C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\snhazelmak-ideal-waffle\research\ame84.
- A = R\notes\aletheia\36426e0b-0034-4477-afa5-8711502fdc9b.
- Write only inside your team directory TD.
- Set OMP_NUM_THREADS = MKL_NUM_THREADS = 4.

1. Context.
- AME(8,4) asks for a unit ψ in (C^4)^{⊗8} with all 35 four-party cuts maximally mixed.
- Cut error: e_C = 16·||ρ_C − I/256||_F, so f_C = e_C² = 256·tr ρ_C² − 1.
- Incumbent: c = 2√3−3 = 0.4641016151377544 (A\draft_1.md).
- ψ* = E(v0 + u*·v1)/norm, with u* = (√(1+2√3)−1)/2. v0 and v1 are V0 and V1 in A\model.py. E is the 65,536×8 isometry whose column i is model.encode(e_i). It is a 3-logical-qubit stabilizer code: two qubits per party, 16-bit big-endian words in C order.
- A\canonical_state.npy is ψ* in this frame (regenerate it with replay.py --emit if needed). All 35 of its cut errors equal c.
- Fingerprint: exactly 8 triples have nonzero defect, the MK triples 016, 034, 057, 123, 145, 247, 256, 367. The A-coloured triples 057, 123, 145, 367 have residual cP; the B-coloured triples 016, 034, 247, 256 have residual s(P+Q+PQ).
- The 48 permutations preserving the triple set form GL(2,3). Only D8 = ⟨π = (0 4 2 6)(1 3 7 5), r = (1 3)(4 6)(5 7)⟩ lifts, and only with LU compensation. Bare permutations, even those in D8, do NOT preserve the code.
- Inside one code the minimax is exactly c. ψ* is a strict local minimum modulo LU in the full space, so descent started near ψ* or one of its images returns to c.
- Blind descent floors at 0.73–0.78. Earlier crossovers used archived donors followed by ambient descent. Nobody has optimised inside a fixed span of differently framed copies of the code.
- The idea: a non-D8 coset representative keeps the 8 MK triples but moves the A/B colouring and the Pauli axes. Superposing such copies can make cut and triple Pauli expectations interfere, which cannot happen inside one code.

2. Build W (minutes 0–6).
- Permutation convention, from incidence.py: P_p v = v.reshape([4]*8).transpose(np.argsort(p)).ravel().
- Control: with T = D_0 D_1 P_π, where D = diag(1,1,−1,−1) acts on a party, Tψ* = −iψ* must hold to 1e-12 (draft_1 §1). If not, switch to the inverse convention and recheck.
- G: compute by brute force over S8 the 48 permutations preserving the triple set. Check D8 ⊂ G with |D8| = 8.
- Form the 6 left cosets σD8 and take the lexicographically smallest tuple in each as its representative, σ_1 = id, …, σ_6.
- Columns: P_{σ_r}E[:,i] and P_{σ_r}conj(E[:,i]) for r = 1..6 and i = 0..7, giving 96 columns.
- Log the singular values of the 96-column matrix; the reflection proved exact rank 96 for these representatives. Economy QR (complex128, about 100 MB) gives B.
- Controls: ||BB^†ψ* − ψ*|| < 1e-12 and B^†B = I to 1e-12.
- Evaluator: ψ = Bφ/||φ||. Compute the 35 values f_C and their sphere gradients 4(256·unflatten_C(ρ_C M_C) − (1+f_C)ψ), where M_C is the 256×256 flattening, then pull back by B^†. Target ≤ 0.1 s per value plus gradient. Cross-check against R\engine\core.py Problem(8,4).cut_errors to 1e-12 at 3 points.
- Fingerprint function: the 56 triple defects 64·tr ρ_T² − 1 and the set of triples with defect > 1e-6. The set is an MK image iff it has 8 triples, each point lies in exactly 3, and no pair of points lies in 2 of them (the (8_3) configuration is unique).

3. Phase 1: exact seed sweep (minutes 6–16; values only).
(a) Control: φ = B^†ψ* must give c.
(b) Pair sums ψ* + ω·P_σψ* and ψ* + ω·P_σ conj(ψ*), for the 5 non-identity representatives and ω ∈ {1, i, −1, −i}: 40 seeds.
(c) Six-image phased sums Σ_r ω_r P_{σ_r}ψ* with ω_1 = 1 and ω_r ∈ {1, i, −1, −i}: 1,024 seeds. Repeat with conj(ψ*) (1,024), and with plain and conj images alternating (1,024).
(d) Colour-mixing seeds. ψ(0) = Ev0/||Ev0|| is exactly flat on all 19 A cuts, and ψ(∞) = Ev1/||Ev1|| on all 16 B cuts (draft_1 §3). Score a·P_σψ(0) + b·P_τψ(∞) for all 36 ordered pairs of representatives, with conjugation on or off and b/a ∈ {±1, ±i}×{0.5, 1, 2}: 864 seeds.
(e) Blind calibration: 20 Haar-random φ in W; run one quick descent from the best only.
Log every seed with its max and mean error. Drop seeds with |⟨P_{σ_r}ψ*|ψ⟩| > 0.97 or |⟨P_{σ_r}conj ψ*|ψ⟩| > 0.97 for any r. Keep the top 40 distinct seeds by max error. Two seeds are duplicates if their sorted error vectors agree to 1e-6 or their overlap exceeds 0.99.

4. Phase 2: in-span descent (minutes 16–36).
- For each of the 40 seeds, run smooth-max L-BFGS (log-sum-exp) on φ ∈ C^96 with β = 30 → 300 → 3000, at most 150 iterations per stage.
- Then run an SLSQP epigraph polish on the best 8: min t s.t. f_C ≤ t for all C, ||φ|| = 1, with analytic Jacobians.
- Log for each endpoint: max and mean error; the number of active cuts (within 1e-6 of the max); overlaps with the 12 record images; the weight on each of the 12 image blocks; the fingerprint, and whether it is MK.

5. Phase 3: release (minutes 36–41).
Only if some W endpoint below 0.55 is not a record image: run 60 s of full-space smooth-max L-BFGS from each of the best 3.
Optional, only if phase 2 finished before minute 30 and at least 4 GB of RAM is free: enlarge W with P_gψ(0) and P_gψ(∞) for all 48 g (at most 96 extra columns), then repeat phase 2 from the best 10 endpoints.

6. Logging and saving.
- TD\progress.jsonl: every seed and endpoint.
- TD\endpoints.jsonl: final endpoints.
- TD\summary.md, updated every 5 minutes: rank of W, control values, best endpoint that is not a record image, endpoint histogram.
SAVE RULE.
- Any state whose engine.core max error is below 0.4641016151377544 − 1e-6: immediately write TD\best_state.npy (complex128, length 65,536, unit norm), TD\best_phi.npy, and a line in TD\HIT.md.
- Census: write up to 5 states with max error < 0.50 whose fingerprint is NOT MK to TD\census_<n>.npy.
- Never write to R\evo.
Minutes 42–45: rescore every saved state with engine.core (all 35 cuts, independent of your evaluator) and finalise summary.md.

7. Success, partial or null.
- Success: a verified max error ≤ 0.4641016151 − 1e-6.
- Partial: an endpoint below 0.50 with a non-MK fingerprint.
- Null: every endpoint away from the record images stays ≥ c. Report that floor. It goes into dead_ends.md as "union of MK-image code spans (96-dim, lexicographic coset representatives)" — a finite search, not a theorem.
