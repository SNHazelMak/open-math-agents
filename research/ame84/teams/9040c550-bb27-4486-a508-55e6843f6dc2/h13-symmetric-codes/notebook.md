# H13 — corrected site-dependent lifts, session 1

Plan: control the D8 cocycle in the binary frame, then search orbit-generated isotropic codes and separately search invariant index-four/eight subcodes of the record. Enumerate uniform generator images modulo simultaneous conjugation; include the corrected D8 lift, local frame controls on the regular actions and an induced point-stabilizer lift for GL(2,3). Search k=3,4,5 to minute 38, k=6 in remaining search time to minute 42. A failed control aborts the search.

From `research\ame84`, reproduce:

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$team = 'teams\9040c550-bb27-4486-a508-55e6843f6dc2\h13-symmetric-codes'
& $py -B "$team\pilot.py" --smoke
# Unattended job command (no --smoke):
& $py -B "$team\pilot.py"
```

- **Verified (exact; smoke command):** The binary record has rank 13, is isotropic and has minimum site weight 5. A four-site-supported word necessarily has zero projection onto a complementary four-site side, so adding one cannot pass the distance filter. Bare rotation and the parity-dependent reflection preserve all rows. Closing the lifted generators yields exactly one action per dihedral permutation, order eight. The earlier helper exhausts the 720 even/odd choices on each orbit and returns the unique parity-constant pair; this is not an unrestricted uniqueness claim.
- **Verified (exact; smoke command, `smoke_actions.jsonl`):** The common intersection of all orbit images of the record has dimension 13 for the corrected D8 lift, 4 for the bare action and 0 for each of the other two selected D8 lifts. Any invariant subcode must lie in this intersection. Only the corrected lift admits index-four or index-eight subcodes of the record among these four actions.
- **Verified (re-scored; smoke command, `smoke_controls.jsonl`):** At line parameter zero the squared cut errors split as 19 zero and 16 equal to 0.75. At the radical parameter all 35 errors coincide: encoded maximum 0.4641016151377557; full-state maximum 0.4641016151377532. Both line points pass individual full/encoded cut checks within $10^{-10}$. Smooth minimax followed by epigraph refinement, seeded there, retains the record to tolerance. This is not a lower bound on the code's optimum.
- **Verified (exact; smoke command):** For the chosen ordered generators, enumeration gives respectively 32, 24, 6 and 12 uniform homomorphism classes (including trivial) for D8, Q8, Z8 and GL(2,3), modulo global Sp(4,2) conjugation. Every retained nonuniform action also passes the full finite group multiplication consistency check. For regular Q8 and Z8, specifying the frame at one site and transporting it to all others trivializes any site cocycle, since the basepoint stabilizer is trivial. The nonuniform samples there test sampling, not an inequivalent local-Clifford family.
- **Numerical (smoke command, `smoke_summary.md`):** The short subcode smoke pass produced six distinct invariant hashes, with no material improvement. Its best full error differs from the incumbent by only about $10^{-14}$. Runtime-limited sample counts may vary; smoke results are not the unattended census.

The job screens each new hash from three starts and refines the leading 15% using up to 20 time-sliced starts. Exact cut restrictions, logical commutations and the signed-to-positive physical Pauli translation are checked before using the known line. Random orbit proposals mix unrestricted normalizer vectors with normalizer vectors fixed modulo the partial code by individual/all generators. The latter can extend a partial module by one dimension. `progress.jsonl` records screen/refinement values; `cells.jsonl` distinguishes rejected proposals from duplicate signatures. The cap and signatures make this finite heuristic sampling. `summary.md` includes unfilled cells; `dead_ends.md` remains team-local. Confirmed improvements are atomically saved and the final on-disk state is independently re-scored.

**Verified (re-scored):** final best 0.46410161513774573. **Numerical:** finite-sample cell counts and endpoints are in summary.md. Reproduce with the manifest command above.
