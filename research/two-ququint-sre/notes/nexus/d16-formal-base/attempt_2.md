# D16 formal base — attempt 2 (repair after check_1)

## Audit response
check_1 passed with no blocking issues. Its only remark is valid: the docstring on `V` called it
"Phase space / computational basis labels", but `V` holds only the 25 computational-basis labels.
The 625 Weyl labels are `V × V`. I fixed the docstring. No definitions, statements or proofs changed.

## Recompilation
`lake env lean <abs path>` from the shared formal-conjectures checkout (Lean 4.33.1) exited 0 with
no errors or warnings. The file has no `sorry`, `admit`, `axiom` or `native_decide`.
New source SHA-256: `821CF5CCDE15C630229EA7F76AC92FD284F244DA75BD7E51236A380268DE5918`.

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for each of:
`P_ge_one_thirteenth`, `one_thirteenth_lt`, `sum_normSq_A`, `orth`, `weyl_phase_eq_dot`.

## Results
- `P_ge_one_thirteenth : ∀ psi, ∑ x, normSq (psi x) = 1 → (1:ℝ)/13 ≤ P psi` is proved.
- `one_thirteenth_lt : (1:ℝ)/13 < 49/625` is proved.
- `ConjectureStatement` (`49/625 ≤ P psi` for every normalized psi) is stated only, not proved.

**lean_L = 1/13.**
