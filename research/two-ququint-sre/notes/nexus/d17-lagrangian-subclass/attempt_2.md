# D17 attempt 2 — response to check_1

**Status:** No changes needed; check_1 reported no blocking issues. Lean file unchanged.

## Audit items
- Verdict: compiles, standard axioms only, faithful to spec. Accepted.
- Newline note (D16 mixed CRLF/LF vs D17 LF): cosmetic only; declarations and proofs of lines 1–238 are a text-identical copy of D16. D16 was not modified (as required). Not a defect.
- Scope note (subclass only; global target open if both collisions lie in (1/25, 37/325)): correct and already stated; reported as such below.

## Re-verification (this attempt)
- `lake env lean <abs path>/lean/d17-lagrangian-subclass.lean` from the shared formal-conjectures dir: exit 0, no warnings/errors.
- Source scan: no `sorry`, `admit`, `native_decide`, or `axiom` declarations.
- `#print axioms` on all 13 main results (P_ge_one_thirteenth, one_thirteenth_lt, sum_normSq_A, orth, weyl_phase_eq_dot, sum_A_zero_line, s_ge, P_ge_g, conj_of_extreme_collision, sum_A_dual_line, sHat_ge, P_ge_g_dual, conj_of_extreme_dual_collision): exactly [propext, Classical.choice, Quot.sound].

## Results
- Global Lean-certified bound: lean_L = 1/13 (unchanged). `ConjectureStatement` NOT proved.
- Subclass theorems (exact conclusion `49/625 ≤ P psi`):
  - `conj_of_extreme_collision`: Normalized psi ∧ (s psi = 1/25 ∨ 37/325 ≤ s psi).
  - `conj_of_extreme_dual_collision`: same with sHat (Fourier-dual Lagrangian v = 0).
- Remaining gap: states with both s and sHat in (1/25, 37/325).
