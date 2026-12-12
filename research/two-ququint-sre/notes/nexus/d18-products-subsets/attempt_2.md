# D18 attempt 2 — response to check_1

## Audit outcome
`check_1.md` found **no defects**: the file compiles, uses only standard axioms, is
faithful to the specification, and keeps d17 as an exact byte prefix. It raised no
actionable issues, so `lean/d18-products-subsets.lean` is **unchanged** from attempt 1.

## Re-verification (this attempt)
- `lake env lean <abs path>/d18-products-subsets.lean` from the shared Mathlib checkout
  (Lean 4.33.1): exit code 0.
- No `sorry`, `admit`, `axiom`, or `native_decide` tokens.
- All 22 `#print axioms` reports: `[propext, Classical.choice, Quot.sound]`.

## Proven subclass theorems (sorry-free)
- `A_prod`: `A (prod phi chi) u v = A1 phi u.1 v.1 * A1 chi u.2 v.2`.
- `P_prod`: `P (prod phi chi) = P1 phi * P1 chi`.
- `P1_ge_one_third`: normalized `f` gives `1/3 ≤ P1 f`.
- `P_prod_ge_one_ninth`, `conj_of_product`: for separately normalized `phi` and `chi`,
  `1/9 ≤ P (prod phi chi)` and `49/625 ≤ P (prod phi chi)`.
- `P_ge_subset`: for `0 ∈ S` and `S.card = 25`, normalized `psi` gives
  `(1/25)*(1 + (T-1)^2/24 + (25-T)^2/600) ≤ P psi`.
- `conj_of_extreme_subset`: `T ≤ 1 ∨ 37/13 ≤ T → 49/625 ≤ P psi`.

## Scope / open issues
- Global `lean_L` stays **1/13** (`P_ge_one_thirteenth`). The general conjecture
  `49/625 ≤ P psi` for all normalized `psi` is **not** proven.
- The subset bound's minimum is `1/13`, reached at `T = 25/13`. That point lies in the
  uncovered window `1 < T < 37/13`. A state escapes the subset bound only if every
  25-element `S` containing 0 has `T` in this window.
