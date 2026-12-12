# D20 attempt 1: exact variance reformulation

**Status: compiles (exit 0), no sorry, no new axioms, no `native_decide`.** File: `lean/d20-variance-reformulation.lean`
(1006 lines). Lines 1–888 (the first 37,774 bytes) are a byte-identical copy of `d19-alltop-attainment.lean`, which was
not modified. So the D16 definitions (V, omega, A, P, Normalized, ConjectureStatement) are unchanged. The D20 section is
appended after them.

## New definitions
- `q psi z := Complex.normSq (A psi z.1 z.2)` for z = (u, v) ∈ V × V.
- `off : Finset (V × V) := Finset.univ.erase 0` (`mem_off : z ∈ off ↔ z ≠ 0`, `card_off : off.card = 624`).

## Proved (all for `Normalized psi`)
1. `q_zero : q psi 0 = 1`, and `sum_q_off : ∑ z ∈ off, q psi z = 24`. These follow from `sum_normSq_A` and `A_zero_zero`.
2. `P_variance : P psi = 1/13 + (1/25) * ∑ z ∈ off, (q psi z - 1/26)^2`.
3. `P_eq_one_thirteenth_iff : P psi = 1/13 ↔ ∀ z, z ≠ 0 → q psi z = 1/26`. Equality holds iff the state is a
   Weyl–Heisenberg F₅²-covariant SIC fiducial.
4. `P_ge_iff_variance` (pointwise): `49/625 ≤ P psi ↔ ∑ z ∈ off, (q psi z - 1/26)^2 ≥ 12/325`.
   `conjecture_iff_variance : ConjectureStatement ↔ ∀ psi, Normalized psi → ∑ z ∈ off, (q psi z - 1/26)^2 ≥ 12/325`.
   This uses 25·(49/625 − 1/13) = 12/325.
5. `no_flat_of_conjecture : ConjectureStatement → ¬ ∃ psi, Normalized psi ∧ ∀ z, z ≠ 0 → q psi z = 1/26`.

Proof of the core identity: Σ_off (q − 1/26)² = Σ_off q² − (1/13)·24 + 624/676. Then P = (1/25)(1 + Σ_off q²), and
`linear_combination` closes the goal.

## Not proved
The conjecture itself (P ≥ 49/625, equivalently variance ≥ 12/325) is still open. This file is only an exact
reformulation. **lean_L stays 1/13.**

## Compile
The full file takes 68 s warm with `lake env lean`. During iteration, a scratch file of the D16 prefix plus the D20
section took 26 s. It needed one fix: `simp only [Fintype.sum_prod_type]` also split V = ZMod 5 × ZMod 5, so it was
replaced by a single `rw`.

## #print axioms
There are 36 lines, and all of them are exactly `[propext, Classical.choice, Quot.sound]`. These cover the 29 inherited
lines and 7 new ones:
```
'TwoQuquint.q_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.sum_q_off' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.P_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.P_eq_one_thirteenth_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.P_ge_iff_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.conjecture_iff_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.no_flat_of_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
```
