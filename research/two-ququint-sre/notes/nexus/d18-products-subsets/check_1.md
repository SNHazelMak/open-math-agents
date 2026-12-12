# D18 independent formal check

**Verdict:** Compiles; standard axioms only; faithful to the problem specification. **Global `lean_L`: `1/13`.**

## Reproduction and trust

- Read `LEARNINGS.md`, `notes/notebook.md`, `notes/dead_ends.md`, and the statement in `content/physics/problems/two-ququint-maximal-stabilizer-entropy.json`.
- Ran `lake env lean <absolute path to d18-products-subsets.lean>` from the shared Mathlib checkout with Lean 4.33.1. The unmodified source compiled with exit code 0. No build or update of the shared checkout was run.
- The source contains no `sorry`, `admit`, `axiom`, or `native_decide` token. The characteristic-five checks use ordinary `decide`. All 22 in-file `#print axioms` reports list only `propext`, `Classical.choice`, and `Quot.sound`.
- Compiled a separate scratch copy with additional `#print axioms` commands for all other definitions and results: all 61 source declarations used only the allowed axioms or none. Checked the elaborated main theorem statements with `#check`; a scratch lemma also compiled the product normalization equivalence directly from `sum_normSq_prod`. Removed the scratch copy.
- Compared the files as bytes: all 19,323 bytes of d17 are the exact prefix of d18, including the existing definitions and proofs.

## Source audit against the specification

| d18 lines | Check |
| --- | --- |
| 9–23 | The only imports are the complex roots-of-unity module and `LinearCombination`. `V` is precisely `ZMod 5 × ZMod 5`; `psi : V → ℂ` ranges over every amplitude function, not a restricted representation. `omega` uses `Complex.exp (2 * Real.pi * Complex.I / 5)`, with multiplication and division in the complex numbers. |
| 25–28 | The overlap sums every `x : V`. Product addition in `x + u` is componentwise modulo five. `starRingEnd ℂ` conjugates the **shifted** amplitude; `psi x` is unconjugated. The positive phase is evaluated at the **unshifted** input `x`. Thus the summand is exactly the contribution of the basis action $W_{u,v}\lvert x\rangle=\omega^{v\cdot x}\lvert x+u\rangle$ to the overlap. Lean's helper `W` names only the phase, not a separate operator. |
| 30–39 | `P : ℝ` uses a real `1 / 25`, the double sum over all 625 pairs `(u,v)`, and `Complex.normSq (A psi u v) ^ 2`, exactly the fourth power of the overlap modulus. `Normalized` demands the sum of squared moduli, not the squared modulus of the sum, equal to one. `ConjectureStatement` is a proposition definition, **not** a proof of its universal `49/625` bound. |
| 43–76 | `omega` is primitive of order five. The `Nat` representative products and sum in `A` give the same power as reducing the dot product in `ZMod 5`, explicitly proved by `weyl_phase_eq_dot`. Conjugation of `omega` is its inverse (`omega ^ 4`), which is also used for conjugated character powers. |
| 78–195 | The one-dimensional character sum is five on zero and zero elsewhere. The two-coordinate orthogonality factor is 25; Fourier Parseval and translation by `x` yield $\sum_{u,v}|A(u,v)|^2=25(\sum_x|\psi(x)|^2)^2$. The origin overlap is the complex embedding of the squared norm, hence one for normalized states. |
| 197–230 | `P_ge_one_thirteenth` proves `1/13 ≤ P psi` for **every** amplitude function satisfying the exact normalization. It keeps the origin term in the nonnegative sum of squared deviations centered at `1/26`. `one_thirteenth_lt` confirms that this bound is strictly below the target. |
| 244–456 | The retained d17 computational and Fourier-dual collision bounds use the same `A`, `P`, and normalization. The Fourier transform uses the conjugated character and unitary factor `1/5`; the two cases yielding the target require an extreme collision probability in the corresponding basis. Neither is universal. |
| 476–525 | `prod` is the pointwise tensor-product formula. `A1` uses modulo-five shifts, conjugates exactly `f (y + a)`, and uses the stipulated `b.val * y.val`. `P1` has the real `1/5` factor and squared squared-moduli. `A_prod` and `P_prod` factor the overlap and purity for arbitrary factors: product-index sums split, conjugation and `normSq` are multiplicative, and the two `1/5` factors give `1/25`. `sum_normSq_prod` identifies the squared norm with the product of squared norms, so normalization is equivalent to that product being one; `prod_normalized` gives the separately normalized case. |
| 529–634 | The single-coordinate character proof gives Parseval factor five. After summing translations, `sum_normSq_A1` gives total mass five under normalization. `A1_zero_zero` gives the complex value one. Erasing the identity leaves 24 labels of total mass four; centering at `1/6` gives their squared-mass sum at least $16/24$. Including the origin and multiplying by `1/5` gives `P1_ge_one_third`. |
| 635–651 | `P_prod_ge_one_ninth` proves `1/9 ≤ P (prod phi chi)` and `conj_of_product` proves exactly `49/625 ≤ P (prod phi chi)`. Both require the squared norms of `phi` **and** `chi` separately to equal one; neither assumes anything about arbitrary entangled states. |
| 654–686 | `T` sums squared moduli (not fourth powers) over exactly the supplied `Finset (V × V)`, with `z.1` the shift and `z.2` the phase label. For `0 ∈ S` and `S.card = 25`, the pair origin, `S.erase 0`, and `Sᶜ` have sizes 1, 24, and 600. With total mass 25 and origin mass one, the latter two masses are `T - 1` and `25 - T`; the square-sum estimates use precisely those masses and sizes. |
| 688–720 | `P_ge_subset` takes **any** such `S` and any normalized `psi`; it proves the requested real expression is at most `P psi`. `conj_of_extreme_subset` adds exactly `T psi S ≤ 1 ∨ 37 / 13 ≤ T psi S` and concludes `49/625 ≤ P psi`. Independently, the subset expression minus `49/625` factors as $(T-1)(13T-37)/7500$, confirming both cutoffs and the non-strict endpoints. |

## Scope

The product and extreme-subset results verify the requested subclasses. No theorem shows that an arbitrary normalized state falls in either subclass. The subset expression reaches its minimum of `1/13` at `T = 25/13`, inside the interval not covered by the extreme-subset theorem. The global conjecture remains open in this development.
