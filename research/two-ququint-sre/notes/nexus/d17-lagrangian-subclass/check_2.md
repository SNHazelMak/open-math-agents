# d17 independent checker audit

**Pass:** the original d17 source compiled, its checked theorems use only standard axioms, and its definitions match the problem. The global certified bound remains **`lean_L = 1/13`**.

## Reproduction and trust

- Ran `lake env lean <absolute path to d17-lagrangian-subclass.lean>` from `C:\Users\hazelmak\.oma-shared\formal-conjectures`, using Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). Exit code 0; no warnings or errors. Neither Lean source nor the shared installation was edited.
- Audited d17 SHA-256: `B19CDD7CF4BD8F6F7470AE875640E365EE78278EE99E54BECC976EFDE22F8F2D`. Its first 238 lines match d16 after CRLF/LF normalization; all base declarations and proofs are unchanged.
- The source contains no `sorry`, `admit`, `axiom` declaration, or `native_decide`. No scratch copy was needed: the original already prints axioms for all main theorems. All 13 reports gave exactly `[propext, Classical.choice, Quot.sound]`, including the global bound, all four requested computational-basis results, and all four Fourier-dual results.

## Definition and proof audit

| d17 lines | Check |
| --- | --- |
| 10–20, 35 | The source defines `V = ZMod 5 × ZMod 5` and allows every complex function `V → ℂ` as a state, requiring exactly the real equality `∑ x, Complex.normSq (psi x) = 1` for normalization. The finite sums are over the whole indicated type, not a subset or a quotient of normalized states. |
| 22–28, 43–73 | `omega` is exactly the complex exponential of the positive phase $2\pi i/5$. `x + u` is coordinatewise addition modulo five. The exponent in `A` is a natural sum of products of coordinate representatives, but `weyl_phase_eq_dot` proves equality with the exponent from the dot product in `ZMod 5`, using the period-five identity. `starRingEnd ℂ` is complex conjugation and applies only to the shifted amplitude `psi (x + u)` in `A`; the positive phase and the unshifted `psi x` are not conjugated. This is the overlap for the specified Weyl action on input basis vector $x$. |
| 30–39 | `P` multiplies the real sum over all 625 pairs $(u,v)$, including the origin, by the real rational $1/25$. `normSq` already equals squared modulus, so `normSq (A psi u v) ^ 2` gives the requested fourth power. `ConjectureStatement` is the universal normalized-state inequality at $49/625$, defined as a proposition, not proved. |
| 78–184, 245–258 | Character orthogonality `orth` has factor 25 and requires equality of both coordinates. `parseval` uses it to eliminate off-diagonal terms; `sum_normSq_A` then uses that translation permutes all 25 inputs. The origin overlap is 1 for normalized states. Setting $u=0$ in the same Parseval identity gives `sum_A_zero_line` with factor 25 and `s = ∑ x, normSq (psi x) ^ 2`, without a normalization hypothesis. |
| 260–333 | `sum_sq_ge` expands the sum of squares around a constant. For `s_ge` the constant is the mean $1/25$. For `P_ge_g` the origin contributes 1, the block $u=0,\ v\ne0$ has 24 entries and mass $25s-1$, and the block $u\ne0$ has 600 entries and mass $25-25s$. The latter uses the normalized total 25, not 24. Centering each block at its own mean gives the two required squared masses divided by 24 and 600, with the outer $1/25$ retained. |
| 335–344 | `conj_of_extreme_collision` assumes exactly `Normalized psi` and `s psi = 1 / 25 ∨ 37 / 325 ≤ s psi`; its conclusion is exactly `(49 : ℝ) / 625 ≤ P psi`. Independently checked in rational arithmetic: $g(t)-49/625=(13/12)(t-1/25)(t-37/325)$ and $g(t)=1/13+(13/12)(t-1/13)^2$. Thus the two endpoint values and the stated convex vertex are correct. |
| 346–458 | `psiHat` uses the conjugate (negative-phase) Fourier kernel with complex factor $1/5=1/\sqrt{25}$. `dual_key` expands the two Fourier factors and uses `orth` to select $y=z+u$, giving the conjugate of `A psi u 0`, not `A` itself. This conjugation disappears under `normSq`. At $u=0$ the identity gives Fourier normalization for a normalized input, since $W(k,0)=1$. Thus `sHat` is the Fourier-basis collision probability. `sum_A_dual_line`, `sHat_ge`, and `P_ge_g_dual` have the corresponding dual statements; the block split is applied with indices swapped. `conj_of_extreme_dual_collision` has the same threshold and conclusion with `sHat` in place of `s`. |

## Scope

`P_ge_one_thirteenth` applies to every normalized state. Separately, d17 certifies $P\ge49/625$ if either the computational-basis collision or the Fourier-basis collision equals $1/25$ or is at least $37/325$. The subclass criteria do not cover states with both collision probabilities strictly between those endpoints. No universal $49/625$ bound or theorem for arbitrary Lagrangians is certified here. No blocking issues found.
