# D18 independent checker audit

**Verdict:** `compiles = true`, `axioms_ok = true`, `faithful = true`, `lean_L = 1/13`. The two new cases reach `49/625`; neither is an unconditional proof of the conjecture.

## Reproduction and trust

- Ran `lake env lean <absolute path to d18-products-subsets.lean>` from `C:\Users\hazelmak\.oma-shared\formal-conjectures` with Lean 4.33.1. The original returned exit code 0 without warnings. The only imports are `Mathlib.RingTheory.RootsOfUnity.Complex` and `Mathlib.Tactic.LinearCombination`.
- Source SHA-256: `188772220427fd4b96e1573011ea63af649bf5ed17ad51ef10304326a4453887`. The first 468 lines are a byte-for-byte copy of `d17-lagrangian-subclass.lean`. Neither source file nor the shared Lean installation was edited.
- The source contains no `sorry`, `admit`, `native_decide`, new `axiom`, or `sorryAx`. Ordinary `decide` is used for the closed equality `5 = 0` in `ZMod 5`; it is not native evaluation. All 22 original `#print axioms` commands report only `propext`, `Classical.choice`, and `Quot.sound`.
- A separate scratch copy added `#print axioms` for the other 39 declarations and compiled successfully. No declaration reported an axiom outside the allowlist. Scratch lemmas also checked the overlap using the field dot product, the literal fourth-power formula, the equivalence to the stated universal conjecture, the `1/13` theorem in that notation, the single-coordinate phase, the product normalization iff, and both subclass conclusions against the explicit purity formula.
- Compared against the problem JSON and used `LEARNINGS.md`, `notes/notebook.md`, and `notes/dead_ends.md` for context, not as proof evidence.

## Definition and theorem audit

| Source lines | Independent check |
| --- | --- |
| 18–23 | `V = ZMod 5 × ZMod 5`; an amplitude is an arbitrary `V → ℂ`, not a density matrix or a restricted ansatz. `omega` uses the positive sign, `Complex.I`, and division by five inside the complex exponential. |
| 25–28 | The overlap sums over all 25 inputs `x`. The specified operator sends `x` to `x + u` with phase at **input** `x`, so its expectation conjugates `psi (x + u)`, not `psi x`. `starRingEnd ℂ` is complex conjugation. `W` at line 104 names the phase only; the translation is encoded in `A`. |
| 30–39 | `P` is real, sums all 625 label pairs (including the origin), and multiplies by exactly `1/25`. `Complex.normSq z = ‖z‖²`, so squaring it gives the fourth power of the modulus. `Normalized` equates the sum of squared moduli, not moduli, to one. `ConjectureStatement` is a proposition definition, not an inhabitant; its quantified assertion, premise, and `49/625 ≤ P psi` conclusion match the JSON. |
| 43–74 | Pair addition is componentwise in `ZMod 5`; `.val` is a natural representative. The natural exponent in `A` is congruent mod five to the field dot product. `omega_pow_eq` and `weyl_phase_eq_dot` certify this using `omega^5 = 1`. `conj_omega` gives `omega^4 = omega⁻¹`, used for the orthogonality sign. |
| 78–195 | The nontrivial character sum vanishes; the trivial one counts five. Orthogonality in two coordinates gives 25 on the diagonal. Parseval and translation then give total overlap mass `25 * (sum normSq psi)^2`; the origin overlap is one under exactly `Normalized psi`. |
| 197–230 | `P_ge_one_thirteenth` applies to every normalized state with no additional premise. Centering all 625 squared overlaps at `1/26` and retaining the origin term proves `1/13 ≤ P`; `one_thirteenth_lt` proves this is strictly below the target. |
| 240–468 | The inherited computational and Fourier-dual collision statements retain their extra hypotheses. The collision function is the sum of squared probabilities; the Fourier transform uses conjugated phase and factor `1/5`. Neither inherited result proves the universal target. |
| 476–526 | `prod` is pointwise multiplication on the two separate coordinates. `A1` uses the same phase sign and shifted conjugate, with `y+a` in `ZMod 5` and `b.val*y.val` congruent to `b*y`. `P1` has the real `1/5` factor and fourth powers. `A_prod` and `P_prod` factorize without any normalization assumptions. `sum_normSq_prod` gives the exact product of the two squared norms, so the product state is normalized iff that product is one; `prod_normalized` proves the requested sufficient case. |
| 530–633 | `orth1` and `parseval1` give one-coordinate orthogonality and the requisite total squared-overlap mass (five for a normalized factor). `A1_zero_zero` requires only the single-factor unit norm. `P1_ge_one_third` removes the origin, leaving mass four on exactly 24 labels; the centered-square bound with mean `1/6` gives a fourth-power sum of at least `16/24` off the origin. Including the origin and dividing by five gives `1/3`. |
| 635–650 | `P_prod_ge_one_ninth` and `conj_of_product` each quantify two factors with explicit squared-norm-one hypotheses. Their conclusions are respectively `1/9 ≤ P (prod phi chi)` and `49/625 ≤ P (prod phi chi)`. Neither substitutes a single-factor bound for the two-ququint purity. |
| 654–708 | `T` sums squared, not fourth, moduli over the supplied `Finset (V × V)`. For any such set of size 25 containing `0 = (0,0)`, the other two blocks partition the remaining labels, with sizes 24 and 600 and masses `T-1` and `25-T`. The separate centered-square bounds and the origin term produce exactly `P_ge_subset`, with the outer `1/25`. No geometric or Lagrangian condition is assumed. |
| 710–732 | `conj_of_extreme_subset` retains normalization, membership of zero, and cardinality 25, and assumes exactly `T ≤ 1 ∨ 37/13 ≤ T`. The quadratic lower bound minus `49/625` factors as `(T-1)*(13*T-37)/7500`, giving the stated non-strict endpoints. |

## Scope

For a physical state the origin contributes one and all masses are nonnegative, so `T ≤ 1` is in fact `T = 1`. No theorem here shows that every normalized state has an eligible subset meeting either threshold. The subset lower bound itself takes the value `1/13` at `T = 25/13`, strictly between the thresholds; a hypothetical flat off-origin profile of `1/26` would give that mass on every permitted subset. This is only a check on the bound's scope, not an assertion that a physical state realizes the flat profile. The best verified global lower bound in this development remains `1/13`.
