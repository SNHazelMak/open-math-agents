# D16 formal base — independent checker audit

**Pass. Certified global lower bound (`lean_L`): `1/13`.** The stronger inequality `49/625 ≤ P ψ` is only stated, not proved. This audit does not certify attainability of `1/13` or resolve the conjecture.

## Compilation and proof hygiene

I compiled the original `lean\d16-formal-base.lean` directly, using `lake env lean <absolute source path>` from the shared `formal-conjectures` checkout. Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) exited 0 with no errors or warnings. This was a fresh source compilation, not a read of a prior log or a checked-in artifact. The proof and shared checkout were not edited. The compiled source's SHA-256 was `534608A89BA3D7F62A881EE54D971628841866DA58B890C8B85EB9E2A3B28196`.

The source contains no `sorry`, `admit`, `axiom` declaration, or `native_decide`. At line 115, `decide` proves the closed proposition `(5 : ZMod 5) = 0`; it is ordinary kernel-checked decision, not native evaluation. The source already had `#print axioms` at lines 233–237, so no scratch copy was needed. The independent run printed exactly `[propext, Classical.choice, Quot.sound]` for each of:

- `TwoQuquint.P_ge_one_thirteenth`
- `TwoQuquint.one_thirteenth_lt`
- `TwoQuquint.sum_normSq_A`
- `TwoQuquint.orth`
- `TwoQuquint.weyl_phase_eq_dot`

The main theorem's report covers its transitive proof dependencies. I used the problem JSON as the normative specification, and read `LEARNINGS.md`, `notes\notebook.md`, and `notes\dead_ends.md` for context, not as proof evidence.

## Statement and definition audit

| Source lines | Check |
| --- | --- |
| 9–16 | Two specific Mathlib imports; `noncomputable section`, opens, and namespace do not add assumptions. |
| 18–19 | `V` is exactly `ZMod 5 × ZMod 5`, with 25 computational basis labels. Its product with itself indexes the 625 Weyl labels `(u,v)`. Each state is an arbitrary `V → ℂ`, not a restricted ansatz or a quotient of the state space. |
| 21–22 | `omega` uses the complex exponential at positive `2 * π * I / 5`. `Real.pi` is coerced into `ℂ`; multiplication and division in the argument are complex, not integer division. |
| 24–27 | The sum is over all `x : V`. Product addition is componentwise modulo five. `(starRingEnd ℂ) (psi (x + u))` is the conjugate of the shifted amplitude; the input `psi x` is not conjugated. This is precisely the overlap for the specified action, which sends the basis vector at `x` to the one at `x + u` with the positive phase at `x`, not at `x + u`. |
| 26–27, 42–52, 67–72 | The exponent is the natural sum of the two products of canonical residues. `omega` is primitive of order five. `weyl_phase_eq_dot` proves equality with the phase whose exponent is the canonical representative of the dot product computed in `ZMod 5`; this is not an unchecked identification of the raw natural exponent with its residue. |
| 29–31 | `P : ℝ` multiplies the sum over every pair `u,v : V` by the real number `1/25`, once. The origin is included. `Complex.normSq` is the squared modulus, and the outer exponent `2` therefore gives the fourth power of the overlap modulus. There is no factor inside the overlap. |
| 33–38 | Normalization is the sum of squared moduli over all 25 labels equal to real `1`. `ConjectureStatement : Prop` universally quantifies over that state space with exactly this hypothesis and concludes `(49 : ℝ) / 625 ≤ P psi`; the definition introduces no proof or axiom for this claim. |
| 196–197 | `P_ge_one_thirteenth` states exactly the requested universal real inequality, with only the stated normalization hypothesis. The normalization is written out, definitionally the same as `Normalized psi`. |
| 229 | `one_thirteenth_lt` proves the exact strict real comparison; cross-multiplication gives `625 < 637`. It does not strengthen the purity bound. |

## Proof-chain audit

- **54–65:** Complex conjugation negates the exponential argument, giving the inverse. The fifth-root identity identifies the inverse with `omega ^ 4`; conjugation commutes with powers. The conjugated phase in orthogonality therefore subtracts the second dot product modulo five.
- **77–100:** For zero frequency, the five terms each equal one. Otherwise translation by one permutes the five summands and multiplies the sum by `omega ^ c.val`. Primitivity ensures that multiplier is not one for `0 < c.val < 5`, so the sum vanishes.
- **102–130:** `W` is a scalar phase helper, not a separate operator. The proof splits the phase difference into the two coordinates. The two character sums give `5 * 5` if both coordinates agree, and zero otherwise. The characteristic-five identity is used in `ZMod 5`, not in the real or complex codomain of the sums.
- **132–161:** Parseval expands the transform times its conjugate, interchanges the finite sums and uses orthogonality to leave only the diagonal terms. This yields the factor `25` for the unnormalized Fourier transform for every complex function `f`.
- **165–181:** `A_eq` just rearranges commuting complex factors. Parseval with `f x = conj (psi (x + u)) * psi x`, multiplicativity of `normSq`, preservation of `normSq` by conjugation, and the bijection `u ↦ x + u` give `25 * (∑ x, normSq (psi x)) ^ 2`, without any normalization assumption in the lemma.
- **183–192:** The zero shift and zero phase leave a product of an amplitude and its conjugate. Summing and applying normalization gives complex `1` exactly.
- **198–227:** With `a(u,v) = normSq (A psi u v)`, the proof derives `∑ a = 25` and `a(0,0) = 1`. It uses the equivalent sum-of-squares argument instead of invoking Cauchy–Schwarz by name: set `c = 1/26 = 24/624` and retain only the origin term from the nonnegative sum `∑ (a - c)^2`. If `S = ∑ a^2`, expansion over all 625 pairs yields `(1-c)^2 ≤ S - 50c + 625c^2`, hence `S ≥ 1 + 48c - 624c^2 = 25/13`. This is the same bound as `1 + 24^2/624` for the fourth-power sum. The definitional equality `P = S/25` finishes the proof for every normalized state.

No blocking issues. The line 18 docstring's “phase space” wording is loose (`V × V` is the full Weyl label space), but the types and sums correctly distinguish basis labels from Weyl labels.
