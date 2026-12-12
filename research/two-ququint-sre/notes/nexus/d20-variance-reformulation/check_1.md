# D20 independent Lean check

**Pass.** The exact variance identity, equality criterion, conjecture equivalence, and conditional SIC exclusion all compile. The certified global lower bound for every normalized state is still **`lean_L = 1/13`**.

## Recompilation and trust

- Ran `lake env lean <absolute path to d20-variance-reformulation.lean>` on the original file, from `C:\Users\hazelmak\.oma-shared\formal-conjectures`, with Lean 4.33.1. Exit code 0; no warnings or errors. No build, update, or clean in the shared checkout.
- Input SHA-256: `b7abe169e14804a971951983f19e47efe0f99eaa9fa8ba69d369548ac28e6762`.
- Compared bytes: all 37,774 bytes of `d19-alltop-attainment.lean` are the exact prefix of d20. The d16 prefix also matches after normalizing CRLF/LF, including the exact text of `ConjectureStatement`. Neither Lean source was edited.
- Scanned the entire d20 source: no `sorry`, `admit`, `axiom` declaration, `native_decide`, or kernel-check bypass. The finite Alltop checks at lines 803 and 807 use `decide +kernel`, not `native_decide`.
- All 36 built-in `#print axioms` checks, including all seven new main theorems (lines 1000–1006) and `P_ge_one_thirteenth`, reported exactly `[propext, Classical.choice, Quot.sound]`. No scratch copy was necessary.

## Spec audit

Compared against `content\physics\problems\two-ququint-maximal-stabilizer-entropy.json` and read `LEARNINGS.md`, `notes\notebook.md`, and `notes\dead_ends.md`. The spec, not any alternate normalization of `q` in the context notes, governs this check.

| d20 lines | Check |
| --- | --- |
| 18–20 | `V = ZMod 5 × ZMod 5`; a state is an unrestricted function `V → ℂ`, and `(u,v) : V × V` runs over all 625 Weyl labels. |
| 22–23 | `omega` is exactly the complex exponential of `2 * Real.pi * Complex.I / 5`, with positive phase. |
| 25–28 | On basis input `x`, the Weyl action sends it to `x + u` with phase `omega^(v·x)`. Contraction against the original state therefore conjugates `psi (x + u)`, not `psi x` or the phase. `starRingEnd ℂ` is complex conjugation. Both coordinates of `x + u` add in `ZMod 5`. |
| 43–74, 103–104 | The natural exponent uses the two coordinate residue products and their sum. `omega_pow_five` makes the phase periodic modulo 5; `weyl_phase_eq_dot` proves equality with the exponent obtained by taking the dot product in `ZMod 5` first. The auxiliary `W v x` is the phase, not a separate operator on states; `A` directly encodes the prescribed operator's overlap. |
| 30–32 | `P : ℝ` uses a real `1 / 25` outside the full nested sum and squares `Complex.normSq`, giving the fourth absolute power, not a second power or the fourth power of the overlap itself. |
| 34–39 | `Normalized` is exactly `∑ x, Complex.normSq (psi x) = 1`. `ConjectureStatement` quantifies over every such state and asks for `49 / 625 ≤ P psi`; defining this proposition does not prove it. |
| 166–193 | The inherited Parseval identity uses the shift bijection over all `u` to give total mass `25 * (∑ x, normSq (psi x))^2`. At `(0,0)`, the phase is 1 and the overlap is the normalization sum. |

## New theorem audit

| d20 lines | Check |
| --- | --- |
| 903–916 | `q` is the unscaled squared magnitude at the two components of the label. `off` erases just the pair zero, `mem_off` is exactly nonzero membership, `card_off` gives 624, and the sum splitting lemma adds the zero term back once. |
| 918–931 | `q_zero` gives 1 for every normalized state. `sum_q` uses the inherited Parseval identity to get 25, and `sum_q_off` subtracts the origin once to give 24. |
| 933–955 | `P_eq_sum_q` merely flattens the two sums. The square expansion subtracts `(1/13) * 24` and adds `624 / 26^2`, so the centered sum equals `sum_off(q^2) - 12/13`. Including `q(0)^2 = 1` gives exactly `P = 1/13 + (1/25) * sum_off((q - 1/26)^2)`. No extra hypothesis. |
| 958–972 | Equality to `1/13` is equivalent to each of the 624 nonnegative square terms vanishing, hence to `q = 1/26` at every nonzero label. Both directions are proved under normalization. |
| 975–988 | `P_ge_iff_variance` uses the positive factor `1/25`, and `25 * (49/625 - 1/13) = 12/325` exactly. `conjecture_iff_variance` lifts both directions to every normalized state and preserves the direction and non-strictness of the bound. |
| 991–996 | `no_flat_of_conjecture` is conditional on `ConjectureStatement`; a normalized flat witness would have `P = 1/13 < 49/625`. It neither assumes flatness is impossible nor proves it unconditionally. |

The SIC interpretation is correct: the product of two specified Weyls is a phase times the Weyl at their summed label, and each Weyl is unitary. Thus squared overlaps of distinct orbit labels reduce to `q` of their nonzero difference. A flat normalized state yields 625 distinct equiangular rays with squared overlap `1/26`. The orbit projectors sum to `25 I`: summation over modulations kills off-diagonal entries and summation over shifts gives the normalization sum at each diagonal. Conversely, the prescribed Weyl-covariant SIC orbit gives the flatness condition by pairing the fiducial with every nonidentity translate. Lean formalizes the flat-overlap criterion rather than a separate SIC-POVM object.

As an independent exact arithmetic cross-check (not a substitute for Lean), enumeration of the Alltop phase fibers yielded `q = 0` on 24 nonzero labels and `q = 1/25` on 600, with `q(0) = 1`. This gives off-origin mass 24, variance `12/325`, and purity `49/625`. In Lean, `conjecture_sharp` likewise proves attainment only, and the inherited `49/625` subclass results retain their additional hypotheses. The universal `49/625` bound and unconditional existence or nonexistence of a flat state are not proved.
