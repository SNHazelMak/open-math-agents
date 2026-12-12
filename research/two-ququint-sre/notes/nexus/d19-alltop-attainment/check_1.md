# D19 independent checker: Alltop attainment

**Verdict:** Compiles; standard axioms only; faithful to the specification. The Alltop state attains `49/625`. The best certified global lower bound remains **`lean_L = 1/13`**.

## Recompilation and trust

- Ran `lake env lean <absolute path to d19-alltop-attainment.lean>` from the shared `C:\Users\hazelmak\.oma-shared\formal-conjectures` checkout. Lean 4.33.1 exited **0** on the original file, without errors or warnings. The shared checkout was used read-only.
- Scanned the entire file: no `sorry`, `admit`, `axiom` declarations, or `native_decide`. The two computations in the appended section use `decide +kernel`, not native execution.
- All 29 existing `#print axioms` commands ran and returned exactly `[propext, Classical.choice, Quot.sound]`. These include `P_ge_one_thirteenth`, `weyl_phase_eq_dot`, `alltop_normalized`, `A_alltop`, both kernel computations, `normSq_A_alltop`, `P_alltop`, and `conjecture_sharp`. No scratch copy was needed.
- A raw byte comparison confirmed that the first 31,011 bytes (lines 1–732) are exactly D18. Neither Lean file was edited. D19 SHA-256: `5fa4f795bfd8fe0703311142c93a19dbcfb8dc1fb4fff90d18b140ede41bf579`.

## Line-by-line specification audit

Compared with `content\physics\problems\two-ququint-maximal-stabilizer-entropy.json` and read `LEARNINGS.md`, `notes\notebook.md`, `notes\dead_ends.md`, and the cited Alltop checks.

| D19 lines | Check |
| --- | --- |
| 19–20 | `V` is precisely `ZMod 5 × ZMod 5`. `psi : V → ℂ` is unrestricted except where a normalization hypothesis is explicit. Product addition gives the coordinatewise shift modulo five. |
| 22–23 | `omega` is the complex exponential with **positive** exponent `2 * Real.pi * Complex.I / 5`, including the real-to-complex coercion. |
| 25–28, 103–104 | `W` names the phase alone, not a matrix. `A` combines that phase with the shift: the basis vector at `x` is sent to `x + u` with coefficient `omega^(v·x)`. Taking the bra at `x + u` gives the conjugate of `psi (x + u)` via `starRingEnd ℂ`; `psi x` and the positive-sign phase are not conjugated. This is exactly the required matrix element. |
| 43–73 | `omega_prim` and `omega_pow_five` certify period five; `weyl_phase_eq_dot` proves the natural-number exponent used in `A` and `W` has exactly the same phase as the dot product in `ZMod 5`. Conjugation of `omega` is its inverse, `omega^4`. |
| 30–32 | `P : ℝ` divides the entire double sum by 25, not 625. Both sums range over all of `V`, including the origin. `Complex.normSq z` is the squared modulus, so the extra square gives the fourth power of the modulus of the **completed inner sum**. |
| 34–39 | `Normalized` sums squared moduli, not moduli, over the 25 basis labels and equates the result to one. `ConjectureStatement` is the correctly directed universal inequality with real target `49/625`; it is a definition, not a proof. |
| 197–230 | `P_ge_one_thirteenth` proves the universal bound with just the same normalization. The separate comparison is strict: `1/13 < 49/625`. The inherited D17/D18 results at the target are restricted to subclasses. |
| 744–769 | `alltop` uses exactly `2 * (x.1^3 + 6 * x.1 * x.2^2)` in `ZMod 5`, then `.val`, with amplitude `1/5 : ℂ`. `fA` matches definitionally. The proof uses unit modulus of each phase, hence squared modulus `1/25` at each of 25 coordinates. |
| 771–787 | `eA` equals `fA(x) - fA(x+u) + v·x` modulo five (`4 = -1`). `A_alltop` proves the exact overlap formula: conjugation fixes the real amplitude and negates the shifted cubic phase. The two amplitudes give an inner factor `1/25`, distinct from the outer factor in `P`. |
| 789–829 | `cntA` counts all 25 phase inputs in five fibres. `ac0`, `ac1`, `ac2` are the cyclic autocorrelations at lags 0, 1, 2. Every label is covered in the kernel checks. Subtraction in the total is in `ℤ`, not truncated subtraction on `ℕ`. The fibre regrouping and residue expansion account for all terms. |
| 831–865 | The norm-square expansion uses `ω^5 = 1`, `1 + ω + ω² + ω³ + ω⁴ = 0`, and equal lag-1 and lag-2 autocorrelations (the negative lags agree with their positive counterparts). It yields `c₀ − c₁` before rescaling; the squared modulus of the inner amplitude `1/25` gives the denominator 625. |
| 867–878 | `P_alltop` proves exact real equality by squaring those norms and applying the outer factor: `765625 / (25 * 625^2) = 49/625`. `conjecture_sharp` explicitly witnesses `∃ psi : V → ℂ, Normalized psi ∧ P psi = 49/625` with `alltop`. It is attainment only, not a minimum theorem or a universal entropy bound. |

## Independent numerical and exact checks

Using `py` and the D16 conventions (unreduced integer dot exponent, conjugate at the coordinatewise modular shift), I obtained normalization `1.0` and `P = 0.07840000000000004`.

In a separate exact Python loop I counted all 625 ordered pairs of phase inputs per Weyl label by their exponent difference modulo five. The counts in residues 1–4 agreed at each label, so the difference between the residue-0 and residue-1 counts equals `|25 A|²` by the fifth-root sum. That difference was 625 at the origin, 0 at the 24 zero-shift/nonzero-modulation labels, and 25 at all 600 nonzero-shift labels. The sum of squares was 765625, giving `49/625` exactly. D19 certifies the aggregate and the purity, rather than exposing the 24/600 pattern as a separate pointwise theorem.

No blocking issues. The universal `49/625` inequality remains unproved by this file.
