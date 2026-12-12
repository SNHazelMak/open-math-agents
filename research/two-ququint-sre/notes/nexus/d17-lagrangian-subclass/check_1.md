# D17 independent Lean check

**Verdict:** Compiles; standard axioms only; faithful to the specification. The global Lean-certified lower bound remains **`1/13`**. Both subclass theorems compile with the exact conclusion `49/625 ≤ P psi` and the extra hypotheses listed below.

## Reproduction and trust

- Ran `lake env lean <absolute path to d17-lagrangian-subclass.lean>` from `C:\Users\hazelmak\.oma-shared\formal-conjectures` on the original file, using Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). It exited with code 0 and no warnings or errors. Neither Lean source was edited.
- The source scan found no `sorry`, `admit`, `sorryAx`, `native_decide`, or `axiom` declaration. The existing `#print axioms` commands cover all main results; no scratch copy was needed.
- All 13 reports returned exactly `[propext, Classical.choice, Quot.sound]`: `P_ge_one_thirteenth`, `one_thirteenth_lt`, `sum_normSq_A`, `orth`, `weyl_phase_eq_dot`, `sum_A_zero_line`, `s_ge`, `P_ge_g`, `conj_of_extreme_collision`, `sum_A_dual_line`, `sHat_ge`, `P_ge_g_dual`, and `conj_of_extreme_dual_collision`.
- D17 lines 1–238 are an exact text prefix match to D16 after normalizing newlines. D16 uses mixed CRLF/LF and D17 uses LF, so the copy is not byte-identical; the declarations and proofs are unchanged.

## Specification and proof audit

| D17 lines | Check |
| --- | --- |
| 9–23 | Specific Mathlib imports; `V` is `ZMod 5 × ZMod 5`, so `psi : V → ℂ` assigns an unrestricted complex amplitude to each of 25 outcomes. The coercion of `Real.pi` is into `ℂ`; `omega` is exactly $\exp(2\pi i/5)$. |
| 25–28 | `A` is the overlap for the specified Weyl action: it weights the input amplitude at $x$ by the positive phase $\omega^{v\cdot x}$ and contracts it with the conjugate of the output amplitude at $x+u$. `starRingEnd ℂ` is complex conjugation. `x + u` uses componentwise modular addition. The natural exponent from `.val` is legitimate, not an integer-index substitution: `weyl_phase_eq_dot` proves equality with the exponent from the modular dot product. `W` later names the phase, not a separate operator. |
| 30–39 | `P` includes all $25^2$ pairs, including the origin exactly once. Its scalar is real `1 / 25`, and `Complex.normSq z ^ 2` is $|z|^4$. `Normalized` demands the sum of squared moduli, not the sum of moduli or fourth powers, to equal one. `ConjectureStatement` is precisely the unconditional normalized-state purity question at real threshold `49 / 625`; it is a definition, not a proof. |
| 43–164 | Primitivity gives $\omega^5=1$ and reduction of exponents modulo five. Conjugation sends $\omega$ to $\omega^{-1}=\omega^4$. The nontrivial one-coordinate character sums vanish by translation, and the coordinate product yields `orth` with value 25 at equal indices and zero otherwise. `parseval` uses this orthogonality for the specified phase. |
| 166–230 | `A_eq` just rearranges complex factors. Parseval and translation bijectivity give the total $\sum_{u,v}|A(u,v)|^2=25(\sum_x|\psi(x)|^2)^2$. Normalization gives `A psi 0 0 = 1`. `P_ge_one_thirteenth` uses these two facts and nonnegative real squares centered at $1/26$ to prove `1/13 ≤ P psi` for every normalized state. The strict comparison `1/13 < 49/625` is also proved. |
| 245–279 | `s` is $\sum_x|\psi(x)|^4$, the collision probability of the computational-basis outcomes. Setting $u=0$ in `A_eq` and using D16 `parseval` (which uses `orth`) proves the unnormalized identity `sum_A_zero_line`: $\sum_v|A(0,v)|^2=25s$. `sum_sq_ge` expands a sum of nonnegative squares; taking the center to be $1/25$ and using the 25-outcome normalization proves `s_ge`. |
| 281–334 | `block_bound` splits off `(0,0)`, erases zero from the $u=0$ slice to get 24 labels, and takes `(univ.erase 0) ×ˢ univ` to get 600 labels with $u\ne0$. For $a(u,v)=|A(u,v)|^2$ the two block sums are $25s-1$ and $25-25s$; each block is centered at its own mean. With the origin contribution 1, `P_ge_g` proves exactly $P\ge g(s)$ with $g(t)=\frac1{25}(1+(25t-1)^2/24+(25-25t)^2/600)$. |
| 336–343 | `conj_of_extreme_collision` quantifies over arbitrary `psi : V → ℂ` with `Normalized psi` and **requires** `s psi = 1 / 25 ∨ 37 / 325 ≤ s psi`; the conclusion is exactly `(49 : ℝ) / 625 ≤ P psi`. The product $(s-1/25)(s-37/325)$ is nonnegative under precisely the cases used in the proof. Independently expanding $g$ gives $g(t)-49/625=(13/12)(t-1/25)(t-37/325)$ and $g(t)-1/13=(13/12)(t-1/13)^2$. Both endpoints are included and the minimum is $1/13$ at $t=1/13$. |
| 348–405 | `psiHat` uses the conjugated phase and the unitary factor $1/5=1/\sqrt{25}$; `sHat` sums its fourth powers of moduli. Expanding the transformed squared moduli, multiplying by $W(k,u)$ and using `orth` enforces $y=z+u$, giving $\overline{A(u,0)}$, not $A(u,0)$. At $u=0$, this also gives Fourier normalization for a normalized input. |
| 407–457 | The conjugate in `dual_key` preserves `normSq`, so Parseval yields $\sum_u|A(u,0)|^2=25\widehat s$. Keeping the identity term gives `sHat_ge`; transposing the indices reuses the same 24/600 split for `P_ge_g_dual`. `conj_of_extreme_dual_collision` has the same conclusion and thresholds as the computational theorem, with `sHat` in place of `s`. |

## Scope

No blocking issues. The two subclass results apply when either of these two basis collisions is exactly $1/25$ or at least $37/325$. A counterexample to the global target would thus need **both** collisions in $(1/25,37/325)$. D17 does not exclude that interval, prove a statement for arbitrary Lagrangians, or prove the global `ConjectureStatement`.
