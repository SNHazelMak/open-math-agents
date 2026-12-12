# D16 formal base — independent checker 2

**Verdict:** Compiles; standard axioms only; faithful to the purity problem. `lean_L = 1/13`. The stronger `49/625` bound is stated, not proved.

## Reproduction and trust

I read the problem JSON, `LEARNINGS.md`, `notes/notebook.md`, and `notes/dead_ends.md`. I checked the current Lean source directly rather than relying on any previous attempt or audit.

I ran `lake env lean` on the absolute path of the original `research\two-ququint-sre\lean\d16-formal-base.lean` from `C:\Users\hazelmak\.oma-shared\formal-conjectures`. Lean 4.33.1 exited **0**, with no warnings or errors. SHA-256 of the checked source: `821CF5CCDE15C630229EA7F76AC92FD284F244DA75BD7E51236A380268DE5918`. I did not edit the original or the shared Lean environment.

The source already prints axioms for both main theorems; I did not need to add those commands. Direct compiler output:

```text
'TwoQuquint.P_ge_one_thirteenth' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.one_thirteenth_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.sum_normSq_A' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.orth' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoQuquint.weyl_phase_eq_dot' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The entire source contains no `sorry`, `admit`, `axiom` declaration, `sorryAx`, `native_decide`, kernel-disabling directive, or custom syntax/elaboration. The `by decide` at line 116 checks only `(5 : ZMod 5) = 0`; it is ordinary proof-producing `decide`. The recursive axiom reports independently rule out hidden placeholder, custom, or compiler-trust axioms in the proof chain.

As an additional check, I appended a separate encoding to a scratch copy in the worktree: it used `star`, a dot product computed in `ZMod 5`, explicit complex exponential and real prefactor, and literal norm powers 2 and 4. Lean checked equality of the submitted and scratch overlaps and purities, equivalence of the conjecture propositions, and the submitted `1/13` theorem restated in the scratch encoding. The scratch run exited **0** with `-DwarningAsError=true`; all four checks, as well as the extra axiom reports for `A`, `P`, `Normalized`, `ConjectureStatement`, `char_sum_1d`, `parseval`, and `A_zero_zero`, showed only `[propext, Classical.choice, Quot.sound]`. I removed the scratch copy.

## Source audit

| Source lines | Check |
| --- | --- |
| 1–8 | The header distinguishes the conjecture from the bound this file proves; the comments introduce no assumptions. |
| 9–20 | Two Mathlib imports; `noncomputable` permits mathematical definitions without executable code and adds no assumptions. `V` is precisely `ZMod 5 × ZMod 5`: 25 basis labels, with product addition coordinatewise mod 5. Each state is an unrestricted function `V → ℂ`, not a special family. |
| 22–23 | `omega` uses `Complex.exp` on the complex argument with **positive** sign, real $\pi$ cast to $\mathbb C$, imaginary unit `Complex.I`, and complex division by 5. |
| 25–28 | The overlap sums over all `x : V`. The translation is `x + u`, not `x - u`; `starRingEnd ℂ` conjugates the **translated** amplitude, not the unshifted one or the phase. The phase uses the two coordinate products with matching coordinates and multiplier `psi x`. This is the inner product with the action sending the basis vector at $x$ to $\omega^{v\cdot x}$ times the basis vector at $x+u$; a separate matrix definition is not needed for the prescribed overlap. |
| 30–36 | `P : ℝ` multiplies both complete sums (all 625 pairs, including the origin) by **real** $1/25$. `normSq` is the real squared modulus, so `normSq (A ...) ^ 2` is the fourth power of the modulus, not the fourth power of the complex overlap or the eighth power of its modulus. `Normalized` sums squared moduli, with no averaging, and equates the sum to 1. |
| 37–39 | `ConjectureStatement` is a proposition definition, not an axiom or proof. It quantifies over all `V → ℂ` and assumes exactly the normalization equation; the conclusion is $(49:\mathbb R)/625\le P(\psi)$. |
| 43–74 | The primitive fifth-root lemma justifies reduction of exponents mod 5, and equality after casting to `ZMod 5` implies equality of the powers. Complex conjugation gives $\overline{\omega}=\omega^{-1}=\omega^4$. `weyl_phase_eq_dot` explicitly verifies that the natural representative exponent gives the same phase as the dot product computed in `ZMod 5`. |
| 78–101 | The one-dimensional sum is 5 when the frequency is zero. Otherwise translation by 1 reindexes the sum and multiplies it by a nontrivial factor $\omega^{c.\mathrm{val}}$; primitivity forces the sum to vanish. |
| 103–131 | `W` is the scalar phase of the Weyl action, not the full operator. Multiplying the phase at `x` by the conjugate of the phase at `y` subtracts the exponents mod 5. The two character factors yield 25 precisely when both coordinate differences vanish, and zero otherwise. |
| 133–162 | Parseval expands a sum times its conjugate, interchanges the finite sums and uses character orthogonality to leave only the diagonal. It uses the unnormalized Fourier transform, hence the factor 25. |
| 166–193 | `A_eq` just regroups the commutative factors. `sum_normSq_A` uses Parseval for each shift and reindexes all shifts by translation to get $25(\sum_x|\psi(x)|^2)^2$ without a normalization hypothesis. `A_zero_zero` uses the identity shift and phase, and converts the real sum of squared moduli to the complex number 1 under normalization. |
| 197–228 | `P_ge_one_thirteenth` has exactly the requested universal statement, with no extra assumption, and proves it by the centered-square equivalent of the 624-term Cauchy–Schwarz step. It gets $\sum_{u,v}a(u,v)=25$ and $a(0,0)=1$ for $a=\operatorname{normSq}(A)$. The off-origin mean is $24/624=1/26$. Every centered square is nonnegative, so the sum of all 625 is at least the origin's centered square. Expanding yields $\sum a^2\ge(25/26)^2+50/26-625/26^2=25/13$; applying the real prefactor gives $P\ge 1/13$. |
| 230–238 | `one_thirteenth_lt` proves the strict comparison over $\mathbb R$. The gap is $12/8125>0$. Neither this comparison, the lower bound, nor the proposition definition asserts the conjecture or its negation. |

No blocking issues found. The verified scope is a global *lower bound*, not its optimality, attainment, or the conjectured entropy ceiling.
