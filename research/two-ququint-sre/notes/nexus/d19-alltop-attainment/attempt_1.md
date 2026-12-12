# D19 attempt 1: attainment by the Alltop fiducial

**Status: compiles with no sorry, no new axioms and no `native_decide`.** File: `lean/d19-alltop-attainment.lean` (888 lines).
Lines 1–732 are a byte-identical copy of `d18-products-subsets.lean`, so the D16 definitions (V, omega, A, P,
Normalized, ConjectureStatement) are unchanged. The D19 section is appended after them.

## Numerical sanity check (Python, d16 conventions)
The fiducial is ψ(x) = (1/5)·ω^{(2(x₁³+6x₁x₂²) mod 5)}. The exponent is v.1.val·x.1.val + v.2.val·x.2.val, with conj on ψ(x+u).
Results: P = 0.0784000000000012. The off-origin |A| values are {0, 1/5}. Exact fibre-count check: c₀ − c₁ is 625 once,
25 for 600 labels and 0 for 24 labels; c₁ = c₂ everywhere; Σ(c₀−c₁)² = 765625. No adjustment to the cubic was needed.

## Proved (all `#print axioms` = [propext, Classical.choice, Quot.sound])
- `alltop` is defined exactly as specified. `alltop_normalized : Normalized alltop`.
- `A_alltop`: A alltop u v = (1/25)·Σ_x ω^{eA u v x}, with eA = 4·fA(x+u) + v·x + fA(x) in ZMod 5.
- `alltop_ac1_eq_ac2` (∀ u v, c₁ = c₂) and `alltop_sum_sq` (Σ_{u,v}(c₀−c₁)² = 765625) are proved by kernel
  `decide +kernel` over the fibre counts n_k = #{x : eA u v x = k}.
- `normSq_five`: |a+bω+cω²+dω³+eω⁴|² = c₀ − c₁ if c₁ = c₂. The proof uses `linear_combination` with ω⁵ = 1 and
  1+ω+…+ω⁴ = 0.
- `normSq_A_alltop`: |A alltop u v|² = (c₀ − c₁)/625.
- **`P_alltop : P alltop = 49 / 625`**
- **`conjecture_sharp : ∃ psi, Normalized psi ∧ P psi = 49 / 625`**

So the conjectured constant is attained, which is Lean-certified. This is not a lower bound: the inequality
P ≥ 49/625 is still open, and lean_L stays 1/13.

## Compile
`lake env lean` takes about 66 s warm. A cold first run took 237 s. The two kernel `decide`s cost about 37 s.
