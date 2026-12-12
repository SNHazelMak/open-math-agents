# d17 Lagrangian subclass: attempt 1 (prover)

File: `lean/d17-lagrangian-subclass.lean` (468 lines). It is a verbatim copy of
`lean/d16-formal-base.lean` (unmodified; V, omega, A, P, Normalized and
ConjectureStatement are unchanged) with a d17 section appended. It uses the same two imports
(`Mathlib.RingTheory.RootsOfUnity.Complex` and `Mathlib.Tactic.LinearCombination`).

## Compile
`cd C:\Users\hazelmak\.oma-shared\formal-conjectures; lake env lean <abs path>`: no errors,
no warnings. It took 28 s warm. The first cold run took 204 s.
`grep sorry|native_decide|axiom`: none.

## Proved (sorry-free)
New definitions: `s ψ = Σ_x |ψ(x)|⁴`, `psiHat ψ k = (1/5) Σ_x conj(ω^{k·x}) ψ(x)` and
`sHat ψ = Σ_k |ψ̂(k)|⁴`.
- `sum_A_zero_line`: Σ_v |A(0,v)|² = 25·s. This is Parseval via d16 `parseval`/`orth`.
- `s_ge`: normalized → 1/25 ≤ s.
- `block_bound` (generic): if a(0,0)=1, Σ_v a(0,v)=25t and Σ a = 25, then
  Σ a² ≥ 1 + (25t−1)²/24 + (25−25t)²/600. The proof splits the labels into (0,0), the 24 labels
  with u=0, v≠0, and the 600 labels with u≠0, then applies Σf² ≥ 2cΣf − |S|c² to each block.
- `P_ge_g`: normalized → (1/25)(1 + (25s−1)²/24 + (25−25s)²/600) ≤ P ψ.
- **`conj_of_extreme_collision`**: normalized → (s = 1/25 ∨ 37/325 ≤ s) → 49/625 ≤ P ψ.
  This uses g(s) − 49/625 = (13/12)(s−1/25)(s−37/325).
- Fourier dual (v = 0): `dual_key` shows Σ_k |ψ̂(k)|² ω^{k·u} = conj A(u,0).
  `sum_A_dual_line` shows Σ_u |A(u,0)|² = 25·ŝ. The file also proves `sHat_ge` (1/25 ≤ ŝ),
  `P_ge_g_dual` and **`conj_of_extreme_dual_collision`**:
  (ŝ = 1/25 ∨ 37/325 ≤ ŝ) → 49/625 ≤ P ψ.

## Not proved
- ConjectureStatement (P ≥ 49/625 for all normalized ψ) is still OPEN. This is a subclass result
  only. The SIC-like regime s, ŝ ∈ (1/25, 37/325), which includes the vertex value 1/13, is not
  covered.
- The other 154 Lagrangians (out of 156) are not formalized. Each would need a Clifford/Weyl
  relabelling argument.
- The global Lean-certified bound stays L = 1/13.

## #print axioms (all main theorems)
```
sum_A_zero_line, s_ge, P_ge_g, conj_of_extreme_collision,
sum_A_dual_line, sHat_ge, P_ge_g_dual, conj_of_extreme_dual_collision,
(d16) P_ge_one_thirteenth, one_thirteenth_lt, sum_normSq_A, orth, weyl_phase_eq_dot:
  depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Iterations
1. Main chain (1)–(4): compiled on the first try.
2. Dual section: one error, a no-op `simp only [] at hb`. I removed it and the file compiled cleanly.
