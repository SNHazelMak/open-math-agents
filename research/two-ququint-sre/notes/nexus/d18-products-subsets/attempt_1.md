# d18 products and subsets: attempt 1 (prover)

File: `lean/d18-products-subsets.lean` (732 lines). Its first 468 lines are a byte-identical copy of
`lean/d17-lagrangian-subclass.lean`, which is unmodified (SHA256 B19CDD7C…2F8F2D). The d18
section is appended after it. The file uses the same two imports
(`Mathlib.RingTheory.RootsOfUnity.Complex` and `Mathlib.Tactic.LinearCombination`).

## Compile
`cd C:\Users\hazelmak\.oma-shared\formal-conjectures; lake env lean <abs path>`: no errors and no
warnings in 29 s (warm). `grep sorry|native_decide|axiom` finds nothing.

## Proved (sorry-free)
(A) Product states. New definitions: `prod phi chi x = phi x.1 * chi x.2`,
`A1 f a b = Σ_y conj(f(y+a)) ω^{b.val·y.val} f y` and
`P1 f = (1/5) Σ_{a,b} normSq(A1 f a b)²`. These match the task statement exactly.
- `A_prod`: A (prod φ χ) u v = A1 φ u.1 v.1 · A1 χ u.2 v.2.
- `P_prod`: P (prod φ χ) = P1 φ · P1 χ.
- `sum_normSq_prod`, `prod_normalized`: the norm² of prod φ χ is the product of the norms², so
  normalized φ and χ give a `Normalized` product.
- `orth1`, `parseval1` and `sum_normSq_A1`: Σ_{a,b} |A1|² = 5 (Σ|f|²)². `A1_zero_zero` gives A1 f 0 0 = 1.
- `P1_ge_one_third`: for normalized f, 1/3 ≤ P1 f. This applies Cauchy–Schwarz (`sum_sq_ge`, c = 1/6)
  over the 24 nonzero labels.
- `P_prod_ge_one_ninth`: for normalized φ and χ, 1/9 ≤ P (prod φ χ).
- **`conj_of_product`**: for normalized φ and χ, 49/625 ≤ P (prod φ χ).

(B) General subset bound. New definition: `T psi S = Σ_{z∈S} normSq(A psi z.1 z.2)`.
- `subset_block_bound` (generic): splits the labels into {0}, S∖{0} (24 labels) and Sᶜ (600 labels).
- **`P_ge_subset`**: for normalized ψ, any S : Finset (V×V) with 0 ∈ S and |S| = 25 gives
  (1/25)(1 + (T−1)²/24 + (25−T)²/600) ≤ P ψ.
- **`conj_of_extreme_subset`**: (T ≤ 1 ∨ 37/13 ≤ T) → 49/625 ≤ P ψ. The proof uses
  g(T) − 49/625 = (T−1)(13T−37)/7500.

## Not proved
- ConjectureStatement is still OPEN. Every result here is a subclass result, so the global
  Lean-certified bound stays L = 1/13.
- Subclass results: product states, and every state with some 25-label set S ∋ 0 (not
  necessarily a Lagrangian) of extreme mass. Products are a measure-zero set. The subset bound is
  still a frame-type bound: a SIC-like state has |A|² = 1/26 off the origin, so T = 1 + 24/26 = 25/13 ≈ 1.92,
  which lies in (1, 37/13) for every S. The bound therefore does not apply to it.

## #print axioms (all 22 main results, d16 + d17 + d18)
Every theorem prints `[propext, Classical.choice, Quot.sound]`. The new d18 results are:
A_prod, P_prod, prod_normalized, sum_normSq_A1, P1_ge_one_third, P_prod_ge_one_ninth,
conj_of_product, P_ge_subset and conj_of_extreme_subset.
