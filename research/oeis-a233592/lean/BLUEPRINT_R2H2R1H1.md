# Blueprint: proofs/oeis-a233592.R2.H2.R1.H1.lean

Target (board step `oeis-a233592.R2.H2.R1.H1`, 14 points), proving `OMA.R_oeis_a233592_R2_H2_R1.H1`:
```
theorem OMA.solution : OMA.R_oeis_a233592_R2_H2_R1.H1
-- H1 := ∀ q c u j m w : ℕ, Even q → 8 ≤ c → c ≤ q+1 → 2 ∣ c → (4 ∣ q → 4 ∣ c) → 2 ≤ u → Squarefree u →
--   c^2*u = q*(q+4) → 0 < j → j < c → ¬ c ∣ j*q → m^2 < j^2*u → j^2*u < (m+1)^2 →
--   c*m+w = j*(q+2) → j < w → w < 2*j → w ≤ c+1 → ∀ i : ℕ, r (j^2*u) i ^ 2 ≠ (q:ℝ) * (r (j^2*u) i + 1)
```
The file must start with `import OMAReductions.R_oeis_a233592_R2_H2_R1` (that module imports R2, which provides
namespace `Sykora` with nonsquare, first_digit, orbit, explicit_two, periodic_fixed, fixed_quad, digit_pos,
digit_mono, and namespace `SykoraTerminal` with terminal_field, square_ratio, reduced_squarefree_terminal).
R1 is NOT importable (its `Sykora` namespace duplicates R2's). Any R1 lemma needed (four_to_two, two_iff and their
dependencies) must be COPIED into a fresh namespace (e.g. `namespace A233592Step`), with a comment line
`-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a233592.R1.lean` (copying with a
Source line is allowed by join.txt). Inside copied code, references to Sykora.X that exist in R2 can stay (R2 reproduces
R1's statements verbatim); R1-only lemmas must be copied too. The local copy of R1 is
research/oeis-a233592/upstream/oeis-a233592.R1.lean.

Lint rules (tools/lint.py): no `sorry`, no `axiom`, no `native_decide`, no `#` commands in the final file, no
`attribute` command, **no double-quote characters at all**, no `set_option ... in` tricks that change trust. Only
standard axioms (propext, Classical.choice, Quot.sound).

## Math (all elementary; k := j^2*u, x_i := r k i, b_i := b k i)
0. k ≥ 1 and k is not a square (u ≥ 2 squarefree, j > 0: if j^2 u = s^2 then u is a square, and squarefree ⇒ u = 1).
   b_0 = m (m^2 < k < (m+1)^2; see `Sykora.first_digit` with d = k - m^2, or directly by Int.floor_eq_iff).
   q ≥ 7 (8 ≤ c ≤ q+1).
1. Suppose some i has x_i^2 = q (x_i + 1). Let N := Nat.find (minimal such index).
   Let α := x_N. Then α > 0 (orbit), q < α < q+1 (from α^2 = qα + q), floor α = q, and x_{N+1} = q/(α - q) = α.
   By induction x_n = α and b_n = q for all n ≥ N.
   Set ε := q + 1 - α. Then (α+1) ε = 1, so 0 < ε and q ε < 1.
2. Conjugate sequence (avoids Galois conjugation): y : ℕ → ℝ, y 0 = √k, y (n+1) = b_n / (b_n + y n).
   (a) y n > 0 for all n; y n < 1 for n ≥ 1; y 1 < 1/2 (since b_0 = m < √k); y n > 1/2 for n ≥ 2.
   (b) Invariant: ∃ A B C : ℤ, 0 < A ∧ A x_n^2 = B x_n + C ∧ A (y n)^2 = -B (y n) + C.
       Base (1, 0, k). Step with w = b_n: (A', B', C') = (B w + C - A w^2, w (2 A w - B), A w^2).
       A' > 0 exactly as in R1's private lemma `discriminant` (copy it). The x-equation is R1's computation.
       The y-equation: multiply by (w + y)^2; it reduces to w^2 (C - B y - A y^2) = 0.
3. At n = N: A α^2 = B α + C and α^2 = q α + q, α irrational (orbit) ⇒ B = A q and C = A q (as in
   SykoraTerminal.terminal_field). Hence y_N^2 + q y_N = q. Since (y - (α - q)) (y + α) = y^2 + q y - q and
   y_N + α > 0: y_N = α - q = 1 - ε.
4. Case N ≥ 5. Put t = b_{N-1}, U = b_{N-2}, V = b_{N-3}.
   - t < q: t ≤ q by monotonicity. If t = q then x_N = q/(x_{N-1} - q) = α gives x_{N-1} = q + q/α, and
     q/α = α - q, so x_{N-1} = α satisfies the equation, contradicting minimality.
   - From y_N = t/(t + y_{N-1}): y_{N-1} = t ε/(1 - ε).
   - y_{N-2} = V/(V + y_{N-3}) < V/(V + 1/2) ≤ U/(U + 1/2) because y_{N-3} > 1/2 (N - 3 ≥ 2) and V ≤ U.
   - y_{N-1} = U/(U + y_{N-2}) > U/(U + U/(U+1/2)) = (U + 1/2)/(U + 3/2).
     Combined with y_{N-1} = t ε/(1-ε): U + 1/2 < y_{N-1}/(1 - y_{N-1}) = t/(α - t).
   - α - t ≥ α - q + 1 = 2 - ε and t ≤ q - 1, so t/(α - t) ≤ (q-1)/(2-ε) < q/2 (as q ε < 2).
     Hence U + 1/2 < q/2. Since q is even and U an integer, U ≤ q/2 - 1.
   - b_1 ≤ U (monotone, 1 ≤ N-2), so x_1 < b_1 + 1 ≤ q/2.
   - S := 2α - q > 0 satisfies S^2 = q(q+4) = c^2 u, so S = c √u and √k = j √u = (j/c) S.
     √k - m = (j S - c m)/c = (w - 2 j ε)/c (use c m + w = j(q+2), S = q + 2 - 2ε). It is positive.
     x_1 = m/(√k - m) = c m/(w - 2 j ε). Now c m = j(q+2) - w > j q (as w < 2j) and 0 < w - 2 j ε < 2 j,
     so x_1 > j q/(2 j) = q/2. Contradiction.
5. Case N ≤ 4. The digits are constant (= q) from index 4, so they are periodic from 4. R1's `four_to_two` (copy it with
   its dependencies) gives ∀ i ≥ 2, b(i+1) = b i, hence periodic from 2. R1's `two_iff` (copy) with d := k - m^2
   (0 < d ≤ 2m) gives d ∣ 2 m^2. `Sykora.explicit_two` gives b_i = 2 J for i ≥ 2 where d J = 2 m^2. The digit at
   index max N 2 is q, so q = 2J, so q d = 4 m^2, so k q = m^2 (q + 4). Then j^2 u q^2 = m^2 q (q+4) = m^2 c^2 u, so
   j q = m c and c ∣ j q. Contradiction.
   (Alternative for N ≤ 4 without two_iff: periodicity from 2 gives x_2 = α via Sykora.periodic_fixed and fixed_quad,
   so N ≤ 2. Then compute directly. Use whichever is shorter.)

All numeric claims were checked by the referee (rounds/r01/A-escape/referee_v1.md). The math is from round 1, track A-escape
(gpt-6.3-astra), accepted by a claude-opus-5.5 referee.
