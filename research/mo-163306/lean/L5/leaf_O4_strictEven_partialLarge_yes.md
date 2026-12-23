# leaf_O4_strictEven_partialLarge — YES search (L5)

No witness. Best official score this round: 41.07 (`cand_1.g`), below the L4b best 74.29. The round's value is a pair of forced obstructions that rule out the two most natural construction families.

## Shape tried

Branch Case 2 forces `P/D ≅ C4 × C2²` with `D = M ∩ N`, `M/D ≅ C2²`, `N/D ≅ C4`. Two ways to chase `G1 ≅ G2 ≅ G3` and `M ≅ N`:

1. An order-3 automorphism `σ` cycling the three involutions and fixing the `C4` generator (forces the three overgroups conjugate, hence `Gmatch = 1`).
2. A rank-matched split action on `(Z/8)³` with `d(M) = d(N)` arranged by hand.

Both are blocked, for independent reasons, before any isomorphism test.

## Candidates

### cand_1.g — score 41.07

`Case2 |P|=8192 d=5 MNmatch=0.2857 Gmatch=0.4048`.

`D = (Z/8)³`, `T = I+2A` (order 4, `≡ I mod 2`, `|im(T−I)| = 64`), `X, Y` order 2 commuting with `T` and killing exactly one coinvariant mod 2, so the predicted `d(M) = d(N) = 4`, `|M'| = |N'| = 64`. The evaluator confirms `d(P) = 5`. But `d(P) = 5 > 4 = d(N)` for the natural kernel, so Theorem 2 excludes that pair, and the best surviving pair matches only 4/14 invariants. Not a branch witness.

## NO-side lemmas

**Lemma A (split abelian rank 3 is impossible).** Let `P = D ⋊ Q` with `D` abelian, `dim D/2D = 3`, and `Q ≅ C4 × C2²`. Let `T, X, Y` be the actions of the `C4` and the two `C2` generators on `D`, and write `r_T`, `r_XY`, `r_all` for the `F2`-ranks of `im(T̄−I)`, `im(X̄−I)+im(Ȳ−I)` and their sum, on `D/2D`. Then

- `d(N) = 4 − r_T`, `d(M) = 5 − r_XY`, `d(P) = 6 − r_all`, with `N = D ⋊ ⟨t⟩`, `M = D ⋊ ⟨x,y⟩`.

The witness conditions `d(N) ≥ 4`, `d(P) ≤ d(N)` (Theorem 2) and `d(M) = d(N)` (since `M ≅ N`) force `r_T = 0`, hence `r_all = r_XY`, and then both `r_XY = 1` and `r_XY ≥ 2`. Contradiction. So no split extension of an abelian rank-3 group by `C4 × C2²` is a witness. (The formula for `d(P)` was checked against cand_1: predicted 5, evaluator returned 5.)

**Lemma B (order-3 symmetry forces trivial mod-2 action).** If such a split extension admits an automorphism `σ` of order 3 cycling the three coordinates of `D = (Z/2^k)³`, fixing `t` and cycling `x → y → xy`, then every complement element acts by a polynomial in `σ`. An invertible polynomial has odd scalar part, so acts as the identity on `D/2D`. Thus `r_T = r_XY = r_all = 0`, giving `d(P) = d(N) + 2`, violating Theorem 2 for every rank. Exhaustive for `k = 3`: the commutant of `σ` in `M_3(Z/8)` is the 512 polynomials; all 32 elements of order 4 are `≡ I mod 2`; and all 63 `σ`-cycled order-2 complements satisfy `|M'| ≤ 8`. So no `σ`-symmetric split abelian witness exists, and the symmetry cannot be used to force `G1 ≅ G2 ≅ G3` inside a split abelian kernel.

**Lemma C (non-split abelian, already in the L4b log).** If `D` is abelian and `t² ∈ D`, the action of `t` has order dividing 2 and `t² ∈ Z(N) \ M`; with `Z(M) = Z(N) ∩ D` this gives `|Z(N)| = 2|Z(M)|`, so `M ≇ N`.

## What survives

Combining A and C, an abelian rank-3 kernel is excluded whether or not the extension splits. A witness in this branch must have either a nonabelian `D`, or an abelian `D` of rank at least 4 (where the rank arithmetic of Lemma A no longer contradicts: `r_T = 1`, `r_XY = 2`, `r_all = 3` gives `d(M) = d(N) = d(P)`). The natural nonabelian candidate, the exponent-8 Heisenberg group (order 512), has no automorphism of order 3 (`Aut` order 32768, element orders in `{1,2,4,8,16}`), so the symmetry of Lemma B has no nonabelian home there either. `Q8³` has the order-3 cycling but `Aut(Q8) ≅ S4` has centralizers too small for a commuting `C4 × C2²` action.
