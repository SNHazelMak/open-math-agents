# leaf O2 YES construction log

No witness. Best new score **68.92857142857143**, not 100.
Best candidate: `lean/L2/yes_leaf_O2/cand_1.g`.
Historical `cand_s8` (77.5) was not resubmitted.

## Forced shape

Branch: non-escaping `W = Omega_1 Z(N) <= D`, `(r,d) = (2,1)`,
`H_P` not `<= N`, and `H_P M < P`, so `H_P <= K = M Phi(P)`.
H5.6: `b = 2`, `m(P) = m(N)`, `H_{G_v} = H_P cap G_v`,
`[H_P : H_N] = [H_P : H_M] = 4`, CD extremes elementary.

- `P/D = C4 x C2^2`, `M/D = C2^2`, `N/D = C4`. Write `P/N = V = C2^2`
  with lines `v1, v2, v3`, and `t` a lift of the `C4` in `N/D`.
- `|W : R| = 4` with `R = Omega_1 Z(P)`. The Lean maximum makes each
  line fix a subspace of `W` of codimension at most 1; combined with
  `|W : R| = 4` and pairwise intersections equal to `R`, each line
  fixes a hyperplane. So `d = 1`: the image of `(v-1)` on `W` has
  order 2. The three images coincide in a single `<z> <= R`, and
  `[W, P] = <z>`. The `C3`-equivariant pairing on `W/R` is alternating,
  not a dot product: `v_i` kills its own axis and swaps the other two
  into `<z>`.
- Rank balance forced by `M ~= N`. `Phi(M) <= D` and `t^2` lies in
  `Phi(N)` but not in `D`, so
  `d(M) = 2 + dim(D / Phi(M))` and
  `d(N) = 1 + dim(D / (D cap Phi(N)))`.
  Isomorphism forces the `N`-side dimension to be exactly one larger.
  Squares `a^2, b^2, (ab)^2` lie in `Phi(M) cap D`; any one that misses
  `Phi(N)` widens the gap by a factor of 2 in the abelianization.
- A witness also needs `d(P) >= 3`, `d(N) >= 4`, `|N'| = |M'| >= 16`,
  class at least 3, faithful `P/N`-action on `N^ab`, `C_P(N) = Z(N)`,
  and `|P| >= 8192`.

## Candidate runs

1. `cand_1.g` — inversion-twist family, sigma-central quotient to
   order 16384
   (`PcGroupCode` of the `2^17` class-4 quotient of
   `u^{-1} a u = a^{-1} b^2`).
   Score **68.92857142857143**
   (`10 + 45*(5/14) + 45*(20/21)`):
   `Case2 |P|=16384 d=3 MNmatch=5/14 Gmatch=20/21`.
   Abelianization `M^ab = [2,8,8]`, `N^ab = [2,4,4,8]`.
   Module on the evaluator `N` (`N^ab = [2,4,4,8]`): `|W| = 64`,
   `|R| = 16` so `r = 2`, but each line has `|W : C_W(v)| = 4`, so
   `d = 2`. This candidate is **not in the O2 branch**.
2. `cand_2.g` — weak twist `u^{-1} a u = a b^2`, class 5, `|P| = 32768`.
   Rank match at `d = 3`, and `|M/M'| = 2 |N/N'|`.
   Score **19**: hard filter `d(N) < 4` (Aletheia r9 Thm 2).
3. `cand_3.g` — not evaluated. The inversion-twist class-4 quotient
   is `2^17` unless the last lower-central factor lands in
   `{8192, 16384}`; a `2^17` evaluation is outside the budget and
   already diagnosed (same abelianization gap as cand_1).
4. Screens, not submitted:
   - Pure-coordinate sigma quotients (both generators of `V` in `M`):
     always `d(N) >= d(M)+1`. Example R1 class 4, `|P| = 2^36`,
     `M^ab = [2^6, 8, 8]`, `N^ab = [2^6, 4, 4, 4]`.
   - Mixed r10 slicing plus the weak twist equalizes ranks only at
     `d = 3`, with a stable factor-of-2 gap
     (`|P| = 2048`: `[2,4,8]` vs `[2,2,8]`;
     `|P| = 4096`: `[4,4,8]` vs `[2,2,16]`).
   - Non-sigma extra relators on the twist family either collapse
     the group or preserve the factor-of-2 gap.
   - `a2b2` (s8 relators plus the twisted-sigma orbit of `a^2 b^{-2}`),
     class 4, `|P| = 131072`:
     `M^ab = [2,2,4,4]`, `N^ab = [2,2,2,2,4]`,
     `|M'| = |N'| = 512`, `d(M) = 4`, `d(N) = 5`.
     This is exactly the historical `cand_s8` gap, already present
     before the reduction to 8192. Not resubmitted.

## Structural lesson

1. `(r,d) = (2,1)` forces an alternating line action: each line of
   `P/N` moves `W` by exactly one dimension, into a common `<z>`.
2. Sigma-symmetric extensions that score well produce `d = 2`
   (cand_1: each line has `|W : C_W(v)| = 4`), so they miss the branch.
3. `M ~= N` forces `dim(D/(D cap Phi(N))) = dim(D/Phi(M))+1`; every
   pure-coordinate quotient overshoots this by at least one.
4. The constructions that meet the rank count do it only at `d(P) = 3`,
   which the evaluator rejects, and they keep `|M/M'| = 2|N/N'|`.
5. The s8 gap `[2,2,4,4]` vs `[2,2,2,2,4]` is already the unreduced
   `2^17` p-quotient, not an artifact of cutting down to 8192.

## NO-side lemmas

- **Frattini rank balance.** In any Case-2 group with `P/D = C4 x C2^2`,
  `Phi(M) <= D` and a generator `t` of `N/D` has `t^2 in Phi(N) \ D`.
  Hence `d(M) = 2 + dim(D/Phi(M))` and
  `d(N) = 1 + dim(D/(D cap Phi(N)))`.
  Sketch: `M/Phi(M)` is spanned by the two `M/D` generators plus a
  basis of `D/Phi(M)`; `N/Phi(N)` is spanned by `t Phi(N)` plus a
  basis of `D/(D cap Phi(N))`, and `t^2` is dependent. An isomorphism
  `M ~= N` therefore requires the `N`-side dimension to be exactly one
  larger. Squares of the `V`-lifts lie in `Phi(M) cap D`; one that is
  outside `Phi(N)` increases `dim(D/(D cap Phi(N)))` and forces
  `d(N) >= d(M)+1`. This is what every pure-coordinate sigma quotient
  did. Not yet a contradiction: a mixed slicing can in principle hit
  the equality. None tested here did so with `d(N) >= 4`.
- **Observed gap stability (not a proof).** In the inversion-twist
  family every sigma-invariant central quotient kept
  `M^ab = [2,8,8]` and `N^ab = [2,4,4,8]`. In the s8/`a2b2` family the
  gap `[2,2,4,4]` vs `[2,2,2,2,4]` is already present at order `2^17`
  and survives the reduction to 8192. Non-sigma extra relators either
  collapsed the group or kept a factor-of-2 gap. This is evidence that
  the obstruction lives in `N/N'` versus `M/M'`, above the centre, but
  it is not a completed descent.
