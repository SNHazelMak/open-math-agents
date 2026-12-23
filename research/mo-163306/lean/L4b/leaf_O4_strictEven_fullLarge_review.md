# Review: `leaf_O4_strictEven_fullLarge` (L4b draft)

Draft: `lean/L4b/leaf_O4_strictEven_fullLarge_draft.md`
GAP script: `lean/L4b/leaf_O4_strictEven_fullLarge_check.g`
Leaf (Skeleton.lean ≈ l.11351): `2a = e`, `16 ≤ e`, **`4 ≤ k`**.

## Verdict: MAJOR. The leaf is not closed; only the `k = 4` part is proved.

Every closure in the draft is titled and argued for **`k = 4`**. These are §2 "Closure: k=4 and [T_0,L]⊄U", §3, §4 and §5. The leaf allows every `k ≥ 4`, and nothing in the draft treats `k ≥ 8` (k = 8, 16, …).

- The draft's starting identification `T_0 = S_M = U B²[B,M]`, with `A = T_0/U ≅ C2²` (§2: "For k=4, L3 §§3, 7, 8 give …"), comes from L3 §8.
- L3 §8 is only available for `k ≤ 4`.
- §4 and §5 also use the 2-dimensional coordinates `p, q` on `T_0/U` and a two-element basis `g, h` of `A`. These make sense only when `|A| = k = 4`.
- Neither the draft nor CONTEXT.md contains an argument that rules out `k ≥ 8` in this leaf.

The draft never declares a split, so it does not close the leaf as stated.

As a split, the `k = 4` sub-branch is proved (see below). The remaining open piece is

* **`fullLarge, k ≥ 8`**: `2a = e ≥ 16`, `k ≥ 8` (n = 1, j = 2, full product).

## Mechanical screen

I re-ran the script (GAP 4.16.1, CPU 244 s). Every `Assert` passed. Output (`L4b/leaf_O4_strictEven_fullLarge_review_check.out`):

```
rank test [raw, doubles, allowed] [ 61440, 4924, 28 ]
moving plane [inversion, fourth terms] [ 0, [ 2, 1, 2 ] ]
moving plane [inversion, fourth terms] [ 1, [ 2, 1, 2 ] ]
weak direction [squares, involution commutators] [ [ 2, 2, 2 ], [ 1, 2, 1 ] ]
recovery [mode, order, good] [ 0, 32, 16 ]   (also mode 1: 32,16; mode 2: 64,8)
small through 32 [ 3564, 120, 15501, 385, 15501, 0, 15501, 1428, 15501, 0 ]
small cap reached at [ 64, 203 ] counts [ 6580, 342, 26548, 988, 26542, 64, 26540, 2714, 26540, 12 ]
```

- FLBits reproduces the §3.1 case table (4): of 4924 doubled assignments, 28 are allowed.
- FLFourth: the §2 moving-plane fourth terms behave as claimed.
- FLWeak: the §4.2 involution and square behaviour holds.
- FLRecover: the §3.3 rule recovers the intended subgroup.
- FLSmall:
  - The adjoining identities for γ3, γ4, Φ and the derived subgroup hold on all small groups tested. This covers orders 16 and 32 and every 7th group of order 64, until the 240 s cap was reached at SmallGroup(64,203).
  - The non-vacuous branches are exercised. Counters 6 and 10 are nonzero at order 64.

These are local models only. None of them is a witness, and none touches the `k ≥ 8` gap.

## Citation audit

The draft cites only the following:
- the accepted L2 O4 setup;
- L3 `leaf_O4_strictEven_draft.md` §§1–5, 7–8, all accepted in `L3/leaf_O4_strictEven_review.md`;
- the descent convention from CONTEXT.md;
- standard group theory (the three-subgroup lemma and Frattini/commutator calculus).

It explicitly avoids the unreviewed L3 §9. No item from the CONTEXT.md do-not-cite lists is used.

## Step-by-step check (k = 4)

**§1 Setup and observation (1): correct.**
- The CD-pair consequences are all correct: `C_P(B)=H`, `[B,C]≤U`, `2B≤T_0`, `[B,P]≤T`, and the fixed-index bounds.
- If (1) holds, then `f(C_0) ≤ FJ`. The argument is correct: from `C² ≤ R[C_0,F]` and `f(C²)≤WN'≤D`, an odd element of `f(C_0)` would have its square in `D`, which is impossible.
- `C_B(C_0) = T_0` follows from the index equality `[B:T_0] = 2[HC_0:H]`, so `p_* ∈ T_0`.

**§2 (moving plane, γ4 descent): correct.** I checked each of the following:
- `A ≅ C4`;
- `y ∈ R`;
- the character μ;
- `f(y) = z`;
- `[G_{b0},J,J,J] = [N,J,J,J]`;
- `γ4(M) ≤ γ4(D)⟨y⟩ ≤ γ4(N)`;
- odd-lift control (`αS, βS ≤ ⟨y,z⟩`, and `βαb0`, `(t²−1)b0`, `α²b0 ∈ S`);
- `K ≤ N' ≤ D`.

**§3.1–3.4: correct.**
- **§3.1.** I hand-checked the case table (4) for t0 = 1 (both d ≠ y and d = y) and for t0 = 0. It gives `2r = 0`, `2q = y` and `Q' = Φ(Q)` of order 2. FLBits confirms it.
- **§3.2.** These all hold: `K = Φ(Φ(M)) = Φ(Φ(N)) ∋ y`, `K ≤ D`, and `[E_0,[J,N]] = 1`.
- **§3.3.** The rule `Y = Φ(N)J` is intrinsic on every line.
- **§3.4.**
  - In the case `[T_0,Φ(N)] ≤ ⟨y⟩`, the map `b ↦ D̄_b` factors through `B/T`, which gives the line choice and the squeeze (5).
  - In the other case, `z = d`, `Z = ⟨y,d⟩` and `f(Z) ≠ Z`. Then `D̄_b` is never the nontrivial element of `N̄'`, and `Φ(G) ≤ Φ(N)E_0⟨D_b⟩` holds on a `ker l` line.

**§4 (Q elementary): correct.**
- **The equations.** These follow from the vanishing square and commutator operators: `n_g ≠ 0`, `m_g = 0` with `ε = y`, `y = s0·ζ` with `δ = ζ`, form (6), and `ζ ∈ R`. In (6), `ζ ≠ z` holds by descent via `[C²,N]`.
- **§4.1.** The flat/moving dichotomy and (7) are correct.
- **§4.2.**
  - In the case `r = 0`, `[b,J] ≤ U` is central in `J`, so `ζ ∈ [N,J,J]`.
  - In the case `r ≠ 0`, either the double-Frattini descent applies, or `T ≤ ker l ∩ ker r`, giving `(t−1)T_0 ≤ U` and `t²` trivial on `T_0`.
  - The involution rule `[O([G,J]),J] = [O([N,J]),J]` is correct. A factor in `p+q+U` would force ζ to be a square in `[N,J] ≤ Φ(N)`, which is excluded in this case.
- **§4.3.**
  - The γ3 squeeze is correct.
  - The moving-case rule `[G'∩J,FJ] = K` is correct.
  - Flat case:
    - `z ∈ [C,N,N] ≤ [J,N,N]` holds because `C ≤ J`, and `ζ ∈ [N,J,J]`. So `[G,J,G] = [N,J,N]`.
    - The three-subgroup step is then legitimate.
    - `[T_0,N] ≤ K` follows, and so does `γ3(G) = K`.

**§5 / §5.1 (Q not elementary): correct, with expository slips.**
- The equations give `n_h = 0` and `y = ζ`. The rules `Φ([G,J]) = Φ([N,J])` and `Φ(Φ(M)) = Φ(Φ(N)) = K` hold.
- `Φ(D) ≤ J` holds: `D/L ≅ FJ/J ≅ Q_0⟨hX⟩`, which is elementary because `h² ∈ X` and `Q_0` is central.
- (8) holds.
- The line choice through `b ↦ D_bJN'` is correct.
- **§5.1.**
  - Without `g² ∈ X`, `t² ∈ J`, the extra action is excluded.
  - In the nonabelian case, `(t−1)T_0 ≤ U` leaves only `z = δ ∉ K` with `t² ∈ hXC`.
  - In the case `[T,t] ≤ T_0`, `T` centralizes `S_N = f(T_0) = WC²[C,N]`. The fixed subgroup `C_1W` has index `[C:C_1]/2 = 2a/k = 2[TJ:J]`, so the fixed-index bound gives `C_C(T) = C_1W` and hence `[C,N] ≤ C_1W`.
  - Then `Z_* = Z` and `[C,D_b] ≤ Z`, so transport gives `f(Z) = Z`, which yields common descent.
- **Minor slips (not substantive):**
  - The §5 heading says "T_0 not elementary", but the case it covers is "Q not elementary". With `y = 2q ≠ 0` the two are equivalent here.
  - "a ≥ 8 > k" is only true for k = 4. This is one more sign that the whole section is k = 4 specific.

## Required to close the leaf

The leaf needs one of two things:
- an argument that rules out `k ≥ 8` under the leaf hypotheses; or
- a closure of `2a = e ≥ 16`, `k ≥ 8`.

Note that §§2–5 cannot be reused directly for that case. They rest on L3 §8's identification `T_0 = S_M`, and on rank-2 coordinates on `T_0/U`, and neither is available when `k ≥ 8`. The Skeleton leaf should be split:
- `fullLarge k = 4`: closed by this draft, §§1–5;
- `fullLarge k ≥ 8`: OPEN.
