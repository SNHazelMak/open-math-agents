# leaf_O4_strictEven_partialLarge — YES search

No witness. Best official score 74.29 (`cand_2.g`). Both scored groups have order 8192, Case 2 quotients `P/M ≅ C4`, `P/N ≅ C2²`, `MN = P`, `d(P) = 5`, class 3.

## Shape

Plane Case 2 forces `[x,y] = 1` with `M = ⟨x,y,D⟩`, `M/D ≅ C2²`, and `N = ⟨t,D⟩`, `N/D ≅ C4`, so `v = t² ∉ D`. The three squares `x²`, `y²`, `(xy)² = x²y²` are then a Klein four: an order-3 cycle of the exterior involutions cannot send all three squares to one involution. A single fixed central value for `[a,t]` is likewise incompatible with a cycled commutator module, because bilinearity gives `[ab,t] = [a,t][b,t]` and two equal order-2 values multiply to 1.

Two pc shapes were consistent at order 8192:

1. Commutators of `t` land in the centre (action of `N/D` on `D` has exponent 2). Then `v ∈ Z(N) \ M`.
2. `x²` and `t²` sit above the module, so both act with order 4. Centres and derived orders can agree; abelianization rank and `Ω₁` do not.

Split `σ`-symmetric abelian kernels (earlier L4b probes, not re-run) keep equal coinvariant ranks, hence `rank(M^ab) = rank(N^ab) + 1`.

## Candidates

### cand_1.g — score 64.64

`Case2 |P|=8192 d=5 MNmatch=0.6429 Gmatch=0.5714`.

Klein generators move two module elements into the centre. Intended kernels: abelian invariants, derived subgroup `[2,2]`, exponent 4, class 2 and rank agree, but `|Z(N)| = 2|Z(M)| = 256`. All 36 attempts to let `v` move `D` were non-confluent. Official score is pulled down by centre, upper/lower central series and class sizes. Not a branch witness (`|M'| = 4` on the intended kernels, and centres differ).

### cand_2.g — score 74.29 (best)

`Case2 |P|=8192 d=5 MNmatch=0.7857 Gmatch=0.6429`.

`x²` and `t²` are early pc generators; `t` and `x` act with order 4; `y` moves the `t`-module by one central involution; `v² = 1`. Intended kernels agree on derived order 8, centre order 32, exponent 4 and class 3, and disagree on

- abelianization `[2,2,2,2,4,4]` vs `[2,2,2,2,2,2,4]`
- rank 6 vs 7
- `|Ω₁|` 512 vs 1024
- Frattini, Agemo, `C(G')`, class sizes

The evaluator's best pair (11/14) is better than this intended pair (7/14), so some other Case-2 kernels inside the same group match more invariants. The three intended overgroups still split: pairwise invariant matches 9/14, 6/14, 3/14, because `x` and `y` do not act equivalently. One further central commutator never reduced the cheap distance below 3 (36 confluent checks).

## NO-side lemma (exponent-2 action)

**Lemma.** Suppose `N = ⟨t⟩ D` with `N/D ≅ C4`, `v = t² ∉ D`, and `[D,t] ≤ Z(N)` of exponent dividing 2. Then `v ∈ Z(N) \ M` whenever `M ∩ N = D`. If also `Z(M) = Z(N) ∩ D`, then `|Z(N)| = 2|Z(M)|`, so `M ≇ N`.

**Sketch.** For `d ∈ D`, `[d,v] = [d,t²] = [d,t]² = 1`, and `t` centralizes `t²`. Thus `v` centralizes `⟨t,D⟩ = N`. It does not lie in `D`, hence not in `M`. The index-2 extension `Z(N) = ⟨v⟩(Z(N) ∩ D)` is then strictly larger than `Z(M)`.

This is exactly the closed index-2 action layer in the L4b draft (`[S:U] = 2`), seen here as a centre obstruction rather than a Frattini-involution count. It does not close the open row, where the action of `t` on `D` has order 4 (cand_2): there `v ∉ Z(N)` and the centres can agree, but every confluent mutation still had `rank(N) = rank(M) + 1` and `|Ω₁(N)| = 2|Ω₁(M)|`. That gap is a construction obstruction for this pc shape, not yet a branch-wide lemma.
