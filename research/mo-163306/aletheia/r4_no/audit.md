# Round 4 NO — sceptic audit of review 2

**Model:** grok-4.7

**Scope.** Independent re-derivation of the three claims in `review_2.md` that future rounds will actually cite. Not a new attack on the open cases, and not a line-by-line replay of Lemmas 4–6 (they are unused once CE is empty). The full question is not solved.

**Claims audited**

1. The reviewer's further theorem: no witness whose kernels have class at most 2 and elementary abelian derived subgroups, of any order.
2. Theorem 8, Steps 0–4, and Corollary 9: the central elementary regime is impossible.
3. Proposition 11 and Corollary 12: the order-four elementary case is impossible under those kernel hypotheses.

**Verdict on these claims: minor.** All three are correct. Two sentences in the further theorem's section C omit a justification; both fill in and were spot-checked. Nothing certified is false.

## 1. Further theorem (load-bearing closure)

Assume a witness with `class(M) ≤ 2` and `M'` elementary abelian, and use Steps 0–4 with the corrected inclusion `J ≤ Z(P)` (review issue 1). Notation as in the review: `E_v = G_v ∩ K`, `W_v = F[D, u_v]`, `Q_v = γ_3(G_v)`.

**Setup, re-checked.** `G_v' = W_v⟨c_v⟩` and `Q_v = U_v⟨b_v⟩` are Step 4(c). `F ≤ Z(P)` is Step 3, so `[W_v, t] = U_v` and `[W_v, E_v] = 1`. For `d ∈ D`, class at most 2 and exponent dividing 2 give `[d², M] = [d, M]² = 1` and likewise for `N`, so `d²` centralizes `MN = P`. Thus `D^{(2)} ≤ Z(P)`. This does not use the false equality `Z(M) ∩ Z(N) = Z(P)`.

**A. `|Q_v| = 2` is impossible.** `Y_v = C_{G_v}(G_v')` is characteristic, so `|G_v : Y_v|` is an invariant. An odd element acts on `W_v` as `t` does, hence does not centralize `W_v` once `U_v ≠ 1`. Inside `E_v`, `[c_v, s] = [c_v, u_v] = 1` and `d ↦ [c_v, d]` has image `U_v`, so `Y_v = ⟨C_D(c_v), s, u_v⟩` and `|G_v : Y_v| = 2|U_v|`. Step 4(d) forces every `U_v ≠ 1`. If `|Q_v| = 2`, then `U_v = ⟨b_v⟩` and `μ(v)(d) = b_v^{f_v(d)}`. Additivity of `μ` and of `b`, with `b_v, b_w` independent, forces the three linear forms `f_v` to coincide, so `D_0 = C_D(c_v)` is independent of `v`. The same kernel count as Step 3, now on `A_* = B(D_0)`, forces `[A_*, u_v] ≤ ⟨b_v⟩`. Restricting to `A = B(D) ≤ A_*`, Step 0(b) makes the two actions off `y` agree, so `[A, M] = 1`. But `[A, t]` contains every `U_v = ⟨b_v⟩`, hence has order at least 4, so `|B(N)| = 2|A_0| < |A| ≤ |B(M)|`. Contradiction.

The count on `A_*` does not need `A_* ≤ Z(D)`: values lie in `H ≤ Z(M)`, so `a ↦ [a, u_v]` is still a homomorphism.

**B. The remaining case is `|Q_v| = 4`, with a common line.** `W_v` is intrinsic as the set of elements of `G_v'` whose conjugacy class has size at most 2: an element of the other coset `W_v c_v` has commutator image `Q_v` of order at least 4. Thus `U_v ≠ 1`, `E_v = C_{G_v}(W_v)` is characteristic, and the Step 4(d) count of `B(E_v)` forces `[A, M] = 1`, so `A ≤ B(M)` and `|A| ≤ 2|A_0|`. Since `[A, t]` contains every `U_v ≠ 1`, one gets `|A : A_0| = 2` and `U_v = [A, t] =: J_0` for every `v`, with `|J_0| = 2`, `b_v ∉ J_0`, and `Q_v = J_0 × ⟨b_v⟩`. Also `J_0 = [W_v, G_v]` is intrinsic, `J_0 ≤ D'`, and `J_0 ∩ b(V) = 1`.

The Frattini description `Φ(G_v) = D^{(2)} W_v⟨c_v, s⟩` is the standard generating-set formula `Φ = ⟨G', squares of generators⟩`; class 3 does not add extra generators. The exponents of `c_v` and `s` are well-defined: `c_v ∈ D^{(2)} W_v` would force `U_v = 1`, and `s ∉ D`. For `w` in that product, `[w, E_v]` is `1`, `J_0`, `⟨b_v⟩`, or `Q_v` according to the two exponents. So

`S_v = {w ∈ Φ(G_v) : |[w, E_v]| = 2, [w, E_v] ≠ J_0}`

is exactly the coset with `s`-exponent 1 and `c_v`-exponent 0, and every such `w` has `[w, E_v] = ⟨b_v⟩` and `C_{E_v}(w) = L := D × ⟨s⟩`. Any isomorphism `G_y → G_v` therefore preserves `L` and sends `b_y` to `b_v`.

**C. Transport.** `x = α(z)` is an involution of `E_v \ L`. Step 2(a) excludes `C(0, v)`, so `x = su` with `u ∈ C(0, v)` and `u² = b_v` (here `b_v` central is essential: `(su)² = u² b_v`). For `a ∈ C = B(T(D))`, `α^{-1}(a) = a's^e` because `α` preserves `B(T(L)) = C × ⟨s⟩`. Then `[a, u] = b_v^e`. If `e = 1`, `(au)² = 1` with `au ∈ C(0, v) \ {1}`, forbidden. So `u` centralizes `C`. With `z`, which centralizes `T(D)`, one gets `[a, M] = [a, D]`. Conjugation does not move `[a, d]`, because `D' ≤ H ≤ Z(M)`.

`c_v ∈ C`: involutions of `G_y` lie in `D ∪ sD ∪ zD ∪ szD`. If the `z`-exponent is 0, the `D`-component is an involution of `D`, hence is centralized by `z` (Step 2(a)); the review states `[d, z] = 1` here without this sentence. If the exponent is 1, direct expansion gives `[d, z] = d² b_y^e ∈ Z(P)`. Either way `[c_y, d] = [[d, z], t] = 1`, so `T(G_y)` centralizes `G_y'`. Isomorphism transports this, and each `c_v` is an involution of `D` centralizing `T(D)`, hence lies in `C`.

**D. The invariant separates `M` and `N`.** For `X'` elementary abelian,

`I(X) = Σ_{|ℓ|=2, ℓ ≤ X'} |{a ∈ B(T(X)) : [a, X] ≤ ℓ}|`.

`C_ℓ = {a ∈ C : [a, D] ≤ ℓ}` is a subgroup because `D` has class at most 2. Part C gives `I(M) ≥ Σ_{ℓ ≤ H} |C_ℓ|`. On `N`, `B(T(N)) = C × ⟨s⟩` and `s` is central, so the `ℓ`-summand is exactly `2|ker η_ℓ|` for `η_ℓ : C_ℓ → F/ℓ`, `a ↦ [a, t]ℓ`. This is a homomorphism because `F ≤ Z(P)`. For `ℓ ≠ J_0`, `A ≤ C_ℓ` and `[A, t] = J_0 ≰ ℓ`, so the image has order at least 2 and the summand is at most `|C_ℓ|`. For `ℓ = J_0`, each `c_v` lies in `C_ℓ` and the images `b_v J_0` generate a group of order 4 because `b(V) ∩ J_0 = 1`, so that summand is at most `|C_ℓ|/2`.

The two baseline sums of `|C_ℓ|` agree. `D' ≤ H ∩ F`, so the lines of `D'` contribute identically. Every other line meets `D'` trivially, and `[a, D] ≤ D'` for all `a ∈ C`, so `C_ℓ = A` off `D'`. Equal orders `|H| = |F|` give equally many such lines. Lines of `H ∩ F` that are not in `D'` need not be matched pairwise; they only need the same cardinality and the same value `|A|`. Thus `I(N) < Σ |C_ℓ| = Σ |C_ℓ| ≤ I(M)`.

This uses Steps 0–4 only. It does not use Proposition 11 or the order-four bound. It covers `|M'| = 4` and `|M'| ≥ 8` equally. Higher class, and derived subgroups that are not elementary abelian, stay open.

## 2. Theorem 8, Steps 0–4, and Corollary 9

**Step 0.** `H` and `F` are characteristic in the normal subgroups `M` and `N`, hence normal in `P`, and both lie in `D`. Class at most 2 puts them in the centres of `M` and `N`, so `R = HF` is elementary abelian and central in `D`. The review's issue 1 is real: `P = MN` gives `Z(M) ∩ Z(N) ≤ Z(P)`, not equality. The witness argument only needs `J ≤ Z(P)`, which holds because `J` centralizes both factors. The commutator containments `[H, N] ≤ J` and `[F, M] ≤ J` are the usual three-subgroup containments in normal subgroups, and give `[R, P] ≤ J`. Step 0(b) is the class-2 collection formula on `Z(D)`.

**Step 1.** `[K', K] ≤ J ≤ Z(P)` and `exp R | 2` make `x ↦ x^4` a homomorphism on `K` with abelian image: `[a², b] ∈ J`, hence `[a², b²] = 1` and `[a², K'] = 1`, and fourth powers of products multiply. So `{x ∈ K : x^{2^k} = 1}` is a subgroup for `k ≥ 2`. If the minimal order outside `N` were at least 4, the set `E` of round 1 would be that subgroup, contradicting Proposition 8. Thus every `G_v \ N` contains an involution, in `C(0, v) ∪ C(2, v)`. The subgroup `S = {x ∈ K : x^4 = 1}` meets every `D`-coset of `K` in a coset of `S ∩ D`, either because `C(2, 0)` contains an involution or because equal involution counts push all three outside involutions into the `C(2, v)` and their images sum to `(2, 0)`. Equal fourth-power counts then put an element of order dividing 4 in an odd coset of `N`. Its square is an involution of `C(2, 0)` centralizing `D`, hence central in `N = ⟨D, t⟩`.

**Step 2.** Involutions of `N` are exactly the involutions of `T(D) × ⟨s⟩`, so `|B(T(N))| = 2|B(T(D))|`. The same count in `M` produces `z ∈ B(T(M)) \ D` and `T(M) = T(D) × ⟨z⟩`, so only one direction of `M/D` contains involutions. The quotient `G_v / R` has derived subgroup of order at most 2, generated by `c_v R`. For the distinguished lift, `c_y² = 1`, so `G_y'` is elementary abelian, and isomorphism spreads that to every line and forces `c_v² = 1` for every lift. Expansion of `u_v^{t²}` gives `b_v = [c_v, t]`. Vanishing of `b_v` creates an outside involution, hence only the distinguished line is possible, and that line would have four times as many central involutions in its torsion subgroup as either other line. Equal values `b_v = b_w` would centralize `s` in a third direction.

**Step 3.** A central involution of `G_v` is even and commutes with `s`, hence has the form `as^e` with `a ∈ A_0 = C_{B(D)}(t)`, subject to `λ_v(a) b_v^e = 1`. The resulting order formula, the equality `λ_v = λ_{v+y}`, and the three distinct subgroups `⟨b_v⟩` force `A_0` to centralize every lift of `M/D`. Thus `F ≤ A_0 ≤ Z(P)`, and `v ↦ b_v` is an injective homomorphism.

**Step 4.** An involution lift `x_v = s^{e_v} u_v` satisfies `[c_v, x_v] = 1`, hence `[c_v, u_v] = 1`. The mixed identity `[c_v, d] = [[d, u_v], t]` is collection in class 2, with values in `J`, and is a lift-independent homomorphism of `v` because `J` is killed by commutation with `t`. The subgroup `W = ⟨F, [D, u_v], c_v⟩` is normal with abelian quotient, so it is `G_v'`, and the listed commutators generate `γ_3(G_v) = ⟨U_v, b_v⟩ ≤ Z(P)`. If every `U_v` vanished, `C_{G_v}(G_v')` would be the even subgroup, and the same centre count would put `A` in `B(M)` while `a ↦ [a, t]` hit three distinct nonidentity values, contradicting `|B(M)| = |B(N)|`.

**Corollary 9.** CE means `R ≤ Z(P)` and `exp R | 2`. Then `M' ≤ Z(M)` and `M'` is elementary abelian, so Theorem 8 applies, but CE also forces `M' ≤ Z(P)`, against Step 4(d). This includes round 3's Theorem F: class 2 puts `P'` in `Z(P)`, so `R` is central of exponent 2. No circular use of the order bound.

## 3. Proposition 11 and Corollary 12

`μ : V → Hom(D, J)` is nonzero and linear, and `|J| = 2`, so a nonzero value is surjective onto `J`. A nonzero linear map on a 2-dimensional space has kernel of order 1 or 2. A kernel of order 2 makes one third term have order 2 and forces the other two `b_v` into `J`; injectivity of `b` allows at most one such value. So `μ` is injective, every `U_v = J`, and equal third-term orders then exclude `b_v ∈ J`. Thus `γ_3(G_v) ≅ C_2²`.

If `|H| = |F| = 4`, Step 4(d) gives `J ≠ 1`. The case `J = F` is `H = F ≤ Z(P)`, already excluded. So `|J| = 2`, and the injective map `b : V → F` is an isomorphism, hence meets `J`, against Proposition 11. Round 2's Theorem 11 supplies the lower bound `|M'| ≥ 4`, so `|M'| ≥ 8` under the standing hypotheses. Corollary 10 is the same dichotomy: a Klein four-group derived subgroup forces class at least 3. The further theorem makes this regime empty even for larger elementary abelian derived subgroups; Corollary 12 is not wrong, only no longer the strongest statement.

There is no circular appeal to `|M'| ≥ 8` inside Proposition 11. The formal count is independent of a group existing: every bijective homomorphism `V → C_2²` meets any fixed order-2 subgroup (6 of 6 in the spot-check below).

## What the verifier missed

Nothing certified is false. The following are real but small.

- **Further theorem, section C, even involutions.** The sentence "if `ε = 0`, then `d² = 1` and `[d, z] = 1`" does not say why the commutator vanishes. Reason: `d` is then an involution of `D`, so `d ∈ T(D)`, and `z` centralizes `T(D)` by Step 2(a). The rest of section C uses that fact. Filling it does not change the argument.
- **Further theorem, section C, the square formula.** The written product `a² u² [u, a]` is the class-2 collection formula. Here `G_v` has class 3, so that formula needs `b_v` and `[u, a]` central, which they are (`b_v ∈ F ≤ Z(P)`, `[u, a] ∈ H ≤ Z(M)`). The conclusion `(au)² = 1` is then immediate and was checked in an order-8 pc-group with exactly the relations `a² = 1`, `u² = b`, `[a, u] = b`, `b` central of order 2. The forbidden involution is real; the writeup is just terse.
- **Baseline lines.** The equality of the two sums of `|C_ℓ|` does not require the lines of `H` and `F` outside `D'` to be the same subgroups. It only needs equally many of them, each with `C_ℓ = A`. That holds, including when `H ∩ F` properly contains `D'`. The review's sentence is correct but easy to misread as a pairwise identification.
- **Citation.** The draft's appeal to Huppert III.3.14 for `Φ = ℧_1` was not re-checked against the book. The fact itself is elementary and is what Corollary 2 uses: `G/℧_1(G)` has exponent dividing 2, hence is abelian, so `G' ≤ ℧_1(G)` and `Φ(G) = ℧_1(G)`. The review already proves the `d`-bounds from this. Confirmed for every group of order 32.

The review's own issue 1 (centre equality) is correctly diagnosed. Subsequent steps need only `J ≤ Z(P)`. The sample limitations it discloses (Proposition 11 not reached inside a SmallGroup marking; the new script's zero injective count is not an exhaustive statement) are accurate and were not treated here as proofs.

## GAP spot-checks

Script `audit_spot.g` in this directory, GAP 4.16.1. These are implication checks, not a witness search.

- `Φ(G) = ℧_1(G)` for all 51 groups of order 32: no failure.
- All 6 bijective homomorphisms `C_2² → C_2²` meet a fixed order-2 subgroup.
- The section C square identity holds in the order-8 pc-group with `a² = 1`, `u² = b`, `[a, u] = b`. The centralizing control `([a, u] = 1)` does not produce an involution, as the proof requires.
- Eight Case-2 pairs at order 64 with class at most 2 and elementary abelian derived subgroups: in all eight, `J ≤ Z(P)`, and `(xy)^4 = x^4 y^4` for every `x ∈ K` and every generator `y` of `K`.

## What this does not close

Still open, exactly as the review says once its further theorem is included:

- `|M'| = 4` with `M' ≅ C_4`, or with `M' ≅ C_2²` and class at least 3, and `|P'| ≥ 16`, `M' ≠ N'`.
- `|M'| ≥ 8` with kernel class at least 3, or with a non-elementary derived subgroup.
- No witness of order at most 512 is already known from earlier rounds; this audit does not extend that search.

A minimal witness in the surviving region cannot have class at most 2 and elementary abelian `M'`, and cannot have `M'N'` central of exponent 2.
