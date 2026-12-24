# Review: L6 `leaf_O4_strictEven_partialOne`

**Verdict: accept.** The unsplit leaf is not closed, and the draft does not claim it is. Each claimed sub-branch closure is fully proved: cyclic `Q` is impossible in all three `a = 1` rows. The proposed split is exhaustive on those rows. Do not mark `leaf_O4_strictEven_partialOne` closed in `Skeleton.lean`.

## Claim checked

Closed, by Lemma X + Lemma Y + Lemma Z0 + Corollary Z:

- `aOne_alpha_eps0_Qcyclic`
- `aOne_alpha_eps1_Qcyclic`
- `aOne_beta_Qcyclic`

Left open, correctly:

- `aOne_alpha_eps0_Qnoncyclic`
- `aOne_alpha_eps1_Qnoncyclic`
- `aOne_beta_Qnoncyclic`
- `aLarge_Q_noncyclic` (unchanged; `C_B(w) = I` fails for `a > 1`)

The argument does not use `ε`, the alpha/beta split, or minimality descent. It is a direct action contradiction on `V = Ω₁(I)`.

## Mechanical screen

Reran `L6/leaf_O4_strictEven_partialOne_layer.g`. GAP exited 0. One unbound-global warning on `PseudoRandom(U)` (harmless: `U` is assigned). Output: `tests 3200 fails 0`.

Independent exhaustive check of Lemma Z0 on the full unitriangular group in `GL(n,2)` for `n ≤ 5` (1099 matrices, all odd exponents `1,3,5,7`): 0 failures. Nilpotency index is conjugation-invariant and every unipotent is conjugate into that Sylow, so this is exhaustive in those dimensions; the written algebra covers the rest.

Lemma Y's layer inequality was tested on 1600 random flag models (unipotent `T` on `E` with `(T-1)E ⊆ V` and `T|V = S`): `d(T,E) ≤ d(S,V)+1` had 0 failures. Lemma X's counting identity is the statement that an external involution cannot sit in a group of order `|V|` together with the whole fixed space; the identity action is exactly the case `2|V| ≤ |V|` rules out.

These screens support Z0 and the operator inequality. They are not a substitute for the group-theoretic steps below.

## Citation audit

No do-not-cite item is used. In particular the argument does not use `C_P(M) = Z(M)`, raw-square lift-independence, the unconditional class-3 power descent, complementary-plane lifts, r12 Lemmas 6/18/27, c3 H8.4, c3 C8, c4 CJ1, c1 H4.3/H1.4, or the rejected L5 §§4–5.5 conclusions.

Load-bearing standing facts, all accepted in the L4b review and L5 §1 (and re-checked here):

- `a = 1` gives `T = I`, `C₀ = IW`, `[B:I] = [C:I] = 4`, `B/I ≅ C₂²`, and `C/I` elementary (L4b review §2: `[c²,b] = [c,b²] = 1`).
- `B,C` abelian, normal, self-centralising; `Z(BC) = I`; `C_P(I) = BC`. So `B` and `C` centralise `I`.
- `[B,P] ≤ T`. For `a = 1` this is `[B,P] ≤ I`, so `P` acts trivially on `B/I`. (Also `P' ≤ Φ(P) ≤ N` and `P' ≤ M`, so `[B,P] ≤ B ∩ D = T`.)
- `w ∈ W \ R`, `W ≤ Z(N) ≤ C`, `C_P(w) = N`, and `C_B(w) = T = I`. The last is the commutator map `b ↦ [b,w]`: kernel contains `T` because `w ∈ Z(N)`, and is not larger because each nontrivial coset of `T` in `B` is a line element, which moves `w`.
- `U ≤ I` and `[U:R] = 2`, so `I ≠ 1` and `V = Ω₁(I) ≠ 1`. `I ≤ B` is abelian, so `Ω₁(I)` is characteristic in `I ⊴ P`.
- `|Q| = |P/BC| = e ≥ 8`. For `a = 1`, `N ∩ BC = C`, so `Q ≅ N/C` via `xC ↔ xBC`. Both `B` and `C` act trivially on `I`, so the two models act the same on `V`.
- `f: M → N` with `f(B) = C`. Then `M ∩ BC = BC₀ = BW` and `BW/B = ⟨wB⟩` has order 2 (`R ≤ I ≤ B`, `w ∉ B`). This is the kernel calculation the draft states rather than repeats; it is the one sentence of L5 §4 that the L5 review did not reject. Explicitly: `φ = proj ∘ f̄⁻¹` has kernel `⟨f(w)C⟩` of order 2, and `x' = f⁻¹(x)` acts on `I` as `x'BC = φ(xC)`. The L5 review's sentence "for cyclic `V` one has `φ(V) = Φ(V)`" is exactly the fragment Corollary Z uses. The rejected step (`φ(Φ(V)) = Φ(V)`, and an `f`-image used as descent) is not used.

`C_P(N) = Z(N)` (CONTEXT, round 6) is the only ambient fact needed, and only to underwrite the already-accepted `C_P(w) = N`.

## Proof audit

### Lemma X

Correct, and uniform across alpha0, alpha1 and beta.

`f(b^w) = f(b)^{f(w)}` because `w ∈ D ≤ M`. Hence `C_C(f(w)) = f(C_B(w)) = f(I)`, so `|Ω₁(C_C(f(w)))| = |V|`.

`w ∈ C₀ ≤ C` has order 2 and commutes with `f(w)` because `f(w) ∈ N = C_P(w)`. Thus `w ∈ Ω₁(f(I))`. The fixed set `V^{f(w)}` is a subgroup of the same group. `w ∉ I` (otherwise `C_B(w) = B ≠ I`), so `w ∉ V^{f(w)}`. Since `C` is abelian the join is elementary abelian of order `2|V^{f(w)}|`. Therefore `2|V^{f(w)}| ≤ |V|`. As `|V| ≥ 2`, the fixed space is proper: `f(w)`, equivalently the coset `ξ = f(w)C` (because `C` centralises `V`), does not centralise `V`.

### Lemma Y

Correct. No use of `ε` or alpha/beta.

`f` intertwines conjugation by `x'` on `Ω₁(B)` with conjugation by `x` on `Ω₁(C)`, so the nilpotency indices agree. `V ≤ Ω₁(C)` is `x`-invariant, so `d(x,V) ≤ d(x,Ω₁(C))`. Thus `d(g,V) ≤ d(x',Ω₁(B))`.

For `b ∈ Ω₁(B)`, `(x'-1)b = [b,x'] ∈ [B,P] ≤ I` has order at most 2, hence lands in `V`. On `V`, `x'` acts as `φ(g)`. So `(x'-1)^{k+1} Ω₁(B) ⊆ (φ(g)-1)^k V`, which vanishes at `k = d(φ(g),V)`. Therefore `d(g,V) ≤ d(φ(g),V)+1`.

The index convention `d(1,V) = 1` for `V ≠ 0` matches the proof (the identity operator is killed by the first power, not the zeroth).

### Lemma Z0

Correct as algebra, not only as a screen. In characteristic 2, `h^{2}-1 = (h-1)^2` and `h^{2u}-1 = (h^u-1)^2 = (h-1)^2 s^2` with `s = 1+h+…+h^{u-1}`. Writing `h = 1+η`, the constant term of `s` is `u·1 = 1` for `u` odd, and the rest is nilpotent, so `s` is a unit commuting with `h`. Hence `d(h^{2u}) = ⌈d(h)/2⌉`. Also `h^4-1 = (h-1)^4`, so `(h-1)^4 = 0` if and only if `h^4 = 1`. Every 2-element of `GL(V)` is unipotent, so the index is finite.

### Corollary Z

Correct, and this is the closure.

If `X = ⟨q⟩ ≤ Q` is cyclic, `ξ ∈ X`, `φ(X) ≤ X` and `|X| ≥ 8`, then `ker(φ|_X) = ⟨ξ⟩` has order 2, so `φ(X)` is the unique index-2 subgroup `⟨q²⟩` and `φ(q) = q^{2u}` with `u` odd. Lemma Y and Z0 give `d(q,V) ≤ ⌈d(q,V)/2⌉+1`, hence `d ≤ 3`, hence `(q-1)^4 = 0`, hence `q^4` acts trivially on `V`. The unique involution of `X` is `ξ = q^{|X|/2}`, and `|X| ≥ 8` puts it in `⟨q^4⟩`, so `ξ` acts trivially, contradicting Lemma X.

For `X = Q`: cyclicity makes `φ(Q) ≤ Q` automatic, `ξ ∈ Q`, and `|Q| = e ≥ 8`. So `Q` is not cyclic in any `a = 1` row. The three rows partition `a = 1` (L4b review), so each `*_Qcyclic` cell is empty.

The same sentence shows every `φ`-stable cyclic subgroup through `ξ` has order at most 4. That is a constraint on the noncyclic cells, not a further closure. Iterating Lemma Y does not kill exponent-4 or elementary `Q`; the draft is right to stop there.

Faithfulness of `Q` on `I` is not required. The L5 stable-action and power-cut constraints may still be quoted on the noncyclic cells; this proof does not depend on them.

## Non-load-bearing inaccuracy

The note that "L5 §5.2's first paragraph (`ε` nonzero on `Q₀` forces `Q` non-cyclic) was not rejected" overstates the review. The implication "a nontrivial homomorphism `Q → C₂` that is nonzero on `Q₀` forbids cyclic `Q`" is trivial, but L5 §5.2 does not prove `ε` is nonzero on `Q₀`: the "otherwise" branch only reaches `[V,A] = ⟨w̄⟩`, and the abelian-`Q` conclusion was rejected. Corollary Z does not use this note. Do not cite L5 §5.2 as a second proof of the cyclic cells.

## Residuals

| Sub-cell | Status |
|---|---|
| `aOne_alpha_eps0_Qcyclic` | **Closed.** Corollary Z. |
| `aOne_alpha_eps1_Qcyclic` | **Closed.** Corollary Z. |
| `aOne_beta_Qcyclic` | **Closed.** Corollary Z. |
| `aOne_alpha_eps0_Qnoncyclic` | Open. |
| `aOne_alpha_eps1_Qnoncyclic` | Open. |
| `aOne_beta_Qnoncyclic` | Open. |
| `aLarge_Q_cyclic` | Closed in L5; not redone. |
| `aLarge_Q_noncyclic` | Open. Untouched, correctly. |

Necessary conditions on any surviving `a = 1` configuration, all proved: `Q` noncyclic of order `e ≥ 8`; every `φ`-stable cyclic subgroup containing `ξ` has order at most 4; `ξ` moves `Ω₁(I)`. The beta faithfulness constraint on `Ω₁(I)` remains the L5 one; it is not reproved here.

`Skeleton.lean` must keep this leaf `sorry`. Encoding the three cyclic cells is optional and is not a Lean split in the draft.
