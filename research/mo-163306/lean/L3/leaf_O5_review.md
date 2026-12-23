# Review: `leaf_O5` (L3)

**Verdict: `accept`, for the split only.** O5a, O5b and O5c are fully proved. O5d-1 and O5d-2 stay open. Do not mark `leaf_O5` proved. Do not import the L3 O1 chain proof; this draft does not use it, and this review does not verify that transfer.

## Mechanical screen

* Author file `L3/o5_absorb.g`, output `L3/o5_absorb.out`. Re-read, not re-run. Order 16: tests=702, fails=0, nontrivial=0. Order 32: tests=20712, fails=0, nontrivial=0. No order-64 line (the run was cut off). The hypothesis `[N,m] ≤ C_G(K)` is not available in O5, and every tested commutator was trivial. The draft correctly disclaims this as vacuous and unused. The `in` warning and empty `if` do not affect that reading.
* Independent screen `L3/o5_review_check.g` (GAP 4.16.1, all nonabelian groups of orders 16 and 32; maximal `N`, abelian normal `K` or `I` inside `N`, class representatives outside `N`). Exit 0. One harmless unbound-`in` warning at line 18.
  - Lemma 4 product and second-commutator identities: order 16, tests=696, fails=0, nontrivial=372, deep=0; order 32, tests=20528, fails=0, nontrivial=12204, deep=128. The identity is exercised, not vacuous.
  - Lemma 5 verbal absorption on `I` for derived subgroup, Frattini subgroup and fourth powers: order 16, tests=444, fails=0, nontrivial=0; order 32, tests=13024, fails=0, nontrivial=0. No failure, but no nontrivial instance at these orders. The closure does not use this screen; Lemma 5 is the action argument below.

## Statement and citations

`Skeleton.lean` 5814–5816 matches the draft: `Branch 1 1`, `b = 1`, `HM ⊔ N = ⊤`, `s ≥ 2`, `imageN = 2`. `Branch` supplies a minimal Case-2 witness with `W ≤ D`, `MN = P` and `HM ≰ D`, and rank `r = d = 1`. `imageN = 2` is `[H_N D : D] = 2`.

Cited facts are proved and not on a do-not-cite list:

* Case 2 and the three lines over `D` in `M`: CONTEXT Theorem 4 / CASETREE F2–F3. Minimality is the Safe hypothesis.
* Descent: CONTEXT Lemma 10 = CASETREE F13. The draft uses the special case `Θ = Ψ`.
* Plane structure at `r = d = 1`, `b = 1`, `s ≥ 2`: c4/test1 H2.2, H2.3 (application) and H2.6, all referee-accepted. The referee's minor on `[S,P] ≤ R` is only for the `r = 2` branch. The `r = 1` inclusion `(v-1)S ≤ R` is the H2.3 rigidity paragraph, and `[C,H_M] = [S,H_M]` because `K_M = C_M(H_M)`.
* `R = U ∩ W`, `W ≤ S`, `U ≤ S`, and `s = 2`: F9–F12 plus H2.3. In particular `[S:U] = 4` and `S ⊋ UW`.
* Nothing from CJ1, H2.10's closing remark, c3 H8.4, c3 C8, c1 H4.3, c1 H1.4, the r12 steps, or the conditional class-3 power descent is used. `L2/leaf_O1_yes.md` is not used.

Lifts may be taken in `(H_M ∩ G_v) \ D`: each line of `M/D` is the image of a line of `H_M/A`, and `D` centralizes `S`, so the action on `S` is independent of the lift. Every such lift centralizes `K_M`, hence `I`.

## Closures

**O5a.** The sentence "order `|P|/2`" is wrong: the smaller witness is `(M; f^{-1}(D), D)`, of order `|M| = |P|/4`. That number is not used. The six witness conditions are exactly O1 Lemma 3, whose hypotheses are not the O1 rank hypotheses, and they hold here:

* `D ⊴ M` and `f^{-1}(D) ⊴ M`, because `M,N ⊴ P` and `f` is an isomorphism.
* `M/f^{-1}(D) ≅ N/D ≅ C₄` and `M/D ≅ C₂²` by F3.
* `f` identifies the two kernels.
* F3 identifies the three subgroups between `D` and `M` with the three `H_v`. The hypothesis makes them isomorphic.

Minimality contradicts. **Closed.**

**Lemmas 4 and 5, as used.** `K_N = IS` is abelian because it lies in `C = K_D`. Thus `Λ₁(N) = [I,N] φ_τ(S)`. H2.3 gives `φ_τ(S) ≤ R ≤ U ≤ I` and `φ_τ(S) ≠ 1` (dimension 2; only nontriviality is used in the closures). So `Λ₁(N) ⊴ P` is nontrivial and lies in `I`. For `m_v ∈ H_M ∩ G_v`,

* `[K_N, G_v] = [K_N,N][K_N,m_v] = Λ₁(N) φ_v(S)`, since `[K_N,N] ⊴ P` and `φ_v(S) ≤ R ≤ Z(P)`;
* `m_v` centralizes `I`, so every later commutator of a subgroup of `I` with `G_v` equals the same commutator with `N`.

That is Lemma 4(c) and the `G_v` half of Lemma 5 for every depth at least 2, including arbitrary verbal extensions: `m_v` acts trivially on `I`, so it acts trivially on the image in `Aut(I)`, and word maps commute with that action. On the `M` side, `H_M` centralizes `K_M`, so the same comparison gives `Θ(M) = Θ(D)`. Orders agree by `f`. Characteristic subgroups of `N ⊴ P` are normal in `P`, which is the normality F13 asks for; the draft's shorter phrase "because `N ⊴ P`" means that, not an arbitrary subgroup of `N`.

**O5b.** Depth at least 2 is necessary: `Λ₁(G_v) = Λ₁(N) φ_v(S)` may be strictly larger. For such a `Θ`, equal orders turn comparability into equality, Lemma 5 transports it to `M` and every `G_v`, and `Θ(N) ≠ 1`. F13 applies. **Closed.**

**O5c.** Equal orders turn level-one comparability into `Λ₁(M) = Λ₁(D) = Λ₁(N)`. The extra hypothesis `φ_v(S) ≤ Λ₁(N)` for every `v` absorbs the extra factor in Lemma 4(b). Nontriviality is Lemma 4(a). F13 applies. **Closed.** If `dim R = 2`, then `φ_τ(S) = R` contains every `φ_v(S)`, so the extra hypothesis is free. That is only Remark 3.3; it is not needed for the closure as stated.

## Residual

Not O5a/O5b/O5c forces the least `k₀` with `Λ_{k₀}(D) = Λ_{k₀}(N)` into `{1,c}`, where `c ≥ 2` is the first vanishing level. The two open branches are exactly those values:

* **O5d-1 (`k₀ = c`).** The `Λ`-towers are incomparable in positive degree below the central terminals `Z_M ≤ U` and `Z_N ≤ R`. No common nontrivial rule is produced. Open.
* **O5d-2 (`k₀ = 1`).** Lemma 6, which is not used in any closure, forces `c = 2` and `J = Λ₁(D) = Λ₁(N) ≤ R`, with `φ_v(S) ⊈ J` for **some** `v`, hence `dim R ≥ 3`. Do not strengthen this to every `v`. The same rule `Λ₁` is strictly larger on that `G_v`, so F13 does not apply. Open.

The compressed phrase `H_M = A⟨m_v⟩` in the O5d-1 centrality sentence is inaccurate for a single `v`, but harmless: the three subgroups `A⟨m_v⟩` cover `H_M`, and each centralizes `I`. It is not used in a closure.

Section 5, on how the same split would look in O1, is a side remark. It is not a claimed O5 closure and is not accepted here as a statement about O1.

**Disposition:** replace the open leaf by open O5d-1 and open O5d-2. O5a, O5b and O5c may be cited as closed.
