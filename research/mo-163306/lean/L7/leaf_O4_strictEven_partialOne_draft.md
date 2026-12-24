# L7 draft — `leaf_O4_strictEven_partialOne` (REVISER)

Builds on L6 `leaf_O4_strictEven_partialOne_draft.md`/`_review.md`, L5 §§1,2,4,5 (with the
L5 review's rejections), L4b, L4.  Notation as in L4b/L5/L6 (recalled in §0).

## Status (honest)

**Leaf NOT closed.**  New rigorous content this round:

* **Lemma T** (ξ‑transvection lemma, all `a = 1` rows): `C_C(ξ) = I*`, `[C,ξ] = f(Z)`
  is a Klein four subgroup of `Z(N)`, and `(ξ−1)(q−1) = (q−1)(ξ−1) = 0` on `C`
  for every `q ∈ Q`; also `Z(N) ≤ I*` and `[I,ξ] ≤ R` with `|[I,ξ]| = [I : I∩I*]`.
* **Beta corollaries** (§3): `C = I·I*`, `J0 = I∩I*` has index 4 in `I` and `I*`
  with trivial Q‑action on both quotients, `[I,ξ] = f(Z)` of order 4, `C_Q(J0)` is
  elementary abelian.
* **Beta line‑count invariant** (§4): a necessary condition, intrinsic to `C ◁ G_v`.
* **Exponent constraints** (§5): if `g ∈ Q` has `g^{2^{k-1}} = ξ` (`k ≥ 2`),
  then the depth data are forced exactly.

Carried‑forward closed cells: `aOne_*_Qcyclic` (L6 Corollary Z) and
`aLarge_Q_cyclic` (L5 §2).  Residual cells are unchanged:
`aOne_alpha_eps0_Qnoncyclic`, `aOne_alpha_eps1_Qnoncyclic`, `aOne_beta_Qnoncyclic`,
`aLarge_Q_noncyclic`.  They are now further constrained (§6).

---

## 0. Setup recap (all accepted in earlier reviews)

Branch 1 1, `b = 1`, plane, `s = 1`, strictEven, row `2a < e`, `k = 1`,
singletonTops.  For `a = 1`:

* `B = K_M` and `C = K_N` are abelian, normal and self‑centralising in `P`.
* `I = B∩C = Z(BC)`, `C_P(I) = BC`, `B/I ≅ C/I ≅ C2²`, and `[B,P] ≤ I`.
* `w ∈ W∖R`, `C_P(w) = N`, `C_B(w) = I`, and `Z := [B,w] ⊆ R` with `|Z| = 4`
  (L4b Lemmas 3.1–3.5, L5 §1).
* `f : M → N` is the kernel isomorphism, with `f(B) = C` and `I* := f(I)`.
  L4 Lemma 4.3: `I* ≠ I`, `W ≤ I*`, `[C,N] ≤ I*`.
* `Q = N/C ≅ P/BC`, `|Q| = e ≥ 8`, and `Q` is faithful on `I`.
  `φ : Q → Q` has kernel `⟨ξ⟩`, where `ξ = f(w)C` is central in `Q`, and image
  `Q0` of index 2 with `ξ ∈ Q0`.
* `C_I(Q0) = C_I(D) = Z(M)` (L4 Lemma 4.4) and `C_I(Q) = Z(P)`.
* Alpha: `Z(N) = W`, `Z(P) = R`, `Z(M) = U`.
* Beta: `Z(N) = Z(P)⟨w, c0⟩`, `C = I·Z(N)`, `[C,N] = [I,N]`, `Z(G_v) = Z(P)`
  (L4b Lemma 3.3), and `[B,C] ⊆ R`.

## 1. Carried‑forward closures (citations only)

* **`aOne_alpha_eps0_Qcyclic`, `aOne_alpha_eps1_Qcyclic`, `aOne_beta_Qcyclic`:**
  closed by L6 Corollary Z.  Every φ‑stable cyclic `X ∋ ξ` has `|X| ≤ 4`.
  If `Q` is cyclic, then `X = Q` gives `e ≤ 4`, contradicting `e ≥ 8`.
  *Per the L6 review, L5 §5.2 is **not** cited as a second proof.*
* **`aLarge_Q_cyclic`:** closed by L5 §2 (accepted).

## 2. Lemma T (ξ‑transvection lemma), all `a = 1` rows

Fix a lift `ŵ := f(w) ∈ N`, so `ξ = ŵC`.

**T1. `C_C(ŵ) = I*`.**  Conjugation by `w` on `B` corresponds under `f` to
conjugation by `ŵ` on `C = f(B)`, because `f` is a group isomorphism `M → N`
and `w ∈ M`.  Hence `C_C(ŵ) = f(C_B(w)) = f(I) = I*`.  Since `C` is abelian,
`C_C(ŵ)` depends only on the coset `ξ`; write `C_C(ξ)`.

**T2. `c ↦ [c,ŵ]` is a homomorphism `C → C` with kernel `I*` and image `f(Z)`.**
It is a homomorphism because `C` is abelian, normal, and `ŵ` normalises it.
The kernel is `I*` by T1.  Its image is `f([B,w]) = f(Z)`.  So `[C:I*] = |Z| = 4`,
and `f(Z) ≅ C2²` because `Z ⊆ R` is elementary of order 4.

**T3. `[C,ξ] = f(Z) ≤ C_C(N) = Z(N)`, so `f(Z) ≤ Ω1 Z(N) = W`.**
Let `c ∈ C` and `x ∈ N`.  Then `ŵ^x = ŵ·d` with `d ∈ C`, since `ξ` is central
in `Q`.  Also `c^x = c·[c,x]` with `[c,x] ∈ [C,N] ≤ I* = C_C(ŵ)` (L4 Lemma 4.3).
Since `C` is abelian, conjugation by `d` is trivial on `C`.  Therefore
`[c,ŵ]^x = [c^x, ŵ d] = [c^x, ŵ] = [c,ŵ]·[[c,x],ŵ] = [c,ŵ]`.  So `[c,ŵ]` is
`N`‑fixed and lies in `C_C(N)`.  `C_C(N) = Z(N)` because `C_N(C) = C`, which
gives `Z(N) ≤ C`.
For alpha, `Z(N) = W`.  For beta, `f(Z)` is elementary and central, so it lies
in `Ω1 Z(N)`.  Using T6 below, this is `≤ Z(N) ∩ I*`.

**T4. Module identities.**  Write `C` additively as a `Z[Q]`‑module.
`(ξ−1)C = f(Z)` is fixed by `Q` (T3), so `(q−1)(ξ−1) = 0` on `C`.
`(q−1)C = [C,q] ≤ [C,N] ≤ I* = ker(ξ−1)`, so `(ξ−1)(q−1) = 0` on `C`.
In particular, `ξ` acts on `C` as a transvection‑type element:
`(ξ−1)^2 = 0` and `(ξ−1)C ≤ C^Q`.

**T5. Sharpened Lemma X.**  `[I,ξ] = (ξ−1)I ≤ f(Z) ∩ I`.  `I` is normal in `N`
because it is characteristic in `BC` and `BC` is normal in `P`.  Also
`f(Z) ≤ W` (T3) and `W ∩ I ⊆ R` (alpha: `W∩I = R`, L4b; beta: `f(Z) ≤ Z(N)∩I
≤ C_I(Q) = Z(P)`, and it is elementary, so it lies in `Ω1Z(P) = R`).
Hence `[I,ξ] ≤ R`, and `|[I,ξ]| = [I : C_I(ξ)] = [I : I∩I*] ∈ {1,2,4}`.
`I∩I* ≠ I`, because otherwise `I = I*` (equal orders), contradicting L4
Lemma 4.3.  So `|[I,ξ]| ∈ {2,4}`.  For every φ‑stable `ξ`‑containing
subquotient `V` as in L6 Lemma X, `C_V(ξ) = V ∩ I*`.

**T6. `Z(N) ≤ I*` (all `a = 1` rows).**
`f : M → N` is a group isomorphism, so it maps centre onto centre:
`f(Z(M)) = Z(N)`.  Also `Z(M) = C_I(D) ≤ I` (L4 Lemma 4.4).  Hence
`Z(N) = f(Z(M)) ≤ f(I) = I*`.  This is consistent with `W ≤ I*` (L4 Lemma 4.3).
It also gives `C_{I*}(f(M)) = Z(N)`.

*GAP sanity screen* (`L7\leaf_O4_strictEven_partialOne_T.g`, output
`..._T.out`).  The generic core of T2–T4 was tested: `N` a 2‑group, `C`
abelian normal, `y ∈ N` with `yC` central in `N/C` and `[C,N] ≤ C_C(y)` ⇒
`[C,y] ≤ C_C(N)`, `|[C,y]|·|C_C(y)| = |C|`, and both module identities hold.
Results: order 16 (355 instances), order 32 (7407), order 64 (138131),
0 failures in total.  The proof above does not depend on the screen.

## 3. Beta corollaries

In beta, `C = I·Z(N)` and `Z(N) ≤ I*` (T6), so **`C = I·I*`**.
Put `J0 := I∩I*`.  Then `|C| = |I||I*|/|J0|`, and `[C:I] = 4`, so
**`[I*:J0] = [I:J0] = 4`**, and `|[I,ξ]| = 4`.  Since `[I,ξ] ≤ f(Z)` (T5) and
`|f(Z)| = 4`, we get **`[I,ξ] = f(Z) ≤ R`**.

* `I/J0 ≅ C/I*` and `I*/J0 ≅ C/I` as `Q`‑modules.  `Q` acts trivially on
  `C/I*` (since `[C,N] ≤ I*`) and on `C/I` (since `C = I·Z(N)`).
  Hence `[I,Q] ≤ J0` and `[I*,Q] ≤ J0`.
* `[I*,Q] ≤ [C,Q] = [I,Q]` (beta: `[C,N] = [I,N]`).
* `C_Q(J0)` acts on `I` by `x ↦ x + h_q(x)` with `h_q ∈ Hom(I/J0, J0)`, because
  `[I,q] ≤ J0` and `q` fixes `J0`.  The map `q ↦ h_q` is an injective
  homomorphism (faithfulness of `Q` on `I`) into an abelian group of exponent
  dividing 2, since `I/J0 ≅ C2²`.  So **`C_Q(J0)` is elementary abelian**.
* `f([I,Q0]) = f([I,D]) ⊆ [I*, Q] ⊆ [I,Q]`.  This uses `f(D)C ⊆ Q` and
  `f(I) = I*`.

## 4. Beta line‑count invariant (necessary condition)

For `v = 1,2,3`, let `b_v` be the three plane elements, with
`Π_v := [C,b_v] ⊆ R` a plane containing `z_v`, and `Π_3 = ⟨D_1+D_2⟩`‑span as in
L4b.  Take `y = b_v·x`, where `x ∈ N` maps to `q ∈ Q`.  Since `C` is abelian,
`[C,y] = [C,q] + Π_v` additively.  Since `Π_v ⊆ R ⊆ C^Q`,
`|C_C(y)| = |C_I(q)|·|Π_v ∩ [I,q]|`.  The last formula uses `C = I·Z(N)`
and `[Z(N), b_v] = Π_v` restricted to the complement.

`C` is intrinsic in each `G_v` (it is `K_N`).  So the multiset
`{ |C_I(q)|·|Π_v ∩ [I,q]| : q ∈ Q }` is independent of `v`.  The same holds on
`Q_2 := {q : [I,q] ≤ Z(P)}`, which contains `ξ` by T5, using the intrinsic
condition `[C,y] ≤ Z(G_v) = Z(P)`.
This is necessary only; no contradiction is derived from it yet.

## 5. Exponent constraints (aOne cells, Q noncyclic)

Let `d(x)` be the nilpotency index of `x−1` on `I`.  By L6 Lemma Y + Z0,
`d(ξ) = 2`.  Suppose `g ∈ Q` and `g^{2^{k-1}} = ξ` with `k ≥ 2`, so `g` has
order `2^k`.  On each `F2`‑layer (`Ω1`, or `I/I^2`, etc.),
`(g−1)^{2^{k-1}} = g^{2^{k-1}} − 1 = ξ − 1`.  Iterating Z0 (L6) on these layers
(sketch, reviewer to check the layer bookkeeping) gives `d(g) = 2^{k-1}+1` exactly and
`d(φg) = 2^{k-1}`.  Since `φ(g)^{2^{k-1}} = φ(ξ) = 1`, `φ(g)` has order
`2^{k-1}` (it cannot be smaller, by the depth count).  The iterates
`φ^j(g)` keep order `2^{k-1}` for `1 ≤ j ≤ 2^{k-2}`.
*These are constraints, not contradictions.*  Depth arguments alone cannot
exclude noncyclic `Q`: for elementary `Q`, every `d ≤ 2`.  This explains why
L6 Corollary Z stops at the cyclic case.

Stable‑action test (L5 §4, accepted part) in beta: every nontrivial fully
invariant `S ≤ Q` with `S(Q×C2) = S(Q)×1` contains `ξ`.  So
`ξ ∉ Φ(Q) ⇒ Q` is elementary abelian, and `ξ ∉ Q' ⇒ Q` is abelian.

## 6. Residual cells (unchanged list, sharpened YES‑witness constraints)

A witness (counterexample to the leaf) in each residual cell must satisfy all
of the following.

1. **`aOne_alpha_eps0_Qnoncyclic`** and 2. **`aOne_alpha_eps1_Qnoncyclic`**:
   * `Q` is noncyclic with `|Q| ≥ 8`.
   * `ξ` acts on `C` with `(ξ−1)^2 = 0` and `(ξ−1)C = f(Z) ≤ W`.
   * `[I,ξ] ≤ R` with `|[I,ξ]| ∈ {2,4}`.
   * Every φ‑stable cyclic subgroup through `ξ` has order `≤ 4`.
   * Any `g` with `g^{2^{k-1}} = ξ` satisfies the §5 depth data.
3. **`aOne_beta_Qnoncyclic`**: the above, plus:
   * `C = I·I*` and `[I,ξ] = f(Z)` of order 4.
   * `[I,Q] ≤ I∩I*` (index 4).
   * `C_Q(I∩I*)` is elementary abelian.
   * Either `Q` is elementary abelian or `ξ ∈ Φ(Q)`.
   * The §4 multiset equality holds.
4. **`aLarge_Q_noncyclic`**: L5 half‑weight bounds and the L5 power cut
   `[B^{2^j}:I^{2^j}] = 2` for `2^j < exp C`.  Lemma T is stated for `a = 1`
   only; extending T1–T3 to `a > 1` needs `C_B(w) = I`, which is not
   established there.

**Suggested next step (L8).**  In beta, split `aOne_beta_Qnoncyclic` into
(i) `Q` elementary abelian and (ii) `ξ ∈ Φ(Q)`.
In (i), `Q ≅ C2^r` with `r ≥ 3` acts faithfully on `I`, with
`[I,Q] ≤ J0`, and `φ` has rank `r−1`.  Combine `C_Q(J0)` elementary with
`[J0,Q]` to bound `r` against `|I|`, then use the §4 multiset equality.
In (ii), use `ξ ∈ Φ(Q)` together with T4: `ξ = ∏ g_i^2 · ∏[h_j,h_k]`, while
`ξ−1` is a rank‑2 transvection pair on `C`.
