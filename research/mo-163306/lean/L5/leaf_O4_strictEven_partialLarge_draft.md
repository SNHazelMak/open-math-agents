# L5 draft — `leaf_O4_strictEven_partialLarge` (NO direction, uniform-proof attempt)

**Status: PARTIAL / REDUCED.** The leaf is *not* closed. One new sub-cell of the
L4b residual (iii) (`s_B ≥ 4`) is closed (cell **(iii-cyc-β)** below), a second
one (**(iii-cyc-α)**) is reduced to a very rigid configuration, and the remaining
residual cells are listed in §5. Residuals (i), (ii) of L4b are unchanged.

Notation and standing facts are exactly those of `L3/leaf_O4_strictEven_draft.md`
§§1–3 and `L4b/leaf_O4_strictEven_partialLarge_draft.md` §§1–2 (j = 2, a ≥ k ≥ 2):

* `B = K_M` abelian, normal in `P`; `H = C_P(B) = FB`; `M = BD`; `T = B ∩ D ≤ F`;
  `[B:T] = 4`, so `V := B/T ≅ M/D` is a 2-dimensional `F_2`-space.
* `U = Z(M) = Ω₁Z(M)` elementary abelian, `C_B(M) = U`, `[U:R] = 2`, `R = Z(P)`.
* `S := S_M = U·B²·[B,M] ≤ T`, characteristic in `M`, normal in `P`; `s_B = [S:U]`.
* **Fixed-index bound (FI):** `g ∈ M∖H ⇒ [B : C_B(g)] ≥ 4`
  (more generally `Y > H ⇒ [B:C_B(Y)] > [Y:H]`).
* **E-lemma (L3 §3):** `E := {b ∈ B : [b,M] ≤ U}` satisfies `ET ≠ B`, i.e. the
  image of `E` in `V` is contained in a line.

We write `B` additively, `M` acts through `M/H` (faithfully on `B`), and for
`g ∈ M` put `β_g := g − 1 ∈ End(B)`. Then `[B,M] = Σ_g β_g B ⊆ S`.

---

## 1. Refined exhaustive split of residual (iii) (`s_B ≥ 4`)

`S/U` is a finite abelian 2-group of order `≥ 4`. Exhaustively:

* **(iii-cyc)** `S/U` cyclic, of order `2^m`, `m ≥ 2`;
  * **(iii-cyc-β)** `2B ⊆ 2S + U`;
  * **(iii-cyc-α)** `2B ⊄ 2S + U`;
* **(iii-nc)** `S/U` non-cyclic.

## 2. Lemma CT (cyclic top), part 1 — `Ω₁(S) = U`

**Assume (iii-cyc).** Choose `r ∈ S` with `S = U + ⟨r⟩`.

Since `S` is `M`-invariant and `S/U` is cyclic, every `g ∈ M` acts on `S/U` as
multiplication by a unit: `g r = u_g r + e_g` with `u_g` odd, `e_g ∈ U`.

**Claim 2.1.** `2^m r ≠ 0`; hence `ord(r) = 2^{m+1}`, `y := 2^m r` is a nonzero
element of `U`, and `Ω₁(S) = U`.

*Proof.* `2^m r ∈ U` because `S/U` has order `2^m`; `U` is elementary, so
`2^{m+1} r = 0`. Suppose `2^m r = 0` and put `x := 2^{m−1} r`, so `x ∉ U`
(order of `r+U` is `2^m`) and `2x = 0`. For `g ∈ M`,
`g x = 2^{m−1}(u_g r + e_g) = u_g x + 2^{m−1} e_g = u_g x = x`
(using `m ≥ 2`, `2e_g = 0`, `u_g` odd, `2x = 0`). Hence `x ∈ C_B(M) = U`,
contradiction. So `ord(r) = 2^{m+1}`. An element `u + c r` of `S` has
`2(u + c r) = 2c r = 0` iff `2^m | c`, iff `c r ∈ U`; so `Ω₁(S) = U`. ∎

**Claim 2.2.** If `b ∈ B` and `2b ∈ U`, then `b ∈ E`.

*Proof.* For `g ∈ M`, `β_g b ∈ [B,M] ⊆ S` and `2β_g b = β_g(2b) = 0` because
`2b ∈ U = C_B(M)`. So `β_g b ∈ Ω₁(S) = U` by 2.1. ∎

## 3. Lemma CT, part 2 — cell (iii-cyc-β) is impossible

Let `B_0 := {b ∈ B : 2b ∈ 2S + U}`, a subgroup of `B` containing `S`.

**Claim 3.1.** Every `b ∈ B_0` lies in `E + S`. Consequently the image of `B_0`
in `V = B/T` is contained in the image of `E` (recall `S ≤ T`).

*Proof.* Write `2b = 2s + u` (`s ∈ S`, `u ∈ U`); then `b' := b − s` has
`2b' = u ∈ U`, so `b' ∈ E` by 2.2. ∎

**Theorem 3.2 (closes (iii-cyc-β)).** If `S/U` is cyclic of order `≥ 4` then
`2B ⊄ 2S + U`.

*Proof.* If `2B ⊆ 2S + U` then `B_0 = B`, so by 3.1 `E` maps onto `V`, i.e.
`ET = B`, contradicting the E-lemma. ∎

## 4. Lemma CT, part 3 — structure of cell (iii-cyc-α)

Assume (iii-cyc-α). The map `b ↦ 2b + (2S+U)` is a homomorphism
`B → S/(2S+U)`; the target has order 2 (`S/U` cyclic, nontrivial), and its kernel
is `B_0`. Hence:

**4.1.** `[B : B_0] = 2`, and for any `b_* ∈ B ∖ B_0`, `2b_*` generates `S/U`
(Frattini argument in the cyclic group `S/U`). Fix such `b_*` and take
`r := 2b_*`; set `x := 2^{m−1} r`, `y := 2^m r ∈ U∖{0}`.

**4.2.** `T ≤ B_0`, and `B_0/T` is the unique line of `V` containing the image of
`E` (the "E-direction"). *Proof:* otherwise `B_0 + T = B` and by 3.1 `E` maps
onto `V`; contradiction with the E-lemma. ∎

Let `M_0 := C_M(S/U) = {g ∈ M : u_g ≡ 1 (mod 2^m)}` (contains `H`).

**4.3.** `M_0` centralizes `S`.

*Proof.* Let `g ∈ M_0`, so `β_g r = e_g ∈ U`. Write `β_g b_* = c r + u'`
(`β_g b_* ∈ S`). Then `e_g = β_g(2b_*) = 2c r`, which lies in `U` iff
`2^m | 2c`; so `c ≡ 0 (mod 2^{m−1})`, `β_g b_* ∈ x + U` or `∈ U`, and
`e_g ∈ ⟨y⟩`. Suppose `e_g = y ≠ 0`. On `S`, `β_g(u + c r) = c e_g ∈ ⟨y⟩`, so
`β_g S ⊆ ⟨y⟩`. Then
`(g² − 1)B = (β_g² + 2β_g)B ⊆ β_g S + β_g(2B) ⊆ β_g S ⊆ ⟨y⟩`
(`2B ⊆ S`), so `[B : C_B(g²)] ≤ 2` and by (FI) `g² ∈ H`. Thus
`0 = (g²−1) b_* = β_g(β_g b_*) + 2β_g b_* = β_g(c r + u') + e_g = c e_g + y`.
Here `c = 2^{m−1}·(odd)` (since `2c r = y`), so `c e_g = c y = 0` (`m ≥ 2`,
`2y = 0`), giving `y = 0`: contradiction. Hence `e_g = 0`, `g` fixes `r` and `U`,
so `g` centralizes `S`. ∎

**4.4.** `[B, M_0] ≤ U`, `M_0/H` is elementary abelian and embeds in
`Hom(B/S, U)`, `M/M_0` embeds in `(Z/2^m)^×`, `M_0 ≠ M`, and `M' ≤ M_0`.

*Proof.* For `g ∈ M_0`: `2β_g b_* = e_g = 0`, so `β_g b_* ∈ Ω₁(S) = U`. For
`b ∈ B_0`, `b = s + b'` with `s ∈ S`, `b' ∈ E` (3.1), so
`β_g b = β_g s + β_g b' = 0 + β_g b' ∈ U` (4.3). As `B = B_0 ∪ (b_* + B_0)`,
`[B, M_0] ≤ U`. For `g, h ∈ M_0`, `β_{gh} = β_g + β_h + β_g β_h = β_g + β_h`
(`β_g` kills `U ⊇ β_h B`), and `β_g` kills `S`; so `g ↦ β_g` is a homomorphism
`M_0 → Hom(B/S, U)` with kernel `H`. `M/M_0 ↪ Aut(S/U) = (Z/2^m)^×` via
`g ↦ u_g`. If `M_0 = M` then `[B,M] ≤ U`, `E = B`, contradicting the E-lemma.
Finally `(Z/2^m)^×` is abelian. ∎

**4.5 (further constraints).** (a) For `g ∉ M_0` and `b` with `b ∈ b_* + B_0`,
writing `β_g b ≡ μ_g(b) r (mod U)` one gets `2μ_g(b) ≡ u_g − 1 (mod 2^m)`, so
`μ_g(b)` is determined mod `2^{m−1}` by `u_g` and is odd iff `u_g ≡ 3 (mod 4)`.
(b) If `m ≤ 3`, `(Z/2^m)^×` is elementary, so `g² ∈ M_0` for all `g ∈ M`, and
`Φ(M) ≤ M_0`. (c) By (FI) applied to `Y = M_0`: `[B : C_B(M_0)] > [M_0 : H]`,
and `C_B(M_0) ⊇ S`. (d) `P` also acts on `S/U` by units; `M_0` and `B_0` are
normal in `P` (both intrinsic to the pair `(M,B)` given `S,U`).

So (iii-cyc-α) is reduced to: **`S/U ≅ C_{2^m}` (m ≥ 2) generated by `2b_*`,
`[B:B_0] = 2` with `T ≤ B_0`, `M_0 = C_M(S/U)` a proper normal subgroup of `M`
with `M/M_0` abelian, `[B, M_0] ≤ U`, `M_0` centralizing `S`.** This is the
exact `m ≥ 2` analogue of the binary-character configuration of L4b §2 (case
`s_B = 2`), but the L4b §2 closure argument does not transfer (it used that a
character into `C_2` sees the whole of `[B,M]/U`). Not closed.

### Ideas not completed (for a successor)

* Apply the intrinsic Frattini comparisons of L4b §5 ("first test") to the
  E-direction line `B_0/T` and to `M_0`: `M_0` and `B_0` are intrinsic, so their
  analogues in `N` must satisfy the comparison (9) of L3 §8; the size
  `|Hom(B/S,U)|` vs. `[M_0:H]` and FI may then force a contradiction.
* Use `t ∈ P ∖ M` acting on `S/U` by a unit `u_t` together with `[U:R] = 2`.

## 5. Residual table after L5 (this leaf)

| cell | description | status |
|---|---|---|
| (i) | `s_B = 2`, ¬deep, inner movingSquare, `z ∉ K`, `zy ∈ Φ(N')`, `I` non-elementary | OPEN (unchanged from L4b) |
| (ii) | `s_B = 2`, deep, ¬clean, largeMap (`I` non-elem or `k ≥ 8`) | OPEN (unchanged from L4b) |
| (iii-cyc-β) | `s_B ≥ 4`, `S/U` cyclic, `2B ⊆ 2S+U` | **CLOSED** (Thm 3.2) |
| (iii-cyc-α) | `s_B ≥ 4`, `S/U` cyclic, `2B ⊄ 2S+U` | OPEN, reduced to the rigid configuration of §4 |
| (iii-nc) | `s_B ≥ 4`, `S/U` non-cyclic | OPEN |

The split `(iii) = (iii-cyc-β) ∪ (iii-cyc-α) ∪ (iii-nc)` is exhaustive by §1.

## 6. YES-side constraints (what a counterexample in the open cells must satisfy)

* (iii-cyc-α): all of §4 — in particular `Ω₁(S_M) = U`, `exp(S_M) = 2^{m+1}`,
  `M/C_M(S_M/U)` a nontrivial subgroup of `(Z/2^m)^×`, `C_M(S_M/U)` acting on `B`
  through `Hom(B/S_M, U)` (so `C_M(S_M/U)/H` elementary of rank `≤ rk(B/S_M)·rk U`),
  and one exterior direction of `V` carrying all of `E`.
* (iii-nc): `S_M/U` non-cyclic of order `≥ 4`; no further constraint was derived.
* (i), (ii): as in L4b §6.

## 7. Transfer to siblings

Lemma CT (§§2–4) uses only: `C_B(M) = U` elementary, `S_M ≤ T` `M`-invariant,
(FI), and the E-lemma. These hypotheses hold verbatim in
`leaf_O4_strictEven_fullLarge` and `leaf_O4_strictEven_partialOne` whenever
`a > 1` (same L3 §§1–3 setup), so Theorem 3.2 and §4 apply there to the
corresponding `s_B ≥ 4`, cyclic-top sub-cells. It does not transfer to
`O4_strictMixed` / `O4_equal*` without re-checking the E-lemma there.

## 8. GAP screen

Script `L5/leaf_O4_strictEven_partialLarge_ct.g`, output
`L5/leaf_O4_strictEven_partialLarge_ct.out`. Over nonabelian `SmallGroup`s of
orders 16, 32, 64 and every 4th group of order 128, for every abelian normal
`B` (`|B| ≥ 8`) with `U = C_B(G)` elementary, `S = U·B²·[B,G]`, `S/U` cyclic of
order `≥ 4`, and the weak fixed-index bound (`|[B,g]| ≥ 4` for `g ∉ C_G(B)`),
it checks: (1) `Ω₁(S) = U`; (2) `[B:B_0] ≤ 2` and every `b ∈ B_0` has `s ∈ S`
with `[b − s, G] ≤ U`; (3) when `B_0 ≠ B`, `C_G(S/U)` acts on `B` through `U`
and centralizes `S`. (Note: the E-lemma is not imposed, so (iii-cyc-β) cases
are *not* excluded by the screen; only the purely local claims 2.1, 3.1, 4.3,
4.4 are tested.) Results: see §8.1.

### 8.1 Results

Orders 16/32/64 completed (the order-128 pass hit the 9-minute cap and is
incomplete). Counters `[instances, B_0≠B, check-(3) instances]`:
16 → `[0,0,0]`, 32 → `[3,3,3]`, 64 → `[30,30,30]`. **No FAIL line** for
checks (1), (2), (3): Claims 2.1, 3.1, 4.1, 4.3, 4.4 hold on all 33 instances.
Every instance was in configuration α (`B_0 ≠ B`), consistent with 3.2 being
forced by the local structure plus the E-lemma; the screen does not test
whether those instances can satisfy the remaining global hypotheses of the
leaf, so it gives no evidence either way on whether (iii-cyc-α) is empty.
