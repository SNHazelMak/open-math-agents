# L7 — `leaf_O4_strictEven_partialLarge` (REVISER, consolidated)

**Status: partial, not a whole-leaf proof.** Every cell except `(iii-nc)`
(`s_B ≥ 4`, `S/U` noncyclic) is closed by reviewed-accepted arguments; they are
listed in §1. This round:

* withdraws L6 §5a and everything that depends on it (§2);
* splits `(iii-nc)` exhaustively by `Ω₁(S)` (§3);
* proves that the sub-cell `nc-Ω-β` is impossible (§4, Theorem 4.3);
* proves structural facts for `nc-Ω-α` (§5).

The residual cells are `nc-Ω-α` and `nc-big` (§6). The L6 §§5b–8 cuts are kept
only as **unverified** necessary conditions for a search.

Leaf hypotheses (Skeleton `leaf_O4_strictEven_partialLarge`): `n > 1`, `k ≥ 2`,
`j = 2`, strict weight `2a < e`, `s = 1`, `b = 1`, `(r,d) = (1,1)`, `H_M N = P`.
The setup is L3 §§1–3 and L4b §1, as summarised in L6 §1.

## 0. Notation (recalled; nothing new)

* `H, J` are the CD tops of `M, N`. `B = K_M` and `C = K_N` are abelian and
  normal in `P`, with `C_P(B) = H` and `C_P(C) = J`.
* `T = B ∩ D` and `[B:T] = 4`, with `B/T ≅ M/D =: V`, `M = BD` and `[B,P] ≤ T`.
* `U = Z(M) = C_B(M)` is elementary abelian.
* `S = U · B² · [B,M] ≤ T`, and `s_B = [S:U]`.
* `E = {b ∈ B : [b,M] ≤ U}`.
* **E-lemma** (L3 §3, accepted): `E + T ≠ B`.

`B` is written additively. For `g ∈ M`, put `β_g = g − 1 ∈ End(B)`. Then
`[B,M] = Σ_g β_g B ⊆ S`. Note that `2B ⊆ S`.

## 1. Exhaustive cell table of the whole leaf

| cell | condition | status | reference |
|---|---|---|---|
| s1 | `s_B = 1` | CLOSED | L3 §3 (E-lemma) |
| s2-rows | `s_B = 2`, rows of L4b §§3–5 | CLOSED | L4b §§3–5 (accepted) |
| s2-(i) | `s_B = 2`, shallow `y ∉ K` | CLOSED | L6 §§3–4 via the count ℰ, (7) |
| s2-(ii) | `s_B = 2`, deep `y ∈ K` | CLOSED | L6 §§3–4 via the count ℰ, (7) |
| iii-cyc-β | `s_B ≥ 4`, `S/U` cyclic, `2B ⊆ 2S+U` | CLOSED | L5 Thm 3.2 |
| iii-cyc-α | `s_B ≥ 4`, `S/U` cyclic, `2B ⊄ 2S+U` | CLOSED | L6 §2 |
| nc-Ω-β | `S/U` noncyclic, `Ω₁(S)=U`, `2B ⊆ 2S+U` | **CLOSED here** | §4 |
| nc-Ω-α | `S/U` noncyclic, `Ω₁(S)=U`, `2B ⊄ 2S+U` | OPEN | §5 (structure only) |
| nc-big | `S/U` noncyclic, `Ω₁(S) > U` | OPEN | §6 |

**Exhaustiveness.**

* `s_B = [S:U]` is a power of 2.
* `s_B = 2` is covered by L4b together with L6 (i) and (ii); the L6 review
  confirms that the binary rows are exhausted.
* For `s_B ≥ 4`, `S/U` is either cyclic or noncyclic.
* `U ≤ Ω₁(S)` always holds, because `U ≤ S` and `U` is elementary. So the
  case `Ω₁(S) = U` and the case `Ω₁(S) > U` exhaust the noncyclic cells.
* Within `Ω₁(S) = U`, the β/α split is a dichotomy.

**Note on the binary rows.** The closure of s2-(i) and s2-(ii) is the §4 ℰ-count
finish of L6, which the L6 review accepted. It does **not** use L6 §5a. The
"shorter proof via §§5a–b" advertised in the L6 header is withdrawn (§2).

## 2. Withdrawal of L6 §5a and its dependants

L6 §5a claimed `(t²d)⁴ = d⁴` and inferred that "an odd element of `N` has order
four" and `(9)`: `K(N) = K·Φ(N')`. The L6 review found two gaps.

1. **`t⁸ = 1` is not justified.** Expanding `(t²d)⁴` leaves `t⁸`-terms that
   are not shown to vanish.
2. **The fibres of `d ↦ d⁴` can be larger than its kernel.** On `D/K` this map
   is only a quadratic map with polar form `q`. A quadratic map can have fibres
   of different sizes. For example, `Q(x) = x₁x₂ + x₁ + x₂` on `F₂²` has one
   preimage of 0 and three preimages of 1. So "the fourth power is constant on
   a coset" does not follow from bilinear data.

**Decision.** We do not repair §5a. We withdraw:

* L6 §5a;
* identity (9);
* the "second finish" in §5b, which uses (9);
* every row condition in L6 §9 that mentions "an odd element of order four" or
  (9).

None of the closures in §1 depends on them:

* L6 §2 (iii-cyc-α) uses Lemma CT and the line argument;
* L6 §§3–4 use the odd-square lemma (4)/(5) and the count ℰ.

The other parts of L6 §§5b–8 make no claim of closure. In §6 they appear only as
unverified search filters.

## 3. Splitting `(iii-nc)` by `Ω₁(S)`

Assume `s_B ≥ 4` and `S/U` noncyclic. Then exactly one of the following holds:

* **nc-Ω:** `Ω₁(S) = U`;
* **nc-big:** `Ω₁(S) > U`.

Within nc-Ω, let `B_0 := {b ∈ B : 2b ∈ 2S + U}`. This is a subgroup and an
`M`-submodule, and it contains `S` and `Ω₁(B)`. The sub-cells are:

* **nc-Ω-β:** `B_0 = B`, i.e. `2B ⊆ 2S + U`;
* **nc-Ω-α:** `B_0 < B`.

In the cyclic case, L5 Claim 2.1 *derived* `Ω₁(S) = U` from cyclicity. In the
noncyclic case it is an extra hypothesis, which is why the split is needed. Each
L5 argument used below uses cyclicity **only** through `Ω₁(S) = U`. The proofs
are reproduced in full so that the point can be checked.

## 4. Cell nc-Ω-β is impossible

Assume `Ω₁(S) = U` throughout this section. `S/U` may be cyclic or not.

**Lemma 4.1 (= L5 Claim 2.2, general form).** If `b ∈ B` and `2b ∈ U`, then
`b ∈ E`.

*Proof.* Let `g ∈ M`.

* `β_g b ∈ [B,M] ⊆ S`.
* `β_g` is additive, so `2·β_g b = β_g(2b)`.
* `β_g(2b) = 0`, because `2b ∈ U = C_B(M)`.

So `β_g b ∈ Ω₁(S) = U` for every `g`, i.e. `[b,M] ≤ U` and `b ∈ E`. ∎

**Lemma 4.2 (= L5 Claim 3.1, general form).** `B_0 ⊆ E + S`. In particular
`B_0 + T ⊆ E + T`, because `S ≤ T`.

*Proof.* Let `b ∈ B_0` and write `2b = 2s + u` with `s ∈ S`, `u ∈ U`. Put
`b' = b − s`. Then `2b' = u ∈ U`, so `b' ∈ E` by Lemma 4.1, and
`b = b' + s ∈ E + S`. ∎

**Theorem 4.3 (closes nc-Ω-β).** If `Ω₁(S) = U`, then `2B ⊄ 2S + U`.

*Proof.* Suppose `2B ⊆ 2S + U`. Then `B_0 = B`, so Lemma 4.2 gives
`B = E + S ⊆ E + T`. This contradicts the E-lemma `E + T ≠ B`. ∎

*Remark.* Theorem 4.3 uses only:

* `U = C_B(M)`;
* `[B,M] ⊆ S ≤ T`;
* `Ω₁(S) = U`;
* the E-lemma.

It does not use cyclicity, `s_B ≥ 4`, or the line isomorphisms. It therefore
gives a uniform proof of L5 Thm 3.2 as well, since in the cyclic case
`Ω₁(S) = U` follows from L5 Claim 2.1.

## 5. Structure of nc-Ω-α (the cell is not closed)

Assume `Ω₁(S) = U` and `B_0 < B`.

**5.1 (doubling).** The map `s ↦ 2s` gives `S/U ≅ 2S`, because its kernel is
`Ω₁(S) = U`. The map `δ : B → S/(2S+U)`, `b ↦ 2b + (2S+U)`, is an
`M`-homomorphism with kernel `B_0`. Hence

    B/B_0  ↪  S/(2S+U)  ≅  (S/U)/2(S/U),

an elementary abelian group of rank `d(S/U) ≥ 2`. Its order is the number of
cyclic factors of `S/U`.

**5.2 (the image of `B_0` is small).** By Lemma 4.2, `B_0 + T ⊆ E + T`, and
`E + T < B` by the E-lemma. So the image of `B_0` in `V = B/T` is `0` or a
single line. That line is the "E-direction" when it is nonzero. In particular
`[B : B_0 + T] ≥ 2`.

**5.3 (index two forces alignment).** If `[B:B_0] = 2`, then:

* `T ≤ B_0`;
* `B_0 = E + T`;
* `B_0/T` is the unique line of `V` containing the image of `E`.

*Proof.* If `T ⊄ B_0`, then `B_0 + T = B`, contradicting 5.2. So `T ≤ B_0`, and
`B_0 = B_0 + T ⊆ E + T < B`. Both `B_0` and `E + T` are proper subgroups
containing `B_0`, and `B_0` has index 2. Hence `E + T = B_0`. ∎

This is the noncyclic analogue of L5 4.1–4.2, the entry point of the L6 §2
closure of iii-cyc-α. **The L6 §2 argument does not transfer.** It used the
decomposition `B = ⟨b_*⟩ + E_0` and the fact that `M` acts on `S/U` by scalars
(`g r = u_g r + e_g`). Both rely on `S/U` being cyclic. When `S/U` is
noncyclic, `M` acts on `S/U` through a 2-group of automorphisms that need not
be scalar. In that case the single element `b_*` and the scalar `u_g` are not
available.

**5.4 (why inequality (1) does not close nc-Ω).** Write `A = Φ(D)`. With
`Ω₁(S) = U`, doubling bounds `[A∩S : A∩R]` below by `2^ℓ / |2S ∩ R|`. In the
cyclic case `|2S∩R| ≤ 2`, which made (1) sharp. In the noncyclic case
`2S ∩ R` can have order `≥ 4`, so no contradiction with (1) follows.

**Sub-cells of nc-Ω-α.** These are exhaustive and none is closed. Let
`ρ := rank δ(B) ≤ d(S/U)`.

* **nc-Ω-α1:** `[B:B_0] = 2`. Then 5.3 holds, so `T ≤ B_0 = E + T`.
* **nc-Ω-α2:** `[B:B_0] ≥ 4`. Then `ρ ≥ 2`, and the image of `B_0` in `V`
  has order `≤ 2`.

## 6. Cell nc-big (`Ω₁(S) > U`)

The only fact proved here is the following.

**6.1.** `M` acts on the elementary 2-group `Ω₁(S)/U` through the 2-group
`M/H`, so it has a nonzero fixed point `x + U`. Then `[x,M] ≤ U`, so
`x ∈ E ∩ S ⊆ E ∩ T`, and `x ∉ U`. Hence `E ∩ T > U`.

This does not contradict the E-lemma, which concerns `E + T` and not `E ∩ T`.
No closure was found. In particular, Lemma 4.1 fails here, because `β_g b` may
be a non-central involution of `S`.

## 7. Residual list and search filters (YES direction)

Open cells: **nc-Ω-α1, nc-Ω-α2, nc-big.** A witness must satisfy every original
leaf hypothesis, including the three line isomorphisms, and the following.

* `s_B ≥ 4` and `S/U` noncyclic.
* (1): `|A∩S_*| ≥ 2|A∩S|`.
* If `Ω₁(S) = U`, then `2B ⊄ 2S+U`, and 5.2/5.3 hold.
* If `Ω₁(S) > U`, then `E ∩ T > U`.

The following L6 conditions are **unverified**. They may be used only as
filters, never as proofs:

* §5b (first finish only);
* §5c (`C² ≤ Z(D) ⇒ exp P | 4` when the class is ≤ 3);
* §6 class bounds (`cl(P) ≤ ℓ+4`, or `≤ 6` if `E ⊄ T`);
* §7 power cut;
* §8 `E_+` cut and (13).

Every clause involving L6 §5a or (9) is deleted.

## 8. GAP screen (local)

`pl7_local.g` (driver `pl7_r64.g`/`pl7_r128.g`) enumerates the following:

* nonabelian `M` of order 32, 64 or 128 with `Z(M)` elementary;
* abelian normal `B` with `|B| ≥ 16` and `C_B(M) = Z(M)` (playing `U`);
* `S = U·B²·[B,M]` with `[S:U] ≥ 4` and `S/U` noncyclic;
* FI: `[B:C_B(g)] ≥ 4` for `g ∉ H`;
* a normal `D` with `M/D ≅ C₂²`, `[B:B∩D] = 4`, `S ≤ D` and `E + (B∩D) ≠ B`.

For each such instance it tests Theorem 4.3: whether `Ω₁(S) = U` together with
`2B ⊆ 2S+U` ever occurs (counter `beta`, expected 0).

Results:

* Orders 32 and 64: **no local instance exists** (`inst = 0`). Noncyclic
  `S/U` together with FI and the E-lemma configuration needs `|M| ≥ 128`.
* Order 128: see the result line appended below.

These are local screens of single-module implications, not simultaneous
witnesses of the leaf.

**Order-128 result** (`pl7_r128.out`, run time < 10 min):

* `inst = 13`: groups 128/437–445 have `|B| = 64`, `|U| = 4` and `S/U ≅ C₂²`;
  groups 128/2022–2025 have `|B| = 32` and `|U| = 2`.
* `omU = 9` (nc-Ω) and `omBig = 4` (nc-big, the 2022–2025 family).
* **`beta = 0`**: no instance contradicts Theorem 4.3. All 9 nc-Ω instances lie
  in nc-Ω-α.
* In all 13 instances `Φ(M) ≤ H`.

These are local models only. None is claimed to extend to a full `P`.

