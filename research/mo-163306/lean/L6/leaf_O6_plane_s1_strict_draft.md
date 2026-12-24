# L6 draft — leaf `leaf_O6_plane_s1_strict` (independent attempt, uniform direction)

Status: **not closed.** This draft proves a new uniform reduction that
applies to all four L5 residual cells (S2-full, S2-partial, S4b-full,
S4b-partial): an exact formula for the common weight in terms of
`n`, `j`, `|I|`, which in the two *full* cells forces
`P ∈ CD(P)`, `D ∈ CD(D)`, `H_D = D` and `Z(D) = UW`, and in the two
*partial* cells gives the index bounds `[I:U] ≥ n`, resp. `[I:R] ≥ n`.
No residual cell is eliminated outright. All inputs are either leaf
hypotheses, accepted L3/L5 facts (`L3/leaf_O6_draft.md` §1, §8;
`L5/leaf_O6_plane_s1_strict_draft.md` §5, accepted in
`L5/leaf_O6_plane_s1_strict_review.md`), or standard CD-lattice facts.
Nothing from the CONTEXT.md do-not-cite list is used.

## 0. Setting and notation (as in L5 §5)

Leaf hypotheses: Branch (1,1), `b = 2`, independent characters,
plane, `s = 1`, `m(M) = 4 m(D)`, `K_M D = M`, `K_M ∩ D ≤ H_D`,
`[K_N D : D] = 2`, image of `H_N` in `N/D` of order `j ∈ {2,4}`.

`D = M ∩ N`, `M/D ≅ C2²`, `N/D ≅ C4` (generator `tD`), `P = MN`, so
`|M| = |N| = 4|D|` and `|P| = 16|D|`.
`C = K_M`, `H_M = C_P(C) = C_M(C)`, `B = K_N`, `H = H_N = C_N(B)`,
`I = B ∩ C`, `T = C ∩ D`, `T_0 = C ∩ H`.
`U = Z(M)`, `W = Z(N)`, `R = Z(P)`, `[U:R] = [W:R] = 2`, `U ∩ W = R`,
`S = Ω₁Z(D) = UW`, `|S| = 4|R|` (s = 1).
`F = H_M ∩ D`, `L = H ∩ D`, `X = F ∩ L`, `q = [H_M:F]`,
`j = [H:L]`, `n = [D:FL]`, `a = [T:I]`, `k = [T_0:I]`.
`m := m(P) = m(M) = m(N)` (Branch (1,1) weights, L3 §8), and
`m(D) = m/4` (leaf hypothesis `m(M) = 4m(D)`).

From L5 §5: `(H_M H, I)` is a CD pair of `P` (join of `(H_M, C)` and
`(H, B)`), `q = 4` (from L5 §5: `[H_M:X] = 4a` and `[F:X] = a`, so
`[H_M:F] = 4`, i.e. `H_M D = M`), `U ≤ I` if `j = 2`, `U ∩ I = R` if
`j = 4`, and in the full product case `n = 1` one has `I = U`
(`j = 2`) or `I = R` (`j = 4`).

L5 residual cells (all with `|P| ≥ 32768`):

| cell | data |
|---|---|
| S2-full | `j = 2`, `n = 1`, `I = U`, `T_0/U` noncyclic, `4 ≤ k ≤ a` |
| S2-partial | `j = 2`, `n ≥ 2`, `U ≤ I` |
| S4b-full | `j = 4`, `n = 1`, `I = R`, `8 ≤ k ≤ a` |
| S4b-partial | `j = 4`, `n ≥ 2`, `U ∩ I = R` |

## 1. The product formula

**Lemma 1.1.** `H_M H ∩ D = FL` and `[P : H_M H] = 4n/j`.

*Proof.* Let `x = h' h ∈ D` with `h' ∈ H_M ≤ M`, `h ∈ H ≤ N`. Then
`h = h'^{-1} x ∈ M ∩ N = D`, so `h ∈ L`, and `h' = x h^{-1} ∈ D`, so
`h' ∈ F`. Hence `H_M H ∩ D ⊆ FL`; the reverse inclusion is clear.
Since `H_M ∩ H ≤ M ∩ N = D`, `H_M ∩ H = X = F ∩ L`. Therefore

`|H_M H| = |H_M||H|/|X| = q j |F||L|/|X| = q j |FL| = q j |D|/n`,

and with `q = 4`, `|P| = 16|D|` we get `[P:H_M H] = 4n/j`. ∎

(Consequently `n ∈ {1,2,4}` for `j = 4` would need `n | 4`; in general
`4n/j` is an integer, `n` a power of two.)

**Lemma 1.2 (weight formula).** In every cell of the leaf

`m = |H_M H| |I| = j |I| |P| / (4n)`, and hence `j |I| ≥ 4n |R|`.

*Proof.* `(H_M H, I)` is a CD pair of `P`, so `m = |H_M H||C_P(H_M H)| =
|H_M H||I|`; insert Lemma 1.1. Every group `G` has
`m(G) ≥ |G||Z(G)|` (the pair `(G, Z(G))`), and `Z(P) = R`. ∎

Equivalently `m(D) = m/4 = |D| · j|I|/n`, and since
`m(D) ≥ |D||Z(D)| ≥ |D||S| = 4|D||R|` this is the same inequality.

## 2. The full cells: P and D are their own CD-tops

**Proposition 2.1.** In S2-full and S4b-full:

1. `m(P) = |P||Z(P)| = |P||R|`, i.e. `P ∈ CD(P)` (`H_P = P`, `K_P = R`);
2. S2-full: `H_M H = C_P(U) = K := M⟨t²⟩` (index 2) and `C_P(K) = U`;
   S4b-full: `H_M H = P`;
3. `m(D) = |D||S|`, hence `Z(D) = S = UW` (elementary abelian, order
   `4|R|`) and `D ∈ CD(D)`; in particular `H_D = D`, `K_D = UW`;
4. `m(M) = 2|M||U|`, `m(N) = 2|N||W|`; every abelian `Y ≤ D` has
   `|Y|² ≤ 4|D||R|`, every abelian `Y ≤ P` has `|Y|² ≤ |P||R|`.

*Proof.* (1) S2-full: `j|I| = 2|U| = 4|R|` and `n = 1`, so Lemma 1.2 gives
`m = |P||R|`. S4b-full: `j|I| = 4|R|`, `n = 1`, same conclusion.
(2) `[P:H_M H] = 4n/j` is 2, resp. 1. For S2-full, `I = U` and the
CD pair `(H_M H, I)` give `H_M H = C_P(I) = C_P(U)`; `C_P(U) = K`
(index two, `[u,t] = z ∈ R`, L5 §1/§2) and `C_P(K) = C_P(H_M H) = U`.
(3) `m(D) = m/4 = 4|D||R| = |D||S| ≤ |D||Z(D)| ≤ m(D)`, using
`S ≤ Z(D)`. So equality throughout: `Z(D) = S` and `(D, Z(D))` is CD.
Since `D` is then the top of `CD(D)`, `H_D = D` and `K_D = Z(D)`.
(4) `|P| = 4|M|`, `|U| = 2|R|`: `m = 4|M||R| = 2|M||U|`; same for `N`.
Abelian `Y`: `Y ≤ C(Y)` so `|Y|² ≤ |Y||C(Y)| ≤ m(·)`. ∎

**Corollary 2.2.** In the full cells, `T ≤ C` abelian gives
`|T|² ≤ |D||S|` and `|C|² ≤ |P||R|` (the same bound since `[C:T] = 4`);
`B` abelian likewise. The leaf hypothesis `K_M ∩ D ≤ H_D` becomes vacuous.
Every member of `CD(M)` lies in `CD(P)` with `C_P(Y) = C_M(Y)` (because
`m(M) = m(P)`), and every member of `CD(P)` contains `R`; `CD(P)` has
top `P`. For S2-full, `U ∈ CD(P)` with partner `K`; for S4b-full,
`I = R` is the bottom of `CD(P)` and `H_M H = P` is its top.

**Remark (why this is not a contradiction by itself).** A group that is
its own CD-top may contain an index-4 normal subgroup of the same
weight (extraspecial `2^{1+4}` with an abelian maximal subgroup of order
8, which is index 4 and has weight `64 = m`). The GAP screen §4 checks
order 64 for nonabelian such subgroups. So the full cells need a
further argument; L4b-type descent via `H_P` is unavailable because
here `H_P = P` (this is the analogue of branch O3 of the (2,1) tree,
but for rank (1,1); the O3 closures (`L2/leaf_O3_draft.md`,
`L3/leaf_O3_I_na_draft.md`) use `D f(D)` and exterior involutions in the
(2,1) setting and do not transfer verbatim).

### 2.1 Suggested route for closing the full cells (not completed)

With `D ∈ CD(D)`, `Z(D) = UW` and `A = H_D = D`, L3 §8's strict-weight
pair `(A C, K_*) = (M, U)` has weight `|M||U| = m/2`, consistent. The
remaining open points are:

* compare `C_D(F) ⊇ T` with the bound `[C_D(F):T] ≤ 4` from
  `|F||C_D(F)| ≤ m(D) = 4|F||T|`;
* in S2-full combine `C_P(K) = U` with `[C,N] ≤ I = U` (L5 (12)) to get
  `[C, N] ≤ U`, `C^2 ≤ T_0`, and then try the class/Frattini comparison
  `Φ(M) = Φ(D) J_M` vs `Φ(D) J_N < Φ(N)` (L5 (6)) using now `Z(D) = UW`;
* in S4b-full, `C_P(H_M H) = R` means `I = R` is the bottom of `CD(P)`;
  combine with `[T_0:I] = k ≥ 8` and `T_0 ≤ C ∩ H`.

## 3. The partial cells: index bounds

**Proposition 3.1.** In S2-partial, `[I:U] ≥ n ≥ 2`, and
`[P:H_M H] = 2n ≥ 4`. In S4b-partial, `[I:R] ≥ n ≥ 2`, and
`[P:H_M H] = n ≥ 2`. Moreover in both,
`|Z(D)| ≤ m(D)/|D| = j|I|/n`, with equality iff `D ∈ CD(D)`.

*Proof.* Lemma 1.2: S2-partial `2|I| ≥ 4n|R| = 2n|U|`; S4b-partial
`4|I| ≥ 4n|R|`. The rest is Lemma 1.1 and `m(D) ≥ |D||Z(D)|`. ∎

**Corollary 3.2 (sub-split of partial cells).** Each partial cell splits
exhaustively as

* `P-top`: `m = |P||R|` (equality in Lemma 1.2): then exactly as in §2,
  `D ∈ CD(D)` and `Z(D) = S`; S2: `[I:U] = n`, S4b: `[I:R] = n`;
* `P-strict`: `m > |P||R|`: then `[I:U] > n` (S2), `[I:R] > n` (S4b),
  i.e. `[I:U] ≥ 2n`, resp. `[I:R] ≥ 2n` (all indices are powers of 2).

In `P-strict`, since `I ≤ T ≤ D` is centralized by `C` and `B`
and `[T:I] = a`, `|T| ≥ 2n a |U|` (S2) resp. `|T| ≥ 2n a |R|` (S4b).

## 4. GAP screen

Script: `L6/o6strict_cdcheck.g` (SmallGroups of order 64). For each
nonabelian `G` with `m(G) = |G||Z(G)|` and each normal `M` of index 4
with `m(M) = m(G)` it checks `C_G(Y) = C_M(Y)` for all `Y ∈ CD(M)`
(used in Cor. 2.2) and lists the nonabelian such `M`.
Result: see the final section (filled from the run).

**Run result (order 64):** 541 (G, M) pairs tested, 0 failures of
`C_G(Y) = C_M(Y)` for `Y ∈ CD(M)`; **no** nonabelian equal-weight
index-4 normal `M` inside a CD-top `G` of order 64. This does **not**
extend to a lemma: `G = 2^{1+4}_+ × D8` (order 256) is a CD-top
(`m = 32·2·8·2 = 1024`) and `M = A × D8` with `A ⊴ 2^{1+4}_+` abelian
of order 8 is nonabelian, of index 4, and has `m(M) = 64·16 = 1024`.
There `G/M ≅ C2²`; whether a cyclic quotient `G/M ≅ C4` (our
`P/M ≅ N/D`) together with a C2² quotient `G/N` of equal weight can be
excluded for CD-tops is a natural next lemma for the full cells
(untested beyond order 64: the order-128 screen exceeds the run cap).

Lemmas 1.1/1.2 are elementary identities (Dedekind-type product formula
plus `m(G) ≥ |G||Z(G)|`) and need no screen.

## 5. Residual cells after this draft

| cell | status |
|---|---|
| S2-full | OPEN; now with `P ∈ CD(P)`, `H_M H = K = C_P(U)`, `Z(D) = UW`, `H_D = D` |
| S4b-full | OPEN; now with `P ∈ CD(P)`, `H_M H = P`, `I = R = bottom`, `Z(D) = UW`, `H_D = D` |
| S2-partial.Ptop | OPEN; `[I:U] = n ≥ 2`, `P ∈ CD(P)`, `Z(D) = UW` |
| S2-partial.Pstrict | OPEN; `[I:U] ≥ 2n ≥ 4` |
| S4b-partial.Ptop | OPEN; `[I:R] = n ≥ 2`, `P ∈ CD(P)`, `Z(D) = UW` |
| S4b-partial.Pstrict | OPEN; `[I:R] ≥ 2n ≥ 4` |

No leaf closure is claimed.
