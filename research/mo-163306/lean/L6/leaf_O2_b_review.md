# L6 adversarial review — `leaf_O2` generator b

**Verdict: major.** The leaf is not closed. Lemma S★ and Corollary Λ4 are proved, and Λ2 is a correct conditional scheme. The stated Lemma Λ(1), Corollaries Λ1 and Λ3, and the necessary conditions (N1)–(N2) are not proved: they rest on the false citation `K_i ≤ C ≤ A*`. Do not adopt those statements. A K_i-free repair of Λ1/Λ3 does follow from the written collection identity; it is recorded below as a repair, not as the claim made in the draft.

## Mechanical screen

Re-ran `leaf_O2_b_lambda.g` in GAP 4.16.1 (order 64, nonabelian groups only). Exit 0. Counts match the existing `.out`:

`(markings, H, y-class square in Ψ, not, odd values equal, bad) = (3920, 10752, 31680, 576, 31680, 0)`, time 188265. No `BAD` line. The script defines `Ψ = Φ(B)[B,G]G'` and says so: it never inserts `K_i`, never builds CD data, and skips abelian groups. It supports the K_i-free identity below. It does not support the stated lemma.

Independent screen `leaf_O2_b_centre.g` (same markings and the same normal `H ≤ K`): `Centre(H) ≤ A* = H∩D` fails on **every** one of the 10752 markings of `H`, and `Centre(B_i) ≤ A*` fails on every one of the 32256 pairs `(H, G_i)`. Sample: `SmallGroup(64,193)`, `|Centre(H)|=16`, `|Centre(H)∩A*|=2`. Output: `leaf_O2_b_centre.out`. These are shape tests, not witnesses (no CD optimality; `|P|=64` is below the O2 range). They show that the R·2a quotient shape does not force the inclusion the draft treats as proved.

## What is cited, and what is actually proved

The residual list in §1 matches `CASETREE.md` L5 and the L5 review: (α)/(β), γ1, γ2b, aligned orientations, and a short-class swap are already closed in R1.2a/R3.2a; the 20 cells are the three support rows crossed with two `e'`-types and `q∈{2,4}`; the eight other L3 rows stay open. The draft does not use a do-not-cite item. The level-two `t^4` suggestion is correctly marked unverified. No nilpotency-length step. No claim that an overgroup isomorphism preserves `N`, `M`, `D` or `A*`.

Accepted structure, L5 review §2 and L4b Lemma Z (the review, not the L4b draft's side remarks):

* `A* = H∩D`, `[D:A*]=2`, `HD=K`, `P/A*` abelian of type `C4×C2³`, so `P' ≤ A*`.
* (Sq1) `g∉K ⇒ g² ∈ t²A*`; (Sq2) `g∈K ⇒ g² ∈ A*`.
* `B_i/A* ≅ C2²`, so `Φ(B_i) ≤ A*`. `G_i' ≤ P' ≤ A*`.
* `K_i = C(W∩K_i)` with `C ≤ K_i ≤ CW`, and `Z(G_i) = W∩K_i` of index 2 in `W`. Since `R = C∩W` and `|Z(G_i):R|=2`, the second factor is not contained in `C`. Thus `K_i` properly contains `C`.

The draft's sentence “Also `K_i ≤ C ≤ A*`” reverses the first inclusion. The parenthetical it cites is L5 review §5: “The weak order bound there is harmless (`C≤A*`)”. That sentence is about the L5 draft's unused `|P|≥256` filter. The same review says not to adopt §§4–5, and it never proves `C ≤ D` or `C ≤ A*`. L4b's phrase “contained in `C ≤ D`” is about the commutator `J`, which the L5 review correctly places in `R∩D`, not about `C` itself. `|W:K_i∩W|=2` by Lemma Z(4); the draft's “`≤ 4`” is a misquote of that order bound.

Lemma Z(1) identifies `C` with `C_P(H)`. Then `Z(H) = C∩H ≤ C`. The centre screen therefore also shows that this `C` escapes `A*` in every order-64 shape marking. That is not a theorem about CD-optimal witnesses, but it removes any reading on which the quotient shape alone supplies `K_i ≤ A*`.

## Lemma S★ — accept

The statement matches the L5 review's stronger closure. A structure-preserving isomorphism carries `B_i` to `B_j` and `K_i` to `K_j`, fixes the `ξy` class, and permutes `{y,ξ}`. If `Π` is invariant under those maps, fails on every `ξ`-class, and holds on the `y`-class of one overgroup, the image of that `y`-class cannot be `ξ`. Composition gives the same for every arrow, so every such isomorphism preserves `y`, carries `YC` to itself, and the accepted quotient proof applies. The remark that (b) then holds in every overgroup is correct. S★ does not by itself name a concrete cell.

## Lemma Λ as stated — reject (1) and (3)

The collection identity is right for the project's right conjugation: `(gb)² = g² b^g b = g² b² [b,g]^b`, and `(gh)² ≡ g²h² (mod G')` because `G/G'` is abelian. So `g ↦ g²` is a homomorphism modulo any normal subgroup of `B_i` that contains `Φ(B_i)` and `G_i'`. Naturality of that map, for data built from `B_i` and `K_i`, is the L5 intrinsic-top/kernel rule.

(1) and (3) additionally need `Ψ_i = Φ(B_i)K_i G_i' ≤ A*`. Only `Φ(B_i)` and `G_i'` are known to lie in `A*`. The line “`K_i ≤ A*`” is the false citation above. Without it, `λ_i(ξ) ∉ A*/Ψ_i` is not a defined comparison, and `t² ∉ Ψ_i` is not proved. (2) and (4), read as statements about a subgroup that merely contains `Φ(B_i)` and `G_i'`, are fine; read as stated, with this `Ψ_i`, they do not yield (3).

## Corollaries

**Λ1, stated — reject.** `Π(c): λ(c)=0` needs `λ(ξ)≠0`, which is Λ(3). The screen's 31680/576 split is for the smaller subgroup `Φ(B)[B,G]G'`, not for `Φ(B)K_i G'`. Closing the larger set `{d² ∈ Φ(B_i)K_i G_i'}` is a strictly bigger claim and is not proved.

**Λ3, stated — reject.** `[B_i:A*]=4` is proved, but `[B_i:Ψ_i]=4` forces `Ψ_i=A*` only after `Ψ_i ≤ A*`. The rank lower bound `rank(B_i/Φ(B_i)K_i G_i') ≥ 3` is not a necessary condition on survivors.

**Λ2 — accept as a scheme, not as a listed cell.** If `T_j ≤ B_j` is defined from `(G_j,B_j,K_j)` and one has an independent proof that `T_j ≤ A*` for every `j`, then a `y`-square in `T_i` is an S★ property: every `ξ`-square lies in `t²A*`, disjoint from `A*`. No such concrete `T` is exhibited. In particular `T=K_i` is not available. (N4) may be kept only in this conditional form.

**Λ4 — accept, in all 20 cells.** This argument never uses `K_i`. `Y_y = G_i∩K`, and `Y_y/A*` is elementary: (Sq2) puts squares in `A*`, and `Y_y' ≤ G_i' ≤ A*`. Hence `Φ(Y_y) ≤ A*`. The class representative `t` lies in `Y_ξ`, so `t² ∈ Φ(Y_ξ)\A*`. Thus `Φ(Y_ξ) ≰ Φ(Y_y)` in every `G_i`. The comparison `Φ(Y_c) ≤ Φ(Y_{c'})` is intrinsic (fixed-space codimensions separate `ξy` from the unordered short pair). S★ closes the sub-cell `Φ(Y_y) ≤ Φ(Y_ξ)` of each of the 20 residual (γ)-cells. The opposite inequality is impossible, so a survivor has incomparable Frattini subgroups. That is (N3), and it is the only new necessary condition in §4 that survives.

## Repair (not the stated lemma)

Put `Ψ₀,i = Φ(B_i)G_i'`. Then `Ψ₀,i ≤ A*`, and `λ₀(gB_i)=g²Ψ₀,i` is an intrinsic homomorphism `Q_i → B_i/Ψ₀,i`. (Sq1) gives `λ₀(ξ), λ₀(ξy) ∉ A*/Ψ₀,i`; (Sq2) gives `λ₀(y) ∈ A*/Ψ₀,i`. Therefore, in each of the 20 cells:

* if `d² ∈ Ψ₀,i` for some `i`, S★ applies (`Π(c): λ₀(c)=0`);
* if `[B_i:Ψ₀,i]=4`, then `Ψ₀,i=A*`, so `d² ∈ Ψ₀,i`, and the same closure applies.

The GAP screen is exactly this `Ψ₀` (with `[B,G]` written out) and returned `bad=0`. Do not enlarge `Ψ₀` by `K_i`, `Z(H)`, or `Z(B_i)`.

## Necessary conditions and residual list

(N1) and (N2) use the rejected `λ`. Drop them. (N5) and (N6) are the L5 review's count constraints, already in force; they are not new closures. (N3) stands. (N4) stands only when a concrete intrinsic `T ≤ A*` has been proved.

Still open inside each of the 20 cells: `d² ∉ Φ(B_i)G_i'`, `[B_i:Φ(B_i)G_i'] ≥ 8`, `Φ(Y_y)` and `Φ(Y_ξ)` incomparable, and no proved intrinsic `T ≤ A*` containing a `y`-square, together with the L5 conditions (genuine 2+1 split, no short-class swap, the three support rows, and the two `e'`-types). The eight rows R1.1, R1.2b, R1.3, R2.2, R2.3, R3.1, R3.2b, R3.3 are untouched.

The obstruction paragraph in §5 is an accurate description of why a swap can move `A*` and is not a proof. Nothing in §§5–7 closes another cell.
