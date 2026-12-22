# Audit of r7_yes review_2.md (draft_2.md)

Model id: grok-4.7

Independent sceptic audit. The three load-bearing stamps in the review's "Independent proof checks" are Proposition 7 (with Corollary 8), Lemma 3, and Lemma 5. Each is re-derived below. GAP spot-checks are in `audit_spot.g` and `audit_ids.g` (both completed; no process was stopped).

**Verdict on those stamps: minor.** All three conclusions survive in the scope the review stated. The reviewer's own write-up of the abelian step in Lemma 5 is not a proof. That is the only load-bearing gap they missed. Their coverage corrections (issues 1–3 of the review) are right on the IDs sampled here.

## 1. Proposition 7 and Corollary 8 — re-derived, stand

Standing hypotheses: F1 or F2 as in draft 2, `(P, M_1, N)` a witness, so `M_1 ≅ N`, and the prior bounds `|N'| < |P'|` (round 1 Theorem B) and `|N'| ≥ 16` (round 6). The second bound was not re-proved.

**(1).** `N = ⟨D, ẑ⟩` with `D ◃ N` and `N/D` cyclic, split or not. The standard identity `N' = D'[D, ẑ]` holds: `L := D'[D, ẑ]` is `ẑ`-invariant, `D/L` is abelian and centralised by `ẑ`, so `N/L` is abelian. Thus `ẑ` acts trivially on `W = D/N'`. `N ◃ P` in both constructions (`V` normalises `D` and commutes with `ẑ`), so `N' char N` is normal in `P` and `A_4`-invariant.

The kernel of `A_4` on `W` is `1`, `V` or `A_4`. If it contains `V`, then in `P/N'` the images of `b, c` centralise `W` and `ẑ` (direct product before the central F2 relation; the relation stays central by Lemma 6, which was re-checked and is not repeated). They commute with each other, so `P/N'` is abelian and `P' ≤ N'`, contradicting Theorem B. Hence the action is faithful.

`|A_4| = 12` must divide `|Aut(W)|`. GAP: `|Aut C_2| = 1`, `|Aut C_4| = 2`, `|Aut C_2^2| = 6`, `|Aut C_8| = 4`, `|Aut(C_4 × C_2)| = 8`, `|Aut C_2^3| = 168`. No abelian group of order less than 8 works, and among order 8 only `C_2^3` is possible. GAP finds two conjugacy classes of embeddings `A_4 ↪ GL(3,2)`, so the equality case is realised. Thus `|W| ≥ 8`, with equality only for `W ≅ C_2^3`.

**(2).** `|D| = |W| |N'| ≥ 8 · 16 = 128`, so `|P| ≥ 2048`. If `|D| = 128` then both bounds are equalities, `W ≅ C_2^3`, `Φ(D) = D'D^2 ≤ N'`, and `D/Φ(D)` surjects onto `D/N'`, so `d(D) ≥ 3`.

**(3).** In `P/N'`, `ẑ` centralises `W` and `V`, and `W` is abelian, so `(P/N')' = [W, V]`. For `M_1 = D⟨bẑ^2, c⟩`, `bẑ^2` acts on `W` as `b` because `ẑ` acts trivially and commutes with `b`. The identity `[w, bc] = [w, c][w, b]^c` is general (no centrality). `c` normalises `M_1'`, so the image of `M_1'` contains `[W, b]`, `[W, c]` and `[W, bc]`. Since these lie in abelian `W`, `M_1'N' = P'` and `|N' : J| = |[W, V]|` once `|M_1'| = |N'|`.

If `W = 𝔽_2^3`, write `I` for the augmentation ideal of `𝔽_2[V]`. Then `[W, V] = WI`. For `V = C_2^2` one has `(b-1)^2 = (c-1)^2 = 0` and the two generators commute, so `I^3 = 0`. Nakayama gives `WI ≠ W` if `W ≠ 0`. Faithfulness gives `WI ≠ 0`. So `|[W, V]| ∈ {2, 4}` and `|J| ∈ {4, 8}`. GAP: both dimensions occur (`dim = 1` and `dim = 2`). The set `{4, 8}` cannot be shrunk by module theory alone.

**(4), F1 only.** `⟨z⟩ ∩ D = 1` and `z` acts trivially on `W`, and `z^2 ∉ N'` (else `z^2 ∈ ⟨z⟩ ∩ D = 1`). So `N^{ab} ≅ W × C_4`. `M_1 = D ⋊ Q` with `Q ≅ C_2^2` and `M_1' = D'[D, Q] ≤ D`, so `M_1^{ab} ≅ D/M_1' × C_2^2`. A witness forces `W × C_4 ≅ D/M_1' × C_2^2`. For `W ≅ C_2^3` the invariant factors of `C_4 × C_2^3` match `X × C_2^2` with `|X| = 8` only for `X ≅ C_4 × C_2`. GAP: `C_8 × C_2^2` and `C_2^3 × C_2^2` do not match; `C_4 × C_2 × C_2^2` does.

**Corollary 8** is exactly (2). It does not use the enumeration caps. It does use `|N'| ≥ 16`.

**Spot-check on `D = SG(128,1617)`, F1 action 1** (rebuilt here, not copied from the review): `|P| = 2048`, `|P'| = 64`, `|M_1'| = |N'| = 16`, `|J| = 4`, `P' = M_1'N'`, `W ≅ C_2^3`, both abelianisations `C_2^3 × C_4`, `D/M_1' ≅ C_4 × C_2`, no element outside `N` centralises `W`, `|[D, P]N'/N'| = 4 = |N' : J|`, and both centraliser equalities hold. So every numerical prediction of Proposition 7 holds on the best near-miss, and the kernels still fail: `M_1'` is abelian of type `C_4 × C_2^2` while `N'` is nonabelian with abelianisation `C_2^3`, classes are 3 and 5, and `c_1(M_1) = 160`, `c_1(N) = 112` (identity included) while `|Ω_1| = 256` on both. Proposition 7 is necessary and not close to sufficient.

## 2. Lemma 3 — re-derived, stands in the stated scope

Let `τ` be cycling and fix `D`, and let `M = M_0` be the unique complement of `⟨ā^2⟩` fixed by `τ` (Lemma 2; the fixed-point count was re-checked: an order-3 element of `GL_2(2)` has irreducible polynomial `x^2+x+1`, so `1-L` is invertible, one fixed graph, one orbit of length 3).

`M_0/D ≅ P/N` `τ`-equivariantly, so `τ` cycles the three subgroups `H_i` strictly between `D` and `M_0`. They are isomorphic. Round 6 YES Theorem 8, whose proof was read, not merely cited for the slogan, then gives a witness `(N, D, φ(D))` of order `|P|/4`: `N/D ≅ C_4`, `N/φ(D) ≅ M_0/D ≅ C_2^2`, both kernels normal and isomorphic, and the three subgroups between `φ(D)` and `N` are the `φ(H_i)`. The hypothesis `G_1 ≅ G_2 ≅ G_3` is not required for that theorem; cycling supplies it anyway, so `(P, M_0, N)` is itself a witness.

A minimal witness therefore cannot have `M = M_0`. If `|P| ≤ 2048` then the descended witness has order `≤ 512`, excluded by the supplied census. That census was not rerun. For 2-groups, draft 1's `|P| < 4096` is the same cutoff. Round 6 Corollary 9(2) (`|P| ≥ 4096` if a cycling automorphism stabilises `M`) is the same arithmetic: the next admissible descended order is 1024, so the ambient order is at least 4096. No contradiction between the two write-ups.

## 3. Lemma 5 — conclusion stands; the reviewer's size argument does not

The two non-abelian restrictions are correct as written.

- If `ρ(z)^2 = 1`, then `bz^2` and `b` act by the same automorphism, both complements split and are isomorphic to `C_2^2`, and `d ↦ d`, `bz^2 ↦ b`, `c ↦ c` is an isomorphism `M_1 → M_0`. A witness then has `M_0 ≅ N`, so Lemma 3 applies.
- If `V ≤ ker ρ`, then `P = N × V` and `P' = N'`, contradicting Theorem B.

**Abelian `D`: the reviewer's counting step is false.** They transport `D ≤ N` to an abelian normal `F ◃ M_1` with `M_1/F ≅ C_4`, conclude `DF = M_1`, and that `M_1'` is central of exponent dividing 2. The centrality/exponent half can be completed, and is not the hole:

`Q ≅ C_2^2` is generated by involutions, so its image in `C_4` lies in `Ω_1(C_4)`. It cannot cover `C_4`, hence `DF = M_1` and `D/(D ∩ F) ≅ C_4`. Both factors are abelian and normal, so `M_1' = [D, F] ≤ D ∩ F`. That intersection is centralised by `D` and by `F`, hence `M_1' ≤ Z(M_1)`. Squares of `F` lie in `D` because `M_1/D` is elementary abelian, so `F^2 ≤ D ∩ F ≤ Z(M_1)`. In class at most 2, `[d, f]^2 = [d, f^2] = 1`. Thus `exp(M_1') | 2`. GAP: the identity `[d, z^2] = [d, z]^2` holds on generators for all 33 groups of order 32 with class `≤ 2` and `exp(G') | 2` (0 failures). A dihedral group of order 16 shows why the `F`-quotient is essential: an abelian cyclic normal subgroup of index 2 can have derived subgroup `C_4` not central. The compressed "thus" is recoverable; it is not free.

Transfer gives `N'` central of exponent 2. **Then** `[d, z^2] = [d, z]^2 = 1`, so `ρ(z)^2 = 1`. The review jumps to "`z^2` centralises `D`" without this identity, then counts. Once the identity is supplied, the `|ρ(z)| = 4` branch is already dead, at every order, and the remaining branch is the descent case above.

The size count does not close anything further. After `ρ(z)^2 = 1`, the solutions of `x^2 = 1` in `N` do form `D[2] × ⟨z^2⟩`, of order `2|D[2]|`. In `M_1` the same set contains `D[2]` and the split complement `Q`, with trivial intersection. That only forces the set to contain the **union**, of size `|D[2]| + 3`. This exceeds `2|D[2]|` only if `|D[2]| ≤ 2` (cyclic `D`). GAP: for `D ≅ C_4 × C_2^2`, `|D[2]| = 8` and `|D[2]| + 3 = 11 ≤ 16`. Containment of both subgroups is not impossible by size. Products `dq` lie in the set only if `Q` centralises `D[2]`, which was not proved and is not true for a general involutory action. **Do not cite this count.**

**What is actually proved.** In F1, abelian `D` and `M_1 ≅ N` imply `ρ(z)^2 = 1`, hence `M_1 ≅ M_0`, hence Lemma 3. So there is no F1 witness with abelian `D` that is minimal, or of order `≤ 2048`. That is exactly the draft's scope. It is not a direct all-order exclusion: a non-minimal example with `ρ(z)^2 = 1` is ruled out only by descent. Round 5 YES `review_2.md` claims a stronger direct exclusion for every cycling automorphism that stabilises an abelian `D`. That argument was not re-checked. It must not be replaced by the size count.

Abelian F1 search at `|D| ≤ 16`: faithful `A_4` actions exist, but none has an order-4 centralising automorphism, and no `M_1 ≅ N` appeared. Consistent, not a proof.

## 4. What the verifier missed

1. The Lemma 5 size argument, which they marked correct, does not prove the abelian step when `|Ω_1(D)| ≥ 4`. The scoped claim is true by the class-2 identity plus Lemma 3, not by that count.
2. They presented the abelian step as a direct impossibility. The repaired F1 argument only descends in the `ρ(z)^2 = 1` branch. Promoting the size count to an all-order obstruction would be a false exclusion of a hypothetical non-minimal lift.
3. They did not record that both `A_4`-modules on `𝔽_2^3` occur, with `dim[W, V] ∈ {1, 2}`. Proposition 7's `|J| ∈ {4, 8}` is sharp as a module bound. Not an error in the statement.

They did not miss a false numerical claim on the samples checked here. `f1_128_j.out` ends at `TIMEOUT 1120` and `f1_128_l.out` at `TIMEOUT 2220`; IDs 1121 and 2221 are absent. GAP: 1121 is nonabelian of rank 4 with `|Aut| = 98304`; 2221 rank 5, `|Aut| = 12288`; 2327 rank 6, `|Aut| = 3317760`. The 1620/1621 F2 rows are four and four, not eight on 1621. The 1617 involution counts 160 and 112, against equal `|Ω_1| = 256`, match the review. Lemma 4's corrected iff was re-derived (cycling equalises the three unshifted and the three `a^2`-shifted cosets; inversion pairs `Da` with `Da^3`; `c_1(Da) = 0` because that coset squares into `Da^2`) and is not at issue.

## 5. Not re-proved

Order-512 census; round 6's `|N'| ≥ 16`; round 1 Theorem B; round 5's all-order abelian-`D` theorem; absence of a witness outside F1/F2. No witness was found, and none is claimed.
