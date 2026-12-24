# L9 adversarial review: `leaf_O7_b`

**Verdict: accept** for the claimed violation sub-branches only. The leaf is not closed. Inequalities (1)–(7) are proved, and each named violation in the §6 table follows from them. The four L7 residual cells remain open on the configurations that pass the tests.

## 1. Mechanical screen

Replayed both submitted scripts in GAP 4.16.1. Neither script was edited. `leaf_O7_b_support.g` matched the saved log exactly: line supports `[10, 8]`, subspaces `[90, 35, 4]`, exit code 0.

`leaf_O7_b_screen.g` uses a 6-second CPU cap per order, as the draft says. Order 16, the uncapped aligned test, and the marker test matched the saved counts. Orders 32, 64 and 128 ran further on this machine:

| block | saved prefix | replay |
|---|---|---|
| adj 32 | 750, 4500, 450, 2018, 442 | 788, 4728, 498, 2156, 462 |
| layers 32 | 61, 16, 381, 198, 204 | same |
| adj 64 | 382, 2292, 96, 924, 176 | 404, 2424, 111, 1002, 194 |
| layers 64 | 274, 78, 1974, 1146, 1008 | 294, 83, 2115, 1233, 1082 |
| adj 128 | 312, 1872, 24, 756, 134 | 338, 2028, 24, 828, 152 |
| layers 128 | 253, 70, 2112, 1356, 1026 | 276, 76, 2298, 1470, 1118 |

Every assertion reached by the longer prefix passed, including nontrivial equal terms at every order. The saved numbers are prefixes, not a census. The draft already says replay can change them. These controls test the local algebra, not a witness.

Independent check, all nonabelian groups of order 32, every maximal subgroup and every normal subgroup not contained in it: 6308 adjunction equalities, 648 with nontrivial equal terms, 0 failures. A separate comparison of `c_2(P)` with the tower depth on arbitrary cyclic index-4 sections fails often. That does not touch (1): without minimality the common term `L_{d+1}` need not be trivial. The screen's actual assertion is the depth of the tower subgroup, and that assertion held.

## 2. Citations and scope

`Skeleton.lean` `leaf_O7` is Branch (1,1), `b=2`, `Common`, `s=1`. The setup matches reviewed `L7/leaf_O7_draft.md` §1 and `L7/leaf_O7_review.md` §B, including the missing `p_* in uR` alternative. That repair is only a warning about retained L7 conclusions. It is not used as a new closure.

Descent is round-2 Lemma 10 in `aletheia/CONTEXT.md`: the same isomorphism-invariant functor on `M`, `N` and every line. The draft uses it only when the functor values are the same actual subgroup. It explicitly does not descend after transporting two different bottom commutators. That avoids the T1 error in `leaf_O7_review.md`.

`cosci/c5L8/test2/report.md` §3 is a parallel source for the `U,W,R` transvections and the plane `Z`. Its referee accepts that section. The same facts are already in L7 §1, so the closures do not depend on the rejected quantifier in test2 §4 or on the unproved C1 transport. No prohibited item is used: not Lemma FF, not the raw-square lift, not H8.4, CJ1, or "complementary planes lift to cyclic kernels". L7 §5a remains plausibility only and is correctly left in the open column.

## 3. Audit of (1) and (2)

The relative series is `A_0=A`, `A_{j+1}=A_j^2[A_j,Y]`, with squares omitted in the ordinary variant. The three-subgroup step is correctly indexed: the two known terms are `[A_i,L_j,Y]`, bounded by `[A_{i+j},Y]`, and `[Y,A_i,L_j]`, bounded by `[A_{i+1},L_j]`. Hall–Witt applies modulo the normal term `A_{i+j+1}`. The square identity `x·x^g=x^2[x,g]` is correct. The inductive containment `L_j(Y)≤L_j(B)A_{j-1}` uses that `A_{j-1}/A_j` is central of exponent 2 and that `L_j(B)` centralizes `A` modulo `A_j`. At step `d+1` monotonicity gives equality. For any verbal rule, normality of the adjoined factor gives `V(BA)=V(B)(A∩V(BA))`.

In the witness, `A≰N` supplies a line `i` in the image and a second line `j`. Both `G_i=N(A∩G_i)` and `P=G_j A` are index-2 adjunctions. The common value of `L_{d+1}(V(·))` has equal order on the three isomorphic lines and on `M≅N`, hence is one subgroup of `D`, cut out by one functor. Lemma 10 kills it. The step-zero convention `d=1` is valid because a series that is already trivial is still trivial after one step. This is (1).

For (2), `A_1^+=U≤D`, so the first escape has `r≥2`, and the tower reaches `M` because each nontrivial 2-group has nontrivial `Ω_1Z`. Each layer is elementary and centralized by `M`, so `P/M=C_4` acts with `(t-1)^4=0`. The even element acts trivially on `U` because the action on `U` is a transvection. Costs 4, 2, 1 per later layer and 2, 1, 1 on `U` give exactly `4r-2`, `2r-1` and `r`. In particular `r=2` gives `c_2(Φ(P))≤3`, so `exp Φ(P)≤8` and `exp P≤16`, and `c_2(P'P^4)≤2` makes that subgroup of class at most 2 with elementary central Frattini subgroup. A violation of any of these is closed in both Case I rows.

## 4. Audit of (3)

The CD input is the reviewed L7 §1 list: `K` abelian and normal, `P=NK`, `K/T≅C_2^2`, `[K,P]≤T`, `T≤J`, `[K,C]=1`. Thus `P/T=(N/T)×(K/T)`. A verbal rule with `V(C_2)=1` vanishes on every elementary abelian 2-group, so `V(P)≤V(N)T≤J` and `V(P)≤Φ(P)`. The second inclusion gives `[V(P),U]=1`. Also `I≤C≤Z(J)`, so `V(P)` centralizes `IU`.

On `T/IU`, any larger `V(P)`-invariant subgroup shrinks under both the ordinary commutator and the exponent-two step: a 2-group acting on a nonzero Frattini quotient has a nonzero invariant functional. At most `h_*` steps reach `IU`, one further commutator kills it, and `ℓ` further squarings kill it. Then `K∩V(P)≤T`, so (1) gives (3). In every residual II row `U≠1` is elementary, so `ℓ≥1` and the vacuous `d=0` boundary does not occur.

Thus `p=2`, `j=4` and `M/H` abelian force `h_*=0` and `P'` abelian. The complementary subcase of IIb-3, with `P'` nonabelian, is closed. In IIa, `h_*=0` and `ℓ≤1`, so those verbal subgroups are elementary.

## 5. Audit of (4)–(7)

In IIa the reviewed facts give `T=C∩D`, elementary `K` and `C`, `H=FK`, `J=FWC`, `H_{G_v}=J⟨k_v⟩`, and `K_X=Z(H_X)`. So `K`, `C` and `W` centralize `F`, and `T` centralizes every top. The rule `[[H_X,X],H_X]` equals `[F,D,F]` on `M` and `[F,N,F]` on `N` and every line: the extra commutators land in `T` and die at the next step, and `[C,N]≤T` because `C/T` has order 2. Equal orders and Lemma 10 give (4). Class at most 2 of each top is the same statement.

For (5), index 2 and `k_v^2=1` give `Φ(N)≤Φ(G_v)≤Φ(N)T`, so the line intersection lies between `J∩Φ(N)` and `(J∩Φ(N))T`. Central elementary `T` makes the square subgroups equal. On `M`, `Φ(M)≤Φ(D)T`. The unstated inclusion `Φ(D)≤Φ(N)` is immediate for 2-groups, and `F≤J`, so `(F∩Φ(D))T≤(J∩Φ(N))T`. Square subgroups therefore agree by inclusion and the equal orders coming from `M≅N`. Descent kills that common functor. Exponent 2 implies abelian. This is (5), and it puts `Φ(H_X)` inside an elementary central subgroup.

The quadratic map is then well-defined, with commutator polar form and zero radical because `K_X=Z(H_X)`. Both kernel maps are the map on `F/T`: `w∉F` in IIa because `j=2`, and the extra factors are elementary and central. Each line is the orthogonal sum with the hyperbolic plane on `w,k_v`. If one `z_v` lay in `Φ(F)`, equal orders would put all three there and `Φ(H_X)` would be the same subgroup `L`, which descent kills, forcing `z_v=1`. So the new value coordinate is independent.

An old admissible functional extended by zero on the new coordinate stays admissible, with radical enlarged by the new plane. A functional with value 1 on the new coordinate has scalar rank already 2 from that plane, so admissibility forces the old polar form to vanish and the functional to be the new-coordinate projection. Intersecting kernels leaves the same actual subgroup `R(q)`. That functor agrees on all five groups and lies in `L≤D`, so descent gives `R(q)=0`.

Distinct admissible functionals are then dual to the value lines and form a basis of `L^*`. Each corresponding plane lies in the radicals of the others. Their common radical intersection is zero because the functionals span the dual, and the codimension count forces them to exhaust `F/T`. Hence `n=[F:T]=4^d`. The planes lift to commuting `D_8` factors with independent central lines, and the elementary complement in `T=Z(F)` splits off. This is (6), including the harmless case `d=0`.

Section 5a uses the same planes and the explicit line support `S_0` or `S_0⊕⟨wC⟩`, not an arbitrary diagonal. Both selections are isomorphism-invariant and agree across the five groups. If `w` is absent, any plane that meets `S_0` contributes a value line and the span descends, so `S_0=0`. If `w` is present, any missed old plane likewise descends, so `S_0` contains exactly one singular line from each old plane. This is (7). The direct-factor illustration for `w∉Φ(N)C` is a consequence, not an extra closure.

## 6. Disposition

No whole-leaf closure and no Lean edit. Closed sub-branches:

- In `O7.I.in.large` and `O7.I.out.large`, every violation of (1) or (2), including `r=2` with `exp P>16`.
- In `O7.IIa.larger`, every violation of (1)–(7), including every `n` that is not a power of 4 and every failure of the direct-product form in (6).
- In `O7.IIb-3`, every violation of (1)–(3), including `p=2`, `j=4`, `M/H` abelian and `P'` nonabelian.

Still open, exactly as the draft's table says:

- `O7.I.in.large` with `z∈Z`, `e≥5`, `h≥3`, more than one point value, and (1)–(2).
- `O7.I.out.large` with `z∉Z`, `e≥4` and `h≤3` at exponent 4, and (1)–(2).
- `O7.IIa.larger` with `p=1`, `j=2`, elementary bottoms, `b_0≥8`, `16≤q_0≤2b_0`, `n=4^d`, (1)–(7), and the still-unproved L7 §5a constraints.
- `O7.IIb-3` with `p≥2`, `b_0≥4`, `8≤q_0≤2b_0`, the L7 index and fixed-space restrictions, and (1)–(3).
