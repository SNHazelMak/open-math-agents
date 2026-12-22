# Round 9 NO — sceptic audit of review 2

**Model:** grok-4.7

**Scope.** Independent re-derivation of the three claims in `review_2.md` that later rounds will actually quote, plus a search for anything that review missed. Not a new attack on the open case. The existence question is not solved; the review already says so, and this audit agrees.

**Claims audited**

1. Theorem 12: every witness has `|P|≥4096`.
2. Theorem 16: elementary `N'` forces `|N/N'|≥64`; at order 4096 one has `|N'|=16`, `|N/N'|=64` and `d(N')≥3`.
3. Proposition 17: if `N/N'≅C8×C2³` and every line has an exterior involution, the action is the plane of Lemma 4 and the stated subgroup types hold.

**Verdict on these claims: minor.** All three survive and may be cited. Nothing the review certified was found false. One sentence is missing in Proposition 17 (exponent 8 excludes `C16`); it is true, and a GAP check confirms it, but the write-up does not contain it. Two further compressions are valid and were not flagged.

Notation: `Φ` is the Frattini subgroup. `D=M∩N`, `H=M'`, `F=N'`, `J=H∩F`, `X=P'`, `A=Φ(M)`, `B=Φ(N)`, `L=Φ(P)`, `V=P/N`. Case 2 throughout, by Round 1 NO Theorem 4. GAP spot-checks are in `audit_spot.g` / `audit_spot.out` (CPU via `Runtime()`, 181281 ms, completion line present).

---

## 1. Theorem 12 (`|P|≥4096`)

Re-derived. The bound is correct, conditional on the inputs the draft names: Round 2 Lemma 10, Round 4 kernel-class theorem, Round 5 Theorem 8, Round 6 `|F|≥16`, Round 8 Theorem 21, and Round 8 Corollary 28 with review issue 1.

**Inputs that this audit re-checked, not merely cited.**

- Round 2 Lemma 10 allows different functors on the kernels and on the overgroups, provided they cut out one and the same `J≤D`. The draft's Lemma 1 is that statement, plus the exterior-involution sentence for a least witness (and for a least witness subject to a bound on `d(N)` that descent does not increase). The involution sentence is the counting argument: no exterior involution puts every involution of `M` into `D`, hence every involution of `N` into `D` by equal counts, hence `Ω₁(P)=Ω₁(D)`, cut out by `Ω₁` on kernels and overgroups alike.
- Theorem 2 (`d(P)≤d(N)`). `Φ(N)≤Φ(P)≤N` and `Φ(M)≤D∩Φ(P)`, with `|Φ(M)|=|Φ(N)|` and `t²∈Φ(N)\D`, give `[L:B]≥2`. Equality is `[L:L∩D]=2` together with `L∩D=A`, so `L=A⟨t²⟩` and `X≤A`. Modulo `W=Φ(A)[A,M]`, conjugation by `t` multiplies `M` by central elementary factors, so `t` fixes `A` and `t²` fixes `M`. Thus `[L,P]≤W` and `U(P)=W⟨t⁴⟩`. If `t⁴∈W`, monotonicity `U(N)≤U(G_v)≤U(P)` (Frattini subgroups of subgroups are contained in Frattini subgroups) forces `U(G_v)=W=U(N)`, a descent preserving the equality. If `t⁴∉W`, every element of `L\A` squares to `t⁴` modulo `W`, so `Ω₁(L)=Ω₁(A)`. The same monotonicity `Ω₁(B)≤Ω₁(Φ(G_v))≤Ω₁(L)` gives the `Ω₁` descent. Round 8 Theorem 21 kills the class-at-most-2 collapse. The draft's word "monotonicity" is the right reason; it is just not spelled as the two inclusions.
- Proposition 3a, the removal of the exterior hypothesis. A least counterexample to faithfulness on `N/Φ(N)`, or to nontriviality of `P/M` on `M/Φ(M)`, inherits the failure under any common descent (Frattini quotients map onto Frattini quotients, equivariantly). Lemma 1 then supplies exterior involutions, and Lemma 3 contradicts the failure. So every witness, not only a minimal one, has `P/N` faithful on `N/Φ(N)` and `P/M` nontrivial on `M/Φ(M)`. This is the fact later rounds should quote when they say the action is faithful modulo the Frattini subgroup. It is stronger than Round 8 Theorem 6, and the strengthening is valid.

**The order count.** Lemma 4, under Lemma 3, forces `d(N)≥4`: a least witness with `d(N)≤3` has exterior involutions, and no faithful equal-rank action of `C2²` on a space of dimension at most 3 has image in a hyperplane, combined image of dimension at least 2, and `S≠0`. An abelian 2-group of rank at least 4 surjecting onto `C4` has order at least 32, so `|N/F|≥32`. Round 6 gives `|F|≥16`. Hence `|P|=4|F||N/F|≥2048`.

At equality the abelian group is forced: the only group of order 32, rank 4, with an element of order 4 is `C4×C2³`. Every surjection onto `C4` has elementary kernel of order 8 (the square of the `C4` factor maps onto the unique involution of the target, so it is not in the kernel), and `B∩D=F`. Rank 1 for `H` is Round 5 Theorem 8. Rank 2 at this order is Round 8 Corollary 28 with the review's class-at-most-2 sentence (`[HF,N]≤Φ(F)` by that round's Lemma 26, so two generators over a central subgroup give a cyclic derived group). So `d(H)≥3`.

**Lemma 4 is exhaustive in dimension 4.** This is the step a missed action type would break. `audit_spot.g` enumerated all 4096 matrices with image in a fixed hyperplane `E` and retained the 92 square-zero ones, then all ordered pairs whose sum is also square-zero. There are 672 faithful equal-rank triples. The same 672 appears in the draft's `modules.g`. The joint invariants `(r, dim S, dim(L/B))` are only

| `r` | `dim S` | `dim(L/B)` | count | Lemma 4 name |
|---|---|---|---|---|
| 1 | 1 | 1 | 294 | excluded by Theorem 2 (`dim(L/B)≥2`) |
| 1 | 2 | 2 | 84 | plane |
| 2 | 2 | 2 | 84 | plane |
| 2 | 1 | 3 | 168 | regular |

No other signature occurs. So under the witness hypotheses the only remaining actions at `|P|=2048` are the plane (`r=1` or `r=2`) and the regular action. The draft's dichotomy is complete.

**Plane, Lemmas 7–9.** At order 2048, `|F|=16` and `m=dim F/R(N)∈{2,3}`, so `|K|∈{2,4}` once the Round 4 kernel-class theorem has given `K≠1`. Lemma 7's index arithmetic does not use anything beyond `N/F≅C4×C2³`: `|D/H|=8`, `τ-1` has elementary image because it kills the unique square of `M/H`, and the stable plane `FH/H` contributes the line `T/J`. Both `[H,P]` and `[F,M]` land in `J` because `S` is pointwise fixed.

For `r=2`, formula (2) is the tensor decomposition `b_v=ℓ_v⊗(κ_v p_v)`. The three functionals on a plane are the three nonzero ones, so equal nonzero values of `κ_v p_v` are impossible and the zero value is forced. Then `|K|=2` gives `K_M=1`, and `|K|=4` reduces to the same identity with trivial modulus after `J` has been shown central elementary, forcing `J≤Φ(H)`. Both contradict the orders. The identity `[f,d]=f^{-2}` used on the way is vacuous in that quotient (`[F,D]≤C`), as the review says; deleting it does not change the tensor step.

For `r=1` and `|K|=4`, two independent rank-2 forms on a 4-space whose sum also has rank 2 have radicals meeting in a line (intersection 0 would make the sum nondegenerate; intersection 2 would make the forms equal). Formula (1) then makes `R(G_v)` strictly smaller on that line than off it. For `|K|=2` the same centrality argument as in Lemma 8, which does not use `r=2`, makes `D` abelian, pushes every scalar form of `N` onto one hyperplane, and transports that hyperplane to `M`. The resulting `[f,M]≤K_M` has image of order at most 2 in `F/K`, while `[f,u_v]≡[[d,u_v],t]` spans a 2-dimensional space: `D` abelian and `[F,N]≤K` mean `F/K` is generated by `f` and the `[h_v,t]`, and `m≥2` forces those commutators to cover a plane. This is the same numerical contradiction as in the review's reading of Lemma 9. The plane is impossible.

**Regular, Lemmas 10–11.** The displayed basis of Lemma 4 makes the form coming from `F/J` have radical exactly one of the three images `I_v`. Formula (1) puts that `R(G_v)` proper in `F`, hence all three are proper. Each annihilator is the unique (up to scalar) alternating form on `W/I_v≅C2²`, so each `R(G_v)` has index 2, and the three are distinct. A nondegenerate form on `M` transports to a nondegenerate form `ω` on `N`. Invariance of `ω` on `E` forces `ω(a,h)=ω(b,h)=0`; nondegeneracy then forces `ω(tB,h)=ω(a,b)=1`; the cross terms that would measure the failure of `x`-invariance and `y`-invariance cancel. So `P` fixes `F/K` pointwise and `m=3`.

Modulo `K`, the socle lift `h_0` squares into `K` (compare squares of a `D`-lift and of its translate by `h_0`, using `β(h,E)=0`), and the inverted commutators `[b_0,g_x]` and `[a_0,g_y]` force `h_0` to commute with both involutions. Thus `K_M≤K`, so `K_M=K`. The next layer `Z_v=[R(G_v),G_v]Φ(R(G_v))` lies in the line `K`. It is not trivial for every `v`, or `F` would be central elementary in `N`. Equal orders make every `Z_v` equal to `K`. Round 2 Lemma 10, with `R` on the kernels and `Y↦[R(Y),Y]Φ(R(Y))` on the overgroups, descends by `K≠1`. A group of order 2048 would be a least witness. Contradiction.

Lemma 4 left only these two actions. Both are impossible. Therefore `|P|≥4096`.

**GAP.** Theorem 2's index inequality, on every Case-2 marking with `|Φ(M)|=|Φ(N)|`: order 32, all 51 IDs, 112 markings, 0 failures of `[L:B]≥2` and of `A=L∩D` in the equality case; order 64, 245 of 267 IDs before the 180 s CPU cap, 1364 markings, 0 failures. This is a spot-check, not a replacement for the review's 62436-configuration screen. The linear classification above is exhaustive for Lemma 4 and does not depend on that screen.

---

## 2. Theorem 16 (elementary derived kernel, and the order-4096 menu)

Re-derived. Both sentences are correct, on the same inputs as Theorem 12, plus the extensions in Lemmas 13–15.

**Why `|N/F|=32` is the only threshold that has to be excluded.** Corollary 5's lower bound `|N/F|≥32` does not use `|F|=16`. It uses `d(N)≥4` and a cyclic factor of order at least 4. Orders of abelian 2-groups jump from 32 to 64. So elementary `F` with `|N/F|≥64` is not touched by the argument, and the theorem does not claim that it is.

**The two alternatives at the start of §5 are exhaustive for `|N/F|=32`.** The abelian type is again only `C4×C2³`, so Lemmas 3, 4 and 6, including formula (1), apply verbatim: `D∩B=F` was an abelian-type fact, not an order-16 fact, and `|D/H|=8` follows from `|N/F|=32` alone. Exterior involutions exist because a least witness in either alternative cannot descend (elementarity of `F` and the inequality `|N/F|≤32` survive, and Corollary 5 pins the quotient at 32; at `|F|=32` and `|P|=4096`, Theorem 12 already forbids any nontrivial descent).

**Plane.** Lemma 13's structural line `[K:C]=2`, `T=JK`, `Φ(F)≤C` is the Lemma 7 arithmetic and does not need `|F|=16`. For elementary `F` one has `Φ(H)≤C` automatically, so the proof's contradiction under that hypothesis covers every elementary plane, of any derived order. The `r=2` half is formula (2), whose tensor proof never used `|F|`. The `r=1` half at `m=2` is Lemma 9's pencil. At `m=3`, `|J/C|=4` for a general elementary `F`: `[F:J]=4` and `[K:C]=2` give `|J/C|=(|F|/4)/(|F|/16)=4`. And `[J,t]≤K`, so the generators `[h_v,t]` alone span that plane inside `F/K`, while `[f,M]≤K_M` puts them into a subgroup of order 2. The draft's phrase "spans `JK/K` of dimension two" is this count. It is tighter than it looks, but it is right.

Lemmas 13a and 13b then kill the non-elementary plane at `|F|=32`. The `r=1` Frattini orders 2, 4, 4 are immediate from `C⟨h_v²⟩`. The `r=2` form count is the step a sign error would break. `audit_spot.g` recomputed it: with cross rows `(λ q_0, λ b+μ q_0)` and a free value on `fK`, the number of nondegenerate forms is 4 if `b` is independent of `q_0` and 0 if not. On the `M` side, `f`-row in `{0,p}` and `d`-row running through all four functionals on `V`, the number is 2. Neither 0 nor 4 equals 2. The identification `J/C≅JK/K` that the review asked to be written down is the right way to read `[f,u_v]` in `J/K_M`; it does not change the count.

**Regular.** Lemma 14's table is the equivariance of `β` under the Lemma 4 action, and the square rule forces `z_1=z_2=0`. For non-elementary `F` of order 32 the two Frattini orders are 2 and 4. Order 2 descends by `Φ(Y')` on the kernels and `Φ(R(Y))` on the overgroups, because the three `Φ(R(G_i))` are equal and generate `Φ(F)`. Order 4 reduces modulo `Φ(K)[K,P]`, which is proper in any nontrivial normal 2-subgroup (an odd number of nonzero dual vectors, so a 2-group fixes one). The quotient is still non-elementary by construction and is forced elementary by `w²=f_i²=1`. That half does use `[F,P]` central implying `[F,P']=1`. That implication is the Three Subgroup Lemma applied to `F,P,P`, as the review says; it is valid, and it should be named.

Lemma 15, elementary `F`. Working modulo `B_0=[K,P][K_M,P]`, which is proper in both lines, `[h,t²]=1` because `h` may be taken as `[a,u_2]` and both arguments of that commutator are multiplied by central factors under `t²`. The values `[w,g_i]`, `[k,g_i]` and `[a_i²,g_j]` all equal `[h,a_i]`, and the square bits then force `[h,D]=1`. The map `(i,j)↦[f_i,g_j]` is alternating bilinear on `V` with values in a central elementary group, so its image is at most a line; that line contains `[F,M]` and `[H,M]`. Thus both layers have order 2 over `B_0`.

The lifting step (4) is the one place the write-up is thinner than the argument. For `K≠K_M`, `K_M≤K⟨p_j⟩` with `p_j` fixed by `g_j`. An element `kp_j` then satisfies `[kp_j,g_j]=[k,g_j]`, because `F` is elementary abelian, so `[k,g_j]∈F` commutes with `p_j` and `[p_j,g_j]=1`. The draft does not say this. It is true, and it is what puts `[K_M,g_j]` into `[K,P]`. After (4), two of the three `Z_i` equal `K` and the third is smaller, contradicting that `Z_i` is an isomorphism invariant of `G_i`. The review's request to cite the definition of `R` at that last step is right and does not affect the logic.

Both actions are impossible at `|N/F|=32`. Therefore elementary `N'` forces `|N/N'|≥64`.

**Order 4096.** The pairs `(|F|,|N/F|)` with `|F|≥16`, `|N/F|≥32` and product 1024 are only `(16,64)` and `(32,32)`. The second is `|N/F|=32`, excluded whether or not `F` is elementary. Round 5 Theorem 8 and Round 8 Corollary 28, read with the class-at-most-2 sentence already used in Corollary 5, give `d(N')≥3` at `|F|=16` and `|P|=4096`. Theorem 16 follows.

The review's issue 5 asks for a direct citation of that correction inside the proof of Theorem 16. The proof does point at "the correction in Corollary 5", and Corollary 5 contains the sentence. That is enough to cite. A future quotation of `d(N')≥3` should still carry the sentence, not a bare "Corollary 28".

---

## 3. Proposition 17 (the order-8 cyclic factor)

Re-derived. The stated conclusion is true. The write-up omits one sentence, recorded below; with that sentence the proof is complete. It does not depend on Theorem 16. It uses Round 1 Lemma A, Lemma 3, and the exterior involutions that Theorem 12 plus Lemma 1 supply at order 4096.

**Projection types.** Let `Y=N/F≅C8×C2³`. Any surjection onto `C4` sends the order-8 generator to an element of order 4: the elementary generators have order 2, so they cannot cover `C4` by themselves. Their images are even. If all three are zero, the kernel is elementary of order 16. If not, one elementary basis vector may be chosen to map to the involution of `C4`, and its product with `t²F` has order 4 and lies in the kernel. In both types `(B∩D)/F=⟨t⁴F⟩` is a line. `audit_spot.g`: all 16 surjections `Y→C4` meet `Φ(Y)` in a subgroup of order 2; 2 kernels are elementary and 14 are mixed. Up to inversion of the target that is 1 and 7, matching `cyclic8.g`.

**The cube.** In the mixed type, `t⁴∈Φ(D)F` immediately. In the elementary type there is no involution in `N\D`, hence none in `M\D` by equal counts, so every exterior involution has first coordinate 2 (Round 1 Lemma A) and the shifted lift `u_v=g_v t²` lies in `M`. Then `(u_v t^{-2})²=1` is `u_v·u_v^{t²}=t⁴` in `M`, because `t⁴∈D`. Summing the three lines is legitimate in the abelian group `M/H`: the three nonzero vectors of `V` sum to 0, so the product of the lifts lies in `D`. The operator identity `1+τ²=2+Δ(1+τ)` puts `3(t⁴H)` into `HFΦ(D)/H`. Multiplication by 3 is an automorphism of any finite abelian 2-group and preserves every subgroup, so `t⁴∈HFΦ(D)`.

**Exponent.** `A≤HB∩D=H(B∩D)` by Lemma 3 and Dedekind (`H≤D`). If `D/H` had exponent at most 4, both `2(D/H)` and `Δ(D/H)` would be elementary: every element of order at most 4 in `C8×C2³` is a square plus an involution, `τ` acts by an odd scalar on the cyclic group of squares, and `Δ` of an involution is an involution. Their sum cannot contain `A/H=2Y≅C4`. So `D/H` has an element of order 8.

**The missing sentence.** The draft says that `D/H`, having order 16 and an element of order 8, "is the direct sum of this cyclic factor and a line". It does not exclude `C16`. The exclusion is immediate and was not written: `M/H≅C8×C2³` has exponent 8, so does `D/H`, and `C16` has exponent 16. Equivalently, the only abelian group of order 16 and exponent 8 that contains an element of order 8 is `C8×C2`. `audit_spot.g`: `|Y|=64` has 43 subgroups of order 16, none cyclic; all 28 of exponent 8 are `SmallGroup(16,5)=C8×C2`. The later "plane of involutions" analysis is the `C8×C2` analysis, and it is correct once this sentence is added. `τ` fixes `4(dH)` and sends the complementary involution to itself or to itself plus `4(dH)`, so `|Δ(D/H)|≤4` and `[H:J]≤4`.

**Regular action is impossible.** Lemma 3 in the regular case gives `X(B∩D)=D`. In the elementary projection type `B∩D=F≤X`. In the mixed type `B∩D=FΦ(D)`, so `XΦ(D)=D` and the Frattini non-generator property forces `X=D`. Both contradict `X<D`, which holds because `Δ(Y)` has even first coordinate on the `C8` factor and therefore has exponent at most 4, while `D/H` does not. So the action is the plane. Then `H/J` maps onto `S` of order 4 and `[H:J]≤4`, so the map is an isomorphism. The elementary projection type would put the nontrivial line `(B∩D)/F` into the kernel of `HF/F→S`. That leaves the mixed type, with `D/F≅C4×C2²`, `D/H≅C8×C2` and `H/J≅C2²`, as stated.

The odd-scalar half of the exponent step was also checked on 32 automorphisms of the shape `a↦a^k` times an elementary shift, `k` odd, and on 8 shears `b↦b a^4`. No element of order at most 4 had a non-elementary image under `τ-1`.

---

## What the verifier missed

1. **Proposition 17, the sentence after "`D/H` contains an element of order 8".** `C16` is not excluded in the text. The claim that `D/H` is `C8×C2` is nevertheless true, because the ambient exponent is 8. One sentence closes it. The review's line-by-line check of Proposition 17 does not mention this. It does not create a second case.

2. **Lemma 15, the lifting step (4), the sentence "`K_M≤K⟨p_j⟩` gives `[K_M,g_j]≤[K,P]`".** This uses that `F` is elementary abelian, so `[k,g_j]` commutes with `p_j`. The review did not ask for that sentence. The step is valid.

3. **Lemma 13, `m=3`, "spans `JK/K` of dimension two".** For elementary `F` of order larger than 16 this is not the order-16 count copied forward; it needs `[J,t]≤K` and `|J/C|=4`, both of which hold for any elementary `F` in this setup. The review accepted the step. The extra sentences are worth writing if a later round quotes the unbounded elementary case, but they are not a correction.

No certified statement failed. The review's issues 3, 4 and 6 are real and should stay. Issue 5 is slightly stronger than the text deserves: Theorem 16 already points at the correction inside Corollary 5. Issue 2 (no simultaneous witness in any screen) is also real, and this audit does not remove it. `audit_spot.g` tests linear models and small Case-2 markings, not a group with `M≅N`, all three `G_v` isomorphic, and three exterior involutions.

---

## What is proved, and what is not

Proved, and safe to cite in later rounds:

- Theorem 12. Every witness has `|P|≥4096`.
- Theorem 16. Elementary `N'` forces `|N/N'|≥64`. Every witness of order 4096 has `|N'|=16`, `|N/N'|=64` and `d(N')≥3`, the last with the Round 8 review's class-at-most-2 sentence attached.
- Proposition 17, with the exponent-8 sentence included. In the `C8×C2³` case the action is the plane, `D/F≅C4×C2²`, `D/H≅C8×C2` and `H/J≅C2²`.
- As inputs used above and re-checked here: Theorem 2, Proposition 3a (faithful action on `N/Φ(N)`, nontrivial action on `M/Φ(M)`), and the Lemma 4 dichotomy.

Not proved: that no witness exists. At order 4096 the open menu is `|F|=16`, `|N/F|=64`, of type `C4×C2^4`, `C4²×C2²`, or `C8×C2³` under Proposition 17. Every larger order is open. Lemma 4 does not classify actions in rank 5 or 6. No argument in the draft, the review, or this audit shows that an isomorphism `M≅N` preserves `D` or `J`.
