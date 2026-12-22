# Round 8 NO — sceptic audit of review 2

**Model:** grok-4.7

**Scope.** Independent re-derivation of the three claims in `review_2.md` that later rounds will cite. Not a new attack on faithful action of rank at least 3. The existence question is not solved; the review already says so.

**Claims audited**

1. Theorem 6: every witness has faithful `P/N`-action on `N/N'`. This closes the trivial-action branch.
2. Theorem 21: every witness has class at least 3. The class-3 power descent stays conditional.
3. Corollary 28: if `d(M')=2`, then `|P|≥8192`. This is the bound later rounds will quote for the residual rank-two case.

**Verdict on these claims: minor.** All three survive and may be cited, with the reading of `Φ` fixed below. Nothing certified was found false. GAP spot-checks (`audit_spot.g`, `audit_phi.g`, `audit_sq2.g`) found no counterexample to the local identities those proofs use.

Notation below uses the Frattini subgroup `Φ(Y)=Y'Y²` and the usual generator rank, except where the draft's written definition is under discussion. `D=M∩N`, `H=M'`, `F=N'`, `J=H∩F`, `X=P'`, `A_v=G_v'`, `R(Y)=[Y',Y](Y')²`. Case 2 throughout.

---

## 1. Theorem 6 (trivial action is impossible)

Re-derived. The claim is true if `Φ` in Lemmas 4–5 is the Frattini subgroup. That is the reading under which the written steps are valid, and it is the reading the GAP drivers actually test. The draft's opening definition `Φ(Y)=Y²` does not support those steps. See "What the verifier missed".

**Lemma 2.** In a smallest trivial-action witness, `R` is monotone, and `M≅N` plus `A_v=F` force `R(M)=R(N)=R(G_v)=R(P)`. Descent by `Y↦R(Y)` gives `R(P)=1`, so `X` is central elementary abelian and the class is at most 2. For `k≥2` the set of elements of order dividing `2^k` is a subgroup. The first such subgroup not contained in `M` meets `P/M` and `P/N` in subgroups of equal order, necessarily order 4 (a line in `P/N` would sit in one `G_v`). A lift of a generator of `P/M` then has square `z` of order 2. Since `P/N` has exponent 2, `z∈N`, and `z∉M`, so `z∈N\D`. Class 2 and `exp X|2` make `z` central. Every involution lies in `Ω₁(M)×⟨z⟩`, and the same count in `N` and in each `G_v` gives `I(N)=2I(D)` and `I(G_v)=2I(B_v)` with `B_v=M∩G_v`. The three index-2 subgroups of `M` over `D` partition `M\D`, so `3|I(D)`. Thus `Ω₁(D)` is nonabelian. Inclusion both ways gives `Ω₁(D)'=Ω₁(M)'=Ω₁(N)'=Ω₁(P)'=Ω₁(G_v)'≠1`, a descent. So `R(P)>R(N)`, and therefore `X>F`.

**Lemma 3.** `N/F` is central of quotient `C2²`, so `X=F⟨c⟩` with `c=[x,y]` of order 2 modulo `F`, and the indices are 2. `[D,M]≤J` because `[N,P]≤F`, and the central extension `M/[D,M]` of `C2²` has derived group of order at most 2, so `[D,M]=J`. Modulo `B₀=R(N)`, conjugation by `P` fixes squares and commutators of `N`, and the commutator map into the abelian group `F/B₀` kills `X`. An involution of `H` outside `J` forces `c²∈B₀`. If also `[c,M]≤B₀`, then `R(P)≤B₀`, contradicting Lemma 2.

**Lemma 4, Frattini reading.** Changing the lift of `v` by `d∈D` multiplies the square by an element of `Φ(N)`, because the correction lies in `J≤N'≤Φ(N)`. So `s(v)=u_v²Φ(N)` is well defined. It is not claimed to be well defined modulo `F`; that matches the round-7 warning on raw squares. Trivial action gives `[N,u_v]≤F≤Φ(N)`, hence `Φ(G_v)=Φ(N)⟨u_v²⟩` and `d(G_v)=1+d(N)-dim⟨s(v)⟩`. If every `s(v)` vanished, the same expansion would put `Φ(P)=Φ(N)`. Then `Φ(M)=Φ(P)≤M`, so `P/Φ(P)` would surject onto `P/M≅C4`, which is impossible. Thus every `s(v)` is nonzero. The commutator map `N/Φ(N)→(F/B₀)²` sends `c,x²,y²` to three independent values, or to two independent values plus a nonzero kernel vector. In either subcase `c,x²,y²` are independent modulo `Φ(N)`, hence modulo `Φ(D)J`. Generation `Φ(M)=HΦ(D)⟨x²,y²⟩` is legitimate modulo `Φ(D)H`, where `D` is central and the quotient `M/D` has exponent 2. Equality `d(M)=d(N)` forces `F/J` and `t⁴J` to be independent modulo `Φ(D)J`. Both lines `H/J` and `F/J` therefore split off `D/J` away from the Frattini, and cancellation gives `D/H≅D/F`. In particular `t⁴∉FΦ(D)`.

**Lemma 5 and the contradiction.** An involution of `N/F` outside `D/F` would lie in `t²D/F` and force `t⁴∈FΦ(D)`. So the least order `n` outside `D/F` is at least 4. The `n`-torsion is a subgroup, so its image order in `N/D` is the ratio of the two torsion orders. The same ratio for `M/H` and `D/H` equals it, because `M/H≅N/F` and `D/H≅D/F` separately; the pairs need not be isomorphic (their quotients are `C2²` and `C4`). The image in `M/D` is one line, so exactly one direction has an `n`-th root modulo `H`. In the abelian group `G_v/F`, an odd `t`-coordinate squares to an element of order at most `n/2` outside `D/F`. Multiplication by a fixed root in `t²D/F` bijects the two even cosets. Since `4|n`, an `n`-th power in `u_vD` lies in `Φ(D)`, which meets `H` and `F` only in `J`. Counting elements gives

`#{g∈G_v\N : g^n∈F} = 2 #{u∈u_vD : u^n∈H}`.

The left sides agree because each `G_v/G_v'=G_v/F`. Exactly one right side is nonzero. That kills the smallest trivial-action witness. Lemma 1 passes the conclusion to every witness.

**GAP.** `trivial.out` does not test this contradiction: on every SmallGroups line the counters `active` through `equalAb` are 0. The order-512 control has unequal derived orders. `audit_phi.g` checked 57 trivial-action markings at orders 32 and 64; changing a lift by a generator of `D` never moved the square out of `N²`. That is consistent with the claim and does not replace the Frattini argument.

---

## 2. Theorem 21 (class at least 3)

Re-derived. The unconditional statement is true. The review's issue 3 is right and should be kept: do not cite a class-3 descent.

**Collection.** For class at most 3 and `c=[y,x]`, the formula

`(xy)^r = x^r y^r c^{C(r,2)} [c,x]^{C(r,3)} [c,y]^{C(r,2)+2C(r,3)}`

holds by the induction the draft gives. For `e` a power of 2 at least 2, with `exp X|e` and `exp C|e/2`, the triple exponents at `r=e` are multiples of `e/2`, and at `r=2e,4e,…` every correction exponent is a multiple of `e`. So `S={p:p^r=1}` is a subgroup for those `r`.

**Exterior order.** The first such `S` not contained in `M` has image of order 4 in both `P/M` and `P/N`, and the threshold is `r=2e`. The square `s` lies in `N\D` because every square lies in `N`. If there were no element of order dividing `e/2` outside `N`, the same count in `M` would forbid one in `N\D`, so every `e`-th root would have even `t`-coordinate. Then `T_e(N)=T_e(D)⟨s⟩` has index 2, while roots exist in every nontrivial coset of `D` in `M`, so `[T_e(M):T_e(D)]≥4`. The subgroup `T_e(D)` is the same on both sides and `|T_e(M)|=|T_e(N)|`, a contradiction. Thus the least order outside `N` is at most `e/2`. In particular `e=2` is impossible. This half does not need the centrality claim.

**Central lifts.** For `x∈X`, `[x,w]∈C` and `C≤Z(P)`, so `[x^k,w]=[x,w]^k=1` whenever `exp C|k`. That is why `X^k` is central; the draft's sentence is terse but correct. For a minimal-order element `g∉N` one has `g^k=1` and even `t`-coordinate. If `g∈M`, the lift power is 1. If the lift is `gt²`, the collection formula writes `(gt²)^k` as `t^e` times a power of `[t²,g]∈X²C` times triple commutators. All of those factors are central. So a lift in each `u_vD` has `k`-th power central.

**Descent for class at most 2.** Here `C=1`, so `exp C|e/4` holds as soon as `e≥4`, which is forced by the previous paragraph. The identity `[u^k,w]=[u,w]^k` has no triple correction because `C(k,2)` is divisible by `e/4`. The resulting form is bimultiplicative on an abelian derived group whose conjugation errors are killed by `k`. Hence `H^k=(D')^k=F^k=X^k=A_v^k≠1`. The rule `Y↦(Y')^k` is isomorphism-invariant and cuts out one and the same subgroup of `D` in `M`, `N`, and every `G_v`. The quotient is a smaller class-at-most-2 witness. An abelian group has been excluded already by Theorem 6, since abelian action is trivial. Minimality fails.

The same power descent in class 3 needs `exp C|e/4`. Nothing shows that this exponent bound survives the quotient. Only "class at most 2 is impossible" is unconditional.

**GAP.** `audit_spot.g`: all 304 groups of class at most 3 and order 16, 32, or 64 satisfied the collection formula at exponents 2, 4, and 8, and `x^{e/2}` was central for `x` in a generating set of `X`. No failures.

---

## 3. Corollary 28 (`d(H)=2` forces `|P|≥8192`)

Re-derived from Lemma 26 and Theorems 25 and 27, which this audit did not rewrite in full. The arithmetic of the corollary is correct. The review's issue 1 is a real omission of one sentence, not a false step.

**Large derived kernel.** Theorem 25 gives `|T|=|H/J|≥8`. If `|F|≥32`, then `|HF|=|F||T|≥256`. Both `H` and `F` lie in `X≤D`. If `D=HF`, Lemma 26 and `[F,M]≤J` (because `F≤M` and `F◃P`) give `[D,M]≤Φ(H)`. But `M/[D,M]` is a central extension of `C2²`, so `[H:[D,M]]≤2`, while `[H:Φ(H)]=4`. Thus `D≠HF` and `|D|≥512`.

**Order 16.** Round 5 gives `J≠1`, so `|J|=2` and `|T|=8`. If `F/J` were cyclic then `J` would meet `F/Φ(F)` nontrivially or `F` would be cyclic, and in the remaining case `Φ(F)` would contain an element of order 4. Theorem 27 forbids a cyclic Frattini subgroup, so `J≤Φ(F)`. Lemma 26 then gives `[HF,N]≤Φ(F)`. If `D/HF` were cyclic, `N/Φ(F)` would be generated by the central subgroup `HF/Φ(F)` and two further elements. Lemma 26 also gives `[F,N]≤Φ(F)`, so this quotient has class at most 2, and its derived group is generated by one commutator. That contradicts `F/Φ(F)≅C2²`. Hence `[D:HF]≥4` and `|D|≥4·16·8=512`.

In both cases `|P|=16|D|≥8192`. The residual rank-two constraints quoted by the review (`H/J` noncyclic of order at least 8, `[A_v:F]≥4`, unequal noncyclic Frattini subgroups) are the hypotheses this bound consumes, not extra conclusions.

**Why the missing sentence matters.** Without class at most 2, two generators do not force a cyclic derived group. `audit_spot.g`: among the two-generated groups of order 32, all 8 of class at most 2 have cyclic derived group, and 3 of class greater than 2 do not. Lemma 26 is exactly the input that supplies class at most 2. One sentence closes the step.

**GAP.** `audit_spot.g`: 3197 pairs `D◃M` with `M/D≅C2²`, taken from normal subgroups of groups of order 16, 32, and the first 80 groups of order 64, all satisfied `[M':[D,M]]≤2`. No failures.

**Not re-proved here.** Theorems 23, 25, and 27 were checked at the steps Corollary 28 cites (cyclic `T` excluded before the order count; image orders of `A_v/F` are equal because the `G_v` are isomorphic, so Theorem 15 upgrades "not all equal to 2" into "all at least 4"; the `e=8` norm `1+β+β²+β³≡0 mod 8` holds for `β≡3,7`). A future citation of Corollary 28 still depends on those theorems as certified by the review.

---

## What the verifier missed

1. **Definition of `Φ`.** The draft sets `Φ(Y)=Y²` and `d(Y)=log₂|Y:Y²|`, and uses that same symbol in `R(Y)=[Y',Y]Φ(Y')`. Lemmas 4–5, the `GL₂(2)` steps, and every driver (`FrattiniSubgroup`, `RankPGroup`) use the Frattini subgroup. Under the written definition, `s(v)` is not shown to be independent of the lift, and "all squares of `P` lie in `N²`" needs `N'≤N²`, which is not proved. The Frattini reading is a complete proof. Write `R(Y)=[Y',Y](Y')²` and reserve `Φ` for the Frattini subgroup before a later round quotes Lemma 4.

2. **Zero coverage of the equal-derived path.** The mechanical screen matched `trivial.out`, but that file's SmallGroups counters for the active, independence, equal-rank, primitive, `n≥4`, and equal-abelianization checks are all zero. The contradiction in Theorem 6 is not machine-tested. The draft says so. The review's screen table can be misread as support for that contradiction.

3. **Theorem 25, last sentence.** "Theorems 6 and 15 give `[A_v:F]≥4`" is true only because the three image orders are equal. The equality is in Lemma 1 and was not repeated. Not false.

4. **Issue 1 is necessary, not cosmetic.** The class-2 sentence is the difference between a proof and a false general claim about two-generator groups. The review is right that Lemma 26 supplies it.

No certified statement was refuted. The faithful branch of rank at least 3, and the residual rank-two case `|P|≥8192`, remain open.
