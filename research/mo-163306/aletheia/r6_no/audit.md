# Round 6 NO — sceptic audit of review 2

**Model:** grok-4.7

**Scope.** Independent re-derivation of the three claims in `review_2.md` that later rounds will cite. Not a new attack on derived kernels of order at least 16. The existence question is not solved; the review already says so.

**Claims audited**

1. Draft Theorem 8, which the review certifies: no witness has `d(M')=2` and `Φ(M')=Φ(N')` cyclic.
2. Review further theorem A–D: no witness has `M'≅C4×C2`. This is the step the headline `|M'|≥16` uses for the non-elementary order-8 kernel.
3. Review further theorem E–L: no witness has `M'≅C2^3`. Together with the draft Remark excluding `D8` and `Q8`, and round 5 excluding `C8`, this is the other half of the headline.

**Verdict on these claims: minor.** All three survive. The load-bearing sentence in D does not follow from the sentence before it; the missing argument fills, and a GAP control agrees with the filled bound on the kernel direction. Two arithmetic counts in J and K are compressed but not false. Nothing certified is refuted. `|M'|≥16` may be cited, provided the normality step below is copied with the fill and not as written.

Notation follows the review: Case 2, `H=M'`, `F=N'`, `J=H∩F`, `R=HF`, `X=P'`, `Z=H^2`, `C=F^2`, `E=Ω1(H)`, `B=Ω1(F)`, `W=ZC`, `s=t^2`.

---

## 1. Theorem 8

Re-derived from the draft's Theorems 4–7 and (I3), (I4). The review's certification is right.

- `T=1` is Klein four, excluded by (I4).
- `|T|=2` is Theorem 7. The scalar forms are biadditive because squares of an abelian derived group are central. `φ:V→EB/T` is an isomorphism, so each nonzero coordinate pattern occurs once. On the pure-`B` direction the normal generators of `A_v` are central modulo `B`, so `γ3≤℧1(G')`. On the diagonal, `q_u` lies in `γ3` and not in `℧1(G')`. That property is isomorphism-invariant. I did not find a hole in the generator check `[h,u]=h^{-2}[d,u^2]`.
- `|T|≥4`. Theorem 4 makes `T` maximal in every `S_v`. A cyclic `S_v` has `Φ(S_v)=T^2` and descends by `Φ(Φ(·'))`. A noncyclic `S_v` has a cyclic maximal subgroup, hence `d(S_v)=2` and `|Φ(S_v)|=|T|/2`. The review's phrase "by orders" is one step short: `Φ(S_v)` is a subgroup of the cyclic maximal `T` of order `|T|/2`, and a cyclic 2-group has a unique subgroup of each order, so `Φ(S_v)=Φ(T)`. Descent by `Φ(T)` lands on (FC) with `|T|=2`, which Theorem 7 kills.

Issues 1–3 of the review are real and correctly rated minor. The cumulative order-128 counts do not touch the proof. The set-theoretic radical in Step A1 is transported by isomorphisms whether or not it is a subgroup. Issue 3 correctly separates "index at least 4" from the cyclic case used here.

---

## 2. No derived kernel `C4×C2`

The shape hypotheses match Corollary 10: distinct central lines `Z≠C`, `R` abelian, `1≠J≤E∩B`, and `[H,F]=1`. A 2-group acting on a Klein group has abelian image, so `s` centralizes `EB`. Lemma 9 gives `[X,F]≤C` and `[X,H]≤Z`.

**A, re-derived.** If `K'≤HEB` is abelian of exponent at most 4 and `[K',K]` is central of exponent at most 2, then `(ab)^4=a^4b^4[b,a]^2`, `(ab)^8=a^8b^8`, and `a^4` is central in `K`. The two counting cases are as written. In the case `g=1`, `ε_x(d0^2)=1` because `ε_x` takes values in `Z` of exponent 2. Both cases contradict `M≅N`. I have no counterexample to the lemma.

**B, re-derived.** On a kernel direction, `u` centralizes `D` modulo `E`, so `[u^2,t]=c_u^u c_u` lies in `c_u^2 E`, and `[u^2,t]∈F`, hence `c_u^2∈FE`. The linear maps in the review then put every square and every `[u,s]` into `EB`. Part A supplies an involution in an even coset. The element `h=[x,y]` has square outside `I=[EB,K]`, and a direction where `[h,u]` does not cancel that square has no such involution. This branch dies.

**C, re-derived.** If `J=W`, every `A_v` equals `R` and descent by `W` leaves derived order 2. If `|J|=2` and `J≠Z`, then `E` is central, every `A_v` equals `R`, and the rechosen kernel direction has `U_x=QJ` while transport forces `[H,x]=1`. The orders in that last comparison use `|Q|≤2` and a value of `[H,M]` outside `J`. I do not see a third subcase.

**D, the written gap, which fills.** The review says that `FE⟨c_y⟩` is abelian, and that it follows that every `A_v` is abelian, that `c_x` centralizes `H`, and that `[X,R]=1`. Abelianness of `FE⟨c_y⟩` is immediate: `[X,F]≤C∩J=1`, `[X,E]=1` by the Klein-group action, and `[E,F]=1`. The next three assertions are not immediate. They fill, in this order.

- Let `Q=FE⟨c_y⟩`. It is abelian, and `FE` is normal in `P`. For the kernel direction, `[D,y]≤E` and `c_y∈D`, so `[c_y,y]∈E` and `y` normalizes `Q`. Also `[D,t]≤F`, so `[y^2,t]∈F`. The same congruence gives `c_y^2∈FE`. In `P/FE` the image of `N` is abelian, so `t` centralizes `c_y`, and `c_y^2` is trivial, so `[y,s]∈FE`. Cancellation gives `c_y^t=c_y^{-1}[y,s]∈Q`. Thus `t` normalizes `Q`, and so does `D` because `[c_y,D]≤D'≤J`. So `Q` is normal in `G_y`. The basic commutators of `D∪{t,y}` lie in `Q`, and a normal subgroup containing the commutators of a generating set contains the derived subgroup. Hence `A_y≤Q` is abelian.
- A witness has `G_x≅G_y≅G_xy`, so every `A_v` is abelian. This is the step the review compressed into "it follows".
- An order-4 value of `[D,x]` lies in `A_x` and generates `H` modulo `E`. It commutes with `c_x`, and `c_x` already centralizes `E`, so `c_x` centralizes `H`. The same holds for `c_xy`. Bilinearity of `β` gives `c_y∈R⟨c_x,c_xy⟩`, so `X=R⟨c_x,c_xy⟩`. Both generators centralize `R`, and `R` is abelian, so `[X,R]=1`.

The rest of D does not need a second appeal to that sentence. Equal orders and the order-4 commutators give `S_x=S_xy=W`. Abelianness gives `S_y=C⟨c_y^2⟩`. A cyclic group of order 4 cannot occur, so `S_y` is elementary of order at most 4, and equal orders force `S_y=W`. Squaring modulo `W` is linear because `[X,X]≤D'≤J≤W`. After Part A, an involutory lift satisfies `[y^2,t]=1`, so `[c_y,y]=c_y^{-2}`. That value lies in `[D,y]≤E` and in `W≤F`, hence in `J`, and it is nontrivial because `c_y^2∉C`. Replacing `y` by `sy` does not change this once `[y,s]∈B≤Z(P)`.

The radical identification `L=D0⟨s⟩` is the rank-2 radical of `b_N`, and the same rank on each `G_v` forces the radical there to equal `L`. Transport of `L_M≅L` makes `D0` abelian: a nontrivial derived subgroup would be `J` and would descend. Then `y` and the complementary generator `d` of `L_M` induce the same automorphism of `D0`, so `[D0,d]=J` and `[d,c_y]=[y,c_y]≠1`. The expansion `e^t=[d[d,t],yc_y]` uses that `[d,t]∈F` centralizes `y` and `c_y` and that `D0` is abelian; it gives two independent characters of `D0` into `B/C`. Thus `|M/J:Z(M/J)|≤8` and `|N/C:Z(N/C)|≥16`. The second index is `|N:L|=4` times an index at least 4 on `D0`, and the odd cosets of `L` are already excluded by those characters. This contradicts transport of the derived squares.

So D is a proof, but not the proof as written. A later round that quotes the sentence "it follows that every `A_v` is abelian" without the normality argument is not entitled to it.

**GAP.** `audit_spot_3.g` rebuilds the reviewer's control 10 at class 5. It prints `|P|=8192`, `|A|=[16,32,32]`, `[X,H]=1`. The kernel direction satisfies `A_y≤FE⟨c_y⟩`; the other two directions do not, as the order-4 commutators require. On all three directions `[c_u,u]=c_u^{-2}` and `c_u^2∈J`. This agrees with the fill and does not certify a witness: the three derived orders are not equal, so the equal-order steps of D are not exercised. `audit_partd_2.g` was a mis-indexed probe and is not evidence.

The same script confirms the draft Remark used by the headline: `|Aut(D8)|=8` with derived order 2, and a Sylow 2-subgroup of `Aut(Q8)` has derived order 2. The image of `M'` in `Aut(H)` would be `Inn(H)≅C2^2`. Nonabelian kernels of order 8 are excluded. The review's audit bullets do not restate this Remark; the headline depends on it, and it is correct.

---

## 3. No derived kernel `C2^3`

**E–I, re-derived.** A Sylow 2-subgroup of `GL3(2)` is the upper unitriangular group of order 8. Its abelian subgroups are exactly the four types listed; the whole group is nonabelian, so types 1–3 on a common module `H=F` have one image. Tool 1 is the projection of `γ3` to `R/J` under `[R,P]≤J`, and three equal sums of two 0-1 values force both maps to vanish unless `q` is injective and `r=0`. Tool 2 is the fourth-power homomorphism under the stated centrality, contradicting Lemma M unless every direction has an even involution. Types 1 and 2 put a characteristic line in every third or fourth term. Type 3 with `|J|=4` or `H=F` descends; with `|J|=2` the active direction has no even involution. The type-4 preliminary box `[c_u,t]∉JT_F` on both active directions follows from `u^2=s^{-2}a` and `z` centralizing `HT_F`.

**J, filled rather than recomputed.** The three line subcases before the central-square count are short and correct: `J≠T_H` contradicts I; `J=T_H=T_F` makes `q` injective and then lands in a line of `H/J`; the first half of `J=T_H≠T_F` puts `T_F` and `J` into one fourth term. The remaining count uses eight cosets of `D` in `G_v`, not four. The four odd cosets contribute nothing, because each square meets `sD` and some commutator with `D` generates `T_F` outside `J`. The four even cosets contribute at most half each, hence at most `2|D|`. On the inactive direction, `D` and `sD` already contribute `2|D|`, and Tool 2 adds an involution. The toggle by `d0` is a fixed-point-free involution on the active even cosets because `[[d0,a],d0]` generates `J` and the other factors are central of order 2. I did not re-expand that square in a second notation; the identity used is the standard one. No false step.

**K, read and filled, not re-derived from a blank page.** The case `J=W_H=W_F` splits on `r`. Independence of `q` and `r`, the reduction to Part I when the lines differ, and the `r=0` appeal to a central element outside the fixed plane, all fit the tools in E. The case where `J` is not both fixed planes forces `T_H=T_F`, and each subcase descends or returns to I. I did not find a missing action type. A future round should not treat this section as machine-checked.

**L, re-derived.** If the image lines coincide, `[R,P]` lies in that line and the third term is the line or the common fixed plane. If they differ, both are central, so each lies in the other's fixed plane and the two planes coincide. Every `G_v` contains `N`, so `T_F≤U_v`; an active `M_v` also contributes `T_H`. Order 8 means `U_v=H` and descends; otherwise every third term equals the common central plane and descends.

All four action types are excluded. I am not equally confident in every line of K, but I have no counterexample and no broken implication.

---

## What the verifier missed

1. **Part D, the sentence after "Thus `FE⟨c_y⟩` is abelian."** Abelianness of that subgroup does not imply that every `A_v` is abelian, nor that `[X,R]=1`, until `Q` is shown normal in `G_y` and `β` is used to eliminate `c_y` as an extra generator of `X/R`. Both are true. The review states the conclusion as immediate. This is the only gap that a later citation is likely to copy incorrectly.
2. **Control 10 does not test the contradiction it is said to reach.** `audit_order8_2.out` gives `|A|=[16,32,32]` and center indices `[8,16]`. The indices are a numerical shadow of the last paragraph of D, computed on non-isomorphic overgroups. The review says the ten groups are controls, not certifications. It still says control 10 "reaches the center-index split 8 versus 16" in the same paragraph as the proof. Those are different statements. The equal-order steps (`S_v=W` for all `v`, and the comparison of `M/J` with `N/C`) have no control in which the three overgroups are isomorphic, because that is what the hand proof forbids. The disclosure should have said that the split was not tested under the witness equalities.
3. **Theorem 8's equality `Φ(S_v)=Φ(T)` is uniqueness, not an index comparison alone.** The review's audit sentence "by orders" is the same compression as issue 3, in the opposite direction. The equality is true.
4. Nothing certified is false. In particular the retracted order-128 claim stays retracted, and the review's issues 1–3 do not affect Theorems 8 or A–L.

---

## What is proved, and what is not

Proved, with the fills above: Theorem 8; no witness has derived kernel `C8`, `C4×C2`, `C2^3`, `D8`, or `Q8`; every witness has `|M'|=|N'|≥16`.

Not proved: the original question. Derived kernels of order at least 16, a cycling automorphism, and nonabelian `D` remain open. No evaluator score is claimed. No witness was found, and none was ruled out beyond the order-8 list.
