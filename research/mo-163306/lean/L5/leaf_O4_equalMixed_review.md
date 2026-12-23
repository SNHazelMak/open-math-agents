# L5 review: `leaf_O4_equalMixed` (adversarial verifier)

Draft: `L5/leaf_O4_equalMixed_draft.md`. It claims a **split**, not a closure.

**Verdict: minor.** Every claimed sub-cell closure checks out. The leaf
stays open in the three residual cells of §5. There is one unjustified
sentence in §4, which no closure uses, plus some terse wording. Both
need fixing before CASETREE takes over the text.

## 1. Mechanical screen

I ran `L5/leaf_O4_equalMixed_check.g` with GAP 4.16.1 (67 s wall time).
The output is in `L5/leaf_O4_equalMixed_review_check.out`. All
`Assert(0, …)` checks are active at level 0, and none failed. The
counters match the draft's §6 exactly:

```
normal copies ...: [ 273, 261, 637, 619, 597, 18, 605 ]
planes, equal counts, common Omega, F controls, moving class-two, parity, abelian octets: [ 668, 249, 4, 296, 4032, 528, 19 ]
full transports, simultaneous order-four quotients: [ 416, 33 ]
order-8 automorphisms, norm tests, tight, kernel lines, nonelementary tight: [ 4, 24, 24, 24, 16 ]
rank-two directions, rank-two paired groups, word controls: [ 24, 2, 2 ]
```

The runtime guard skipped the order-128 sample, as the draft says. The
screen tests local lemmas only: the normal-copy splitting, Lemma C
counts, the norm bound V_0 ≥ 2^{2d−1}, the D8 centralizer of an
order-4 automorphism, and paired-index biadditivity. It does not test
any full witness, and the draft does not claim it does.

## 2. Citation audit

The draft cites:
- the L2 equal-weight setup: q=4a, [D:FL]=ej/(4a), fixedRestriction and the fixed-index rule;
- facts F4, F13 and F16;
- L5_hints Lemma C;
- the L4b Lemmas J and H. Lemma H is used only in the repaired form that the L4b review demanded (F16 together with C_P(X)=BC≤D).

All of these are proved in CONTEXT.md, CASETREE.md or reviewed drafts.
The draft uses nothing on the do-not-cite lists: c4 CJ1, the c4 H2.10
remark, c3 H8.4/C8, c1 H4.3/H1.4, the r12 steps, the class-3 part of
r8 Thm 21, and lift-independence of raw squares.

## 3. Step check

**§1 setup.** Lemma J and the corrected Lemma H (YF=H for members
X<Y≤H) are correct. In transport (1):
- x=f⁻¹(u) has class size 2 in H, so x∈X, because elements of H−X move C with fixed index ≥4.
- x∉C_P(F)=BW.
- Hence f(F)⊄J_2 and f(F)L=J, which gives the C2²×C4 quotient.

**§2 paired transport.**
- If every forward word stays in X, the join S of the images is normal in P. Descent by S then contradicts minimality.
- Otherwise the shortest exiting word ψ gives CD members Y_M=XA_−, Y_N=XA_+ with p=[Y_N:X]=[E:C_E(A_−)]=[Y_M:X].
- E has no orbit of length 2 under Y_N, so Y_N≤J_2 and 4≤p≤2a.
- (3): y=ψ(w) is an involution in Y_N−X with [B,y]≅C2².
- The μ bullets are correct. μ=1 gives B²=C²=I², which descends.

**§3 norm bound.**
- The kernel chain under (1+g) and the exclusion of a cyclic V_{d−1} (−1 is not a square mod 4) give |V_0|≥2^{2d−1}.
- With [B:IU]=2a (because U∩I=R) and the fixed-index rule this gives 2^{2d−1}≤2a. So a cyclic L/X forces a=4.

**a=4 boundary.**
- J_2/X is abelian of order 8. Order-8 elements are excluded by (5).
- For an order-4 element g: the centralizer of an order-4 automorphism in a 2-subgroup of Aut(order-8 abelian) lies in a D8, so it is cyclic. Hence there is a kernel line k with [B:C_B(k)]=2.
- p=8: biadditivity puts (g−1)B inside B_0, a contradiction.
- p=4: Y_N/X is elementary, and every direction has fixed index 4. That is incompatible with the plane ⟨g²,k⟩.

The draft words this tersely: "an image of order two would be fixed
pointwise, forcing its square automorphism to be the identity." The
claim is correct, but the fixed-point count should be spelled out.

**§4 counts.**
- Σd_v=d_0 and d_v+n_v=c.
- c=0 closes by T-descent (F4).
- If d_0=0 then T is common to M, N and D. Then T≤J (⇔T≤H) closes by descent.
- [D:T]≥8 holds via the C4 and C2² quotients of F/(F∩T) and L/(L∩T).
- μ≥4 holds with y centralizing Ω1(E).

**Normal-copy obstruction.** Correct.
- If some line has T as its unique normal copy, all lines do. Otherwise an alternative copy S⊄N with Y=S∩N≤T forces G/T≅N/T×C2. The odd-coset variant gives the same splitting.
- So T abelian, or T with every maximal subgroup involution-generated, excludes the exterior-only cell.
- Survivors need a maximal Y_0<T with a positive even coset count and T(J)≤T(Y_0). Hence [T:T(J)]≥4.

**§5 table.** Ordered, disjoint and exhaustive. Each excluded row
points to a proved step.

## 4. Issues (minor)

1. §4, line ~297: "At [D:T]=8 both embedded groups have the same order
   by kernel transport". This is unjustified, since f(F∩T)≠L∩T in
   general. No closure uses it. Delete it or prove it.
2. §2, line 134: "biadditive and transposes under ψ (up to inversion)".
   This is correct but terse. It should say explicitly that
   [E:C_E(A_−)]=[Y_M:X] and that the ψ-image identifies the two
   pairings.
3. §3: the order-two image step needs the fixed-point count written out
   (see §3 above).

## 5. Disposition

**Closed sub-cells (proved):**
- L/X cyclic, for any a.
- a=4 with J_2/X not elementary. So a=4 forces J_2/X≅C2³.
- c=0, i.e. no exterior involutions.
- Exterior-only (c>0, d_0=0) with T≤J or T≤H.
- Exterior-only with [D:T]<8.
- Exterior-only with μ<4.
- Exterior-only with T abelian, or with every maximal subgroup of T involution-generated, or with no maximal Y_0 that has a positive even coset count and T(J)≤T(Y_0).
- Kernel cell (d_0>0) with T(H)≤F and μ<4.

**Open sub-cells.** All of these have L/X noncyclic, a≥4 (a=4 ⇒
J_2/X≅C2³) and paired index p∈[4,2a].
- **EM-ext-res**: d_0=0 and c>0. T is nonabelian and has a maximal Y_0 with an even positive coset count and T(J)≤T(Y_0). Also [T:T(J)]≥4, [D:T]≥8 and μ≥4.
- **EM-ker-conf**: d_0>0, T(H)≤F, μ≥4, and y centralizes Ω1(E).
- **EM-ker-mov**: d_0>0 and T(H)⊄F.
