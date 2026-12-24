# Review (L7, adversarial): leaf_O6_line_evenEven_s1_big

Draft: `lean/L7/leaf_O6_line_evenEven_s1_big_draft.md`.
Skeleton hypotheses: bothEven ∧ s=1 ∧ 4 ≤ [D:H_D].

**Verdict: minor.** The draft is explicitly partial (it does not close the
whole leaf). Every claimed sub-branch closure is proved, after one small gap
in §5b is repaired (repair given below, using only facts already in the draft
and the accepted L6 reviews). The residual list of §6 is exhaustive for the
cells it addresses.

## 1. Mechanical screen

GAP 4.16.1, `o6line_reviser.g` (run by me, clean exit, no assertion failure):

```
Mixed: 6 tiny Y cases; 96 split rows, 234 equal-rank rows
Small: 192 one-full tables, 32 third rank-two rows, 40 plane markers; 48 two-full tables
PC: 6 groups of order 8192
Sat: 65 allowable extra rows, 3120 compatible ordered pairs, no right-axis or sum failure
Rigid plane: 3890 tables; 290 survive the common-incidence test
```

Matches the counts quoted in the draft §6. These are local linear-algebra
checks only (not witness enumerations); they agree with the hand checks below.
Hand re-check of the dimension-three rank-one output set (δ_y=qξ+s'η,
δ_d=s'η+bμ) done in full: the output set is exactly
{b} ∪ ({q,s'} ∩ {z_i,z_j}).

## 2. Sources and do-not-cite

Cited inputs: L4b Lemma 7 (second terms vanish for |Y|=4), L6 Lemma 1,
Prop 3, Cor 4, transfer, Prop 5, Cor 6, Cor 7 (with the L6-review repair),
Cor 8 (as constraint), L6 §5 test 1 / §7 (z_i ∉ im D_{d_1}), L6b Lemma J, J2,
the J3 exclusions, Lemma S, and the CONTEXT.md recognition / descent
machinery. All are accepted in the L6 / L6b reviews or proved in CONTEXT.md.
L6b Cor S2 (whose gap φ(N/A)=N/A was flagged) is **not** used: §2 replaces it
by a subtraction argument, which I verified. No item on a do-not-cite list is
used.

## 3. Step checks

* **§2 rigid frame (o_0=0).** Every isomorphism G_0→G_l maps H→H,
  B=Z(H)→B, z_0→z_l; the induced automorphism of the common (N/H on I)
  action puts z_0,z_1,z_2 in one orbit. Correct. The S2 replacement (histogram
  on G_l/A, A and E intrinsic in Sat*, image of nh_l on E is
  ⟨z_l⟩+[E,ne] because δ_{nh_l}(w)=z_l) is correct.
* **§3 mixed M-a (o_0=0) exclusion.** Correct: L6 §5 test 1 gives
  d_1∈Y_0 with ρ(d_1)=1, rk D_{d_1}=2; L6 §7 gives z_i∉im D_{d_1};
  the rank-pair (sum of squares) argument excludes b∈B with Y-image ⟨z_0⟩;
  the column v(+u) in B_j has full image ⟨z_j⟩ while in G_0=I-frame such a
  column would lie in U with image ⟨a⟩. (Wording slip: "UW whose full image
  is just ⟨a⟩" — w has value z_0 under h_0; irrelevant since B_0=I.)
* **§4 Sat\*.** Condition (1) necessary; |Y|=8 excluded: extra rows d+h_1 have
  rank one on I with p≠z_1,z_2, two extras cannot sum to y (composition term
  vanishes), J is the unique all-rank-2 plane, and the intrinsic output tests
  (J'-membership counts {2,2,1}, or membership in the union of extra lines)
  depend only on the output value, contradicting the §2 orbit at row y.
  Correct. The other tests are stated as constraints only.
* **§5 opening.** F*⊄T_N, at least one full line, dim F∈{3,4}; Cor 7
  (one-full, dim 3) with the rank repair (each d+l, l∈J, has rank ≥2 on I
  without a rank-three row; ≥3 on C for l=h_i,y). Correct.
* **§5a.** Ranks 2,2,3 on J; f̄(h_i)=y, f̄(h_j)=d; disjoint images Z, D_1;
  f(z_j)=b=z_*, b∈D_1−Z; q generates δ_y(ker δ_d). Correct.
* **§5b gap and repair.** The draft asserts "If a∉F then b∉F* and a=z", but
  the only cited fact is z∉F ⇒ a=z (L6 Cor 7); the case a∉F, z∈F is not
  addressed, and the a∉F descent of h_r=h_j (by Z+⟨b,a⟩ "using f(b)=z=a")
  depends on it. **Repair (valid in all of dimension four):** by L6 (accepted)
  u_0∈C_C(L)=U+⟨v⟩, and for |Y|=4 [u_0,d]=[g(d),t]∈[T_M,t]≤[U,t]=⟨z⟩.
  Since U kills D and [v,d]=b, [u_0,d]∈⟨b⟩∩⟨z⟩. If u_0∉U then b=z, so
  f(b)=b; but f(z_j)=b (§5a), so z_j=b by injectivity, contradicting b∉Z.
  Hence u_0∈U and a=[u_0,t]=z always in dimension four. Thus a∉F ⇔ z∉F ⇔
  b∉F*, and the draft's dichotomy holds.
  With this, h_r=h_j: a≠b, g(d)∉D_1, rank-two rows ⊆{h_i,h_j,d+h_i},
  recognition of y,d individually (extra-row test; parity-line marker for
  a∈F; plane marker ⟨h_i,d⟩ of image dimension four for a∉F), and descent by
  Z+⟨b⟩=Z+⟨a⟩ resp. Z+⟨b,a⟩ (P-normal since b∈F≤T_N≤R). Correct.
  h_r=h_i: a∈F excluded (now immediate also from a=z with the D_1-component
  argument), so a=z∉F, y∈𝒟, d+y terminal. Correct as a residual constraint.
* **§5c rigid exclusion (o_0=0).** Dim 4: rank-two rows of Y on I are exactly
  y,d (d+y has rank 4); an automorphism moving z_0 within Z must fix the row
  with image Z, hence d, hence the line ⟨q⟩, so the group cannot be
  transitive on Z−0 as §2 requires. Dim 3: images Z, ⟨s',b⟩, ⟨q,b⟩;
  q,s' lie in two images, q+s' in one, so q+s' is fixed — contradiction.
  Correct; hence all |Y|=4 cells are N1 (o_0>0).
* **§5c rank-one column test.** Dim 4: no rank-one column in k+I
  (c_i,c_j independent mod Z); on I the output set is
  {b} ∪ ({q}∩{z_i,z_j}); for q=z_i the transported set is {z,q}, z fixed by
  recognition, so ⟨q⟩ is preserved and gives descent. Dim 3: no rank-one column
  in k+I because c∉T_N⊇F+⟨a⟩ (two-full marker); output set as computed in §1
  above; (q,s')=(z_i,z_0) gives {b,z_i} → {z,q}, same descent. Correct;
  (z_i,z_j) correctly left open.
* **§6 residual list.** Exhaustive relative to the cases treated: mixed M-b;
  Sat* |Y|≥16; nonSat |Y|≥8 (N0.1, N0.2, N1); |Y|=4 items 1–3. No
  realizability claimed.

## 4. Disposition

Closed (with the §5b repair above):
1. imgMixed.extraMember, M-a (o_0=0).
2. imgEven.Sat*, |Y|=8.
3. imgEven.nonSat |Y|=4, all o_0=0 (rigid) cells.
4. imgEven.nonSat |Y|=4, one-full dim 4, h_r=h_j.
5. imgEven.nonSat |Y|=4, dim 4, q=z_i (one-full h_r=h_i and two-full).
6. imgEven.nonSat |Y|=4, two-full dim 3, (q,s')=(z_i,z_0).

Open (leaf not closed): the §6 list — mixed M-b; Sat* |Y|≥16; nonSat
|Y|≥8 N0.1/N0.2/N1; |Y|=4 one-full(i) dim 4 with a=z∉F, q∈{z_j,z_0};
two-full dim 4 with q∈{z_j,z_0}; two-full dim 3 with (q,s')≠(z_i,z_0).
The next draft should incorporate the a=z repair explicitly.
