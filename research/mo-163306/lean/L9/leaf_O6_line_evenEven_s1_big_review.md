# Review (L9, adversarial verifier): leaf_O6_line_evenEven_s1_big

**Verdict: accept** for the six claimed sub-branch closures. **The leaf stays OPEN.**

- The draft says plainly that it is a partial result (§7 table).
- It closes 6 of the 8 L7 residual cells. Two cells remain open: Even Sat* #Y≥16 and nonSat #Y≥8 N1.
- The `sorry` for `leaf_O6_line_evenEven_s1_big` therefore stays. No Lean change follows from this review.
- Because no whole leaf closes, this review does not on its own advance the flat counter.

## 1. Mechanical screen

I re-ran `L9/o6line_colour.g` under GAP 4.16.1. It took 68 s. The output is saved in `o6line_colour.g_rev2.out`.

| Check | Output |
|---|---|
| CD groups, normal atoms, intervals, projections, lifts, multi-atoms, paired lifts, exterior meets | [403, 54, 54, 254, 44, 28, 38, 31] |
| Label collapse, disjointness, forbidden small incidences | [1008, 2492, 8540] |
| First exit times on GL(4,2) | [10752, 5376, 2688, 1344] |
| Paired-flag models at r=1,2,3 | 16, 64, 256 |

All of these match §7 of the draft and the earlier `_rev.out` exactly. No assertion failed.

How much the screen shows:

- These are local sanity checks, as the draft itself says. They do not enumerate witnesses.
- The "exterior meets" block is weak. After `for k in els do … od;` it tests `IsSubgroup(R,L[k])` with the leftover loop variable `k`, so only the last elementary member is checked against the others.
- The closures below do not depend on the screen. They are proved in prose and checked by hand.

## 2. Sources and do-not-cite

Every source the draft cites has been accepted:

- L3 `leaf_O8` §1 (the label lemma) and §6 (valuations, ∼_s, j_X, the elementary action lemma). The L3 review accepted these.
- L4b Lemmas 4 and 7. The L4b review accepted these, adding a missing sentence for Lemma 4 (z_j∉F_*).
- L6 Cor 8.
- L7 §§2 and 5a–c, together with the L7 review's repair that gives a=z in dimension four.
- CONTEXT's Lemma 10 descent and the cosci test2 §3/T1 interval facts.

None of these is on a do-not-cite list. The draft does not use H8.4, C8, CJ1, the r12 Lemmas 6, 18 or 27, the r12 31-sentence, H4.3, H1.4, the r7 b_v lift-independence, or Lemma FF.

## 3. Step checks

### §1 Setup

- The CD lattices are [C,H_M] for M, [B,H] for N, [B_l,H_l] for G_l and [E,A] for D. These are valid intervals because C_P(E)=A and C_P(B)=H.
- The outer colours are z_0 (M over D), a (N over D) and z_l (G_l over N). Each has multiplicity 2 and each is central, as stated. OK.

### §2 Lemma 1

The claim is J_N∩Z=1, a∉J_M, z_0∉J_D, and J_M∩Z=⟨z_0⟩.

- Every D-colour lies in R, since J_D∩W≤R.
- The noncentral old colours are common to all the groups. So any extra central incidence would be common to the kernels and overgroups, and the Lemma 10 descent removes it.
- I checked each of the four conclusions. OK.

### §3 Immediate closures

**Mixed M-b.**

- L4b Lemma 4 gives z_*=z_j, z∉F and a=z, so f(z_j)=z=a.
- Since a is an N-colour, z_j is an M-colour. That means z_j∈J_M∩Z=⟨z_0⟩, which is a contradiction. **Closed.**

**N0.2 (3,1,1).**

- The L7 §2 table gives n_E(0)=3, which forces a=z_0.
- But a∈J_N and J_N∩Z=1. **Closed.**

**#Y=4 cells (one-full (i) dim 4, two-full dim 4, two-full dim 3).**

- We have f(z_i)=q∈Z−0, f(z_j)=b∉Z and f(b)=z=a.
  - In dimension four, a=z comes from the accepted L7-review repair.
  - In dimension three, a=z comes from L6 Cor 8.
- Then b=f⁻¹(a) is an M-colour different from z_0, hence a D-colour. So q=f(z_0)+b∈J_N∩Z, contradicting Lemma 1.
- Even more simply, z_j∉J_M but f(z_j)=b∈J_N, which is impossible because f maps J_M onto J_N. **Closed.**

Wording issue: the re-derivation of a=z says "at most one of the two values is nonzero". This needs the disjointness of Z and J_d, which the draft does not state. The fact itself is already accepted through the L7 review, so this does not affect the result.

### §4 Prop 2 and the projection lemma

- **Projection lemma.** An elementary Q projects to (Q∩T)K, and the value of j at old colours is unchanged. So j_M(z_0)=j_N(a). OK.
- **Prop 2 (j≠1).** The path runs s_0=z_0 → … → s_r=a under f.
  - Elementary atoms at colours with j=1 are unique and normal.
  - The Q-bit functions satisfy Q_i=Q'_{i+1}∘σ.
  - Q_i|_Y=Q'_i|_Y, because p'∈pE.
  - Q_0=0, and Q'_r is the parity function.
  - Q_i(h_1H_M)=0, because [p,h²]=[[p,h],h]∈[C,h_1]≤⟨a,z_1⟩, which is disjoint from J_D.
  - The trajectory must therefore exit, giving the contradiction. OK.
- Wording issue: "its image in N at s_i is unique" should say "elementary atoms at colours with j=1 are unique".
- Consequences:
  - Each G_l has an exterior elementary CD member.
  - On a one-inside line, that member projects onto H_l/A.

### §5 Prop 3

- The marked class at a is different from E's class.
- The normality step uses the O8 elementary action lemma in G_l for l=1,2, applied to the exterior elements h_l e^ε d. OK.

### §6 Props 4–6 and Cor 7

- **Prop 4.**
  - The flags F_i (in M) and L_i (in N) are correct, with f(F_i)=L_i.
  - p_r∈H−A.
  - The brackets [p_i,q_j] are as stated.
- **Prop 5.**
  - No involution x∈M−DH_M has its fixed index on F_{r−1} equal to its fixed index on C.
  - The adjustment by π∈L_r−L_{r−1}⊂eA is correct.
  - L_i∩F_{i−1}=L_{i−1} holds.
- **Prop 6.**
  - r≥2 follows from Prop 5 and the full projection.
  - Under no lift, the implication "marked class at s_i ⇒ positive valuation at s_{i−1}" shifts along the path via intersection with L_i. Every exterior elementary member of N then contains L_r.
  - The final paragraph produces condition (*) from Prop 5: x∈Q∩h_lA centralizes v_i∈F_i−F_{i−1} and a point of E−C. OK.
- **Cor 7.**
  - The lifted atom is C⟨p_1w^ε⟩.
  - I⟨p_1w^ε⟩ commutes with H_M and with H modulo ⟨s_1⟩. Its centralizer in H_0=HH_M has index 2, so it is CD in G_0.
  - It lies outside E, so o_0>0. This contradicts N0.1. **N0.1 closed.**

### Gap that the closures do not use

In §6, the claim "every elementary class is conjugation-invariant" only argues that h_0 acts as an element of A. It omits the h_1 direction, so "M-active = D-active" does not follow as written.

The repair is short:

- The exterior elementary member of G_1 (from §4) and the elementary action lemma show that h_1 acts on classes as an element e^εd of N.
- So active(M)⊆active(N).
- The equal class counts then force equality, and descent applies.

Nothing in the closures depends on this paragraph. It feeds only Cor 8 and the residual constraints for Sat*, which the draft states as constraints, not as closures. The "two classes per colour" paragraph is in the same position: it is used only as a residual constraint.

## 4. Disposition

| L7 residual cell | Status |
|---|---|
| imgMixed.extraMember M-b | **closed** (§3) |
| imgEven.nonSat #Y≥8 N0.1 | **closed** (Prop 6 + Cor 7) |
| imgEven.nonSat #Y≥8 N0.2 | **closed** (Lemma 1) |
| #Y=4 one-full(i) dim4 | **closed** (§3) |
| #Y=4 two-full dim4 | **closed** (§3) |
| #Y=4 two-full dim3 | **closed** (§3) |
| imgEven.Sat* #Y≥16 | **OPEN** |
| imgEven.nonSat #Y≥8 N1 (o_0>0) | **OPEN** |

Constraints on the two open cells:

- **Sat* #Y≥16:**
  - j_M(z_0)=j_N(a)=j_{G_l}(z_l)=2 for every l.
  - The opposite endpoint condition from §5.
  - The intrinsic flag B=L_0<…<L_r of Cor 8. This depends on the §6 invariance paragraph, which needs the repair above.
  - No elementary CD member projects fully onto H_l/A.
- **N1:**
  - The opposite endpoint condition from §5.
  - Where they apply, Prop 5's fixed-index test and the adjacent-colour test.

The leaf `leaf_O6_line_evenEven_s1_big` is **not closed**.
